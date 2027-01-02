"""Run paired Linux native samples. No third-party Python dependencies."""
import argparse
import csv
import os
import platform
import random
import statistics as stats
import subprocess
from pathlib import Path

CASES = {
    "validate-wide": [32, 128, 512, 2048],
    "validate-narrow": [2048],
    "validate-full": [1024],
    "validate-sparse": [4096],
    "pad-wide": [0, 32, 128, 512, 2048],
    "pad-narrow": [2048],
    "pad-pairs": [5, 8, 10, 12, 13],
    "pad-invalid": [12],
    "pad-refuse": [12],
}
ARMS = ["original", "linear"]
MODEL = "steps floor ceiling response_bits witness_limit replay_steps replay_limit cells cell_limit".split()


def write(path, rows):
    with path.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=rows[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def summary(rows):
    times = [r["batch_ns"] / r["calls"] for r in rows]
    q1, med, q3 = stats.quantiles(times, n=4, method="inclusive")
    return dict(q1_ns=round(q1, 2), median_ns=round(med, 2), q3_ns=round(q3, 2),
                peak_KiB=stats.median(r["after_KiB"] for r in rows),
                growth_KiB=stats.median(r["after_KiB"] - r["before_KiB"] for r in rows),
                beats_per_call=round(stats.median(r["beats"]/r["calls"] for r in rows), 2))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("binary", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("--samples", type=int, default=9)
    p.add_argument("--target-ms", type=int, default=20)
    p.add_argument("--cpu", type=int)
    p.add_argument("--verify", action="store_true",
                   help="check existing samples, grades and summaries without retiming")
    args = p.parse_args()
    if args.samples < 3 or args.target_ms < 1:
        p.error("need at least three samples and a positive calibration target")
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    if not args.verify:
        args.out.mkdir(parents=True, exist_ok=False)
    print(platform.system(), platform.release(), platform.machine(),
          "CPU affinity", os.sched_getaffinity(0), flush=True)

    def run(*params):
        return subprocess.check_output([str(args.binary.resolve()), *map(str, params)],
                                       text=True, timeout=120).strip().splitlines()

    jobs = [(kind, n) for kind, sizes in CASES.items() for n in sizes]
    grades, records = {}, {}
    for kind, n in jobs:
        meta, *data = run("check", kind, n)
        s, r, cap, verdict = meta.split(",")
        expected = {"pad-invalid": "invalid", "pad-refuse": "refusal"}.get(
            kind, "success" if kind.startswith("pad-") else "valid")
        if verdict != expected or len(data) != 2:
            raise ValueError((kind, n, meta))
        for arm, row in zip(ARMS, data, strict=True):
            a, *limits = row.split(",")
            if a != arm:
                raise ValueError(row)
            model = dict(zip(MODEL, map(int, limits), strict=True))
            if verdict == "valid":
                for key in MODEL[3:]:
                    model[key] = ""
            key = kind, n, arm
            grades[key] = dict(case=kind, n=n, arm=arm, source_bits=s, request_bits=r,
                               cap=cap if verdict != "valid" else "", verdict=verdict, **model)
            records[key] = []

    if args.verify:
        with (args.out / "samples.csv").open() as src:
            for row in csv.DictReader(src):
                key = row["case"], int(row["n"]), row["arm"]
                item = {k: int(v) for k, v in row.items() if k not in ("case", "arm")}
                if (item["steps"] != grades[key]["steps"] or item["after_KiB"] < item["before_KiB"]
                        or min(item["before_KiB"], item["calls"], item["batch_ns"]) <= 0
                        or item["sample"] != len(records[key]) + 1
                        or item["position"] != 1 + ((item["sample"]-1 + ARMS.index(key[2])) % 2)):
                    raise ValueError(row)
                records[key].append(item)
        if any(len(group) != args.samples for group in records.values()):
            raise ValueError("missing or extra samples")
        with (args.out / "summary.csv").open() as src:
            for row, key in zip(csv.DictReader(src), records, strict=True):
                expected = dict(**grades[key], **summary(records[key]))
                if row != {k: str(v) for k, v in expected.items()}:
                    raise ValueError((key, row, expected))
        print(f"Verified {len(jobs)} paired cases and {len(records)*args.samples} samples")
        return

    rng = random.Random(26)
    for i in range(args.samples):
        order = jobs.copy()
        rng.shuffle(order)
        for kind, n in order:
            for position, arm in enumerate(ARMS if i % 2 == 0 else ARMS[::-1]):
                key = kind, n, arm
                line, = run("measure", kind, n, arm, args.target_ms * 1_000_000)
                steps, before, after, calls, ns, beats = map(int, line.split(","))
                if (steps != grades[key]["steps"] or after < before or before <= 0
                        or min(ns, calls) <= 0):
                    raise ValueError((key, line))
                records[key].append(dict(case=kind, n=n, arm=arm, sample=i+1, position=position+1,
                                         calls=calls, batch_ns=ns, beats=beats, before_KiB=before,
                                         after_KiB=after, steps=steps))
        print(f"paired round {i+1}/{args.samples}", flush=True)
    write(args.out / "samples.csv", [row for group in records.values() for row in group])
    write(args.out / "summary.csv", [dict(**grades[k], **summary(rows))
                                     for k, rows in records.items()])


if __name__ == "__main__":
    main()
