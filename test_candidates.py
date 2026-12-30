"""Exercise the optional SymPy producer and replay its outputs in Lean."""
import contextlib
import io
from pathlib import Path
import subprocess
import tempfile
import unittest

from candidates import coeffs, generate, replay


class Candidates(unittest.TestCase):
    def test_replay(self):
        square = [[0, -1], [], [1]]
        cases = [
            ([1, -6, 1], square, 2),
            ([-2, 0, 1], square, 0),
            ([-2, 0, 0, 1], [[-2], [], [], [1]], 1),
            ([-2, 0, 0, 1], [[0, 0, -1], [], [1]], 2),
            ([-2, 0, 0, 0, 1], [[0, 0, -1], [], [1]], 2),
            ([-4, 1], square, 2),
            ([-2, 0, 1], [[1], [-2], [1]], 1),
            ([-2, 0, 1], [[3]], 0),
            ([-2, 0, 1], [], 1),
            ([-2, 0, 1], [[-2, 0, 1]], 1),
            (["1/16", "-3/2", 1], square, 2),
        ]
        lines = ["import RootCertificates", "open AEC.RootCert"]
        for i, (m, p, size) in enumerate(cases):
            m, p = coeffs(m), list(map(coeffs, p))
            menu = list(generate(m, p))
            self.assertEqual(len(menu), size, (m, p))
            script = io.StringIO()
            with contextlib.redirect_stdout(script):
                replay(m, p, menu)
            lines.extend(s.replace("replay", f"case{i}") for s in
                         script.getvalue().splitlines() if s.startswith(("theorem", "#print")))
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "Replay.lean"
            path.write_text("\n".join(lines) + "\n")
            subprocess.run(["lean", str(path)], check=True)

    def test_invalid(self):
        for m in [[], [1], [1, 0, 2], [2, -3, 1], [1, -2, 1]]:
            with self.assertRaises(ValueError):
                list(generate(coeffs(m), []))
        for c in [False, 0.5, "1/0", "(1+1)", "1.2", "2/-3"]:
            with self.assertRaises(ValueError):
                coeffs([c])


if __name__ == "__main__":
    unittest.main()
