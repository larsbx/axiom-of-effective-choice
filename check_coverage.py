"""Independent computational cross-check of the producer's exact identities.

Uses SymPy expressions over QQ, without consuming its number-field
factorization when checking the proposed witnesses. See Coverage.lean for
the proof that the identities imply coverage given a minimal polynomial.
"""
from dataclasses import replace

import sympy as S

from coverage_producer import X, Y, coeffs, propose, rows
from test_coverage import cases


def read_poly(row, var):
    return sum((c * var**i for i, c in enumerate(row)), S.Integer(0))


def read_eqn(eqn):
    return read_poly([read_poly(c, X) for c in eqn], Y)


def verify(m, p, proof):
    f, target = read_poly(m, X), read_eqn(p)
    if not m or m[-1] != 1 or len(m) < 2 or not S.Poly(f, X).is_irreducible:
        return False
    if proof is None:
        return False
    product = S.Integer(1)
    for r, q in proof.menu:
        w = read_poly(r, X)
        if S.expand(target.subs(Y, w) - f * read_poly(q, X)) != 0:
            return False
        product *= (Y-w)
    for prime, low, shift in proof.blocks:
        if (not S.isprime(prime) or not low or (len(m)-1) % len(low) == 0
                or any(a % prime for a in low) or low[0] % (prime**2) == 0):
            return False
        product *= read_poly(low + [1], Y + read_poly(shift, X))
    diff = product - target * read_eqn(proof.multiplier) - f * read_eqn(proof.correction)
    return S.Poly(S.expand(diff), X, Y, domain=S.QQ).is_zero


def ensure(condition, label):
    if not condition:
        raise AssertionError(label)


def exercise(m, p, label, expected=None):
    local, cert = propose(m, p)
    ok = verify(m, p, cert)
    if expected is not None:
        ensure(ok == expected, label)
    if cert is None:
        return 0, 0
    ensure(ok, label)
    controls = [
        replace(cert, multiplier=rows(S.expand(read_eqn(cert.multiplier) + 1))),
        replace(cert, correction=rows(S.expand(read_eqn(cert.correction) + 1))),
    ]
    if cert.menu:
        r, q = cert.menu[0]
        controls.append(replace(cert, menu=cert.menu[1:]))
        controls.append(replace(cert, menu=[(r, q + [1])] + cert.menu[1:]))
    if cert.blocks:
        prime, low, shift = cert.blocks[0]
        for item in [(prime**2, low, shift), (prime, low, shift+[1])]:
            controls.append(replace(cert, blocks=[item]+cert.blocks[1:]))
    for i, bad in enumerate(controls):
        ensure(not verify(m, p, bad), (label, i))
    return 1, len(controls)


if __name__ == '__main__':
    other = [(f"family_{d}_{p}_{k}", [-p]+[0]*(d-1)+[1],
              (Y-X)**k*(Y**2-X), True)
             for d in (2, 3, 4, 5) for p in (2, 3, 5) for k in (0, 1, 2)]
    inputs = [(tag, m, expr, complete) for tag, m, expr, _, complete in cases] + other
    accepted = rejected = 0
    for label, m, expr, expected in inputs:
        a, b = exercise(coeffs(m), rows(S.expand(expr)), label, expected)
        accepted += a
        rejected += b
    print(f"{len(inputs)} targets, {accepted} valid covers, {len(inputs)-accepted} without cover")
    print(f"{rejected} altered certificates rejected")
