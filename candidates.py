"""Untrusted candidate producer. Emit a Lean replay for the supplied exact data.

Arguments are JSON arrays, constant term first. Use integers or quoted fractions.
Only Lean's identity check can certify a hit. An empty result is inconclusive.
"""
import json
import re
import sys
from fractions import Fraction

import sympy as S

X, Y = S.symbols("X Y")


def rat(x):
    if type(x) is int or (isinstance(x, str) and re.fullmatch(r"-?\d+(?:/[1-9]\d*)?", x)):
        return S.Rational(Fraction(x))
    raise ValueError("expected integer or quoted rational")


def coeffs(row):
    if not isinstance(row, list):
        raise ValueError("expected coefficient array")
    return [rat(a) for a in row]


def poly(row):
    return S.Poly.from_list(row[::-1] or [0], X, domain=S.QQ)


def generate(m, p):
    f = poly(m)
    if len(m) < 2 or m[-1] != 1 or not f.is_irreducible:
        raise ValueError("expected a monic irreducible polynomial of positive degree")
    # Use QQ directly when the distinguished generator is already rational.
    if f.degree() == 1:
        K = S.QQ
        alpha = K.convert(-m[0])
    else:
        K = S.QQ.alg_field_from_poly(f, alias="a")
        alpha = K.unit

    def embed(row):
        total = K.zero
        for c in reversed(row):
            total = total * alpha + K.convert(c)
        return total

    g = S.Poly.from_list([embed(a) for a in reversed(p)] or [K.zero], Y, domain=K)
    roots = set()
    if g.is_zero:
        roots.add(())  # canonical value 0
    else:
        for factor, _ in g.factor_list()[1]:
            if factor.degree() == 1:
                a, b = factor.rep.to_list()
                w = -b / a
                row = [w] if K == S.QQ else w.to_list()[::-1]
                roots.add(tuple(S.Rational(c) for c in row) if w else ())

    # Prefer the positive leading coefficient, then low-to-high lexicographic order.
    for row in sorted(roots, key=lambda v: (bool(v and v[-1] < 0), v)):
        value = poly([])
        for c in reversed(p):
            value = value * poly(row) + poly(c)
        q = value.exquo(f)
        yield list(row), [] if q.is_zero else q.all_coeffs()[::-1]


def replay(m, p, menu):
    # Only normalized rationals and list/tuple delimiters enter the Lean source.
    result = "none" if not menu else "some " + str(menu[0])
    print("import RootCertificates\nopen AEC.RootCert")
    print(f"theorem replay : scan {m} {p} {menu} = {result} := by decide +kernel")
    print("#print axioms replay")
    print("-- unknown" if not menu else "-- candidate verified by replay when Lean accepts this file")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: candidates.py MINIMAL_POLYNOMIAL OUTER_COEFFICIENTS")
    try:
        modulus = coeffs(json.loads(sys.argv[1]))
        target = json.loads(sys.argv[2])
        if not isinstance(target, list):
            raise ValueError("expected an array of coefficient arrays")
        equation = [coeffs(c) for c in target]
        replay(modulus, equation, list(generate(modulus, equation)))
    except (ValueError, ZeroDivisionError) as error:
        sys.exit(str(error))
