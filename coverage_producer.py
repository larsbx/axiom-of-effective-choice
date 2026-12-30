"""Propose a root cover. Only the Lean checks can certify the output."""
import json
import sys
from dataclasses import dataclass

import sympy as S

from candidates import X, Y, coeffs, generate, poly


def row(expr, x=X):
    q = S.Poly(expr, x, domain=S.QQ)
    return [] if q.is_zero else q.all_coeffs()[::-1]


def rows(expr):
    return [row(a) for a in row_y(expr)]


def row_y(expr):
    return S.Poly(expr, Y).all_coeffs()[::-1] if expr != 0 else []


def expression(p):
    return sum((poly(c).as_expr() * Y**i for i, c in enumerate(p)), S.Integer(0))


@dataclass
class Proposal:
    menu: list
    blocks: list
    multiplier: list
    correction: list


def eisenstein(f, n):
    """Try small integer translations. The leading 1 is implicit."""
    if n % f.degree() == 0:
        return None
    for j in [0, 1, -1, 2, -2, 3, -3]:
        translated = row(f.as_expr().subs(Y, Y-j), Y)
        low = translated[:-1]
        if translated[-1] != 1 or any(not a.is_Integer for a in low):
            continue
        for prime in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
            if low[0] % (prime**2) and all(a % prime == 0 for a in low):
                return prime, low, j
    return None


def propose(m, p):
    """Use a resultant to propose rational polynomials excluding residual roots."""
    candidates = list(generate(m, p))
    f = poly(m)
    n = f.degree()
    if n == 1:
        K, alpha = S.QQ, S.QQ.convert(-m[0])
    else:
        K = S.QQ.alg_field_from_poly(f, alias="a")
        alpha = K.unit

    def embed(q):
        a = K.zero
        for c in reversed(q):
            a = a * alpha + K.convert(c)
        return a

    def lift(a):
        return K.to_sympy(a) if n == 1 else poly([S.Rational(c) for c in a.to_list()[::-1]]).as_expr()

    def over_field(q):
        return S.Poly.from_list([embed(c) for c in reversed(q)] or [K.zero], Y, domain=K)

    def expand(g):
        return sum((lift(a) * Y**i for i, a in enumerate(reversed(g.rep.to_list()))), S.Integer(0))

    target = over_field(p)
    if target.is_zero:
        return candidates, None
    # Repeated factors need repeated entries in the product certificate.
    linear = S.Integer(1)
    menu = []
    rem = target
    for c in candidates:
        factor = over_field([[-a for a in c[0]], [1]])
        while rem.degree() > 0 and rem.rem(factor).is_zero:
            rem = rem.exquo(factor)
            linear *= Y - poly(c[0]).as_expr()
            menu.append(c)

    for slope in [0, 1, -1, 2, -2]:
        prod = linear
        blocks = []
        if rem.degree() > 0:
            shifted = expand(rem).subs(Y, Y-slope*X)
            resultant = S.resultant(f.as_expr(), shifted, X)
            factors = S.Poly(resultant, Y, domain=S.QQ).factor_list()[1]
            for factor, mult in factors:
                rec = eisenstein(factor.monic(), n)
                if rec is None:
                    break
                prime, low, j = rec
                # Redundant powers can be dropped when testing divisibility below.
                for _ in range(mult):
                    if over_field(rows(S.expand(prod))).rem(target).is_zero:
                        break
                    blocks.append((prime, low, row(j + slope*X)))
                    prod *= factor.monic().as_expr().subs(Y, Y+slope*X)
        h, r = over_field(rows(S.expand(prod))).div(target)
        if not r.is_zero:
            continue
        h_expr = expand(h)
        difference = S.expand(prod - expression(p)*h_expr)
        correction = [row(S.Poly(a, X, domain=S.QQ).exquo(f).as_expr())
                      for a in row_y(difference)]
        return candidates, Proposal(menu, blocks, rows(h_expr), correction)
    return candidates, None


def emit(m, p, tag="receipt"):
    candidates, proof = propose(m, p)
    menu = candidates if proof is None else proof.menu
    cert = "none"
    params = f"{m[:-1]} {p} {menu}"
    if proof is not None:
        items = ", ".join(f"⟨{prime}, {l}, {shift}⟩" for prime, l, shift in proof.blocks)
        payload = f"⟨[{items}], {proof.multiplier}, {proof.correction}⟩"
        cert = f"(some {tag}Proof)"
        print(f"def {tag}Proof : CoverProof := {payload}")
        print(f"theorem {tag}Cover : verifyCover {params} {tag}Proof = true := by decide +kernel")
        print(f"#print axioms {tag}Cover")
    verdict = f".found {menu[0]}" if menu else ".unknown" if proof is None else ".absent"
    print(f"theorem {tag} : resolve {params} {cert} = {verdict} := by decide +kernel")
    print(f"#print axioms {tag}")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: coverage_producer.py MINIMAL_POLYNOMIAL OUTER_COEFFICIENTS")
    try:
        modulus = coeffs(json.loads(sys.argv[1]))
        target = json.loads(sys.argv[2])
        if not isinstance(target, list):
            raise ValueError("expected an array of coefficient arrays")
        data = [coeffs(c) for c in target]
        print("import Coverage\nopen AEC.RootCert\nset_option maxHeartbeats 2000000")
        emit(modulus, data)
    except (ValueError, ZeroDivisionError) as error:
        sys.exit(str(error))
