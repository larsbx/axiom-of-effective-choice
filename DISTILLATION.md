# When can an invariant root be computed?

For $z=3+2\sqrt 2$, the program returns the rational coordinates $(-1/2,1/2)$. For $z=\sqrt 2$, it proves that no square root is fixed by every field automorphism of $\mathbb C$ fixing $z$. Both inputs generate the same field. The difference is which element of that field must be squared to.

| Input $z$ | Minimal polynomial over $\mathbb Q$ | Exact result |
|---|---|---|
| $3+2\sqrt2$ | $X^2-6X+1$ | $(z-1)/2=1+\sqrt2$ |
| $3-2\sqrt2$ | $X^2-6X+1$ | $(z-1)/2=1-\sqrt2$ |
| $\sqrt2$ | $X^2-2$ | No invariant root |
| A putative quadratic with $t=3,n=2$ | $(X-1)(X-2)$ | Invalid quadratic presentation |

The second row explains the sign convention. An automorphism sending $\sqrt2$ to $-\sqrt2$ must send $1+\sqrt2$ to $1-\sqrt2$, which is negative. Picking a positive real root at both inputs would violate this law.

## What data does the selector use?

A minimal polynomial alone describes conjugates. The executable returns an expression in the distinguished generator, so it needs no numerical approximation or choice of an embedding. To interpret the expression as a particular complex number, supply $z$ satisfying the polynomial. All automorphisms here are field automorphisms, with no continuity assumption.

The [complex criterion from #3](ComplexAEC.lean) says a square root of $z$ fixed by its stabilizer exists exactly when $z$ is a square in $\mathbb Q(z)$. The unrestricted proof uses classical search. The executable **Exact.solve** takes rational $t,n$ with the convention $m(X)=X^2-tX+n$. It checks that the discriminant $t^2-4n$ is not a rational square. **valid_iff** proves that this test is equivalent to irreducibility. If $m(z)=0$, **minimal** identifies the accepted polynomial with the Mathlib minimal polynomial.

Every element of $\mathbb Q(z)$ now has unique coordinates $a+bz$. The proof of **coordinates** uses algebraicity to replace the generated field by the generated algebra, then closes the two-coordinate representation under sums and products. **atZ_injective** uses the fact that a rational linear relation with nonzero slope would make $z$ rational.

## Why do two probes suffice?

Reduction by $z^2=tz-n$ turns $(a+bz)^2=z$ into two rational equations,

$$
a^2-nb^2=0,\qquad 2ab+tb^2=1.
$$

The second equation forces $b\ne0$. Put $r=a/b$. It follows that

$$
r^2=n,\qquad b^2(2r+t)=1.
$$

Thus only two possible ratios need checking. For each sign of the candidate square root of $n$, the program constructs $b$ from $1/(2r+t)$ and checks the square of $(rb,b)$ by exact multiplication modulo $m$. It takes the first passing pair. Only one sign of $b$ is needed because changing both coordinates' signs preserves the square.

The helper **approx** takes integer square roots of the normalized numerator (clipped at zero) and denominator. It can return a candidate even for a nonsquare. **approx_eq** identifies this operation with Mathlib's rational square root. **Rat.exists_mul_self** guarantees exactness on squares. The final multiplication rejects spurious candidates. Lean's total division at zero cannot introduce a false hit, since $2r+t=0$ makes the second equation impossible.

For $t=6,n=1$, the first ratio $1$ requires $b^2=1/8$. The second ratio $-1$ gives $b=1/2$. The resulting expression has the checkable identity

$$
\left(\frac{X-1}{2}\right)^2-X=\frac{X^2-6X+1}{4}.
$$

For $t=0,n=-2$, the first equation would require $a^2+2b^2=0$, impossible when $b\ne0$. Complex square roots still exist. The obstruction concerns their invariance.

## What Lean proves

| Declaration | Guarantee |
|---|---|
| [ExactKernel](ExactKernel.lean) · **solve**, **search** | Total definitions. Search contains two conditionals and no unbounded enumeration. All arithmetic subroutines are total. |
| [ExactAEC](ExactAEC.lean) · **search_sound**, **search_complete**, **terminates** | Every hit squares to the generator. Any coordinate solution forces a hit. Every input has a specified outcome, with each hit among the two probes. |
| **selector**, **pick_spec** | A certified AEC solution on valid inputs with a coordinate solution. The existence proof is erased. The executable decision procedure needs no such proof as an argument. |
| [ExactComplex](ExactComplex.lean) · **sound**, **absent_iff**, **complete** | Given $m(z)=0$, a returned expression squares to $z$ and is fixed by its stabilizer. For valid $m$, absence is equivalent to failure of admissibility, and success is equivalent to existence of a fixed root. |
| **code_unique**, **natural** | For any field automorphism $e$, interpreting the same deterministic choice at $e(z)$ transports the answer at $z$, including failure. A valid code is unique even if the target is presented separately. |
| **positive_model**, **positive_value**, **negative_value**, **sqrt_two_cases** | The example proofs work for either $s^2=2$ and specialize to the positive real square root embedded in $\mathbb C$. |

Termination here means termination of Lean's total functions on finite inputs. No bound on integer bit complexity, runtime or memory is claimed.

## How far does this extend to polynomial roots?

Let $z$ be algebraic with monic minimal polynomial $m$. Write a target over $\mathbb Q(z)$ as $F(z,Y)$ by representing each coefficient with a rational polynomial in $z$. Assume $F(z,Y)$ is nonzero after specialization. A complex root $w$ is fixed by every automorphism fixing $z$ if and only if there are rational polynomials $r,q$ such that

$$
w=r(z),\qquad F(X,r(X))=m(X)q(X).
$$

[RootCertificates](RootCertificates.lean) proves this equivalence in **certificate_iff**. A root of the nonzero target is algebraic over $\mathbb Q(z)$. The fixed-field argument of #3 therefore puts a fixed root in $\mathbb Q(z)$. Algebraicity of $z$ gives a polynomial representative $r$. Minimality gives divisibility and hence the quotient $q$. Conversely, evaluating a checked identity at $z$ proves the equation, and rational expressions commute with field automorphisms. For this forward computation, **scan_sound** only requires $m(z)=0$.

A proof code consists of two coefficient lists $(r,q)$, constant term first. The checker performs polynomial multiplication, Horner substitution and a zero test with zero padding. **scan** traverses a finite list with **List.find?**. List recursion decreases the remaining input in every recursive operation. **scan_natural** uses identical rational data and candidate order at conjugate inputs. Reordering independently could select opposite signs. Naturality here concerns the marked generator and the same ordered menu, without asserting independence under arbitrary changes of primitive element.

**Certificate existence and finding a certificate are separate obligations.** The premise **Covers** says that each certifiable value has an accepted representative in the supplied menu. Under this premise and the algebraicity, minimality and nonzero hypotheses, **miss_iff** turns failure into a proof of absence. Without it the answer is unknown. The **truncated** and **quadratic** tests give an empty scan and a valid certificate for the very same positive input. For the zero target the producer chooses zero directly. The nonzero-target equivalence is not used there.

### Try the optional candidate producer

With Python and SymPy 1.14.0, build the proof module and generate a replay.

~~~bash
lake build RootCertificates
python candidates.py '[1,-6,1]' '[[0,-1],[],[1]]' > /tmp/Replay.lean
lake env lean /tmp/Replay.lean
lake env python test_candidates.py
~~~

The two arrays encode $m$ and the coefficients of $Y^2-X$ in ascending powers of $Y$. Enter fractions as quoted strings. The program factors over the exact number field, extracts roots of linear factors, orders their reduced rational coordinates independently of embeddings, and uses polynomial division to propose quotients. Lean rechecks the generated finite scan by kernel reduction. Compare the emitted rational input with the intended one when using an external producer.

The optional Python implementation has no Lean proof of input translation, factorization completeness, ordering or termination. An empty result from **candidates.py** remains unknown even if a factorization routine reports no linear factors. A complete general decision procedure would need a certified root-covering algorithm, for example verified factorization with an irreducibility certificate for each remaining nonlinear factor. Merely multiplying proposed factors back together would leave this gap.

## When can a failed scan prove absence?

For $z^2=2$, no expression in $\mathbb Q(z)$ can square to $z$. The general checker can establish this with the identity

$$
Y^4-2=(Y^2-X)(Y^2+X)+(X^2-2).
$$

Put $X=z$. Any root of the target $Y^2-z$ would satisfy $Y^4-2$. That quartic is Eisenstein at 2, so each of its roots has degree four over the rationals. The degree of any element of $\mathbb Q(z)$ divides two. The empty list of candidates is therefore complete. The earlier quadratic selector proved the same conclusion by two rational probes.

A more demanding example is $(Y-z)^2(Y^2-z)$. Here $z$ is the only invariant root, with multiplicity two. Multiplying the displayed identity by $(Y-X)^2$ explains both occurrences of the linear factor in the certificate. Dropping one breaks the particular identity being checked.

### The certificate checked by Lean

Write $K=\mathbb Q(z)$ and let $m$ be the monic minimal polynomial of the algebraic generator $z$. Use $d=\deg m$. The proposed list consists of pairs $(r_i,q_i)$ satisfying the previous local identity $F(X,r_i(X))=m(X)q_i(X)$. Set

$$
L(X,Y)=\prod_i (Y-r_i(X)).
$$

The remaining data are two rational bivariate polynomials $H,R$ and a list of monic integer polynomials $B_j$ with rational polynomial shifts $s_j(X)$. For each $B_j$, the checker verifies a prime, divisibility of the lower coefficients by that prime, nondivisibility of the constant by its square, positive degree, and $\deg B_j\nmid d$. Finally it checks the identity in $\mathbb Q[X,Y]$

$$
L(X,Y)\prod_j B_j(Y+s_j(X))=F(X,Y)H(X,Y)+m(X)R(X,Y).
$$

The direction of divisibility matters. On setting $X=z$, the target divides the product. A missing root cannot be hidden in the multiplier $H$.

By Eisenstein and Gauss, $B_j$ is irreducible over $\mathbb Q$. If $w\in K$, then $w+s_j(z)$ lies in $K$. Its minimal polynomial has degree dividing $d$ by the tower law. Thus each excluded factor is nonzero on $K$. At a field root of the target, the identity forces $L(z,w)=0$, so some checked candidate represents $w$. This derives the previous **Covers** premise without trusting the program which proposed the list.

For a nonzero target the fixed-field result of #3 identifies the invariant roots with the field roots. On a verified miss the specialized target is automatically nonzero, since otherwise zero would have been a field root. A local hit still works on the zero target.

| Lean declaration | What it establishes |
|---|---|
| **block_irreducible**, **degree_divides**, **block_nonzero** | The prime test and the exact degree obstruction in the marked field. |
| **same_sound**, **ev_translate**, **ev_mul** | The executable coefficient comparisons, shifts and products have the asserted complex semantics. |
| **cover_field**, **verified_covers** | Every field root has a checked representative in the given list. |
| **covered_miss_iff**, **resolve_absent** | On a verified cover, a miss is equivalent to no invariant root. Every absence verdict is sound under the generator hypotheses. |
| **resolve_found**, **resolve_natural**, **resolve_complete** | A hit is valid whenever $m(z)=0$. Interpreted values commute with automorphisms on the same input data. An accepted cover rules out the unknown verdict. |
| **sqrt_two_exclusion** | The quartic example discharges the generator hypotheses directly for either conjugate of $\sqrt2$. |

**Input boundary.** The public mathematical conclusion about absence assumes a genuine minimal polynomial. The general Lean checker takes the lower coefficients of this monic polynomial, in increasing order. It does not certify arbitrary input minimality. Giving a reducible annihilator can give a wrong field degree. For example $X(X^2-2)$ annihilates $\sqrt2$ yet its degree is three. The degree-two polynomial $Y^2-2$ has roots in the actual field even though two does not divide three. The optional Python reader rejects reducible inputs, and the standalone quadratic algorithm proves its own validity test.

**Output boundary.** The marked input, coefficients and ordered candidate list are retained under transport. Reordering the list can change the selected sign. The first passing local certificate wins even if a separate coverage proof fails. A failed scan with missing or rejected coverage evidence returns **unknown**. Repeated entries establish multiplicity in a product and do not imply distinct roots.

### Producing and replaying a cover

The optional Python program first extracts linear factors with multiplicity over the exact number field. It then tries rational shifts and factors a resultant of the remaining polynomial with the minimal polynomial. It proposes Eisenstein witnesses, divides the product by the original target in $K[Y]$ to obtain $H$, and computes the correction $R$ over $\mathbb Q[X,Y]$. The verifier checks only the final identities and arithmetic conditions. It does not need to trust a resultant or a factorization routine.

~~~bash
lake build Coverage
python coverage_producer.py '[-2,0,1]' '[[0,-1],[],[1]]' > /tmp/CoverReplay.lean
lake env lean /tmp/CoverReplay.lean
python test_coverage.py
~~~

The command-line producer accepts the **full** monic input, including the final 1. Its output removes that 1 for the Lean interface. All coefficient arrays are constant term first. The inner lists encode polynomials in $X$, and the outer list indexes powers of $Y$. Use integers or quoted rational fractions. Compare the emitted data against the intended input. The generated equality is a computation on those codes. The general theorem requires the semantic hypotheses above.

### What remains open

The checker terminates by structural recursion over finite lists and total arithmetic. The untrusted producer has no formal termination or coverage guarantee. A finite shift search and an Eisenstein test can miss genuine exclusions. The supplied search for $Y^2-3$ over $\mathbb Q(\sqrt2)$ illustrates an unknown result. The degree of $Y^2-3$ divides two, which is a necessary condition for membership and does not imply membership.

There is a route to a more general certificate format. The following argument is mathematical, with no Lean completeness claim. For a root $w\notin K$, choose rational $c$ so $w+cz$ generates $\mathbb Q(w,z)$ over $\mathbb Q$. Such a $c$ exists by the [primitive element argument for separable extensions](https://kconrad.math.uconn.edu/blurbs/galoistheory/separable1.pdf). In fact distinct embeddings can collide on $w+cz$ for at most one $c$ per pair. This generator has degree strictly larger than $d$. Its rational minimal polynomial, evaluated at $Y+cz$, is an exclusion of the required kind if arbitrary rational irreducibility proofs are admitted. Repeating these exclusions and the field-root linear factors with adequate multiplicities yields a product divisible by the target in $K[Y]$. Lifting the quotient gives $H$, and coefficientwise divisibility by $m$ gives $R$. A complete implementation would need a broader rational irreducibility verifier and a terminating construction of these witnesses. The current executable accepts only the Eisenstein fragment.

## What the audit shows

The base is [#3 at 80823d7](https://github.com/larsbx/axiom-of-effective-choice/commit/80823d7f7342e4037462d83ac75901630777f763). The Lean 4.36.0 and Mathlib pins are unchanged. The old 56 declarations retain their receipts.

| Additional audit | Declarations | Transitive dependencies |
|---|---:|---|
| [Program and controls](kernel-axiom-audit.txt) | 26 project + 5 library probes | Five use no axioms. One uses only propext and Quot.sound. The other 25 use all three standard axioms below. |
| [AEC proofs](exact-axiom-audit.txt) | 14 | All three |
| [Complex interpretation](exact-complex-axiom-audit.txt) | 26 | All three |
| [Polynomial certificates](polynomial-axiom-audit.txt) | 17 | All three |

The three dependencies are **propext**, **Classical.choice** and **Quot.sound**. Even in the module importing only Std, the probes for **Rat.mul**, **Rat.add**, **Rat.div** and **mkRat** report all three. **Nat.sqrt** reports none. Executability and absence of choice from the transitive proof graph are different claims. No new axiom, admitted proof or native evaluation axiom is required. The command-line parser and Python producer are exercised separately from these theorem statements.

### Coverage audit and test boundary

The coverage extension adds 75 checked declarations. The [arithmetic and result codes](cover-kernel-axiom-audit.txt) account for 12, the [main proof](coverage-axiom-audit.txt) for 23, the [generated examples](cover-fixtures-axiom-audit.txt) for 26, and the [controls](cover-controls-axiom-audit.txt) for 14. Together the ten receipts cover 219 declarations, including the five standard library probes. Of the new entries, **monicCode** uses only propext and Quot.sound. The other 74 use all three standard dependencies. There is no added axiom or native decision oracle.

Lean checks 14 example verdicts and 12 successful cover checks by kernel reduction. The 14 controls include altered multipliers, altered corrections, missing signs, lost multiplicity, invalid primes, wrong shifts, a degree that divides the field degree, and a surviving valid local hit. Two examples deliberately have no cover. One returns zero on the identically zero equation and one remains unknown.

The optional command **python check_coverage.py** checks exact polynomial identities independently of the Lean implementation. It adds 36 targets of the form $(Y-X)^k(Y^2-X)$ for $m=X^d-p$, with $d$ from 2 through 5, $p$ in $\{2,3,5\}$ and $k$ from 0 through 2. The 50 targets gave 48 accepted covers, and all 240 altered certificates were rejected in the computational check. These extra computations give no general guarantee of producer completeness.
