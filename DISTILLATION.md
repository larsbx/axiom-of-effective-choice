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

The optional Python implementation has no Lean proof of input translation, factorization completeness, ordering or termination. An empty result from **candidates.py** remains unknown even if a factorization routine reports no linear factors. The [general Lean search](#how-can-we-certify-every-algebraic-input) below supplies a separate, certified fallback.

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

**Input boundary.** The public mathematical conclusion about absence assumes a genuine minimal polynomial. The Eisenstein checker takes the lower coefficients of this monic polynomial, in increasing order. It does not certify arbitrary input minimality. Giving a reducible annihilator can give a wrong field degree. For example $X(X^2-2)$ annihilates $\sqrt2$ yet its degree is three. The degree-two polynomial $Y^2-2$ has roots in the actual field even though two does not divide three. The optional Python reader rejects reducible inputs, and the standalone quadratic algorithm proves its own validity test.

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

## How can we certify every algebraic input?

The finite Eisenstein search in [#4](https://github.com/larsbx/axiom-of-effective-choice/pull/4) leaves $Y^2-3$ over $K=\mathbb Q(\sqrt2)$ unknown. Degree two divides $[K:\mathbb Q]=2$, so degree alone cannot exclude $\sqrt3$. Shift the root by the marked generator. For $w^2=3$ and $z^2=2$, the sum $w+z$ satisfies

$$
B(T)=T^4-10T^2+1.
$$

Indeed $((w+z)^2-5)^2=4w^2z^2=24$. Once we certify that $B$ is irreducible, its degree four excludes $w+z$ from $K$. Consequently $w$ also lies outside $K$. The exact identity checked in [the replay](GeneralReplay.lean) is

$$
B(Y+X)=(Y^2-3)(Y^2+4XY+6X^2-7)+(X^2-2)(X^2+4XY+10).
$$

The empty menu therefore proves absence. The same idea works for all nonzero targets, including ones with repeated factors or with a mixture of field roots and roots outside $K$.

### Why a rational shift always exists

Let $w$ be any root of a nonzero target over $K$. Then $w$ is algebraic over $\mathbb Q$, since $K/\mathbb Q$ is finite. For conjugates $w',z'$ with $z'\ne z$, the equality $w'+cz'=w+cz$ forbids just one value of $c$ if we want the sum to distinguish the two pairs. Avoid the finite set of ratios $-(w'-w)/(z'-z)$ using a rational $c$. Every automorphism fixing the sum then fixes $z$ and hence $w$. The algebraic fixed-field theorem from #3 puts both elements in $\mathbb Q(w+cz)$.

[PrimitiveShift.lean](PrimitiveShift.lean) proves **primitive_shift_eq**, the equality $\mathbb Q(w+cz)=\mathbb Q(w,z)$. If $w\notin K$, this is a strict extension of $K$. **shift_degree** shows that the minimal polynomial of the sum has degree strictly greater than $d$. The new checker uses this strict inequality. The more permissive nondivisibility test in the Eisenstein checker remains sound.

### What verifies rational irreducibility?

[Kronecker.lean](Kronecker.lean) takes a rational polynomial $P$, an integer coefficient list for $A$, a nonzero rational $a$ and distinct integers $x_i$. It checks $A=aP$, positive degree, nonzero sample values and at least as many points as the length of the integer list minus one. Trailing zeros can only increase that requirement.

If $A=GH$ with both factors of positive degree in $\mathbb Z[T]$, then both degrees are smaller than the sample count. At each $x_i$, the value of either factor is a signed divisor of $A(x_i)$. For each possible first value $v$, the algorithm replaces every remaining possible value $b$ at $y$ by $(b-v)/(y-x_1)$. It recurses and reconstructs $v+(T-x_1)Q$. **interpolate_complete** proves this enumerates every polynomial of the required degree matching the allowed values. The checker keeps positive-degree integral candidates and rejects if any pair multiplies back to $A$.

Gauss's lemma applied to the primitive part of $A$ justifies the passage from a rational factorization to an integer one, including nonunit content. Conversely a rationally irreducible polynomial cannot have such a pair. Denominators can always be cleared and a nonzero polynomial has only finitely many integer roots. Together **kronecker_sound** and **kronecker_complete** prove

$$
\operatorname{Irreducible}(P)\quad\Longleftrightarrow\quad
\exists s,\ \mathrm{kronecker}(P,s)=\mathrm{true}.
$$

One failed witness proves nothing about reducibility. **RootCert.valid_iff** also lets this checker establish that the proposed monic input is a minimal polynomial of some algebraic generator. Interpreting the output at a specified $z$ still requires the corresponding minimal-polynomial equality.

### From one root to a complete cover

[GeneralCover.lean](GeneralCover.lean) proves **general_complete** by induction over irreducible factors of $F(z,Y)$. Choose a complex root $w$ of the current factor $f$.

- If $w\in K$, use a local certificate for the original target and include its linear factor.
- Otherwise, include $B(Y+cz)$ for the shift above and certify the rational minimal polynomial $B$ with a Kronecker witness.

In both cases the chosen polynomial vanishes at $w$. The minimal polynomial over $K$ is associated to $f$, so $f$ divides the chosen polynomial. Multiplying the divisibilities at each induction step preserves multiplicity. The unit case uses an empty product. The resulting product is a multiple of $F(z,Y)$ in $K[Y]$.

**equation_surjective** lifts the quotient to a bivariate rational code $H$. Each coefficient of the product minus $FH$ vanishes at $z$. **lift_correction** divides each coefficient by $m$ to obtain $R$. This supplies all the data tested by **verifyGeneral**. In the other direction **general_field** proves that every field root occurs on any accepted menu. The new proof uses the same exact coefficient arithmetic and local check as #4.

### What terminates and what remains costly?

[Generate.lean](Generate.lean) implements two searches. Both try the finite ordered hints and then enumerate all finite evidence via Mathlib's **Encodable** instances. Surjectivity supplies a finite index for each witness. **Nat.find** uses the decidable Boolean test and a proof of existence. The proof is erased at runtime. No factorization oracle or bound on shifts is assumed.

| Entry point | Required proof | Guarantee |
|---|---|---|
| **generateCover** | A valid marked presentation with nonzero specialized target | **cover_terminates** and **generated_cover_ok** give an accepted full cover. |
| **generate**, **select** | A valid monic presentation | **terminates** and **generated_ok** give a checked local hit or a checked cover. The zero equation admits a local certificate for zero. |
| **select_sound**, **select_absent_iff** | Interpret the marked input at $z$ with the stated minimal polynomial and algebraicity | A hit is a fixed root. Absence is equivalent to nonexistence of a fixed root. |
| **select_natural** | Same rational codes and ordered hints | Interpreting the selected expression commutes with every field automorphism of $\mathbb C$. |

The fallback closes the existence and termination gap for these Lean interfaces. Its enumeration index can be enormous, and the interpolation tree can grow exponentially. The [accelerated search](#how-can-we-find-certificates-efficiently) computes its own proposals before resorting to enumeration. Hints can change which root wins. The proofs provide no time or memory bound suitable for deployment. The optional Python producer still searches only the earlier fragment. Its parser, factorization routine and stopping behavior remain outside the proof.

## How can we find certificates efficiently?

For $Y^2-3$ over $\mathbb Q(\sqrt2)$ the previous replay supplied the entire shifted quartic, its proof of irreducibility, the multiplier and the correction. The new generator takes only the two lists $[-2,0]$ and $[[-3],[],[1]]$ and a search budget. With shift zero it finds $T^2-3$, whose degree is too small to exclude a field root. With shift one it recovers $T^4-10T^2+1$, chooses the sample points $0,2,-2,4$ and computes both quotients. **generated_shift** checks the successful path by kernel reduction with sampling radius four.

### What does the generator compute?

[FastProposal.lean](FastProposal.lean) first tries cheap local roots. For a monic linear target it reads off the negative constant. For other targets it tries zero, both signs of one and the generator, plus the quadratic square-root probe when available. It substitutes each expression into the target and divides by $m$ to compute its certificate. **byMonic_spec** proves the division identity and remainder bound. **local_complete** says that for any fixed expression this computed quotient passes exactly when some quotient passes. **linear_fast** proves success for every target encoded as $[a,[1]]$ with quick probes enabled.

For a full cover the algorithm works over $K=\mathbb Q[X]/(m)$. Its [exact arithmetic](FastArithmetic.lean) uses the extended Euclidean algorithm for inverses. After normalization it tries a gcd with the derivative to separate repeated factors. On a remaining factor $f$, put $T=Y+cX$ in $K[Y]/(f)$. This algebra has rational dimension $D=d\deg f$. Flatten each power of $T$ into rational coordinates and use elimination to look for a dependence among $1,T,\ldots,T^D$. Keeping the same row operations on the formal powers produces a candidate relation $B(T)$.

After clearing denominators, the generator ranks nonroot integer points by their signed divisor counts. It tries to find a smaller rational factor $A$ using interpolation at $\lfloor\deg B/2\rfloor+1$ points and checks division. A proper gcd with $A(Y+cX)$ splits $f$ into smaller problems. A relation of degree greater than $d$ with no split supplies a proposed exclusion. The routine reconstructs $H$ by division in $K[Y]$ and recovers $R$ coefficient by coefficient. Only the original **verifyGeneral** check can accept that cover, including the full Kronecker test on each exclusion.

### What if the budget runs out?

The defaults allow dimension 12, shifts $0,1,-1,2,-2$, samples in $[-8,8]$ of absolute value at most 2,048 after evaluation, and a product of signed divisor counts at most 4,096 per grid. These are limits on particular operations. The pairwise verification cost, coefficient growth and total running time have no such bound.

| Lean interface | Meaning |
|---|---|
| **Fast.evidence?**, **Fast.cover?** | Return only checked evidence. A miss carries no absence claim. |
| **Fast.generate**, **Fast.generateCover** | Return the checked result immediately or run the corresponding unhinted #5 search. The former requires **Valid**, the latter **NonzeroInput**. |
| **Fast.select** | Interpret the result as a local certificate or a proved absence under the same generator hypotheses as #5. |

[FastGenerate.lean](FastGenerate.lean) proves **generated_ok**, **generated_covers**, **select_sound** and **select_absent_iff**. The accelerated program and any #5 hint order agree on absence by **absence_agrees**. They can choose different roots. **select_natural** proves automorphism invariance for a fixed budget and rational input by transporting the returned expression. The search uses no ordering of complex roots.

The bounded proposal routines are total Lean programs. The acceptance proofs rely on verified certificates. There is no claim that the elimination, gcd or splitting heuristics always find a cover. For #6, completeness comes from the exhaustive fallback. The [adaptive generator](#how-can-we-avoid-enumerating-proofs) below proves termination independently.

### How did it compare with exhaustive generation?

[FastBench.lean](FastBench.lean) runs the same input through the accelerator and the unhinted #5 generator. The **both-roots** case asks both generators for a full cover. The other cases ask for evidence sufficient to decide existence. No case supplies any part of a certificate. All 13 returned checked evidence from the bounded accelerator. Four exhaustive searches finished. Nine ran through the first 8,192 trials without a hit.

The [recorded run](fast-benchmark.csv) used Lean 4.36.0 under **lean --run** on a shared Linux x86-64 host reporting AMD EPYC 9V74. Times are medians of five alternating-order measurements in milliseconds, rounded here. The driver checks the fast proposal and probes the fallback prefix before timing. It times generation, including the acceptance tests, then checks the returned evidence and expected verdict outside the timer. It excludes startup and compilation. Short timings can vary substantially between runs.

| Target | Fast result | Fast ms | #5 trials | #5 ms | #5 status |
|---|---|---:|---:|---:|---|
| $0$ | Found | 0.006 | 1 | 0.012 | Finished |
| $Y+1$ | Found | 0.047 | 365 | 10.583 | Finished |
| $Y^2-1$ | Found | 0.080 | 365 | 7.596 | Finished |
| $Y-1$ | Found | 0.049 | 6,613 | 127.615 | Finished |
| $Y-X$ | Found | 0.065 | 8,192 | 141.070 | Capped |
| $Y^2-X$ at $3+2\sqrt2$ | Found | 0.246 | 8,192 | 150.299 | Capped |
| $Y^2-X$ at $\sqrt2$ | Absent | 8.555 | 8,192 | 157.001 | Capped |
| $Y^2-3$ | Absent | 10.683 | 8,192 | 175.357 | Capped |
| $Y^2-X$ at $\sqrt[3]2$ | Absent | 140.713 | 8,192 | 145.387 | Capped |
| $XY+X-1$ | Found | 0.575 | 8,192 | 127.764 | Capped |
| $(Y^2-3)^2$ | Absent | 40.306 | 8,192 | 200.248 | Capped |
| $(Y-X-2)(Y^2-3)$ | Found | 23.261 | 8,192 | 184.660 | Capped |
| $Y^2-2$ (both roots) | Both found | 2.661 | 8,192 | 189.109 | Capped |

The default generator is $X=\sqrt2$ except where indicated. For finished cases the timer runs the original **generate**. For capped cases the last timing covers only the measured prefix. **bounded_spec** and **bounded_cover_spec** prove the prefix returns exactly the first unhinted certificate if its index is below the cap. Otherwise the first acceptable index is at least the cap. No completion time, absence conclusion or speedup ratio follows from a capped timing. The cubic example illustrates the cost of certifying a degree-six exclusion even on small inputs.

~~~bash
lake build FastControls
lake env lean -j2 --run FastBench.lean --bench
~~~

CI uses the same driver without **--bench**, with 32 prefix trials and a single timing per case. It also checks the 364 versus 365 trial boundary, forces a real fallback, rejects missing multipliers, checks repeated factors and exercises budget misses. Timings are observational and have no pass threshold.

## How can we avoid enumerating proofs?

Consider the seven distinct roots $X+2,\ldots,X+8$ over $X^2=2$. The target
$\prod_{j=2}^8(Y-X-j)$ has rational algebra dimension 14. The default
accelerator stops at 12. In round 2 the adaptive selector checks the
coordinates $(2,1)$, divides the substituted target by $m$ and returns a
local certificate. It needs no information about the other six roots.
A negative answer requires a stronger argument.

**Completeness theorem.** Let $m$ be a monic minimal polynomial of an
algebraic marked element $z$, let $K=\mathbb Q(z)$, and put $d=\deg m$.
For every finite rational coefficient code $F(X,Y)$,
[Adaptive.generate](AdaptiveGenerate.lean) terminates with accepted
evidence. **Adaptive.select** returns an expression for a root fixed by
every automorphism fixing $z$, or returns **none** exactly when there is
no such root. For $F(z,Y)\ne0$, **Adaptive.generateCover** terminates
with a checked cover of all field roots. The zero polynomial explains
the extra hypothesis. Every field element is then a root, so a finite
list cannot cover them all. The selector can still return zero.

The assumptions are **Valid low** for evidence and **NonzeroInput low p**
for a cover. The proofs require no hints, successful factorization
heuristic or guessed resource limit. For fixed input codes,
**select_natural** transports the answer along every field automorphism
of $\mathbb C$. The order of the search can affect which root is chosen.
All computations use rational or integer data. The complex numbers in the
proof specify the meaning of those data.

### What grows on a miss?

Round zero tries the #6 defaults. Later rounds admit the full input
dimension, add rational shifts, increase the sampling radius and double
the height and interpolation limits after their initial increase.
The adaptive functions call only the bounded **Fast.evidence?** or
**Fast.cover?**. A failed proposal leaves the arithmetic search available
in that same round. The selector first checks for a local hit in the
current coordinate grid. A miss from **round** or **coverRound** means
unknown. Only a verified cover with an empty successful scan proves absence.

The independent [arithmetic search](AdaptiveCover.lean) has two indices.
In round $k$ it tries batches $i=0,\ldots,k$. Batch $i$ constructs a
product of linear factors and exclusions. To prove that this product
covers the roots, it solves for two polynomials $H,R$ in the identity

$$
L(X,Y)E(X,Y)=F(X,Y)H(X,Y)+m(X)R(X,Y).
$$

Each exponent in $H,R$ is bounded strictly by $k+3i$. Keeping $i$ fixed
lets the solver try arbitrarily large quotient spaces for the **same**
product. Growing the product and the quotient space together without
revisiting old batches would leave a gap in the termination proof.

### Why must a batch work?

1. **Field roots have bounded coordinate length.** Reduce a polynomial
   representing a field root modulo $m$. Its remainder has at most $d$
   coefficients. Batch $i$ tries these coordinates with numerator magnitude
   at most $i$ and positive denominator at most $i$. Every fixed tuple
   appears from some batch onward. **eventually_hit** proves that monic
   division then computes an accepted local certificate.
2. **Every fixed shift eventually gives a relation.** For $T=Y+cX$,
   [Relations.lean](Relations.lean) solves for a power of $T$ in the span
   of lower powers and monomial multiples of $F,m$. A monic relation exists
   by multiplying rational minimal polynomials of shifted roots with
   multiplicities. That existence argument is proof-only. The executable
   tries degrees through $i$ and finite sets of multiples. **relation_exists**
   and **relation_spec** ensure eventual success and a nonzero relation
   vanishing at every shifted root. The relation can change across batches.
3. **Outside roots yield an exclusion.** For $w\notin K$ the primitive
   shift theorem gives a rational $c$ with
   $\deg_{\mathbb Q}(w+cz)>d$. Batch $i$ includes zero and shifts of
   height at most $\lfloor i/4\rfloor$. Once the shift and a relation
   are available, the minimal polynomial of $w+cz$ divides that relation.
   [RationalFactors.lean](RationalFactors.lean) clears denominators and
   interpolates on distinct integer nonroots. Gauss's lemma supplies an
   integral divisor and a complementary factor. Both occur in the finite
   grid. **factors_complete** proves recovery of the normalized factor
   and a passing Kronecker witness even for a reducible relation.
4. **Multiplicity and both quotients are covered.** **eventually_factor**
   gives eventual divisibility by each irreducible factor of $F(z,Y)$.
   **eventually_divides** uses $i$ copies of a batch to accommodate repeated
   factors. Fix a sufficiently large batch. Divisibility in $K[Y]$ lifts
   to the displayed identity. In [SpanSolve.lean](SpanSolve.lean),
   **eventually_mem** puts its finite multipliers in the column span for
   every sufficiently large bound. **solve_zero** and **solve_keeps**
   justify elimination and the accompanying row operations that recover
   $H,R$. The original **verifyGeneral** checks the entire result.

Thus **arithmetic_complete** works even if every speculative proposal
fails. **first** uses the least successful round as a decreasing proof
measure and returns the computed evidence directly. The executable never
decodes arbitrary proof objects. It still searches finite grids of field
values, shifts and integer divisor values. These grids can grow rapidly,
especially for large field degrees or many signed divisors. The theorem
gives eventual success without a practical worst-case time or memory bound.

### How hard were the new tests?

[AdaptiveBench.lean](AdaptiveBench.lean) checks that the #6 default
proposal misses each of the first nine cases and that no earlier adaptive
round succeeds. The [recorded run](adaptive-benchmark.csv) uses Lean
4.36.0 under **lean --run** on a shared Linux x86-64 AMD EPYC 9V74 host.
Values are medians of five alternating-order runs in milliseconds. The
timer includes generation and its internal checks. Startup, preflight
and the separate check of the returned evidence and verdict are excluded.
Unless indicated otherwise $X^2=2$.

| Target | Answer | First round and route | Adaptive ms | First 8,192 #5 trials ms |
|---|---|---|---:|---:|
| $(Y-X-2)^8$ | Found | 1, widened | 7.61 | 150.59 |
| $(Y^2-3)^4$ | Absent | 1, widened | 89.87 | 150.64 |
| $(Y-X-2)^5(Y^2-3)$ | Found | 1, widened | 43.13 | 141.07 |
| $(XY+X-1)^7$ | Found | 1, widened | 9.14 | 146.37 |
| $(Y-X-2)^5$ with $X^3=2$ | Found | 1, widened | 3.41 | 127.65 |
| $(Y^2-X)^5$ | Absent | 1, widened | 92.33 | 165.04 |
| $(Y^3-X)^3$ | Absent | 1, widened | 1,116.51 | 160.46 |
| $\prod_{j=2}^8(Y-X-j)$ | Found | 2, coordinates | 96.98 | 140.95 |
| $Y^2-311$ | Absent | 3, widened | 112.53 | 99.30 |

All nine exhaustive prefixes ended without evidence. These measurements
give no completion times or speedup ratios for #5. Two adaptive runs took
longer than that prefix. The slowest case required a repeated degree-six
exclusion. The distinct-root case returned a local hit after the widened
proposal also missed.

Two additional rows time **arithmetic** directly with the accelerator
bypassed. It covered $Y^2-2$ over $\mathbb Q(\sqrt2)$ at stage 1 in
2.25 ms and excluded $Y^2+1$ over $\mathbb Q$ with $m=X$ at stage 2 in
46.51 ms. The driver rejects a deleted multiplier for both covers.
CI runs one repetition with 32 baseline trials and no timing threshold.

## How can we avoid both Cartesian grids?

For $F=Y^{32}-X$ and $m=X^2-2$, raising a putative root to the
64th power gives 2. Eisenstein at 2 makes $T^{64}-2$ irreducible.
A degree-64 element cannot belong to a quadratic field. The
[direct generator](Direct.lean) discovers the relation from the input
and checks the divisibility identity. No root coordinates or interpolation
values need to be guessed.

**Result.** For a valid marked minimal polynomial, **Radix.select** terminates
and returns a checked expression for a fixed root exactly when one exists.
**select_sound**, **select_absent_iff** and **select_natural** use the
same interpretation at $z$ as #7. The returned expression commutes with
every field automorphism of $\mathbb C$ acting on the marked generator.
For a nonzero specialization, **Radix.generateCover** covers every root in
$K=\mathbb Q(z)$. The proof of coverage is attached to the algorithm.
An arbitrary list copied from elsewhere has no such guarantee.

### Which inputs can finish early?

A repeated linear factor has its root at the mean of the roots counted
with multiplicity. Try this value from the two highest normalized coefficients,
then the existing cheap probes. For an exclusion, divide by a proposed
derivative gcd, seek one unshifted relation on the quotient, and try
eleven small Eisenstein primes. Repeat the proposed block according to
the degree ratio and reconstruct the multiplier and correction. The full
**verifyCover** check protects against wrong multiplicities, bad
normalization and failed factorization heuristics. Finally try $X+j$
for a short interval of integers $j$. Every local hit passes **check**.

If these tests miss, a zero specialization still admits the local
expression zero. Failure of that last check supplies the nonzero
hypothesis for the complete branch.

### How can one integer evaluation replace an interpolation grid?

Fix a shift $c$ and find a nonzero rational annihilator $A$ of $Y+cX$
using the proved elimination routine from #7. Clear denominators to get
an integer polynomial $L$ with coefficient list length $s$. In
[Radix.lean](Radix.lean) put

$$
H = 2^s \sum_i |L_i|, \qquad b=2H+1.
$$

Mignotte's coefficient bound and the Mahler measure estimate in Mathlib
give $|g_i|\le H$ for each integral divisor $g$ of $L$. The complementary
factor is a nonzero integer polynomial and has Mahler measure at least
one. Thus the centered remainder of $g(b)$ modulo $b$ is exactly $g_0$.
Subtract it, divide by $b$ and repeat. **unpack** proves reconstruction,
including negative digits. **sample_ne** proves $L(b)\ne0$.

Scan signed divisors through $\lfloor\sqrt{|L(b)|}\rfloor$, keeping
each divisor and its partner. Decode each in $s$ digits. Retain nonzero
polynomials of degree at most $d=\deg m$. Gauss's lemma and
**pool_complete** show that every irreducible rational divisor of $A$
of degree at most $d$ occurs up to a scalar. Spurious decoded polynomials
are harmless because the next step solves a system for every survivor.

### Why can linear elimination recover all field roots?

[Separate.lean](Separate.lean) avoids a finite set of collisions. Choose
a natural $c$ such that whenever $x,y$ are roots of $F(z,Y)$ and
$\sigma(x+cz)=y+cz$, the automorphism $\sigma$ fixes $z$.
Indeed, if $\sigma z\ne z$, this equality forces
$c=(y-\sigma x)/(\sigma z-z)$, with only finitely many roots and conjugates.

Suppose a survivor $B$ vanishes at $t=w+cz$ for some root $w$.
Any automorphism fixing $t$ fixes both $z$ and $w$, so both lie in
$\mathbb Q(t)$. Its degree is at least $d$ and at most $\deg B\le d$.
Consequently $w\in K$ and $B$ is a scalar multiple of the minimal
polynomial of $t$. A second common root would give a conjugate of $t$.
Separation forces the conjugating automorphism to fix $z$, hence $w$.
The common root is unique and simple in $B(Y+cz)$, even for repeated $F$.

Therefore the common divisor is constant or linear. Bézout gives
$r\in K$ and $U,V\in K[Y]$ satisfying

$$
Y = r + F(z,Y)U + B(Y+cz)V.
$$

[Recover.lean](Recover.lean) solves for these quantities by rational
elimination with an additional multiple of $m$ before specialization.
For any shift, a solved system forces $w=r$ at every common root.
For a separating shift, every system eventually solves. The
[stage schedule](GridFree.lean) revisits earlier shifts and relation
bounds while increasing the divisor and multiplier limits. A stage
accepts only if **all** systems solve, then checks the recovered local
certificates. A field root cannot disappear because its shifted minimal
polynomial divides the annihilator and has degree at most $d$.
This argument proves both coverage on success and eventual success.
Neither the direct heuristics nor the old grid search enter the proof.

### What work is bounded?

[Work.lean](Work.lean) counts projections of one row against a pivot.
The instrumented solver returns the same row as **Adaptive.solve**.
With $r$ input rows it performs at most $r(r+1)/2$ projections, including
the target. The cost of each projection depends on the row and coefficient
sizes. For stage $n$, write $R=3n^2+n$ and $S=2n^4+1$.

| Quantity | Lean bound |
|---|---|
| Direct local proposals before the final zero check | $2\,\mathrm{length}(p)+8$ |
| Shift and relation-bound pairs | $(n+1)^2$ |
| Signed trial values per admitted sample | $S$ |
| Decoded candidates per admitted sample | $2S$ |
| Recovery rows per candidate | $R$ |
| Relation rows for degree $j$ at bound $i$ | $2i^2+j\le R$ |
| Projections charged to stage $n$ | $(n+1)^2(n+1+2S)R(R+1)/2$ |
| Projections through stage $n$ | $(n+1)^3(n+1+2S)R(R+1)/2$ |

The charge includes every scheduled pair and every attempted degree even
when the executable stops early. Samples with $\lfloor\sqrt{|L(b)|}\rfloor>n^4$
are deferred. The bounds are polynomial in the stage index. **The first
successful stage can be very large.** The single scalar scan can be
exponential in the bit length of its argument. These proofs give no
polynomial bound in the original input size, on rational bit operations,
or on wall time. They also exclude the cost of preprocessing, gcds,
checking identities and constructing the rows.

### How does it compare with #7?

The [benchmark driver](RadixBench.lean) runs both selectors to completion
on six larger cases. The [recorded nanoseconds](radix-benchmark.csv) come
from [this GitHub Actions run](https://github.com/larsbx/axiom-of-effective-choice/actions/runs/52999711665)
using Lean 4.36.0 on Ubuntu 24.04. That run compiled the new declarations
and driver in one session. Medians below use five repetitions, alternating
which selector runs first. The timing includes generation and internal
checks. It excludes compilation, preflight, the external verdict check and
rechecking a returned root. Unless specified, $X^2=2$.

| Target | Answer | Radix ms | #7 ms | Ratio of medians (#7 / Radix) |
|---|---|---:|---:|---:|
| $(Y-101-3X)^{16}$ | Found | 4.160 | 58.121 | 14.0 |
| $(XY+X-1)^{14}$ | Found | 6.202 | 56.567 | 9.1 |
| $(Y-X-2)^{12}$ with $X^3=2$ | Found | 1.705 | 24.573 | 14.4 |
| $(Y^2-X)^8$ | Absent | 16.656 | 297.244 | 17.8 |
| $(Y^3-X)^4$ | Absent | 7.176 | 1,929.821 | 268.9 |
| $\prod_{j=2}^{11}(Y-X-j)$ | Found | 19.818 | 228.903 | 11.6 |
| $Y^{16}-X$ | Absent | 9.036 | Unmeasured | — |
| $Y^{32}-X$ | Absent | 28.311 | Unmeasured | — |

These eight inputs exercise the direct path. Preflight requires checked
evidence and rejects deletion of an exclusion multiplier. The comparison
covers inputs where the #7 preflight succeeds by round 2. For the two
higher degrees only the new implementation was timed. The ratios describe
these specific cases and do not bound other inputs.

Two further controls explicitly bypass the direct path. Stage 3 recovered
a root of $Y-X$ over the quadratic field in 11.067 ms and returned an empty
menu for $Y^2+1$ over $\mathbb Q$ with $m=X$ in 20.388 ms. These test the
complete branch on small inputs. The standard CI replay runs the driver
once without timing thresholds.

## When is the cost polynomial in the original input?

For the marked element $z$ with $z^2=2$, consider $Y^{96}-X$.
An invariant root $w$ would belong to $K=\mathbb Q(z)$. Its field norm
would satisfy $N(w)^{96}=-2$, which is impossible in $\mathbb Q$.
This argument avoids constructing a degree-192 annihilator or looking for
its factors. It needs just one coefficient of the minimal polynomial.

[BitSelect.lean](BitSelect.lean) gives two interfaces.

- **Bit.bounded** reads the original dense lists. It returns a root witness,
  a certified exclusion, or **unknown**. Every run has a polynomial bound
  in the bit model below. **certified_bound** proves a decisive answer on
  the supported family, including both successful and unsuccessful searches.
- **Bit.select** calls **Radix.select** only on **unknown**. It terminates
  on every valid input. **select_sound**, **select_absent_iff** and
  **select_natural** prove correctness and transport under every field
  automorphism of $\mathbb C$. The fallback still has the cost limitation of #8.

### Which inputs are decided?

Write $m$ for the supplied monic minimal polynomial, $d=\deg m$,
$M=(-1)^d m(0)$ and $F=Y^n-aX^k$ with $a\in\mathbb Q$, $n\ge1$, $k\ge0$.
The parser requires the exact dense form with constant row $-aX^k$,
$n-1$ empty rows and final row $[1]$. It reconstructs the target and
compares every row. A different encoding can cause **unknown**.

1. If $n\mid k$ and $r^n=a$ in $\mathbb Q$, return $rX^{k/n}$. Substitution
   gives zero already in $\mathbb Q[X]$, so the quotient in the old
   certificate format is the zero polynomial. **witness_check** proves that
   the decoded witness passes **check**.
2. Otherwise test whether $a^d M^k$ has a rational $n$th root. Failure proves
   absence. Indeed $F(z,Y)$ is monic of positive degree, so any fixed root
   belongs to $K$ by **fixed_mem**. Taking norms in $w^n=az^k$ gives
   $N(w)^n=a^d M^k$. [BitSound.lean](BitSound.lean) derives $N(z)=M$ from
   the power basis and the supplied minimal polynomial. The negative
   certificate is this theorem applied to the computation. Retain the input
   for replay.
3. If both tests are inconclusive, return **unknown**. For example, the
   norm test passes for $Y^2-X$ at $z=3+2\sqrt2$ and for $Y^2-3$ at
   $z=\sqrt2$. The first has the fixed root $(z-1)/2$. The second has no
   fixed root by **sqrt_three_exclusion**. A norm test alone cannot distinguish them.

The sufficient family **Regular** is given entirely by
$n\mid k$, $\gcd(d,n)=1$ and either $k=0$ or $M\ne0$.
It includes every rational radical $Y^n-a$ in an extension of coprime
degree, with unbounded degree, exponent and coefficient height. To see
why the tests suffice, let $k=nj$. If $q^n=a^d M^k$, then
$y=q/M^j$ satisfies $y^n=a^d$. For $a\ne0$, choose integers $u,v$
with $du+nv=1$. Then $(y^u a^v)^n=a$. Zero is handled directly.
This proves that a successful norm test forces the first test to have
succeeded. The executable never needs to compute Bézout coefficients.
[BitGenerate.lean](BitGenerate.lean) proves this implication as
**regular_decides**. **Supported** also includes direct witnesses and
failed norm tests outside this family. **no_fallback** proves that these
inputs bypass the general search.

### What does the polynomial charge?

[BitCost.lean](BitCost.lean) defines $L$ by **inputBits low p**. Use a bit
per cons or nil, and a sign plus binary magnitude for each integer component
of each rational. A component of width $b$ carries $b+1$ additional bits
for a unary length prefix and stop marker. The implicit leading one of
$m$ costs nothing. **input_bounds** derives all index and component bounds
from these two lists. In particular a sparse binary encoding of $n,k$
would change the claim. Neither a successful stage nor a supplied
annihilator appears in $L$.

- [BitRoot.lean](BitRoot.lean) charges a signed product of widths $b,c$
  by $8(b+c+2)^2$ schoolbook bit units. **power_cost** counts each
  multiplication on its actual operands. The trial walk charges each
  mask, addition, comparison and branch by a quadratic allowance in the
  trial, input and product widths. The final equality is charged separately.
  Powers are computed by repeated multiplication.
- For a $B$-bit magnitude the walk tries $J=\lfloor B/n\rfloor+1$ bits.
  At each step the lower endpoint has power at most the input and the
  upper endpoint has strictly larger power. The last interval has length
  one. **steps_bounds** gives $Jn\le B+n$, controlling the products
  even for unsuccessful trials. The sign is restored and equality checked.
- [BitFraction.lean](BitFraction.lean) handles an unreduced $U/V$ with
  $V\ne0$ by testing the integer $UV^{n-1}$. A rational whose $n$th
  power is integral has denominator one by **integral_power**. Thus the
  test is exact and the integer answer $y$ represents $y/V$. This also
  handles cancellation in the norm without a rational gcd in the search.
- Before scaling, each norm component has width at most $2(L^2+2)$.
  Scaling a fraction with components of width at most $W$ gives width
  at most $W+LW+2$. **output_size** separately bounds the raw numerator
  by $L^2+L+2$ bits, the denominator by $L$ bits and the output exponent by $L$.

**input_polynomial** bounds the metered computation. **run_erased** proves
the same verdict and witness with counters disabled. **budget_expanded**
checks the following upper bound by polynomial identity in Lean.

$$
\begin{aligned}
P(L)={}&1248L^9+3936L^8+13128L^7+35552L^6+63688L^5\\
       &+114280L^4+160778L^3+162411L^2+157861L+93458.
\end{aligned}
$$

The model assigns $128(L+1)^3$ units for list processing, sign and index
operations including division with remainder, and copying the raw result.
This is a fixed charge in the model. The proof does not derive the charge
from compiled instructions. It excludes validating the minimal polynomial,
counter instrumentation, conversion of the raw result to normalized Lean
rationals in **decode**, independent checker replay and fallback. The proof
assumes a valid presentation for semantic correctness. The cost inequality
itself holds for every pair of lists, including parse failures.

**Open problem.** A complete polynomial bit bound for arbitrary $F$ would
need to handle cases where norms lose information and no monomial witness
exists. In the general route, controlling coefficient growth and replacing
the scalar divisor scan with a certified polynomial-time factor algorithm
remain open. The bound here covers one selected witness or an exclusion.
It makes no claim about generating full covers.

### How did it perform?

[BitBench.lean](BitBench.lean) timed the complete **Bit.select** call,
including decoding, on Lean 4.36.0 with two threads on a Debian 13 x86-64
workspace (AMD EPYC 9V74). [The CSV](bit-benchmark.csv) records five-run
medians in nanoseconds. The paired runs alternate order and require
successful **Radix.direct** preflight. Every case requires a decisive
bounded answer before timing. Preflight, input construction, compilation
and independent checking of each returned root are outside the timer.
Timings are observations on these cases. CI runs one repetition without
a speed threshold.

Use $X^2=2$ except in the last row, $A=2^{127}+1$ and
$Q=-(2^{89}+3)/(2^{61}+1)$.

| Equation | Bits | Answer | Bit ms | #8 ms |
|---|---:|---|---:|---:|
| $Y^{32}=X$ | 121 | Absent | 0.114 | 24.515 |
| $Y^{64}=X$ | 185 | Absent | 0.189 | 85.363 |
| $Y^{96}=X$ | 249 | Absent | 0.261 | 175.953 |
| $Y^{512}=X$ | 1081 | Absent | 1.050 | Unmeasured |
| $Y^{127}=1$ | 302 | Found | 0.144 | 0.833 |
| $Y^9=Q^9$ | 2766 | Found | 5.200 | Unmeasured |
| $Y^9=A^9$ | 2352 | Found | 0.872 | Unmeasured |
| $Y^9=A^9+1$ | 2352 | Absent | 2.684 | Unmeasured |
| $Y^{11}=(-3/5)^{11}X^{77}$ | 847 | Found | 0.194 | Unmeasured |
| $Y^{128}=3$ over $X^3=2$ | 315 | Absent | 0.266 | Unmeasured |

## How much information breaks a symmetry?

Consider the two roots of $Y^2-2$ in $\mathbb Q(\sqrt2)$. If the
generator is unmarked, conjugation exchanges the roots and fixes the
equation. A selector commuting with conjugation cannot return either root
from the equation alone. A mark with two possible values exchanged by
conjugation suffices. A bit that stays unchanged under conjugation would
still leave the obstruction in place. This illustrates why the action on
the mark matters. The earlier root algorithms retain a marked generator.

### The exact external budget

Fix one input. Let $G$ be its group of allowed symmetries and $X$ a
finite nonempty set of possible outputs with a $G$-action. The group can
be infinite. A supplier gives a mark in a finite nonempty $G$-set $M$.
A decoder must work on every mark and satisfy $f(gm)=g f(m)$.
[Quantitative.lean](Quantitative.lean) proves the sharp thresholds

$$
\begin{aligned}
\mu_G(X)&=\min_{x\in X}|Gx|=\min_{x\in X}[G:G_x],\\
\mathrm{Feasible}(n)&\iff \mu_G(X)\le n,\\
\mathrm{EncodableAt}(b)&\iff \lceil\log_2\mu_G(X)\rceil\le b.
\end{aligned}
$$

Here $G_x$ fixes the output $x$. The first threshold counts possible
mark values. The second asks for an injection of the mark set into
$2^b$ fixed-width words. Unused words are allowed.

Take any mark $m$. For each $g$, the output $g f(m)$ occurs at $gm$.
The decoder's range therefore contains the entire orbit of $f(m)$, so
$|M|\ge\mu_G(X)$. For equality, use a smallest orbit as the mark space
and inclusion as the decoder. Lean proves these steps in
**decoder_lower_bound**, **minimum_marks**, **least_index** and
**minimum_bits**. By **zero_bits_iff**, zero bits suffice exactly when
some output is fixed by every symmetry.

### How much extra information can evidence require?

At an AEC input, compare **Realized** (witnesses admitting accepted
evidence) with **Fiber** (accepted witness–certificate pairs).
Assume both spaces are finite and inhabited and that forgetting evidence
commutes with the actions. **witness_le_certificate** proves that the
witness needs at most the bits required by the pair. If each witness has
at most one accepted certificate, **unique_evidence_eq** proves equality.

[EvidenceGap.lean](EvidenceGap.lean) gives one witness and $n>0$
accepted evidence values. Each permutation of the pairs defines an AEC
self-equivalence fixing the witness. The pair action is transitive, so
the only pair orbit has size $n$.

| Evidence values | Witness bits | Pair bits | Consequence |
|---:|---:|---:|---|
| 1 | 0 | 0 | Unique evidence |
| 2 | 0 | 1 | The original swap obstruction |
| 3 | 0 | 2 | **three_control** rules out one bit |
| $2^k$ | 0 | $k$ | **exact_gap** realizes every natural gap |

For any proposed bound $b$, **unbounded_gap** instantiates $k=b+1$.
Even when no mark is needed to choose the answer, $b$ bits cannot
select an accepted pair equivariantly.

**Scope.** These are classical minimum theorems for unrestricted external
marks at one input. The upper bound lets the supplier name the output
itself. It leaves open how to acquire such a mark, which marks a protocol
authorizes and how to construct a uniform selector across presentations.
The bit count measures neither running time nor serialized proof length.
In particular it is independent of the arithmetic cost model above.

## What if the policy restricts the marks?

Suppose the answer is unique but four certificates are interchangeable.
A supplier allowed to name one certificate needs two bits. If the only
authorized mark is a complete ordering, there are $4!=24$ possible marks,
so four bits fail and five suffice. A supplier allowed only a label fixed
by all permutations cannot help, however large the label space.

[Authorized.lean](Authorized.lean) models a policy $P$ as a set of schemes.
Each scheme specifies a finite nonempty mark set $M$ **and its action**
by the input symmetry group $G$. The selector chooses one authorized scheme
in advance. The supplier may then provide any mark in that scheme.
The budget counts the bits needed to encode the **entire supplied mark**
injectively. The protocol and the scheme choice are public and fixed.
If the supplier may send just the first entry of a ranking, the policy
has also authorized a different scheme.

### Which schemes admit a decoder?

Let $X$ be the output space, for instance the accepted pairs at this input.
Write $G_m$ and $G_x$ for the subgroups fixing a mark and an output.
The theorem **decoder_iff** gives an exact test

$$
\exists f:M\to X,\ \forall g,m,\ f(gm)=g f(m)
\quad\Longleftrightarrow\quad
\forall m\in M,\ \exists x\in X,\ G_m\le G_x.
$$

Necessity follows by taking $x=f(m)$. Conversely, choose one representative
$m$ per mark orbit and a compatible $x$. Set $f(gm)=gx$. If $am=bm$,
then $b^{-1}a$ fixes $m$ and hence $x$, so the definition agrees for both
transporters. For a transitive action one test suffices. For a general
scheme a single incompatible mark blocks the entire scheme.

### What is the sharp authorized budget?

Form the set $D$ of cardinalities of compatible schemes in $P$.
If $D$ is empty, **impossible_iff** rules out every finite budget. This
includes an empty policy. Otherwise **least_exists** gives $k=\min D$,
even if the policy lists infinitely many schemes. **minimum_values** and
**minimum_bits** prove both thresholds, including attainment

$$
\mathrm{Within}(n)\iff k\le n,\qquad
\mathrm{Fits}(b)\iff \lceil\log_2 k\rceil\le b.
$$

For finite nonempty outputs, the unrestricted minimum of #10 is a lower
bound. **all_schemes** recovers its encoding predicate exactly. Relaxing
a policy retains every previously feasible size. An equivariant projection
such as forgetting evidence preserves feasibility under the same policy.

For finite $G$, let a menu $A$ authorize the coset spaces $G/H$ for
$H\in A$. The stabilizer of the identity coset is $H$. **index_spectrum**
and **coset_budget** specialize the formula to

$$
D=\{[G:H]\mid H\in A,\ \exists x\in X,\ H\le G_x\}.
$$

### Can authorization add arbitrarily many bits?

[AuthorizedExamples.lean](AuthorizedExamples.lean) reuses the accepted
pairs of #10 with the full permutation action on $n>1$ certificates.
The unique witness still carries no distinguishing information.

| Permitted scheme | Compatible mark count | Minimum bits |
|---|---:|---:|
| Name one certificate | $n$ | $\lceil\log_2 n\rceil$ |
| Supply a full ordering | $n!$ | $\lceil\log_2(n!)\rceil$ |
| Choose between an invariant default and a full ordering | $n!$ only | $\lceil\log_2(n!)\rceil$ |
| Every scheme contains a fixed mark | None | Impossible |

A name leaves permutations of the other certificates free. An ordering
has trivial stabilizer. An invariant default leaves the entire group free.
**default_or_ranking** shows why the cheapest listed scheme can be useless.
**four_control** checks the two-, four- and five-bit boundaries above.
For every $b$, **unbounded_overhead** takes $n=2^{b+2}$. Naming fits in
$b+2$ bits, while a ranking fails even with $b$ extra bits and succeeds at
its exact width.

These are classical existence results for a specified policy at one input.
They assume an external supplier and unrestricted equivariant decoding.
Obtaining the mark, proving a real supplier has authority, and finding
efficient decoders uniformly across inputs remain separate questions.

## Who may supply a mark and how do we decode it?

Consider two schemes on four marks arranged in two rows. A swap exchanges
the two possible certificates. In the first scheme it also exchanges both
entries in each row. In the second it leaves the entire second row fixed.
Both schemes cost two bits. Only the first can select certificates
equivariantly. Even a mark in the working row of the second scheme must
be refused because #11 requires one rule for the whole scheme.

### Supplier authority at use time

[Supplier.lean](Supplier.lean) separates the authenticated sender supplied
by the caller from the supplier named in a message. The verifier supplies
the trusted catalog and a current snapshot. The catalog binds each identifier
to the mark type, action and finite presentation. A grant names the supplier,
context, epoch and scheme. It covers the entire mark space.

**check_iff** proves that the Boolean check succeeds exactly when the sender
matches, the context and epoch are current, the scheme is permitted, and
the exact grant is present and unrevoked. Revocation wins even if the grant
is still listed. **revoked_denied** covers every supplied mark. Each
dispatch checks the snapshot again, including after a successful plan.

| Dispatch result | Exact condition |
|---|---|
| **denied** | The authority check fails, even if the scheme also has a structural obstruction. |
| **blocked** with a mark | Authority holds, but the scheme admits no equivariant decoder. Every output is moved by some symmetry fixing the returned mark. |
| **selected** with a value | Authority holds and a total equivariant decoder exists. The result is the synthesized decoder's value at the supplied mark. |

These are **denied_iff**, **blocked_iff**, **blocked_sound**, **complete**
and **selected_iff**. For accepted AEC pairs, **certified_sound** also
proves validity of the returned witness. **equivariant** transports
successful selections with the group action while the authority inputs,
catalog and list order stay fixed.

### Finite synthesis

[FiniteDecoder.lean](FiniteDecoder.lean) takes ordered lists of group
elements, marks and outputs with Lean proofs of coverage. The actions and
equality tests on marks and outputs must be executable. A repeated list
entry is harmless. An empty output space makes every mark a blocker.

1. For each mark $m$, search the output list for an $x$ satisfying
   $gm=m\Rightarrow gx=x$ for every listed group element. If none works,
   return the first blocking mark with a proof.
2. On success, decode a query by finding the first listed representative
   $r$ that can reach $m$. Choose the first compatible output $x$ at $r$
   and the first transporter $t$ with $tr=m$. Return $tx$.

The first representative is constant across the orbit. Any two
transporters differ by a symmetry fixing that representative and hence
its chosen output. This proves **natural**. The search uses finite list
operations and never enumerates functions. **synthesis_iff** proves
success exactly when a total equivariant function exists. The returned
function computes on demand. Reordering the presentation may change
which compatible choice it makes.

### Planning under a bit budget

For a given sender and header, the policy consists of the catalog schemes
with live authority. **plan** scans the permitted identifiers before
receiving a mark. It checks authority, the ceiling binary logarithm of
the number of distinct marks, and compatibility. **plan_iff** proves
that it returns an identifier exactly when the resulting #11 policy
satisfies **Fits** at the specified width. **plan_sound** gives the width
bound and successful dispatch on every mark under that snapshot.
The first fitting identifier need not be the cheapest. Dispatch by itself
checks authority and compatibility. The width guarantee belongs to the
planner.

### Verification boundary

[SupplierControls.lean](SupplierControls.lean) uses the original Boolean
evidence problem and kernel reduction. It covers both rows, a blocking
mark in a different row, duplicate entries, one versus two bits, wrong
sender, context, epoch, scheme grant, policy withdrawal and revocation.
[SupplierReplay.lean](SupplierReplay.lean) runs the executable functions
and checks the selected evidence, the blocking mark, denials and planning.

The caller must bind authentication to the entire submission, bind the
context to the problem and use the current trusted snapshot and catalog
for its epoch. The proofs assume those inputs. They do not establish
identity, snapshot freshness, non-replay within an epoch or the supplier's
ability to obtain a mark. The budget measures mark storage alone.

## When is selection absolutely impossible?

Consider the two projections $\mathbb Z/4\to\mathbb Z/2$ and
$\mathbb Z^2\to\mathbb Z$ onto the residue and second coordinate.
The first has no additive section. For the second, each integer $k$
gives a section $n\mapsto(kn,n)$. A shear adds an arbitrary integer to
$k$. There is no fixed section, and no finite alphabet can select one
equivariantly. A countably infinite alphabet works. These are different
obstructions even with unlimited computation.

Fix one presented input, its admitted automorphism group $G$ and the
$G$-set $X$ of valid outputs. Specify whether an output is a witness
or a witness with accepted evidence. A mark space $M$ is nonempty.
Every mark must decode, and the decoder must commute with $G$.
The budget counts possible external marks. It measures neither the
length of a program nor the cost of producing or verifying a mark.

### Five mutually exclusive grades

[Impossibility.lean](Impossibility.lean) proves **classify**. Every
instance has exactly one of the following grades under unrestricted
external supply. [GradeExamples.lean](GradeExamples.lean) checks every row.

| Grade | Test | Example |
|---|---|---|
| Empty | No valid output | Additive section of reduction modulo two from $\mathbb Z/4$ |
| Internal | Some output is fixed | Unique unit witness |
| Finite positive cost | No fixed output, some finite orbit | Unmarked Boolean pair, two marks |
| Countably infinite | No finite orbit, some countable orbit | Integer projection, $\aleph_0$ marks |
| Uncountable | Inhabited, no countable orbit | Free ultrafilter or all-ones winding lift, each $2^{\aleph_0}$ |

[CardinalInformation.lean](CardinalInformation.lean) proves **absolute_iff**.
Only the empty case fails for every external cardinal budget. Indeed,
$M=X$ with the identity decoder always works for inhabited outputs.
Restricting the allowed grade changes the question.

* **Internal impossibility** holds for an inhabited $X$ without a fixed
  point. A mark produced equivariantly from the unchanged input is fixed
  by its automorphisms. Any equivariant decoder preserves that property.
  Conversely, a fixed output itself provides a fixed mark. This proves
  **internal_iff**, including arbitrarily large intermediate alphabets.
* **Policy impossibility** holds when every authorized alphabet has some
  mark $m$ such that no candidate $x$ satisfies $G_m\le G_x$.
  **policy_iff** extends the earlier finite-alphabet test to all
  cardinalities. Policy is a separate axis. Even a nonempty policy
  authorizing every publicly fixed label space fails on the Boolean pair.
  The previously verified supplier checks decide a finite policy given as data.

### Exact cardinal threshold

For inhabited $X$ the minimum exists, is attained and satisfies

$$
\mu_G(X)=\min_{x\in X}|Gx|,\qquad
\mathrm{Fits}(\kappa)\iff \mu_G(X)\le\kappa.
$$

For any mark $m$, equivariance puts all of $Gf(m)$ in the image of $f$.
Conversely, any orbit supplies an alphabet with its inclusion as decoder.
The proof uses Lean cardinals, with marks and outputs at the same universe
level. The group may be in another universe. The empty case has no numeric
minimum. **finite_iff** recovers the unrestricted finite policy exactly at
$2^b$ marks. A countably infinite alphabet allows unbounded finite strings.
An uncountable minimum rules out all such encodings for this fixed instance.

For the full permutation action on any nonempty set, the minimum is the
cardinality of the set. Given any proposed bound $\kappa$, its representative
type's power set defeats the bound by Cantor's theorem (**no_universal_budget**).
Forgetting evidence preserves feasibility when the projection is equivariant.
In **evidence_bound** one unit witness has a continuum of required mark
values when it must carry an interchangeable winding lift as evidence.
The evidence in this example is an abstract type with a group action.

### Splittings and extension classes

[ExtensionSplitting.lean](ExtensionSplitting.lean) works directly with
homomorphisms of abelian groups. For $p:E\to B$, let $A=\ker p$ and let
$i:A\hookrightarrow E$ be inclusion. A section $s$ makes $p$ surjective.
Given $s$, every other section is uniquely $s+ih$ for $h:B\to A$ additive.
The shear $T_h(e)=e+ihp(e)$ fixes both ends of the extension.
**all_shears** proves that these exhaust the endpoint-fixing automorphisms
in the split case. The resulting action on sections is free and transitive.

$$
\mu(\mathrm{Splitting}(p))=|\mathrm{Hom}(B,A)|.
$$

**invariant_iff** gives the trivial-Hom test. **finite_bits** gives the
sharp binary width for finite Hom. The integer plane realizes the countable
case. In the cyclic example Lean checks the injection by doubling, exactness
and surjectivity. Every lift of one has order four, ruling out a section.
In the usual language of extensions, the vanishing of the given extension
class in $\mathrm{Ext}^1(B,A)$ means that a splitting exists. The Lean
statements use sections directly and do not develop derived functors.

### A stronger ultrafilter example

[FreeUltrafilter.lean](FreeUltrafilter.lean) models free ultrafilters as
ultrafilters extending the cofinite filter on a countably infinite set.
The finite partition argument forces arbitrarily many images of any one
ultrafilter. **continuum_orbit** gives the exact size of every orbit.

Identify the underlying set with all finite binary strings. An infinite
binary stream permutes the strings by flipping the indicated bits up to
each string's length. If two streams differ at position $k$, their images
of the ultrafilter cannot coincide. A common image would choose a bit at
$k$, and both inverse images of that bit would be large in the original
ultrafilter. Their intersection misses every string longer than $k$.
Only finitely many shorter strings remain. This contradicts freeness.
There are continuum many streams and at most continuum many permutations.
Existence of the initial ultrafilter uses classical choice.

### The Hawaiian earring in a countable word model

An input prescribes winding number one around each shrinking circle.
The admitted group permutes the circles with orientations preserved.
A particular enumeration gives a traversal. No enumeration is
distinguished by the input. The following steps are checked in Lean.

1. [EarringWords.lean](EarringWords.lean) defines a word by coherent lists
   of signed letters on every finite alphabet. Restriction deletes letters
   **before** cancellation. Group elements agree when every restricted
   list agrees **after** free reduction. Multiplication concatenates words.
   The group admits relabeling and Lean forms its abelianization.
2. [Winding.lean](Winding.lean) evaluates each two-letter projection in the
   integer Heisenberg group. The first two coordinates give signed windings.
   The third records ordered pairs. Its multiplication law adds the mixed
   term $x_1 y_2$. Using the group law even on the diagonal accounts for
   inverse letters. Modulo two, opposite off-diagonal entries differ
   whenever the two windings are both one.
3. [WildHomology.lean](WildHomology.lean) quotients binary matrices by
   the subgroup with finitely many distinct rows. The mixed term has at
   most two rows, so the comparison map becomes a homomorphism into an
   abelian group. Equal abelianization classes have a difference matrix
   with finitely many distinct rows (**finite_rows**).
4. [WildOrbit.lean](WildOrbit.lean) proves the required Ramsey lemma using
   a free ultrafilter. On a homogeneous subsequence, swapping adjacent
   pairs changes their mutual comparisons while preserving comparisons
   between pairs. Repeat each stream bit on infinitely many pairs using
   the natural-number pairing function. A differing bit forces infinitely
   many distinct difference rows. Thus distinct streams give distinct
   classes. **orbit_size** proves that every all-ones lift has exactly
   continuum many images. **enumeration** gives an external decoder.
5. [WildExtension.lean](WildExtension.lean) supplies a word for every
   integer winding sequence, proving surjectivity. Subtracting one lift
   embeds its orbit in the kernel. Evaluation at coordinate zero then
   embeds the kernel into the shear group. Under circle permutations a
   section evaluated at the constant sequence of ones yields a lift
   equivariantly. Both actions therefore exclude every countable alphabet.
   [AdditiveSection.lean](AdditiveSection.lean) now supplies the section.
   **permutation_cost** gives the exact continuum threshold for selecting
   an additive section in this model.

### Singular homology and additive sections

Prescribing all windings leaves two questions. Can one lift *every*
sequence by one additive rule? Can such a rule respect the symmetries?
Lean proves existence and the obstruction to invariant selection for
both models. Here is the status for the geometric model.

| Statement | Lean result | Extra hypothesis |
|---|---|---|
| Based loops modulo homotopy and commutators give integral singular $H_1$ | **Singular.comparison** | Paths from the basepoint to each point, supplied for the earring |
| Each winding sequence lifts and one can choose lifts additively | **winds_onto**, **geometric_section** | None |
| Both groups modulo their winding kernels agree | **visible**, **visible_spec** | None |
| Existence of an additive isomorphism over the windings is equivalent to isomorphism of the kernels | **comparison_iff** | None |
| Every coherent word has a continuous realization with the prescribed finite projections and winding | **Traversal.realizes**, **geometric_winding** | None |
| Finite words act faithfully and every loop has a coherent word | **Bouquet.free**, **coverage** | None |
| The homology map is onto and preserves winding and permutations | **readCycle_onto**, **readCycle_winds**, **readCycle_natural** | None |
| The geometric lift and section costs are exactly continuum | **lifts_iff**, **sections_iff** | None |
| The based loop group is isomorphic to the coherent word group | **fundamentalEquiv**, **fundamental_natural** | None |
| The homology map is an equivariant isomorphism over the windings | **integralEquiv**, **integral_spec** | None |

**What is the space?** [EarringSpace.lean](EarringSpace.lean) takes the
subspace of $(\mathbb R/\mathbb Z)^{\mathbb N}$ where at most one
coordinate is nonzero. This uses the product topology. Every neighborhood
of zero contains all but finitely many circles. Coordinate permutations
are homeomorphisms. The file constructs paths from zero to each point
and retractions to finite bouquets. The [planar comparison](#the-planar-hawaiian-earring)
identifies this space with the union of tangent circles in the plane.

**What is the homology group?** [SingularOne.lean](SingularOne.lean) uses
the free abelian group on continuous oriented paths. Quotient by the
subgroup generated by $p+q-r$ for every continuous filled triangle with
these oriented edges, then take the kernel of the endpoint boundary.
[SingularTriangle.lean](SingularTriangle.lean) sweeps a square onto a
closed triangle and proves that a filling exists exactly when the
concatenation of $p$ and $q$ is homotopic to $r$ relative to its endpoints.
[HurewiczOne.lean](HurewiczOne.lean) sends a loop to its cycle and closes
each edge using the chosen paths. The correction for closing edges
factors through the endpoint boundary, so it vanishes on cycles.
This proves inverse maps in degree one using Mathlib path homotopy.
The [categorical comparison](#categorical-singular-homology-in-degree-one)
identifies this group naturally with Mathlib's integral singular homology.

**Why is a section harder than surjectivity?** The traversal in a chosen
order gives one lift per sequence. Its definition does not prove that
adding two sequences gives the sum of their lifts. The following argument
constructs a homomorphic right inverse of $p:E\to B$, where
$B=\prod_{i\in\mathbb N}\mathbb Z$. It works for a surjection whenever
all systems
$$
a_n=c_n+q_n a_{n+1},\quad c_n,a_n\in\ker p,\quad q_n\in\mathbb N
$$
have solutions for given $c,q$. Take a maximal subgroup on which $p$
is injective and whose image in $B$ is saturated. Its image has
torsion-free quotient. If a nonzero coset remains, [RankOne.lean](RankOne.lean)
exhausts its rational line by nested cyclic subgroups. Arbitrary lifts
of the generators incur errors in the kernel after accounting for the
old subgroup. Solving the displayed equations corrects the lifts.
The resulting larger subgroup contradicts maximality.
**ExtensionArgument.additive_section** formalizes this Zorn argument.

* For words, [TailWords.lean](TailWords.lean) deletes a finite prefix
  of the alphabet from a zero-winding representative without changing
  its abelianization class. Choose the representative for $c_n$ to avoid
  indices below $n$. [KernelEquations.lean](KernelEquations.lean) nests
  the concatenations in the displayed system. Every finite restriction
  stabilizes, producing the required words.
* For the space, [GeometricWinding.lean](GeometricWinding.lean) computes
  each coordinate with Mathlib's circle winding number.
  [NestedLoops.lean](NestedLoops.lean) constructs actual loops whose
  coordinates stabilize as the depth increases. Continuity follows
  coordinate by coordinate. [GeometricSection.lean](GeometricSection.lean)
  works on the subgroup **prepared**. After subtracting the first $n$
  winding contributions as single-circle turns, a class in this subgroup
  admits a loop avoiding these $n$ circles for each $n$. Nested turns
  reach every winding sequence inside the subgroup. Nested kernel loops
  solve the required equations there. Composing its section with inclusion
  yields a section of the entire geometric winding map. This argument
  needs neither a word presentation nor a proof that every class is prepared.

**How much of the comparison is established?**
[WindingComparison.lean](WindingComparison.lean) gives additive maps
both ways through the common winding group. These forget the kernels.
Choosing sections identifies each group with the product of the winding
group and its own kernel. This proves **comparison_iff**, which by itself
does not identify the kernels or give an equivariant choice of sections.
**section_upper** gives a continuum upper bound by allowing external
permutations of a chosen section.

**Which way can one pass between loops and words?**
[WordTraversal.lean](WordTraversal.lean) proves the realization direction.
Given a coherent word, split at the first occurrence of its least active
circle and recursively traverse the pieces on either side. On the first
$n$ circles each active split consumes a letter, so the restricted path
stabilizes by the length of the word on those circles. The coordinate
limits define a continuous loop. For every finite alphabet $s$ the
retracted loop has exactly the class of the prescribed finite list,
interpreting each signed letter as a turn or its inverse. This holds
simultaneously for all $s$. **geometric_winding** proves agreement of the
winding sequences. This construction takes a representative word as input.
The theorem **realized_eq_iff** below shows that two such paths represent
the same based homotopy class exactly when their words give the same
element of the word group.

[FiniteProjections.lean](FiniteProjections.lean) and
[ProjectionBounds.lean](ProjectionBounds.lean) isolate three
statements about the shrinking wedge. All three are now proved.

1. **Freeness.** The homomorphism **interpret** from the ordinary free
   group on the circles to the based loop group is injective.
2. **Boundedness.** For each based loop choose one finite list $L_n$
   representing its retraction to the first $n$ circles for every $n$.
   For each fixed finite alphabet $s$, the lengths after deleting letters
   outside $s$ must stay bounded as $n$ grows to contain $s$. The bound
   applies before cancellation and may depend on the loop and $s$.
3. **Separation.** A loop whose every finite retraction is null homotopic
   is itself null homotopic.

**covers_iff_bounded** proves the equivalence of the second condition
with admitting a coherent word for every loop. For the reverse implication,
only finitely many restricted lists meet each length bound. One free
ultrafilter selects a frequent list on each finite alphabet. Intersecting
two such large sets proves coherence before reduction.

**presentation_iff** proves these three statements together are necessary
and sufficient for a fundamental group isomorphism compatible with
finite retractions and the standard turns on finite words.

**Freeness is proved.** [BouquetCover.lean](BouquetCover.lean) constructs
a discrete covering for each finite alphabet. One open chart misses the
halfway points on the marked circles. The other consists of those circles
with their common origin removed. Sheets are labeled by free-group
elements. On each punctured circle the change of chart is the identity
on the first half and right multiplication by the circle generator on
the second half, in the direction back to the origin chart.
[TurnLift.lean](TurnLift.lean) checks continuity of an explicit lifted
turn, including its endpoints. Monodromy then reads a positive turn as
the generator and a negative turn as its inverse.
[FiniteFreeness.lean](FiniteFreeness.lean) chooses an alphabet containing
both finite words under comparison. Equal based loop classes transport
the identity sheet to the same sheet, so the words agree in the free group.

**Boundedness is proved.** Fix a loop $p$ and a circle $i$.
[Excursions.lean](Excursions.lean) takes each time the loop hits the
halfway point and finds the last visit to the origin before that time and
the first visit afterwards. Between these endpoints the loop stays on
circle $i$ by connectedness. The half-turn times form a compact set, so
finitely many open excursion intervals cover them. Fix this finite
collection $F_i$ once for each $i$.

[ExcursionWords.lean](ExcursionWords.lean) assigns each such interval
$e$ a finite word $L_e$ on its circle using the circle winding isomorphism.
[QuietLoops.lean](QuietLoops.lean) contracts loops missing every halfway
point by scaling centered real representatives towards zero. This is
continuous coordinate by coordinate and fixes the common origin.
[ExcursionBounds.lean](ExcursionBounds.lean) cuts at the endpoints of
a selected excursion and recurses on the disjoint collections to its
left and right. If no marked halfway point is reached the projected
piece contracts. Thus for each finite $s$ and any larger initial
alphabet, the number of letters retained on $s$ before cancellation
is bounded by
$$
\sum_{e\in\bigcup_{i\in s}F_i} |L_e|.
$$
This proves **bounded** and hence **coverage**. No uniform bound over
all loops is needed.

### What can symmetry rule out on the geometric earring?

[GeometricComparison.lean](GeometricComparison.lean) now gives surjective
maps **readLoop** and **readCycle**. A geometric loop maps to the identity
word exactly when all of its finite retractions are null homotopic.
The induced map on integral singular homology preserves every winding
coordinate and commutes with circle permutations. The filling argument
below proves that both comparison kernels are trivial. This leaves the
winding kernels intact. Winding numbers alone can lose information.

[GeometricCost.lean](GeometricCost.lean) proves, without an injectivity
hypothesis, that the exact minimum alphabet size for each of the following
selection tasks is the continuum.

* Choose an integral homology class with winding one on every circle.
* Choose an additive section of the winding homomorphism on all integer sequences.

For the lower bound, the equivariant homology map sends each geometric
lift to a word lift. Evaluating a section on the constant sequence of
ones first produces such a geometric lift. Any decoder on a smaller
alphabet would therefore contradict the word lower bound. For the upper
bound, take the orbit of one existing output. There are at most continuum
many permutations. In fact **lift_orbit** and **section_orbit** give
equality for *every* output. Translating one lift orbit into the winding
kernel also proves **kernel_lower**.

Both problems have grade **uncountable** under the specified permutation
action. They have solutions, and no internally supplied invariant mark
suffices. An external alphabet with an appropriate action can attain
the bound. Cardinality alone does not guarantee a decoder for a prescribed
action or an authorized source of the marks.

**Which separation result is needed?** The equivalence **presentation**
reduces the full fundamental group presentation to **Separates**.
For **readCycle**, the weaker criterion **injective_iff** asks that a
loop invisible in all finite projections vanish in the abelianization
of the based loop group. This is **HomologySeparation**. The construction
below proves full separation, so this weaker criterion follows too.
The cost theorems and both additive splittings hold independently.

The classical background is
[Eda and Kawamura, Theorems 3.1 and 3.2](https://doi.org/10.1112/S0024610700001071).
Neither theorem is imported as an axiom.

### Passing from finite contractions to a contraction of the loop

For a loop $p$ projecting to the identity word, let $D_n$ be a based
null homotopy of its retraction to the first $n$ circles. Each $D_n$
is a continuous map on the unit square, supported on those circles.
Its top and side edges are fixed at the origin and its bottom edge is
the retracted loop, taking the homotopy parameter as the vertical axis.

[FiniteFillings.lean](FiniteFillings.lean) proves **finite_compatibility**.
For each $N$, choose a filling at level $N$ and project it downwards.
This gives fillings through level $N$ that agree under every smaller
retraction. The choice may change when $N$ increases.

[UniformFillings.lean](UniformFillings.lean) proves two exact tests for
a based loop to be null homotopic.

* **compatible_iff** asks for one family of fillings agreeing under
  retraction for all levels simultaneously.
* **controlled_iff** allows incompatible fillings. For each fixed circle
  $i$, the maps from the square to circle $i$ obtained from all the
  fillings must form an equicontinuous family. The control may depend on
  $i$ and on the loop.

A compatible family has at most two coordinate maps on any fixed circle,
the zero map and the stabilized map. Conversely, **assemble** takes
pointwise limits of a controlled family along a single free ultrafilter.
Compactness supplies limits, equicontinuity makes them continuous, and
two distinct coordinates cannot both be nonzero at the same point.
The limiting square therefore lies in the shrinking wedge and has the
required boundary.

### Constructing the equicontinuous family

The key is to retain the original times of each visit when passing to a
finite alphabet. Different levels may cancel a letter against different
partners. On any one circle, only finitely many pairs of intervals can
occur, and a pair always uses the same map of the square.

**Straightening.** [VisitTurns.lean](VisitTurns.lean) lifts each circle
coordinate to the real line. On an excursion $e=[a,b]$ the change
$\delta_e$ is integral, since the endpoints map to zero. An intermediate
integer would give an interior return to the origin. Thus the change is
$0$, $1$ or $-1$. For each marked visit in $F_i$ take its lifted
displacement, clipped to $[a,b]$ and measured from $a$. Subtracting the
sum of these displacements modulo one leaves a path missing the halfway
point. Indeed, on a marked interval the residual vanishes, and those
intervals cover every halfway hit.

[Ramps.lean](Ramps.lean) defines $r_e(t)$ to be zero up to $a$, linear
from zero to one on $[a,b]$, and one afterwards.
[Straightening.lean](Straightening.lean) uses the centered angle of the
residual to deform the original coordinate to
$\sum_{e\in F_i}\delta_e r_e(t)\pmod 1$. The correction is a continuous
real function and vanishes wherever the original coordinate is zero.
Consequently the simultaneous homotopy stays in the wedge and fixes the
basepoint. **same_class** proves equality of the based classes.

**Cancellation.** [VisitOrder.lean](VisitOrder.lean) and
[OrderedReading.lean](OrderedReading.lean) list the nonzero turns of a
finite projection in temporal order. **read_null** proves that the
signed list reduces freely to the empty word. [Cancellation.lean](Cancellation.lean)
locates an inverse partner for the first turn such that the intervening
list and the suffix both reduce to the empty word. Recursing gives pairs
that are nested or disjoint.

**A filling for one pair.** Take opposite visits $e=[a,b]$ and $f=[c,d]$
with $b\le c$. Write $R_{a,d}(t)=(t-a)(d-t)$ and $g=(b-a)(d-c)>0$.
At height $u$ and time $t$, use the following real value multiplied
by $\delta_e$ and reduced modulo one on the common circle.
$$
B(u,t)=\min\left(r_e(t)-r_f(t),\,
\max\left(0,\frac{R_{a,d}(t)-u}{g}\right)\right).
$$
[ParabolicBand.lean](ParabolicBand.lean) and [BandSupport.lean](BandSupport.lean)
prove that the bottom gives the two prescribed turns. Outside the outer
arc the value is zero. Below the inner arc $R_{b,c}$ it is one, hence
also zero on the circle. The estimate
$g+R_{b,c}(t)\le R_{a,d}(t)$ on $[b,c]$ gives room for the nested pairs.
[DiagramTiles.lean](DiagramTiles.lean) and [Noncrossing.lean](Noncrossing.lean)
prove that distinct bands never contribute nonzero values at the same
point. The other three edges are fixed at the origin.

**Equicontinuity.** [TileProjection.lean](TileProjection.lean) proves
that the sum on circle $i$ depends only on a subset of $F_i\times F_i$.
In [ControlledDiagrams.lean](ControlledDiagrams.lean), **control**
factors the sequence of maps through the finite powerset of this
product. Counting its elements gives the elementary upper bound
$2^{|F_i|^2}$ on the number of possible coordinate maps. Lean uses
finiteness directly.
A finite family of continuous maps is equicontinuous, and reindexing
preserves this property. No bound uniform in $i$ is needed.

**straight_controlled** constructs these fillings for the straightened
loop. Applying **assemble** and then **same_class** gives a contraction
of the original loop. Only at this point does **controlled_original**
project a global contraction to recover control for the original
parametrization. The argument makes no claim about arbitrary choices
of finite fillings.

[FullComparison.lean](FullComparison.lean) applies separation to the
quotient of two loop classes with equal readings. **readLoop_injective**
and **readCycle_injective** have no outstanding separation hypothesis.
**finite_determines** tests equality of two based loop classes by all
finite retractions. **fundamentalEquiv** respects permutations and sends
each realized word to its class. **integral_loop** identifies the
induced map via the degree-one Hurewicz isomorphism. **integral_spec**
records winding and permutation compatibility for **integralEquiv**.
In particular, **winding_kernel_equiv** identifies the two winding
kernels as additive groups. These results concern the product subspace
and explicit singular chain model specified above.

### Categorical singular homology in degree one

**Which comparison is proved?** For every small topological space $X$,
[CategoricalOne.lean](CategoricalOne.lean) gives an additive equivalence
from the path presentation to Mathlib's $H_1(X;\mathbb Z)$.
The declaration `AEC.Singular.Simplex.comparisonIso` assembles these
equivalences into a natural isomorphism of functors on `TopCat.{0}`.
Its source maps an edge by postcomposing the path with a continuous map.
Its target is exactly
`(AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 1).obj (AddCommGrpCat.of ℤ)`.
The comparison itself requires neither a basepoint nor connectedness.

**Where do the signs come from?** In barycentric coordinates $(a,b,c)$
on the standard triangle, set $t=c+b/2$ and $h=b/2$. The inverse sends
$(t,h)$ to $(1-t-h,2h,t-h)$. The two slopes use times $u/2$ and
$(u+1)/2$ along the broken edge. The base uses $u$.

| Omitted vertex | Oriented edge | Contribution |
|---|---|---|
| 0 | $1\to2$ | $+q$ |
| 1 | $0\to2$ | $-r$ |
| 2 | $0\to1$ | $+p$ |

[SimplexTriangle.lean](SimplexTriangle.lean) checks the parametrizations.
[SingularFaces.lean](SingularFaces.lean) proves both directions of
`triangle_iff` and shows that every singular two-simplex supplies a filling.
[IntegralChains.lean](IntegralChains.lean) evaluates the alternating
differential on the integer generator of each coproduct summand.
Thus the categorical boundary $q-r+p$ imposes precisely the relation
$p+q=r$ used in the path quotient. The one-simplex boundary is target
minus source.

**Why does this identify all classes?**
[ReducedComparison.lean](ReducedComparison.lean) constructs inverse maps
between the reduced path group and Mathlib's `opcycles 1`, the cokernel
of the degree-two differential. One composite is checked on path
segments. For the other, precompose with the quotient projection and
check every singular edge. The vertex map is injective by evaluation
of zero-simplices. The endpoint identity therefore identifies the
two kernels. The proof uses `homologyIsKernel` to lift cycles and
`homologyι_naturality` to check the induced maps. When paths from a
basepoint to all points are supplied, `hurewicz_simplex` identifies
the resulting Hurewicz isomorphism on a loop with the class of its
parametrized singular edge.

**What happens on the earring?** In
[CategoricalEarring.lean](CategoricalEarring.lean), `bridge` is the
component on the product subspace. The equation
`words (bridge x) = integralEquiv x` retains the reading proved in #15.
The permutation acts by the functor applied to `permute g`.
For each coordinate $i$, the winding of $x$ is the integer degree of
the image of $x$ under the functor applied to `coord i`.
The equivalence `circleEquiv` computes that degree using the winding
number of a loop. AEC traverses products left to right, while Mathlib's
endomorphism multiplication uses the reverse order. The proof
`end_product` records this reversal before passing to integers.

[CategoricalCost.lean](CategoricalCost.lean) transports both the
all-ones fiber and the space of additive right inverses. A permutation
acts on a section by reindexing its input and applying the induced
map to its output. Both directions of each equivalence preserve these
actions. The section space is inhabited, every orbit in either space
has cardinality $\mathfrak c$, and for either selection problem
`Fits` at budget $\kappa$ holds exactly when $\mathfrak c\leq\kappa$.
In particular there is no permutation-fixed additive section.

**Which interfaces were missing?** At the pinned
[Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SingularHomology),
the singular homology files provide the functors, homotopy invariance
and a degree-zero calculation. We found no supplied degree-one
comparison with this path quotient, loop-generator Hurewicz formula
or integral circle degree on the categorical object. The local proofs
above supply these interfaces. They use the existing simplicial
coproduct and kernel APIs. No compatibility hypothesis is left for
the earring. Higher degrees and other coefficient objects remain outside this comparison.

### The planar Hawaiian earring

The space in [PlanarCircles.lean](PlanarCircles.lean) is the subspace of
the complex plane defined by
$$
P=\bigcup_{i\in\mathbb N}\{z\in\mathbb C:|z-r_i|=r_i\},
\qquad r_i=\frac1{i+1}.
$$
The largest circle has center $(1,0)$ and radius one. Each circle passes
through zero. In Cartesian coordinates the equation is
$(x-r_i)^2+y^2=r_i^2$. Subtracting two such equations for distinct
indices gives $x=0$, and then $y=0$. Thus only the origin has multiple
circle labels.

**Which homeomorphism?** The declaration
`AEC.Earring.Planar.homeo` in [PlanarEarring.lean](PlanarEarring.lean)
sends the point on axis $i$ with parameter $t\in\mathbb R/\mathbb Z$ to
$$
z_i(t)=r_i-r_i\exp(2\pi\mathrm i t).
$$
This starts at the common point and runs counterclockwise. At zero the
formula gives the same value for every choice of label. On a single
circle the unit phase $(r_i-z)/r_i$ recovers the parameter. Away from
zero, tangency makes the label unique.

**Why does the topology agree at the origin?** Use the compact parameter
space $(\mathbb N\cup\{\infty\})\times(\mathbb R/\mathbb Z)$ with the
one-point compactification of the discrete index set. The map to the
product wedge sends $(i,t)$ to axis $i$ at $t$ and $(\infty,t)$ to the
origin. Each coordinate is continuous because the corresponding finite
index is clopen. This continuous surjection onto a Hausdorff space is a
quotient map. The radius extends continuously by $r_\infty=0$. The
formula above therefore gives a continuous map on the parameter space,
including the entire fiber at infinity. It descends to a continuous
bijection from the compact wedge to the Hausdorff planar subspace.
This proves continuity of the inverse as well.

**What gets transported?** [PlanarActions.lean](PlanarActions.lean)
proves that the homeomorphism for a permutation $g$ sends
$z_i(t)$ to $z_{g(i)}(t)$. On circle $i$ its formula is multiplication
by $r_{g(i)}/r_i$. This is a homeomorphism of the earring itself.
The [ambient extension question](#ambient-circle-permutations) imposes a further constraint.

[PlanarHomology.lean](PlanarHomology.lean) applies Mathlib's integral
singular homology functor to the homeomorphism and its inverse.
For winding coordinate $i$, collapse the other circles to the common
point, read the parameter on circle $i$, and apply the integer degree
isomorphism from #16. This specifies the coordinate convention even
though the disks enclosed by the planar circles are nested. The theorem
`original` recovers both the old winding map and #15's `integralEquiv`.
The theorem `permuted_turn` computes the winding at $j$ of a positive
turn on circle $i$ after reindexing as $1$ if $j=g(i)$ and $0$ otherwise.

[PlanarCost.lean](PlanarCost.lean) identifies both selection problems
equivariantly with those on the product wedge. On a section $s$ the
action sends input $b$ to $g_*s(b\circ g)$, where $g_*$ is induced
on homology. An additive section exists, yet no section is fixed by
all circle permutations. The same obstruction holds for lifts of the
all-ones sequence. Every orbit in either space has cardinality
$\mathfrak c$. For both problems, `Fits` holds exactly at budgets
$\kappa\geq\mathfrak c$, and `minimum_costs` gives the two minima.

### Ambient circle permutations

**Only the identity extends to the whole plane.** In fact, every
homeomorphism of $\mathbb C$ taking $P$ onto itself fixes the origin
and takes each circle $C_i$ onto itself. Even swapping the two largest
circles is impossible in the plane, although the swap is a homeomorphism
of $P$.

**Why must the circles be preserved?** In
[AmbientStabilizer.lean](AmbientStabilizer.lean), parameterize the image
of one circle and remove the preimage of the origin. This removes at
most one point, so the remaining parameter space is connected. Off the
origin, the retraction onto $C_j$ separates points on $C_j$ from all
others. On the first open set the retraction is nonzero, and on the
second it differs from the original point. Connectedness puts the
image in a single circle. Applying this argument to the inverse gives
a permutation. Theorems `fixes_circles` and `fixes_origin` require only
$F(P)=P$.

**Why is the permutation trivial?** For the closed disks
$D_i=\{z:|z-r_i|\le r_i\}$, [AmbientDisks.lean](AmbientDisks.lean)
proves
$$
D_j\subseteq D_i\quad\Longleftrightarrow\quad i\le j.
$$
If $D_j$ lies in $D_i$, its right endpoint $2r_j$ must be at most
$2r_i$, which forces $i\le j$.
Suppose $F(C_i)=C_{g(i)}$. Maximize $|F(z)-r_{g(i)}|$
on the compact disk $D_i$. An interior maximizer would have an open
image neighborhood contained in a closed ball with the maximizing
point on its boundary. This is impossible. The maximum is therefore
$r_{g(i)}$. Applying the same argument to the inverse gives
$F(D_i)=D_{g(i)}$. Thus $g$ preserves and reflects the order on
$\mathbb N$, whose only order automorphism is the identity.

[AmbientPermutations.lean](AmbientPermutations.lean) proves this for
arbitrary changes of parameter (`setwise_iff`) and for pointwise
agreement with `renameMap` (`extendible_iff`). The identity plane map
witnesses both converses. The theorem `reflection` shows why the two
conditions on a given map differ. Complex conjugation preserves every
circle and moves $1+i$.

**What does this cost?** [AmbientCost.lean](AmbientCost.lean) restricts
the two actions from [PlanarCost.lean](PlanarCost.lean) to the subgroup
of extendible circle permutations. The candidates and winding map stay
the same.

| Allowed permutations | Orbit of each all-ones lift | Orbit of each additive section | Minimum alphabet for either |
|---|---:|---:|---:|
| All intrinsic permutations | $\mathfrak c$ | $\mathfrak c$ | $\mathfrak c$ |
| Extendible permutations | $1$ | $1$ | $1$ |

The theorem `budget_gap` identifies exactly when the restriction changes
feasibility for both problems, namely $1\le\kappa<\mathfrak c$.
Every candidate is now fixed, so an internal selection exists. A
one-mark alphabet needs zero bits and an empty alphabet is inadmissible.
In fact, `many_fixed` proves that at least $\mathfrak c$ invariant
candidates remain for each problem. The zero-bit bound measures only
the information needed to break symmetry. It gives no algorithm for
constructing a section. These costs concern only the action on circle
labels. They do not classify the induced maps of
all ambient homeomorphisms that can also change the parametrizations.

## What do complexity controls measure?

### SAT padding separates marks from satisfiability

For a CNF `F`, add two fresh variables per pair, with one clause requiring
at least one variable to be true and a second requiring at least one to
be false. [SATPadding.lean](SATPadding.lean) proves that this adds
exactly `2 * k` clauses, preserves satisfiability, and gives an
equivalence between padded models and old models equipped with `k`
Boolean orientations. Its Boolean clause checker agrees with the
semantics. A supplied old assignment extends by using a fixed
orientation, and restriction recovers the old assignment.

The admitted automorphisms swap the two variables in each pair
independently and fix every old variable. Each padded-model orbit has
size `2^k`. On satisfiable inputs, an equivariant decoder with width
`b` exists exactly when `k ≤ b`, even without any finiteness premise
on the old model space. A named alphabet of orientations attains the
bound once an old model is supplied. The mark bound measures
the cost of respecting these swaps. The proof preserves the original
decision question and imposes no running-time bound on its solver.

### How long do the concrete SAT checker and padding reduction take?

[SATCheckerClock.lean](SATCheckerClock.lean) uses a raw CNF tree with a
declared variable count, zero-based unary indices, and Boolean signs.
The proposed assignment is a linked list of bits. Every raw formula
and certificate has a run, including out-of-range references and
certificates of the wrong length. The length check stops when the
header ends, after checking whether the certificate ends at that
position. Literal lookup consumes one index successor per list step.

Write `s` for the formula's unary encoding size. It includes a header
of length `n + 1`, an index and sign for each literal, and a marker for
each list cell and end. Lean proves the following bounds on abstract
constructor transitions.

| Routine | Time bound on every input |
|---|---|
| Check a certificate | `2*s + 3` |
| Validate and build the padded tree with `k` fresh pairs | `2*s + 20*k + 4` |
| Validate, pad, and write the resulting bits | `3*s + 22*k + 2*k*(2*(n + 2*k) + 8) + 5` |

The checker accepts exactly when the assignment has the declared
length, all references are in range, and every clause is true.
For accepted pairs, the assignment length is at most `s`, the
auxiliary evidence length is zero, and the checking time fits the
resource grade from [ComplexityResources.lean](ComplexityResources.lean).

[SATPaddingClock.lean](SATPaddingClock.lean) rejects malformed formulas
and gives a well-formed formula with `n + 2*k` variables and `2*k`
extra clauses on every valid formula. Its interleaved clause order
imposes the same constraints as the abstract padding theorem.
A checked satisfying certificate exists after padding exactly when one
existed before padding. The tree clock uses shared unary tails.
The separate bit writer charges every emitted bit and its proof bounds
the entire output, so the last bound includes copying the formula and
writing the fresh indices. These are clock theorems for the stated
unary tree and bit-list model. Uniform witness generation for general
SAT remains open.

### What changes when SAT integers use binary notation?

[BinarySATWire.lean](BinarySATWire.lean) writes the declared variable
count and each reference as a little-endian word. Each digit is preceded
by a one bit and a zero terminates the word. A literal has a separate
sign bit. Clauses and the outer formula use one bit per list cell and a
zero at the end. Zero extensions are legal encodings and the parser
preserves them. It rejects truncated fields and trailing data. Lean
proves both directions of the encoding contract. Parsing a writer's
output returns the original tree, and every accepted input is the
writer's output for the parsed tree.

Let `s` be the input wire length, `m` the separately supplied certificate
length, and `k` the number of requested fresh pairs. One request cell is
supplied for each pair. Lean proves the following clocks with no premise
on the input bits.

| Operation | Bit-step bound |
|---|---|
| Parse and require the end of the input | `s + 2` |
| Parse and check a certificate | `s + (2*s + m + 1)*(s + m + 2) + 6` |
| Parse, validate, pad, and write the output | `s*(s + 2) + 3*s + k*(2*(s + 2*k) + 23) + 4*k + 2*k*(4*(s + 2*k) + 8) + 8` |

[BinarySATArithmetic.lean](BinarySATArithmetic.lean) compares words a
bit at a time and proves the carry and borrow steps. The
[checker](BinarySATChecker.lean) scans the supplied certificate while
decrementing a binary address. Its clock is bounded by the certificate
and address lengths even when the address denotes a very large number.
The decoded natural numbers occur in the semantics and proofs.
Execution uses the bit lists themselves.

[BinarySATPadding.lean](BinarySATPadding.lean) generates fresh references
by binary increments, validates references and charges every output
bit. A malformed input has no accepted certificate and produces no
padded output. On every input, having an accepted certificate is
equivalent to the padding run returning an output with an accepted
certificate. The clock counts primitive bit and list steps in the
displayed model. Pair requests are explicit, so the input size includes
the number of pairs the reduction must write.

### What if one binary word requests all the pairs?

[CompactSAT.lean](CompactSAT.lean) supplies two bit strings separately.
The SAT wire has length `s`, the little-endian request has length `r` and
value `k`, and the input size is `n = s + r`. Empty and zero-extended
requests are legal. The reference operation `expand` asks the existing
padder for exactly `k` pairs. Its clock measures that pad call, excluding
the cost of preparing its list argument.

Every successful output has at least **`s + 16*k` bits**. Each pair adds
two clauses with four literals. Even with no reference digits, the list
markers, terminators and signs cost 16 bits. The count field never shrinks.
The writer pays for every bit. Conversely, `k < 2^r`, so substituting
`2^r - 1` for `k` in the preceding padding clock gives an upper bound
even on malformed inputs.

The empty CNF takes two bits. Requesting `2^m` pairs takes another
`m + 1` bits. Lean proves this source accepts the empty assignment,
expansion succeeds and the resulting wire needs at least `2 + 16*2^m`
bits. For every coefficient, degree and cutoff there is an index beyond
the cutoff with `c*(m + 3)^d < 2^m`. This obstruction comes from the
specified output format and says nothing about the hardness of deciding SAT.

[CompactSATContracts.lean](CompactSATContracts.lean) gives two choices
for a consumer. Write `P(s,k)` for the padding clock in the table above.

| Contract | Result | Production clock bound |
|---|---|---|
| Bounded, with pair cap `b` | `0` for overflow, `10` for invalid input, `11` followed by the full wire on success | `(b+1)*(n+4) + P(n,b) + 3` |
| Succinct | A framed request followed by the unchanged source | `2*r + 1 + s` |

The cap counts pairs. The decoder takes at most `b+1` binary predecessor
steps and refuses exactly when `k > b`, before parsing the source. Refusal
costs at most `(b+1)*(r+4)+2`. It carries no SAT verdict. Within the cap,
the success payload agrees bit for bit with the reference, and checked
satisfiability is preserved. The clock is polynomial for a fixed or
polynomially bounded cap. A large cap incurs its own cost.

The descriptor round-trips both input fields, including zero extensions.
It defers validation of the source. For any descriptor wire of length
`w` and proposed assignment of length `a`, the direct checker costs at
most `w + (2*w+a+1)*(w+a+2) + 8`. It checks the original assignment.
An accepted assignment exists exactly when the descriptor decodes and
its expansion has an accepted assignment. Materializing the expanded
formula or assignment still incurs its full size.

[CompactSATGrades.lean](CompactSATGrades.lean) treats the response wire
as the AEC witness. The verifier replays the operation and compares every
bit, stopping by the end of the expected response even on an oversized
proposal. For production bound `C`, the two `Uniform` constructions allow
`C` witness bits, zero auxiliary evidence bits, `2*C+1` verification steps
and `C` production steps. Workspace is a model charge of one cell per step
plus the buffered response, bounded by `2*C`. These are bounds in the
displayed machine model, without a claim about compiler or heap behavior.

For the explicit task even `Pointwise` fails under an eventually polynomial
witness budget. Under a charge of at least one step per emitted bit,
eventually polynomial production time also rules out `Uniform` and
`ByLength` producers, regardless of advice allowance. The controls cover
zero extension, the cap boundary, a refused request for `2^128` pairs,
malformed data, successful direct checking and a substituted request.

### How much do the fresh binary indices cost?

[CompactSATSize.lean](CompactSATSize.lean) computes the exact length
`L` of every successful output. Let `a` be the original variable count
and `w` the length of its stored word. Define `d(0) = 0` and
`d(t) = 1 + floor(log₂ t)` for positive integers. The final count
occupies `W = max(w, d(a + 2k))` digits. This maximum matters because
the incrementer preserves high zeros.

Each of the `2k` fresh indices occurs in two clauses, and each digit
takes two wire bits. The total number `D` of digits before duplication
and framing has a closed form. Lean proves the following identities by
accounting for each carry at a power of two.

```text
D = (a + 2k) W + 2^w − a w − 2^W
L = s + 2(W − w) + 16k + 4D
```

For example, one pair added to a count stored in three bits adds 40
wire bits when the count is zero. Starting at seven adds 46 bits,
since the second index and the new count cross the three-bit boundary.

The estimate `2k W` overcounts `D` by at most `4k`. Writing
`B = s + 2(W − w)`, the proved bounds are

```text
B + max(16k, 8k W) ≤ L ≤ B + 8k W + 16k.
```

Thus the total size is Θ(`s + k(1 + W)`). For the empty CNF requesting
`2^m` pairs, the exact length is `8·2^m·(m + 2) + 2m + 10`.
At `m = 8`, eleven input bits produce 20,506 output bits.

[CompactSATTime.lean](CompactSATTime.lean) also counts the work of
preparing the request list. A carry clears low one bits and a borrow
sets low zero bits. Tracking the number of ones makes these costs
telescope. In particular, for a cap `b ≥ k`, the decoder's step count
plus the number of ones in the request is `5k + r + 2`, with one
extra step if `b = k`. For `k > b`, the whole refusal takes at most
`5b + r + 6` steps and skips the source.

Let `V` be the number of original literal occurrences times `w`.
Every comparison scans the count word. On successful runs, Lean bounds
the reference padding clock and the full capped clock as follows.

| Operation | Lower bound | Upper bound |
|---|---|---|
| Reference expansion after request preparation | `V + L` | `V + 4L + 8` |
| Capped producer including request preparation | `r + V + L` | `r + V + 4L + 14` |

The full cost is Θ(`r + V + L`). The empty-CNF family exhibits the
logarithmic cost of index digits. A second family isolates validation.
Store one in `m + 1` bits and repeat variable zero `m` times in one
clause. Request zero pairs. The output is the unchanged `5m + 6` bit
wire, yet `V = m(m + 1)`. A linear bound in the input and output
lengths alone would fail for this checker.

[CompactSATBudget.lean](CompactSATBudget.lean) gives the same capped
producer a second AEC `Uniform` grade. For `n = s + r` and
`H = max(n, d(2b)) + 1`, its all-input production allowance is
`n(n+2) + 3n + 49b + 8bH + 14`. This replaces the earlier quadratic
dependence on the cap with a binary-width term and covers overflow,
invalid input and successful output. The replay and workspace charges
use the same conventions as above.

### Can we remove the repeated count scans?

Yes. [LinearSATValidation.lean](LinearSATValidation.lean) prepares a
comparison copy of the count once, removing only redundant high zeros.
The original formula remains intact for serialization. Every nonempty
suffix of the prepared word contains a one. When a reference ends first,
that fact settles the comparison in one step. If the count ends first,
the remaining reference digits still matter, including possible high
zeros. A reference of length `j` takes exactly `j + 1` comparison steps.

Lean proves agreement with the original validator for every formula.
For a parsed formula of wire size `s`, the new validation clock lies
between `s/2` and `s`. The complete source operation, including parsing
and framing checks, costs at most `2s + 3` on any input. An empty clause
can pass validation. It still cannot be satisfied.

[LinearSATPadding.lean](LinearSATPadding.lean) uses this validator in
`Compact.Linear.expand` and `Compact.Linear.bounded`. Prepare the fixed
program cap with `Linear.prepare`, at a one-time cost of its supplied
bit length plus one. The producer checks the binary request against
that prepared cap before reading the source. Within the cap, it validates
the source before constructing any pair markers. On success, doubling
the marker list costs exactly `2r + k + 1` minus the number of ones in
the request. The original writer then reproduces the reference output
bit for bit, including the original zero extensions.

| Operation or result | Lower bound | Upper bound |
|---|---|---|
| Successful uncapped expansion, including markers | `2r + L` | `2r + 4L + 9` |
| Successful capped production, including tags | `3r + L + 4` | `3r + 4L + 13` |
| Overflow, including malformed sources | `r + 3` | `r + 3` |
| Within cap, invalid source | | `r + 2s + 8` |

Here `r` counts the supplied request bits and `L` counts the explicit
padded formula bits before the two-bit tag. Successful production is
Θ(`r + L`), since `L` includes at least the original `s` bits. The exact
length and logarithmic fresh-index cost above still apply. The old
producer remains available for comparison. The two producers agree on
every response, and their AEC tasks are equal.

[LinearSATGrades.lean](LinearSATGrades.lean) gives the optimized
producer a `Uniform` grade. Write `n = s + r`, `b` for the fixed cap
and `H = max(n, d(2b)) + 1`. The separate allowances are

| Resource | Bound |
|---|---|
| Production time `T` | `4n + 45b + 8bH + 13` |
| Witness bits `R`, including tags | `n + 20b + 8bH + 2` |
| Auxiliary evidence bits | `0` |
| Verification time, even for an oversized proposal | `T + R + 1` |
| Workspace charge | `T + R` |

The time allowance falls by exactly `n² + n + 4b + 1` from the preceding
grade. The proof separates this budget improvement from the actual clock
on an individual input. In the [differential replay](LinearSATReplay.lean),
the zero-pair example with 512 repeated literals falls from 268,829 to
6,686 steps. With zero literals it rises from 29 to 30. These are steps
in the constructor model. The replay also exercises a request for
`2^128` pairs on both refusal and invalid-source paths.

### How do the SAT clocks compare with native execution?

On the repeated-reference family with 2,048 literals, the linear
validator ran **282 times faster** at the median. The whole capped
producer ran **30.4 times faster**. The difference matters because the
producer also parses, constructs and writes the formula. Both producers
emitted the same 10,248-bit response including its tag.

The [benchmark](benchmarks/sat/README.md) used native Lean 4.36.0 on
one logical CPU of a shared Linux VM. Each entry compares the original
and linear implementations in that order. Times are medians of nine
warm batches per arm. Memory is median first-call growth in the Linux
process resident high-water mark, measured in a fresh worker for each
sample. The [summary](benchmarks/sat/results/summary.csv) also gives
absolute peaks and timing quartiles.

| Workload | Modeled steps, original → linear | Wall time in µs, original → linear | Peak growth in KiB, original → linear |
|---|---:|---:|---:|
| Validate 512 references, 513-bit count | 263,683 → 1,541 | 2,539 → 26.3 | 52 → 28 |
| Validate 2,048 references, 2,049-bit count | 4,200,451 → 6,149 | 27,673 → 98.2 | 220 → 124 |
| Validate one reference, 4,097-bit count | 4,102 → 4,103 | 35.4 → 52.7 | 188 → 188 |
| Pad 2,048 references, 2,049-bit count, zero pairs | 4,220,957 → 26,654 | 29,993 → 987 | 96 → 64 |
| Pad 2,048 references, one-bit count, zero pairs | 18,461 → 16,414 | 605 → 637 | 64 → 64 |
| Emit 8,192 pairs from the empty CNF | 1,220,672 → 1,187,932 | 49,964 → 37,973 | 25,728 → 25,728 |
| Reject truncated source requesting 4,096 pairs | 20,502 → 22 | 302 → 0.297 | 2,364 → 0 |
| Refuse 8,192 pairs at cap 4,096 | 20,497 → 17 | 228 → 0.180 | 316 → 0 |

The model predicts where the optimization helps. The repeated count
scans disappear. When only one reference needs checking, preparing a
private count can instead cost more. On the one-bit padding control
the timing quartiles overlap despite the lower step count. On large
successful expansions both arms still write every index. The 8,192-pair
case grew the peak by the same amount in both arms. A zero in the last
column means the previous process peak was not exceeded.

For a concrete grade comparison, take the 2,048-literal wide count
with cap zero. The following charges are checked before timing.

| Resource | Original charge / limit | Linear charge / limit |
|---|---:|---:|
| Production steps | 4,220,957 / 105,031,760 | 26,654 / 40,997 |
| Response bits | 10,248 / 105,031,760 | 10,248 / 10,248 |
| Replay steps | 4,231,206 / 210,063,521 | 36,903 / 51,246 |
| Workspace cells | 4,231,205 / 210,063,520 | 36,902 / 51,245 |

All 20 cases agreed on outputs and respected their applicable bounds.
The grade charges one workspace cell per production step plus the
buffered response. It does not predict peak live bytes. The measured
times also include Lean's clock instrumentation and result release.
The [raw batches](benchmarks/sat/results/samples.csv) record a particular
machine run. CI rechecks the clocks, grades, output equality and summary
arithmetic without requiring the same timing on another host.

### Ranked marks cost more on parallel branches

[RankedBranches.lean](RankedBranches.lean) builds the directed graph with
edges from the source to each of `m` middle vertices and from each
middle vertex to the target. Its source-to-target walks are in
bijection with the middle vertices. For `m > 0`, the affirmative
verdict has zero mark cost. A branch name has exact minimum width
`Nat.clog 2 m`. A full ranking is a bijection from slots to branches
and has exact minimum width `Nat.clog 2 m.factorial`. The decoder
chooses the branch in its first slot. A policy authorizing every
vertex as a mark is infeasible for `m > 1`, at any width. Marking the
source leaves every permutation of the branches intact. The
four-branch control checks the two-bit and five-bit thresholds and the
endpoint obstruction.

### The same pigeonhole formula can require different evidence budgets

[PigeonholeControl.lean](PigeonholeControl.lean) encodes `n + 1` pigeons
and `n` holes in CNF. Each pigeon must occupy a hole, and each unordered
pair of pigeons is barred from sharing a hole. Lean checks that this
CNF encodes the negation of the totality-implies-collision tautology.
It proves unsatisfiability by extracting an injection from a putative
model and checks the two resolution steps for the two-pigeon, one-hole
instance.

The proof-format comparison uses a common length budget. An accepted
Frege proof within the budget and a resolution lower bound above it
give opposite admission results for the same formula.
`comparison_at_budget` takes those bounds as explicit hypotheses.
For the classical asymptotic control, Haken proved the exponential
resolution lower bound, and Buss gave polynomial-size Frege proofs
of the propositional pigeonhole principle. Those results are external
to this Lean development. [Haken (1985)](https://doi.org/10.1016/0304-3975(85)90144-6) · [Buss (1987)](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/php_PolyFrege/)

### Which resource claims survive a reduction?

[ComplexityResources.lean](ComplexityResources.lean) separates the costs of
writing a witness, writing its evidence, checking it, producing it, and
holding the workspace needed during production. An encoding specifies
input length and the first three costs. A machine model gives a fixed
program language and accounted executions. Claims about a complexity
class require proving that the accounting agrees with that class's
machine model.

| Claim | Quantification |
|---|---|
| `Pointwise` | Each well-formed input has some checked pair within the evidence budgets. |
| `Uniform` | One program emits the same pair the verifier checks, within the time and workspace budgets on every well-formed input. |
| `ByLength` | One supplied program description per input size serves every input of that size, with an additional bound on its length. |
| `RawAccounting.bounded` | The same production bounds hold on every raw code, including inputs outside the witness domain. |

The raw accounting interface requires agreement on well-formed inputs.
This matters when a search theorem promises a witness only on yes
instances but the time bound has to hold on all instances.
`Uniform.solution` constructs an AEC solution in the corresponding
program grade. Both producer interfaces imply pointwise evidence.
The constant-output control has short evidence at both inputs and
admits length-indexed advice when the sizes differ, yet it has no uniform
program in that model. When the sizes coincide, one description must
serve both inputs and advice also fails.
[ComplexityResourceControls.lean](ComplexityResourceControls.lean)

An existing AEC reduction can carry an evidence budget with proofs of
the witness length, evidence length and checking bounds. Pulling back a
uniform producer additionally requires a program compiler and proofs of
what it emits and what time and workspace it uses. Both forms of
transfer compose. Symmetry and mark authority are separate premises
when a reduction also needs to transport the marking policy.

### What exactly does the finite tape argument supply?

[FiniteAdvice.lean](FiniteAdvice.lean) proves that one tape works on all
tests when the sum of the bad-tape counts is strictly below the number
of available tapes. The two-tape control shows that having a good tape
for each test is insufficient. The positive theorem proves shared
existence. Producing a tape uniformly across input sizes is a further
program obligation.

The module also checks the finite observation bound used in the
black-box control. A transcript with at most `b` replies of each kind
extends to two tables, one for each candidate correct bit, both within
the error budget. A sample of more than `2*b` distinct tapes supports at
most one candidate bit within that budget. These lemmas concern explicit
finite tables and samples. An adaptive decision-tree lower bound would
also need a model of query histories and a proof that one adversary
serves every prefix.

### What still connects these controls to the five problems?

| Problem | Current interface and remaining obligation |
|---|---|
| P vs. NP | The unary and binary SAT checkers and padding reductions have clocks on all inputs of their respective models. Uniform witness generation remains open. |
| NP vs. coNP | The pigeonhole formats now embed into the length and checking budgets. The known proof-size comparison supplies premises for one family. A class-level claim needs a sound, complete proof system for arbitrary tautologies and a bound on all shortest proofs. |
| P vs. BPP | Shared finite advice and uniform advice generation have distinct obligations. To transfer the finite result, model amplification and use the tape count and error estimates for a program family. |
| VP vs. VNP | Size-indexed descriptions fit the nonuniform pattern. The next adapter needs an arithmetic circuit semantics over a fixed field, gate count and exact polynomial correctness. |
| L vs. NL | The producer grade has a workspace bound, and ranked paths already supply a marking control. A directed-reachability adapter needs read-only graph access, streaming witness output and a bound on working storage. |

## What the audit shows

The original executable fragment started from [#3 at 80823d7](https://github.com/larsbx/axiom-of-effective-choice/commit/80823d7f7342e4037462d83ac75901630777f763). The Lean 4.36.0 and Mathlib pins are unchanged. The old 56 declarations retain their receipts.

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

### General search audit

The base for this extension is [#4 at 15628bc](https://github.com/larsbx/axiom-of-effective-choice/commit/15628bc88f1fb7b7e5edf45bc76b9d11600ddefd). The 219 earlier receipts and both version pins are unchanged. The five additional receipts bring the total to **309 declarations**.

| Receipt | Entries | Verification scope |
|---|---:|---|
| [Kronecker](kronecker-axiom-audit.txt) | 27 | Exact interpolation, integer factors, Gauss's lemma and both directions of the rational test |
| [Primitive shift](shift-axiom-audit.txt) | 7 | Conjugate separation, generated-field equality and strict degree growth |
| [General cover](general-cover-axiom-audit.txt) | 24 | Exclusions, multiplicity, lifting and coverage in both directions |
| [Generation](generate-axiom-audit.txt) | 19 | Input validity, exhaustive search, soundness, absence and transport |
| [Controls](general-controls-axiom-audit.txt) | 13 | Scaled rationals, invalid samples, reducible inputs, menu errors and the shifted quartic |

Of the 90 additions, seven use no axioms, one uses only **propext**, three use **propext** and **Quot.sound**, and 79 use all three standard dependencies. This includes **Classical.choice** in the proof dependencies of the searches. No extra axiom, admitted proof or native decision oracle appears.

**shifted_quartic** checks the exact certificate by kernel reduction at the four points $0,2,-2,4$. **sqrt_three_exclusion** derives the invariant-root obstruction for every complex $z$ with $z^2=2$. Separately the executable replay tries the hints, rejects three altered quartic proofs, finds the marked root of $Y-X$, and searches without hints on the zero equation. It supplies the quartic witness explicitly. The general unhinted termination result comes from the proof.

### Accelerated search audit

Starting from [#5 at 80375ea](https://github.com/larsbx/axiom-of-effective-choice/commit/80375eaca481171f8005895b4d60ae6db3dbc2c8), four audits add 72 entries for a total of **381**. The [arithmetic](fast-arithmetic-axiom-audit.txt) and [proposal](fast-proposal-axiom-audit.txt) receipts each add 17. The [generation proofs](fast-generate-axiom-audit.txt) add 25 and the [controls](fast-controls-axiom-audit.txt) add 13.

Five additions use no axioms, one uses only **propext**, two use **propext** and **Quot.sound**, and 64 use those two plus **Classical.choice**. The original 309 receipts and toolchain pins are unchanged. [FastControls.lean](FastControls.lean) checks concrete examples by kernel reduction and proves the fallback equation for a cutoff. The IO benchmark and its clock are outside the axiom count.

### Adaptive search audit

Starting from [#6 at a8cf24b](https://github.com/larsbx/axiom-of-effective-choice/commit/a8cf24bc36735295706b66a8959bf1a943f311e7),
six additional receipts bring the total to **496 declarations** across
25 audits. The preceding 381 entries and both pins are unchanged.

| Receipt | Entries | Checked scope |
|---|---:|---|
| [Span solver](span-solve-axiom-audit.txt) | 40 | Exact elimination, lifting and reconstruction of the two multipliers |
| [Relations](relations-axiom-audit.txt) | 9 | Eventual existence and validity of the computed annihilator |
| [Rational factors](rational-factors-axiom-audit.txt) | 21 | Denominators, nonroot nodes, interpolation, normalization and exclusions |
| [Adaptive covers](adaptive-cover-axiom-audit.txt) | 21 | Field and outside roots, multiplicity and the two-index schedule |
| [Adaptive generation](adaptive-generate-axiom-audit.txt) | 17 | Termination, acceptance, coverage, fixed roots, absence and transport |
| [Controls](adaptive-controls-axiom-audit.txt) | 7 | Concrete kernel reductions and validity of the rational presentation |

Of the 115 additions, six use no axioms, one uses **propext** alone,
seven use **propext** and **Quot.sound**, and 101 use those two plus
**Classical.choice**. The classical dependencies include existence proofs.
The executable receives erased validity proofs. No new axiom, admitted
proof or native decision oracle appears. The benchmark driver, elapsed
times and observations about particular runs are outside this count.

### Single-evaluation and elimination audit

Starting from [#7 at ceea63a](https://github.com/larsbx/axiom-of-effective-choice/commit/ceea63af38503a82a3dac3a045c57f366d542698),
seven receipts add 76 declarations for **572 entries across 32 audits**.

| Receipt | Entries | Scope |
|---|---:|---|
| [Radix](radix-axiom-audit.txt) | 16 | Coefficient bound, signed decoding and divisor recovery |
| [Separation](radix-separate-axiom-audit.txt) | 6 | Conjugation, separation, simple roots and linear identities |
| [Recovery](radix-recover-axiom-audit.txt) | 8 | Row construction, eventual reduction and root recovery |
| [Complete search](radix-grid-free-axiom-audit.txt) | 9 | Coverage and termination of the bounded stages |
| [Direct path](radix-direct-axiom-audit.txt) | 13 | Proposal checking, selector correctness and transport |
| [Cost model](radix-work-axiom-audit.txt) | 19 | Instrumented elimination, probe, scan, stage and prefix bounds |
| [Controls](radix-controls-axiom-audit.txt) | 5 | Kernel reductions for signed digits, factor recovery, budget refusal, repeated roots and exclusion |

Five additions have no axiom dependencies, four use **propext** alone,
five use **propext** and **Quot.sound**, and 62 also use **Classical.choice**.
The proofs use classical algebra and analysis, including Mathlib's Mahler
measure bound. The executable evaluates integer and rational expressions.
The earlier 496 entries and dependency pins are unchanged. No new axiom,
admitted proof or native decision oracle appears. IO and benchmark timings
are outside the formal cost model.

### Input bit-cost audit

Starting from [#8 at 6ed9d1a](https://github.com/larsbx/axiom-of-effective-choice/commit/6ed9d1a34ad319f1ff6894f976ce8db362328a2e),
seven new receipts add **125 entries**, bringing the total to **697 across 39 audits**.

| Receipt | Entries | Checked scope |
|---|---:|---|
| [Integer roots](bit-root-axiom-audit.txt) | 27 | Widths, search interval, signs, exactness and metered products |
| [Fractions](bit-fraction-axiom-audit.txt) | 13 | Integrality, scaling, correctness, width and cost |
| [Generation](bit-generate-axiom-audit.txt) | 21 | Proposals, norm test, Bézout descent and sufficient conditions |
| [Bit costs](bit-cost-axiom-audit.txt) | 31 | Dense parser, original input size, polynomial identity, output bound and instrumentation erasure |
| [Soundness](bit-sound-axiom-audit.txt) | 10 | Substitution, fixed-field membership and norm obstruction |
| [Selection](bit-select-axiom-audit.txt) | 12 | No fallback on supported inputs, absence, transport and the joint bound |
| [Controls](bit-controls-axiom-audit.txt) | 11 | Signed and zero inputs, altered equation and witness, exclusions, inconclusive cases and fallback |

Five additions use no axioms, 11 use only **propext**, 48 use **propext**
and **Quot.sound**, and 61 also use **Classical.choice**. In particular,
**bounded** has the two-axiom receipt and **certified_bound** has all three.
No new axioms, admissions or native decision oracles appear. The 572 earlier
entries and version pins are unchanged. The clock, IO driver and timings
are outside the audit.

### Quantitative symmetry audit

Starting from [#9 at 3cee120](https://github.com/larsbx/axiom-of-effective-choice/commit/3cee1203976fb6f59f10755f391c2a0db710c4e6),
the [minimum theorem](quantitative-axiom-audit.txt) adds 19 entries
and the [gap family](evidence-gap-axiom-audit.txt) adds 17, for
**733 entries across 41 audits**. Nine additions have no axiom
dependencies, one uses only **propext**, one only **Quot.sound**, two
use both, and 23 also use **Classical.choice**. The last group includes
both minimum theorems and the exact and unbounded gap results. The
earlier receipts and toolchain pins are unchanged.

### Authorized marking audit

Starting from [#10 at d4d1cd4](https://github.com/larsbx/axiom-of-effective-choice/commit/d4d1cd45acab6fec851300ef5961ff5fe47a7e23),
the [scheme audit](authorized-axiom-audit.txt) adds 22 entries and the
[policy examples](authorized-examples-axiom-audit.txt) add nine.
The total is **764 entries across 43 audits**. One addition uses no
axioms, two use only **propext**, three use **propext** and **Quot.sound**,
and 25 also use **Classical.choice**, including the decoder equivalence,
the sharp thresholds and the unbounded overhead theorem. No earlier
receipt or version pin changed.

### Supplier and finite decoder audit

Starting from [#11 at 997ce20](https://github.com/larsbx/axiom-of-effective-choice/commit/997ce20c34a2d06798ed33a7c40c82b51ffa46ea),
the [decoder](finite-decoder-axiom-audit.txt) adds 26 entries, the
[supplier module](supplier-axiom-audit.txt) adds 25 and the
[controls](supplier-controls-axiom-audit.txt) add 21. The total is
**836 entries across 46 audits**. Of the additions, 27 use no axioms,
three use only **propext**, 26 use **propext** and **Quot.sound**, and
16 also use **Classical.choice**. The two-axiom group includes
**synthesize**, **synthesis_iff**, **dispatch** and **complete**.
The three-axiom group includes **plan** and **plan_iff**.
Earlier receipts and version pins are unchanged. The IO driver is
exercised separately from the axiom count.

### Cardinal information and impossibility audit

Starting from [#12 at 74be3ca](https://github.com/larsbx/axiom-of-effective-choice/commit/74be3caf08c0dfb4357d4b17e26d7ea1903d7f0e),
the ten new receipts add **169 declarations**, bringing the total to
**1,005 entries across 56 audits**. Of the additions, 20 use no axioms,
four use only **propext**, one uses only **Quot.sound**, 22 use those
two and 122 also use **Classical.choice**. The last group includes the
classification, the minimum theorem and both continuum orbit proofs.

| Receipts | Entries |
|---|---:|
| [Cardinal budgets](cardinal-information-axiom-audit.txt) and [grades](impossibility-axiom-audit.txt) | 32 |
| [Splittings](extension-splitting-axiom-audit.txt) and [ultrafilters](free-ultrafilter-axiom-audit.txt) | 40 |
| [Ramsey and separation](wild-orbit-axiom-audit.txt) and [words](earring-words-axiom-audit.txt) | 26 |
| [Winding](winding-axiom-audit.txt), [homology model](wild-homology-axiom-audit.txt) and [sections](wild-extension-axiom-audit.txt) | 57 |
| [Grade examples](grade-examples-axiom-audit.txt) | 14 |

The earlier receipts and dependency pins are unchanged. These are
classical existence and obstruction theorems. They make no claim of
an executable test on arbitrary infinite inputs.

### Singular homology and splitting audit

Starting from [#13 at dbed7df](https://github.com/larsbx/axiom-of-effective-choice/commit/dbed7df4914e20265b964179eed5b6e6cd7da2df),
16 additional receipts cover **247 declarations**, bringing the total to
**1,252 entries across 72 audits**. Two use no axioms, two use only
**propext**, two use **propext** and **Quot.sound**, and 241 also use
**Classical.choice**. Both section existence proofs use all three.
The choices are classical and supply no executable selector.
The reading and calibration assumptions occur as theorem arguments.

| Receipts | Entries |
|---|---:|
| [Tail representatives](tail-words-axiom-audit.txt) and [kernel equations](kernel-equations-axiom-audit.txt) | 25 |
| [Rank one](rank-one-axiom-audit.txt) and [extension argument](additive-section-axiom-audit.txt) | 18 |
| [Triangle](singular-triangle-axiom-audit.txt), [chains](singular-one-axiom-audit.txt) and [Hurewicz](hurewicz-one-axiom-audit.txt) | 45 |
| [Space](earring-space-axiom-audit.txt) and [reading](earring-comparison-axiom-audit.txt) | 37 |
| [Winding](geometric-winding-axiom-audit.txt), [nested loops](nested-loops-axiom-audit.txt) and [section](geometric-section-axiom-audit.txt) | 49 |
| [Comparison](winding-comparison-axiom-audit.txt) | 18 |
| [Word realization](word-traversal-axiom-audit.txt), [finite projections](finite-projections-axiom-audit.txt) and [bounds](projection-bounds-axiom-audit.txt) | 55 |

### Geometric comparison and cost audit

The [first comparison development](https://github.com/larsbx/axiom-of-effective-choice/commit/db9a1d3383dbe9f6529c32b972c0a5e7766dc462)
is extended by **109 declarations in nine receipts**, for a total of
**1,361 entries across 81 audits**. The sheet type uses no axioms,
the chart change uses **propext** and **Quot.sound**, and the remaining
107 entries also use **Classical.choice**. No separation axiom is added.

| Receipts | Entries |
|---|---:|
| [Cover](bouquet-cover-axiom-audit.txt), [turn lift](turn-lift-axiom-audit.txt) and [freeness](finite-freeness-axiom-audit.txt) | 44 |
| [Excursions](excursions-axiom-audit.txt), [words](excursion-words-axiom-audit.txt), [contraction](quiet-loops-axiom-audit.txt) and [bounds](excursion-bounds-axiom-audit.txt) | 38 |
| [Comparison](geometric-comparison-axiom-audit.txt) and [information cost](geometric-cost-axiom-audit.txt) | 27 |

### Finite fillings and limit audit

The [finite fillings](finite-fillings-axiom-audit.txt) and
[limit argument](uniform-fillings-axiom-audit.txt) add 11 entries each.
All 22 use **propext**, **Classical.choice** and **Quot.sound**.
This brought the total to **1,383 entries across 83 audits**.

### Full comparison audit

The construction after [#14](https://github.com/larsbx/axiom-of-effective-choice/pull/14)
adds **117 entries in 13 receipts**, bringing the total to **1,500 entries
across 96 audits**.

| Receipts | Entries |
|---|---:|
| [Signed turns](visit-turns-axiom-audit.txt), [order](visit-order-axiom-audit.txt) and [reading](ordered-reading-axiom-audit.txt) | 21 |
| [Ramps](ramps-axiom-audit.txt) and [straightening](straightening-axiom-audit.txt) | 30 |
| [Cancellation](cancellation-axiom-audit.txt), [parabolic bands](parabolic-band-axiom-audit.txt) and [support](band-support-axiom-audit.txt) | 24 |
| [Tiles](diagram-tiles-axiom-audit.txt), [noncrossing pairs](noncrossing-axiom-audit.txt) and [coordinate restrictions](tile-projection-axiom-audit.txt) | 20 |
| [Equicontinuity and separation](controlled-diagrams-axiom-audit.txt) and [full comparison](full-comparison-axiom-audit.txt) | 22 |

The list reduction lemma **survivor** uses **propext** and **Quot.sound**.
The other 116 entries, including both injectivity theorems, also use
**Classical.choice**. Neither separation nor a selection principle
specific to AEC is postulated. The construction uses classical choices
and an ultrafilter, so this proof gives no executable procedure for
producing a contraction.

### Categorical comparison audit

The seven additional audits bring the total to **1,622 entries across
103 audits**. The toolchain and Mathlib commit remain unchanged.

| Receipts | Entries |
|---|---:|
| [Triangle coordinates](simplex-triangle-axiom-audit.txt) and [singular faces](singular-faces-axiom-audit.txt) | 28 |
| [Integral generators](integral-chains-axiom-audit.txt) and [reduced chains](reduced-comparison-axiom-audit.txt) | 32 |
| [Degree one and naturality](categorical-one-axiom-audit.txt) | 23 |
| [Earring and circle comparison](categorical-earring-axiom-audit.txt) | 26 |
| [Splittings and selection costs](categorical-cost-axiom-audit.txt) | 13 |

Of the 122 new entries, `coeff` uses only `propext`. The other 121 use
`propext`, `Classical.choice` and `Quot.sound`. The audit replays the
existing 96 fixtures unchanged and compares the new declarations with
their recorded output. No new axiom or computational oracle is used.

### Planar comparison audit

The five planar modules add **96 entries**, bringing the total to
**1,718 entries across 108 audits**. All 96 use only `propext`,
`Classical.choice` and `Quot.sound`. The Lean and Mathlib pins and the
103 prior fixtures are unchanged.

| Receipt | Entries |
|---|---:|
| [Metric circles and parametrization](planar-circles-axiom-audit.txt) | 14 |
| [Compact quotient and homeomorphism](planar-earring-axiom-audit.txt) | 25 |
| [Retractions and permutations](planar-actions-axiom-audit.txt) | 18 |
| [Induced homology and winding](planar-homology-axiom-audit.txt) | 23 |
| [Additive sections and selection costs](planar-cost-axiom-audit.txt) | 16 |


### Complexity controls audit

The three fixtures add **51 entries**, bringing the total to **1,769
entries across 111 audits**. They use only the existing Lean axioms
`propext`, `Classical.choice` and `Quot.sound` where listed. The published
proof-size bounds are hypotheses of the comparison theorem, with no
new axioms.

| Receipt | Entries |
|---|---:|
| [SAT padding](sat-padding-axiom-audit.txt) | 15 |
| [Ranked branches](ranked-branches-axiom-audit.txt) | 24 |
| [Pigeonhole control](pigeonhole-control-axiom-audit.txt) | 12 |

### Ambient permutation audit

The four modules add **41 entries**, bringing the total to **1,810
entries across 115 audits**. The new entries use only `propext`,
`Classical.choice` and `Quot.sound`. The pins and all 111 earlier
receipts are unchanged.

| Receipt | Entries |
|---|---:|
| [Nested disks and their images](ambient-disks-axiom-audit.txt) | 7 |
| [Extension criteria, swaps and reflection](ambient-permutations-axiom-audit.txt) | 13 |
| [Setwise preservation of the earring](ambient-stabilizer-axiom-audit.txt) | 9 |
| [Restricted actions and exact costs](ambient-cost-axiom-audit.txt) | 12 |

### Complexity resource audit

The three fixtures add **54 entries**, bringing the total to **1,864
entries across 118 audits**. All 29 resource grade and transfer entries
are axiom-free. The controls use only `propext`, `Classical.choice`
and `Quot.sound` where listed.

| Receipt | Entries |
|---|---:|
| [Resource grades and transfers](complexity-resources-axiom-audit.txt) | 29 |
| [Finite shared advice and transcripts](finite-advice-axiom-audit.txt) | 9 |
| [Uniformity and pigeonhole controls](complexity-resource-controls-axiom-audit.txt) | 16 |

## What can effective choice add to the Riemann proofs?

Start with a witness the proof genuinely uses. The classical determinant
route needs one object whose nonvanishing and arithmetic divisibility are
both certified. The higher-rank Hodge route needs a pair of classes and
control of their mixed pairing as the polarization degenerates. The
arithmetic tensor curve route needs a coefficient whose local factors and
global function agree with those attached to the input representation.
For each route, ask which choices can be reproduced from the named input,
which hypotheses certify that rule, and what quantitative margin it leaves.

The first implemented example belongs in Arakelov N6. The inverse-Gram
bound makes a moment-fibre lower estimate explicit. The joint residual
certificate tests how much of that estimate a selected family of lifts can
lose. Across the first prime return a candidate can pass a fixed budget
with a joint certificate even when the separate column bounds exhaust that
budget. The finite benchmark measures the isolated prime contribution.
The full strip still has analytic enclosure and spanning obligations.
[Arakelov N6 proof and benchmarks](https://github.com/larsbx/arakelov-hodge-index/pull/17)

Three distinct selection questions follow. One can measure the cost of a
certificate for a fixed input, measure the external information needed to
choose a vector in a spectral space, and ask whether a certified witness
transports under a precise change of formulation. For instance, a harmonic
eigenspace and its orthogonal projector are invariant under a basis
change. Within a nonzero eigenspace, the unitary action contains $-1$,
which moves every unit vector. A vector choice can therefore require
external marks even if the eigenspace is determined. The arithmetic
subgroup and the available marks are part of the specification.

The [roadmap](ROADMAP.md) pins the comparison sources and gives an evidence
criterion for each of these questions.


### SAT clock audit

The checker and padding fixtures add **73 entries**, bringing the
total to **1,937 entries across 120 audits**. The audit covers the
constructor clocks, the raw rejection paths, and the link from the
concrete padding formula back to the abstract reduction.

| Receipt | Entries |
|---|---:|
| [Raw SAT certificate checking](sat-checker-clock-axiom-audit.txt) | 38 |
| [Padding and output serialization](sat-padding-clock-axiom-audit.txt) | 35 |

### Binary SAT audit

The four fixtures add **80 entries**, bringing the total to **2,017
entries across 124 audits**. They cover the wire correspondence, bit
arithmetic, certificate checking and serialization of padded formulas.

| Receipt | Entries |
|---|---:|
| [Binary wire and parser](binary-sat-wire-axiom-audit.txt) | 32 |
| [Bit arithmetic](binary-sat-arithmetic-axiom-audit.txt) | 14 |
| [Binary certificate checker](binary-sat-checker-axiom-audit.txt) | 18 |
| [Binary padding and controls](binary-sat-padding-axiom-audit.txt) | 16 |
