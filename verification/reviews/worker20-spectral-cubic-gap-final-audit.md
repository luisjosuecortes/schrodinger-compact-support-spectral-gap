# Independent final audit of the actual gauge cubic-gap theorem

**Reviewer:** worker-20, distinct from the author of the final synthesis.
**Verdict: PASS.** The final statement and its proof in
`formalizacion/CampaignII/SpectralGaugeCubicGap.lean` are consistent.
The explicit hypotheses suffice for the actual two lowest distinct
Dirichlet gauge energies, their positive cubic-scale gap, and the
stated leading coefficient and remainder. There is no remaining
local existence, characteristic-root, positivity-band, or
quantization assumption in this theorem.

This is a static audit of the final synthesis and its dependency
interfaces, not a replay or a complete independent re-audit of the
underlying development. In particular the successful earlier modules
authored by this reviewer are accepted as prerequisites, not reviewed
again here.

## 1. Literal statement and scope

The theorem `CampaignII.spectral_gauge_cubic_gap` takes a fixed real
function Q, real a,b,M, and exactly the following hypotheses:

* a<b and M>=0;
* for every real x<=y, |Q(y)-Q(x)|<=M(y-x);
* for every real x<=y, Q(x)<=Q(y);
* Q(a)<Q(b);
* Q(x)=Q(a) for every x<=a and Q(x)=Q(b) for every x>=b.

In particular Q need not be differentiable, Q(a) need not be zero,
and no symmetry of Q is assumed. The two exterior intervals are of
equal length d, a feature of the stated problem.

The let-bound T is the actual physical fundamental family
`spectralGaugeFamily Q a b M` with the appropriate restriction of
the global Lipschitz hypothesis. Its columns have initial physical
value and slope (1,0) and (0,1). Write A(E), B(E), C(E), D(E) for
the resulting matrix entries at b, in the usual order:

    A(E) = (T E).left.value b
    B(E) = (T E).right.value b
    C(E) = (T E).left.slope b
    D(E) = (T E).right.slope b.

The existentially quantified oscillator functions c,s are actual
real functions on the interval [0,8], with c(0)=1, s(0)=0 and
the uniform all-tag increment equations c'=-s and s'=c. The
constant beta satisfies 2<=beta<=6, s(beta)=0, and s(x)>0 for
every 0<x<beta. Thus it is the first positive zero of this
normalized oscillator. The theorem itself uses this exact
characterization, not a named Mathlib trigonometric constant.

The spectral predicate in the conclusion is not a numerical
characteristic alone. Reading its definition in
`SpectralGaugeTransferExistence.lean`, lines 49–52, it is

```lean
def SpectralGaugeDirichletNontrivial (E d a b : ℝ) (Q : ℝ → ℝ) : Prop :=
  ∃ U : SpectralGaugeSolutionOn Q (a-d) (b+d) E,
    U.value (a-d)=0 ∧ U.value (b+d)=0 ∧
      ∃ x, a-d≤x ∧ x≤b+d ∧ U.value x≠0
```

The record describes actual functions satisfying the gauge
equations. The nonzero-value witness rules out the trivial solution
without imposing a shooting normalization on the conclusion.

All constants c,s,beta,dmin,K,R are chosen before quantification
over d. For every d>=dmin the conclusion produces E0,E1 with
0<E0<E1<(beta/d)^2, actual nontrivial Dirichlet gauge solutions,
and an exact iff for *every real* E<=(beta/d)^2. That iff includes
all negative energies, zero, and the upper cutoff itself. It
therefore identifies the first two distinct energies in the
literal gauge problem, not simply two roots somewhere in the
positive spectrum. It does not claim a description of all higher
energies or prove an abstract Hilbert-space spectral theorem.

## 2. Dependency discharge and root-to-energy cutoff

At lines 43–54 of the final source, the restrictions hQc and hmc
are the global Lipschitz and monotonicity hypotheses with the
irrelevant endpoint restrictions supplied. The established
positive-band theorem returns e,H,cmin,J with all the positivity,
uniform entry bound, determinant-one, and Lipschitz premises of
`spectral_characteristic_two_roots`. No choice of energy-dependent
fundamental solutions remains as a hypothesis.

The latter theorem, whose explicit interface is in
`SpectralCharacteristicRoots.lean`, lines 8–26, supplies the
oscillator data, fixed constants d0,K0,R1,R2 and all sufficiently
large d's two ordered roots:

    0<k1<k2<beta/d,
    characteristic(k)=0 iff k=k1 or k=k2
        for every 0<k<=beta/d,
    |d^3(k2^2-k1^2)-K0|<=R1/d+R2/d^2.

It also supplies K0>0, R1,R2>=0 and the exact coefficient equation.
The cutoff in this prerequisite is independent of any root
existence assumption. Its recorded construction uses
Z=2H/cmin and the common impedance Lipschitz bound Lz and chooses

    d0=1+beta+beta^2/e+8Z beta+2(Z+2Lz).

In particular d>=d0 ensures d>=1, beta/d<=1,
(beta/d)^2<=e and Z beta/d<=1/8, as well as the required strict
phase monotonicity inequality. These are sufficient conditions,
not claimed necessary thresholds. The displayed energy-band
implication uses d>=beta^2/e together with d>=1, so
beta^2<=ed<=ed^2. There is no dimensionally incorrect use of
a wave-number cutoff as an energy cutoff.

At lines 75–84 of the final source, the whole-box restrictions
of the original global hypotheses are supplied directly to
`spectral_gauge_two_levels_of_roots`. The flat-tail assumptions
are restricted to the closed exterior intervals. The already
obtained beta bounds give 0<beta and beta<=8. The same actual
central family and oscillator appear in the characteristic
classification; no unrelated fundamental matrix is substituted.

The two-level interface and proof in
`SpectralGaugeTwoLevels.lean`, lines 9–84, justify exactly the
claimed energy ordering and cutoff. Positive k below or at
beta/d has kd<=8, so the free-tail solution construction is
within its certified oscillator interval. The characteristic
equivalence is composed with the equivalence between shooting
normalization and the literal nontrivial Dirichlet predicate.
Squaring preserves the strict order of the two positive roots.
Conversely a nontrivial Dirichlet solution with E<=(beta/d)^2
has E>0 by the checked monotone-primitive nonpositive-energy
exclusion. Its nonnegative square root is strictly positive
and cannot exceed beta/d. The exact characteristic iff then
identifies E with k1^2 or k2^2. This addresses every real E in
the stated range, including the upper endpoint, without relying
on an unproved spectral ordering principle.

## 3. Independent coefficient and length arithmetic

The discriminant quantity in
`SpectralImpedanceRoots.lean`, lines 25–46, is the
nonnegative square root of (A-D)^2+4, not of (A+D)^2+4.
The determinant-one relation implies

    (A+D)^2-4BC=(A-D)^2+4.

Since C(0)>0, the two ordered zero-energy impedance roots of
C z^2+(A+D)z+B have separation

    z2(0)-z1(0)=sqrt((A(0)-D(0))^2+4)/C(0).

The checked two-root theorem supplies

    K0=2 beta^2 (z2(0)-z1(0))
      =2 beta^2 sqrt((A(0)-D(0))^2+4)/C(0).

This is consistent with the two first-order phase shifts of
the wave numbers about beta/d: their squared-energy difference
has leading coefficient 2 beta^2 times the impedance separation
when scaled by d^3. In particular the coefficient is strictly
positive. No extra factor of two from the quadratic formula is
missing: the two signed discriminants are separated by twice
the square root, and the common denominator is 2C.

The final source sets ell=b-a and total length
L=2d+ell, and uses K=8K0. Therefore the exact coefficient
printed in the theorem is

    K = 16 beta^2 sqrt((A(0)-D(0))^2+4)/C(0).

The factor eight is required because L/d tends to two, not one.
For the conventional cosine/sine identification of the
normalized oscillator, beta=pi, so the corresponding familiar
coefficient is 16 pi^2 sqrt((A(0)-D(0))^2+4)/C(0).
That identification is a conventional consequence of uniqueness
of the normalized oscillator; the final Lean theorem itself
uses beta and proves its first-zero characterization. It does
not import or state a separate equality with Mathlib Real.pi.

I independently checked the arithmetic in
`spectral_gap_total_length_bound`, which is the direct
length-conversion dependency. For d>=1, 0<=ell<=d, write
x=ell/d, P=(2+x)^3. Then 8<=P<=27 and

    0<=P-8=12x+6x^2+x^3<=19x.

For g=E1-E0 the tail-length error gives

    |d^3 g-K0| <= (R1+R2)/d.

Since K0,R1,R2 are nonnegative,

    |L^3 g-8K0|
      <= P |d^3 g-K0|+(P-8)K0
      <= [27(R1+R2)+19ell K0]/d.

Finally L<=3d and the numerator is nonnegative, so this is
at most

    [81(R1+R2)+57ell K0]/L.

The final source sets exactly R=81(R1+R2)+57ell K0 and calls
the length theorem with g=k2^2-k1^2. Its displayed
subtraction, length, powers and coefficient agree literally
with that prerequisite. There is no implicit asymptotic
replacement of 2d+ell by 2d.

## 4. Uniform enlarged cutoff and two-sided gap

The final chosen lower cutoff is

    dmin=d0+1+ell+R/K.

Here d0>0, ell>0, K>0 and R>=0, so dmin>0 and every
d>=dmin has d>=d0, d>=1, d>=ell and d>=R/K. In particular
the length-conversion hypotheses hold simultaneously with
the characteristic-root hypotheses. Also L>0 and

    R<=dK<=dK+ell K/2=(K/2)L,

which proves R/L<=K/2. The final two absolute-value
inequalities at lines 98–99 correctly give

    K/2 <= L^3(E1-E0) <= 3K/2.

The stronger explicit estimate retained in the conclusion is
|L^3(E1-E0)-K|<=R/L. Equivalently, since L>0,
|E1-E0-K/L^3|<=R/L^4. Thus the exact cubic leading
coefficient is established with a finite, uniform
fourth-order error; the positive lower bound is not merely
an assertion of an order upper estimate. The Lean
statement is this quantitative inequality, not a separately
formalized filter-limit theorem.

## 5. Verification and limitations

I read only the final successful compilation records:

    formalizacion/verificacion/corte13/spectral-gauge-cubic-gap-02.log
    formalizacion/verificacion/corte13/spectral-gauge-cubic-gap-02.exit

The exit record is 0. The log prints the exact complete
theorem signature, matching lines 16–42 of the source,
and its transitive axioms are exactly
[propext, Classical.choice, Quot.sound]. No warning or
error is in that final log. The compiled
`.lake/build/lib/lean/CampaignII/SpectralGaugeCubicGap.olean`
exists (1,127,920 bytes). The reviewed source SHA-256 is

    981e12377549f6ac09e6dfef4995b71f78ce26d77cd0552aa3a0b0b6a28f8303

No compilation, replay, dependency download, root edit, or
re-audit of the reviewer's own modules was performed.

There are no residual proof obligations in the literal
final theorem under its displayed hypotheses. The result
is unconditional relative to those hypotheses and the
standard foundational axioms. A classical interpretation
as the first two eigenvalues of the corresponding
Sobolev/L² self-adjoint Schrödinger operator requires the
operator-domain/weak-equation identification; that is
explicitly outside the formal statement and is not
certified by this audit. The statement also does not
cover signed or nonmonotone primitives, asymmetric tail
lengths, zero central rise, or an arbitrary potential.
These scope boundaries should be retained in the paper
and formal correspondence. No claim of literature
priority or external peer review is made.
