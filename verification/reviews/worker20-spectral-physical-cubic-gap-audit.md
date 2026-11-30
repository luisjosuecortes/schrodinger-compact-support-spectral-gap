# Independent audit of the physical integral cubic-gap theorem

**Reviewer:** worker-20, distinct from the author of the new
physical integral bridge and final transfer.
**Verdict: PASS.** Both directions of the equivalence between the
physical integral equations and the gauge equations are correct.
The final theorem transfers the entire actual nontrivial Dirichlet
classification, exact cutoff, leading coefficient and remainder,
with no additional existence or regularity assumption. This audit
supports release of the exact integral theorem, not a claim of a
formal Mathlib self-adjoint operator theorem.

The reviewed sources are
`CampaignII/SpectralPhysicalIntegral.lean` and
`CampaignII/SpectralPhysicalCubicGap.lean`. Previously successful
dependencies, including the reviewer's own modules, are treated
as established. Only their relevant interfaces and definitions
are inspected. No compilation or replay was performed.

## 1. Literal physical equations and integral semantics

The definition at PhysicalIntegral lines 29–34 is

```lean
def SpectralPhysicalIntegralEquations
    (u p Q : ℝ → ℝ) (a b E : ℝ) : Prop :=
  SpectralUniformContinuousOn p a b ∧
  ∀ x y, a≤x → x≤y → y≤b →
    HasSpectralRiemannIntegral p x y (u y-u x) ∧
    HasSpectralMixedIntegral (fun t => -E*u t) u Q x y (p y-p x)
```

Thus p is explicitly uniformly continuous on the interval;
the two identities are quantified over every closed subinterval.
The second identity is the actual combined Riemann–Stieltjes
integral in the existing framework. More precisely, for a finite
tagged partition with points x_i and tags t_i its sum is

    sum_i [-E u(t_i)(x_(i+1)-x_i)
            +u(t_i)(Q(x_(i+1))-Q(x_i))].

The limit is required for every sufficiently fine tagged partition,
with the ordinary epsilon/mesh quantifiers. These semantics follow
literally from SpectralGaugeStieltjes lines 18–25 and
SpectralTailRiemann lines 23–49. The first identity is the ordinary
all-tag Riemann integral of p. Neither is a selected numerical
mesh or a finite-dimensional surrogate.

In standard notation the two equations are

    u(y)-u(x) = integral_x^y p(t) dt,
    p(y)-p(x) = integral_x^y [-E u(t)] dt + integral_x^y u(t) dQ(t).

For precision, the Lean definition directly certifies the combined
sum in the second line. Separate existence of each constituent,
or identification with Mathlib's measure-theoretic integral, is
not part of that definition. The usual interpretation as the sum
of the Riemann and Riemann–Stieltjes integrals is valid classically
for the resulting continuous functions and Lipschitz Q.

The gauge equations have the literal form

    u' = p,
    z' = -Q p-E u,
    p = z+Q u

where the first two equalities are the established uniform all-tag
increment predicates and the third is pointwise on the entire
closed interval. In both directions the bridge assumes a<=b,
M>=0 and the Lipschitz bound on Q on [a,b]. There is no monotonicity,
sign, or positive-rise hypothesis needed for the equivalence itself.

## 2. Uniqueness of the actual mixed integral

PhysicalIntegral lines 9–25 prove uniqueness directly. If two
candidate values I,J differ, both epsilon/mesh definitions may be
applied with the positive tolerance |I-J|/2. A tagged partition
exists with mesh below the minimum of the two radii, since a<=b.
Its same mixed sum S must satisfy both strict inequalities.
But the triangle inequality gives

    |I-J| <= |S-I|+|S-J| < |I-J|,

a contradiction. This works also for a degenerate interval
and does not presume any existence or additivity result for
the mixed integral. It establishes exactly the uniqueness
needed in the reverse direction.

## 3. Gauge to physical integral equations

PhysicalIntegral lines 37–65 correctly derive the physical
equations from a gauge solution.

First, the Lipschitz bound gives uniform continuity of Q.
The existing gauge boundedness theorem yields a number B>=1
bounding u,p,z,Q and the second increment coefficient, without
requiring additional bounds from the caller. The proof enlarges
this to C=B+M, which is at least one, at least B, and at least
the given Lipschitz constant M.

The increment equation u'=p yields uniform continuity of p
via spectral_increment_derivative_uniform_continuous. Hence
the explicit uniform-continuity premise in the physical
predicate is proved, not assumed.

For arbitrary a<=x<=y<=b, the restriction of the first
increment equation gives the Riemann identity

    integral_x^y p(t) dt = u(y)-u(x).

The restriction of the second increment equation is rewritten
algebraically as z'=g-Qf with f=p and g=-Eu. The checked
spectral_mixed_ftc interface requires a common primitive F=u
with increment coefficient f, a primitive Z=z with increment
coefficient g-Qf, the Lipschitz bound on Q, and absolute bounds
on Q and f. Each premise is provided with the correct interval
and C. In particular the projections of the boundedness tuple
on lines 60–63 select |Q(t)| and |p(t)|, not the modified slope.

The resulting mixed integral is exactly

    (z(y)+Q(y)u(y))-(z(x)+Q(x)u(x)).

The actual pointwise physical slope equation identifies this
with p(y)-p(x) at both endpoints. All subinterval identities
and the uniform continuity of p have thus been established.
There is no differentiation of Q or appeal to an a.e. product
rule in this proof.

## 4. Physical integral equations to gauge

PhysicalIntegral lines 70–128 establish the converse without
presupposing differentiability of u or of Q, and without
presupposing an existing gauge function.

The physical definition provides uniform continuity of p.
Using the checked continuous-primitive existence theorem,
choose F with F(a)=0 and uniform increment coefficient p.
On [a,x], the Riemann FTC gives integral p=F(x)-F(a).
The physical identity on the same subinterval gives integral
p=u(x)-u(a). Uniqueness of the ordinary tagged integral then
proves

    u(x)=u(a)+F(x)

for every x in [a,b]. Since this is an equality of actual
functions on the closed interval, the congruence lemma
transfers the exact all-tag increment property to u with
coefficient p. Uniform continuity of u now follows from
the checked primitive uniform-continuity theorem.

The two functions u,p and the Lipschitz Q are uniformly
continuous. Their products and sums are uniformly continuous
by the checked uniform calculus. In particular

    G(t)=-E u(t)-Q(t)p(t)

is uniformly continuous. The proof constructs a normalized
primitive Z of G, with Z(a)=0, and sets

    z(t)=p(a)-Q(a)u(a)+Z(t).

This supplies an actual uniform increment equation z'=G,
and fixes the initial relation z(a)+Q(a)u(a)=p(a).

The remaining necessary relation must hold throughout [a,b],
not just at a. The proof derives finite bounds P,R on the
uniformly continuous functions p,Q. It sets C=1+M+P+R,
which satisfies every mixed FTC bound. Apply that theorem on
[a,x] using the newly constructed z and the previously
established increment equation for u. It gives the mixed
integral value

    z(x)+Q(x)u(x)-p(a).

The physical second identity gives p(x)-p(a) for the same
integrands and subinterval. The new mixed uniqueness theorem
identifies the values. Cancellation yields p(x)=z(x)+Q(x)u(x)
for every x in the closed interval. This is precisely the
missing gauge relation. Finally the algebraic rewrite
-Eu-Qp=-Qp-Eu supplies the expected second coefficient.

There is no circular use of the desired physical/gauge
equivalence: first the Riemann equation yields u'=p,
then continuous primitive existence yields z, then the
mixed FTC and its independent uniqueness yield the slope
relation. The construction preserves the original u,p
functions on the interval, including the endpoints. The
existential conclusion is a genuine z, not just a bound
or an assumed solution.

The resulting iff on lines 130–136 has precisely the
stated Lipschitz hypotheses and quantifies over the actual
functions u,p. Both directions are now discharged.

## 5. Nontrivial Dirichlet solutions in both directions

The physical spectral predicate at lines 140–144 is

```lean
def SpectralPhysicalDirichlet (E d a b : ℝ) (Q : ℝ → ℝ) : Prop :=
  ∃ u p : ℝ → ℝ,
    SpectralPhysicalIntegralEquations u p Q (a-d) (b+d) E ∧
    u (a-d)=0 ∧ u (b+d)=0 ∧
    ∃ x, a-d≤x ∧ x≤b+d ∧ u x≠0
```

It contains no gauge function, transfer matrix, spectral
characteristic, or initial-slope normalization. In particular,
the nontriviality witness is a nonzero value of u at an actual
point in the entire box; nonzero values outside the box are
not enough.

In the physical-to-gauge direction of
`spectral_physical_dirichlet_iff_gauge`, the preceding
construction yields z for exactly the input u,p. The checked
`SpectralGaugeSolutionOn.ofEquations` constructs a record
with value=u, slope=p, gauge=z and derives the required
boundedness fields. The original boundary conditions and
the original nonzero-value witness are passed to the gauge
Dirichlet predicate unchanged. No new nontriviality
assumption is introduced.

In the gauge-to-physical direction, the gauge record's actual
value and slope functions are used. The gauge-to-physical
theorem supplies the integral equations and the required
uniform continuity; again the two boundary equalities and
the same nonzero witness are passed unchanged. Thus both
existence and nonexistence statements at any energy transfer
by a genuine biconditional. This result applies to every
real E, not merely to positive wave numbers.

The interval hypothesis for this bridge is the closed-box
order a-d<=b+d. It is sufficient for both directions.
The final theorem will in fact satisfy strict order.

## 6. Exact transfer of the full cubic-gap statement

The hypotheses of `spectral_physical_cubic_gap` are identical
to those of `spectral_gauge_cubic_gap`: globally nondecreasing
M-Lipschitz Q with a<b, M>=0, Q(a)<Q(b), and Q constant on
both exterior half-lines. No additional regularity or
existence premises are present. The let-bound physical
fundamental family T is the same. The wrapper is a
direct transfer, not a second derivation of the gap
constant.

At lines 36–40, the final wrapper extracts the oscillator
functions c,s, beta, d0,K,R and all their properties from the
previously established gauge theorem and retains them
literally unchanged. These constants are chosen before d.
The normalized oscillator equations, beta's first-positive-zero
property, beta's bounds 2<=beta<=6, d0>0, K>0, R>=0,
positivity of the zero-energy C entry, and the exact
coefficient equation all survive.

Fix arbitrary d>=d0. Since d0>0 and a<b, the required
whole-box order a-d<=b+d follows. Restricting the global
Lipschitz hypothesis gives the exact premise of the
Dirichlet iff on this box, for every E. The wrapper takes
the two gauge energies E0,E1 and their ordered inequalities
unchanged. Its two applications of the backward implication
of the Dirichlet iff produce actual physical integral
solutions at those exact energies. For arbitrary real
E<=(beta/d)^2, composing the forward-and-backward equivalence
with the original exact classification yields

    SpectralPhysicalDirichlet(E,d,a,b,Q)
       iff E=E0 or E=E1.

This includes all negative energies, zero, and the upper
cutoff itself. It therefore proves the first two distinct
energies of the literal integral problem, not simply the
existence of two positive solutions. There is no conversion
of the cutoff to an open interval, no relaxation of the
classification, and no extra condition on the initial
physical slope of the resulting functions.

Finally the wrapper copies the three quantitative conclusions
without change. For total length L=2d+b-a, its exact statement
is

    |L^3(E1-E0)-K| <= R/L,
    K/2 <= L^3(E1-E0) <= 3K/2.

The retained coefficient is

    K=16 beta^2 sqrt((A(0)-D(0))^2+4)/C(0)>0,

where A(0),D(0),C(0) are the actual physical transfer
entries and the root denotes the previously certified
nonnegative discriminant root. The earlier independent audit
of the gauge theorem verifies the length and coefficient
arithmetic. No new arithmetic is needed in the physical
wrapper, and no factor or constant has changed.

## 7. Verification evidence and release scope

The final successful records inspected are

    formalizacion/verificacion/corte13/spectral-physical-integral-02.log
    formalizacion/verificacion/corte13/spectral-physical-integral-02.exit
    formalizacion/verificacion/corte13/spectral-physical-cubic-gap-01.log
    formalizacion/verificacion/corte13/spectral-physical-cubic-gap-01.exit

Both exit records contain 0. All five printed bridge
theorems and the final cubic-gap theorem depend only on
[propext, Classical.choice, Quot.sound]. No warnings or
errors appear in these final logs. The final log also
prints the complete theorem signature, which agrees with
the source. Both compiled oleans exist (398248 and 426648
bytes, respectively).

Source SHA-256 at review:

    SpectralPhysicalIntegral.lean
    62edb6eeb41339802cb154cb9a6b4f3b1d42b3b334956b231faf01711089e05b
    SpectralPhysicalCubicGap.lean
    ea3c3728026742b22a02cf1ec940e1476452fde67d593dfe3cd97afbd922795d

No material gap was found. The exact physical integral
theorem is ready for release within its literal scope:
actual real functions, ordinary tagged Riemann and
combined tagged Riemann–Stieltjes equations on all
subintervals, nontrivial Dirichlet solutions, exact first
two energies and cubic coefficient with an explicit
remainder.

The classical identification with eigenvalues of an
appropriate self-adjoint Schrödinger operator on L²
requires a separate analytic bridge. It must not be
described as a formal Mathlib operator/domain theorem.
Likewise beta is characterized as the first positive
zero of the normalized oscillator, and no separate
Lean equality with a named Real.pi constant is asserted.
The statement is for equal exterior lengths and the
specified globally monotone Lipschitz primitive with
strict rise; no extension to signed potentials or
arbitrary asymmetric tails is established here.

Only this review file was added. No source, existing
proof, cache, compilation record or root module was
changed; no build or replay was run.
