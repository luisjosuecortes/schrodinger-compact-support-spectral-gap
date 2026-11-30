# Forced two-state stability and uniform energy dependence in the primitive gauge

**Status:** kernel-checked, Corte 13. This extends worker-21's
scalar Schrödinger stability argument to arbitrary two-by-two
linear systems with two independent forcing functions. The
proof concerns actual real functions satisfying the uniform
all-tag increment equations, not finite-step approximations
to those functions.

## 1. Short-interval forced estimate

Let a<=b and consider the actual equations

    u' = A u + B p + f,
    p' = C u + D p + g.

Here the four entries A,B,C,D and the two forcing functions
f,g are functions of the real position. Suppose that both
absolute row sums of the coefficient matrix are bounded by
M>=0, and that both |f| and |g| are bounded by T>=0.
Suppose also that both initial absolute state values are
at most R>=0. We first assume M(b-a)<=1/2.

An all-tag increment equation implies uniform continuity
of its primitive on the closed bounded interval by the
existing uniform calculus. Consequently u,p admit a common
finite bound H>=0 on that interval. This bound is obtained
from the already checked boundedness theorem, and is not
assumed as an additional hypothesis on the result.

If a common bound J>=0 for |u|,|p| is known, the absolute
row-sum estimates yield

    |A u+B p+f| <= M J+T,
    |C u+D p+g| <= M J+T.

By restricting the actual uniform increment equations to
[a,x] and applying the tagged integral endpoint bound,
each state component differs from its initial value by
at most (M J+T)(x-a). Under the short-interval condition
both components therefore have absolute value at most

    R+T(b-a)+J/2.

Put K=2(R+T(b-a)). Iteration of this implication, beginning
with H and enlarging the zeroth bound to K+H, proves the
bound K+H(1/2)^k for every natural k. The previously
checked geometric vanishing theorem lets us eliminate the
last term: if the absolute value of a component exceeded
K, some k would make the geometric remainder smaller than
that positive difference. Hence

    max(|u(x)|,|p(x)|) <= 2(R+T(b-a)).

This is spectral_linear_forced_short in SpectralLinearStability.
The auxiliary row estimate is spectral_linear_row_force_bound.
No strict positivity of M is required; both a=b and M=0
are allowed.

## 2. Full-interval propagation

Choose any positive natural n such that

    2M(b-a) <= n.

For each evaluation point x in [a,b], choose an equally
spaced partition of [a,x] into n cells of width at most
h=(b-a)/n. Each satisfies the short-interval condition
because Mh<=1/2. Apply the preceding exact estimate on
each cell, starting from the actual state at its left
endpoint. The subdivision is solely a propagation of
inequalities on actual solutions; it is not an ODE solver.

Write x_i for the partition points. Induction proves

    max(|u(x_i)|,|p(x_i)|) <= 2^i [R+T(x_i-a)].

Indeed, if the right side is J, the short-interval
estimate on [x_i,x_(i+1)] gives the bound

    2 [J+T(x_(i+1)-x_i)]
      <= 2^(i+1) [R+T(x_(i+1)-a)],

since 2^i>=1 and all lengths and T are nonnegative.
The final point is x. Thus for every x in the whole
interval we have the quantitative bound

    max(|u(x)|,|p(x)|) <= 2^n [R+T(x-a)].

The declaration spectral_linear_forced_stability proves
the two component inequalities explicitly. The count n
is the same for all x, and the forcing contribution
retains the distance from the initial point. No division
by M and no exponential-function infrastructure are
needed. Taking f=g=0 gives spectral_linear_homogeneous_bound:
each component is bounded by 2^n R. In particular these
estimates also give uniqueness of the linear system with
fixed initial values by applying the homogeneous bound
to the difference with R=0.

## 3. Stability under matrix perturbation

Let X=(u,p) and Y=(v,r) be actual solutions of homogeneous
linear systems with matrices H and H', respectively.
Suppose both matrices have absolute row-sum bound M
throughout the interval. Suppose the absolute row sums
of H-H' are at most delta>=0. Let the reference initial
norm be at most R, and the initial discrepancy at most S.

The difference satisfies the literal forced system

    (X-Y)' = H(X-Y)+(H-H')Y.

This equality follows by subtracting the corresponding
uniform increment equations and replacing their
coefficients by the algebraically equal displayed functions.
By Section 2 the reference state has componentwise bound
2^n R. Thus both forcing components are bounded by
delta*2^n R. Applying the full-interval forced estimate
to the difference gives

    max(|u(x)-v(x)|,|p(x)-r(x)|)
      <= 2^n [S+delta*2^n R*(x-a)].

This is the literal theorem spectral_linear_coefficient_stability.
It does not assume that the matrices are equal, the two
initial states agree, or the reference state is normalized.
It is stronger than a continuity assertion: it gives a
uniform explicit Lipschitz modulus on the interval.

## 4. Application to the common primitive gauge

Use the existing SpectralGaugeEquations predicate. For a
fixed common primitive Q, energy E, physical slope p and
modified slope z, it asserts

    u' = p,
    z' = -Q p-E u,
    p = z+Q u.

Substitute the last equality into the first two increment
coefficients. This gives the literal matrix system in
(u,z):

    u' = Q u+z,
    z' = (-Q^2-E)u-Q z.

The declaration spectral_gauge_linear_equations certifies
the conversion. It requires no derivative of Q and no
pointwise potential. In particular Q can be the continuous
primitive of an essentially bounded potential, when the
other relevant bridge hypotheses are established separately.

Assume |Q(x)|<=B, B>=0, and |E|,|F|<=L, L>=0. Both
matrices have the common absolute row-sum bound

    M=B^2+B+L+1.

Their difference at two energies has only one nonzero
entry, F-E in the lower-left position, so delta=|E-F|
is a valid row difference bound. Let (v,w) be the second
gauge state at F with reference initial norm at most R.
Let the initial discrepancy in the value and modified
slope be at most S. Define

    K(x)=2^n [S+|E-F|*2^n R*(x-a)],
    n>0,   2(B^2+B+L+1)(b-a)<=n.

By Section 3 both |u(x)-v(x)| and |z(x)-w(x)| are at
most K(x). The physical slopes p=z+Qu and r=w+Qv
therefore satisfy

    |p(x)-r(x)| <= |z(x)-w(x)|+|Q(x)| |u(x)-v(x)|
                 <= (B+1) K(x).

These three simultaneous inequalities are certified by
spectral_gauge_energy_stability in the new module
SpectralGaugeEnergyStability.

For identical initial values in the two gauge states,
with the reference initial norm at most one, take S=0
and R=1. A single uniform Lipschitz modulus valid at every
point in [a,b] is

    L0=(2^n)^2(b-a).

The value and modified slope differences are each bounded
by L0 |E-F|, and the physical slope difference by
(B+1)L0 |E-F|. This is spectral_gauge_energy_lipschitz.
For every finite interval and finite row bound a suitable
positive n exists by the established real Archimedean
bound. The stated estimate is uniform across the bounded
energy window, and can be used for endpoint shooting
characteristics and their continuity.

The results are a priori estimates for actual solutions.
The separately checked Picard existence theorem provides
such solutions when the matrix coefficients are uniformly
continuous. In this gauge that follows from uniform
continuity of Q and the checked uniform calculus. Neither
the estimates nor this connection alone proves that a
shooting characteristic vanishes, characterizes an operator
domain, or determines a spectral gap.

## 5. Verification and scope

New modules only:

    CampaignII/SpectralLinearStability.lean
    CampaignII/SpectralGaugeEnergyStability.lean

Both final checks used the authorized CPU0, Lean 4.19.0,
one Lean thread and timeout75 with the existing cached
dependencies. The final exit codes are zero. All five
linear-stability and three gauge-stability axiom reports
are exactly [propext, Classical.choice, Quot.sound].
The linear module has one harmless unused-variable
warning for the nonempty-interval premise hab in its
global estimate: the conclusion already restricts
evaluation to a<=x<=b. The gauge module has no warnings.
Initial attempts failed on absolute-value token spacing
and local elaboration; the final files are checked,
contain no sorry/admit, and introduce no new axioms.

Logs and separate exit records:

    formalizacion/verificacion/corte13/spectral-linear-stability-worker20-02.{log,exit}
    formalizacion/verificacion/corte13/spectral-gauge-energy-stability-worker20-02.{log,exit}

Source SHA-256:

    SpectralLinearStability.lean
    42b7169f24ce537fe9a87672e434cc05d1ebb6bcd4eba545bb31f55d6d1b96dc
    SpectralGaugeEnergyStability.lean
    870588992a1d581ac32d876282065fa8b73c1eee66e071ca2194fa9d19ed613c

The independent audit of the coordinator's Picard existence
chain is saved separately in
revision/worker20-spectral-picard-existence-audit.md.
No previous Lean source, root import, Mathlib cache, or
historical verification record was modified or rebuilt.
Author-distinct review of these new stability results and
root integration are separate tasks. No claim of optimality
of the constants or literature priority is made.
