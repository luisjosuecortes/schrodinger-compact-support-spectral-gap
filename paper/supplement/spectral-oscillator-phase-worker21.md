# First zeros and exact local phase of the continuous unit oscillator

Corte 12, worker 21. The proof concerns actual real functions satisfying
the all-tag increment equations. It does not invoke trigonometric
functions, a preexisting value of pi, or any discretized ODE.

## 1. First-zero theorem from real completeness

The new theorem spectral_first_zero states that a K-Lipschitz real
function f on [a,b], with f(a)>0 and a nonpositive value somewhere in
the interval, has a first zero t in (a,b]. In particular f(x)>0
whenever a<=x<t.

Use the prefix predicate P(r): every x in [a,r] has f(x)>0.
Starting with [L_0,R_0]=[a,b], maintain P(L_i) and not P(R_i).
At the midpoint m retain [m,R_i] if P(m), and [L_i,m] otherwise.
The intervals are nested and their lengths are (b-a)/2^i. The
certified Archimedean estimate makes those lengths tend to zero.
Thus the left endpoints form a real Cauchy sequence; the existing
spectral_real_cauchy_limit supplies a real t. Nestedness and convergence
give L_i<=t<=R_i for every i.

For x<t choose a bracket of width less than t-x. Then x<L_i, so
f(x)>0. At each left endpoint f(L_i)>0, while failure of P(R_i)
gives a point z_i in (L_i,R_i] with f(z_i)<=0. Both points approach
t as the brackets shrink. Quantitatively, if f(t) were nonzero,
choose a bracket of width less than |f(t)|/(K+1). Lipschitz continuity
would contradict one of those two sign inequalities. Hence f(t)=0,
and f(a)>0 gives a<t. This is a first-zero theorem, unlike a bare
sign-changing IVT. The bisection is a completeness argument on the
actual functions, not an algorithm assumed to decide prefix positivity.

## 2. Unit norm and Lipschitz control

Let c and s on a closed interval obey the all-tag increments
corresponding to c'=-s, s'=c, with c(a)=1, s(a)=0.
The earlier increment-pair boundedness theorem supplies the finite
bounds required by the checked product rule. The derivative of
c*c+s*s is zero. Its exact endpoint difference is zero by the
increment endpoint bound with coefficient bound zero. Consequently

    c(x)^2+s(x)^2=1.

It follows that |c|,|s|<=1, and the two exact derivative bounds give

    |c(y)-c(x)| <= |y-x|,
    |s(y)-s(x)| <= |y-x|.

All these inequalities hold at every actual point of the interval.

## 3. First quarter and first positive sine zero

Assume the original interval has length at least three. Unit
Lipschitz continuity gives c(x)>=1-(x-a). Suppose c were positive
through a+3. Then s is nondecreasing there. Compare the primitive s
with the explicit parabola

    F(x)=(x-a)(a+2-x)/2.

On [a,a+1], F'=1-(x-a)<=c, so the exact tagged Riemann FTC and
monotonicity give s(a+1)>=1/2. Thus c'=-s<=-1/2 on [a+1,a+3],
giving c(a+3)<=c(a+1)-1<=0, a contradiction.

The first-zero theorem now gives the first c-zero alpha<=a+3.
Lipschitz continuity gives alpha>=a+1. On [a,alpha], c>=0, so s
is nondecreasing. For any a<x<=alpha choose
y=min(x,a+1/2)>a. The comparison c>=1/2 on [a,y] gives
s(x)>=s(y)>0. The invariant at alpha then forces s(alpha)=1.

Apply this same first-quarter theorem to the rotated pair (s,-c)
on [alpha,8] for the initial interval [0,8]. It satisfies the same
oscillator equations with normalized initial data. Its first
first-component zero beta obeys alpha+1<=beta<=alpha+3<=6.
At beta the original s vanishes and c=-1. The two first-quarter
conclusions give exactly

    1<=alpha<=3, alpha+1<=beta<=alpha+3, beta<=6;
    c(alpha)=0, s(alpha)=1, s(beta)=0, c(beta)=-1;
    c(x)>0 for 0<=x<alpha;
    c(x)<0 for alpha<x<=beta;
    s(x)>0 for 0<x<beta.

Thus beta is the actual first positive sine zero and alpha is the
actual first cosine zero. No abstract root location is substituted
for an actual point of the solution.

## 4. Exact quotient increments

On any interval where the unit invariant holds and c<=-1/2,
write R=s/c. For a<=u<=z<=v<=b and h=v-u, set
D=c(v)c(u), J=c(z)^2. Both D and J are at least 1/4.

The exact identity

    R(v)-R(u) = N/D,
    N = c(u)(s(v)-s(u))-s(u)(c(v)-c(u))

holds since the two denominators are nonzero. Take the two
all-tag increment errors at tolerance eta. Substituting them gives

    N-h = X+Y+Z h,

where
    X=c(u)(s(v)-s(u)-c(z)h),
    Y=-s(u)(c(v)-c(u)+s(z)h),
    Z=c(z)(c(u)-c(z))+s(z)(s(u)-s(z)).

The unit bounds and Lipschitz inequalities imply
|X|,|Y|<=eta h and |Z|<=2h, so |N-h|<=2eta h+2h^2.
Similarly the product difference satisfies |D-J|<=2h.
Since D,J>=1/4, |1/D-1/J|<=32h. Therefore

    |R(v)-R(u)-h/J|
      <= 4(2eta h+2h^2)+32h^2
      = 8eta h+40h^2.

For any eps>0 choose eta=eps/16 and restrict the mesh additionally
to h<eps/80. This proves the exact all-tag increment
SpectralUniformIncrement R (fun x => 1/(c x)^2) a b.
In particular it is not just a formal pointwise quotient rule.
Since 1/4<=c^2<=1, the exact FTC gives for every x<=y in the chart

    y-x <= R(y)-R(x) <= 4(y-x).

The ratio is strictly increasing and bi-Lipschitz.

## 5. Exact matching to the actual arctangent primitive

For beta as above use [beta-1/2,beta+1/2] inside [0,8]; this is
legitimate since beta>=2 and beta<=6. Unit Lipschitz continuity
from (c(beta),s(beta))=(-1,0) gives c<=-1/2 and |s|<=1/2
throughout the chart, hence |R|<=1.

Let phi be any actual normalized primitive supplied by the already
compiled SpectralArctanPrimitive module:

    phi(0)=0, phi'(r)=1/(1+r^2) on [-1,1].

The unit invariant gives (1+R(x)^2)c(x)^2=1, and hence the
outer coefficient times the inner coefficient is one. The all-tag
chain step is proved explicitly: R is increasing, so for ordered
u,z,v the corresponding ratio values are ordered valid tags for
the outer increment equation. The ratio gap is at most 4(v-u).
Apply the outer estimate with tolerance eps/8 and the inner with
eps/2, decreasing the spatial mesh by a factor four for the outer
estimate. The outer coefficient lies between 1/2 and 1. The sum
of the resulting two errors is bounded by eps(v-u). Thus phi(R(x))
has exact constant-one increment coefficient. Subtract the identity
function and use the global zero-coefficient increment bound:
phi(R(x))-x is constant. At beta, R(beta)=0, so

    phi(s(x)/c(x)) = x-beta

for every x in the entire half-unit chart, on both sides of beta.
The ratio secant bounds above hold throughout that same chart.
This identifies a true local oscillator phase, suitable for the
continuous quantization calculation, rather than an assumed
trigonometric parametrization.

## 6. Checked declarations and scope

New modules, all individually compiled exit 0:

- SpectralFirstZero.lean: spectral_first_zero.
- SpectralOscillatorZeros.lean: spectral_oscillator_unit_norm,
  spectral_oscillator_unit_bounds, spectral_oscillator_first_quarter,
  spectral_oscillator_first_half.
- SpectralOscillatorPhase.lean: spectral_oscillator_ratio_increment,
  spectral_oscillator_ratio_secant, spectral_oscillator_phase_near_zero.

All eight printed axiom reports are exactly [propext, Classical.choice,
Quot.sound]. Successful runs used CPU2, one Lean thread and a 75-second
timeout, with memory and free-space guards before each launch.
Final wall times were 17.00, 24.20 and 64.59 seconds; peak RSS
respectively 1256808, 1254476 and 1317264 KiB. Each module's initial
attempt failed with local tactic/elaboration issues, corrected in its
second attempt. The retained successful logs and exit files are
formalizacion/verificacion/corte12/spectral-first-zero-worker21-02,
spectral-oscillator-zeros-worker21-02, and
spectral-oscillator-phase-worker21-02 (each .log/.exit).

Source SHA-256:
- SpectralFirstZero.lean: 751791e8a9ee407e701694adfa02d14809ea957bcbb4bfaaf6af6f1d4c1b449e
- SpectralOscillatorZeros.lean: 86184906ed526f5955c20ea9a0edebd9b28bedac75925a88fa56f3849e74ab3a
- SpectralOscillatorPhase.lean: fe44aa5b09e9409f92cfffaa7c7b274ecb720f80a97150ba0d7a28510d41e757

The final free-space observation was 935332 KiB. The three compiled
objects total less than 3 MiB. No old build, broad cache, root edit,
trigonometric import, native computation, or numerical root search
was used.

The oscillator theorems require the actual normalized all-tag
solution pair on [0,8]. Its construction, scaling to other energies,
central transfer matching and the full operator spectral theorem
are separate obligations. The local phase equality is unconditional
under the displayed actual-function hypotheses. No optimal bounds
on alpha or beta, global phase parametrization or eigenvalue
identification is asserted here.
