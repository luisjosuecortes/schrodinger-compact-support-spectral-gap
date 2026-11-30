# Independent review of the final continuous gauge cubic-gap synthesis

Corte 13, worker 21. Read-only review of the coordinator-authored
characteristic/phase bridge, total-length conversion, and final gauge
wrapper. Existing proofs are used at their actual checked interfaces.
My own characteristic-root synthesis and oscillator lemmas are not
presented as independently re-audited. No Lean run, rebuild, numerical
experiment, or source edit was performed.

**Verdict: PASS within the stated actual-gauge-solution scope.**
No mathematical gap was found in the reviewed bridge, the leading
coefficient or factor 16, the fixed threshold, positivity, or the
exact classification. A conventional enclosure-independence proof
is recorded below using the existing physical transfer interfaces.
The Sobolev/operator identification remains a separately stated
analytic obligation.

## 1. Exact first-half-period characteristic/phase equivalence

In SpectralCharacteristicPhase.lean the literal characteristic at
positive wave number k is

    B(k²)c(kd)² + C(k²)(s(kd)/k)²
      + (A(k²)+D(k²))(s(kd)/k)c(kd).

The notation c,s denotes the actual normalized oscillator, not an
assumed trigonometric input. The checked theorem takes alpha,beta
with the two zero identities, normalized data and the specified
quadrant signs. Since alpha>=1 and alpha+1<=beta<=6, the local
half-unit chart at beta is contained in [0,8]. For d,k>0,
k<=u and du=beta, the argument theta=kd lies in (0,beta].

There are no characteristic zeros in 0<theta<=alpha: s>0,
c>=0, B,C,A+D>0, and the C(s/k)² term is strictly positive.
This includes theta=alpha, where c=0. Thus division by c is not
used at a cosine zero.

For alpha<theta<=beta, c<0. The expression factors exactly as
c(theta)² times the quadratic in z=s(theta)/(k c(theta)). Its
vanishing is equivalent to z being one of the two literal
impedance branches. Both are bounded in magnitude by M, and
Mu<=1/8 implies |kz|<=1/8. The forward direction still needs to
show that this root lies in the chart where the phase relation
was proved; merely assuming that it is close to beta would be
a gap. The source explicitly establishes it. If theta<beta-1/2,
let x=beta-1/2. The local oscillator bound c<=-1/2 on [x,beta]
and the exact integral of s'=c give s(x)>=1/4 from s(beta)=0.
The second-quadrant c<0 on [theta,x] gives s(theta)>=s(x).
On the other hand |s(theta)/c(theta)|<=1/8 and |c(theta)|<=1
give |s(theta)|<=1/8. Contradiction. Thus theta>=beta-1/2,
and the previously checked local phase identity applies.

For the reverse implication a residual zero gives

    theta-beta = phi(kz(k²)).

The normalized primitive phi of 1/(1+x²) is 1-Lipschitz
on [-1,1]; therefore |theta-beta|<=1/8. In particular the
same chart is valid, its cosine is at most -1/2, and both
s(theta)/c(theta) and kz lie in [-1,1]. The checked strict
secant lower bound for phi gives injectivity on precisely that
interval. Equality of the two phases gives equality of the two
arguments and hence the quadratic characteristic vanishes.

At theta=beta itself the characteristic is B(k²)>0,
since s(beta)=0 and c(beta)=-1; there is no root at the
upper endpoint. The theorem uses only k>0, as is essential
for division by k. It does not substitute k=0 into the
totalized Lean inverse and infer a zero-energy exclusion
from that expression. Nonpositive energies are excluded by
the separate gauge energy theorem. The unused hs_alpha premise
in the successful log is a harmless redundancy.

The proof covers the entire first positive half-period,
not merely a guessed window near its last zero.

## 2. Positive transfer band and literal shooting classification

The final theorem assumes a<b, a globally M-Lipschitz,
nondecreasing primitive Q with strictly positive rise Q(b)-Q(a)
and constant exterior values on the half-lines x<=a and x>=b.
This is not a hypothesis that Q is differentiable, nor that
its two exterior constants agree.

The actual gauge equations are

    u'=p, z'=-Qp-Eu, p=z+Qu,

with both differential equations expressed by all-tag increments.
The central matrix is in physical state coordinates (u,p):
A(E)=left.value(b), C(E)=left.slope(b),
B(E)=right.value(b), D(E)=right.slope(b).
The positive-band module obtains its zero-energy bounds
A,D>=1, B>=b-a>0, C>=Q(b)-Q(a)>0 and determinant one from
the checked gauge fundamental positivity theorem. Its uniform
entry estimates give positive e0,H,cmin and J>=0 independent
of d. Taking e0=min(1,k/(2(J+1))) where
k=min(1,b-a,Q(b)-Q(a)) retains strict positivity of B and A+D
and the positive lower bound C>= (Q(b)-Q(a))/2.
The same family is used in all subsequent theorems, with proof
arguments definitionally irrelevant. No assumed transfer matrix
is substituted for the actual normalized central solutions.

SpectralGaugeShootingReduction obtains the scalar free-tail
basis by exact dilation of the unit oscillator and invokes
the global gauge characteristic theorem. Physical state
matching is the correct interface: the modified slope z is
also matched automatically because Q is the same continuous
primitive at the join. The characteristic is precisely the
upper-right entry of the two free-tail/central-transfer
composition. In particular the free tail upper-right entry
is s(kd)/k, not s(kd) or k s(kd).

The checked SpectralGaugeDirichletNontrivial predicate quantifies
over an actual global gauge solution with zero endpoint values
and a nonzero value at some point of the interval. Its equivalence
with the nonzero initial-slope convention is separately proved
by the fundamental representation and the derivative of a
constant primitive. Thus the classification is not limited to
one assumed normalization or to a formal matrix eigenvector.

In SpectralGaugeTwoLevels both positive characteristic roots
produce actual nontrivial solutions at E_i=k_i². Conversely,
for every real E<= (beta/d)² with a nontrivial solution, the
nonpositive-energy gauge exclusion proves E>0. Its hypotheses
are derived from global monotonicity, Lipschitz continuity, and
the actual solution bounds, not an extra premise that E>=0.
The nonnegative real square-root existence theorem gives k>=0
with k²=E; E>0 gives k>0. Since beta/d>0, the energy cutoff
gives k<=beta/d. The characteristic-root iff applies and
therefore E equals one of the two exhibited energies.
Both reverse implications are immediate from actual existence.

This proves the exact classification for all real energies
below and at the cutoff, including zero and negative energies.
It identifies the first two distinct actual gauge shooting
energies, not merely two members of an unclassified list.
It makes no claim that there are only two energies above
the cutoff as well. The final theorem itself does not identify
these energies with an L² operator's eigenvalues or prove an
operator domain characterization.

## 3. Total length, factor 16, positivity and uniform quantifiers

The input to SpectralGapTotalLength is the checked bound

    |d³ g-K0| <= R1/d+R2/d²,

with d>=1, 0<=ell<=d, K0,R1,R2>=0. Put L=2d+ell,
x=ell/d in [0,1], and P=(2+x)³. Then

    L³ g=P d³ g,
    8<=P<=27,
    0<=P-8=12x+6x²+x³<=19x.

The last bound uses x²,x³<=x, not an asymptotic expansion.
Also R2/d²<=R2/d. The exact triangle inequality gives

    |L³ g-8K0|
       <= P|d³ g-K0|+(P-8)K0
       <= [27(R1+R2)+19ell K0]/d.

Since L<=3d, the right side is at most

    [81(R1+R2)+57ell K0]/L.

This is precisely the checked conclusion, including the factors
81 and 57. The proof does not require an extra sign assumption
on g.

Use my own checked characteristic-root theorem only at its
public interface: it supplies the actual normalized oscillator,
its first positive sine zero beta in [2,6], constants d0,K0>0,
R1,R2>=0 chosen before quantifying over d, and

    K0=2 beta² spectralDiscriminantRoot(A(0),D(0))/C(0).

The discriminant root is nonnegative and its square is
(A(0)-D(0))²+4; thus the conventional square-root notation is
unambiguous. C(0)>0 is proved by the positive-band lower bound.
The final wrapper takes

    ell=b-a>0,
    K=8K0,
    R=81(R1+R2)+57ell K0,
    d_min=d0+1+ell+R/K.

Every quantity is chosen before the universal quantifier over
all real d>=d_min. It ensures d>=d0, d>=1, d>=ell,
d>=R/K and d>0, so both the characteristic-root theorem
and the total-length conversion apply without any change of
constants depending on d. Because R<=d K and ell>=0,

    R/L <= K/2.

The exact remainder |L³(E1-E0)-K|<=R/L consequently gives
K/2<=L³(E1-E0)<=3K/2 for EVERY such d, not just along a sequence.
The factor 16 is 8 from converting the tail cube to the total
length cube, times 2 from the leading branch separation. In
particular the final exact formula is

    K=16 beta² sqrt((A(0)-D(0))²+4)/C(0)>0.

This is a fixed positive coefficient and an explicit finite
O(L^-4) error for the energy gap itself. The source exposes
the exact first-positive-zero assertion for beta. In conventional
classical calculus beta=pi by uniqueness of the normalized
oscillator and the standard sine/cosine solution. The final Lean
statement intentionally defines beta by this actual zero property
and does not assert an equality to a separately imported library pi.

## 4. Symmetric enclosing-interval independence

The existing SpectralTransferAlgebra.lean contains the checked
scalar identities zero_energy_padding_det and
zero_energy_padding_invariant; the latter asserts

    (A+qC)-(D+pC)-((l-p)+(r+q))C = A-D-(l+r)C.

At p=q this directly gives invariance of A-D. However, the
reviewed final source does not expose a dedicated theorem asserting
that two actual canonical gauge transfers on nested enclosures
satisfy the required padding identity, or that their final exact
leading coefficients agree. The older conventional
general-potential-spectral-gap.md, section 7, already records
the matrix proof for ordinary physical ODE transfer. Here is
the corresponding proof for the present actual gauge setting,
using only the already established physical transfer interfaces.

Fix the center of the enclosing intervals. Let [a,b] be one
enclosure, and enlarge it to [a-t,b+t] with t>=0. The primitive
Q is constant on the two added tails. Restrict either enlarged
normalized fundamental column to those tails. By
SpectralGaugeSolutionOn.toFree at E=0 it has the exact free
equations u'=p, p'=0 there. The zero-coefficient increment
bound gives p constant, and the constant-coefficient FTC gives
u(y)=u(x)+(y-x)p(x) for ordered points of either tail.
Thus physical state propagation through a free interval of
length t is exactly

    F(t)=[[1,t],[0,1]].

On the middle interval [a,b], the checked
spectral_gauge_fundamental_representation expresses the value and
physical slope of each restricted column by the canonical central
matrix T=[[A,B],[C,D]]. It uses arbitrary initial physical state,
so it applies to the output of the left free tail and is independent
of which normalized existence witness was chosen.
The right free tail then applies F(t) again. Applying these
three steps to both enlarged initial unit columns proves

    T'=F(t) T F(t).

Consequently,

    A'=A+tC, D'=D+tC, C'=C,
    B'=B+t(A+D)+t²C.

In particular A'-D'=A-D and C'=C. The normalized oscillator
half-period beta is independent of the enclosure and even of
the chosen existence witness: given two normalized pairs, regard
their s functions as solutions with slopes c of u''=-u and identical
initial data (0,1). The checked bounded solution uniqueness
theorem, with coefficient bound one and the unit bounds, gives
equality on [0,8]. If their first positive zeros differed, strict
positivity before the larger zero would contradict vanishing
at the smaller. Therefore beta is the same.

Both C and A-D, and hence

    16 beta² sqrt((A-D)²+4)/C,

are invariant under the symmetric enlargement. Two finite
enclosures with the same center are nested (or may both be
compared to a larger one), proving independence of the choice
of that symmetric enclosing interval.

This is an exact conventional deduction from compiled interfaces,
not a newly compiled Lean theorem. The identity also gives
the proper limitation: for unequal left and right additions p,q,
T'=F(q)T F(p), C'=C, and
A'-D'=A-D+(q-p)C. In general the uncorrected coefficient need
not be invariant under changing the center of the outer boxes.
For a fixed center x*, using an arbitrary enclosure [l,r] and
padding to a symmetric one gives the invariant combination
A-D-(l+r-2x*)C, in agreement with the older scalar padding
theorem. This does not assert independence under changing x*.

## 5. Existing verification records and source correspondence

Read the final successful records under
formalizacion/verificacion/corte13/:

- spectral-characteristic-phase-02: exit0, two standard-axiom reports.
- spectral-gap-total-length-02: exit0, one standard-axiom report.
- spectral-gauge-cubic-gap-02: exit0, one standard-axiom report
  plus the full final #check matching the source.
- spectral-gauge-positive-band-worker20-01: exit0.
- spectral-gauge-shooting-reduction-01: exit0.
- spectral-gauge-two-levels-01: exit0.

All observed axiom lists contain only propext, Classical.choice,
Quot.sound. All six corresponding .olean files exist and have
modification times no earlier than their sources. These facts
are existing verification evidence; no independent execution or
clean build is claimed.

SHA-256 of the three principal reviewed sources:

    SpectralCharacteristicPhase.lean
    8377620ba447fa372f7cdf4c4c364e21f4dfff2603906a0ce4205f6865c40bc8
    SpectralGapTotalLength.lean
    51ce7d780cd2adce1e1fc16cd083ddd2327f7f7e2ebc0766b3b821e4cbb6b1c9
    SpectralGaugeCubicGap.lean
    981e12377549f6ac09e6dfef4995b71f78ce26d77cd0552aa3a0b0b6a28f8303

SHA-256 of their successful logs, in the same order:

    f1a5f09f012eb68b02a523ad4d55bd7116543a35b43f93ad5f83bf93909e5464
    a95d222bff4c556d12b87193dd0b2cb8111af90f3dcea5c8561bcbb85548c1ca
    193b18e4a22061700f2786ce90c77f9be766b40be4de1f9c67efe44e6bdff814

Final disposition: no gap in the reviewed theorem and proof
interfaces. The leading coefficient is rigorously enclosure
independent in the conventional sense established above; a
dedicated checked actual-transfer padding corollary would be a
useful future addition, but is not claimed here. Preserve the
explicit gauge-versus-operator scope distinction. This review
is internal author-distinct source review of the specified
modules, not independent recertification of every dependency or
a literature-priority claim.
