# Physical gauge basis and exact global Dirichlet transfer

Worker 22, Corte 12. Four new checked modules implement the
literal global-to-piecewise equivalence and characteristic
equation for actual real gauge solutions. The independent
existence proofs of worker24 and the coordinator are imported
rather than repeated.

## 1. Actual gauge basis

Let Q be a real primitive, E a real energy. The equations are

    u'=p,   z'=-Qp-Eu,   p=z+Qu,

with both derivatives understood in the project's all-tag uniform
increment sense. The structure SpectralGaugeSolutionOn Q a b E
stores the functions value=u, slope=p, gauge=z, the equations,
and the bounds needed for the product rule.
SpectralGaugeSolutionOn.ofEquations derives those bounds from the
two increment pairs on a<=b. No additional boundedness of Q is
needed for this step. SpectralGaugeFundamentalOn Q a b E contains
two such solutions normalized in the PHYSICAL coordinates (u,p)
at a as (1,0) and (0,1), respectively. In particular the first
modified slope at a is -Q(a), not zero in general.

The checked gauge Wronskian lemma supplies a zero uniform
increment coefficient for uz_v-z_u v at equal energies.
The endpoint increment estimate with bound zero makes that
function constant at every point. By p=z+Qu and the corresponding
equation for the second solution,

    u r-p v = u z_v-z_u v.

Thus the physical Wronskian is constant even when Q has no
classical derivative. The physical normalized matrix has
determinant one everywhere. Applying the Wronskian identity to
an arbitrary solution and each normalized column gives the
two exact coordinates by the determinant-one inverse formula:

    u(x)=u(a) U(x)+p(a) V(x),
    p(x)=u(a) P(x)+p(a) R(x).

The modified slope has the same linear representation by
subtracting Q(x)u(x). Linear combinations of the actual
increment equations construct a solution for every desired
initial physical state, given the normalized basis.

These are `spectral_gauge_solution_wronskian`,
`spectral_gauge_fundamental_det`,
`spectral_gauge_fundamental_representation` and
`spectral_gauge_fundamental_realize` in
CampaignII/SpectralGaugeFundamental.lean.

## 2. Constant primitive tails and gluing

If Q=c throughout a closed tail, then p=z+c u.
The increment linearity and congruence rules yield

    p' = z'+c u' = -c p-Eu+c p = -Eu.

This converts the gauge solution to an actual scalar free
solution, with the identical physical value and slope.
Conversely, for a scalar free solution u'=p, p'=-Eu,
put z=p-c u. Both gauge equations then follow from increment
linearity and Q=c. No derivative of Q is needed. Both
constructions include the closed endpoints.

For adjacent gauge pieces on [a,c] and [c,b] with the same Q,
assume the physical values and slopes match at c. The gauge
values match automatically, since z=p-Q(c)u on both sides.
Define all three functions by the left piece for x<=c and
the right piece otherwise. Both increment equations on the
common functions follow from the existing all-tag gluing
theorem: their coefficient values agree at the interface,
including the coefficient -Qp-Eu. The resulting solution
record derives its bounds from its equations. In particular
the two tail constants need not equal one another; no false
matching of the modified slope across different primitive
values is performed. The common Q on the global interval
ensures one value at each respective join.

These constructions and matching identities are in
CampaignII/SpectralGaugeGluing.lean.

## 3. Global and piecewise Dirichlet equivalence

Take d>=0, a<=b, with Q constant equal to Q(a) on [a-d,a]
and equal to Q(b) on [b,b+d]. Define SpectralGaugeDirichlet
by existence of an actual global gauge solution with value
zero at both outer endpoints and nonzero initial physical
slope. Define SpectralGaugePiecewiseDirichlet by two scalar
free solutions on [0,d] and a central gauge solution on
[a,b], with their physical states matched in the natural
left-to-right order. The forward direction restricts the
global solution, converts the constant-Q tails to free scalar
solutions and translates them to [0,d]. The reverse direction
translates the scalar tails back, converts them to gauge
solutions with the common global Q, and joins twice using
physical matching. The result preserves the actual Dirichlet
endpoint values and nonzero initial slope. Thus

    spectral_global_gauge_dirichlet_iff_piecewise

is an equivalence of literal function-existence statements,
not an assumption that an abstract matrix describes a
solution. Degenerate individual pieces of length zero are
permitted by this theorem.

Let F be a normalized actual scalar free basis on [0,d] and
T a normalized physical gauge basis on [a,b]. Write

    c=F.left.value(d), s=F.right.value(d),
    A=T.left.value(b), B=T.right.value(b),
    C=T.left.slope(b), D=T.right.slope(b).

The certified free basis shape gives F.right.slope(d)=c and
F.left.slope(d)=-E s. Propagating a nonzero initial slope t
from the zero Dirichlet value gives the central initial
physical state (t s,t c). By the gauge representation its
terminal state is (t(As+Bc),t(Cs+Dc)). After the right free
tail the terminal value is

    t [B c^2+C s^2+(A+D)s c].

As t is nonzero, the terminal Dirichlet condition is equivalent
to the vanishing of the bracket. Conversely if the bracket
vanishes, realize initial state (0,1) by the free basis,
realize its terminal state by the central gauge basis, then
realize the central terminal state by the free basis.
All are actual functions satisfying their equations; their
physical data match. The computed terminal value is zero.

Both the piecewise criterion and its global composition are
checked in CampaignII/SpectralGaugeTransfer.lean:
`spectral_gauge_piecewise_dirichlet_iff` and
`spectral_global_gauge_dirichlet_characteristic`.

## 4. Lipschitz primitive and actual nontriviality

The final module CampaignII/SpectralGaugeTransferExistence.lean
wraps worker24's separately checked raw theorem
spectral_gauge_fundamental_exists into the canonical solution
and fundamental records, using ofEquations to discharge the
bounds. This is a wrapper, not a second ODE existence proof.
The noncomputable definition spectralGaugeBasis selects the
resulting normalized basis; the free basis is supplied by
the coordinator's spectralFreeBasis.

For any nondegenerate interval and an actual solution with
left Dirichlet value zero, nonzero initial slope is equivalent
to existence of a nonzero value at some interval point.
Indeed, if the function vanished everywhere, the certified
closed-interval constant-primitive lemma would force the
initial slope to vanish as well. Conversely, zero initial
value and slope give zero values everywhere by the physical
basis representation. The same representation gives uniqueness
of the physical state and the modified slope.

Define SpectralGaugeDirichletNontrivial by an actual gauge
solution with zero outer endpoint values and a nonzero value
witness within the global interval. For a globally Lipschitz
Q with constant M>=0 on [a-d,b+d], its restriction to the
center has the same Lipschitz constant. Both normalized
bases are now available without an existence premise.
The final theorem is

    CampaignII.spectral_global_gauge_dirichlet_lipschitz
      E d a b M Q hd hab hlen hM hQ hL hR

where hd:0<=d, hab:a<=b, hlen:a-d<b+d, hM:0<=M,
hQ:SpectralPrimitiveLipschitz Q (a-d) (b+d) M,
and hL,hR are the two closed-tail constant conditions.
Its conclusion is exactly

    SpectralGaugeDirichletNontrivial E d a b Q
      iff B c^2 + C s^2 + (A+D) s c = 0,

with F=spectralFreeBasis E 0 d hd and T=spectralGaugeBasis
Q a b E M hab hM (restricted hQ). All symbols on the right
are actual basis values or physical slopes at the specified
endpoints. No positivity of E, monotonicity of Q, or separate
normalization Q(a)=0 is required. There is no operator-domain
or spectral-existence premise beyond the already constructed
continuous functions. The statement uses equal free-tail
lengths; unequal tails would require the corresponding two
free matrices and is not asserted here.

## 5. Verification

Pinned Lean 4.19.0, cached local imports, CPU1, one thread,
timeout 75 seconds, each build individually and after resource
checks. Actual oleans emitted. Final successful records:

| Module | Session | Log stem in formalizacion/verificacion/corte12 | Exit |
|---|---:|---|---:|
| SpectralGaugeFundamental | 50119 | spectral-gauge-fundamental-worker22-01 | 0 |
| SpectralGaugeGluing | 54655 | spectral-gauge-gluing-worker22-02 | 0 |
| SpectralGaugeTransfer | 63023 | spectral-gauge-transfer-worker22-01 | 0 |
| SpectralGaugeTransferExistence | 29318 | spectral-gauge-transfer-existence-worker22-01 | 0 |

All sixteen printed axiom reports list exactly [propext,
Classical.choice, Quot.sound]. The gluing attempt 01 had only
a local token-spacing failure and is not counted as successful.
The final gluing log has a harmless unused-variable warning.
The source, olean, final logs, exit records and this proof
note are recorded in the hash manifest. No earlier source
or root module edited, no historical compilation replayed,
no Mathlib download or rebuild. The scope is the actual
uniform-increment gauge ODE, not an identification with the
self-adjoint operator domain for every measurable potential.
The common primitive's Lipschitz hypothesis supports
existence; the core physical transfer and gluing proofs
are valid under the explicitly supplied basis/equation data
without needing to differentiate Q.
