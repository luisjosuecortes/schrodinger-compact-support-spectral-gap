# Positive energy of nontrivial scalar and gauge Dirichlet solutions

Worker 22, Corte 12. The new module
`formalizacion/CampaignII/SpectralDirichletPositiveEnergy.lean`
discharges the kinetic-primitive premise of the strict weighted
Lyapunov result and excludes nonpositive energies in both literal
scalar and gauge formulations with nonnegative potential.

## The kinetic primitive is constructed

If u'=p in the uniform all-tag increment framework, the certified
derivative uniform-continuity theorem makes p uniformly continuous.
The new uniform calculus proves the same for p*p. The established
real primitive existence theorem therefore supplies an actual F
with F(a)=0 and uniform increment coefficient p^2. The tagged
FTC gives K=F(b)-F(a)=integral p^2. This is
`spectral_kinetic_primitive_exists`, not an extra premise.
Consequently `spectral_dirichlet_weighted_energy_strict_auto`
has exactly the earlier strict weighted assumptions except that
F and its increment equation have been removed. It gives J>1
from the nontrivial signed actual scalar Dirichlet ODE and the
tagged integral J of W times the Green diagonal.

The lemma `spectral_dirichlet_zero_of_kinetic_nonpositive`
uses the prior Green bound: any nonzero u(x) would force K>0.
Thus K<=0 implies u=0 on the entire interval. The closed-interval
constant-primitive theorem then gives p=0, including the
one-sided endpoint slopes. The interval must be nondegenerate.

## Scalar equation

Let a<b and V>=0 pointwise, E<=0. Suppose u'=p and
p'=(V-E)u in the all-tag framework, with the stated common bound
on u,p,(V-E)u and zero Dirichlet endpoint values. The certified
product energy theorem proves the literal tagged integral

    integral [p^2+(V-E)u^2] = u(b)p(b)-u(a)p(a)=0.

Since V-E>=0, its integrand dominates p^2. The constructed
kinetic primitive and integral monotonicity imply K<=0. Therefore
u=p=0 at every point. No energy identity is assumed as a premise.
This is `spectral_dirichlet_nonpositive_energy_zero`; the direct
eigenvalue implication `spectral_dirichlet_positive_energy`
concludes E>0 from any nonzero value of u on the interval.

## Gauge equation

Let the physical slope be p=z+Qu, with
u'=p and z'=-Qp-Eu in the same uniform increment framework.
Assume Q is monotone and Lipschitz on [a,b], E<=0, and the
explicit common bound required by spectral_gauge_energy.
Monotonicity of Q represents a nonnegative potential primitive
without requiring a pointwise derivative of Q.

The already certified mixed energy product theorem gives

    mixedIntegral(p^2-Eu^2, u^2, Q) = u(b)p(b)-u(a)p(a)=0.

The new `spectral_mixed_riemann_domination` is a comparison
principle between the two actual integral definitions. If the
ordinary integrand f is bounded pointwise above by the time
integrand g of the mixed integral, the Stieltjes coefficient h
is nonnegative, and Q is monotone, every mixed tagged term
dominates the corresponding ordinary tagged term. The width and
Q increments are nonnegative. Summing on a common sufficiently
fine tagged partition and comparing the two defining integral
errors proves integral(f)<=mixedIntegral(g,h,Q). No new
integrability hypothesis is needed beyond existence of the two
integrals in that lemma.

Apply it to f=p^2, g=p^2-Eu^2, h=u^2. The constructed ordinary
kinetic integral exists; the mixed energy identity proves
existence and value zero of the other integral. Hence K<=0.
The Dirichlet Green argument again gives u=p=0; p=z+Qu gives
z=0. This is `spectral_gauge_dirichlet_nonpositive_energy_zero`.
Its direct consequence `spectral_gauge_dirichlet_positive_energy`
proves E>0 from any nonzero solution value.

## Verification and scope

Eight printed declarations in the new module, all with exactly
[propext, Classical.choice, Quot.sound]. The first and final
individual build, session 86496, used CPU1, one Lean thread,
timeout 75 seconds, pinned Lean 4.19.0 and the existing cached
LEAN_PATH. Exit code 0; actual .olean emitted, no warnings.
Log/exit: formalizacion/verificacion/corte12/
spectral-dirichlet-positive-energy-worker22-01.{log,exit}.
No prior module replay, Mathlib fetch/build or root edit.

These are literal nonpositive-energy exclusions for actual
Dirichlet solutions under the stated nonnegative-potential
hypotheses. They do not construct a self-adjoint operator or
assert that every operator eigenfunction belongs to the
uniform-increment or gauge class. The gauge conclusion does
not assume that Q is differentiable or identify it with the
primitive of any particular measurable potential. Neither
theorem is a general spectral completeness or eigenvalue
enumeration assertion.
