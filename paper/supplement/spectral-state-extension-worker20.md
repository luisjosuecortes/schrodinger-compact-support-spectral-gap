# Global extension of actual local two-state solutions

**Status:** kernel-checked finite gluing theorem, Corte 12. This
result concerns actual real functions with the existing uniform
all-tag increment property. It does not assume uniqueness or a
numerical solution.

Let f and g be arbitrary real-valued functions of three real
variables (position and two states). A state pair (u,p) on [a,b]
means precisely the two increment equations

    u' = f(x,u,p),    p' = g(x,u,p)

in the SpectralUniformIncrement sense. This is the predicate
SpectralStatePairOn in SpectralStateExtension.

## 1. Gluing

Suppose (u,p) is a solution on [a,c] and (v,r) is a solution on
[c,b], where a<=c<=b. Suppose u(c)=v(c) and p(c)=r(c).
Define U and P to equal u and p to the left of c, and v and r
to the right. The matching states make both definitions agree
with either original pair on its entire closed subinterval.
Consequently the right-hand-side functions evaluated at (U,P)
also agree with the original right-hand sides on each closed
subinterval, including c. Applying spectral_increment_congr_both
transfers each local increment equation to these common functions.
The previously verified spectral_increment_join combines the
two equations on the adjacent intervals into one on [a,b].

This proves spectral_state_pair_join. It neither assumes
derivative continuity as an additional hypothesis nor ignores
the interface: the common coefficient values at c are essential
and the existing join theorem controls increments whose endpoints
straddle c. The argument works for arbitrary f and g because
their values at the interface are determined by the same position
and matched states.

## 2. Global existence from a uniform local radius

Assume there exists a single delta>0 such that every subinterval
[c,d] of [a,b] of length less than delta admits a local solution
for every initial pair of real values at c. Then choose a finite
tagged partition of [a,b] with mesh less than delta using the
existing spectral_fine_partition. Induct on the successive
partition endpoints, maintaining actual real functions on the
interval from a to that endpoint, with the prescribed initial
values at a.

At the first endpoint a, apply local existence on [a,a].
At a successive endpoint choose a local solution starting at the
terminal state of the previous pair. The gluing theorem produces
a pair on the enlarged interval; its values at a are unchanged.
At the last partition endpoint b this yields the desired global
solution. The uniform radius is independent of the initial state
and of the subinterval; the hypothesis explicitly requires this.
Repeated endpoints and the degenerate interval a=b cause no
problem.

The certified theorem is

```lean
theorem spectral_state_pair_global_exists
    (f g : ℝ → ℝ → ℝ → ℝ)
    (a b δ s t : ℝ) (hab : a ≤ b) (hδ : 0<δ)
    (hlocal : ∀ c d : ℝ, a≤c → c≤d → d≤b → d-c<δ →
      ∀ U P : ℝ, ∃ u p : ℝ → ℝ, u c=U ∧ p c=P ∧
        SpectralStatePairOn f g u p c d) :
    ∃ u p : ℝ → ℝ, u a=s ∧ p a=t ∧ SpectralStatePairOn f g u p a b
```

## 3. Linear two-by-two specialization

For the system

    u' = A(x)u+B(x)p,
    p' = C(x)u+D(x)p,

assume all four coefficient functions are uniformly continuous
on [a,b], and that their absolute row sums are bounded by M>=0.
Assume separately the local theorem for intervals satisfying
M(d-c)<=1/2, for arbitrary initial values and the corresponding
restricted continuity and row-bound conditions.

Choose delta=1/(2(M+1)). This is positive even when M=0.
Whenever c<=d and d-c<delta, multiplying the inequality by
2(M+1) gives M(d-c)<=1/2. Uniform continuity and row bounds
restrict to subintervals. The preceding global extension
theorem applies with the two linear right-hand sides. This
proves spectral_linear_global_of_short with precisely the
interface required by the coordinator's independent local
Picard theorem. Its only remaining existence premise is that
local theorem; it does not assert the local existence argument
itself.

In particular, substituting A=D=0, B=1 and C=q recovers the
Schrodinger system u'=p, p'=qu once the local theorem is
supplied. There is no claim about operator domains or a
global eigenvalue theorem. Boundedness and uniqueness, when
needed, can be obtained separately from the established
uniform-increment and energy results.

## 4. Verification

New module CampaignII/SpectralStateExtension.lean imports
only the coordinator's already compiled SpectralGlobalTransfer.
The first check, session 98779, exited zero with no warnings.
CPU0 affinity, Lean 4.19.0, one Lean thread, timeout75, cached
dependencies only. All three public theorem axiom reports are
exactly [propext, Classical.choice, Quot.sound].

    formalizacion/verificacion/corte12/spectral-state-extension-worker20-01.log
    formalizacion/verificacion/corte12/spectral-state-extension-worker20-01.exit

Source SHA-256:

    8127b6f894def38f260b7eee6665f96db844c928663c6694ac37dae595043569

No old module or root import was edited or rebuilt.
Independent review and integration with the local existence
proof remain separate.
