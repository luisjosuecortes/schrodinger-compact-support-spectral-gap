# Independent review of the actual linear-system Picard existence proof

**Reviewer:** worker-20, distinct from the coordinator who authored
SpectralPicardStep and SpectralPicardExistence. Scope is the new
fixed-point construction, its uniform convergence, and the short
and global existence statements. The previously certified primitive
and real-completeness theorems are reused as checked interfaces;
their original proofs are not re-audited here.

**Verdict: PASS.** The new modules establish existence of actual
real functions for the continuous two-state linear system, with
arbitrary prescribed initial values. There is no remaining assumed
solution, convergence, local existence, or discretization premise.

## 1. The map is a map of actual continuous functions

In SpectralPicardStep.lean, lines 8–27, the structures record two
functions on the real line uniformly continuous on [a,b], and
four such coefficient functions A,B,C,D with both absolute row
sums bounded by M at every point of the interval. The map sends
(u,p) to the primitives of Au+Bp and Cu+Dp plus the specified
initial constants s,t. The normalized primitive is selected
from the earlier spectral_primitive_exists theorem, not supplied
by the caller. Uniform continuity of the integrands follows
from the actual function addition and product lemmas in
SpectralUniformCalculus. The result is again a uniformly
continuous pair by spectral_increment_primitive_uc.

Lines 66–82 prove exact initial values and all-tag increment
equations for the map. In particular, the increment coefficient
uses the input pair and the primitive is the output pair; it
is not an Euler step or a finite set of sampled values.

The relation SpectralPairDistance U V K is a componentwise
supremum bound at every point, not an assumed attained norm.
Its triangle inequality is the literal pointwise absolute
value triangle inequality. Its finite nonnegative bound
exists by uniform continuity on the bounded interval. No
compactness theorem about a space of functions is assumed.

## 2. Contraction

For two input pairs at distance at most K>=0, each row's
right-hand-side difference satisfies

    |A(u-v)+B(p-r)| <= (|A|+|B|)K <= MK.

Subtract the exact increment equations for the output pairs.
Their initial differences vanish. The existing endpoint
bound for actual primitive increments gives an output
difference at x of at most MK(x-a). Since M>=0 and
M(b-a)<=1/2, this is at most K/2. The second row is identical.
This is exactly spectral_picard_contraction (Step lines
140–178). The proof handles M=0 and a=b without dividing by
either M or interval length.

## 3. Cauchy convergence and a genuine fixed point

In SpectralPicardExistence.lean, the iteration S_0 is the
constant initial pair, S_(n+1) is its Picard image. Choose
K>=0 bounding the distance from S_1 to S_0. Lines 26–35
show inductively that every S_n is within 2K of S_0:
the contraction charges K from the image difference,
and the remaining triangle term is at most K. Applying
the same contraction inductively to arbitrary shifted
iterates yields the uniform bound

    dist(S_(n+k), S_n) <= 2K (1/2)^n

for every n,k. This proves uniform Cauchy convergence in
each component, by ordering the two arbitrary sufficiently
large indices and writing their difference as a natural
shift. There is no exchange of a pointwise and a uniform
quantifier in this argument.

I also inspected spectral_uniform_cauchy_limit in the
imported SpectralUniformCalculus (lines 106–151). For
each actual point of [a,b] it obtains a genuine real
limit by the checked real Cauchy-completeness interface.
For a uniform epsilon, it first chooses a Cauchy threshold
N independent of the point. It then compares any iterate
n>=N with a later iterate max(N,M), where M is the
pointwise convergence threshold for that point. The two
errors are less than epsilon/2. This gives convergence
uniform over the entire interval. A three-term triangle
inequality with one fixed uniformly continuous iterate
then proves uniform continuity of the limit. The geometric
vanishing lemma (lines 155–175) uses the checked reciprocal
bound and 2^n>=n+1; it makes no assumption of an unavailable
topology or exponential API.

Thus the two limiting functions form a SpectralContinuousPair
U. For arbitrary epsilon>0, choose N such that the
distance from S_n to U is at most epsilon/2 for every
n>=N. Then the distance from step(U) to S_(N+1) is at most
epsilon/4 by contraction, and the distance from S_(N+1)
to U at most epsilon/2. Hence step(U) and U are at distance
at most epsilon. For each point and component, a nonzero
difference contradicts this with epsilon half its absolute
value. Lines 84–100 therefore prove literal equality of
the two functions on [a,b], not merely an approximate
fixed point.

## 4. Short and global existence

The fixed equality transfers the exact initial values and
both exact increment equations using
spectral_increment_congr_both. The integrands already use
the same fixed pair U, so the right-hand-side equality
required there is reflexivity. The theorem
spectral_linear_short_exists has the stated restriction
M(b-a)<=1/2 but no bound on the prescribed initial values.

The theorem spectral_linear_global_exists (lines 130–142)
applies the previously certified spectral_linear_global_of_short
with the short-existence theorem as its explicit argument.
The four uniform-continuity hypotheses and both row bounds
are passed unchanged on the appropriate restricted interval.
The local theorem holds for every initial pair, as required
by the gluing interface. Thus no local existence hypothesis
remains in the final statement. In particular choosing
A=D=0, B=1, C=q yields actual Schrödinger increment solutions
for uniformly continuous q with a finite bound. The existing
classical derivative bridge applies to these equations.

The conclusion is an existence theorem on a finite closed
interval; it is not an operator-domain or eigenvalue existence
theorem. The uniform-continuity hypotheses are exactly those
in the current tagged framework. Uniformly continuous
coefficients on a compact interval have finite row bounds
by the established boundedness lemma, but the displayed
Lean statement explicitly accepts M and its bounds. No
uniqueness assertion or measurable-potential theorem is
hidden in the existence declaration.

## 5. Retained verification evidence

Read, without replay, the final logs and separate exit records:

    formalizacion/verificacion/corte13/spectral-picard-step-02.{log,exit}
    formalizacion/verificacion/corte13/spectral-picard-existence-01.{log,exit}
    formalizacion/verificacion/corte13/spectral-uniform-calculus-02.log

The two final exit records are zero. All three axiom reports
in each Picard module and the five inspected UniformCalculus
reports are exactly [propext, Classical.choice, Quot.sound].
The three cached oleans exist. Source hashes at review:

    SpectralPicardStep.lean
    2d4c567e29cc628c891a1d7c791ffe3fde31965fad5efe7538e845d61933de4e
    SpectralPicardExistence.lean
    5b5e7746819e82a83e5eba2909e01bd129d658ee82a78cb96d73c8ce56b4ce05

No substantive discrepancy, incomplete convergence argument,
or hidden solution-existence premise was found. This is
an author-distinct static review of the new Picard chain,
not a fresh compilation, complete dependency replay, or
claim of literature priority.
