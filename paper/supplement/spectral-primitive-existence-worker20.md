# Real completeness and primitive existence for uniformly continuous coefficients

**Status:** kernel-checked in Lean 4.19.0, Corte 12. The result
constructs actual real functions satisfying the uniform all-tag
increment equation on a closed interval. No numerical ODE,
unverified limit, extra completeness assumption, or measure-theory
import is used.

## 1. Exact completeness of real Cauchy sequences

Let s be an arbitrary sequence of real numbers satisfying the usual
pairwise epsilon-Cauchy condition. We first recover a limit using the
cached rational Cauchy-sequence representation of the reals.

For every real x and positive rational e, take a representing rational
Cauchy sequence f. Choose an index i after which all f(j) differ from
f(i) by less than e. The theorem Real.mk_near_of_forall_near from
Real.Basic implies that the real number represented by f differs
from the rational f(i) by at most e. This gives the certified
declaration spectral_rat_approx.

Choose a rational r(n) with |r(n)-s(n)| <= 1/(n+1). By the earlier
Archimedean upper bound spectral_real_nat_upper, these reciprocal
tolerances eventually lie below every positive real number
(spectral_reciprocal_eventually). The triangle inequality then gives,
for every e>0 and all sufficiently large n,m,

    |r(n)-s(m)| < e.

In particular the rational sequence r is Cauchy: at any positive
rational tolerance, apply the preceding statement with half that
tolerance and compare both r(n) and r(m) to s(m). Let R=Real.mk(r)
be the real defined by the rational Cauchy completion. For all
sufficiently large n, all sufficiently large r(j) differ from s(n)
by at most e/2. Applying Real.mk_near_of_forall_near a second time
gives |R-s(n)| <= e/2 < e. Thus the actual sequence s converges.

The independent, reusable declaration in SpectralRealCompleteness is:

```lean
theorem spectral_real_cauchy_limit (s : ℕ → ℝ)
    (hs : ∀ e > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, |s n-s m| < e) :
    ∃ x : ℝ, ∀ e > 0, ∃ N : ℕ, ∀ n ≥ N, |s n-x| < e
```

This statement does not assume that the original sequence is
rational, monotone, or nonnegative. In particular it is suitable
for pointwise limits of successive continuous-function iterates.

## 2. Clipped primitives of tagged partitions

Let a<=b and let f be uniformly epsilon-delta continuous on [a,b]
in the existing SpectralUniformContinuousOn sense. For any finite
tagged partition P of [a,b], with successive endpoints l_i,r_i
and tags t_i, define the actual function

    F_P(x) = sum_i f(t_i) (min(x,r_i)-min(x,l_i)).

For x in [a,b] this is the accumulated integral of the step slope
on that partition. It is also defined for every other real x.
In particular F_P(a)=0.

For a<=u<=z<=v<=b, put

    w_i = min(v,r_i)-min(v,l_i)-min(u,r_i)+min(u,l_i).

Each w_i is nonnegative: the clipped length of an interval
increases as its right cutoff increases. Telescoping over all
partition cells gives sum_i w_i=v-u, including cells of zero width.
If w_i is nonzero, then u<r_i and l_i<v. Thus, if both the mesh of
P and v-u are less than delta/2,

    |t_i-z| < delta

whenever w_i is nonzero. All tags and z belong to [a,b].

Given e>0, let delta be the uniform-continuity radius for e.
Then |f(t_i)-f(z)|<e for every contributing cell, while a
zero-weight cell contributes zero. Expanding the finite sums,

    F_P(v)-F_P(u)-f(z)(v-u) = sum_i (f(t_i)-f(z)) w_i.

The absolute value is at most e times the sum of the weights,
hence at most e(v-u). This is the exact all-tag estimate
spectral_clipped_increment. Its radius depends only on e and
the uniform continuity of f, and not on u,z,v or on the choice
of sufficiently fine partition P.

## 3. Existence and the all-tag increment property

For each natural n, choose a tagged partition P_n of [a,b] of
mesh less than 1/(n+1), using the previously certified
spectral_fine_partition. Write F_n=F_(P_n).

Fix x in [a,b] and e>0. Set eta=e/(2(b-a+1)). Choose a radius d
from the preceding clipped increment estimate with tolerance eta.
For n,m sufficiently large both P_n and P_m have mesh less
than d. Choose one additional fine partition T of [a,x] with
mesh less than d. At every cell of T use its tag in the
increment estimates for both F_n and F_m. The common f(tag)
term cancels, giving an absolute increment of F_n-F_m at most
2 eta times the width of that cell. Telescoping and using
F_n(a)=F_m(a)=0 gives

    |F_n(x)-F_m(x)| <= 2 eta (x-a) < e.

This proves spectral_clipped_cauchy without requiring a common
refinement of the two construction partitions.

Apply the exact real completeness theorem pointwise and choose
the resulting limit F(x) on [a,b] (values outside the interval
are unconstrained). At a, every F_n(a) is zero, so F(a)=0.

To pass to the uniform all-tag estimate, fix e>0 and choose the
radius d for the approximate estimate at tolerance e/2. Fix
arbitrary a<=u<=z<=v<=b with v-u<d. If u=v, the increment
identity is exact. Otherwise choose n sufficiently large that
the mesh of P_n is less than d and its pointwise approximation
errors at both u and v are less than e(v-u)/4. The triangle
inequality yields

    |F(v)-F(u)-f(z)(v-u)| <= e(v-u).

Although the index n can depend on u,v, the radius d cannot:
it came solely from uniform continuity. Thus F satisfies the
required uniform all-tag property. This proof uses convergence
of actual functions at actual real points, not a sampled
finite-dimensional approximation of the conclusion.

The two main declarations in SpectralPrimitiveExistence are:

```lean
theorem spectral_primitive_exists (f : ℝ → ℝ) (a b : ℝ)
    (hab : a ≤ b) (hf : SpectralUniformContinuousOn f a b) :
    ∃ F : ℝ → ℝ, F a = 0 ∧ SpectralUniformIncrement F f a b

theorem spectral_uniform_continuous_integral_exists
    (f : ℝ → ℝ) (a b : ℝ)
    (hab : a ≤ b) (hf : SpectralUniformContinuousOn f a b) :
    ∃ F : ℝ → ℝ, F a=0 ∧ SpectralUniformIncrement F f a b ∧
      ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
        HasSpectralRiemannIntegral f u v (F v-F u)
```

The second follows by restriction and the previously certified
tagged-partition fundamental theorem of calculus. It simultaneously
gives genuine integrals on every subinterval, with consistent
primitive differences. There is no extra boundedness assumption on
f, and the degenerate interval a=b is allowed. The existing
SpectralIncrementClassical theorems identify the primitive's
derivative at interior points and its one-sided within-interval
derivative at endpoints. An arbitrary initial constant can be
added to the zero-normalized primitive.

## 4. Relevance and limitations

This closes the previous primitive/integrability existence gap for
uniformly continuous coefficients. In particular it can supply
kinetic and energy primitives when the corresponding products have
uniform continuity, and can be combined with the new Cauchy
completeness lemma for a Picard construction of actual solutions of
u'=p, p'=q u. The latter ODE existence theorem, its parameter
dependence, shooting roots and a self-adjoint spectral theorem are
not asserted by these two modules. No claim of literature priority
is made.

## 5. Verification

Only the two new modules were compiled, after the coordinator
authorized CPU0. Each command used the pinned Lean 4.19.0 binary,
one Lean thread, a 75-second timeout, and the existing cached
dependencies. No old module, root import or other repository was
edited or rebuilt.

* SpectralRealCompleteness: session 57663, exit 0; all three
  printed axiom sets are exactly [propext, Classical.choice, Quot.sound].
* SpectralPrimitiveExistence: initial attempt 98500 failed on
  dependent-endpoint rewriting and finite-sum elaboration. These
  were repaired in the new source. Final session 65226, exit 0;
  all four printed axiom sets are exactly
  [propext, Classical.choice, Quot.sound].

Both successful runs have no warnings. The final sources contain
no sorry/admit or added axioms. Logs and separate exit records:

    formalizacion/verificacion/corte12/spectral-real-completeness-worker20-01.{log,exit}
    formalizacion/verificacion/corte12/spectral-primitive-existence-worker20-02.{log,exit}

Source SHA-256:

    SpectralRealCompleteness.lean
    761506a7df2db16636d5afb19df13ef8b471caef5abb078f514ee2529e36791a
    SpectralPrimitiveExistence.lean
    128ce1e73704bce9d9d3991465c2e12c415ce63dc3c2ff0acc06ad9f3c3fd63b

Independent author-distinct review and root integration remain
separate from these successful kernel checks.
