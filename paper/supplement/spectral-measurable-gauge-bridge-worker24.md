# A continuous primitive gauge for bounded measurable Schrödinger potentials

30 November 2026, worker 24, Corte 12. This note supplies a new actual-function formal bridge and a conventional proof plan for P2, the large-interval Dirichlet gap law for a fixed nonnegative essentially bounded compactly supported potential. Two new lightweight Lean modules have individually passed the kernel check. The identification with Lebesgue integration, the Sobolev operator domain, and the final trigonometric/asymptotic theorem remain conventional. The note also proves an independent uniform version of the gap law with explicit constants and a transfer estimate in a primitive norm rather than the previous L1 norm.

## 1. The precise regularity gap

The existing `SpectralUniformIncrement F f a b` quantifies uniformly over all tags t in every sufficiently short real interval [x,y], with error `|F(y)−F(x)−f(t)(y−x)|≤epsilon(y−x)`. On a nondegenerate compact interval it implies that F is C1 with derivative f, including the one-sided endpoint derivatives: this follows from the signed-pair estimate and uniform-continuity-of-derivative theorem already checked in `SpectralIncrementClassical.lean`. Conversely the classical mean value theorem gives the same increment property for C1 functions. Thus applying this assumption to both u'=p and p'=(V−E)u imposes continuity of (V−E)u everywhere. It is not the usual a.e. Schrödinger equation. Even an ordinary step potential with a nonzero jump where u does not vanish defeats that assumption. At zero energy the first normalized solution for V≥0 has u≥1, so classical differentiability with continuous derivative p' would force V to have a continuous representative. Modifying V on a dense null set (e.g. replacing zero by the indicator of the rationals) also changes the all-tag premise, even though it does not change the operator or any actual a.e. solution. Neither the current tagged Riemann calculus nor a redefinition of the value of V at a finite set of endpoints repairs this discrepancy for all bounded measurable V.

The remedy is to change the state, not to claim that a bounded measurable function is Riemann integrable.

## 2. An energy-independent continuous primitive gauge

Let V be real and essentially bounded on J=[a,b], with a<b. Define its genuine Lebesgue primitive

    Q(x)=integral_a^x V(t) dt.

It is Lipschitz with constant ||V||_infty and Q'=V a.e.; it is nondecreasing if V≥0 a.e. We allow an arbitrary additive constant in Q. For the first-order a.e. solution u'=p, p'=(V−E)u, put z=p−Qu. The product rule for AC functions gives

    u'=Qu+z=p,    z'=−Qp−Eu=−(Q²+E)u−Qz       a.e.       (1)

Both right-hand sides are continuous on J. The AC fundamental theorem therefore upgrades u and z to C1, and they satisfy the uniform all-tag equations of (1), even if V has no continuous or Riemann-integrable representative. This upgrade does **not** apply to p'.

Conversely, assume the actual uniform increments of u and z in (1), and p=z+Qu pointwise. Their continuous derivative characterization gives C1 u,z. Since Q is Lipschitz, p is AC. The a.e. derivative product rule gives

    p'=z'+Q'u+Qu'=(V−E)u

a.e. These arguments prove a bijective equivalence between the ordinary measurable-coefficient solution and the continuous gauge solution, with the physical slopes recovered at every point, including interfaces. The gauged coefficient matrix [[Q,1],[-(Q²+E),-Q]] is continuous, bounded on J and affine in E. It is not the previous special matrix [[0,1],[q,0]]; using the old scalar existence statement unchanged would be incorrect. A continuous 2-by-2 linear existence theorem is enough. At the initial point, if Q(a)=0, the physical and gauged initial slopes coincide; otherwise initialize z(a)=p(a)−Q(a)u(a).

For two solutions (u,p,z) at E and (v,r,w) at F with the *same* primitive Q, the physical Wronskian u r−p v equals u w−z v identically. The product rule applied only to the C1 quantities u,z,v,w gives

    (u w−z v)'=(E−F)u v.                                   (2)

Thus common-energy determinant conservation and distinct-energy orthogonality require no derivative of Q in the proof. This is especially convenient in the currently cached all-tag calculus. In the formal theorem the common bound on the four functions and their continuous increment coefficients is explicit. In conventional mathematics it is automatic on a compact interval.

## 3. Mixed Stieltjes calculus with an actual limit over all tagged partitions

For any Lipschitz Q (not necessarily monotone), define a mixed integral of g dx+F dQ by the limit of the sums

    S_P = sum_i [g(t_i)(x_(i+1)−x_i)+F(t_i)(Q(x_(i+1))−Q(x_i))],

over **every** sufficiently fine tagged partition with arbitrary real tags t_i between consecutive endpoints. Zero-width subintervals contribute zero. This definition is `HasSpectralMixedIntegral`; it uses the already checked `SpectralTaggedPartition`, not a shooting mesh.

**Mixed FTC.** Suppose F has uniform increment coefficient f, Z has uniform increment coefficient g−Qf, and Q is B-Lipschitz, with B≥1 bounding |Q| and |f| on J. Then the mixed integral exists and equals

    (Z(b)+Q(b)F(b))−(Z(a)+Q(a)F(a)).                        (3)

Proof: put W=Z+QF. For x≤t≤y, let h=y−x. The exact local error `W(y)−W(x)−g(t)h−F(t)(Q(y)−Q(x))` equals the sum of the following four terms:

    Z(y)−Z(x)−(g(t)−Q(t)f(t))h,
    Q(t)[F(y)−F(x)−f(t)h],
    [Q(y)−Q(t)][F(y)−F(t)],
    −[Q(x)−Q(t)][F(x)−F(t)].

Choose the two uniform increment tolerances equal to eta≤1 and the common mesh bound additionally ≤eta. The first two terms have absolute values ≤eta h and B eta h. On the two subintervals, the uniform F increments give |F(y)−F(t)| and |F(x)−F(t)| ≤(B+1)h. The Q differences are at most Bh. Each cross term is at most B(B+1) eta h. The total error is at most C eta h with C=1+B+2B(B+1). Summing telescopes to W(b)−W(a), with total error at most C eta(b−a). Taking eta=min(1,epsilon/[C(b−a+1)]) gives a strictly smaller error than epsilon, for all such tagged partitions. This is the actual convergence assertion in `spectral_mixed_ftc`.

If Q is nondecreasing, g≥m and F≥c pointwise, every mixed sum is at least m(b−a)+c(Q(b)−Q(a)), by positive widths and positive primitive increments. Arbitrarily fine partitions exist, so the same lower bound holds for the mixed integral. This is `spectral_mixed_lower` and does not assume c≥0. In the zero-energy gauge, (3) with F=u, Z=z, f=p, g=0 gives p(b)−p(a) as the integral of u dQ. In particular

    u≥c on J  =>  p(b)−p(a)≥c(Q(b)−Q(a)).                   (4)

For general real E, apply the product rule to F=u² and Z=u z. Since F'=2up and `(u z)'=p²−E u²−2Qup`, (3) gives the actual mixed energy identity

    integral_J [(p²−E u²) dx+u² dQ] = u(b)p(b)−u(a)p(a).   (5)

For Q nondecreasing, its nonnegative terms give the expected energy comparison at E≤0. This is a legitimate actual integral theorem for the gauged equations; it is not merely a scalar algebra assumption about an unnamed integral.

**Relation to Lebesgue integration (conventional).** If Q(x)=integral_a^x V with V in L1(J), then each Stieltjes term is exactly integral over its subinterval of F(t_i)V(x). For continuous F the total difference from integral_J F V is bounded by omega_F(delta)||V||_1, where omega_F is its modulus of continuity. Similarly the g dx sum approximates integral_J g with error ≤(b−a) omega_g(delta). Thus the mixed integral is exactly integral_J (g+FV) for the continuous g,F occurring in (4)–(5). This proof needs no a.e. limit of arbitrary tags of V. It is the correct external identification; it is not yet a Lean theorem relating our tagged sums to Mathlib's intervalIntegral.

## 4. Kernel-checked zero-energy transfer positivity through the gauge

Suppose Q is B-Lipschitz and nondecreasing, with B≥1 bounding |Q|,|u|,|p| and, where needed, the two normalized columns and their increment coefficients. On a subinterval of length at most 1/(2B²), the ordinary increment endpoint estimate for u'=p ensures u cannot fall by more than 1/2. Inequality (4) with c=−B ensures p cannot fall by more than B² times the length, also at most 1/2. If initially u≥1 and p≥0, the first estimate makes u nonnegative; (4) with c=0 now gives p≥its initial nonnegative value, and the ordinary increment comparison gives u≥its initial value. If initially u≥0,p≥1, use the second estimate first, then u nondecreasing, then (4). Subdivide [a,x] for each actual x and induct over the subdivision. This establishes positivity at every real point, with no discretization of the ODE. For the normalized first column (u(a),p(a))=(1,0), we get u≥1 and p(b)≥Q(b)−Q(a). For the normalized second column (v(a),r(a))=(0,1), r≥1 and v(b)≥b−a. Equation (2) gives determinant one. If Q(b)>Q(a), the lower-left entry is strictly positive.

The exact main Lean declaration `spectral_gauge_zero_transfer` proves

    1 ≤ u b ∧ b-a ≤ v b ∧ Q b-Q a ≤ p b ∧ 1 ≤ r b ∧
    0 < p b ∧ u b*r b-p b*v b=1

under the above normalized actual gauge equations, Lipschitz and monotonicity premises, bounds and strict primitive increase. Unlike `spectral_zero_energy_transfer_positive`, it does **not** require uniform increments of p with coefficient V u, or tagged integrability of V. The potential itself does not appear in the Lean premise: its continuous primitive does. The external step in Section 2 is still necessary to identify the primitive with the intended a.e. potential. In particular monotonicity and strict increase follow conventionally from V≥0 a.e. and V not equal to zero a.e.

For E≤0 the primitive Q_E=Q−E(x−a) is likewise nondecreasing. The change from energy-independent z to z_E=p−Q_E u is a C1 linear adjustment involving (x−a)u; product and linear increment rules establish the zero-energy version (1) with Q_E. The preceding positivity proof then rules out nontrivial real Dirichlet solutions at nonpositive E, using normalized columns and determinant/basis representation. Alternatively the energy (5) suffices. This last energy-shift corollary is a conventional deduction from the new checked lemmas, not another claimed compiled declaration.

## 5. Operator identification without importing infinite-dimensional spectral decomposition

The P2 root argument does not need the whole-line spectral theorem, min-max, Neumann bracketing or a compact self-adjoint eigenbasis. The earlier H-team root audit already avoids bracketing. The following direct resolvent route pinpoints the remaining operator obligation.

Let I=(l,r) be a bounded Dirichlet interval and V real in L∞(I). On L²(I;C) define H=−d²/dx²+V with domain H²(I)∩H¹_0(I). In one dimension, the domain is equivalently the L² classes admitting representatives u,p such that u,p are absolutely continuous on [l,r], u'=p a.e., p'∈L²(I), and u(l)=u(r)=0. To prove this characterization without presupposing a general Sobolev embedding: for f∈L², its primitive is AC and has weak derivative f by integration against compactly supported test functions; subtract the primitive from a weakly differentiable function. A locally integrable function with zero distributional derivative is a constant a.e., because every smooth compactly supported test with zero integral is the derivative of another such test. Subtract a fixed unit-integral test to identify the distribution with a constant; uniqueness of locally integrable distributions yields the conclusion. Apply this twice for H². For H¹_0 use the continuous trace of the primitive representative at both endpoints, with the usual one-dimensional approximation by cutoffs and mollification; conversely zero traces allow extension by zero and such approximation. These are standard conventional steps, not currently proved in the lightweight modules.

Fix complex E. Let s_E denote the solution with initial physical data (0,1) at l, and f_E=s_E(r). A nonzero domain solution of (H−E)u=0 must have nonzero initial slope by uniqueness, so E is an eigenvalue iff f_E=0. Conversely the normalized solution at a zero is in H² since its second derivative (V−E)u is in L². Every eigenspace is one-dimensional, and testing against the complex conjugate by AC integration by parts makes every eigenvalue real. For V≥0 the Dirichlet energy gives strict positivity of all eigenvalues, since a nonzero function with zero traces cannot have zero derivative energy.

To rule out any non-eigenvalue spectrum, use an explicit inhomogeneous inverse rather than invoke compact spectral theory. Let T_E(x,y) be the fundamental matrix. For any f∈L²(I), write P_f for the first component of the absolutely continuous state

    integral_l^x T_E(x,t) (0,−f(t))^T dt .

This is the solution of (H−E)P_f=f with initial data (0,0), by the Volterra equation or a.e. differentiation. Its p derivative is absolutely continuous with derivative (V−E)P_f−f in L², so it has H² regularity. If f_E≠0 the unique Dirichlet solution is

    u=P_f−[P_f(r)/f_E] s_E.

Writing ell=r−l and K_E=max(1,||V||∞+|E|), the induced matrix 1-norm gives |P_f(x)|≤e^(K_E ell) sqrt(ell)||f||₂. Also |s_E(x)|≤e^(K_E ell). Hence the inverse just displayed is bounded on L², with norm at most ell e^(K_E ell)(1+e^(K_E ell)/|f_E|). It follows that every E with f_E≠0 lies in the resolvent set. Closedness follows directly from a bounded everywhere-defined inverse at one such E: if u_j→u and (H−E)u_j→f, then u_j=R_E f_j→R_E f, hence u is in the domain and (H−E)u=f. The domain is dense by smooth compactly supported functions. Symmetry from integration by parts and surjectivity at E=±i give self-adjointness by the standard range characterization. Thus the full finite-interval spectrum equals the zero set of the Dirichlet characteristic, each zero giving an actual simple eigenvalue. Compactness of this inverse also follows from boundedness of u,u' in the displayed representation and compact embedding of continuous equi-Lipschitz functions into L², but it is unnecessary for identifying the first two eigenvalues in the explicit root argument. This is an operator construction, not an alternative definition of eigenvalue by fiat.

For the line at E=0, a bounded compact-support potential gives an affine solution on each exterior ray. An L² affine function on either ray must vanish identically. The zero initial data at the support endpoint then force u=0 by uniqueness, so zero is not an L² eigenvalue. A bounded nonzero zero-energy solution instead has constant exterior tails. In the left-to-right transfer convention it exists iff C_0=0, since its left initial state is (c,0) with c≠0 and its right slope is c C_0. The right constant is nonzero by determinant one. This is a resonance statement, not an assertion that zero lies in the whole-line resolvent set. For nonnegative nonzero V our new gauge positivity makes C_0>0, excluding this resonance. Signed potentials can have C_0=0 and are not covered by the positive mass conclusion.

## 6. Independent quantitative transfer estimate in the primitive norm

The existing `spectral-transfer-stability.md` proves stability in ||V−W||_1. A stronger estimate uses the cancellations of the special first-order coefficient matrix and does not require that norm to be small.

Assume V,W are real bounded measurable on J with essential suprema in absolute value at most M, ell=b−a, |E|≤1, and write H=exp(K ell), K=max(1,M+1). Use the induced matrix 1-norm. For a≤y≤x≤b put

    eps_yx = sup_{y≤t≤x} |integral_y^t (V−W)(s) ds|.

Then

    ||T_V(x,y;E)−T_W(x,y;E)|| ≤ (1+x−y)e^(K(x−y)) eps_yx.  (6)

Proof: put J_0=[[0,0],[1,0]] and A_V=[[0,1],[V−E,0]]. Duhamel's formula (which follows by differentiating the product of two fundamental matrices a.e. and integrating) gives the difference as integral_y^x F(t)(V−W)(t)dt, where F(t)=T_V(x,t) J_0 T_W(t,y). The important exact identity is

    -A_V(t) J_0 + J_0 A_W(t) = diag(−1,1).

Thus F'=T_V diag(−1,1) T_W a.e.; this derivative's norm has the same bound e^(K(x−y)) as F, with **no factor depending on V−W or on derivatives of V,W**. Integrating by parts against the AC primitive of V−W anchored at y (zero at y) gives a boundary term of norm ≤e^(K(x−y)) eps_yx and an integral term of norm ≤(x−y)e^(K(x−y)) eps_yx. This proves (6). A fixed primitive error eps=sup_{a≤t≤b}|integral_a^t(V−W)| controls eps_yx≤2eps; for the complete transfer from a to b the factor 2 is unnecessary. All equalities concern a.e. products of AC matrices, so discontinuous potentials cause no issue. In particular, for V∈[0,M] a.e., its averages on any finite partition of mesh h produce W∈[0,M] a.e. with the same total mass and primitive error ≤M h: the primitive difference is zero at all partition endpoints and its within-cell derivative is bounded by M in absolute value. The transfer matrices converge uniformly on the disk |E|≤1 with explicit O(h) error, without any continuity assumption on V. This supplies a quantitative approximation theorem even in weak primitive topology. For complex energy, the same proof uses complex matrices and the usual absolute norm.

Direct Duhamel with the coefficient difference E−F, with no integration by parts, also gives

    ||M_V(E)−M_V(F)|| ≤ ell H |E−F|   (|E|,|F|≤1).          (7)

The next theorem uses only (7), not holomorphic energy derivatives, to perform the low-energy root separation. This reduces the eventual formal analysis requirements.

## 7. Uniform P2 remainder for a bounded positive-mass class (conventional theorem)

Fix a symmetric support enclosure of length ell=2R>0, a number M>0, and a mass floor m0>0. Consider **all** real V supported there with 0≤V≤M a.e. and integral V≥m0. Assume this class is nonempty, so m0≤M ell. For a box of length L>ell centered at the same origin put a=(L−ell)/2, the free length on either side. Let K=max(1,M+1), H=exp(K ell), P=ell H, and define positive constants

    delta=min(1,min(1,ell,m0)/(2P)),
    N0=4H+2, Z=N0/m0,
    Z1=4P/m0+2 N0 P/m0²,
    a0=max(1, pi/sqrt(delta), 2(Z+2 delta Z1)),
    Rk=pi Z²+pi³(Z³/3+Z1), RE=2 pi Rk+pi² Z².

All depend only on ell,M,m0, not on V. For all a≥a0 and L≥2ell the two lowest Dirichlet eigenvalues exist and their gap satisfies

    |Gamma_V(L)−K_V/L³| ≤ [512 RE+1536 pi² ell Z]/L⁴,       (8)

    K_V=16 pi² sqrt((A0−D0)²+4)/C0,
    32 pi²/H ≤ K_V ≤32 pi² Z.

Here A0,B0,C0,D0 are the actual zero-energy transfer entries. In particular the coefficient and the error are bounded uniformly over the stated class; this strengthens the earlier fixed-potential theorem while keeping an essential positive mass floor. No uniform lower coefficient is claimed over unbounded barrier heights or over arbitrary support enclosures.

Proof. The usual Volterra bound gives every transfer entry modulus ≤H for |E|≤1. At E=0, A0,D0≥1, B0≥ell, C0≥m0 by the positivity proof. Inequality (7) gives for real E∈[0,delta] that A,D≥1/2, B≥ell/2, C≥m0/2. The determinant is one. The quadratic impedance roots

    z_±(E)=[−A(E)−D(E) ± sqrt((A(E)−D(E))²+4)]/[2C(E)]

are real distinct and both negative since their sum is negative and product positive. Their numerator magnitude is at most N0, so |z_±|≤Z. The Euclidean norm inequality `|sqrt(x²+4)−sqrt(y²+4)|≤|x−y|` and (7) show the numerator is 4P-Lipschitz. The denominator is ≥m0 and 2P-Lipschitz. The elementary quotient difference bound gives Lipschitz constant Z1 for each root. This step needs no derivative of the transfer or root functions.

For E=k²>0 the exact free/central/free characteristic is `B cos²(ka)+ C sin²(ka)/k²+(A+D)sin(ka)cos(ka)/k`. At the first pole ka=pi/2 it is positive. Below that pole the tangent ratio tan(ka)/k is positive, hence neither negative root can be reached. Nonpositive E are excluded by energy. On [pi/(2a),pi/a], the energy is at most delta. The characteristic zeros in the open interval are precisely the zeros of the two phases

    f_±(k)=ak−pi−arctan(k z_±(k²)).

Their endpoint values are strictly negative and positive respectively. The arctan correction has Lipschitz constant at most Z+2 delta Z1: use |arctan x−arctan y|≤|x−y|, `|k²−k'²|≤2 sqrt(delta)|k−k'|`, and max(k,k')≤sqrt(delta). Since a≥2(Z+2 delta Z1), both f_± increase strictly, each has exactly one zero, and f_->f_+ on the interval implies k_-<k_+. By the exact operator characteristic equivalence of Section 5 their squares are the first two eigenvalues, with no intervening eigenvalues or other spectral points. Thus no min-max principle or differentiability of the phases is needed in this step.

At either root k=k_σ, its phase identity gives |k−pi/a|≤pi Z/a². Using |arctan t−t|≤|t|³/3 (integrate 1/(1+t²)−1) and the root Lipschitz bound,

    |k−pi/a−pi z_σ(0)/a²|
      ≤ [|arctan(k z_σ(k²))−k z_σ(k²)|
          + k |z_σ(k²)−z_σ(0)| + |z_σ(0)| |k−pi/a|]/a
      ≤ pi Z²/a³+pi³(Z³/3+Z1)/a⁴ ≤ Rk/a³.

Squaring, using the earlier first-order difference bound, gives

    |k²−pi²/a²−2 pi² z_σ(0)/a³|≤ RE/a⁴.

Subtract the two inequalities. The gap error relative to `2 pi² [z_+(0)−z_-(0)]/a³` is at most 2 RE/a⁴. The root separation is sqrt((A0−D0)²+4)/C0, at least 2/H and at most 2Z. Since L≥2ell, a≥L/4 and

    |a^(-3)−8L^(-3)| =8|(L−ell)^(-3)−L^(-3)| ≤384 ell/L⁴

by the mean value theorem for x^(-3). These constants give (8) exactly. QED. This is an independent uniform analytic refinement of the earlier fixed-potential and bracketing-free proofs, and is not claimed kernel-certified. The constants are intentionally generous but fully explicit.

The leading coefficient is also Lipschitz in the primitive metric on this class. If eps=sup_J|integral_a^t(V−W)|, inequality (6) and the same norm inequality give

    |K_V−K_W| ≤16 pi² [2/m0+(2H+2)/m0²] (1+ell)H eps.

Indeed the numerator sqrt((A0−D0)²+4) changes by at most twice the transfer norm error and is bounded by 2H+2; both denominators are at least m0. This makes the fixed-support zero-energy coefficient a stable target for approximation, in a metric strictly weaker than L1 convergence. Neither this uniform theorem nor the primitive-metric stability is a claim of bibliographic priority.

## 8. Pinned Mathlib inventory and minimal formal route

Read-only inspection was made in `formalizacion/.lake/packages/mathlib`, commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`, Lean 4.19.0. The existing compiled cache has `Mathlib.Data.Real.Basic`, the ordered finite-sum/ring modules, and `Mathlib.Tactic.Linarith`, `Ring`, `NormNum`. The existing lightweight spectral modules and the new checked files use these only. At inspection time the cache contained **no Mathlib/Analysis or MeasureTheory .olean subtree**. Source availability and compiled availability are distinct. The following source modules were actually found; none of these analysis/measure-theory imports had an existing `.olean` at its corresponding cache path.

| Pinned source import | Exact available API / limitation |
|---|---|
| `Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic` | `IntervalIntegrable.mono_set`, `.mul_continuousOn`, `.add`, `.sub`; `intervalIntegral.integral_add_adjacent_intervals`, `integral_congr_ae_restrict`, `norm_integral_le_of_norm_le_const_ae`, `integral_mono_ae_restrict`, `integral_pos_iff_support_of_nonneg_ae`. Supports primitive Lipschitz bound and positivity once available. |
| `Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus` | `intervalIntegral.integral_hasDerivAt_right`, `integral_hasDerivAt_of_tendsto_ae_right`, `integral_eq_sub_of_hasDerivAt_of_le`. The former assumes continuity at the differentiation point; the latter a.e. tendsto is a pointwise-limit hypothesis, not automatically the Lebesgue differentiation theorem for arbitrary L∞. Do not invoke either as though it gives general AC calculus directly. |
| `Mathlib.MeasureTheory.Covering.OneDim` | `Real.tendsto_Icc_vitaliFamily_right`, `Real.tendsto_Icc_vitaliFamily_left`; imports `Covering.DensityTheorem`. |
| `Mathlib.MeasureTheory.Covering.Differentiation` / `DensityTheorem` | `VitaliFamily.ae_tendsto_average`, `IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub` and `ae_tendsto_average` (locally integrable f). Combine left/right interval filter convergence with normalized interval averages to prove a.e. derivative of a primitive. This is a viable new theorem, not an already located one-line `ae_hasDerivAt_integral` declaration. |
| `Mathlib.MeasureTheory.Integral.Prod` | `integral_prod`, `integral_integral_swap` for Fubini. Useful for the inhomogeneous Volterra inverse and distributional primitive characterization. |
| `Mathlib.Analysis.Calculus.Deriv.Basic`, `Deriv.MeanValue`, `Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts` | Standard classical product and FTC tools. The integration-by-parts theorems `integral_deriv_mul_eq_sub_of_hasDerivAt` and variants assume classical differentiation on the relevant interval, not arbitrary AC. Our mixed proof circumvents this gap for the homogeneous gauge. |
| `Mathlib.Analysis.ODE.PicardLindelof`, `Mathlib.Analysis.ODE.Gronwall` | Continuous vector-field iteration and classical derivative-based uniqueness; do not directly solve the a.e. measurable ODE. The primitive gauge fits a continuous linear system instead. |
| `Mathlib.MeasureTheory.Function.LpSpace.Basic`, `.Complete`, `Mathlib.MeasureTheory.Function.L2Space`, `Mathlib.MeasureTheory.Function.ContinuousMapDense` | Lp, L² and density infrastructure. They do not directly supply the H²∩H¹_0 Dirichlet domain identification. |
| `Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff` | `ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `ae_eq_of_integral_contDiff_smul_eq`. Provides uniqueness of locally integrable distributions. Its manifold/partition-of-unity imports are substantial; avoid until the operator bridge is tackled. |
| `Mathlib.Analysis.InnerProductSpace.Spectrum` | General symmetric-map eigenspace facts and finite-dimensional diagonalization. Its source explicitly lists compact/bounded infinite-dimensional self-adjoint spectral theory as TODO. Not a ready-to-use Sturm–Liouville or compact-resolvent theorem. |
| `Mathlib.Analysis.Normed.Operator.Compact` | Compact-operator definition and stability, but not a complete spectral theorem. |
| `Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic` | Exact trigonometric source exists but is not compiled. |

Targeted source search found no `Mathlib.MeasureTheory.Function.AbsolutelyContinuous` module in this revision, nor a ready complete one-dimensional Sobolev Dirichlet Schrödinger operator. `Mathlib.MeasureTheory.Measure.AbsolutelyContinuous` concerns absolute continuity of **measures**, not of real functions. `Mathlib.Analysis.FunctionalSpaces.SobolevInequality` is not a substitute for the operator domain characterization. No claim of an exhaustive search of every declaration is made. These are concrete source/API findings, not statements about newer Mathlib versions.

### Minimal next steps (no new dependencies under present restrictions)

1. Use continuous primitive Q as input, with explicit Lipschitz and monotone hypotheses, and the actual C1 gauge equations. Worker20's uniform-continuous primitive construction and real completeness plus the coordinator's continuous 2-by-2 existence construction are the appropriate dependencies. The new mixed FTC, Wronskian, energy and positivity already discharge the homogeneous analytic algebra without any assumption that V is pointwise continuous. The physical transfer is recovered from the gauged one by the explicit triangular endpoint matrices [[1,0],[Q,1]]. Basis representation follows algebraically from the constant Wronskian as in `SpectralFundamentalTransfer`; avoid duplicating that work unnecessarily, and adapt its central solution predicate rather than falsely applying it to p'=Vu pointwise.
2. For actual existence and perturbation on a fixed compact interval, use a continuous coefficient matrix and successive approximations; bounded product/primitive calculus suffices for the Volterra estimates and uniform convergence. Energy Lipschitz, rather than full complex analyticity, is enough for the nonnegative P2 root law above. Formalize the free propagation and branch arithmetic only after their definitions and analytic elementary functions are actually available; otherwise state them as separate explicit hypotheses. Do not rebrand a shooting predicate as the conventional operator without Step 3.
3. When dependency resources are available, make a small dedicated Lebesgue-primitive module importing `IntervalIntegral.Basic` and later `Covering.OneDim`: essential boundedness → interval primitive Lipschitz and monotonicity → a.e. derivative via the left/right differentiation filters → continuous gauge equivalence. Mixed integral identity needs only the explicit modulus-of-continuity approximation in Section 3. One may work first with the primitive integral representation instead of formalizing a full abstract AC library; the missing a.e. derivative and distributional identification must nevertheless be proved, not assumed as a theorem for all bounded measurable potentials.
4. Introduce the actual Dirichlet domain using twice-integrated L² forcing and zero endpoint values, and prove its equivalence to H²∩H¹_0. The explicit inhomogeneous inverse of Section 5 avoids the absent full compact spectral theorem and min-max. Prove dense domain, symmetry, closedness and the two nonreal resolvents explicitly before identifying the operator spectrum. The fixed-box proof of the first-two-root law then needs only the finite-dimensional transfer identities and the scalar root comparison. A full signed-potential/whole-line negative spectral-count extension needs additional work; it is not discharged by this nonnegative result.

The current resource constraint prohibits importing these uncompiled modules by building their closure. It is mathematically meaningful to finish the primitive-based continuous shooting theorem first, while retaining an explicit proof obligation for the standard bounded-measurable operator theorem. This is a narrower, honest target than saying P2 is already kernel-certified.

## 9. Exact verification record and boundary

New modules: `CampaignII/SpectralGaugeStieltjes.lean` imports only `CampaignII.SpectralWronskianPoincare`; `CampaignII/SpectralGaugePositive.lean` imports only the new Stieltjes module. The eight printed public theorem reports are `spectral_mixed_ftc`, `spectral_mixed_lower`, `spectral_gauge_slope_lower`, `spectral_gauge_wronskian`, `spectral_gauge_energy`, `spectral_gauge_positive_short`, `spectral_gauge_positive_growth`, `spectral_gauge_zero_transfer`. Both final checks used the already installed actual Lean binary at `/home/penguin/Documentos/investigacion/.local/lean-4.19.0-linux/bin/lean` (version 4.19.0, commit 6caaee842e94), explicit cached LEAN_PATH, CPU3, -j1, timeout75, with free-memory and disk checks. The mixed module final session 14415 exited 0; the positive module final session 31571 exited 0. All eight axiom lists are exactly [propext, Classical.choice, Quot.sound]. The one positive-short unused-variable linter warning is harmless. No root import or old module was edited or rebuilt.

Final logs and exits: `formalizacion/verificacion/corte12/spectral-gauge-stieltjes-worker24-03.{log,exit}` and `spectral-gauge-positive-worker24-01.{log,exit}`. The preceding mixed module attempt 02 failed on finite-sum rewriting, beta-reduction and spacing around absolute values; those errors were corrected in the new file only. Attempt 01 accidentally invoked the campaign-local elan shim, which lacked an installed toolchain and attempted an automatic toolchain download/extraction; it failed on disk before running Lean. This was not an authorized dependency update. On inspection the partial directory `campana-ii/.elan-home/toolchains/leanprover--lean4---v4.19.tmp` had been created by that failed command, held 615 MiB, contained no bin/lean and no installer was active. With coordinator authorization only that incomplete directory was removed; pre-existing temporary files and the actual installed toolchain/cache were preserved. Free space was restored from 328 MiB to about 942 MiB. Subsequent checks invoked the actual binary directly and performed no downloads. The failed log/exit remains part of the record.

Source hashes: Stieltjes `3a63293a1e5edd8d27b375b5923db9eadfa568acf0b40e057abb9a62dc2787c0`; Positive `7248b7a275ba84384fe96e4985195439cce3943009ce450b14f950d0a0b8e871`. Object hashes respectively `d695e95186aa149704c7a1b5b76edf1770725a4fa79a9f6cde1552e48990a8a9`, `5479adaada1b1de0decb792bfb50f1b7cc1f86a19cfc1ef6dde5ec3d51b5dc7d`. Final log hashes respectively `d23892fe68616fc698eae3491efdbe55bd9761e15973f9728fde8518df11d954`, `b3586f7fbc775a4987b3d3b24f7f8534482ecd24182216e5d24e60775d9d3790`. Author-side verification only; independent source review and root integration belong to the coordinator. Sections 2, 5–7 and the Lebesgue identification in Section 3 are rigorous conventional arguments, not newly compiled Mathlib integration or operator proofs. No claim of a completed bounded-measurable P2 formal theorem, no external priority claim.


## 10. Completed existence and energy-family bridge (subsequent verified integration)

The coordinator's `SpectralPicardExistence` supplies actual global existence for the continuous real system with four uniformly continuous coefficients, via local contraction, uniform Cauchy convergence, and exact interval gluing. Combining it with the previously checked `SpectralUniformCalculus` and `SpectralEnergyStability` closes the existence hypothesis left in Sections 2–4. This uses no additional Mathlib imports or derivative assumption on the primitive.

The new module `CampaignII.SpectralGaugeExistence` converts a Lipschitz primitive into a uniformly continuous function, and constructs actual gauge columns for every real energy E and arbitrary prescribed physical initial values (s,t). If Q is uniformly continuous on [a,b], choose a nonnegative bound R for |Q|. The coefficients Q, 1, −(Q²+E), −Q are uniformly continuous by the checked product and sum rules, and both row sums in absolute value are bounded by R²+R+|E|+1. Apply the continuous linear existence theorem to the initial vector (s,t−Q(a)s). Defining p=z+Qu recovers the literal `SpectralGaugeEquations` and the physical initial data. No normalization Q(a)=0 is required. The increment pairs (u,p) and (z,−Qp−Eu), together with the uniform bound for Q, supply a common bound B≥1 for all five functions; this is automatic, not an existence hypothesis. In particular two physical normalized columns exist for any Lipschitz Q. Applying the positivity theorem to them at E=0 removes the earlier auxiliary bounds altogether. The checked `spectral_gauge_positive_exists` asserts simultaneous existence of the actual functions and all positive endpoint inequalities and determinant one, for monotone Lipschitz Q of strictly positive total increase.

To avoid duplicate structures, the canonical `SpectralGaugeSolutionOn` and `SpectralGaugeFundamentalOn` are from worker22's `SpectralGaugeFundamental`, and my existence file uses raw functions only. The separate checked `CampaignII.SpectralGaugeFamilies` wraps raw existence via `SpectralGaugeSolutionOn.ofEquations`. Its `spectral_gauge_basis_exists Q a b E M hab hM hQ` supplies `Nonempty (SpectralGaugeFundamentalOn Q a b E)`; `spectralGaugeFamily Q a b M hab hM hQ E` gives one chosen normalized basis at each real energy. `spectral_gauge_basis_positive T hab hM hQ hm hpos` applies to *every* normalized basis at E=0. The representation and determinant away from zero are worker22's results, not duplicate claims here.

Finally, the same module imports worker20's checked `SpectralGaugeEnergyStability`. For two normalized physical columns at energies E,F, initial modified slopes agree, and have absolute value at most B+1 if |Q|≤B. The general gauge energy bound therefore applies with R=B+1, S=0. For |E|,|F|≤L, B,L≥0 and a positive natural number n with 2(B²+B+L+1)(b−a)≤n, it gives a single common modulus

    K=(B+1)²(2^n)²(b−a)

for all four physical entries, at *every* x∈[a,b]. In particular the differences of the four entries at E,F are each bounded by K|E−F|. The smaller bound for the value is enlarged to the same physical-slope bound. This is `spectral_gauge_basis_energy_bound`; it holds for arbitrary independently chosen normalized bases, and so gives an actual uniformly energy-Lipschitz family without postulating continuity of the choice. This eliminates the need for Q(a)=0 in the energy comparison. It supplies the positive zero-energy transfer and the energy modulus for the subsequent low-energy band and scalar root argument. It does not supply the final operator-domain equivalence or the trigonometric gap asymptotics.

Verification: `SpectralGaugeExistence.lean` compiled directly against the pinned cache, CPU3, -j1, timeout75, exit 0, session 47055. Its six printed theorem reports contain exactly [propext, Classical.choice, Quot.sound]. `SpectralGaugeFamilies.lean` final compile used the same constraints, exit 0, session 20263, with five standard-only axiom reports. Earlier family attempts 01 and 02 were rejected because adjacent absolute-value and multiplication tokens were lexed incorrectly; corrected only in the new source. The failed logs are retained and not accepted as proofs. No changes to any other source or root imports. The two new modules have the following final verification records:

| File | SHA-256 |
|---|---|
| `CampaignII/SpectralGaugeExistence.lean` | `6418f961a0b9406bbb29e2d6ef5dc112d8eae87a67b5447e32db1e3c2b305aae` |
| `CampaignII/SpectralGaugeFamilies.lean` | `a6c3d030c85340400b5c714ed69d464a77d87d499541b3f901d1bf2155be5bad` |
| `SpectralGaugeExistence.olean` | `78a28df3ba94d4e2001ef64d8d662f4da8d22523025664584fd211ded1d8d95d` |
| `SpectralGaugeFamilies.olean` | `80b69de4066195fa375e12677073f921406f8e16df0c602684952a3f9e53a0f8` |
| `verificacion/corte12/spectral-gauge-existence-worker24-01.log` | `ac5e538b462dc0bc9a6ec0c4c101b03fd0480ec7775d6df1b6ee825dfcf1e4eb` |
| `verificacion/corte12/spectral-gauge-families-worker24-03.log` | `4d93c28bc3027d0a2e26c686f86d35408f46195cd165e86dc36950f6411242c5` |

Both final .exit files contain 0, SHA-256 `9a271f2a916b0b6ee6cecb2426f0b3206ef074578be55d9bc94f6f3fe3ab86aa`. The overall four worker24 source modules thus have 19 checked declaration-level axiom reports with exactly the standard axioms (including the noncomputable family definition); root integration and author-independent review remain the coordinator's responsibility. The concrete Lebesgue-primitive identification and the Hilbert-space operator-domain bridge are still conventional as described in Sections 3, 5, and 8; we must not label the whole bounded-measurable P2 theorem as Lean-verified.
