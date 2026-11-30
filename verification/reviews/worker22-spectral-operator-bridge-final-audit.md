# Final independent audit: from the checked gauge cubic gap to the self-adjoint Dirichlet Schrödinger operator

Worker 22, Corte 13, 30 November 2026. This is an author-distinct mathematical/source audit of the final theorem `CampaignII.spectral_gauge_cubic_gap` and a complete conventional operator bridge. I read worker24's earlier `pruebas/spectral-measurable-gauge-bridge-worker24.md`, in particular its regularity, measurable primitive, mixed integral, resolvent, and scope discussions. The proof below uses an independent coercive-form construction of the bounded-interval operator and its compact resolvent. No Lean proof replay, build, Mathlib download, or modification of a Lean source was performed. The operator bridge uses the explicitly listed classical analytic theorems in Section 9; it is not represented as a kernel-certified operator theorem.

## 1. The precise classical conclusion

Let V be a fixed real element of L-infinity(R), nonnegative almost everywhere and nonzero as an L-infinity equivalence class, with essential compact support. Fix real a<b such that V=0 almost everywhere outside [a,b]. Put ell=b-a. For d>=0 let

    l=a-d, r=b+d, L=r-l=2d+ell, I_d=(l,r).

The potential is held fixed while d grows. On the complex Hilbert space L²(I_d;C), use the actual operator

    H_d u=-u''+V u,
    D(H_d)=H²(I_d;C) intersect H¹_0(I_d;C),

where derivatives in the domain are weak derivatives. Below we prove that H_d is densely defined, self-adjoint, has compact resolvent, and has a discrete sequence of strictly positive simple eigenvalues

    0 < lambda_1(d) < lambda_2(d) < ... -> +infinity.

Let the physical zero-energy transfer matrix of -u''+V u=0 on [a,b] be

    T_0 = [[A_0,B_0],[C_0,D_0]],

in the left-to-right convention: its first column comes from initial physical state (u(a),u'(a))=(1,0), its second from (0,1), and the entries are the terminal physical value and slope. These are actual C¹ functions with absolutely continuous physical derivative and the a.e. equation, not matrices prescribed independently of V. In particular C_0>0 and A_0 D_0-B_0 C_0=1.

The conclusion obtained by the conventional bridge to the final Lean theorem is: there exist finite d_*>0 and R>=0, independent of d, such that for every d>=d_*, with

    K_V = 16 pi² sqrt((A_0-D_0)²+4)/C_0 > 0,

    0 < lambda_1(d) < lambda_2(d) < (pi/d)²,

    | L³ (lambda_2(d)-lambda_1(d)) - K_V | <= R/L,
    K_V/2 <= L³ (lambda_2(d)-lambda_1(d)) <= 3 K_V/2.

Equivalently the gap is K_V/L³+O_V(L^-4), with the fixed enclosure understood in the subscript. This proves the limit and quantitative remainder, not just comparability. If the eigenvalues are indexed from zero in a paper, lambda_1 and lambda_2 here are E_0 and E_1 there. The statement is about equal free tails on a fixed enclosure. For centered boxes and an arbitrary compactly supported V, choose a fixed symmetric enclosure about the desired box center. No uniformity over varying V, varying centers, or unequal tails is needed for this conclusion.

The hypothesis "nonzero" means not equal to zero almost everywhere, not a function nonzero only on a null set; it does not require V to be strictly positive a.e. on its enclosure. It is indispensable: V=0 a.e. gives the free Dirichlet gap 3 pi²/L² and does not obey this positive cubic law.

## 2. Exact correspondence between the potentials and the primitives

For a fixed V as above define the signed Lebesgue primitive on all of R

    Q(x) = q_* + integral_a^x V(t) dt,

with arbitrary q_* in R (the integral is reversed with a minus sign for x<a). Essential boundedness and compact support give a well-defined finite integral on every finite interval. The Lebesgue integral is insensitive to changes of V on a null set. For x<=y,

    0 <= Q(y)-Q(x) = integral_x^y V <= ||V||_infinity (y-x).

Thus Q is globally nondecreasing and globally Lipschitz with M=||V||_infinity, and Q is constant on the closed rays x<=a and x>=b. Moreover

    Q(b)-Q(a)=integral_a^b V>0.

Indeed a nonnegative integrable function of zero integral vanishes almost everywhere. The strict rise follows from the nonzero-equivalence-class hypothesis and essential support in [a,b]. Hence every hypothesis of spectral_gauge_cubic_gap on Q is satisfied.

Conversely let Q:R->R be globally nondecreasing, globally M-Lipschitz for finite M>=0, and constant on x<=a and x>=b. On each finite closed interval Q is absolutely continuous: for disjoint subintervals the sum of increments in absolute value is at most M times the sum of lengths. The classical fundamental theorem for absolutely continuous real functions gives an a.e. derivative Q', which is locally integrable, and Q(y)-Q(x)=integral_x^y Q' for all x<=y. By taking a countable union of exceptional null sets on bounded intervals, there is one null set on R outside which the derivative exists. At every differentiability point the monotonicity and Lipschitz difference quotient bounds give 0<=Q'<=M. On the two open constant rays Q'=0; the endpoints are irrelevant to the L-infinity class. Define V=Q' where it exists and zero on the exceptional set. This yields a measurable real V in L-infinity(R), supported essentially in [a,b], nonnegative a.e., and

    Q(x)=Q(a)+integral_a^x V.

In particular Q(a)<Q(b) iff this V is nonzero in L-infinity. If Q has zero rise, monotonicity and the constant rays force Q constant everywhere, hence V=0 a.e.; that degenerate subclass is not claimed to satisfy the cubic gap theorem. This addresses every monotone globally Lipschitz Q with the stated tails, including the zero-potential exception.

Changing the additive constant q_* has no effect on the physical equation or transfer. Indeed if Q is replaced by Q+c, replace z by z-c u. Then u'=p, p=(z-cu)+(Q+c)u, and (z-cu)'=-(Q+c)p-Eu. The physical value and physical slope are unchanged. Thus the transfer entries used in K_V do not encode an arbitrary choice of primitive normalization.

**External analytic step:** the Lebesgue primitive/absolute-continuity fundamental theorem (including a.e. differentiability and derivative recovery), not the project's elementary tagged Riemann primitive theorem. The latter is not a substitute for Lebesgue differentiation for an arbitrary L-infinity potential.

## 3. Actual gauge equations are exactly the usual measurable-potential ODE

Let J=[l,r] with l<r be any nondegenerate compact interval, and let Q be Lipschitz on J with a.e. derivative V and the preceding integral representation. Fix E real.

### 3.1 What the uniform increment definition means

The literal project hypothesis SpectralUniformIncrement F f l r says: for every epsilon>0 there is delta>0 such that for all l<=x<=t<=y<=r with y-x<delta,

    |F(y)-F(x)-f(t)(y-x)| <= epsilon (y-x).

If x<y and y-x<delta, use both endpoint tags. Dividing the triangle inequality by y-x gives |f(y)-f(x)|<=2 epsilon. This yields uniform continuity of f (take epsilon smaller than the desired tolerance divided by two). For a nonzero increment based at x, choose tag x, and divide by the signed difference, taking absolute values. This gives the ordinary derivative F'(x)=f(x) in the interior, and the relative one-sided derivative at the endpoints. Continuity of F also follows from the increment estimate, even at an endpoint. Consequently F is C¹ on the closed interval, with the usual convention that the endpoint derivatives are one-sided and continuously extend the interior derivative. These directions are already available in the project's epsilon-delta framework through spectral_increment_derivative_within and spectral_increment_derivative_uniform_continuous (SpectralIncrementClassical.lean).

Conversely suppose F is C¹ on J with derivative f, including continuity of F and f on the closed interval. Uniform continuity of f on J follows by compactness (Heine–Cantor). For any x<y in J the classical real mean value theorem gives (F(y)-F(x))/(y-x)=f(xi) for some xi in (x,y). If y-x is less than the uniform continuity modulus, |f(xi)-f(t)|<=epsilon for every tag t in [x,y]. The zero-width case is immediate. This is exactly the all-tag increment condition. For complex functions the corresponding assertion is obtained componentwise, with tolerances reduced by a fixed factor; no complex-valued mean value theorem is assumed.

This converse use of classical differentiation/MVT and compactness remains an external conventional identification. No all-tag derivative identification is needed on a degenerate interval l=r; the final global theorem has a nondegenerate box.

### 3.2 Gauge-to-physical direction

Suppose the literal real gauge equations hold:

    SpectralUniformIncrement u p l r,
    SpectralUniformIncrement z (-Q p-E u) l r,
    p(x)=z(x)+Q(x)u(x) for every x in J.

By Section 3.1, u,z are C¹, u'=p and z'=-Qp-Eu pointwise, with one-sided endpoint derivatives. Since Q is Lipschitz, it is AC; since u is C¹ on a compact interval, it is AC. Products of AC functions are AC, and the product rule holds almost everywhere. Thus p=z+Qu is AC, with its continuous representative fixed by the displayed pointwise equality. At a.e. differentiability point of Q,

    p' = z' + Q' u + Q u'
       = -Qp-Eu+V u+Qp
       = (V-E)u.

In particular p' belongs to L-infinity(J): u is continuous and bounded, V essentially bounded, and E fixed. Therefore u is C¹ with Lipschitz (in particular absolutely continuous) physical derivative p and obeys -u''+V u=E u almost everywhere. Crucially p' need not be continuous and no pointwise equation involving a chosen discontinuous representative of V is imposed. This avoids the incorrect restriction of bounded measurable V to functions admitting continuous representatives.

### 3.3 Physical-to-gauge direction

Conversely suppose u,p are AC on J, u'=p a.e., p'=(V-E)u a.e. Their continuous representatives are used. The AC fundamental theorem and continuity of p imply u(x)=u(l)+integral_l^x p, hence u is C¹ and u'=p everywhere in the same closed-interval sense. Put z=p-Qu. The AC product rule gives

    z'=(V-E)u - V u - Qp = -Qp-Eu     a.e.

The right-hand side is continuous on J because Q,p,u are continuous. Again the AC fundamental theorem gives z C¹ with this derivative at every interior point and one-sided derivatives at the endpoints. By Section 3.1 both uniform increment equations follow. The pointwise identity p=z+Qu holds by construction. The bounds required by SpectralGaugeSolutionOn are automatic, as all four functions u,p,z,-Qp-Eu are continuous on the compact interval; alternatively the checked ofEquations constructor discharges them.

The constructions are inverses on the continuous representatives (u,p,z) on J. This proves the precise bijection: **u,z are C¹; p=u' is AC and satisfies the physical a.e. ODE**. The exact same argument works for complex u,p,z by applying it to the real and imaginary components when E and Q are real. Existence or uniqueness of a complex continuous gauge system is not an additional prerequisite for the real Lean statement.

### 3.4 Transfer and optional mixed integral identification

The physical normalized columns of spectralGaugeFamily at any real E have precisely the physical states (1,0) and (0,1) at a. The checked physical determinant and basis representation in SpectralGaugeFundamental.lean establish uniqueness of those states for every literal real gauge solution, hence also every physical a.e. solution by this bijection. No classical choice of a different normalized matrix can change their endpoint entries. In particular the modified first initial slope is -Q(a), not necessarily zero. At E=0 the lower-left entry satisfies C_0>=Q(b)-Q(a)>0 by spectral_gauge_basis_positive; the determinant is one by spectral_gauge_fundamental_det. This identifies the coefficient in the final theorem with the conventional zero-energy transfer without invoking a differentiable potential.

For completeness, the mixed integrals used internally also agree with the conventional ones for this Q. If g,F are continuous on J, then on each partition interval [x_i,x_{i+1}],

    Q(x_{i+1})-Q(x_i)=integral_{x_i}^{x_{i+1}} V.

Consequently the mixed tagged sum differs from integral_J (g+F V) by at most

    (r-l) omega_g(delta) + ||V||_{L¹(J)} omega_F(delta),

where delta bounds the mesh and omega denotes the uniform continuity modulus. The bound tends to zero uniformly in every choice of tags. Zero-width intervals contribute zero. Thus the checked mixed energy identity corresponds precisely to integral_J (p²+V u²-E u²)=u(r)p(r)-u(l)p(l) for real solutions. The ordinary Riemann terms similarly agree with their Lebesgue integrals. No tagged value of V is sampled. This mixed-integral-to-Lebesgue identification is external to the lightweight Lean development; it is not necessary to assume it as an extra spectral premise, since the ODE bridge above and the independent operator energy identity suffice.

### 3.5 Subsequent certified physical integral formulation

During this audit the coordinator also completed SpectralPhysicalIntegral.lean and SpectralPhysicalCubicGap.lean. I inspected both sources and their final retained logs, without replay. The new literal predicate SpectralPhysicalIntegralEquations u p Q l r E requires p uniformly continuous and, for every l<=x<=y<=r,

    HasSpectralRiemannIntegral p x y (u(y)-u(x)),
    HasSpectralMixedIntegral (-E u) u Q x y (p(y)-p(x)).

In ordinary notation these are the actual equations

    u(y)-u(x)=integral_x^y p(t) dt,
    p(y)-p(x)=integral_x^y -E u(t) dt+integral_x^y u(t) dQ(t).

The checked spectral_physical_integral_iff_gauge is a true equivalence for Lipschitz Q, not a restatement assuming the gauge equation. Its forward gauge-to-integral proof uses restriction, the ordinary FTC for u, and the mixed FTC for F=u and Z=z. In the reverse direction the existing continuous primitive theorem constructs a primitive of p, and ordinary tagged-integral uniqueness identifies u with this primitive plus its initial value. Then u and Q are uniformly continuous, so -Eu-Qp is uniformly continuous and has a primitive Z. Set z=p(l)-Q(l)u(l)+Z. The mixed FTC and the newly proved mixed-integral uniqueness identify z+Qu with the actual given p at every point. This proves both gauge increments and the pointwise physical-slope relation. The mixed uniqueness proof uses a common fine partition and the triangle inequality, with tolerance half the hypothetical positive difference of two integral values. All interval restrictions include their endpoints. No pointwise differentiability of Q is assumed.

The direct conventional identification of this physical predicate with the measurable ODE is particularly short. Uniform continuity of p and the first equation with x=l identify u as the integral of a continuous function plus a constant, so u is C¹ and u'=p. Then g=-Eu and F=u are continuous. Applying the modulus estimate of Section 3.4 on each subinterval converts the second equation to

    p(y)-p(x)=integral_x^y (V(t)-E)u(t) dt.

Hence p is AC and p'=(V-E)u a.e. Conversely, a C¹ solution with AC physical slope of this a.e. ODE has continuous p on the compact interval and therefore uniformly continuous p. Integrating both equations gives the ordinary and mixed tagged-integral predicates by the Lebesgue FTC and the same modulus estimate. This supplies a direct bijection between the checked physical integral equations and the conventional physical equation; it does not need a separate classical existence argument for z. The gauge bijection in Sections 3.2–3.3 remains an independent verification.

The new SpectralPhysicalDirichlet predicate adds zero outer endpoint values and an actual nonzero value witness. The theorem spectral_physical_dirichlet_iff_gauge transports those very same functions and boundary/witness data. Accordingly the final spectral_physical_cubic_gap proves exactly the same coefficient, two-level classification and quantitative remainder as spectral_gauge_cubic_gap, replacing only the spectral predicate by these direct physical equations. It is an unconditional kernel-checked real-function integral gap theorem for the stated Q class. Passing from its tagged integrals to Lebesgue/Sobolev/operator objects still uses the external classical bridge; the additional theorem does not silently discharge those obligations.

## 4. Sobolev domain and trace representatives

Work on I=(l,r), finite length L>0. The notation H¹ and H² refers to complex L² functions with one or two weak derivatives in L², respectively. H¹_0 is the closure of smooth compactly supported functions in the H¹ norm.

Here is a conventional proof of the precise one-dimensional representation needed, rather than simply treating a pointwise differential equation as a Sobolev domain. For f in L²(I), the primitive P(x)=integral_l^x f exists as an AC function on [l,r], because L² embeds in L¹ on a finite interval by Cauchy–Schwarz. By the Lebesgue FTC P'=f a.e., and AC integration by parts with compactly supported smooth tests shows that f is also its weak derivative. If u has weak derivative f, the weak/distributional derivative of u-P is zero. A locally integrable function w with zero distributional derivative is constant a.e.: every smooth compactly supported test of integral zero is the derivative of another such test (integrate it from the left); consequently its pairing with w is zero. Subtract from an arbitrary test its integral times a fixed unit-integral compactly supported test. This shows that the distribution of w is the distribution of a constant; uniqueness of locally integrable distributions gives equality a.e. The argument applies separately to real and imaginary parts. Thus every H¹ class has an AC representative u with u' equal a.e. to its weak derivative. Conversely any AC representative with u,u' in L² defines such a class by integration by parts. Continuous representatives are unique on [l,r] because a continuous function zero almost everywhere is zero everywhere, including endpoints by continuity.

Apply the same assertion to the first weak derivative of an H² function. It follows that every H² class has a representative u in C¹([l,r]), with p=u' AC, p' in L², and the derivatives agree with weak derivatives. Indeed integrating the continuous AC representative p makes u C¹. Conversely such u,p with u,p,p' in L² give H² membership by two integrations by parts.

The zero-trace characterization of H¹_0 can also be made explicit. For any H¹ representative, some x in [l,r] has |u(x)|<=||u||₂/sqrt(L) (otherwise the integral of |u|² is too large). For every y, the FTC and Cauchy–Schwarz give

    |u(y)| <= ||u||₂/sqrt(L)+sqrt(L)||u'||₂.

The endpoints are therefore continuous linear trace maps on H¹; approximation by compactly supported smooth functions makes both traces vanish for H¹_0. Conversely assume u(l)=u(r)=0. Take piecewise linear cutoffs chi_epsilon, zero within epsilon of the endpoints, one beyond distance 2epsilon, with |chi'_epsilon|<=1/epsilon. They are bounded by one and AC. The L² norm of (1-chi_epsilon)u and the L² norm of (1-chi_epsilon)u' tend to zero by absolute continuity of the Lebesgue integral. The remaining derivative term obeys, on the left strip,

    |u(x)|² <= (x-l) integral_l^x |u'|²
            <= 2epsilon integral_l^{l+2epsilon} |u'|²,

so integral over the strip of |chi'_epsilon u|² is at most 4 integral_l^{l+2epsilon}|u'|², tending to zero. The right strip is identical. Thus chi_epsilon u -> u in H¹. Each chi_epsilon u vanishes near the endpoints, extends by zero to H¹(R), and convolution with a smooth approximate identity of sufficiently small support approximates it in H¹ by compactly supported smooth functions in I. This proves the reverse inclusion. The last step uses the usual L² mollifier approximation for both a function and its weak derivative.

We have established the domain characterization used here:

    u in H²(I) intersect H¹_0(I)
      iff it has a C¹ representative on [l,r] with p=u' AC,
          p' in L²(I), and u(l)=u(r)=0,

where on the right u and p are automatically bounded and L². This is a conventional Sobolev/AC argument; uniqueness of distributions, approximation by mollifiers and the needed Lebesgue calculus are not hidden Lean lemmas of the lightweight campaign.

## 5. Construction of the actual self-adjoint operator and its discrete spectrum

We give a direct coercive-form proof for V>=0 a.e., the full class needed here. This differs from the inhomogeneous-Volterra resolvent route in worker24's note, and does not assume any spectral decomposition of the Schrödinger operator.

On H¹_0(I;C) define the sesquilinear form, linear in the first variable,

    a(u,v) = integral_I [u' conjugate(v')+(V+1)u conjugate(v)].

Because V is real, bounded and nonnegative, this is a Hermitian inner product, and

    ||u'||₂²+||u||₂² <= a(u,u)
       <= (||V||_infinity+1)(||u'||₂²+||u||₂²).

Here H¹_0 is complete in the H¹ norm (it is a closed subspace of the Sobolev Hilbert space), hence complete in the equivalent form norm. For f in L² the functional v -> integral f conjugate(v) is bounded in that norm, of norm at most ||f||₂. Hilbert-space Riesz representation gives a unique u in H¹_0 with

    a(u,v) = integral_I f conjugate(v)       for every v in H¹_0.

Taking compactly supported smooth tests shows in distributions that

    -u''= f-(V+1)u in L²(I).

Indeed u already has first weak derivative in L², so its second distributional derivative in L² places u in H² by definition. Thus u lies in the exact domain D(H_d) and (H_d+1)u=f as equality of L² classes. Conversely testing a domain solution against smooth tests and then all H¹_0 functions (by density/continuity) gives the same variational identity. With v=u,

    ||u||_{H¹}² <= a(u,u) <= ||f||₂ ||u||₂,

so ||u||_{H¹}<=||f||₂ (including the case u=0). Hence H_d+1 is surjective and injective: if f=0 the form forces u=0. Its inverse R_d=(H_d+1)^(-1) is bounded on L² and maps bounded subsets into bounded subsets of H¹_0.

The operator H_d is densely defined because C_c^infinity(I) lies in its domain and is dense in L². It is symmetric by AC integration by parts and the zero endpoint values (or equivalently the Hermitian form). It is self-adjoint: if v belongs to D(H_d^*), put f=(H_d^*+1)v and choose u in D(H_d) with (H_d+1)u=f by surjectivity. Since a densely defined symmetric operator satisfies H_d subset H_d^*, the difference v-u lies in ker(H_d^*+1). This kernel is orthogonal to ran(H_d+1)=L², by the definition of the adjoint, hence it is zero. Thus v=u lies in D(H_d), proving equality of the domains and actions. In particular the operator is closed; alternatively its graph is closed directly from the bounded everywhere-defined inverse at -1. This proves self-adjointness of the exact H² intersect H¹_0 domain, not just of an abstract form extension.

For compactness, the continuous representative of u in H¹_0 satisfies

    |u(x)| <= sqrt(L)||u'||₂,
    |u(y)-u(x)| <= sqrt(|y-x|)||u'||₂.

Thus an L²-bounded sequence f_n gives a uniformly bounded and equicontinuous sequence u_n=R_d f_n on [l,r]. The complex-valued Arzelà–Ascoli theorem (or apply its real version to each component) yields a uniformly convergent subsequence, hence an L²-convergent one. Therefore R_d is compact on L². It is self-adjoint as a bounded operator, since for f=(H_d+1)u and g=(H_d+1)v the symmetry gives <R_d f,g>=<f,R_d g>. It is positive: <R_d f,f>=a(u,u)>=0, strictly positive for f!=0 by injectivity. It has zero kernel and dense range D(H_d). The compact self-adjoint spectral theorem now gives an orthonormal eigenbasis for L² consisting of eigenvectors of R_d with positive eigenvalues mu_j tending to zero (counting multiplicity), each nonzero eigenvalue having finite multiplicity. The space is infinite-dimensional and the kernel is zero, so there are infinitely many such eigenvalues. If R_d e_j=mu_j e_j, then e_j belongs to D(H_d) and H_d e_j=(mu_j^-1-1)e_j.

For clarity, no other spectral points of H_d are missed: for any complex E,

    H_d-E = [Id-(E+1)R_d](H_d+1)   on D(H_d).

At E=-1 the bounded inverse already exists. Otherwise, if (E+1)^-1 is not a nonzero eigenvalue of R_d, the compact self-adjoint spectral theorem implies Id-(E+1)R_d has a bounded inverse on L²; composing with R_d gives a bounded everywhere-defined inverse of H_d-E into D(H_d). If (E+1)^-1 is an eigenvalue of R_d, E is an eigenvalue of H_d as above. Thus the spectrum consists exactly of these discrete eigenvalues, without additional continuous or residual spectrum. Since H_d is self-adjoint, the spectrum is real. For any nonzero domain eigenfunction, direct integration by parts gives

    E ||u||₂² = ||u'||₂²+integral_I V|u|² > 0.

The strict inequality follows because u'=0 a.e. would make the AC representative constant, and zero traces would make it zero. This also establishes reality and strict positivity without invoking a min-max principle.

We use the standard compact self-adjoint spectral theorem conventionally here. The existence of the gauge solutions and the exact shooting roots are already proved in the finite-dimensional Lean framework; they are not being substituted for the Hilbert-space theorem. The above form argument supplies all operator properties needed for the intended interpretation.

## 6. Actual weak/eigenfunction identification and simplicity

For a real E, let a real or complex weak Dirichlet eigenfunction mean a nonzero u in H¹_0(I) satisfying

    integral_I [u' conjugate(v')+V u conjugate(v)]
      = E integral_I u conjugate(v)      for every v in H¹_0(I).

Testing against compactly supported smooth functions gives u''=(V-E)u in distributions, which belongs to L². Thus u in H² intersect H¹_0 and H_d u=E u in L². Conversely every domain eigenfunction gives the weak identity by integration by parts, first for tests and then by continuity for all H¹_0. Therefore weak eigenfunctions, operator eigenfunctions, and the domain equation coincide, with no additional boundary regularity assumption. In fact u is bounded by Section 4, so u''=(V-E)u is even in L-infinity(I). Its physical p is Lipschitz/AC.

For a nontrivial real domain eigenfunction, Section 4 yields the unique C¹ representative and its AC physical slope. Section 3 transforms it into a literal real gauge record on J=[l,r], with both endpoint values zero. It has a nonzero pointwise value: if all values were zero, the class would be zero. Thus SpectralGaugeDirichletNontrivial E d a b Q holds. Conversely a witness of this predicate supplies actual real functions u,p,z. The gauge-to-physical proof gives u C¹, p AC, p'=(V-E)u a.e., with p' in L-infinity, and u(l)=u(r)=0. By Section 4, u lies in the exact domain and is an operator eigenfunction. The nonzero value witness cannot lie only at a boundary (both are zero); continuity gives an open interior interval of nonzero magnitude, so its L² class is nonzero.

For complex L², all operator eigenvalues are real by Section 5. Real and imaginary parts of a complex eigenfunction are real domain solutions of the same real equation, with the same zero traces. At least one part is nonzero. Conversely any nonzero real solution is also a complex domain eigenfunction. Thus for every real E and every d>=0,

    E is an eigenvalue of H_d
      iff SpectralGaugeDirichletNontrivial E d a b Q.

By Section 3.5, equivalently E is an eigenvalue of H_d iff SpectralPhysicalDirichlet E d a b Q. The latter is the literal predicate of the newer final physical integral theorem, with no modified slope in its definition.

This statement concerns actual functions on the closed interval; values of the total Lean functions outside [l,r] are immaterial. Classical representatives can be extended arbitrarily outside the interval to realize the literal Lean predicates.

To prove simplicity, use the normalized physical gauge basis on [l,r] supplied by the checked existence and representation theorems (Q restricted to the interval is Lipschitz). A real solution satisfying u(l)=0 is determined by its physical initial slope t=p(l): the representation says it is t times the normalized right column on the entire interval, with the same representation for p and z. In particular t=0 forces u identically zero; the nontrivial-value versus nonzero-initial-slope equivalence is also checked in SpectralGaugeTransferExistence.lean. At an eigenvalue the normalized right column has zero right endpoint by this representation, so the real eigenspace is exactly its one-dimensional span. For a complex eigenfunction, both real and imaginary parts belong to that same real span. Hence the complex eigenspace is one-dimensional. There are no generalized eigenvectors beyond the eigenspace: self-adjointness gives <(H_d-E)v,u>=<v,(H_d-E)u>=0 for eigenvectors u, so no nonzero eigenvector can be the image of a generalized one. Equivalently the compact resolvent diagonalization has no Jordan blocks. This is the required simple discrete spectrum, including multiplicity. No Sturm oscillation theorem, nodal count, or eigenfunction expansion for a merely postulated differential expression is assumed.

## 7. Identification of beta and the leading coefficient; application to the first two eigenvalues

The final retained Lean statement (read from source and #check log) constructs actual c,s:R->R on [0,8] with c(0)=1, s(0)=0, all-tag equations c'=-s and s'=c, and a beta in [2,6] with s(beta)=0 and s(x)>0 for 0<x<beta. These are not numerical approximations or arbitrary phase parameters.

By Section 3.1, c,s are classical C¹ functions on [0,8]. The usual functions cos,sin solve the same system and initial data. To prove uniqueness directly, let X=c-cos and Y=s-sin. Then X'=-Y, Y'=X, and (X²+Y²)'=2X(-Y)+2Y X=0 on (0,8). The mean value theorem and continuity at the endpoints give X²+Y² identically equal to its value zero at x=0. Since squares are nonnegative, c=cos and s=sin throughout [0,8]. This proves the identification by uniqueness, not by assuming the formal beta is pi. The classical sine has its first positive zero at pi and is strictly positive on (0,pi). If beta<pi, sin(beta)>0 is impossible; if beta>pi then pi lies strictly between zero and beta and sin(pi)=0 contradicts the asserted positivity. Therefore beta=pi exactly. Only the classical derivative formulas, elementary sine zero/sign facts and the MVT are used here. They are external to the lightweight formal development.

The checked spectral_discriminant_root_spec proves that spectralDiscriminantRoot A D>=2 and its square equals (A-D)²+4. The unique nonnegative square root therefore identifies it with the ordinary sqrt((A-D)²+4). By Section 3.4 the zero-energy T in the final theorem is precisely the physical transfer T_0 for V. Thus the checked K becomes the claimed K_V=16 pi² sqrt((A_0-D_0)²+4)/C_0. Positivity of C_0 follows from the actual gauge positivity theorem (and positive primitive rise), so K_V is finite and strictly positive.

For every d>=d_* from the final theorem, there exist distinct E_0,E_1 with 0<E_0<E_1<(beta/d)², both satisfying the literal nontrivial predicate. Crucially the final universal classification quantifies over **every real E <= (beta/d)²**, including negative E and E=0, and asserts the predicate iff E=E_0 or E=E_1. This is stronger than merely producing two roots. Section 6 turns this into an exact eigenvalue classification in that range; Section 5 excludes all other kinds of spectrum. Simplicity rules out an earlier repeated eigenvalue. Consequently E_0=lambda_1(d), E_1=lambda_2(d) in increasing order with multiplicity. The identification requires neither an ordering of arbitrary shooting labels by fiat nor the min-max principle. The spectrum may have higher eigenvalues above the cutoff; no full spectral quantization formula beyond this range is asserted by the final Lean theorem.

One may use either final theorem for this deduction; spectral_physical_cubic_gap is the more direct formal statement for the original physical differential equation because of its all-subinterval integral formulation. The quantitative remainder and the coefficient are unchanged.

## 8. Independent audit of the characteristic, root ordering, and quantitative remainder

I inspected SpectralGaugeCubicGap.lean and its immediate assembly modules SpectralGaugePositiveBand, SpectralGaugeTwoLevels, SpectralGaugeShootingReduction, SpectralCharacteristicRoots, SpectralCharacteristicPhase, SpectralPositiveQuantization, SpectralQuantizationRemainder, SpectralGapTotalLength, and the physical basis family. The final theorem's hypotheses and quantifiers are as reported; there are no assumed low-energy roots or basis-existence hypotheses.

The checked physical transfer criterion has the central matrix [[A,B],[C,D]] and equal free tails at energy k²>0, with free diagonal cos(kd) and off-diagonal sin(kd)/k. The terminal value from nonzero initial slope t is t times

    B cos²(kd) + C (sin(kd)/k)²
      +(A+D) sin(kd) cos(kd)/k.

At E=0, A,D>=1, B>=ell>0, C>=Q(b)-Q(a)>0. The determinant is one. Uniform Lipschitz estimates in energy for all physical entries supply a positive fixed low-energy band where B,C,A+D>0; the same band gives C bounded above and away from zero, and A,D bounded. The chosen family is legitimate at every E: basis uniqueness and the checked energy stability bounds do not presume continuity of an arbitrary choice.

For the characteristic root argument, the two impedance roots are

    z_1(E)=(-(A+D)-sqrt((A-D)²+4))/(2C),
    z_2(E)=(-(A+D)+sqrt((A-D)²+4))/(2C).

Their discriminant identity uses AD-BC=1. Both roots are strictly negative (positive product, negative sum) and z_1<z_2. In the positive band they obey common bounds |z_j|<=Z and energy Lipschitz constant J_z, with a positive separation. Before the first quarter-period the characteristic is positive, including the cosine zero (there the C term is strictly positive); at the half-period endpoint it is B>0. Between these phases division by cos² is valid and gives C z²+(A+D)z+B=0 with z=tan(kd)/k. The checked phase chart and the small-argument bound identify each root with

    f_j(k) = d(k-beta/d)-phi(k z_j(k²)) = 0,

where phi is the checked primitive of 1/(1+t²) with phi(0)=0 on [-1,1]. One could conventionally identify phi with arctan by MVT; this is not needed for the following error audit. The source proves the equivalence over the whole interval 0<k<=beta/d, not just a neighborhood of presumed roots.

For u=beta/d and sufficiently large d, the source enforces Z u<=1/8 and d>2(Z+2 J_z u²). The argument k z_j(k²) on [0,u] is Lipschitz with constant Z+2 J_z u², and phi is strictly increasing and 1-Lipschitz on the relevant range. Thus f_j is strictly increasing. Its value at u/2 is negative by the magnitude bound and at u is positive by z_j<0. Each branch has exactly one root in (u/2,u). Since z_1<z_2, f_1>f_2 for k>0; hence k_1<k_2. The branch equivalence and the independently proved nonpositive-energy exclusion ensure there are precisely the two distinct gauge energies up to the specified cutoff. The root theorem chooses all its band bounds and its threshold before quantifying over d.

Here is a direct arithmetic check of the remainder. At a branch root k, write Delta=k-u and z_0=z_j(0). The phase identity and the checked inequalities |phi(t)|<=|t|, |phi(t)-t|<=|t|³ give

    |d Delta|<=Z u,
    |d Delta-z_0 k|<=(J_z+Z³)u³,
    |d² Delta-d u z_0|<= Z² u+d(J_z+Z³)u³.

For the second inequality, use |z_j(k²)-z_0|<=J_z k² and k<=u; for the third use d² Delta-d u z_0 = d(d Delta-z_0 k)+z_0 d Delta. The identity

    d³(k²-u²)-2(d u)² z_0
      = (d k+d u)(d² Delta-d u z_0)+(d u z_0)(d Delta)

then yields absolute value at most 3d Z² u²+2d²(J_z+Z³)u⁴, because 0<=k<=u. Subtracting the two expansions and putting u=beta/d gives precisely

    |d³ (k_2²-k_1²)-K_0| <= R_1/d+R_2/d²,

    K_0=2 beta²(z_2(0)-z_1(0))
       =2 beta² sqrt((A_0-D_0)²+4)/C_0,
    R_1=6 Z² beta²,
    R_2=4(J_z+Z³) beta⁴.

These are the constants and orientation in SpectralQuantizationRemainder and SpectralCharacteristicRoots. The bounds do not require differentiability or analyticity of the transfer with respect to E. The final conversion uses d>=1 and 0<=ell<=d. Put x=ell/d in [0,1], P=(2+x)³. Then 8<=P<=27, P-8=12x+6x²+x³<=19x, and L=(2+x)d. If g=k_2²-k_1², it follows that

    |L³ g-8K_0|
      <= P |d³g-K_0|+(P-8)K_0
      <= [27(R_1+R_2)+19 ell K_0]/d
      <= [81(R_1+R_2)+57 ell K_0]/L,

since L<=3d. This exactly checks the final definitions K=8K_0 and R=81(R_1+R_2)+57 ell K_0, including the factor 16 in K_V. The final enlarged threshold is d_* = d_0+1+ell+R/K, where d_0 is the previous positive root threshold and K>0,R>=0. Hence d>=d_* implies d>=1, ell<=d and R/K<=d. Since L>=2d, R/L<=K/2, giving both stated positive scaled bounds. Dividing the absolute remainder by the positive L³ yields

    |g-K/L³|<=R/L⁴.

The quantifiers show R and K are fixed once Q, a, b and its Lipschitz bound are fixed; they do not depend on d. No hidden rate from an operator convergence argument is required. The earlier worker24 conventional uniform-in-class estimate uses a separately fixed mass floor and different explicit constants; it is not imported or claimed kernel-certified by this fixed-Q theorem. Nor is the final coefficient uniform as positive mass tends to zero. As a check, for a symmetric potential with A_0=D_0 the formula reduces to 32 pi²/C_0; no such symmetry is assumed in the general proof.

Verdict on the checked synthesis and its remainder: PASS. No sign, endpoint, factor-of-two, first-two-level, or quantifier mismatch was found.

## 9. Exact external obligations and verification boundary

The following classical results are invoked or proved conventionally above, **not discharged as Lean theorems connecting the final gauge statement to the standard Hilbert-space operator**. This is the precise remaining formalization boundary for this operator formulation, rather than a claim that the underlying finite-dimensional shooting calculation is still open.

1. Lebesgue calculus on the real line: local integrability of L-infinity functions and integral estimates; nonnegative integral zero iff zero a.e.; the indefinite Lebesgue integral is AC and has derivative equal to the integrand a.e.; every AC function has an integrable a.e. derivative and equals its primitive plus a constant. Together these give the Lipschitz/monotone primitive correspondence and its converse in Section 2. A proof via one-dimensional Lebesgue differentiation/Rademacher plus AC FTC is an alternative, not an additional required theorem. The project currently proves primitive existence for uniformly continuous functions in its tagged framework, not this L-infinity Lebesgue result.
2. AC product rule and integration by parts, and the continuous-RHS upgrade from an a.e. derivative to a classical C¹ derivative using the AC FTC. These identify physical and modified slopes in Section 3. The converse classical C¹-to-all-tag implication uses ordinary real MVT and uniform continuity on compact intervals (Heine–Cantor). The forward epsilon-delta implications of all-tag increments are already proved; the identification with classical/Mathlib derivative and AC/Lebesgue notions is not. The optional mixed integral comparison in Section 3.4 additionally uses the Lebesgue primitive identity and Riemann-sum convergence for continuous integrands, as explicitly proved by the modulus estimate.
3. Weak derivatives and Sobolev realization: integration of L² forcing to an AC weak primitive; uniqueness of locally integrable distributions (in particular zero distributional derivative implies constant a.e.); completeness of H¹; density of C_c^infinity in L²; L² mollifier approximation and weak differentiation of convolutions. The derivation of the 1D H¹/H² continuous representative and H¹_0 zero-trace characterization in Section 4 uses these facts. It is not a compiled H²/H¹_0 domain identification. The weak equation to H² regularity step follows once these definitions and identification exist; no higher-dimensional elliptic regularity theorem is needed.
4. Complex Hilbert-space operator theory: the Hilbert-space Riesz representation theorem on the coercive H¹_0 form Hilbert space; dense-domain adjoint definitions and symmetry/self-adjointness argument; bounded inverse/resolvent algebra. Compactness uses classical Arzelà–Ascoli for the proved equicontinuity bounds (equivalently 1D compact embedding H¹_0 into L²). The compact self-adjoint spectral theorem, including its eigenbasis, finite multiplicity, absence of nonzero spectral points other than eigenvalues and accumulation only at zero, is used for R_d. These yield the actual self-adjoint compact-resolvent operator and discrete spectrum. The complex/real eigenfunction and simplicity argument is conventional on top of the checked real physical basis. There is no checked complex L² operator in the final module.
5. Identification of the normalized oscillator with classical cos/sin: their classical derivative/initial-value facts and sine's first positive zero and positivity before it, together with the real MVT uniqueness proof of Section 7. These identify beta exactly with pi. Identification of the discriminant root only uses the already checked nonnegative square-root specification and elementary uniqueness of a nonnegative square root. No separate asymptotic analysis theorem is necessary beyond elementary division/limits once the explicit remainder is obtained.

All five groups have explicit mathematical roles in this proof. They are not additional hypotheses on V. No infinite-dimensional min-max theorem, classical Sturm oscillation theorem, compactly supported potential scattering theory, differentiable or analytic dependence on E, full-line spectral theorem, or whole-line resolvent assertion is required for the conclusion. The final theorem itself is for actual real gauge solutions, not the complex operator domain. It handles arbitrary global monotone Lipschitz Q with constant tails and positive rise, hence exactly the stated nonnegative nonzero essentially compactly supported L-infinity class up to an additive primitive constant once the external correspondence is supplied.

Worker24 documented the pinned Mathlib source/API gaps in Section 8 of the earlier note. I additionally checked the current cache paths for the following modules, with no corresponding compiled .olean found: Mathlib.Analysis.Calculus.Deriv.MeanValue, Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic, Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic, Mathlib.MeasureTheory.Covering.OneDim, Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff, Mathlib.MeasureTheory.Function.L2Space, Mathlib.Analysis.InnerProductSpace.Spectrum, Mathlib.Analysis.Normed.Operator.Compact. Merely having those source modules would not establish the operator bridge or the full infinite-dimensional compact self-adjoint spectral theorem. The concrete Sobolev domain, complex eigenspace and Lebesgue-to-gauge correspondence still need formal statements and proofs. This is a targeted cache check, not an exhaustive search of all current Mathlib declarations.

## 10. Retained verification evidence and final verdict

The final individual source is formalizacion/CampaignII/SpectralGaugeCubicGap.lean, SHA256 981e12377549f6ac09e6dfef4995b71f78ce26d77cd0552aa3a0b0b6a28f8303. Its emitted .olean SHA256 is 77fb46a2dbca8521dd0ba3d23010e8055d063e49dcf5f7b4799ceaaccdb8edb5. The final log formalizacion/verificacion/corte13/spectral-gauge-cubic-gap-02.log has SHA256 193b18e4a22061700f2786ce90c77f9be766b40be4de1f9c67efe44e6bdff814; its matching .exit contains 0 (SHA256 9a271f2a916b0b6ee6cecb2426f0b3206ef074578be55d9bc94f6f3fe3ab86aa). The sole printed axiom list is exactly [propext, Classical.choice, Quot.sound], and #check displays the literal full statement audited in Sections 7–8. No sorry, admit, axiom declaration or native_decide occurs in that source. The final successful retained logs for the positive band, two-level identification, total-length conversion, characteristic two roots, and quantization remainder also have exit zero and standard-only axiom reports. This audit read existing artifacts and computed hashes; it did not replay a proof or independently rebuild the dependency closure.

The subsequent physical formulation has equally successful retained evidence:

| Artifact | SHA256 |
|---|---|
| CampaignII/SpectralPhysicalIntegral.lean | 62edb6eeb41339802cb154cb9a6b4f3b1d42b3b334956b231faf01711089e05b |
| SpectralPhysicalIntegral.olean | 357833f0d48cd1aa451b5a220a117562a6eed1888de6f183cc14426273b517b4 |
| CampaignII/SpectralPhysicalCubicGap.lean | ea3c3728026742b22a02cf1ec940e1476452fde67d593dfe3cd97afbd922795d |
| SpectralPhysicalCubicGap.olean | c3452dc3413e149d6d58bc720fa4c61bc9da3b641f088b02b33f1662d884d6d5 |
| verificacion/corte13/spectral-physical-integral-02.log | 4e5881d7502f840a5d64d8e5233280843cdaf13dff1c3ed479358da7c50a3203 |
| verificacion/corte13/spectral-physical-cubic-gap-01.log | 49cab24e4e950e6598960a06abcce38d02c7809b92a420dcf5f1dab06dc0443a |

Both final exit files contain 0, with the same SHA256 as the gauge exit above. The five physical integral theorem axiom reports and the single final physical cubic theorem report contain exactly [propext, Classical.choice, Quot.sound]. The #check output confirms the identical quantified cutoff, coefficient and remainder with SpectralPhysicalDirichlet substituted for SpectralGaugeDirichletNontrivial. I found no mismatch in the physical-integral equivalence or this transport. No sorry, admit, axiom declaration or native_decide occurs in either new source.

**Final conclusion:** the kernel-certified continuous gauge gap theorem and its equivalent newer physical integral formulation, combined with the conventional analytic bridge just proved, imply the stated cubic gap law with O(L^-4) error for the actual self-adjoint finite-interval Dirichlet Schrödinger operator for every fixed nonnegative, nonzero, essentially bounded compactly supported potential. The converse primitive formulation is equally covered, except for the explicitly excluded zero-rise/free case. It is accurate to describe the full real-function integral gap theorem, gauge/ODE correspondence, root and quantitative remainder as kernel-checked and the Lebesgue/operator-domain and pi identification as a rigorous conventional supplement. It is inaccurate to say that the standard L²/Sobolev operator theorem itself is already formalized in Lean. No external literature-priority, novelty, or optimality claim is made.
