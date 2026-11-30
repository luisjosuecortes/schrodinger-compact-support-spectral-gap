# Independent release manuscript review

**Verdict: PASS, with minor editorial suggestions.** No material mathematical
gap or mismatch with the checked physical integral theorem was found.
I read the entire manuscript at
`/investigacion/schrodinger-compact-support-spectral-gap/paper/main.tex`,
including its bibliography and the separate physical simplicity declaration.
The source available during review had 732 lines (rather than the earlier
729-line count) and SHA-256
`95cd67e247d628fa794c437d33f72f291c5618861b51da5e53fb43d114f6efb6`.
Line references below refer to that reviewed version. Previously audited
prerequisites were not replayed.

## Mathematical correspondence

The theorem at lines 96–115 concerns a fixed nonnegative nonzero real
bounded potential of essential compact support, on equal-tail expanding
Dirichlet boxes. The primitive at lines 139–155 gives exactly the globally
Lipschitz nondecreasing positive-rise Q, flat on the two exterior
half-lines, required by the checked theorem. The converse follows from
absolute continuity. No symmetry, pointwise potential continuity, or
extra normalization Q(a)=0 is inadvertently required by the formal result.

The signs and conventions are correct. The physical identities yield
u'=p and dp=u dQ-Eu dx. Subtracting the product increment of Qu gives
z=p-Qu and z'=-Qp-Eu=-(Q^2+E)u-Qz. The physical Wronskian is
u1 p2-p1 u2=u1 z2-z1 u2, so the trace-zero gauge matrix yields determinant
one for the physical transfer. The positivity proof at lines 372–395
propagates both normalized columns, giving A0,D0>=1, B0>=ell and
C0>=Q(b)-Q(a)>0. The matrix difference at energies E,F has only the
lower-left entry F-E; the bounded-interval contraction estimates yield
the required Lipschitz modulus without an energy-dependent initial state.

For the free propagation matrix in lines 444–449, multiplying F M F
gives precisely B c^2+C(s/k)^2+(A+D)(s/k)c as its upper-right entry.
The determinant identity makes the impedance discriminant
(A-D)^2+4, both branches negative and strictly ordered. The cosine-zero
and upper-endpoint phases are excluded before division. The principal
arctangent branch is used only on the second quadrant. The residual
Lipschitz calculation and endpoint signs give exactly one root per
branch, with k_-<k_+. Together with nonpositive-energy exclusion this
classifies every real energy through the closed cutoff (pi/d)^2,
not just two candidate eigenvalues.

The asymptotic arithmetic at lines 516–573 is correct:
the root errors give the stated R1=6 Z^2 pi^2 and
R2=4(J_*+Z^3)pi^4. The impedance separation is
sqrt((A0-D0)^2+4)/C0. Thus K0=2 pi^2 times that separation
for the d^3 normalization, and K_V=8K0 for L=2d+ell.
The length conversion uses 8<=(2+ell/d)^3<=27 and its excess
over 8 bounded by 19ell/d, with d>=max(1,ell).
Consequently R_*=81(R1+R2)+57ell K0 is correct, and the claimed
O(L^-4) error and two-sided cubic bounds follow. The zero-energy
padding identities are also correct: for added left/right lengths
t_L,t_R, A'-D'=A-D+(t_R-t_L)C and C'=C.
This verifies both the fixed-midpoint invariance and the off-center
formula, including its sign. The rectangular-barrier and zero-potential
examples have the correct coefficients and powers.

## Conventional operator bridge

Sections 2–3 give a sound analytic bridge rather than claiming a
formal operator result. The tagged-sum estimate for continuous f
identifies the Stieltjes integral against the absolutely continuous
primitive Q with the Lebesgue integral against V. Hence physical
solutions are precisely C^1 values with absolutely continuous
physical derivative satisfying p'=(V-E)u a.e. The Hilbert-space
argument correctly constructs the inverse of H_d+1 via the coercive
Hermitian form and Riesz, and distributional regularity gives its
range in H^2 intersect H^1_0. The dense symmetric operator and
surjectivity of H_d+1 imply self-adjointness by the adjoint-domain
argument stated. Arzela–Ascoli proves compactness of the inverse.
The positive form identity excludes all nonpositive eigenvalues.
Sobolev representatives give the two-way eigenfunction/physical
solution identification; real and imaginary parts preserve real
energy and boundary conditions. Uniqueness from the initial
physical slope makes the eigenspace one-dimensional. No compact
operator or differential-domain conclusion is imported into Lean
without this conventional argument.

## Formal scope and editorial clarity

Theorem 7 as labeled in the source by `thm:formal` (use its final
typeset numbering) accurately states the combination of
`spectral_physical_cubic_gap` and the separate proportionality
theorem. The oscillator first zero beta, the exact all-real-energy
cutoff, actual nonzero-value witness, same physical transfer,
positive K, and explicit remainder all match the checked result.
Uniform continuity of p and the combined all-tag mixed sum are
stated explicitly. Continuous p on a compact interval is the
conventional equivalent of this uniform hypothesis. The separate
`spectral_physical_left_dirichlet_proportional` source is correct:
both solutions are represented by their initial slope times the
same normalized right column, the nonzero reference solution has
nonzero initial slope, and the ratio of initial slopes gives the
proportionality of both value and slope on the whole interval.
Its retained final01 log lists exactly the three standard axioms
and its exit record is 0; the compiled object exists.

The manuscript clearly distinguishes the real integral theorem
from the conventional identification with complex L², Sobolev
domains and beta=pi. The reference to the nonnegative part of
Kerner–Täufer Remark 10 agrees with the campaign's prior source
review; the signed extension is expressly excluded. I did not
repeat the literature search or make a new priority assessment.

Minor editorial improvements, not mathematical blockers:

* In the Picard map at line 216 write the prescribed fixed initial
  vector as Y_l rather than Y(l), so the map cannot be misread as
  depending on the input function's left value. On each later
  subinterval use its fixed left state.
* At line 477 write explicitly arctan(tan(kd))=kd-pi.
* In the abstract describe the formal simplicity result as
  proportionality of real left-Dirichlet solutions; distinguish it
  from the conventional operator multiplicity statement. Likewise
  define a nonzero physical solution as u not identically zero.
  These are already made precise later, so the abstract is not a
  substantive overclaim when read with those qualifications.
* At line 143 qualify the integration convention as the classical
  potential integral, since the physical identities deliberately
  use ordinary Riemann and Riemann–Stieltjes integrals. The
  subsequent explanation is already accurate.

No changes to manuscript, sources, proof records or package were
made by this reviewer. No builds, compilation replay, or PDF
rendering were performed. Only this English review was added.
The mathematical release is supported within the stated scope;
the final packaging and visual inspection remain the coordinator's
separate responsibility.
