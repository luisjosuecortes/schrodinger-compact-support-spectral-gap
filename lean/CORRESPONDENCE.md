# Paper-to-Lean correspondence

The exact unconditional integral theorem is
[CampaignII.spectral_physical_cubic_gap](CampaignII/SpectralPhysicalCubicGap.lean).
Its literal predicate is [SpectralPhysicalDirichlet](CampaignII/SpectralPhysicalIntegral.lean).
The real proportionality theorem is in
[SpectralPhysicalSimplicity.lean](CampaignII/SpectralPhysicalSimplicity.lean).

| Mathematical assertion | Lean declaration (namespace CampaignII) |
|---|---|
| Real Cauchy completion and primitives | `spectral_real_cauchy_limit`, `spectral_primitive_exists` |
| Picard fixed point and arbitrary finite interval existence | `spectral_picard_fixed_point`, `spectral_linear_global_exists` |
| Actual integral/gauge equivalence | `spectral_physical_integral_iff_gauge` |
| Literal nontrivial Dirichlet equivalence | `spectral_physical_dirichlet_iff_gauge` |
| Physical normalized bases, determinant and energy stability | `spectral_gauge_solution_exists`, `spectral_gauge_fundamental_det`, `spectral_gauge_basis_energy_bound` |
| Positive transfer band | `spectral_gauge_basis_positive`, `spectral_gauge_positive_band` |
| Exact impedance roots | `spectral_impedance_family` |
| Actual oscillator, first positive sine zero and scaling | `spectral_oscillator_first_half`, `spectral_scaled_free_basis` |
| Physical characteristic and phase | `spectral_global_gauge_dirichlet_characteristic`, `spectral_characteristic_phase_iff` |
| Actual two roots and quantitative remainder | `spectral_characteristic_two_roots`, `spectral_quantization_gap_fixed_phase` |
| No nonpositive or earlier levels | `spectral_gauge_dirichlet_nonpositive_energy_zero`, `spectral_gauge_two_levels_of_roots` |
| Full quantitative gap, total interval length | `spectral_gap_total_length_bound`, `spectral_gauge_cubic_gap` |
| Physical integral gap and proportionality | `spectral_physical_cubic_gap`, `spectral_physical_left_dirichlet_proportional` |

## Literal scope

The main theorem assumes a globally monotone M-Lipschitz real
primitive Q, constant on the exterior half-lines of [a,b], with
a<b and Q(a)<Q(b). It constructs actual normalized oscillator
functions and their first positive sine zero beta, positive fixed
constants d0,K and R>=0. For every d>=d0 it constructs two distinct
positive real energies below (beta/d)^2, proves the physical integral
Dirichlet predicate at both, and classifies **all** real E at or below
that cutoff by equality with one of those energies. With L=2d+b-a,
it certifies the exact coefficient K through the zero-energy basis
and |L^3(E1-E0)-K|<=R/L and K/2<=L^3(E1-E0)<=3K/2.
The square root is an actual constructed nonnegative root. The
proportionality theorem separately uses actual physical values/slopes.

The paper proves conventionally the correspondence with the
bounded-measurable L-infinity potential class, the classical
Lebesgue/AC and Sobolev representations, the complex self-adjoint
Dirichlet operator with compact resolvent, and beta=pi. These are
not identified with Mathlib operator/measure/trigonometric objects
in the checked declarations. The full conventional proof is in
the paper and the detailed independent operator bridge in
[verification/reviews](../verification/reviews/).
Enclosure invariance is conventional in this release.

No existence of a root, matrix, solution, or gap is a premise of
the final integral theorem. No approximate or native-decide
numerical certificate is used. No claim is made for signed
potentials, singular measure interactions, or noncompact supports.
