import CampaignII.SpectralGaugeExistence
import CampaignII.SpectralGaugeFundamental
import CampaignII.SpectralGaugeEnergyStability

/-! Canonical physical fundamental families for Lipschitz primitives,
with actual existence, zero-energy positivity and uniform energy bounds.
The solution structure and representation are supplied by the separate
fundamental module. -/
namespace CampaignII

theorem spectral_gauge_basis_exists (Q : ℝ → ℝ) (a b E M : ℝ)
    (hab : a ≤ b) (hM : 0 ≤ M) (hQ : SpectralPrimitiveLipschitz Q a b M) :
    Nonempty (SpectralGaugeFundamentalOn Q a b E) := by
  obtain ⟨u,p,z,v,r,w,hu,hv,hua,hpa,hva,hra⟩ :=
    spectral_gauge_fundamental_exists Q a b E M hab hM hQ
  exact ⟨⟨SpectralGaugeSolutionOn.ofEquations hab hu,
    SpectralGaugeSolutionOn.ofEquations hab hv,hua,hpa,hva,hra⟩⟩

noncomputable def spectralGaugeFamily (Q : ℝ → ℝ) (a b M : ℝ)
    (hab : a ≤ b) (hM : 0 ≤ M) (hQ : SpectralPrimitiveLipschitz Q a b M)
    (E : ℝ) : SpectralGaugeFundamentalOn Q a b E :=
  Classical.choice (spectral_gauge_basis_exists Q a b E M hab hM hQ)

theorem spectral_gauge_basis_positive {Q : ℝ → ℝ} {a b M : ℝ}
    (T : SpectralGaugeFundamentalOn Q a b 0)
    (hab : a < b) (hM : 0 ≤ M) (hQ : SpectralPrimitiveLipschitz Q a b M)
    (hm : SpectralPrimitiveMonotone Q a b) (hpos : Q a < Q b) :
    1 ≤ T.left.value b ∧ b-a ≤ T.right.value b ∧ Q b-Q a ≤ T.left.slope b ∧
      1 ≤ T.right.slope b ∧ 0 < T.left.slope b ∧
      T.left.value b*T.right.slope b-T.left.slope b*T.right.value b=1 :=
  spectral_gauge_fundamental_positive T.left.value T.left.slope T.left.gauge
    T.right.value T.right.slope T.right.gauge Q a b M hab hM hQ hm hpos
    T.left.equations T.right.equations T.left_value T.left_slope T.right_value T.right_slope

/-- Two physically normalized columns at different energies have the same
uniform modulus even when Q(a) is not zero. -/
theorem spectral_gauge_normalized_energy_bound
    {Q : ℝ → ℝ} {a b E F : ℝ}
    (U : SpectralGaugeSolutionOn Q a b E) (V : SpectralGaugeSolutionOn Q a b F)
    (B L : ℝ) (n : ℕ) (hab : a≤b) (hB : 0≤B) (hL : 0≤L)
    (hE : |E|≤L) (hF : |F|≤L) (hn : 0<n)
    (hlen : 2*(B^2+B+L+1)*(b-a)≤(n:ℝ))
    (hQ : ∀ x, a≤x → x≤b → |Q x|≤B)
    (hu : U.value a=V.value a) (hp : U.slope a=V.slope a)
    (hv : |V.value a|≤1) (hr : |V.slope a|≤1) :
    ∀ x, a≤x → x≤b →
      |U.value x-V.value x|≤(B+1)^2*((2:ℝ)^n)^2*(b-a)*|E-F| ∧
      |U.slope x-V.slope x|≤(B+1)^2*((2:ℝ)^n)^2*(b-a)*|E-F| := by
  have hg : U.gauge a=V.gauge a := by
    have h1 := U.equations.2.2 a le_rfl hab
    have h2 := V.equations.2.2 a le_rfl hab
    rw [hu,hp] at h1
    linarith
  have hgb : |V.gauge a|≤B+1 := by
    have heq : V.gauge a=V.slope a-Q a*V.value a := by
      linarith only [V.equations.2.2 a le_rfl hab]
    rw [heq,sub_eq_add_neg]
    calc
      _ ≤ |V.slope a|+|-(Q a*V.value a)| := abs_add _ _
      _ = |V.slope a|+|Q a| * |V.value a| := by rw [abs_neg,abs_mul]
      _ ≤ 1+B*1 := add_le_add hr (mul_le_mul (hQ a le_rfl hab) hv (abs_nonneg _) hB)
      _ = B+1 := by ring
  have hh := spectral_gauge_energy_stability U.value U.slope U.gauge V.value V.slope V.gauge Q
    a b B L E F (B+1) 0 n hab hB hL (by linarith) le_rfl hE hF hn hlen
    U.equations V.equations hQ (by rw [hu,sub_self,abs_zero])
    (by rw [hg,sub_self,abs_zero]) (hv.trans (by linarith)) hgb
  intro x hx hy
  obtain ⟨h1,_,h2⟩ := hh x hx hy
  let K := (2:ℝ)^n*(0+|E-F| *((2:ℝ)^n*(B+1))*(x-a))
  have hK0 : 0≤K := h1.trans' (abs_nonneg _)
  have hK : K≤(B+1)*K := by nlinarith only [mul_nonneg hB hK0]
  have hbound : (B+1)*K≤(B+1)^2*((2:ℝ)^n)^2*(b-a)*|E-F| := by
    have ht := mul_le_mul_of_nonneg_right (show x-a≤b-a by linarith)
      (show 0≤(B+1)^2*((2:ℝ)^n)^2*|E-F| by positivity)
    dsimp [K]
    nlinarith only [ht]
  exact ⟨h1.trans (hK.trans hbound),h2.trans hbound⟩

/-- The four physical entries of any two normalized bases satisfy one
common explicit Lipschitz bound. This does not depend on the choice of
the existence witness at each energy. -/
theorem spectral_gauge_basis_energy_bound
    {Q : ℝ → ℝ} {a b E F : ℝ}
    (T : SpectralGaugeFundamentalOn Q a b E) (S : SpectralGaugeFundamentalOn Q a b F)
    (B L : ℝ) (n : ℕ) (hab : a≤b) (hB : 0≤B) (hL : 0≤L)
    (hE : |E|≤L) (hF : |F|≤L) (hn : 0<n)
    (hlen : 2*(B^2+B+L+1)*(b-a)≤(n:ℝ))
    (hQ : ∀ x, a≤x → x≤b → |Q x|≤B) :
    ∀ x, a≤x → x≤b →
      |T.left.value x-S.left.value x|≤(B+1)^2*((2:ℝ)^n)^2*(b-a)*|E-F| ∧
      |T.left.slope x-S.left.slope x|≤(B+1)^2*((2:ℝ)^n)^2*(b-a)*|E-F| ∧
      |T.right.value x-S.right.value x|≤(B+1)^2*((2:ℝ)^n)^2*(b-a)*|E-F| ∧
      |T.right.slope x-S.right.slope x|≤(B+1)^2*((2:ℝ)^n)^2*(b-a)*|E-F| := by
  have h1 := spectral_gauge_normalized_energy_bound T.left S.left B L n hab hB hL hE hF hn hlen hQ
    (T.left_value.trans S.left_value.symm) (T.left_slope.trans S.left_slope.symm)
    (by rw [S.left_value]; norm_num) (by rw [S.left_slope]; norm_num)
  have h2 := spectral_gauge_normalized_energy_bound T.right S.right B L n hab hB hL hE hF hn hlen hQ
    (T.right_value.trans S.right_value.symm) (T.right_slope.trans S.right_slope.symm)
    (by rw [S.right_value]; norm_num) (by rw [S.right_slope]; norm_num)
  intro x hx hy
  exact ⟨(h1 x hx hy).1,(h1 x hx hy).2,(h2 x hx hy).1,(h2 x hx hy).2⟩

end CampaignII

#print axioms CampaignII.spectral_gauge_basis_exists
#print axioms CampaignII.spectralGaugeFamily
#print axioms CampaignII.spectral_gauge_basis_positive
#print axioms CampaignII.spectral_gauge_normalized_energy_bound
#print axioms CampaignII.spectral_gauge_basis_energy_bound
