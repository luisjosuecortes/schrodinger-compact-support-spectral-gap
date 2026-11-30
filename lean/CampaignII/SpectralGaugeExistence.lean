import CampaignII.SpectralPicardExistence
import CampaignII.SpectralGaugePositive

/-! Existence of actual gauge solutions, including both physical normalized
columns, with no pointwise differentiability assumption on the primitive Q. -/
namespace CampaignII

theorem spectral_primitive_lipschitz_uc (Q : ℝ → ℝ) (a b M : ℝ)
    (hM : 0 ≤ M) (hQ : SpectralPrimitiveLipschitz Q a b M) :
    SpectralUniformContinuousOn Q a b := by
  intro eps he
  have hden : 0 < M+1 := by linarith
  refine ⟨eps/(M+1),div_pos he hden,?_⟩
  intro x y hx hx' hy hy' hs
  have hl : |Q y-Q x| ≤ M*|y-x| := by
    by_cases hxy : x≤y
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hQ x y hx hxy hy'
    · have hyx := le_of_not_ge hxy
      rw [abs_sub_comm (Q y) (Q x),abs_sub_comm y x,abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hQ y x hy hyx hx'
  have hh := (lt_div_iff₀ hden).mp hs
  nlinarith only [hl,hh,abs_nonneg (y-x)]

/-- All five bounds follow from actual increment equations and continuous Q. -/
theorem spectral_gauge_solution_bounded (u p z Q : ℝ → ℝ) (a b E : ℝ)
    (hab : a ≤ b) (hQ : SpectralUniformContinuousOn Q a b)
    (h : SpectralGaugeEquations u p z Q a b E) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x, a ≤ x → x ≤ b →
      |u x| ≤ B ∧ |p x| ≤ B ∧ |z x| ≤ B ∧ |Q x| ≤ B ∧ |-Q x*p x-E*u x| ≤ B := by
  obtain ⟨U,hU,hU'⟩ := spectral_increment_pair_bounded u p a b hab h.1
  obtain ⟨Z,hZ,hZ'⟩ := spectral_increment_pair_bounded z (fun x => -Q x*p x-E*u x) a b hab h.2.1
  obtain ⟨R,hR,hR'⟩ := spectral_uniform_continuous_bounded Q a b hab hQ
  refine ⟨1+U+Z+R,by linarith,?_⟩
  intro x hx hy
  obtain ⟨hu,hp⟩ := hU' x hx hy
  obtain ⟨hz,hf⟩ := hZ' x hx hy
  have hq := hR' x hx hy
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

/-- Construct a solution with arbitrary initial physical value and slope.
The linear system is in (u,z), with z(a)=t-Q(a)s; hence no normalization
Q(a)=0 is needed. -/
theorem spectral_gauge_solution_exists (Q : ℝ → ℝ) (a b E s t : ℝ)
    (hab : a ≤ b) (hQ : SpectralUniformContinuousOn Q a b) :
    ∃ u p z : ℝ → ℝ, SpectralGaugeEquations u p z Q a b E ∧ u a=s ∧ p a=t := by
  obtain ⟨R,hR,hR'⟩ := spectral_uniform_continuous_bounded Q a b hab hQ
  let M := R*R+R+|E|+1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hC : SpectralUniformContinuousOn (fun x => (-1:ℝ)*(Q x*Q x+E)) a b :=
    spectral_uc_mul _ _ a b hab (spectral_uc_const a b (-1))
      (spectral_uc_add _ _ a b (spectral_uc_mul Q Q a b hab hQ hQ) (spectral_uc_const a b E))
  have hD : SpectralUniformContinuousOn (fun x => (-1:ℝ)*Q x) a b :=
    spectral_uc_mul _ _ a b hab (spectral_uc_const a b (-1)) hQ
  have hrow : ∀ x, a ≤ x → x ≤ b →
      |Q x|+|(1:ℝ)| ≤ M ∧ |(-1:ℝ)*(Q x*Q x+E)|+|(-1:ℝ)*Q x| ≤ M := by
    intro x hx hy
    have hqx := hR' x hx hy
    have hsq : |Q x*Q x| ≤ R*R := by
      rw [abs_mul]
      exact mul_le_mul hqx hqx (abs_nonneg _) hR
    have ht : |Q x*Q x+E| ≤ R*R+|E| := (abs_add _ _).trans (add_le_add_right hsq _)
    dsimp [M]
    constructor
    · rw [abs_one]
      nlinarith only [hqx,mul_nonneg hR hR,abs_nonneg E]
    · rw [abs_mul,abs_mul]
      norm_num
      linarith only [ht,hqx]
  obtain ⟨u,z,hu0,hz0,hu,hz⟩ := spectral_linear_global_exists Q (fun _ => 1)
    (fun x => (-1:ℝ)*(Q x*Q x+E)) (fun x => (-1:ℝ)*Q x) a b M s (t-Q a*s)
    hab hM hQ (spectral_uc_const a b 1) hC hD hrow
  let p := fun x => z x+Q x*u x
  have h : SpectralGaugeEquations u p z Q a b E := by
    refine ⟨?_,?_,fun _ _ _ => rfl⟩
    · apply spectral_increment_congr _ _ _ a b hu
      intro x _ _
      dsimp [p]
      ring
    · apply spectral_increment_congr _ _ _ a b hz
      intro x _ _
      dsimp [p]
      ring
  have hp0 : p a=t := by dsimp [p]; rw [hu0,hz0]; ring
  exact ⟨u,p,z,h,hu0,hp0⟩

/-- Both normalized columns exist at every real energy for Lipschitz Q. -/
theorem spectral_gauge_fundamental_exists (Q : ℝ → ℝ) (a b E M : ℝ)
    (hab : a ≤ b) (hM : 0 ≤ M) (hQ : SpectralPrimitiveLipschitz Q a b M) :
    ∃ u p z v r w : ℝ → ℝ,
      SpectralGaugeEquations u p z Q a b E ∧ SpectralGaugeEquations v r w Q a b E ∧
      u a=1 ∧ p a=0 ∧ v a=0 ∧ r a=1 := by
  have huc := spectral_primitive_lipschitz_uc Q a b M hM hQ
  obtain ⟨u,p,z,hu,hua,hpa⟩ := spectral_gauge_solution_exists Q a b E 1 0 hab huc
  obtain ⟨v,r,w,hv,hva,hra⟩ := spectral_gauge_solution_exists Q a b E 0 1 hab huc
  exact ⟨u,p,z,v,r,w,hu,hv,hua,hpa,hva,hra⟩

/-- Entrywise positivity of the constructed physical transfer columns.
The auxiliary common bound is supplied by the existence construction. -/
theorem spectral_gauge_fundamental_positive (u p z v r w Q : ℝ → ℝ) (a b M : ℝ)
    (hab : a < b) (hM : 0 ≤ M) (hQ : SpectralPrimitiveLipschitz Q a b M)
    (hm : SpectralPrimitiveMonotone Q a b) (hpos : Q a < Q b)
    (hu : SpectralGaugeEquations u p z Q a b 0)
    (hv : SpectralGaugeEquations v r w Q a b 0)
    (hua : u a=1) (hpa : p a=0) (hva : v a=0) (hra : r a=1) :
    1 ≤ u b ∧ b-a ≤ v b ∧ Q b-Q a ≤ p b ∧ 1 ≤ r b ∧
      0 < p b ∧ u b*r b-p b*v b=1 := by
  have huc := spectral_primitive_lipschitz_uc Q a b M hM hQ
  obtain ⟨B,hB,hBu⟩ := spectral_gauge_solution_bounded u p z Q a b 0 hab.le huc hu
  obtain ⟨C,hC,hCv⟩ := spectral_gauge_solution_bounded v r w Q a b 0 hab.le huc hv
  let K := B+C+M
  have hK : 1 ≤ K := by dsimp [K]; linarith
  have hBK : B ≤ K := by dsimp [K]; linarith
  have hCK : C ≤ K := by dsimp [K]; linarith
  have hMK : M ≤ K := by dsimp [K]; linarith
  apply spectral_gauge_zero_transfer u p z v r w Q a b K hab hK hpos hu hv
    (fun x y hx hxy hy => (hQ x y hx hxy hy).trans
      (mul_le_mul_of_nonneg_right hMK (sub_nonneg.mpr hxy))) hm
    ?_ hua hpa hva hra
  intro x hx hy
  obtain ⟨hu,hp,hz,hq,hf⟩ := hBu x hx hy
  obtain ⟨hv,hr,hw,_,hg⟩ := hCv x hx hy
  have hf' : |Q x*p x| ≤ B := by
    simpa only [zero_mul,sub_zero,neg_mul,abs_neg] using hf
  have hg' : |Q x*r x| ≤ C := by
    simpa only [zero_mul,sub_zero,neg_mul,abs_neg] using hg
  exact ⟨hu.trans hBK,hp.trans hBK,hz.trans hBK,hv.trans hCK,hr.trans hCK,hw.trans hCK,
    hq.trans hBK,hf'.trans hBK,hg'.trans hCK⟩

/-- Existence of actual normalized physical columns with positive transfer. -/
theorem spectral_gauge_positive_exists (Q : ℝ → ℝ) (a b M : ℝ)
    (hab : a < b) (hM : 0 ≤ M) (hQ : SpectralPrimitiveLipschitz Q a b M)
    (hm : SpectralPrimitiveMonotone Q a b) (hpos : Q a < Q b) :
    ∃ u p z v r w : ℝ → ℝ,
      SpectralGaugeEquations u p z Q a b 0 ∧ SpectralGaugeEquations v r w Q a b 0 ∧
      u a=1 ∧ p a=0 ∧ v a=0 ∧ r a=1 ∧
      1 ≤ u b ∧ b-a ≤ v b ∧ Q b-Q a ≤ p b ∧ 1 ≤ r b ∧
      0 < p b ∧ u b*r b-p b*v b=1 := by
  obtain ⟨u,p,z,v,r,w,hu,hv,hua,hpa,hva,hra⟩ :=
    spectral_gauge_fundamental_exists Q a b 0 M hab.le hM hQ
  exact ⟨u,p,z,v,r,w,hu,hv,hua,hpa,hva,hra,
    spectral_gauge_fundamental_positive u p z v r w Q a b M hab hM hQ hm hpos hu hv hua hpa hva hra⟩

end CampaignII

#print axioms CampaignII.spectral_primitive_lipschitz_uc
#print axioms CampaignII.spectral_gauge_solution_bounded
#print axioms CampaignII.spectral_gauge_solution_exists
#print axioms CampaignII.spectral_gauge_fundamental_exists
#print axioms CampaignII.spectral_gauge_fundamental_positive
#print axioms CampaignII.spectral_gauge_positive_exists
