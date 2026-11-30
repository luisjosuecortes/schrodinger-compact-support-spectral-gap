import CampaignII.SpectralGaugeTwoLevels
import CampaignII.SpectralGaugePositiveBand
import CampaignII.SpectralCharacteristicRoots
import CampaignII.SpectralGapTotalLength

/-! The large-interval gap for actual nontrivial Dirichlet gauge
solutions. The only potential data are a globally monotone Lipschitz
primitive, constant on both exterior half-lines, with positive rise.
All central and free solutions, the two lowest energies and their
leading coefficient are constructed in the checked development.
There is no assumed characteristic, root existence, or spectral gap.
The classical identification with the Sobolev/L² operator is a
separate theorem of analysis, not included in this formal statement. -/
namespace CampaignII

theorem spectral_gauge_cubic_gap
    (Q : ℝ → ℝ) (a b M : ℝ)
    (hab : a<b) (hM : 0≤M)
    (hQ : ∀ x y : ℝ, x≤y → |Q y-Q x|≤M*(y-x))
    (hm : ∀ x y : ℝ, x≤y → Q x≤Q y)
    (hqpos : Q a<Q b)
    (hL : ∀ x≤a, Q x=Q a)
    (hR : ∀ x≥b, Q x=Q b) :
    let T := spectralGaugeFamily Q a b M hab.le hM
      (fun x y _ hxy _ => hQ x y hxy)
    ∃ c s : ℝ → ℝ, ∃ β d₀ K R : ℝ,
      c 0=1 ∧ s 0=0 ∧
      SpectralUniformIncrement c (fun x => -s x) 0 8 ∧
      SpectralUniformIncrement s c 0 8 ∧
      2≤β ∧ β≤6 ∧ s β=0 ∧ (∀ x, 0<x → x<β → 0<s x) ∧ 0<d₀ ∧ 0<K ∧ 0≤R ∧
      0<(T 0).left.slope b ∧
      K=16*β^2*spectralDiscriminantRoot ((T 0).left.value b)
        ((T 0).right.slope b)/(T 0).left.slope b ∧
      ∀ d, d₀≤d → ∃ E₀ E₁ : ℝ,
        0<E₀ ∧ E₀<E₁ ∧ E₁<(β/d)^2 ∧
        SpectralGaugeDirichletNontrivial E₀ d a b Q ∧
        SpectralGaugeDirichletNontrivial E₁ d a b Q ∧
        (∀ E, E≤(β/d)^2 →
          (SpectralGaugeDirichletNontrivial E d a b Q ↔ E=E₀ ∨ E=E₁)) ∧
        |(2*d+(b-a))^3*(E₁-E₀)-K|≤R/(2*d+(b-a)) ∧
        K/2≤(2*d+(b-a))^3*(E₁-E₀) ∧
        (2*d+(b-a))^3*(E₁-E₀)≤3*K/2 := by
  let hQc : SpectralPrimitiveLipschitz Q a b M := fun x y _ hxy _ => hQ x y hxy
  let T := spectralGaugeFamily Q a b M hab.le hM hQc
  let A := fun E => (T E).left.value b
  let B := fun E => (T E).right.value b
  let C := fun E => (T E).left.slope b
  let D := fun E => (T E).right.slope b
  have hmc : SpectralPrimitiveMonotone Q a b := fun x y _ hxy _ => hm x y hxy
  obtain ⟨e,H,cmin,J,he,hH,hcmin,hJ,hpos,hbd,hdet,hlip⟩ :=
    spectral_gauge_positive_band Q a b M hab hM hQc hmc hqpos
  obtain ⟨c,s,β,d₀,K₀,R₁,R₂,hc0,hs0,hc,hs,hβ2,hβ6,hβzero,hβpos,hd₀,hK₀,hR₁,hR₂,hK₀eq,hroots⟩ :=
    spectral_characteristic_two_roots A B C D e H cmin J he hH hcmin hJ
      hpos hbd hdet hlip
  let K := 8*K₀
  let R := 81*(R₁+R₂)+57*(b-a)*K₀
  let dmin := d₀+1+(b-a)+R/K
  have hba : 0<b-a := sub_pos.mpr hab
  have hK : 0<K := by dsimp [K]; positivity
  have hR0 : 0≤R := by dsimp [R]; positivity
  have hdmin : 0<dmin := by dsimp [dmin]; positivity
  have hC0 : 0<C 0 := hcmin.trans_le (hpos 0 le_rfl he.le).2.1
  have hKeq : K=16*β^2*spectralDiscriminantRoot (A 0) (D 0)/C 0 := by
    dsimp [K]
    rw [hK₀eq]
    ring
  refine ⟨c,s,β,dmin,K,R,hc0,hs0,hc,hs,hβ2,hβ6,hβzero,hβpos,hdmin,hK,hR0,hC0,hKeq,?_⟩
  intro d hd
  have hRd : 0≤R/K := div_nonneg hR0 hK.le
  have hd0 : 0<d := hdmin.trans_le hd
  have hdold : d₀≤d := by dsimp [dmin] at hd; linarith
  have hd1 : 1≤d := by dsimp [dmin] at hd; linarith
  have hds : b-a≤d := by dsimp [dmin] at hd; linarith
  have hdRK : R/K≤d := by dsimp [dmin] at hd; linarith
  obtain ⟨k₁,k₂,hk₁,hk₁₂,hk₂,hchar,hgap⟩ := hroots d hdold
  have hQg : SpectralPrimitiveLipschitz Q (a-d) (b+d) M :=
    fun x y _ hxy _ => hQ x y hxy
  have hmg : SpectralPrimitiveMonotone Q (a-d) (b+d) :=
    fun x y _ hxy _ => hm x y hxy
  obtain ⟨hE₀,hE₀₁,hE₁cut,hE₀sol,hE₁sol,hclass⟩ :=
    spectral_gauge_two_levels_of_roots Q a b M d β k₁ k₂ hab hM hQc hd0
      (by linarith) (by linarith) hQg hmg
      (fun x _ hx => hL x hx) (fun x hx _ => hR x hx)
      c s hc0 hs0 hc hs hk₁ hk₁₂ hk₂ hchar
  have herror := spectral_gap_total_length_bound d (b-a) (k₂^2-k₁^2)
    K₀ R₁ R₂ hd1 (by linarith) hds hK₀.le hR₁ hR₂ hgap
  change |(2*d+(b-a))^3*(k₂^2-k₁^2)-K|≤R/(2*d+(b-a)) at herror
  have hlen : 0<2*d+(b-a) := by linarith
  have hhalf : R/(2*d+(b-a))≤K/2 := by
    have h1 := (div_le_iff₀ hK).mp hdRK
    have h2 := mul_nonneg hK.le (sub_nonneg.mpr hab.le)
    apply (div_le_iff₀ hlen).mpr
    calc
      R ≤ d*K := h1
      _ ≤ d*K+K*(b-a)/2 := by linarith
      _ = K/2*(2*d+(b-a)) := by ring
  refine ⟨k₁^2,k₂^2,hE₀,hE₀₁,hE₁cut,hE₀sol,hE₁sol,hclass,herror,?_,?_⟩
  · linarith only [(abs_le.mp (herror.trans hhalf)).1]
  · linarith only [(abs_le.mp (herror.trans hhalf)).2]

end CampaignII
#print axioms CampaignII.spectral_gauge_cubic_gap
#check CampaignII.spectral_gauge_cubic_gap
