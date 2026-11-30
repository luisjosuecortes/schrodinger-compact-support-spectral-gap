import CampaignII.SpectralGaugeShootingReduction

/-! Actual first and second shooting energies: an exact characteristic
classification on a bounded wave-number interval, together with
nonpositive-energy exclusion, excludes every earlier nontrivial
Dirichlet solution. -/
namespace CampaignII

theorem spectral_gauge_two_levels_of_roots
    (Q : ℝ → ℝ) (a b M d β k₁ k₂ : ℝ)
    (hab : a<b) (hM : 0≤M)
    (hQ : SpectralPrimitiveLipschitz Q a b M)
    (hd : 0<d) (hβ0 : 0<β) (hβ8 : β≤8)
    (hQg : SpectralPrimitiveLipschitz Q (a-d) (b+d) M)
    (hm : SpectralPrimitiveMonotone Q (a-d) (b+d))
    (hL : ∀ x, a-d≤x → x≤a → Q x=Q a)
    (hR : ∀ x, b≤x → x≤b+d → Q x=Q b)
    (c s : ℝ → ℝ) (hc0 : c 0=1) (hs0 : s 0=0)
    (hc : SpectralUniformIncrement c (fun x => -s x) 0 8)
    (hs : SpectralUniformIncrement s c 0 8)
    (hk₁ : 0<k₁) (hk₁₂ : k₁<k₂) (hk₂ : k₂<β/d)
    (hroot :
      let T := spectralGaugeFamily Q a b M hab.le hM hQ
      let A := fun E => (T E).left.value b
      let B := fun E => (T E).right.value b
      let C := fun E => (T E).left.slope b
      let D := fun E => (T E).right.slope b
      ∀ k, 0<k → k≤β/d →
        (spectralCharacteristic A B C D c s d k=0 ↔ k=k₁ ∨ k=k₂)) :
    0<k₁^2 ∧ k₁^2<k₂^2 ∧ k₂^2<(β/d)^2 ∧
      SpectralGaugeDirichletNontrivial (k₁^2) d a b Q ∧
      SpectralGaugeDirichletNontrivial (k₂^2) d a b Q ∧
      ∀ E, E≤(β/d)^2 →
        (SpectralGaugeDirichletNontrivial E d a b Q ↔ E=k₁^2 ∨ E=k₂^2) := by
  let T := spectralGaugeFamily Q a b M hab.le hM hQ
  let A := fun E => (T E).left.value b
  let B := fun E => (T E).right.value b
  let C := fun E => (T E).left.slope b
  let D := fun E => (T E).right.slope b
  have hlen : a-d<b+d := by linarith
  have hku : 0<β/d := div_pos hβ0 hd
  have hk₂0 : 0<k₂ := hk₁.trans hk₁₂
  have char_iff (k : ℝ) (hk : 0<k) (hkb : k≤β/d) :
      SpectralGaugeDirichletNontrivial (k^2) d a b Q ↔ k=k₁ ∨ k=k₂ := by
    have hkd : k*d≤8 := ((le_div_iff₀ hd).mp hkb).trans hβ8
    have h1 := spectral_gauge_shooting_characteristic Q a b M d k hab.le hM hQ
      hd.le hk hkd hL hR c s hc0 hs0 hc hs
    have h2 := spectral_gauge_dirichlet_iff_nontrivial (k^2) d a b M Q hlen hM hQg
    exact h2.symm.trans (h1.trans (hroot k hk hkb))
  have hE₁ : SpectralGaugeDirichletNontrivial (k₁^2) d a b Q :=
    (char_iff k₁ hk₁ (hk₁₂.trans hk₂).le).mpr (Or.inl rfl)
  have hE₂ : SpectralGaugeDirichletNontrivial (k₂^2) d a b Q :=
    (char_iff k₂ hk₂0 hk₂.le).mpr (Or.inr rfl)
  refine ⟨by positivity,?_,?_,hE₁,hE₂,?_⟩
  · nlinarith only [mul_pos (sub_pos.mpr hk₁₂) (show 0<k₂+k₁ by linarith)]
  · nlinarith only [mul_pos (sub_pos.mpr hk₂) (show 0<β/d+k₂ by linarith)]
  intro E hEb
  constructor
  · intro hE
    have hE' := (spectral_gauge_dirichlet_iff_nontrivial E d a b M Q hlen hM hQg).mpr hE
    have hEp := spectral_gauge_shooting_positive Q a b d E M hab hd.le hM hQg hm hE'
    obtain ⟨k,hk0,hkE⟩ := spectral_nonnegative_square_root E hEp.le
    have hk : 0<k := by
      by_contra! hn
      have heq : k=0 := le_antisymm hn hk0
      rw [heq] at hkE
      norm_num at hkE
      linarith
    have hkb : k≤β/d := by
      by_contra! hn
      have hh := mul_pos (sub_pos.mpr hn) (show 0<k+β/d by linarith)
      nlinarith only [hh,hkE,hEb]
    have hEk : SpectralGaugeDirichletNontrivial (k^2) d a b Q := by
      rw [hkE]; exact hE
    rcases (char_iff k hk hkb).mp hEk with he|he
    · left
      rw [he] at hkE
      exact hkE.symm
    · right
      rw [he] at hkE
      exact hkE.symm
  · rintro (he|he)
    · rw [he]; exact hE₁
    · rw [he]; exact hE₂

end CampaignII
#print axioms CampaignII.spectral_gauge_two_levels_of_roots
