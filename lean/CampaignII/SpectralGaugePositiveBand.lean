import CampaignII.SpectralGaugeFamilies

/-! The actual physical transfer family has a nontrivial positive
energy band with all the hypotheses of the impedance-family theorem. -/
namespace CampaignII

theorem spectral_gauge_positive_band (Q : ℝ → ℝ) (a b M : ℝ)
    (hab : a < b) (hM : 0 ≤ M) (hQ : SpectralPrimitiveLipschitz Q a b M)
    (hm : SpectralPrimitiveMonotone Q a b) (hqpos : Q a < Q b) :
    let T := spectralGaugeFamily Q a b M hab.le hM hQ
    let A := fun E => (T E).left.value b
    let B := fun E => (T E).right.value b
    let C := fun E => (T E).left.slope b
    let D := fun E => (T E).right.slope b
    ∃ e0 H c J : ℝ, 0 < e0 ∧ 0 < H ∧ 0 < c ∧ 0 ≤ J ∧
      (∀ E, 0≤E → E≤e0 → 0<B E ∧ c≤C E ∧ C E≤H ∧ 0<A E+D E) ∧
      (∀ E, 0≤E → E≤e0 → |A E|≤H ∧ |D E|≤H) ∧
      (∀ E, 0≤E → E≤e0 → A E*D E-B E*C E=1) ∧
      (∀ E F, 0≤E → E≤F → F≤e0 →
        |A F-A E|≤J*(F-E) ∧ |C F-C E|≤J*(F-E) ∧ |D F-D E|≤J*(F-E)) := by
  dsimp only
  let T := spectralGaugeFamily Q a b M hab.le hM hQ
  let A := fun E => (T E).left.value b
  let B := fun E => (T E).right.value b
  let C := fun E => (T E).left.slope b
  let D := fun E => (T E).right.slope b
  change ∃ e0 H c J : ℝ, 0 < e0 ∧ 0 < H ∧ 0 < c ∧ 0 ≤ J ∧
      (∀ E, 0≤E → E≤e0 → 0<B E ∧ c≤C E ∧ C E≤H ∧ 0<A E+D E) ∧
      (∀ E, 0≤E → E≤e0 → |A E|≤H ∧ |D E|≤H) ∧
      (∀ E, 0≤E → E≤e0 → A E*D E-B E*C E=1) ∧
      (∀ E F, 0≤E → E≤F → F≤e0 →
        |A F-A E|≤J*(F-E) ∧ |C F-C E|≤J*(F-E) ∧ |D F-D E|≤J*(F-E))
  obtain ⟨R,hR,hQR⟩ := spectral_uniform_continuous_bounded Q a b hab.le
    (spectral_primitive_lipschitz_uc Q a b M hM hQ)
  obtain ⟨n,hn⟩ := spectral_real_nat_upper (2*(R^2+R+1+1)*(b-a))
  have hn0 : 0<n := Nat.cast_pos.mp (lt_of_le_of_lt
    (mul_nonneg (by positivity : 0≤2*(R^2+R+1+1)) (sub_nonneg.mpr hab.le)) hn)
  let J := (R+1)^2*((2:ℝ)^n)^2*(b-a)
  have hJ : 0≤J := by
    dsimp [J]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hab.le)
  have hmod (E F : ℝ) (he : 0≤E) (hef : E≤F) (hf : F≤1) :
      |A F-A E|≤J*(F-E) ∧ |C F-C E|≤J*(F-E) ∧
      |B F-B E|≤J*(F-E) ∧ |D F-D E|≤J*(F-E) := by
    have hf0 : 0≤F := he.trans hef
    have h := spectral_gauge_basis_energy_bound (T F) (T E) R 1 n hab.le hR
      (by norm_num) (by rwa [abs_of_nonneg hf0])
      (by rw [abs_of_nonneg he]; exact hef.trans hf) hn0 hn.le hQR b hab.le le_rfl
    rw [abs_of_nonneg (sub_nonneg.mpr hef)] at h
    exact h
  have hz := spectral_gauge_basis_positive (T 0) hab hM hQ hm hqpos
  change 1≤A 0 ∧ b-a≤B 0 ∧ Q b-Q a≤C 0 ∧ 1≤D 0 ∧
    0<C 0 ∧ A 0*D 0-C 0*B 0=1 at hz
  obtain ⟨ha0,hb0,hc0,hd0,_,_⟩ := hz
  let k := min 1 (min (b-a) (Q b-Q a))
  have hk : 0<k := lt_min (by norm_num) (lt_min (sub_pos.mpr hab) (sub_pos.mpr hqpos))
  have hk1 : k≤1 := min_le_left _ _
  have hkb : k≤b-a := (min_le_right _ _).trans (min_le_left _ _)
  have hkc : k≤Q b-Q a := (min_le_right _ _).trans (min_le_right _ _)
  let e0 := min 1 (k/(2*(J+1)))
  have hden : 0<2*(J+1) := by linarith
  have he0 : 0<e0 := lt_min (by norm_num) (div_pos hk hden)
  let H := |A 0|+|C 0|+|D 0|+J+1
  let c := (Q b-Q a)/2
  have hH : 0<H := by dsimp [H]; positivity
  have hc : 0<c := div_pos (sub_pos.mpr hqpos) (by norm_num)
  have heone (E : ℝ) (hE : E≤e0) : E≤1 := hE.trans (min_le_left _ _)
  have hsmall (E : ℝ) (he : 0≤E) (hE : E≤e0) : J*E≤k/2 := by
    have hh := (le_div_iff₀ hden).mp (hE.trans (min_le_right _ _))
    nlinarith only [hh,he]
  have hnear (E : ℝ) (he : 0≤E) (hE : E≤e0) :
      |A E-A 0|≤J*E ∧ |C E-C 0|≤J*E ∧ |B E-B 0|≤J*E ∧ |D E-D 0|≤J*E := by
    simpa only [sub_zero] using hmod 0 E le_rfl he (heone E hE)
  have habs (x y E : ℝ) (h : |x-y|≤J*E) (hE : E≤1) : |x|≤|y|+J := by
    have ht : |x|≤|x-y|+|y| := by
      calc
        _ = |(x-y)+y| := by rw [sub_add_cancel]
        _ ≤ _ := abs_add _ _
    have hmul := mul_le_mul_of_nonneg_left hE hJ
    linarith
  refine ⟨e0,H,c,J,he0,hH,hc,hJ,?_,?_,?_,?_⟩
  · intro E he hE
    obtain ⟨hA,hC,hB,hD⟩ := hnear E he hE
    have hs := hsmall E he hE
    have hAC := (abs_le.mp hA).1
    have hCC := (abs_le.mp hC).1
    have hBC := (abs_le.mp hB).1
    have hDC := (abs_le.mp hD).1
    have hCup := le_abs_self (C E)
    have hCbd := habs (C E) (C 0) E hC (heone E hE)
    refine ⟨?_,?_,?_,?_⟩
    · linarith
    · dsimp [c]; linarith
    · dsimp [H]; linarith [abs_nonneg (A 0),abs_nonneg (D 0)]
    · linarith
  · intro E he hE
    obtain ⟨hA,_,_,hD⟩ := hnear E he hE
    have hAbd := habs (A E) (A 0) E hA (heone E hE)
    have hDbd := habs (D E) (D 0) E hD (heone E hE)
    dsimp [H]
    exact ⟨by linarith [abs_nonneg (C 0),abs_nonneg (D 0)],
      by linarith [abs_nonneg (A 0),abs_nonneg (C 0)]⟩
  · intro E _ _
    have h := spectral_gauge_fundamental_det (T E) b hab.le le_rfl
    change A E*D E-C E*B E=1 at h
    linarith only [h]
  · intro E F he hef hf
    obtain ⟨hA,hC,_,hD⟩ := hmod E F he hef (heone F hf)
    exact ⟨hA,hC,hD⟩

end CampaignII

#print axioms CampaignII.spectral_gauge_positive_band
#check CampaignII.spectral_gauge_positive_band
