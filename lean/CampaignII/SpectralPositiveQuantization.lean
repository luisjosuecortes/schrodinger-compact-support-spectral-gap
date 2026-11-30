import CampaignII.SpectralArctanPrimitive

/-! Exact continuous roots of the two low-energy impedance branches.
The phase is the actual normalized arctangent primitive on [-1,1].
All estimates are finite, with no asymptotic or root-existence premise. -/
namespace CampaignII
noncomputable section

/-- An energy-dependent negative impedance, bounded and Lipschitz
throughout the energy interval corresponding to 0≤k≤u. -/
def SpectralImpedanceBound (z : ℝ → ℝ) (u M J : ℝ) : Prop :=
  (∀ E, 0≤E → E≤u^2 → -M≤z E ∧ z E<0) ∧
  (∀ E E', 0≤E → E≤E' → E'≤u^2 → |z E'-z E| ≤ J*(E'-E))

def spectralQuantizationResidual (φ z : ℝ → ℝ) (a u k : ℝ) : ℝ :=
  a*(k-u)-φ (k*z (k^2))

theorem spectral_arctan_abs_secant (φ : ℝ → ℝ)
    (hφ : SpectralUniformIncrement φ spectralArctanDerivative (-1) 1)
    (x y : ℝ) (hx : -1≤x) (hx' : x≤1) (hy : -1≤y) (hy' : y≤1) :
    |φ y-φ x| ≤ |y-x| := by
  by_cases hxy : x≤y
  · obtain ⟨h1,h2⟩ := spectral_arctan_secant φ hφ x y hx hxy hy'
    have hpos : 0≤φ y-φ x := by linarith
    rw [abs_of_nonneg hpos,abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact h2
  · have hxy' : y≤x := le_of_not_ge hxy
    obtain ⟨h1,h2⟩ := spectral_arctan_secant φ hφ y x hy hxy' hx'
    have hpos : 0≤φ x-φ y := by linarith
    rw [abs_sub_comm (φ y) (φ x),abs_sub_comm y x,
      abs_of_nonneg hpos,abs_of_nonneg (sub_nonneg.mpr hxy')]
    exact h2

private theorem spectral_impedance_argument (z : ℝ → ℝ) (u M J k : ℝ)
    (hu : 0≤u) (hM : 0≤M) (hscale : M*u≤1)
    (hz : SpectralImpedanceBound z u M J) (hk : 0≤k) (hku : k≤u) :
    -1≤k*z (k^2) ∧ k*z (k^2)≤0 ∧ |z (k^2)|≤M := by
  have hk2 : k^2≤u^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hku) (show 0≤u+k by linarith)]
  obtain ⟨h1,h2⟩ := hz.1 _ (sq_nonneg _) hk2
  have h3 := mul_le_mul_of_nonneg_left h1 hk
  have h4 := mul_le_mul_of_nonneg_left hku hM
  refine ⟨by nlinarith only [h3,h4,hscale],mul_nonpos_of_nonneg_of_nonpos hk h2.le,?_⟩
  rw [abs_of_neg h2]
  linarith

/-- The argument k*z(k²) has a Lipschitz bound uniform on the frequency
interval. The factor 2Ju² is the cost of changing energy. -/
theorem spectral_impedance_argument_secant (z : ℝ → ℝ) (u M J : ℝ)
    (hu : 0≤u) (hM : 0≤M) (hJ : 0≤J)
    (hz : SpectralImpedanceBound z u M J)
    (x y : ℝ) (hx : 0≤x) (hxy : x≤y) (hy : y≤u) :
    |y*z (y^2)-x*z (x^2)| ≤ (M+2*J*u^2)*(y-x) := by
  have hy0 : 0≤y := hx.trans hxy
  have hx2 : x^2≤y^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0≤y+x by linarith)]
  have hy2 : y^2≤u^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0≤u+y by linarith)]
  have hzY := hz.1 _ (sq_nonneg _) hy2
  have hY : |z (y^2)|≤M := by rw [abs_of_neg hzY.2]; linarith [hzY.1]
  have hd := hz.2 (x^2) (y^2) (sq_nonneg _) hx2 hy2
  have hprod : x*(x+y)≤2*u^2 := by
    have h1 := mul_le_mul_of_nonneg_right (hxy.trans hy) (show 0≤x+y by linarith)
    have h2 := mul_le_mul_of_nonneg_left (show x+y≤2*u by linarith) hu
    nlinarith only [h1,h2]
  have hprod' := mul_le_mul_of_nonneg_left hprod hJ
  have hprod'' := mul_le_mul_of_nonneg_right hprod' (sub_nonneg.mpr hxy)
  calc
    _ = |(y-x)*z (y^2)+x*(z (y^2)-z (x^2))| := by congr 1; ring
    _ ≤ |(y-x)*z (y^2)|+|x*(z (y^2)-z (x^2))| := abs_add _ _
    _ ≤ (y-x)*M+x*(J*(y^2-x^2)) := by
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hxy),abs_of_nonneg hx]
      exact add_le_add (mul_le_mul_of_nonneg_left hY (sub_nonneg.mpr hxy))
        (mul_le_mul_of_nonneg_left hd hx)
    _ ≤ (M+2*J*u^2)*(y-x) := by nlinarith only [hprod'']

theorem spectral_quantization_secant (φ z : ℝ → ℝ) (a u M J : ℝ)
    (hu : 0≤u) (hM : 0≤M) (hJ : 0≤J) (hscale : M*u≤1)
    (hφ : SpectralUniformIncrement φ spectralArctanDerivative (-1) 1)
    (hz : SpectralImpedanceBound z u M J) (x y : ℝ)
    (hx : 0≤x) (hxy : x≤y) (hy : y≤u) :
    (a-(M+2*J*u^2))*(y-x) ≤
        spectralQuantizationResidual φ z a u y-spectralQuantizationResidual φ z a u x ∧
      spectralQuantizationResidual φ z a u y-spectralQuantizationResidual φ z a u x ≤
        (a+(M+2*J*u^2))*(y-x) := by
  have hxa := spectral_impedance_argument z u M J x hu hM hscale hz hx (hxy.trans hy)
  have hya := spectral_impedance_argument z u M J y hu hM hscale hz (hx.trans hxy) hy
  have h1 := spectral_arctan_abs_secant φ hφ (x*z (x^2)) (y*z (y^2))
    hxa.1 (hxa.2.1.trans (by norm_num)) hya.1 (hya.2.1.trans (by norm_num))
  have h2 := spectral_impedance_argument_secant z u M J hu hM hJ hz x y hx hxy hy
  have h := abs_le.mp (h1.trans h2)
  unfold spectralQuantizationResidual
  constructor <;> nlinarith only [h.1,h.2]

/-- Each continuous branch has exactly one root in (u/2,u); indeed this
is its unique root in the entire interval [0,u]. -/
theorem spectral_quantization_unique_root (φ z : ℝ → ℝ) (a u M J : ℝ)
    (hu : 0<u) (hM : 0≤M) (hJ : 0≤J) (hscale : M*u≤1)
    (ha : 2*(M+2*J*u^2)<a)
    (h0 : φ 0=0) (hφ : SpectralUniformIncrement φ spectralArctanDerivative (-1) 1)
    (hz : SpectralImpedanceBound z u M J) :
    ∃ k : ℝ, u/2<k ∧ k<u ∧ spectralQuantizationResidual φ z a u k=0 ∧
      ∀ x, 0≤x → x≤u → spectralQuantizationResidual φ z a u x=0 → x=k := by
  let f := spectralQuantizationResidual φ z a u
  let H := M+2*J*u^2
  have hH : 0≤H := by dsimp [H]; positivity
  have ha' : 0<a-H := by dsimp [H] at *; linarith
  have ha0 : 0<a := by linarith
  have hsec (x y : ℝ) (hx : 0≤x) (hxy : x≤y) (hy : y≤u) :
      (a-H)*(y-x)≤f y-f x ∧ f y-f x≤(a+H)*(y-x) :=
    spectral_quantization_secant φ z a u M J hu.le hM hJ hscale hφ hz x y hx hxy hy
  have hl : f (u/2)<0 := by
    have harg := spectral_impedance_argument z u M J (u/2) hu.le hM hscale hz
      (by linarith) (by linarith)
    have hp := spectral_arctan_abs_secant φ hφ 0 ((u/2)*z ((u/2)^2))
      (by norm_num) (by norm_num) harg.1 (harg.2.1.trans (by norm_num))
    rw [h0,sub_zero,sub_zero,abs_mul,abs_of_nonneg (show 0≤u/2 by linarith)] at hp
    have hb := (abs_le.mp (hp.trans (mul_le_mul_of_nonneg_left harg.2.2
      (show 0≤u/2 by linarith)))).1
    have hAM : M<a := by dsimp [H] at hH ha'; nlinarith [mul_nonneg hJ (sq_nonneg u)]
    have hstrict := mul_pos (sub_pos.mpr hAM) hu
    dsimp [f,spectralQuantizationResidual]
    nlinarith only [hb,hstrict]
  have hr : 0<f u := by
    have harg := spectral_impedance_argument z u M J u hu.le hM hscale hz hu.le le_rfl
    have hneg := mul_neg_of_pos_of_neg hu (hz.1 (u^2) (sq_nonneg _) le_rfl).2
    have hs := (spectral_arctan_secant φ hφ (u*z (u^2)) 0 harg.1 hneg.le (by norm_num)).1
    rw [h0] at hs
    dsimp [f,spectralQuantizationResidual]
    rw [sub_self,mul_zero]
    linarith
  have hc : SpectralUniformContinuousOn f (u/2) u := by
    apply spectral_secant_uniform_continuous f (u/2) u (a+H) (by linarith)
    intro x y hx hxy hy
    have hh := hsec x y (by linarith) hxy hy
    have hnon := mul_nonneg ha'.le (sub_nonneg.mpr hxy)
    rw [abs_of_nonneg (by linarith [hh.1,hnon])]
    exact hh.2
  obtain ⟨k,hkl,hku,hk⟩ := spectral_uniform_ivt_zero f (u/2) u
    (by linarith) hc hl.le hr.le
  have hklo : u/2<k := lt_of_le_of_ne hkl (fun he => by rw [←he] at hk; linarith)
  have hkhi : k<u := lt_of_le_of_ne hku (fun he => by rw [he] at hk; linarith)
  refine ⟨k,hklo,hkhi,hk,?_⟩
  intro x hx hxu hroot
  change f x=0 at hroot
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · have hh := (hsec x k hx hlt.le hku).1
    rw [hroot,hk,sub_self] at hh
    exact (not_le_of_gt (mul_pos ha' (sub_pos.mpr hlt))) hh
  · have hh := (hsec k x (by linarith) hlt.le hxu).1
    rw [hroot,hk,sub_self] at hh
    exact (not_le_of_gt (mul_pos ha' (sub_pos.mpr hlt))) hh

/-- Exact two-root theorem with explicit finite cubic-order energy
separation. Here u=p/a; the form without division is useful in Lean. -/
theorem spectral_quantization_two_roots (φ z₁ z₂ : ℝ → ℝ) (a u M J δ : ℝ)
    (hu : 0<u) (hM : 0≤M) (hJ : 0≤J) (hδ : 0<δ) (hscale : M*u≤1)
    (ha : 2*(M+2*J*u^2)<a)
    (h0 : φ 0=0) (hφ : SpectralUniformIncrement φ spectralArctanDerivative (-1) 1)
    (hz₁ : SpectralImpedanceBound z₁ u M J)
    (hz₂ : SpectralImpedanceBound z₂ u M J)
    (hgap : ∀ E, 0≤E → E≤u^2 → δ≤z₂ E-z₁ E) :
    ∃ k₁ k₂ : ℝ, u/2<k₁ ∧ k₁<k₂ ∧ k₂<u ∧
      spectralQuantizationResidual φ z₁ a u k₁=0 ∧
      spectralQuantizationResidual φ z₂ a u k₂=0 ∧
      (∀ x, 0≤x → x≤u →
        ((spectralQuantizationResidual φ z₁ a u x=0 ∨
          spectralQuantizationResidual φ z₂ a u x=0) ↔ x=k₁ ∨ x=k₂)) ∧
      δ*(a*u)^2/8≤a^3*(k₂^2-k₁^2) ∧
      a^3*(k₂^2-k₁^2)≤8*M*(a*u)^2 := by
  obtain ⟨k₁,h1l,h1u,h1,hu₁⟩ :=
    spectral_quantization_unique_root φ z₁ a u M J hu hM hJ hscale ha h0 hφ hz₁
  obtain ⟨k₂,h2l,h2u,h2,hu₂⟩ :=
    spectral_quantization_unique_root φ z₂ a u M J hu hM hJ hscale ha h0 hφ hz₂
  let H := M+2*J*u^2
  have hH : 0≤H := by dsimp [H]; positivity
  have hlarge : 2*H<a := ha
  have ha0 : 0<a := by linarith
  have h1pos : 0<k₁ := by linarith
  have h1sq : k₁^2≤u^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1u.le) (show 0≤u+k₁ by linarith)]
  have hgap1 := hgap (k₁^2) (sq_nonneg _) h1sq
  have harg₁ := spectral_impedance_argument z₁ u M J k₁ hu.le hM hscale hz₁ h1pos.le h1u.le
  have harg₂ := spectral_impedance_argument z₂ u M J k₁ hu.le hM hscale hz₂ h1pos.le h1u.le
  have hlt : k₁*z₁ (k₁^2)≤k₁*z₂ (k₁^2) :=
    mul_le_mul_of_nonneg_left (by linarith) h1pos.le
  have hphase := spectral_arctan_secant φ hφ (k₁*z₁ (k₁^2)) (k₁*z₂ (k₁^2))
    harg₁.1 hlt (harg₂.2.1.trans (by norm_num))
  let f := spectralQuantizationResidual φ z₂ a u
  have h1' : spectralQuantizationResidual φ z₁ a u k₁-f k₁ =
      φ (k₁*z₂ (k₁^2))-φ (k₁*z₁ (k₁^2)) := by dsimp [f,spectralQuantizationResidual]; ring
  rw [h1,zero_sub] at h1'
  have hlow : δ*k₁/2≤ -f k₁ := by
    have hm := mul_le_mul_of_nonneg_right hgap1 h1pos.le
    nlinarith only [hphase.1,h1',hm]
  have hhigh : -f k₁≤2*M*k₁ := by
    have hsum := add_le_add (abs_le.mp harg₁.2.2).1 (abs_le.mp harg₂.2.2).1
    have hm := mul_le_mul_of_nonneg_left
      (show z₂ (k₁^2)-z₁ (k₁^2)≤2*M by linarith [(abs_le.mp harg₂.2.2).2,(abs_le.mp harg₁.2.2).1]) h1pos.le
    nlinarith only [hphase.2,h1',hm]
  have hneg : f k₁<0 := by nlinarith only [hlow,mul_pos hδ h1pos]
  have h2' : f k₂=0 := h2
  have hk : k₁<k₂ := by
    by_contra! hn
    have hh := (spectral_quantization_secant φ z₂ a u M J hu.le hM hJ hscale hφ hz₂
      k₂ k₁ (by linarith) hn h1u.le).1
    change (a-H)*(k₁-k₂)≤f k₁-f k₂ at hh
    rw [h2',sub_zero] at hh
    have hnon := mul_nonneg (show 0≤a-H by linarith) (sub_nonneg.mpr hn)
    linarith
  have hsec := spectral_quantization_secant φ z₂ a u M J hu.le hM hJ hscale hφ hz₂
    k₁ k₂ h1pos.le hk.le h2u.le
  change (a-H)*(k₂-k₁)≤f k₂-f k₁ ∧ f k₂-f k₁≤(a+H)*(k₂-k₁) at hsec
  rw [h2',zero_sub] at hsec
  have hdiff : 0≤k₂-k₁ := sub_nonneg.mpr hk.le
  have hAlo : δ*u/8≤a*(k₂-k₁) := by
    have hh := mul_le_mul_of_nonneg_right (show a+H≤2*a by linarith) hdiff
    have hm := mul_le_mul_of_nonneg_left (show u/2≤k₁ by linarith) hδ.le
    nlinarith only [hsec.2,hlow,hh,hm]
  have hAhi : a*(k₂-k₁)≤4*M*u := by
    have hh := mul_le_mul_of_nonneg_right (show a/2≤a-H by linarith) hdiff
    have hm := mul_le_mul_of_nonneg_left h1u.le hM
    have hb := hh.trans (hsec.1.trans hhigh)
    nlinarith only [hb,hm]
  have hsum : u≤k₂+k₁ := by linarith
  have hsum' : k₂+k₁≤2*u := by linarith
  have hgaplo : δ*u^2/8≤a*(k₂^2-k₁^2) := by
    have h1m := mul_le_mul_of_nonneg_right hAlo hu.le
    have h2m := mul_le_mul_of_nonneg_left hsum (mul_nonneg ha0.le hdiff)
    nlinarith only [h1m,h2m]
  have hgaphi : a*(k₂^2-k₁^2)≤8*M*u^2 := by
    have h1m := mul_le_mul_of_nonneg_right hAhi (show 0≤2*u by linarith)
    have h2m := mul_le_mul_of_nonneg_left hsum' (mul_nonneg ha0.le hdiff)
    nlinarith only [h1m,h2m]
  refine ⟨k₁,k₂,h1l,hk,h2u,h1,h2,?_,?_,?_⟩
  · intro x hx hxu
    constructor
    · rintro (h|h)
      · exact Or.inl (hu₁ x hx hxu h)
      · exact Or.inr (hu₂ x hx hxu h)
    · rintro (rfl|rfl)
      · exact Or.inl h1
      · exact Or.inr h2
  · have hh := mul_le_mul_of_nonneg_left hgaplo (sq_nonneg a)
    nlinarith only [hh]
  · have hh := mul_le_mul_of_nonneg_left hgaphi (sq_nonneg a)
    nlinarith only [hh]

end
end CampaignII

#print axioms CampaignII.spectral_impedance_argument_secant
#print axioms CampaignII.spectral_quantization_secant
#print axioms CampaignII.spectral_quantization_unique_root
#print axioms CampaignII.spectral_quantization_two_roots
