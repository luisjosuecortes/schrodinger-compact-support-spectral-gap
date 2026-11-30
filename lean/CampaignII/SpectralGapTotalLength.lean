import CampaignII.SpectralQuantizationRemainder

/-! Conversion of the explicit tail-length remainder to total interval
length. No asymptotic premise is used in this conversion. -/
namespace CampaignII

theorem spectral_gap_total_length_bound (d ell g K R₁ R₂ : ℝ)
    (hd : 1≤d) (hell : 0≤ell) (held : ell≤d)
    (hK : 0≤K) (hR₁ : 0≤R₁) (hR₂ : 0≤R₂)
    (hgap : |d^3*g-K|≤R₁/d+R₂/d^2) :
    |(2*d+ell)^3*g-8*K|≤
      (81*(R₁+R₂)+57*ell*K)/(2*d+ell) := by
  have hd0 : 0<d := by linarith
  let x := ell/d
  have hx0 : 0≤x := div_nonneg hell hd0.le
  have hx1 : x≤1 := (div_le_iff₀ hd0).mpr (by linarith)
  have hxsq : x^2≤x := by
    nlinarith only [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
  have hxcube : x^3≤x := by
    have h := mul_le_mul_of_nonneg_right hxsq hx0
    nlinarith only [h,hxsq]
  let P := (2+x)^3
  have hP8 : 8≤P := by
    dsimp [P]
    nlinarith only [hx0,sq_nonneg x,pow_nonneg hx0 3]
  have hPerr : P-8≤19*x := by
    dsimp [P]
    nlinarith only [hxsq,hxcube]
  have hP27 : P≤27 := by
    linarith only [hPerr,hx1]
  have hP0 : 0≤P := by linarith
  have hdiv : R₂/d^2≤R₂/d := by
    apply (div_le_div_iff₀ (pow_pos hd0 _) hd0).mpr
    nlinarith only [mul_nonneg hR₂ (show 0≤d^2-d by nlinarith only [mul_nonneg hd0.le (sub_nonneg.mpr hd)])]
  have hshort : |d^3*g-K|≤(R₁+R₂)/d := by
    rw [add_div]
    linarith only [hgap,hdiv]
  have hPscale : (2*d+ell)^3*g=P*(d^3*g) := by
    have heq : (2+x)*d=2*d+ell := by
      dsimp [x]
      rw [add_mul,div_mul_cancel₀ _ hd0.ne']
    calc
      _ = ((2+x)*d)^3*g := by rw [heq]
      _ = P*(d^3*g) := by dsimp [P]; rw [mul_pow]; ring
  let Y := 27*(R₁+R₂)+19*ell*K
  have hY : 0≤Y := by dsimp [Y]; positivity
  have hmain : |(2*d+ell)^3*g-8*K|≤Y/d := by
    rw [hPscale,show P*(d^3*g)-8*K=P*(d^3*g-K)+(P-8)*K by ring]
    calc
      _ ≤ |P*(d^3*g-K)|+|(P-8)*K| := abs_add _ _
      _ = P*|d^3*g-K|+(P-8)*K := by
        rw [abs_mul,abs_mul,abs_of_nonneg hP0,
          abs_of_nonneg (sub_nonneg.mpr hP8),abs_of_nonneg hK]
      _ ≤ 27*((R₁+R₂)/d)+(19*x)*K := by
        exact add_le_add (mul_le_mul hP27 hshort (abs_nonneg _) (by norm_num))
          (mul_le_mul_of_nonneg_right hPerr hK)
      _ = Y/d := by dsimp [Y,x]; ring
  have hL : 0<2*d+ell := by linarith
  have hlast : Y/d≤3*Y/(2*d+ell) := by
    apply (div_le_div_iff₀ hd0 hL).mpr
    have h := mul_le_mul_of_nonneg_left held hY
    nlinarith only [h]
  have hcoef : 3*Y=81*(R₁+R₂)+57*ell*K := by dsimp [Y]; ring
  rw [hcoef] at hlast
  exact hmain.trans hlast

end CampaignII
#print axioms CampaignII.spectral_gap_total_length_bound
