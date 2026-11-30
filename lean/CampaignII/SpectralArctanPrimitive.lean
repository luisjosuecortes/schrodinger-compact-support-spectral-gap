import CampaignII.SpectralRootIVT

/-! A normalized actual primitive of the arctangent derivative on [-1,1].
The secant and cubic bounds used for quantization follow from the tagged
Riemann FTC, not a symbolic approximation of an inverse tangent. -/
namespace CampaignII
noncomputable section

def spectralArctanDerivative (x : ℝ) : ℝ := 1/(1+x^2)

theorem spectral_arctan_derivative_bounds (x : ℝ) (hx : -1 ≤ x) (hy : x ≤ 1) :
    1/2 ≤ spectralArctanDerivative x ∧ spectralArctanDerivative x ≤ 1 := by
  have hx' : 0 ≤ 1-x := by linarith
  have hy' : 0 ≤ 1+x := by linarith
  have hsq : x^2 ≤ 1 := by nlinarith [mul_nonneg hx' hy']
  have hp : 0 < 1+x^2 := by positivity
  unfold spectralArctanDerivative
  constructor
  · apply (le_div_iff₀ hp).mpr
    linarith
  · apply (div_le_iff₀ hp).mpr
    nlinarith

theorem spectral_arctan_derivative_uniform :
    SpectralUniformContinuousOn spectralArctanDerivative (-1) 1 := by
  apply spectral_secant_uniform_continuous _ _ _ 2 (by norm_num)
  intro x y hx hxy hy
  have hx1 : x ≤ 1 := hxy.trans hy
  have hy1 : -1 ≤ y := hx.trans hxy
  have hsum : |x+y| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hdenx : 0 < 1+x^2 := by positivity
  have hdeny : 0 < 1+y^2 := by positivity
  have hden : 1 ≤ (1+x^2)*(1+y^2) := by
    nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  have he : spectralArctanDerivative y-spectralArctanDerivative x =
      (x-y)*(x+y)/((1+x^2)*(1+y^2)) := by
    unfold spectralArctanDerivative
    rw [div_sub_div _ _ hdeny.ne' hdenx.ne',mul_comm (1+y^2) (1+x^2)]
    congr 1
    ring
  rw [he,abs_div,abs_mul,abs_of_pos (mul_pos hdenx hdeny),
    abs_of_nonpos (sub_nonpos.mpr hxy)]
  calc
    _ ≤ (-(x-y))*|x+y| := div_le_self (mul_nonneg (by linarith) (abs_nonneg _)) hden
    _ ≤ (-(x-y))*2 := mul_le_mul_of_nonneg_left hsum (by linarith)
    _ = _ := by ring

/-- Existence of the actual real arctangent primitive on the unit interval,
normalized at zero. -/
theorem spectral_arctan_on_unit_exists :
    ∃ φ : ℝ → ℝ, φ 0=0 ∧
      SpectralUniformIncrement φ spectralArctanDerivative (-1) 1 := by
  obtain ⟨F,_,hF⟩ := spectral_primitive_exists spectralArctanDerivative (-1) 1
    (by norm_num) spectral_arctan_derivative_uniform
  refine ⟨fun x => F x-F 0,by simp,?_⟩
  intro eps he
  obtain ⟨d,hd,h⟩ := hF eps he
  refine ⟨d,hd,?_⟩
  intro u z v hu huz hzv hv hs
  change |(F v-F 0)-(F u-F 0)-spectralArctanDerivative z*(v-u)| ≤ _
  rw [show (F v-F 0)-(F u-F 0)=F v-F u by ring]
  exact h u z v hu huz hzv hv hs

theorem spectral_arctan_secant (φ : ℝ → ℝ)
    (hφ : SpectralUniformIncrement φ spectralArctanDerivative (-1) 1)
    (x y : ℝ) (hx : -1≤x) (hxy : x≤y) (hy : y≤1) :
    (y-x)/2 ≤ φ y-φ x ∧ φ y-φ x ≤ y-x := by
  have hI := spectral_riemann_ftc φ spectralArctanDerivative x y hxy
    (spectral_increment_restrict _ _ (-1) 1 x y hx hy hφ)
  have hlo := spectral_riemann_mono (fun _ => (1:ℝ)/2) spectralArctanDerivative
    x y _ _ hxy (spectral_riemann_constant x y (1/2)) hI
    (fun z hz hz' => (spectral_arctan_derivative_bounds z (hx.trans hz) (hz'.trans hy)).1)
  have hhi := spectral_riemann_mono spectralArctanDerivative (fun _ => (1:ℝ))
    x y _ _ hxy hI (spectral_riemann_constant x y 1)
    (fun z hz hz' => (spectral_arctan_derivative_bounds z (hx.trans hz) (hz'.trans hy)).2)
  constructor <;> linarith

/-- The cubic error is bounded using the FTC on the actual interval between
zero and x. The derivative difference is at most x² there. -/
theorem spectral_arctan_cubic (φ : ℝ → ℝ)
    (h0 : φ 0=0)
    (hφ : SpectralUniformIncrement φ spectralArctanDerivative (-1) 1)
    (x : ℝ) (hx : -1≤x) (hy : x≤1) :
    |φ x-x| ≤ |x|^3 := by
  have hD : SpectralUniformIncrement (fun z => φ z-z)
      (fun z => spectralArctanDerivative z-1) (-1) 1 :=
    spectral_increment_subtract φ (fun z => z) spectralArctanDerivative (fun _ => 1)
      (-1) 1 hφ (spectral_increment_id (-1) 1)
  have hb (z : ℝ) (hz : z^2≤x^2) : |spectralArctanDerivative z-1| ≤ x^2 := by
    have hpos : 0 < 1+z^2 := by positivity
    have hle : spectralArctanDerivative z ≤ 1 := by
      unfold spectralArctanDerivative
      apply (div_le_iff₀ hpos).mpr
      nlinarith
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    unfold spectralArctanDerivative
    have he : -(1/(1+z^2)-1)=z^2/(1+z^2) := by
      rw [div_sub_one hpos.ne', ← neg_div]
      congr 1
      ring
    rw [he]
    exact (div_le_self (sq_nonneg z) (by nlinarith)).trans hz
  by_cases h : 0≤x
  · have he := spectral_increment_endpoint_bound (fun z => φ z-z)
      (fun z => spectralArctanDerivative z-1) 0 x (x^2) h
      (spectral_increment_restrict _ _ (-1) 1 0 x (by norm_num) hy hD)
      (fun z hz hz' => hb z (by nlinarith [mul_nonneg (sub_nonneg.mpr hz') (show 0≤x+z by linarith)]))
    change |(φ x-x)-(φ 0-0)| ≤ _ at he
    simp only [h0,sub_zero] at he
    rw [abs_of_nonneg h]
    nlinarith
  · have hneg : x≤0 := le_of_not_ge h
    have he := spectral_increment_endpoint_bound (fun z => φ z-z)
      (fun z => spectralArctanDerivative z-1) x 0 (x^2) hneg
      (spectral_increment_restrict _ _ (-1) 1 x 0 hx (by norm_num) hD)
      (fun z hz hz' => hb z (by nlinarith [mul_nonneg (sub_nonneg.mpr hz) (show 0≤ -x-z by linarith)]))
    change |(φ 0-0)-(φ x-x)| ≤ _ at he
    simp only [h0,sub_zero,zero_sub,abs_neg] at he
    rw [abs_of_nonpos hneg]
    nlinarith

end
end CampaignII

#print axioms CampaignII.spectral_arctan_derivative_uniform
#print axioms CampaignII.spectral_arctan_on_unit_exists
#print axioms CampaignII.spectral_arctan_secant
#print axioms CampaignII.spectral_arctan_cubic
