import CampaignII.SpectralPositiveQuantization

/-! Quantitative leading coefficient for the energy gap. The error is
explicit, finite and tends to zero on u=p/a for fixed p,M,J. -/
namespace CampaignII
noncomputable section

theorem spectral_quantization_root_error (φ z : ℝ → ℝ) (a u M J k : ℝ)
    (hu : 0<u) (hM : 0≤M) (hJ : 0≤J) (hscale : M*u≤1)
    (h0 : φ 0=0) (hφ : SpectralUniformIncrement φ spectralArctanDerivative (-1) 1)
    (hz : SpectralImpedanceBound z u M J)
    (hk : 0≤k) (hku : k≤u)
    (hroot : spectralQuantizationResidual φ z a u k=0) :
    |a*(k-u)| ≤ M*u ∧
      |a*(k-u)-z 0*k| ≤ (J+M^3)*u^3 := by
  have hk2 : k^2≤u^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hku) (show 0≤u+k by linarith)]
  have hk3 : k^3≤u^3 := by
    have h1 := mul_le_mul_of_nonneg_right hk2 hk
    have h2 := mul_le_mul_of_nonneg_left hku (sq_nonneg u)
    nlinarith only [h1,h2]
  obtain ⟨hzlo,hzhi⟩ := hz.1 _ (sq_nonneg _) hk2
  have hzabs : |z (k^2)|≤M := by rw [abs_of_neg hzhi]; linarith
  have harg : |k*z (k^2)|≤M*u := by
    rw [abs_mul,abs_of_nonneg hk]
    exact (mul_le_mul_of_nonneg_left hzabs hk).trans (by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hku hM)
  have hunit : |k*z (k^2)|≤1 := harg.trans hscale
  have hpa := spectral_arctan_abs_secant φ hφ 0 (k*z (k^2))
    (by norm_num) (by norm_num) (abs_le.mp hunit).1 (abs_le.mp hunit).2
  rw [h0,sub_zero,sub_zero] at hpa
  have hphase := spectral_arctan_cubic φ h0 hφ (k*z (k^2))
    (abs_le.mp hunit).1 (abs_le.mp hunit).2
  have hroot' : a*(k-u)=φ (k*z (k^2)) := by
    unfold spectralQuantizationResidual at hroot
    linarith
  have hzE : |z (k^2)-z 0|≤J*k^2 := by
    simpa only [sub_zero] using hz.2 0 (k^2) le_rfl (sq_nonneg _) hk2
  have hpow : |k*z (k^2)|^3 ≤ (M*u)^3 := pow_le_pow_left₀ (abs_nonneg _) harg 3
  constructor
  · rw [hroot']
    exact hpa.trans harg
  · rw [hroot']
    calc
      _ = |(φ (k*z (k^2))-k*z (k^2))+k*(z (k^2)-z 0)| := by congr 1; ring
      _ ≤ |φ (k*z (k^2))-k*z (k^2)|+|k*(z (k^2)-z 0)| := abs_add _ _
      _ ≤ (M*u)^3+k*(J*k^2) := by
        rw [abs_mul,abs_of_nonneg hk]
        exact add_le_add (hphase.trans hpow) (mul_le_mul_of_nonneg_left hzE hk)
      _ ≤ (J+M^3)*u^3 := by
        have h := mul_le_mul_of_nonneg_left hk3 hJ
        nlinarith only [h]

/-- One root's scaled energy differs from the common leading energy and
its zero-energy impedance shift by an explicit O(1/a) remainder. -/
theorem spectral_quantization_energy_error (φ z : ℝ → ℝ) (a u M J k : ℝ)
    (ha : 0<a) (hu : 0<u) (hM : 0≤M) (hJ : 0≤J) (hscale : M*u≤1)
    (h0 : φ 0=0) (hφ : SpectralUniformIncrement φ spectralArctanDerivative (-1) 1)
    (hz : SpectralImpedanceBound z u M J)
    (hk : 0≤k) (hku : k≤u)
    (hroot : spectralQuantizationResidual φ z a u k=0) :
    |a^3*(k^2-u^2)-2*(a*u)^2*z 0| ≤
      3*a*M^2*u^2+2*a^2*(J+M^3)*u^4 := by
  obtain ⟨h1,h2⟩ := spectral_quantization_root_error φ z a u M J k
    hu hM hJ hscale h0 hφ hz hk hku hroot
  obtain ⟨hlo,hhi⟩ := hz.1 0 le_rfl (sq_nonneg u)
  have hz0 : |z 0|≤M := by rw [abs_of_neg hhi]; linarith
  have haerr : |a^2*(k-u)-a*u*z 0|≤M^2*u+a*(J+M^3)*u^3 := by
    calc
      _ = |z 0*(a*(k-u))+a*(a*(k-u)-z 0*k)| := by congr 1; ring
      _ ≤ |z 0*(a*(k-u))|+|a*(a*(k-u)-z 0*k)| := abs_add _ _
      _ ≤ M*(M*u)+a*((J+M^3)*u^3) := by
        rw [abs_mul (z 0) (a*(k-u)),abs_mul a (a*(k-u)-z 0*k),abs_of_pos ha]
        exact add_le_add (mul_le_mul hz0 h1 (abs_nonneg _) hM)
          (mul_le_mul_of_nonneg_left h2 ha.le)
      _ = _ := by ring
  have hfac : |a*k+a*u|≤2*a*u := by
    rw [abs_of_nonneg (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hku ha.le]
  have hfac' : |a*u*z 0|≤a*u*M := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg ha.le hu.le)]
    exact mul_le_mul_of_nonneg_left hz0 (mul_nonneg ha.le hu.le)
  calc
    _ = |(a*k+a*u)*(a^2*(k-u)-a*u*z 0)+(a*u*z 0)*(a*(k-u))| := by congr 1; ring
    _ ≤ |(a*k+a*u)*(a^2*(k-u)-a*u*z 0)|+|(a*u*z 0)*(a*(k-u))| := abs_add _ _
    _ ≤ (2*a*u)*(M^2*u+a*(J+M^3)*u^3)+(a*u*M)*(M*u) := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul hfac haerr (abs_nonneg _) (by positivity))
        (mul_le_mul hfac' h1 (abs_nonneg _) (by positivity))
    _ = _ := by ring

/-- Explicit finite remainder after subtraction of the two energy
expansions. This certifies the leading coefficient, not just the power. -/
theorem spectral_quantization_gap_error (φ z₁ z₂ : ℝ → ℝ)
    (a u M J k₁ k₂ : ℝ)
    (ha : 0<a) (hu : 0<u) (hM : 0≤M) (hJ : 0≤J) (hscale : M*u≤1)
    (h0 : φ 0=0) (hφ : SpectralUniformIncrement φ spectralArctanDerivative (-1) 1)
    (hz₁ : SpectralImpedanceBound z₁ u M J) (hz₂ : SpectralImpedanceBound z₂ u M J)
    (hk₁ : 0≤k₁) (hku₁ : k₁≤u) (hk₂ : 0≤k₂) (hku₂ : k₂≤u)
    (hr₁ : spectralQuantizationResidual φ z₁ a u k₁=0)
    (hr₂ : spectralQuantizationResidual φ z₂ a u k₂=0) :
    |a^3*(k₂^2-k₁^2)-2*(a*u)^2*(z₂ 0-z₁ 0)|≤
      6*a*M^2*u^2+4*a^2*(J+M^3)*u^4 := by
  have h1 := spectral_quantization_energy_error φ z₁ a u M J k₁
    ha hu hM hJ hscale h0 hφ hz₁ hk₁ hku₁ hr₁
  have h2 := spectral_quantization_energy_error φ z₂ a u M J k₂
    ha hu hM hJ hscale h0 hφ hz₂ hk₂ hku₂ hr₂
  calc
    _ = |(a^3*(k₂^2-u^2)-2*(a*u)^2*z₂ 0)-
      (a^3*(k₁^2-u^2)-2*(a*u)^2*z₁ 0)| := by congr 1; ring
    _ ≤ |a^3*(k₂^2-u^2)-2*(a*u)^2*z₂ 0|+
      |a^3*(k₁^2-u^2)-2*(a*u)^2*z₁ 0| := by
      rw [sub_eq_add_neg]
      exact (abs_add _ _).trans (by rw [abs_neg])
    _ ≤ _ := by linarith only [h1,h2]

/-- The inverse-length form used for a fixed half-period p. -/
theorem spectral_quantization_gap_fixed_phase (φ z₁ z₂ : ℝ → ℝ)
    (a p M J k₁ k₂ : ℝ)
    (ha : 0<a) (hp : 0<p) (hM : 0≤M) (hJ : 0≤J) (hscale : M*(p/a)≤1)
    (h0 : φ 0=0) (hφ : SpectralUniformIncrement φ spectralArctanDerivative (-1) 1)
    (hz₁ : SpectralImpedanceBound z₁ (p/a) M J) (hz₂ : SpectralImpedanceBound z₂ (p/a) M J)
    (hk₁ : 0≤k₁) (hku₁ : k₁≤p/a) (hk₂ : 0≤k₂) (hku₂ : k₂≤p/a)
    (hr₁ : spectralQuantizationResidual φ z₁ a (p/a) k₁=0)
    (hr₂ : spectralQuantizationResidual φ z₂ a (p/a) k₂=0) :
    |a^3*(k₂^2-k₁^2)-2*p^2*(z₂ 0-z₁ 0)|≤
      6*M^2*p^2/a+4*(J+M^3)*p^4/a^2 := by
  have h := spectral_quantization_gap_error φ z₁ z₂ a (p/a) M J k₁ k₂
    ha (div_pos hp ha) hM hJ hscale h0 hφ hz₁ hz₂ hk₁ hku₁ hk₂ hku₂ hr₁ hr₂
  have he : a*(p/a)=p := by rw [mul_comm,div_mul_cancel₀ _ ha.ne']
  rw [he] at h
  have he1 : a*(p/a)^2=p^2/a := by
    apply (eq_div_iff ha.ne').mpr
    calc
      _ = (a*(p/a))^2 := by ring
      _ = _ := by rw [he]
  have he2 : a^2*(p/a)^4=p^4/a^2 := by
    apply (eq_div_iff (pow_ne_zero 2 ha.ne')).mpr
    calc
      _ = (a*(p/a))^4 := by ring
      _ = _ := by rw [he]
  calc
    _ ≤ 6*a*M^2*(p/a)^2+4*a^2*(J+M^3)*(p/a)^4 := h
    _ = 6*M^2*(a*(p/a)^2)+4*(J+M^3)*(a^2*(p/a)^4) := by ring
    _ = _ := by rw [he1,he2,mul_div_assoc,mul_div_assoc]

end
end CampaignII

#print axioms CampaignII.spectral_quantization_root_error
#print axioms CampaignII.spectral_quantization_energy_error
#print axioms CampaignII.spectral_quantization_gap_error
#print axioms CampaignII.spectral_quantization_gap_fixed_phase
