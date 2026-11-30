import CampaignII.SpectralScaledFree
import CampaignII.SpectralOscillatorPhase
import CampaignII.SpectralPositiveQuantization
import CampaignII.SpectralImpedanceStability
import CampaignII.SpectralQuantizationRemainder

/-! Match the actual free oscillator and central transfer characteristic
to the two certified phase roots. Positivity excludes every earlier
part of the first half-period; no enumeration or spectral premise. -/
namespace CampaignII

noncomputable def spectralCharacteristic (A B C D c s : ℝ → ℝ) (d k : ℝ) : ℝ :=
  B (k^2)*(c (k*d))^2+C (k^2)*((1/k)*s (k*d))^2+
    (A (k^2)+D (k^2))*((1/k)*s (k*d))*c (k*d)

theorem spectral_arctan_inj_unit (φ : ℝ → ℝ)
    (hφ : SpectralUniformIncrement φ spectralArctanDerivative (-1) 1)
    (x y : ℝ) (hx : -1≤x) (hx' : x≤1) (hy : -1≤y) (hy' : y≤1)
    (heq : φ x=φ y) : x=y := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have hh := (spectral_arctan_secant φ hφ x y hx h.le hy').1
    rw [heq,sub_self] at hh
    linarith
  · have hh := (spectral_arctan_secant φ hφ y x hy h.le hx').1
    rw [heq,sub_self] at hh
    linarith

/-- Exact characteristic/phase equivalence on the entire first
positive half-period, for small enough impedance arguments. -/
theorem spectral_characteristic_phase_iff
    (A B C D c s φ z₁ z₂ : ℝ → ℝ) (α β d u M J k : ℝ)
    (hd : 0<d) (hk : 0<k) (hku : k≤u) (hdu : d*u=β)
    (hα : 1≤α) (hαβ : α+1≤β) (hβ : β≤6)
    (hM : 0≤M) (hscale : M*u≤1/8)
    (hc : SpectralUniformIncrement c (fun x => -s x) 0 8)
    (hs : SpectralUniformIncrement s c 0 8)
    (hc0 : c 0=1) (hs0 : s 0=0)
    (hcα : c α=0) (hsα : s α=1) (hcβ : c β= -1) (hsβ : s β=0)
    (hcpos : ∀ x, 0≤x → x<α → 0<c x)
    (hcneg : ∀ x, α<x → x≤β → c x<0)
    (hspos : ∀ x, 0<x → x<β → 0<s x)
    (hφ0 : φ 0=0)
    (hφ : SpectralUniformIncrement φ spectralArctanDerivative (-1) 1)
    (hz₁ : SpectralImpedanceBound z₁ u M J)
    (hz₂ : SpectralImpedanceBound z₂ u M J)
    (hB : 0<B (k^2)) (hC : 0<C (k^2)) (hT : 0<A (k^2)+D (k^2))
    (hpoly : ∀ z, C (k^2)*z^2+(A (k^2)+D (k^2))*z+B (k^2)=0 ↔
      z=z₁ (k^2) ∨ z=z₂ (k^2)) :
    spectralCharacteristic A B C D c s d k=0 ↔
      spectralQuantizationResidual φ z₁ d u k=0 ∨
      spectralQuantizationResidual φ z₂ d u k=0 := by
  let θ := k*d
  have hθ : 0<θ := mul_pos hk hd
  have hθβ : θ≤β := by
    have hh := mul_le_mul_of_nonneg_right hku hd.le
    dsimp [θ]
    nlinarith only [hh,hdu]
  have hθ8 : θ≤8 := by linarith
  have hβ0 : 0<β := by linarith
  have hnorm := spectral_oscillator_unit_norm c s 0 8 (by norm_num) hc hs hc0 hs0
  obtain ⟨hbd,_⟩ := spectral_oscillator_unit_bounds c s 0 8 hc hs hnorm
  obtain ⟨hphase,_⟩ := spectral_oscillator_phase_near_zero c s φ β
    (by linarith) (by linarith) hc hs hc0 hs0 hcβ hsβ hφ0 hφ
  have hksq : k^2≤u^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hku) (show 0≤u+k by linarith)]
  have arg (z : ℝ → ℝ) (hz : SpectralImpedanceBound z u M J) :
      |z (k^2)|≤M ∧ |k*z (k^2)|≤1/8 := by
    obtain ⟨hl,hn⟩ := hz.1 _ (sq_nonneg _) hksq
    have hh : |z (k^2)|≤M := abs_le.mpr ⟨hl,by linarith⟩
    refine ⟨hh,?_⟩
    rw [abs_mul,abs_of_nonneg hk.le]
    have h1 := mul_le_mul_of_nonneg_left hh hk.le
    have h2 := mul_le_mul_of_nonneg_right hku hM
    nlinarith only [h1,h2,hscale]
  have ha₁ := arg z₁ hz₁
  have ha₂ := arg z₂ hz₂
  have hfirst : θ≤α → 0<spectralCharacteristic A B C D c s d k := by
    intro hle
    have hsθ : 0<s θ := hspos θ hθ (by linarith)
    have hcθ : 0≤c θ := by
      rcases lt_or_eq_of_le hle with h|h
      · exact (hcpos θ hθ.le h).le
      · rw [h,hcα]
    have hsdiv : 0<(1/k)*s θ := mul_pos (div_pos (by norm_num) hk) hsθ
    change 0<B (k^2)*(c θ)^2+C (k^2)*((1/k)*s θ)^2+
      (A (k^2)+D (k^2))*((1/k)*s θ)*c θ
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (mul_nonneg hB.le (sq_nonneg _))
        (mul_pos hC (sq_pos_of_pos hsdiv)))
      (mul_nonneg (mul_nonneg hT.le hsdiv.le) hcθ)
  have hfactor (hcθ : c θ≠0) :
      spectralCharacteristic A B C D c s d k =
        (c θ)^2*(C (k^2)*((s θ/c θ)/k)^2+
          (A (k^2)+D (k^2))*((s θ/c θ)/k)+B (k^2)) := by
    have hmul : c θ*((s θ/c θ)/k)=(1/k)*s θ := by
      calc
        _ = (c θ*(s θ/c θ))/k := by ring
        _ = s θ/k := by rw [mul_comm,div_mul_cancel₀ _ hcθ]
        _ = _ := by ring
    change B (k^2)*(c θ)^2+C (k^2)*((1/k)*s θ)^2+
      (A (k^2)+D (k^2))*((1/k)*s θ)*c θ=_
    rw [← hmul]
    ring
  have hlocal (hαθ : α<θ) (hrsmall : |s θ/c θ|≤1/8) :
      β-1/2≤θ := by
    by_contra! hn
    have hcθ := hcneg θ hαθ hθβ
    have hr : (s θ/c θ)*c θ=s θ := div_mul_cancel₀ _ hcθ.ne
    have hsθ : |s θ|≤1/8 := by
      rw [← hr,abs_mul]
      have hh := mul_le_mul hrsmall (hbd θ hθ.le hθ8).1
        (abs_nonneg _) (by norm_num : (0:ℝ)≤1/8)
      norm_num at hh
      exact hh
    let x := β-1/2
    have hx0 : 0≤x := by dsimp [x]; linarith
    have hxβ : x≤β := by dsimp [x]; linarith
    have hx8 : x≤8 := by linarith
    have hxc : θ≤x := hn.le
    have hS := spectral_riemann_ftc s c x β hxβ
      (spectral_increment_restrict _ _ 0 8 x β hx0 (by linarith) hs)
    have hS' := spectral_riemann_mono c (fun _ => -(1:ℝ)/2) x β _ _
      hxβ hS (spectral_riemann_constant x β (-(1:ℝ)/2))
      (fun y hy hy' => (hphase y hy (by linarith)).1)
    rw [hsβ] at hS'
    have hsx : 1/4≤s x := by dsimp [x] at hS'; linarith
    have hS2 := spectral_riemann_ftc s c θ x hxc
      (spectral_increment_restrict _ _ 0 8 θ x hθ.le hx8 hs)
    have hS2' := spectral_riemann_mono c (fun _ => 0) θ x _ _
      hxc hS2 (spectral_riemann_constant θ x 0)
      (fun y hy hy' => (hcneg y (hαθ.trans_le hy) (hy'.trans hxβ)).le)
    have hsle := (abs_le.mp hsθ).2
    simp only [zero_mul] at hS2'
    linarith
  have hmul (z : ℝ) : k*((s θ/c θ)/k)=s θ/c θ :=
    by rw [mul_comm,div_mul_cancel₀ _ hk.ne']
  constructor
  · intro hchar
    have hαθ : α<θ := by
      by_contra! hn
      have hh := hfirst hn
      rw [hchar] at hh
      exact (lt_irrefl _) hh
    have hcθ := (hcneg θ hαθ hθβ).ne
    have hh := hfactor hcθ
    rw [hchar] at hh
    have hzero := (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero 2 hcθ)
    have hz := (hpoly _).mp hzero
    have conclude (z : ℝ → ℝ) (hz : (s θ/c θ)/k=z (k^2))
        (harg : |k*z (k^2)|≤1/8) :
        spectralQuantizationResidual φ z d u k=0 := by
      have hr : k*z (k^2)=s θ/c θ := by rw [← hz,hmul 0]
      have hnear := hlocal hαθ (by rwa [← hr])
      have hp := (hphase θ hnear (by linarith)).2.2
      unfold spectralQuantizationResidual
      rw [hr,hp]
      dsimp [θ]
      nlinarith only [hdu]
    exact hz.elim (fun h => Or.inl (conclude z₁ h ha₁.2))
      (fun h => Or.inr (conclude z₂ h ha₂.2))
  · intro hroot
    have conclude (z : ℝ → ℝ) (harg : |k*z (k^2)|≤1/8)
        (hroot : spectralQuantizationResidual φ z d u k=0)
        (hbranch : C (k^2)*(z (k^2))^2+(A (k^2)+D (k^2))*z (k^2)+B (k^2)=0) :
        spectralCharacteristic A B C D c s d k=0 := by
      have harg' := abs_le.mp harg
      have hφbound := spectral_arctan_abs_secant φ hφ 0 (k*z (k^2))
        (by norm_num) (by norm_num) (by linarith) (by linarith)
      rw [hφ0,sub_zero,sub_zero] at hφbound
      have hnear : β-1/2≤θ := by
        unfold spectralQuantizationResidual at hroot
        have hh := (abs_le.mp (hφbound.trans harg)).1
        dsimp [θ]
        nlinarith only [hroot,hh,hdu]
      obtain ⟨hcθ,hr,heq⟩ := hphase θ hnear (by linarith)
      have hθφ : φ (k*z (k^2))=θ-β := by
        unfold spectralQuantizationResidual at hroot
        dsimp [θ]
        nlinarith only [hroot,hdu]
      have hr' := abs_le.mp hr
      have hEq := spectral_arctan_inj_unit φ hφ (s θ/c θ) (k*z (k^2))
        hr'.1 hr'.2 (by linarith) (by linarith) (heq.trans hθφ.symm)
      have hz : (s θ/c θ)/k=z (k^2) := by
        rw [hEq,mul_comm, mul_div_cancel_right₀ _ hk.ne']
      rw [hfactor (by linarith),hz,hbranch,mul_zero]
    rcases hroot with h|h
    · exact conclude z₁ ha₁.2 h ((hpoly _).mpr (Or.inl rfl))
    · exact conclude z₂ ha₂.2 h ((hpoly _).mpr (Or.inr rfl))

end CampaignII
#print axioms CampaignII.spectral_arctan_inj_unit
#print axioms CampaignII.spectral_characteristic_phase_iff
