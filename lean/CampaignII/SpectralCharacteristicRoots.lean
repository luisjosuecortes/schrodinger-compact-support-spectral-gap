import CampaignII.SpectralCharacteristicPhase

/-! Exact two-root synthesis for the positive transfer band. All constants
are chosen once, independently of the free-tail length. -/
namespace CampaignII
set_option maxHeartbeats 1500000

theorem spectral_characteristic_two_roots
    (A B C D : ℝ → ℝ) (e0 H c J : ℝ)
    (he0 : 0<e0) (hH : 0<H) (hc : 0<c) (hJ : 0≤J)
    (hpos : ∀ E, 0≤E → E≤e0 → 0<B E ∧ c≤C E ∧ C E≤H ∧ 0<A E+D E)
    (hbd : ∀ E, 0≤E → E≤e0 → |A E|≤H ∧ |D E|≤H)
    (hdet : ∀ E, 0≤E → E≤e0 → A E*D E-B E*C E=1)
    (hlip : ∀ E F, 0≤E → E≤F → F≤e0 →
      |A F-A E|≤J*(F-E) ∧ |C F-C E|≤J*(F-E) ∧ |D F-D E|≤J*(F-E)) :
    ∃ cOsc sOsc : ℝ → ℝ, ∃ β d0 K R1 R2 : ℝ,
      cOsc 0=1 ∧ sOsc 0=0 ∧
      SpectralUniformIncrement cOsc (fun x => -sOsc x) 0 8 ∧
      SpectralUniformIncrement sOsc cOsc 0 8 ∧
      2≤β ∧ β≤6 ∧ sOsc β=0 ∧ (∀ x, 0<x → x<β → 0<sOsc x) ∧
      0<d0 ∧ 0<K ∧ 0≤R1 ∧ 0≤R2 ∧
      K=2*β^2*spectralDiscriminantRoot (A 0) (D 0)/C 0 ∧
      ∀ d, d0≤d → ∃ k₁ k₂ : ℝ, 0<k₁ ∧ k₁<k₂ ∧ k₂<β/d ∧
        (∀ k, 0<k → k≤β/d →
          (spectralCharacteristic A B C D cOsc sOsc d k=0 ↔ k=k₁ ∨ k=k₂)) ∧
        |d^3*(k₂^2-k₁^2)-K|≤R1/d+R2/d^2 := by
  obtain ⟨co,si,hco0,hsi0,hco,hsi⟩ := spectral_oscillator_exists
  obtain ⟨α,β,ha1,ha3,hb1,hb3,hb6,hcoα,hsiα,hsiβ,hcoβ,hcp,hcn,hsp⟩ :=
    spectral_oscillator_first_half co si hco hsi hco0 hsi0
  obtain ⟨φ,hφ0,hφ⟩ := spectral_arctan_on_unit_exists
  obtain ⟨z₁,z₂,hpoints,hLips⟩ := spectral_impedance_family A B C D e0 H c J
    hH hc hJ hpos hbd hdet hlip
  let Z := 2*H/c
  let Lz := (1+H+Z)*J/c
  let δ := 2/H
  have hZ : 0<Z := by dsimp [Z]; positivity
  have hLz : 0≤Lz := by dsimp [Lz]; positivity
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hβ2 : 2≤β := by linarith
  have hβ : 0<β := by linarith
  let d0 := 1+β+β^2/e0+8*Z*β+2*(Z+2*Lz)
  let K := 2*β^2*(z₂ 0-z₁ 0)
  let R1 := 6*Z^2*β^2
  let R2 := 4*(Lz+Z^3)*β^4
  have hd0 : 0<d0 := by dsimp [d0]; positivity
  have hpoint0 := hpoints 0 le_rfl he0.le
  have hK : 0<K := by
    dsimp [K]
    exact mul_pos (by positivity) (sub_pos.mpr hpoint0.2.1)
  obtain ⟨hB0,hC0,hCH0,hT0⟩ := hpos 0 le_rfl he0.le
  have hCp : 0<C 0 := hc.trans_le hC0
  obtain ⟨horder,hnegative,hsep,hpoly⟩ :=
    spectral_impedance_roots (A 0) (B 0) (C 0) (D 0) hCp hB0 hT0
      (hdet 0 le_rfl he0.le)
  have hzl : z₁ 0=spectralImpedanceLow (A 0) (C 0) (D 0) ∨
      z₁ 0=spectralImpedanceHigh (A 0) (C 0) (D 0) :=
    (hpoly _).mp ((hpoint0.2.2.2.2 _).mpr (Or.inl rfl))
  have hzh : z₂ 0=spectralImpedanceLow (A 0) (C 0) (D 0) ∨
      z₂ 0=spectralImpedanceHigh (A 0) (C 0) (D 0) :=
    (hpoly _).mp ((hpoint0.2.2.2.2 _).mpr (Or.inr rfl))
  have hzsep : C 0*(z₂ 0-z₁ 0)=spectralDiscriminantRoot (A 0) (D 0) := by
    rcases hzl with hl|hl <;> rcases hzh with hh|hh
    · have h := hpoint0.2.1; rw [hl,hh] at h; exact False.elim (lt_irrefl _ h)
    · rwa [hl,hh]
    · have h := hpoint0.2.1; rw [hl,hh] at h; exact False.elim (not_lt_of_ge horder.le h)
    · have h := hpoint0.2.1; rw [hl,hh] at h; exact False.elim (lt_irrefl _ h)
  have hKeq : K=2*β^2*spectralDiscriminantRoot (A 0) (D 0)/C 0 := by
    apply (eq_div_iff hCp.ne').mpr
    dsimp [K]
    calc
      _ = 2*β^2*(C 0*(z₂ 0-z₁ 0)) := by ring
      _ = _ := by rw [hzsep]
  refine ⟨co,si,β,d0,K,R1,R2,hco0,hsi0,hco,hsi,hβ2,hb6,hsiβ,hsp,hd0,hK,
    by dsimp [R1]; positivity,by dsimp [R2]; positivity,hKeq,?_⟩
  intro d hd
  have hdpos : 0<d := hd0.trans_le hd
  have hdβ : β≤d := by
    dsimp [d0] at hd
    linarith [show 0≤β^2/e0 by positivity,show 0≤8*Z*β by positivity,
      show 0≤2*(Z+2*Lz) by positivity]
  have hd1 : 1≤d := by linarith
  have hdE : β^2/e0≤d := by
    dsimp [d0] at hd
    linarith [show 0≤8*Z*β by positivity,show 0≤2*(Z+2*Lz) by positivity]
  have hdZ : 8*Z*β≤d := by
    dsimp [d0] at hd
    linarith [show 0≤β^2/e0 by positivity,show 0≤2*(Z+2*Lz) by positivity]
  have hdL : 2*(Z+2*Lz)<d := by
    dsimp [d0] at hd
    linarith [show 0≤β^2/e0 by positivity,show 0≤8*Z*β by positivity]
  let u := β/d
  have hu : 0<u := div_pos hβ hdpos
  have hu1 : u≤1 := (div_le_iff₀ hdpos).mpr (by simpa using hdβ)
  have hdu : d*u=β := by dsimp [u]; rw [mul_comm,div_mul_cancel₀ _ hdpos.ne']
  have hu2 : u^2≤1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (show 0≤1+u by linarith)]
  have huE : u^2≤e0 := by
    have hE := (div_le_iff₀ he0).mp hdE
    have hE' := mul_le_mul_of_nonneg_left hd1 (mul_nonneg he0.le hdpos.le)
    have hmul : β^2≤e0*d^2 := by nlinarith only [hE,hE']
    dsimp [u]
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hdpos)).mpr
    exact hmul
  have hscale8 : Z*u≤1/8 := by
    dsimp [u]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hdpos).mpr
    linarith
  have hscale : Z*u≤1 := hscale8.trans (by norm_num)
  have hlarge : 2*(Z+2*Lz*u^2)<d := by
    have hh := mul_le_mul_of_nonneg_left hu2 (show 0≤2*Lz by positivity)
    nlinarith only [hh,hdL]
  have hz₁ : SpectralImpedanceBound z₁ u Z Lz := by
    constructor
    · intro E hE he
      have hp := hpoints E hE (he.trans huE)
      exact ⟨hp.1,hp.2.1.trans hp.2.2.1⟩
    · intro E F hE hEF hF
      exact (hLips E F hE hEF (hF.trans huE)).1
  have hz₂ : SpectralImpedanceBound z₂ u Z Lz := by
    constructor
    · intro E hE he
      have hp := hpoints E hE (he.trans huE)
      exact ⟨hp.1.trans hp.2.1.le,hp.2.2.1⟩
    · intro E F hE hEF hF
      exact (hLips E F hE hEF (hF.trans huE)).2
  have hgap : ∀ E, 0≤E → E≤u^2 → δ≤z₂ E-z₁ E := by
    intro E hE he
    exact (hpoints E hE (he.trans huE)).2.2.2.1
  obtain ⟨k₁,k₂,h1l,h12,h2u,hr₁,hr₂,hroots,hgaplo,hgaphi⟩ :=
    spectral_quantization_two_roots φ z₁ z₂ d u Z Lz δ hu hZ.le hLz hδ
      hscale hlarge hφ0 hφ hz₁ hz₂ hgap
  have hk1 : 0<k₁ := by linarith
  have hk2 : 0<k₂ := hk1.trans h12
  have h1u : k₁≤u := (h12.trans h2u).le
  refine ⟨k₁,k₂,hk1,h12,h2u,?_,?_⟩
  · intro k hk hku
    have hku' : k≤u := hku
    have hkE : k^2≤e0 := by
      have hh : k^2≤u^2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hku') (show 0≤u+k by linarith)]
      exact hh.trans huE
    obtain ⟨hBk,hCk,_,hTk⟩ := hpos (k^2) (sq_nonneg _) hkE
    have hpolyk := (hpoints (k^2) (sq_nonneg _) hkE).2.2.2.2
    exact (spectral_characteristic_phase_iff A B C D co si φ z₁ z₂ α β d u Z Lz k
      hdpos hk hku' hdu ha1 hb1 hb6 hZ.le hscale8 hco hsi hco0 hsi0
      hcoα hsiα hcoβ hsiβ hcp hcn hsp hφ0 hφ hz₁ hz₂ hBk
      (hc.trans_le hCk) hTk hpolyk).trans (hroots k hk.le hku')
  · exact spectral_quantization_gap_fixed_phase φ z₁ z₂ d β Z Lz k₁ k₂
      hdpos hβ hZ.le hLz hscale hφ0 hφ hz₁ hz₂ hk1.le h1u hk2.le h2u.le hr₁ hr₂

end CampaignII
#print axioms CampaignII.spectral_characteristic_two_roots
