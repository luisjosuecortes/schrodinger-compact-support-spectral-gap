import CampaignII.SpectralPrimitiveExistence
import CampaignII.SpectralWronskianPoincare

/-! Actual real root existence and a normalized arctangent primitive,
using the cached real Cauchy completion and tagged Riemann FTC. -/
namespace CampaignII
noncomputable section

def spectralBisect (f : ℝ → ℝ) (l r : ℝ) : ℕ → ℝ × ℝ
  | 0 => (l,r)
  | n+1 =>
      let p := spectralBisect f l r n
      let m := (p.1+p.2)/2
      if f m ≤ 0 then (m,p.2) else (p.1,m)

private theorem spectral_bisect_step (f : ℝ → ℝ) (l r : ℝ) (n : ℕ)
    (h : (spectralBisect f l r n).1 ≤ (spectralBisect f l r n).2) :
    (spectralBisect f l r n).1 ≤ (spectralBisect f l r (n+1)).1 ∧
    (spectralBisect f l r (n+1)).1 ≤ (spectralBisect f l r (n+1)).2 ∧
    (spectralBisect f l r (n+1)).2 ≤ (spectralBisect f l r n).2 ∧
    (spectralBisect f l r (n+1)).2-(spectralBisect f l r (n+1)).1 =
      ((spectralBisect f l r n).2-(spectralBisect f l r n).1)/2 := by
  rw [spectralBisect]
  split <;> dsimp <;> constructor <;> first | linarith | (constructor <;> first | linarith | (constructor <;> linarith))

private theorem spectral_bisect_invariant (f : ℝ → ℝ) (l r : ℝ)
    (hlr : l ≤ r) (hl : f l ≤ 0) (hr : 0 ≤ f r) (n : ℕ) :
    l ≤ (spectralBisect f l r n).1 ∧
    (spectralBisect f l r n).1 ≤ (spectralBisect f l r n).2 ∧
    (spectralBisect f l r n).2 ≤ r ∧
    f (spectralBisect f l r n).1 ≤ 0 ∧ 0 ≤ f (spectralBisect f l r n).2 ∧
    (spectralBisect f l r n).2-(spectralBisect f l r n).1 = (r-l)/2^n := by
  induction n with
  | zero => simp [spectralBisect,hlr,hl,hr]
  | succ n ih =>
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := ih
    obtain ⟨h7,h8,h9,h10⟩ := spectral_bisect_step f l r n h2
    refine ⟨h1.trans h7,h8,h9.trans h3,?_,?_,?_⟩
    · rw [spectralBisect]
      split
      · assumption
      · exact h4
    · rw [spectralBisect]
      split
      · exact h5
      · exact (lt_of_not_ge ‹¬ f _ ≤ 0›).le
    · rw [h10,h6,pow_succ]
      ring

private theorem spectral_bisect_nested (f : ℝ → ℝ) (l r : ℝ)
    (hlr : l ≤ r) (hl : f l ≤ 0) (hr : 0 ≤ f r) (n m : ℕ)
    (hnm : n ≤ m) :
    (spectralBisect f l r n).1 ≤ (spectralBisect f l r m).1 ∧
    (spectralBisect f l r m).2 ≤ (spectralBisect f l r n).2 := by
  induction m, hnm using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ m hm ih =>
    have h := spectral_bisect_step f l r m (spectral_bisect_invariant f l r hlr hl hr m).2.1
    exact ⟨ih.1.trans h.1,h.2.2.1.trans ih.2⟩

private theorem spectral_bisect_small (f : ℝ → ℝ) (l r : ℝ)
    (hlr : l ≤ r) (hl : f l ≤ 0) (hr : 0 ≤ f r) (eps : ℝ) (he : 0 < eps) :
    ∃ N : ℕ, ∀ n ≥ N,
      (spectralBisect f l r n).2-(spectralBisect f l r n).1 < eps := by
  obtain ⟨N,hN⟩ := spectral_reciprocal_eventually (eps/(r-l+1))
    (div_pos he (by linarith))
  refine ⟨N,fun n hn => ?_⟩
  have hp : (n:ℝ)+1 ≤ (2:ℝ)^n := by
    simpa only [one_mul,show (1:ℝ)+1=2 by norm_num] using
      Real.mul_add_one_le_add_one_pow (a := (1:ℝ)) (by norm_num) n
  have hpos : 0 < (n:ℝ)+1 := by positivity
  have hpow : 0 < (2:ℝ)^n := by positivity
  have ht := hN n hn
  have hmul := (lt_div_iff₀ (show 0 < r-l+1 by linarith)).mp ht
  rw [(spectral_bisect_invariant f l r hlr hl hr n).2.2.2.2.2]
  calc
    _ ≤ (r-l)/((n:ℝ)+1) := by
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hlr) hpos hp
    _ = (r-l)*(1/((n:ℝ)+1)) := by ring
    _ < eps := by
      have h := mul_nonneg (by norm_num : 0 ≤ (1:ℝ)) (div_nonneg (by norm_num : 0 ≤ (1:ℝ)) hpos.le)
      linarith only [hmul,h]

/-- Intermediate value theorem at zero, proved by actual nested real
intervals and the certified completeness theorem. -/
theorem spectral_uniform_ivt_zero (f : ℝ → ℝ) (l r : ℝ)
    (hlr : l ≤ r) (hc : SpectralUniformContinuousOn f l r)
    (hl : f l ≤ 0) (hr : 0 ≤ f r) :
    ∃ x : ℝ, l ≤ x ∧ x ≤ r ∧ f x=0 := by
  let L := fun n => (spectralBisect f l r n).1
  let R := fun n => (spectralBisect f l r n).2
  have hB (n : ℕ) : l ≤ L n ∧ L n ≤ R n ∧ R n ≤ r ∧ f (L n) ≤ 0 ∧ 0 ≤ f (R n) :=
    let h := spectral_bisect_invariant f l r hlr hl hr n
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
  have hnest (n m : ℕ) (hnm : n≤m) : L n≤L m ∧ R m≤R n :=
    spectral_bisect_nested f l r hlr hl hr n m hnm
  have hsmall (eps : ℝ) (he : 0<eps) :
      ∃ N : ℕ, ∀ n ≥ N, R n-L n<eps :=
    spectral_bisect_small f l r hlr hl hr eps he
  have hC : ∀ eps>0, ∃ N : ℕ, ∀ n≥N, ∀ m≥N, |L n-L m|<eps := by
    intro eps he
    obtain ⟨N,hN⟩ := hsmall eps he
    refine ⟨N,fun n hn m hm => ?_⟩
    have h1 := hnest N n hn
    have h2 := hnest N m hm
    have h3 := (hB n).2.1
    have h4 := (hB m).2.1
    exact abs_lt.mpr ⟨by linarith [hN N le_rfl],by linarith [hN N le_rfl]⟩
  obtain ⟨x,hx⟩ := spectral_real_cauchy_limit L hC
  have hxB (n : ℕ) : L n≤x ∧ x≤R n := by
    constructor
    · by_contra! h
      obtain ⟨N,hN⟩ := hx (L n-x) (by linarith)
      have hn := (hnest n (max n N) (le_max_left _ _)).1
      have hnear := (abs_lt.mp (hN (max n N) (le_max_right n N))).2
      linarith
    · by_contra! h
      obtain ⟨N,hN⟩ := hx (x-R n) (by linarith)
      have hn := (hnest n (max n N) (le_max_left _ _)).2
      have hh := (hB (max n N)).2.1
      have hnear := (abs_lt.mp (hN (max n N) (le_max_right n N))).1
      linarith
  have hxl := (hB 0).1.trans (hxB 0).1
  have hxr := (hxB 0).2.trans (hB 0).2.2.1
  refine ⟨x,hxl,hxr,?_⟩
  by_contra hne
  have he : 0 < |f x| := abs_pos.mpr hne
  obtain ⟨delta,hd,hmod⟩ := hc (|f x|/2) (by positivity)
  obtain ⟨N,hN⟩ := hsmall delta hd
  have hn := hB N
  have hb := hxB N
  have hdistL : |L N-x|<delta := abs_lt.mpr
    ⟨by linarith [hN N le_rfl],by linarith⟩
  have hdistR : |R N-x|<delta := abs_lt.mpr
    ⟨by linarith,by linarith [hN N le_rfl]⟩
  have h1 := abs_lt.mp (hmod x (L N) hxl hxr hn.1 (hn.2.1.trans hn.2.2.1) hdistL)
  have h2 := abs_lt.mp (hmod x (R N) hxl hxr (hn.1.trans hn.2.1) hn.2.2.1 hdistR)
  rcases lt_or_gt_of_ne hne with hneg|hpos
  · rw [abs_of_neg hneg] at h2
    linarith [hn.2.2.2.2]
  · rw [abs_of_pos hpos] at h1
    linarith [hn.2.2.2.1]

/-- A two-sided secant bound provides the uniform continuity needed by
the IVT, without topology imports. -/
theorem spectral_secant_uniform_continuous (f : ℝ → ℝ) (l r K : ℝ)
    (hK : 0 ≤ K)
    (h : ∀ x y, l≤x → x≤y → y≤r → |f y-f x| ≤ K*(y-x)) :
    SpectralUniformContinuousOn f l r := by
  intro eps he
  refine ⟨eps/(K+1),by positivity,?_⟩
  intro x y hx hx' hy hy' hxy
  have hdist : |y-x| * (K+1) < eps := (lt_div_iff₀ (by positivity : 0<K+1)).mp hxy
  by_cases hle : x≤y
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
    linarith [h x y hx hle hy']
  · have hyx : y≤x := le_of_not_ge hle
    rw [abs_sub_comm y x,abs_of_nonneg (sub_nonneg.mpr hyx)] at hdist
    rw [abs_sub_comm (f y) (f x)]
    linarith [h y x hy hyx hx']

end
end CampaignII

#print axioms CampaignII.spectral_uniform_ivt_zero
#print axioms CampaignII.spectral_secant_uniform_continuous
