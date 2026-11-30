import CampaignII.SpectralRealCompleteness
import CampaignII.SpectralEnergyStability

/-! First boundary of a positive prefix on a real interval. Uses
nested intervals and the certified Cauchy completeness of the reals. -/
namespace CampaignII
noncomputable section

def spectralPrefixBisect (P : ℝ → Prop) (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a,b)
  | n+1 => by
      classical
      let p := spectralPrefixBisect P a b n
      let m := (p.1+p.2)/2
      exact if P m then (m,p.2) else (p.1,m)

private theorem spectral_prefix_bisect_step (P : ℝ → Prop) (a b : ℝ) (n : ℕ)
    (h : (spectralPrefixBisect P a b n).1 ≤ (spectralPrefixBisect P a b n).2) :
    (spectralPrefixBisect P a b n).1 ≤ (spectralPrefixBisect P a b (n+1)).1 ∧
    (spectralPrefixBisect P a b (n+1)).1 ≤ (spectralPrefixBisect P a b (n+1)).2 ∧
    (spectralPrefixBisect P a b (n+1)).2 ≤ (spectralPrefixBisect P a b n).2 ∧
    (spectralPrefixBisect P a b (n+1)).2-(spectralPrefixBisect P a b (n+1)).1 =
      ((spectralPrefixBisect P a b n).2-(spectralPrefixBisect P a b n).1)/2 := by
  classical
  rw [spectralPrefixBisect]
  split <;> dsimp <;> constructor <;> first | linarith | (constructor <;> first | linarith | (constructor <;> linarith))

private theorem spectral_prefix_bisect_inv (P : ℝ → Prop) (a b : ℝ)
    (hab : a ≤ b) (ha : P a) (hb : ¬ P b) (n : ℕ) :
    a ≤ (spectralPrefixBisect P a b n).1 ∧
    (spectralPrefixBisect P a b n).1 ≤ (spectralPrefixBisect P a b n).2 ∧
    (spectralPrefixBisect P a b n).2 ≤ b ∧
    P (spectralPrefixBisect P a b n).1 ∧
    ¬ P (spectralPrefixBisect P a b n).2 ∧
    (spectralPrefixBisect P a b n).2-(spectralPrefixBisect P a b n).1 = (b-a)/2^n := by
  classical
  induction n with
  | zero => simp [spectralPrefixBisect,hab,ha,hb]
  | succ n ih =>
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := ih
    obtain ⟨h7,h8,h9,h10⟩ := spectral_prefix_bisect_step P a b n h2
    refine ⟨h1.trans h7,h8,h9.trans h3,?_,?_,?_⟩
    · rw [spectralPrefixBisect]
      split
      · assumption
      · exact h4
    · rw [spectralPrefixBisect]
      split
      · exact h5
      · assumption
    · rw [h10,h6,pow_succ]
      ring

private theorem spectral_prefix_bisect_nested (P : ℝ → Prop) (a b : ℝ)
    (hab : a ≤ b) (ha : P a) (hb : ¬ P b) (n m : ℕ)
    (hnm : n ≤ m) :
    (spectralPrefixBisect P a b n).1 ≤ (spectralPrefixBisect P a b m).1 ∧
    (spectralPrefixBisect P a b m).2 ≤ (spectralPrefixBisect P a b n).2 := by
  induction m, hnm using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ m hm ih =>
    have h := spectral_prefix_bisect_step P a b m
      (spectral_prefix_bisect_inv P a b hab ha hb m).2.1
    exact ⟨ih.1.trans h.1,h.2.2.1.trans ih.2⟩

/-- A Lipschitz real function positive at the left endpoint, with at
least one nonpositive value, has a first zero. All previous values
are strictly positive, not merely nonnegative. -/
theorem spectral_first_zero (f : ℝ → ℝ) (a b K : ℝ)
    (hab : a ≤ b) (hK : 0 ≤ K)
    (hlip : ∀ x y, a ≤ x → x ≤ b → a ≤ y → y ≤ b →
      |f y-f x| ≤ K*|y-x|)
    (ha : 0 < f a)
    (hbad : ∃ x, a ≤ x ∧ x ≤ b ∧ f x ≤ 0) :
    ∃ t, a < t ∧ t ≤ b ∧ f t=0 ∧
      ∀ x, a ≤ x → x < t → 0 < f x := by
  classical
  let P : ℝ → Prop := fun t => ∀ x, a ≤ x → x ≤ t → 0 < f x
  have hPa : P a := by intro x hx hy; rwa [le_antisymm hy hx]
  have hPb : ¬ P b := by
    rintro h
    obtain ⟨x,hx,hy,hf⟩ := hbad
    exact (not_lt_of_ge hf) (h x hx hy)
  let L : ℕ → ℝ := fun n => (spectralPrefixBisect P a b n).1
  let R : ℕ → ℝ := fun n => (spectralPrefixBisect P a b n).2
  have hB (n : ℕ) : a ≤ L n ∧ L n ≤ R n ∧ R n ≤ b ∧ P (L n) ∧ ¬ P (R n) :=
    let h := spectral_prefix_bisect_inv P a b hab hPa hPb n
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
  have hnest (n m : ℕ) (h : n ≤ m) : L n ≤ L m ∧ R m ≤ R n :=
    spectral_prefix_bisect_nested P a b hab hPa hPb n m h
  have hpow' : ∀ n : ℕ, (n:ℝ)+1 ≤ (2:ℝ)^n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ,pow_succ]
      have hn0 : 0 ≤ (n:ℝ) := by positivity
      linarith
  have hsmall (eps : ℝ) (he : 0 < eps) : ∃ N : ℕ, ∀ n ≥ N, R n-L n < eps := by
    obtain ⟨N,hN⟩ := spectral_reciprocal_eventually (eps/(b-a+1))
      (div_pos he (by linarith))
    refine ⟨N,fun n hn => ?_⟩
    have hpow := hpow' n
    have hw : R n-L n=(b-a)/(2:ℝ)^n :=
      (spectral_prefix_bisect_inv P a b hab hPa hPb n).2.2.2.2.2
    rw [hw]
    have hrec := (lt_div_iff₀ (show 0 < b-a+1 by linarith)).mp (hN n hn)
    calc
      _ ≤ (b-a)/((n:ℝ)+1) :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (by positivity) hpow
      _ = (b-a)*(1/((n:ℝ)+1)) := by ring
      _ < eps := by
        have h0 : 0 ≤ 1/((n:ℝ)+1) := by positivity
        nlinarith only [hrec,h0]
  have hC : ∀ eps > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, |L n-L m|<eps := by
    intro eps he
    obtain ⟨N,hN⟩ := hsmall eps he
    refine ⟨N,fun n hn m hm => ?_⟩
    have h1 := hnest N n hn
    have h2 := hnest N m hm
    have h3 := (hB n).2.1
    have h4 := (hB m).2.1
    exact abs_lt.mpr ⟨by linarith [hN N le_rfl],by linarith [hN N le_rfl]⟩
  obtain ⟨t,ht⟩ := spectral_real_cauchy_limit L hC
  have htB (n : ℕ) : L n ≤ t ∧ t ≤ R n := by
    constructor
    · by_cases h : L n ≤ t
      · exact h
      exfalso
      have hlt := lt_of_not_ge h
      obtain ⟨N,hN⟩ := ht (L n-t) (by linarith)
      have hn := (hnest n (max n N) (le_max_left _ _)).1
      have hnear := (abs_lt.mp (hN (max n N) (le_max_right n N))).2
      linarith
    · by_cases h : t ≤ R n
      · exact h
      exfalso
      have hlt := lt_of_not_ge h
      obtain ⟨N,hN⟩ := ht (t-R n) (by linarith)
      have hn := (hnest n (max n N) (le_max_left _ _)).2
      have hh := (hB (max n N)).2.1
      have hnear := (abs_lt.mp (hN (max n N) (le_max_right n N))).1
      linarith
  have hta : a ≤ t := (hB 0).1.trans (htB 0).1
  have htb : t ≤ b := (htB 0).2.trans (hB 0).2.2.1
  have hpos (x : ℝ) (hx : a ≤ x) (hxt : x < t) : 0 < f x := by
    obtain ⟨N,hN⟩ := hsmall (t-x) (by linarith)
    have h := htB N
    exact (hB N).2.2.2.1 x hx (by linarith [hN N le_rfl])
  have hzero : f t=0 := by
    by_cases heq : f t=0
    · exact heq
    exfalso
    have hne := heq
    have hp : 0 < |f t| := abs_pos.mpr hne
    obtain ⟨N,hN⟩ := hsmall (|f t|/(K+1)) (div_pos hp (by linarith))
    have hh := hB N
    have htN := htB N
    have hLpos : 0 < f (L N) := hh.2.2.2.1 _ hh.1 le_rfl
    have hRbad : ∃ z, a ≤ z ∧ z ≤ R N ∧ f z ≤ 0 := by
      by_cases hn : ∃ z, a ≤ z ∧ z ≤ R N ∧ f z ≤ 0
      · exact hn
      exfalso
      apply hh.2.2.2.2
      intro z hz hz'
      exact lt_of_not_ge (fun hf => hn ⟨z,hz,hz',hf⟩)
    obtain ⟨z,hza,hzr,hzbad⟩ := hRbad
    have hzl : L N < z := lt_of_not_ge (fun hz =>
      (not_lt_of_ge hzbad) (hh.2.2.2.1 z hza hz))
    have hdist (y : ℝ) (hy : L N ≤ y) (hy' : y ≤ R N) :
        |y-t| ≤ R N-L N := abs_le.mpr ⟨by linarith,by linarith⟩
    have hmul : K*(R N-L N) < |f t| := by
      have h := (lt_div_iff₀ (show 0 < K+1 by linarith)).mp (hN N le_rfl)
      nlinarith [sub_nonneg.mpr hh.2.1]
    have h1 := (hlip t (L N) hta htb hh.1 (hh.2.1.trans hh.2.2.1)).trans
      (mul_le_mul_of_nonneg_left (hdist _ le_rfl hh.2.1) hK)
    have h2 := (hlip t z hta htb hza (hzr.trans hh.2.2.1)).trans
      (mul_le_mul_of_nonneg_left (hdist _ hzl.le hzr) hK)
    rcases lt_or_gt_of_ne hne with hneg|hpos'
    · rw [abs_of_neg hneg] at hmul
      linarith [(abs_le.mp h1).2]
    · rw [abs_of_pos hpos'] at hmul
      linarith [(abs_le.mp h2).1]
  have hat : a < t := lt_of_le_of_ne hta (by
    intro h
    rw [← h] at hzero
    linarith)
  exact ⟨t,hat,htb,hzero,hpos⟩

end
end CampaignII
#print axioms CampaignII.spectral_first_zero
