import CampaignII.SpectralTailRiemann

/-! Completeness of real Cauchy sequences using the cached rational
Cauchy construction, with no additional topology imports. -/
namespace CampaignII
open Finset
open scoped BigOperators
noncomputable section

/-- Rational approximation at an arbitrary positive rational tolerance. -/
theorem spectral_rat_approx (x : ℝ) (e : ℚ) (he : 0 < e) :
    ∃ r : ℚ, |(r : ℝ)-x| ≤ (e : ℝ) := by
  induction x using Real.ind_mk with
  | h f =>
    obtain ⟨i, hi⟩ := f.cauchy he
    refine ⟨f i, ?_⟩
    rw [abs_sub_comm]
    apply Real.mk_near_of_forall_near
    refine ⟨i, fun j hj => ?_⟩
    have h := hi j hj
    change |f j-f i| < e at h
    exact_mod_cast h.le

/-- Reciprocal tolerances tend to zero by the already proved real
Archimedean bound; no additional topology imports are needed. -/
theorem spectral_reciprocal_eventually (e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, ∀ n ≥ N, 1/((n:ℝ)+1) < e := by
  obtain ⟨N,hN⟩ := spectral_real_nat_upper (1/e)
  refine ⟨N, fun n hn => ?_⟩
  have hcast : (N:ℝ) ≤ n := Nat.cast_le.mpr hn
  have h := (div_lt_iff₀ he).mp hN
  have hm := mul_le_mul_of_nonneg_right hcast he.le
  apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
  nlinarith only [h,hm,he]

/-- Completeness of real Cauchy sequences, recovered from their rational
approximants in Real.Basic, rather than assumed as an extra premise. -/
theorem spectral_real_cauchy_limit (s : ℕ → ℝ)
    (hs : ∀ e > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, |s n-s m| < e) :
    ∃ x : ℝ, ∀ e > 0, ∃ N : ℕ, ∀ n ≥ N, |s n-x| < e := by
  classical
  have ha (n : ℕ) : ∃ r : ℚ, |(r:ℝ)-s n| ≤ 1/((n:ℝ)+1) := by
    obtain ⟨r,hr⟩ := spectral_rat_approx (s n) (1/((n:ℚ)+1)) (by positivity)
    exact ⟨r,by simpa using hr⟩
  choose r hr using ha
  have hnear (e : ℝ) (he : 0 < e) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, |(r n:ℝ)-s m| < e := by
    obtain ⟨N,hN⟩ := hs (e/2) (by positivity)
    obtain ⟨M,hM⟩ := spectral_reciprocal_eventually (e/2) (by positivity)
    refine ⟨max N M, fun n hn m hm => ?_⟩
    have h1 := (hr n).trans_lt (hM n ((le_max_right N M).trans hn))
    have h2 := hN n ((le_max_left N M).trans hn) m ((le_max_left N M).trans hm)
    calc
      |(r n:ℝ)-s m| = |((r n:ℝ)-s n)+(s n-s m)| := by congr 1; ring
      _ ≤ |(r n:ℝ)-s n|+|s n-s m| := abs_add _ _
      _ < e := by linarith
  have hc : IsCauSeq abs r := by
    intro e he
    have he' : 0 < (e:ℝ) := Rat.cast_pos.mpr he
    obtain ⟨N,hN⟩ := hnear ((e:ℝ)/2) (by positivity)
    refine ⟨N,fun j hj => ?_⟩
    have h1 := hN j hj N le_rfl
    have h2 := hN N le_rfl N le_rfl
    have hlt : |(r j:ℝ)-(r N:ℝ)| < (e:ℝ) := calc
      _ = |((r j:ℝ)-s N)+(s N-(r N:ℝ))| := by congr 1; ring
      _ ≤ |(r j:ℝ)-s N|+|s N-(r N:ℝ)| := abs_add _ _
      _ < _ := by rw [abs_sub_comm (s N)]; linarith
    exact_mod_cast hlt
  let R : CauSeq ℚ abs := ⟨r,hc⟩
  refine ⟨Real.mk R,fun e he => ?_⟩
  obtain ⟨N,hN⟩ := hnear (e/2) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  rw [abs_sub_comm]
  have hb : |Real.mk R-s n| ≤ e/2 :=
    Real.mk_near_of_forall_near ⟨N,fun j hj => (hN j hj n hn).le⟩
  linarith

end
end CampaignII

#print axioms CampaignII.spectral_rat_approx
#print axioms CampaignII.spectral_reciprocal_eventually
#print axioms CampaignII.spectral_real_cauchy_limit
