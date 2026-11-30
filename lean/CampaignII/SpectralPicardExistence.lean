import CampaignII.SpectralPicardStep
import CampaignII.SpectralStateExtension

/-! Actual existence for arbitrary continuous linear two-component
real ODEs. The local Picard iteration uses exact primitives of functions,
and its limit is taken in the genuine real Cauchy completion. The
checked local-to-global gluing theorem then removes the length bound. -/
namespace CampaignII

noncomputable def spectralPicardIterate {a b M : ℝ}
    (Q : SpectralLinearData a b M) (hab : a ≤ b) (s t : ℝ) :
    ℕ → SpectralContinuousPair a b
  | 0 => SpectralContinuousPair.const a b s t
  | n+1 => Q.step hab s t (spectralPicardIterate Q hab s t n)

theorem spectral_picard_fixed_point {a b M : ℝ}
    (Q : SpectralLinearData a b M) (hab : a ≤ b) (hM : 0 ≤ M)
    (hlen : M*(b-a) ≤ 1/2) (s t : ℝ) :
    ∃ U : SpectralContinuousPair a b, ∀ x, a ≤ x → x ≤ b →
      (Q.step hab s t U).value x=U.value x ∧
      (Q.step hab s t U).slope x=U.slope x := by
  let S := spectralPicardIterate Q hab s t
  have hstep (n : ℕ) : S (n+1)=Q.step hab s t (S n) := rfl
  obtain ⟨K,hK,hinit⟩ := spectral_pair_distance_exists hab (S 1) (S 0)
  have h2K : 0 ≤ 2*K := by positivity
  have hbounded (n : ℕ) : SpectralPairDistance (S n) (S 0) (2*K) := by
    induction n with
    | zero =>
      exact spectral_pair_distance_mono _ _ _ _ (spectral_pair_distance_refl _) h2K
    | succ n ih =>
      have h := spectral_picard_contraction Q hab hM hlen s t (2*K) h2K
        (S n) (S 0) ih
      rw [← hstep n, ← hstep 0] at h
      have h' := spectral_pair_distance_triangle _ _ _ _ _ h hinit
      exact spectral_pair_distance_mono _ _ _ _ h' (by linarith)
  have hshift (n k : ℕ) :
      SpectralPairDistance (S (n+k)) (S n) (2*K*(1/2:ℝ)^n) := by
    induction n with
    | zero => simpa only [Nat.zero_add,pow_zero,mul_one] using hbounded k
    | succ n ih =>
      have hnon : 0 ≤ 2*K*(1/2:ℝ)^n := by positivity
      have h := spectral_picard_contraction Q hab hM hlen s t _ hnon
        (S (n+k)) (S n) ih
      rw [← hstep (n+k),← hstep n] at h
      have heq : (n+1)+k=(n+k)+1 := by omega
      rw [heq]
      exact spectral_pair_distance_mono _ _ _ _ h
        (by rw [pow_succ]; ring_nf; rfl)
  have hCauchy : ∀ eps > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      ∀ x, a ≤ x → x ≤ b →
      |(S n).value x-(S m).value x| < eps ∧
      |(S n).slope x-(S m).slope x| < eps := by
    intro eps he
    obtain ⟨N,hN⟩ := spectral_half_power_eventually eps (2*K) he h2K
    refine ⟨N,?_⟩
    intro n hn m hm x hx hy
    by_cases hnm : n≤m
    · have hh := hshift n (m-n)
      rw [Nat.add_sub_of_le hnm] at hh
      have hh' := hh x hx hy
      rw [abs_sub_comm ((S n).value x),abs_sub_comm ((S n).slope x)]
      exact ⟨hh'.1.trans_lt (hN n hn),hh'.2.trans_lt (hN n hn)⟩
    · have hmn : m≤n := le_of_not_ge hnm
      have hh := hshift m (n-m)
      rw [Nat.add_sub_of_le hmn] at hh
      exact ⟨(hh x hx hy).1.trans_lt (hN m hm),(hh x hx hy).2.trans_lt (hN m hm)⟩
  obtain ⟨u,huc,hu⟩ := spectral_uniform_cauchy_limit (fun n => (S n).value) a b
    (fun n => (S n).uc_value) (fun eps he => by
      obtain ⟨N,hN⟩ := hCauchy eps he
      exact ⟨N,fun n hn m hm x hx hy => (hN n hn m hm x hx hy).1⟩)
  obtain ⟨p,hpc,hp⟩ := spectral_uniform_cauchy_limit (fun n => (S n).slope) a b
    (fun n => (S n).uc_slope) (fun eps he => by
      obtain ⟨N,hN⟩ := hCauchy eps he
      exact ⟨N,fun n hn m hm x hx hy => (hN n hn m hm x hx hy).2⟩)
  let U : SpectralContinuousPair a b := ⟨u,p,huc,hpc⟩
  have hclose : ∀ eps > 0, ∃ N : ℕ, ∀ n ≥ N, SpectralPairDistance (S n) U eps := by
    intro eps he
    obtain ⟨N,hN⟩ := hu eps he
    obtain ⟨P,hP⟩ := hp eps he
    refine ⟨max N P,?_⟩
    intro n hn x hx hy
    exact ⟨(hN n ((le_max_left _ _).trans hn) x hx hy).le,
      (hP n ((le_max_right _ _).trans hn) x hx hy).le⟩
  have hall : ∀ eps > 0, SpectralPairDistance (Q.step hab s t U) U eps := by
    intro eps he
    obtain ⟨N,hN⟩ := hclose (eps/2) (by positivity)
    have h := spectral_picard_contraction Q hab hM hlen s t (eps/2)
      (by positivity) U (S N) (spectral_pair_distance_symm _ _ _ (hN N le_rfl))
    rw [← hstep N] at h
    have ht := spectral_pair_distance_triangle _ _ _ _ _ h (hN (N+1) (Nat.le_succ N))
    exact spectral_pair_distance_mono _ _ _ _ ht (by linarith)
  refine ⟨U,?_⟩
  intro x hx hy
  have hzero (z : ℝ) (hz : ∀ eps > 0, |z| ≤ eps) : z=0 := by
    by_contra hn
    have hpos := abs_pos.mpr hn
    have h := hz (|z|/2) (by positivity)
    linarith
  exact ⟨sub_eq_zero.mp (hzero _ (fun eps he => (hall eps he x hx hy).1)),
    sub_eq_zero.mp (hzero _ (fun eps he => (hall eps he x hx hy).2))⟩

/-- Unconditional local existence for the actual continuous system
u'=Au+Bp, p'=Cu+Dp. The only size restriction is on the interval
length and coefficient row-sum bound, not on the initial data. -/
theorem spectral_linear_short_exists (A B C D : ℝ → ℝ)
    (a b M s t : ℝ) (hab : a ≤ b) (hM : 0 ≤ M)
    (hlen : M*(b-a) ≤ 1/2)
    (hA : SpectralUniformContinuousOn A a b)
    (hB : SpectralUniformContinuousOn B a b)
    (hC : SpectralUniformContinuousOn C a b)
    (hD : SpectralUniformContinuousOn D a b)
    (hrow : ∀ x, a ≤ x → x ≤ b → |A x|+|B x| ≤ M ∧ |C x|+|D x| ≤ M) :
    ∃ u p : ℝ → ℝ, u a=s ∧ p a=t ∧
      SpectralUniformIncrement u (fun x => A x*u x+B x*p x) a b ∧
      SpectralUniformIncrement p (fun x => C x*u x+D x*p x) a b := by
  let Q : SpectralLinearData a b M := ⟨A,B,C,D,hA,hB,hC,hD,hrow⟩
  obtain ⟨U,hU⟩ := spectral_picard_fixed_point Q hab hM hlen s t
  have hi := spectral_picard_step_initial Q hab s t U
  have he := spectral_picard_step_equations Q hab s t U
  refine ⟨U.value,U.slope,(hU a le_rfl hab).1.symm.trans hi.1,
    (hU a le_rfl hab).2.symm.trans hi.2,?_,?_⟩
  · exact spectral_increment_congr_both _ _ _ _ a b he.1
      (fun x hx hy => (hU x hx hy).1) (fun _ _ _ => rfl)
  · exact spectral_increment_congr_both _ _ _ _ a b he.2
      (fun x hx hy => (hU x hx hy).2) (fun _ _ _ => rfl)

/-- Actual existence over any finite interval for continuous bounded
linear coefficients. No local existence or convergence hypothesis
remains. -/
theorem spectral_linear_global_exists (A B C D : ℝ → ℝ)
    (a b M s t : ℝ) (hab : a ≤ b) (hM : 0 ≤ M)
    (hA : SpectralUniformContinuousOn A a b)
    (hB : SpectralUniformContinuousOn B a b)
    (hC : SpectralUniformContinuousOn C a b)
    (hD : SpectralUniformContinuousOn D a b)
    (hrow : ∀ x, a ≤ x → x ≤ b → |A x|+|B x| ≤ M ∧ |C x|+|D x| ≤ M) :
    ∃ u p : ℝ → ℝ, u a=s ∧ p a=t ∧
      SpectralUniformIncrement u (fun x => A x*u x+B x*p x) a b ∧
      SpectralUniformIncrement p (fun x => C x*u x+D x*p x) a b :=
  spectral_linear_global_of_short A B C D a b M s t hab hM hA hB hC hD hrow
    (fun c d U P hc hl ha hb hc' hd hr =>
      spectral_linear_short_exists A B C D c d M U P hc hM hl ha hb hc' hd hr)

end CampaignII
#print axioms CampaignII.spectral_picard_fixed_point
#print axioms CampaignII.spectral_linear_short_exists
#print axioms CampaignII.spectral_linear_global_exists
