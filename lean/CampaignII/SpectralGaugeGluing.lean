import CampaignII.SpectralGaugeFundamental

/-! Restriction, free-tail conversion, and exact gluing of actual gauge
solutions. The primitive Q is shared by the two pieces. Matching physical
value and slope therefore matches the modified slope as well. -/
namespace CampaignII

def SpectralGaugeSolutionOn.restrict {Q : ℝ → ℝ} {a b E : ℝ}
    (U : SpectralGaugeSolutionOn Q a b E) (c d : ℝ)
    (hac : a ≤ c) (hdb : d ≤ b) : SpectralGaugeSolutionOn Q c d E where
  value := U.value
  slope := U.slope
  gauge := U.gauge
  equations := spectral_gauge_restrict _ _ _ _ a b c d E hac hdb U.equations
  bounded := by
    obtain ⟨B,hB,hU⟩ := U.bounded
    exact ⟨B,hB,fun x hx hy => hU x (hac.trans hx) (hy.trans hdb)⟩

/-- A constant primitive on a closed tail gives the actual free scalar
ODE p'=-E u. No derivative of Q is invoked. -/
def SpectralGaugeSolutionOn.toFree {Q : ℝ → ℝ} {a b E : ℝ}
    (U : SpectralGaugeSolutionOn Q a b E) (hab : a≤b) (c : ℝ)
    (hQ : ∀ x, a≤x → x≤b → Q x=c) :
    SpectralSolutionOn (fun _ => -E) a b where
  value := U.value
  slope := U.slope
  first := U.equations.1
  second := by
    have h := spectral_increment_linear U.gauge U.value _ U.slope a b c
      U.equations.2.1 U.equations.1
    apply spectral_increment_congr_both _ _ _ _ a b h
    · intro x hx hy
      have he := U.equations.2.2 x hx hy
      rw [hQ x hx hy] at he
      simpa using he.symm
    · intro x hx hy
      dsimp only
      rw [hQ x hx hy]
      ring
  bounded := by
    obtain ⟨B,hB,hU⟩ := U.bounded
    refine ⟨B+|E| * B,by positivity,?_⟩
    have hB' : B≤B+|E| * B := by linarith [mul_nonneg (abs_nonneg E) hB]
    intro x hx hy
    obtain ⟨hu,hp,_,_⟩ := hU x hx hy
    refine ⟨hu.trans hB',hp.trans hB',?_⟩
    change |-E*U.value x|≤B+|E| * B
    rw [abs_mul,abs_neg]
    linarith [mul_le_mul_of_nonneg_left hu (abs_nonneg E)]

/-- The inverse free-tail conversion defines z=p-c u on a tail where
Q=c. The value and physical slope are unchanged. -/
def SpectralGaugeSolutionOn.ofFree {Q : ℝ → ℝ} {a b E : ℝ}
    (U : SpectralSolutionOn (fun _ => -E) a b) (hab : a≤b) (c : ℝ)
    (hQ : ∀ x, a≤x → x≤b → Q x=c) : SpectralGaugeSolutionOn Q a b E :=
  SpectralGaugeSolutionOn.ofEquations
    (u := U.value) (p := U.slope) (z := fun x => U.slope x-c*U.value x) hab (by
      refine ⟨U.first,?_,?_⟩
      · have h := spectral_increment_linear U.slope U.value _ U.slope a b (-c)
          U.second U.first
        apply spectral_increment_congr_both _ _ _ _ a b h
        · intro x _ _
          ring
        · intro x hx hy
          dsimp only
          rw [hQ x hx hy]
          ring
      · intro x hx hy
        dsimp only
        rw [hQ x hx hy]
        ring)

/-- Physical matching forces matching of the modified slopes at
a common value of the primitive Q. -/
theorem spectral_gauge_match_modified {Q : ℝ → ℝ} {a c b E : ℝ}
    (L : SpectralGaugeSolutionOn Q a c E) (R : SpectralGaugeSolutionOn Q c b E)
    (hac : a≤c) (hcb : c≤b)
    (hv : L.value c=R.value c) (hp : L.slope c=R.slope c) :
    L.gauge c=R.gauge c := by
  have hl := L.equations.2.2 c hac le_rfl
  have hr := R.equations.2.2 c le_rfl hcb
  rw [hv,hp] at hl
  linarith

private theorem gauge_piece_right (f g : ℝ → ℝ) (c x : ℝ)
    (h : f c=g c) (hx : c≤x) :
    (if x≤c then f x else g x)=g x := by
  by_cases he : x=c
  · subst x
    simp [h]
  · simp [not_le.mpr (lt_of_le_of_ne hx (Ne.symm he))]

/-- Adjacent actual gauge solutions with the same primitive glue
under physical matching. Both increment coefficients agree at
the join; the common Q need not be differentiable there. -/
noncomputable def SpectralGaugeSolutionOn.join {Q : ℝ → ℝ} {a c b E : ℝ}
    (L : SpectralGaugeSolutionOn Q a c E) (R : SpectralGaugeSolutionOn Q c b E)
    (hac : a≤c) (hcb : c≤b)
    (hv : L.value c=R.value c) (hp : L.slope c=R.slope c) :
    SpectralGaugeSolutionOn Q a b E :=
  SpectralGaugeSolutionOn.ofEquations (hac.trans hcb)
    (u := fun x => if x≤c then L.value x else R.value x)
    (p := fun x => if x≤c then L.slope x else R.slope x)
    (z := fun x => if x≤c then L.gauge x else R.gauge x) (by
      have hz := spectral_gauge_match_modified L R hac hcb hv hp
      refine ⟨?_,?_,?_⟩
      · apply spectral_increment_join _ _ a c b hac hcb
        · apply spectral_increment_congr_both _ _ _ _ a c L.equations.1
          · intro x hx hy
            simp [hy]
          · intro x hx hy
            simp [hy]
        · apply spectral_increment_congr_both _ _ _ _ c b R.equations.1
          · intro x hx hy
            exact (gauge_piece_right _ _ c x hv hx).symm
          · intro x hx hy
            exact (gauge_piece_right _ _ c x hp hx).symm
      · apply spectral_increment_join _ _ a c b hac hcb
        · apply spectral_increment_congr_both _ _ _ _ a c L.equations.2.1
          · intro x hx hy
            simp [hy]
          · intro x hx hy
            simp [hy]
        · apply spectral_increment_congr_both _ _ _ _ c b R.equations.2.1
          · intro x hx hy
            exact (gauge_piece_right _ _ c x hz hx).symm
          · intro x hx hy
            dsimp only
            rw [gauge_piece_right _ _ c x hp hx,gauge_piece_right _ _ c x hv hx]
      · intro x hx hy
        by_cases hc : x≤c
        · simp only [if_pos hc]
          exact L.equations.2.2 x hx hc
        · simp only [if_neg hc]
          exact R.equations.2.2 x (le_of_not_ge hc) hy)

theorem spectral_gauge_join_left {Q : ℝ → ℝ} {a c b E : ℝ}
    (L : SpectralGaugeSolutionOn Q a c E) (R : SpectralGaugeSolutionOn Q c b E)
    (hac : a≤c) (hcb : c≤b)
    (hv : L.value c=R.value c) (hp : L.slope c=R.slope c)
    (x : ℝ) (hx : x≤c) :
    (L.join R hac hcb hv hp).value x=L.value x ∧
    (L.join R hac hcb hv hp).slope x=L.slope x ∧
    (L.join R hac hcb hv hp).gauge x=L.gauge x := by
  simp [SpectralGaugeSolutionOn.join,SpectralGaugeSolutionOn.ofEquations,hx]

theorem spectral_gauge_join_right {Q : ℝ → ℝ} {a c b E : ℝ}
    (L : SpectralGaugeSolutionOn Q a c E) (R : SpectralGaugeSolutionOn Q c b E)
    (hac : a≤c) (hcb : c≤b)
    (hv : L.value c=R.value c) (hp : L.slope c=R.slope c)
    (x : ℝ) (hx : c≤x) :
    (L.join R hac hcb hv hp).value x=R.value x ∧
    (L.join R hac hcb hv hp).slope x=R.slope x ∧
    (L.join R hac hcb hv hp).gauge x=R.gauge x := by
  have hz := spectral_gauge_match_modified L R hac hcb hv hp
  exact ⟨gauge_piece_right _ _ c x hv hx,gauge_piece_right _ _ c x hp hx,
    gauge_piece_right _ _ c x hz hx⟩

end CampaignII
#print axioms CampaignII.SpectralGaugeSolutionOn.toFree
#print axioms CampaignII.SpectralGaugeSolutionOn.ofFree
#print axioms CampaignII.spectral_gauge_match_modified
#print axioms CampaignII.spectral_gauge_join_left
#print axioms CampaignII.spectral_gauge_join_right
