import CampaignII.SpectralGaugeStieltjes
import CampaignII.SpectralGlobalTransfer
import CampaignII.SpectralEnergyStability

/-! Actual gauge solutions and their physical fundamental basis.
Normalization uses physical value and slope, not the modified slope. -/
namespace CampaignII

structure SpectralGaugeSolutionOn (Q : ℝ → ℝ) (a b E : ℝ) where
  value : ℝ → ℝ
  slope : ℝ → ℝ
  gauge : ℝ → ℝ
  equations : SpectralGaugeEquations value slope gauge Q a b E
  bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, a ≤ x → x ≤ b →
    |value x| ≤ B ∧ |slope x| ≤ B ∧ |gauge x| ≤ B ∧
    |-Q x*slope x-E*value x| ≤ B

structure SpectralGaugeFundamentalOn (Q : ℝ → ℝ) (a b E : ℝ) where
  left : SpectralGaugeSolutionOn Q a b E
  right : SpectralGaugeSolutionOn Q a b E
  left_value : left.value a=1
  left_slope : left.slope a=0
  right_value : right.value a=0
  right_slope : right.slope a=1

/-- Any literal gauge equations on a closed interval supply the
boundedness needed by the physical Wronskian argument. -/
def SpectralGaugeSolutionOn.ofEquations {Q u p z : ℝ → ℝ} {a b E : ℝ}
    (hab : a ≤ b) (h : SpectralGaugeEquations u p z Q a b E) :
    SpectralGaugeSolutionOn Q a b E where
  value := u
  slope := p
  gauge := z
  equations := h
  bounded := by
    obtain ⟨B,hB,h1⟩ := spectral_increment_pair_bounded u p a b hab h.1
    obtain ⟨C,hC,h2⟩ := spectral_increment_pair_bounded z _ a b hab h.2.1
    refine ⟨B+C,add_nonneg hB hC,?_⟩
    intro x hx hy
    obtain ⟨hu,hp⟩ := h1 x hx hy
    obtain ⟨hz,hq⟩ := h2 x hx hy
    exact ⟨hu.trans (by linarith),hp.trans (by linarith),
      hz.trans (by linarith),hq.trans (by linarith)⟩

/-- Linear combinations preserve the actual gauge equations. -/
def SpectralGaugeSolutionOn.combine {Q : ℝ → ℝ} {a b E : ℝ}
    (U V : SpectralGaugeSolutionOn Q a b E) (hab : a≤b) (s t : ℝ) :
    SpectralGaugeSolutionOn Q a b E :=
  SpectralGaugeSolutionOn.ofEquations (u := fun x => s*U.value x+t*V.value x)
    (p := fun x => s*U.slope x+t*V.slope x)
    (z := fun x => s*U.gauge x+t*V.gauge x) hab (by
      refine ⟨?_,?_,?_⟩
      · exact spectral_increment_linear _ _ _ _ a b t
          (spectral_increment_scale _ _ a b s U.equations.1) V.equations.1
      · have h := spectral_increment_linear _ _ _ _ a b t
          (spectral_increment_scale _ _ a b s U.equations.2.1) V.equations.2.1
        apply spectral_increment_congr _ _ _ a b h
        intro x _ _
        ring
      · intro x hx hy
        dsimp only
        rw [U.equations.2.2 x hx hy,V.equations.2.2 x hx hy]
        ring)

/-- The conserved modified Wronskian is exactly the physical
Wronskian, even for a merely Lipschitz primitive. -/
theorem spectral_gauge_solution_wronskian {Q : ℝ → ℝ} {a b E : ℝ}
    (U V : SpectralGaugeSolutionOn Q a b E) (x : ℝ)
    (hx : a ≤ x) (hy : x ≤ b) :
    U.value x*V.slope x-U.slope x*V.value x =
      U.value a*V.slope a-U.slope a*V.value a := by
  obtain ⟨B,hB,hU⟩ := U.bounded
  obtain ⟨C,hC,hV⟩ := V.bounded
  have hB' : B≤B+C := by linarith
  have hC' : C≤B+C := by linarith
  have hw := spectral_gauge_wronskian U.value U.slope U.gauge V.value V.slope V.gauge Q
    a b (B+C) E E (add_nonneg hB hC) U.equations V.equations (by
      intro y hya hyb
      obtain ⟨h1,h2,h3,h4⟩ := hU y hya hyb
      obtain ⟨h5,h6,h7,h8⟩ := hV y hya hyb
      exact ⟨h1.trans hB',h2.trans hB',h3.trans hB',
        h5.trans hC',h6.trans hC',h7.trans hC',h4.trans hB',h8.trans hC'⟩)
  have hz : SpectralUniformIncrement (fun y => U.value y*V.gauge y-U.gauge y*V.value y)
      (fun _ => 0) a b := by
    apply spectral_increment_congr _ _ _ a b hw
    intro y _ _
    ring
  have hi := spectral_increment_endpoint_bound _ _ a x 0 hx
    (spectral_increment_restrict _ _ a b a x le_rfl hy hz) (fun _ _ _ => by simp)
  simp only [zero_mul] at hi
  have hconst := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hi (abs_nonneg _)))
  have hphysical (y : ℝ) (hya : a≤y) (hyb : y≤b) :
      U.value y*V.slope y-U.slope y*V.value y =
        U.value y*V.gauge y-U.gauge y*V.value y := by
    rw [U.equations.2.2 y hya hyb,V.equations.2.2 y hya hyb]
    ring
  rw [hphysical x hx hy,hphysical a le_rfl (hx.trans hy)]
  exact hconst

theorem spectral_gauge_fundamental_det {Q : ℝ → ℝ} {a b E : ℝ}
    (T : SpectralGaugeFundamentalOn Q a b E) (x : ℝ)
    (hx : a ≤ x) (hy : x ≤ b) :
    T.left.value x*T.right.slope x-T.left.slope x*T.right.value x=1 := by
  have h := spectral_gauge_solution_wronskian T.left T.right x hx hy
  rw [T.left_value,T.left_slope,T.right_value,T.right_slope] at h
  norm_num at h
  exact h

/-- Every actual solution is represented by its two initial physical
state coordinates. The modified slope is represented as well. -/
theorem spectral_gauge_fundamental_representation {Q : ℝ → ℝ} {a b E : ℝ}
    (T : SpectralGaugeFundamentalOn Q a b E) (U : SpectralGaugeSolutionOn Q a b E)
    (x : ℝ) (hx : a ≤ x) (hy : x ≤ b) :
    U.value x=U.value a*T.left.value x+U.slope a*T.right.value x ∧
    U.slope x=U.value a*T.left.slope x+U.slope a*T.right.slope x ∧
    U.gauge x=U.value a*T.left.gauge x+U.slope a*T.right.gauge x := by
  have h1 := spectral_gauge_solution_wronskian U T.right x hx hy
  have h2 := spectral_gauge_solution_wronskian T.left U x hx hy
  have hd := spectral_gauge_fundamental_det T x hx hy
  rw [T.right_value,T.right_slope] at h1
  rw [T.left_value,T.left_slope] at h2
  simp only [mul_one,mul_zero,sub_zero,one_mul,zero_mul] at h1 h2
  have hv : U.value x=U.value a*T.left.value x+U.slope a*T.right.value x := by
    calc
      U.value x = U.value x*(T.left.value x*T.right.slope x-T.left.slope x*T.right.value x) := by rw [hd,mul_one]
      _ = (U.value x*T.right.slope x-U.slope x*T.right.value x)*T.left.value x+
        (T.left.value x*U.slope x-T.left.slope x*U.value x)*T.right.value x := by ring
      _ = _ := by rw [h1,h2]
  have hp : U.slope x=U.value a*T.left.slope x+U.slope a*T.right.slope x := by
    calc
      U.slope x = U.slope x*(T.left.value x*T.right.slope x-T.left.slope x*T.right.value x) := by rw [hd,mul_one]
      _ = (U.value x*T.right.slope x-U.slope x*T.right.value x)*T.left.slope x+
        (T.left.value x*U.slope x-T.left.slope x*U.value x)*T.right.slope x := by ring
      _ = _ := by rw [h1,h2]
  refine ⟨hv,hp,?_⟩
  have hu := U.equations.2.2 x hx hy
  have hl := T.left.equations.2.2 x hx hy
  have hr := T.right.equations.2.2 x hx hy
  calc
    U.gauge x = U.slope x-Q x*U.value x := by linarith
    _ = U.value a*(T.left.slope x-Q x*T.left.value x)+
      U.slope a*(T.right.slope x-Q x*T.right.value x) := by rw [hv,hp]; ring
    _ = _ := by rw [hl,hr]; ring

theorem spectral_gauge_fundamental_realize {Q : ℝ → ℝ} {a b E : ℝ}
    (T : SpectralGaugeFundamentalOn Q a b E) (hab : a≤b) (s t : ℝ) :
    ∃ U : SpectralGaugeSolutionOn Q a b E, U.value a=s ∧ U.slope a=t ∧
      ∀ x, U.value x=s*T.left.value x+t*T.right.value x ∧
        U.slope x=s*T.left.slope x+t*T.right.slope x ∧
        U.gauge x=s*T.left.gauge x+t*T.right.gauge x := by
  refine ⟨T.left.combine T.right hab s t,?_,?_,fun _ => ⟨rfl,rfl,rfl⟩⟩
  · change s*T.left.value a+t*T.right.value a=s
    rw [T.left_value,T.right_value]
    ring
  · change s*T.left.slope a+t*T.right.slope a=t
    rw [T.left_slope,T.right_slope]
    ring

end CampaignII
#print axioms CampaignII.spectral_gauge_solution_wronskian
#print axioms CampaignII.spectral_gauge_fundamental_det
#print axioms CampaignII.spectral_gauge_fundamental_representation
#print axioms CampaignII.spectral_gauge_fundamental_realize
