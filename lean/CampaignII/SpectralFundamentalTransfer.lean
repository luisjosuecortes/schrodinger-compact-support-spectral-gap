import CampaignII.SpectralWronskianPoincare

/-! Fundamental transfer for actual real-valued continuous solutions.
The existence of normalized fundamental columns is a separate
analytic obligation. The piecewise statement below concerns actual
functions and matching values/slopes, not a discretized ODE or an
assumed self-adjoint operator. -/
namespace CampaignII

structure SpectralSolutionOn (q : ℝ → ℝ) (a b : ℝ) where
  value : ℝ → ℝ
  slope : ℝ → ℝ
  first : SpectralUniformIncrement value slope a b
  second : SpectralUniformIncrement slope (fun x => q x * value x) a b
  bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, a ≤ x → x ≤ b →
    |value x| ≤ B ∧ |slope x| ≤ B ∧ |q x * value x| ≤ B

structure SpectralFundamentalOn (q : ℝ → ℝ) (a b : ℝ) where
  left : SpectralSolutionOn q a b
  right : SpectralSolutionOn q a b
  left_value : left.value a = 1
  left_slope : left.slope a = 0
  right_value : right.value a = 0
  right_slope : right.slope a = 1

theorem spectral_increment_scale (F f : ℝ → ℝ) (a b c : ℝ)
    (h : SpectralUniformIncrement F f a b) :
    SpectralUniformIncrement (fun x => c*F x) (fun x => c*f x) a b := by
  have hz : SpectralUniformIncrement (fun _ => 0) (fun _ => 0) a b := by
    intro eps he
    refine ⟨1, by norm_num, ?_⟩
    intro u z v hu huz hzv hv hs
    simp only [sub_zero,zero_mul,abs_zero]
    exact mul_nonneg he.le (sub_nonneg.mpr (huz.trans hzv))
  simpa only [zero_add] using
    spectral_increment_linear (fun _ => 0) F (fun _ => 0) f a b c hz h

/-- Linear combination of two actual solutions on the same interval. -/
def SpectralSolutionOn.combine {q : ℝ → ℝ} {a b : ℝ}
    (U V : SpectralSolutionOn q a b) (s t : ℝ) :
    SpectralSolutionOn q a b where
  value := fun x => s*U.value x+t*V.value x
  slope := fun x => s*U.slope x+t*V.slope x
  first := spectral_increment_linear _ _ _ _ a b t
    (spectral_increment_scale U.value U.slope a b s U.first) V.first
  second := by
    have h := spectral_increment_linear _ _ _ _ a b t
      (spectral_increment_scale U.slope _ a b s U.second) V.second
    apply spectral_increment_congr _ _ _ a b h
    intro x _ _
    ring
  bounded := by
    obtain ⟨B,hB,hU⟩ := U.bounded
    obtain ⟨C,hC,hV⟩ := V.bounded
    refine ⟨|s| * B+|t| * C, add_nonneg (mul_nonneg (abs_nonneg _) hB)
      (mul_nonneg (abs_nonneg _) hC), ?_⟩
    intro x hx hy
    obtain ⟨hu,hp,hqu⟩ := hU x hx hy
    obtain ⟨hv,hr,hqv⟩ := hV x hx hy
    have bound (u v : ℝ) (hu : |u| ≤ B) (hv : |v| ≤ C) :
        |s*u+t*v| ≤ |s| * B+|t| * C := by
      calc
        _ ≤ |s*u|+|t*v| := abs_add _ _
        _ = |s| * |u|+|t| * |v| := by rw [abs_mul,abs_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
    refine ⟨bound _ _ hu hv,bound _ _ hp hr,?_⟩
    rw [show q x*(s*U.value x+t*V.value x)=
      s*(q x*U.value x)+t*(q x*V.value x) by ring]
    exact bound _ _ hqu hqv

theorem spectral_solution_wronskian {q : ℝ → ℝ} {a b : ℝ}
    (U V : SpectralSolutionOn q a b) :
    ∀ x, a ≤ x → x ≤ b →
      U.value x*V.slope x-U.slope x*V.value x =
      U.value a*V.slope a-U.slope a*V.value a := by
  obtain ⟨B,hB,hU⟩ := U.bounded
  obtain ⟨C,hC,hV⟩ := V.bounded
  have hB' : B ≤ B+C := by linarith
  have hC' : C ≤ B+C := by linarith
  apply spectral_wronskian_constant _ _ _ _ q a b (B+C)
    (add_nonneg hB hC) U.first U.second V.first V.second
  intro x hx hy
  obtain ⟨hu,hp,hqu⟩ := hU x hx hy
  obtain ⟨hv,hr,hqv⟩ := hV x hx hy
  exact ⟨hu.trans hB',hp.trans hB',hv.trans hC',hr.trans hC',
    hqu.trans hB',hqv.trans hC'⟩

/-- The actual fundamental basis has determinant one at every point. -/
theorem spectral_fundamental_det {q : ℝ → ℝ} {a b : ℝ}
    (T : SpectralFundamentalOn q a b) (x : ℝ)
    (hx : a ≤ x) (hy : x ≤ b) :
    T.left.value x*T.right.slope x-T.left.slope x*T.right.value x = 1 := by
  have h := spectral_solution_wronskian T.left T.right x hx hy
  rw [T.left_value,T.left_slope,T.right_value,T.right_slope] at h
  norm_num at h
  exact h

/-- Every actual solution is represented by its two initial values in
the fundamental basis, with no additional boundedness premise on q. -/
theorem spectral_fundamental_representation {q : ℝ → ℝ} {a b : ℝ}
    (T : SpectralFundamentalOn q a b) (U : SpectralSolutionOn q a b)
    (x : ℝ) (hx : a ≤ x) (hy : x ≤ b) :
    U.value x=U.value a*T.left.value x+U.slope a*T.right.value x ∧
    U.slope x=U.value a*T.left.slope x+U.slope a*T.right.slope x := by
  have h1 := spectral_solution_wronskian U T.right x hx hy
  have h2 := spectral_solution_wronskian T.left U x hx hy
  have hd := spectral_fundamental_det T x hx hy
  rw [T.right_value,T.right_slope] at h1
  rw [T.left_value,T.left_slope] at h2
  simp only [mul_one,mul_zero,sub_zero,one_mul,zero_mul] at h1 h2
  constructor
  · calc
      U.value x = U.value x*(T.left.value x*T.right.slope x-
        T.left.slope x*T.right.value x) := by rw [hd,mul_one]
      _ = (U.value x*T.right.slope x-U.slope x*T.right.value x)*T.left.value x+
        (T.left.value x*U.slope x-T.left.slope x*U.value x)*T.right.value x := by ring
      _ = _ := by rw [h1,h2]
  · calc
      U.slope x = U.slope x*(T.left.value x*T.right.slope x-
        T.left.slope x*T.right.value x) := by rw [hd,mul_one]
      _ = (U.value x*T.right.slope x-U.slope x*T.right.value x)*T.left.slope x+
        (T.left.value x*U.slope x-T.left.slope x*U.value x)*T.right.slope x := by ring
      _ = _ := by rw [h1,h2]

/-- Arbitrary real initial states can be realized by actual combinations
of the two normalized columns, once those columns have been constructed. -/
theorem spectral_fundamental_realize {q : ℝ → ℝ} {a b : ℝ}
    (T : SpectralFundamentalOn q a b) (s t : ℝ) :
    ∃ U : SpectralSolutionOn q a b, U.value a=s ∧ U.slope a=t ∧
      ∀ x, U.value x=s*T.left.value x+t*T.right.value x ∧
        U.slope x=s*T.left.slope x+t*T.right.slope x := by
  refine ⟨T.left.combine T.right s t,?_,?_,fun _ => ⟨rfl,rfl⟩⟩
  · change s*T.left.value a+t*T.right.value a=s
    rw [T.left_value,T.right_value]
    ring
  · change s*T.left.slope a+t*T.right.slope a=t
    rw [T.left_slope,T.right_slope]
    ring

/-- Free propagation has equal diagonal entries and the lower-left
entry is minus the energy times the upper-right entry. This follows
from the actual ODE, rather than being assumed as matrix data. -/
theorem spectral_free_fundamental_shape (E a b : ℝ)
    (T : SpectralFundamentalOn (fun _ => -E) a b) (x : ℝ)
    (hx : a ≤ x) (hy : x ≤ b) :
    T.right.slope x=T.left.value x ∧ T.left.slope x=-E*T.right.value x := by
  let V : SpectralSolutionOn (fun _ => -E) a b := {
    value := T.right.slope
    slope := fun y => -E*T.right.value y
    first := T.right.second
    second := spectral_increment_scale _ _ a b (-E) T.right.first
    bounded := by
      obtain ⟨B,hB,hV⟩ := T.right.bounded
      refine ⟨B+|E| * B,add_nonneg hB (mul_nonneg (abs_nonneg _) hB),?_⟩
      intro y hya hyb
      obtain ⟨hv,hr,hqv⟩ := hV y hya hyb
      have hB' : B ≤ B+|E| * B := by linarith [mul_nonneg (abs_nonneg E) hB]
      refine ⟨hr.trans hB',hqv.trans hB',?_⟩
      change |-E*T.right.slope y| ≤ B+|E| * B
      rw [abs_mul,abs_neg]
      linarith [mul_le_mul_of_nonneg_left hr (abs_nonneg E)] }
  have h := spectral_fundamental_representation T V x hx hy
  change T.right.slope x=T.right.slope a*T.left.value x+
    (-E*T.right.value a)*T.right.value x ∧
    -E*T.right.value x=T.right.slope a*T.left.slope x+
    (-E*T.right.value a)*T.right.slope x at h
  rw [T.right_slope,T.right_value] at h
  simp only [one_mul,mul_zero,zero_mul,add_zero] at h
  exact ⟨h.1,h.2.symm⟩

/-- A nontrivial Dirichlet solution through equal free tails and a
central potential, in coordinates on the three actual closed intervals.
The three values and slopes match at their interfaces. -/
def SpectralPiecewiseDirichlet (E d a b : ℝ) (q : ℝ → ℝ) : Prop :=
  ∃ L : SpectralSolutionOn (fun _ => -E) 0 d,
  ∃ U : SpectralSolutionOn q a b,
  ∃ R : SpectralSolutionOn (fun _ => -E) 0 d,
    L.value 0=0 ∧ L.slope 0≠0 ∧
    U.value a=L.value d ∧ U.slope a=L.slope d ∧
    R.value 0=U.value b ∧ R.slope 0=U.slope b ∧ R.value d=0

/-- Exact Dirichlet characteristic condition for actual piecewise
continuous ODE solutions. The same normalized free basis can be used
on both tails because their local coordinates are identical. -/
theorem spectral_piecewise_dirichlet_iff (E d a b : ℝ) (q : ℝ → ℝ)
    (hd : 0 ≤ d) (hab : a ≤ b)
    (F : SpectralFundamentalOn (fun _ => -E) 0 d)
    (T : SpectralFundamentalOn q a b) :
    SpectralPiecewiseDirichlet E d a b q ↔
    T.right.value b*(F.left.value d)^2+T.left.slope b*(F.right.value d)^2+
      (T.left.value b+T.right.slope b)*F.right.value d*F.left.value d=0 := by
  have hF := spectral_free_fundamental_shape E 0 d F d hd le_rfl
  constructor
  · rintro ⟨L,U,R,hL,hn,hUa,hPa,hRa,hSa,hR⟩
    have h1 := spectral_fundamental_representation F L d hd le_rfl
    have h2 := spectral_fundamental_representation T U b hab le_rfl
    have h3 := spectral_fundamental_representation F R d hd le_rfl
    rw [hL,zero_mul,zero_mul,zero_add,zero_add,hF.1] at h1
    rw [hUa,hPa,h1.1,h1.2] at h2
    rw [hRa,hSa,h2.1,h2.2,hR] at h3
    have hmul : L.slope 0 *
      (T.right.value b*(F.left.value d)^2+T.left.slope b*(F.right.value d)^2+
        (T.left.value b+T.right.slope b)*F.right.value d*F.left.value d)=0 := by
      calc
        _ = (L.slope 0 * F.right.value d * T.left.value b + L.slope 0 * F.left.value d * T.right.value b) * F.left.value d +
          (L.slope 0 * F.right.value d * T.left.slope b + L.slope 0 * F.left.value d * T.right.slope b) * F.right.value d := by ring
        _ = 0 := h3.1.symm
    exact (mul_eq_zero.mp hmul).resolve_left hn
  · intro h
    obtain ⟨L,hL,hLp,hLall⟩ := spectral_fundamental_realize F 0 1
    obtain ⟨U,hU,hUp,hUall⟩ := spectral_fundamental_realize T (L.value d) (L.slope d)
    obtain ⟨R,hR,hRp,hRall⟩ := spectral_fundamental_realize F (U.value b) (U.slope b)
    refine ⟨L,U,R,hL,by rw [hLp]; norm_num,hU,hUp,hR,hRp,?_⟩
    rw [(hRall d).1,(hUall b).1,(hUall b).2,(hLall d).1,(hLall d).2,hF.1]
    simp only [zero_mul,zero_add,one_mul]
    calc
      _ = T.right.value b*(F.left.value d)^2+T.left.slope b*(F.right.value d)^2+
          (T.left.value b+T.right.slope b)*F.right.value d*F.left.value d := by ring
      _ = 0 := h

end CampaignII

#print axioms CampaignII.spectral_fundamental_det
#print axioms CampaignII.spectral_fundamental_representation
#print axioms CampaignII.spectral_fundamental_realize
#print axioms CampaignII.spectral_free_fundamental_shape
#print axioms CampaignII.spectral_piecewise_dirichlet_iff
