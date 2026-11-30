import CampaignII.SpectralContinuousODE

/-! Classical real difference quotients and epsilon-delta continuity from
the uniform-increment hypothesis, with no calculus imports. The derivative
is taken within the closed interval (two-sided in its interior). -/
namespace CampaignII

/-- Ordinary difference quotient converges to D when approached within [a,b]. -/
def SpectralDerivativeWithinAt (F : ℝ → ℝ) (D a b x : ℝ) : Prop :=
  ∀ eps > 0, ∃ delta > 0, ∀ y : ℝ, a ≤ y → y ≤ b → y ≠ x →
    |y-x| < delta → |(F y-F x)/(y-x)-D| < eps

/-- Ordinary epsilon-delta continuity relative to the real interval. -/
def SpectralContinuousWithinAt (F : ℝ → ℝ) (a b x : ℝ) : Prop :=
  ∀ eps > 0, ∃ delta > 0, ∀ y : ℝ, a ≤ y → y ≤ b →
    |y-x| < delta → |F y-F x| < eps

/-- Uniform epsilon-delta continuity on the real interval. -/
def SpectralUniformContinuousOn (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ eps > 0, ∃ delta > 0, ∀ x y : ℝ,
    a ≤ x → x ≤ b → a ≤ y → y ≤ b → |y-x| < delta → |f y-f x| < eps

/-- The all-tag increment estimate yields the signed increment estimate
for either order of the two real points. -/
theorem spectral_increment_pair_estimate (F f : ℝ → ℝ) (a b eta : ℝ)
    (h : SpectralUniformIncrement F f a b) (heta : 0 < eta) :
    ∃ delta > 0, ∀ x y : ℝ, a ≤ x → x ≤ b → a ≤ y → y ≤ b →
      |y-x| < delta → |F y-F x-f x*(y-x)| ≤ eta*|y-x| := by
  obtain ⟨delta, hd, hi⟩ := h eta heta
  refine ⟨delta, hd, ?_⟩
  intro x y hax hxb hay hyb hxy
  by_cases hle : x ≤ y
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hxy ⊢
    exact hi x x y hax le_rfl hle hyb hxy
  · have hyx : y ≤ x := le_of_not_ge hle
    rw [abs_of_nonpos (sub_nonpos.mpr hyx)] at hxy ⊢
    have hs : x-y < delta := by linarith
    have he := hi y x x hay hyx le_rfl hxb hs
    rw [show F y-F x-f x*(y-x) = -(F x-F y-f x*(x-y)) by ring, abs_neg]
    convert he using 1
    ring

theorem spectral_increment_derivative_within (F f : ℝ → ℝ) (a b x : ℝ)
    (h : SpectralUniformIncrement F f a b) (hax : a ≤ x) (hxb : x ≤ b) :
    SpectralDerivativeWithinAt F (f x) a b x := by
  intro eps he
  obtain ⟨delta, hd, hi⟩ := spectral_increment_pair_estimate F f a b (eps/2) h (by positivity)
  refine ⟨delta, hd, ?_⟩
  intro y hay hyb hy hxy
  have hz : y-x ≠ 0 := sub_ne_zero.mpr hy
  have hp : 0 < |y-x| := abs_pos.mpr hz
  have heq : |(F y-F x)/(y-x)-f x| * |y-x| = |F y-F x-f x*(y-x)| := by
    rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hz]
  have hb := hi x y hax hxb hay hyb hxy
  rw [← heq] at hb
  have hle : |(F y-F x)/(y-x)-f x| ≤ eps/2 := le_of_mul_le_mul_right hb hp
  linarith

/-- The same increments give ordinary continuity of the primitive at
each point, without assuming any global bound on the derivative. -/
theorem spectral_increment_continuous_within (F f : ℝ → ℝ) (a b x : ℝ)
    (h : SpectralUniformIncrement F f a b) (hax : a ≤ x) (hxb : x ≤ b) :
    SpectralContinuousWithinAt F a b x := by
  intro eps he
  obtain ⟨d, hd, hi⟩ := spectral_increment_pair_estimate F f a b 1 h (by norm_num)
  have hc : 0 < |f x|+1 := by linarith [abs_nonneg (f x)]
  refine ⟨min d (eps/(|f x|+1)), lt_min hd (div_pos he hc), ?_⟩
  intro y hay hyb hs
  have hlocal := hi x y hax hxb hay hyb (hs.trans_le (min_le_left _ _))
  have hshort := hs.trans_le (min_le_right _ _)
  have hsmall : |y-x| * (|f x|+1) < eps := (lt_div_iff₀ hc).mp hshort
  calc
    |F y-F x| = |(F y-F x-f x*(y-x))+f x*(y-x)| := by congr 1; ring
    _ ≤ |F y-F x-f x*(y-x)|+|f x*(y-x)| := abs_add _ _
    _ ≤ 1 * |y-x| + |f x| * |y-x| := by rw [abs_mul]; exact add_le_add_right hlocal _
    _ = |y-x| * (|f x|+1) := by ring
    _ < eps := hsmall

/-- Comparing two tags in the same interval forces uniform continuity
of the derivative function itself. No boundedness premise is needed. -/
theorem spectral_increment_derivative_uniform_continuous (F f : ℝ → ℝ) (a b : ℝ)
    (h : SpectralUniformIncrement F f a b) : SpectralUniformContinuousOn f a b := by
  intro eps he
  obtain ⟨delta, hd, hi⟩ := spectral_increment_pair_estimate F f a b (eps/4) h (by positivity)
  refine ⟨delta, hd, ?_⟩
  intro x y hax hxb hay hyb hxy
  by_cases hy : y=x
  · simpa [hy] using he
  · have hp : 0 < |y-x| := abs_pos.mpr (sub_ne_zero.mpr hy)
    have hx := hi x y hax hxb hay hyb hxy
    have hy' := hi y x hay hyb hax hxb (by rwa [abs_sub_comm x y])
    rw [abs_sub_comm x y] at hy'
    have hsum : |(f y-f x)*(y-x)| ≤ (eps/4)*|y-x|+(eps/4)*|y-x| := by
      calc
        _ = |(F y-F x-f x*(y-x))+(F x-F y-f y*(x-y))| := by congr 1; ring
        _ ≤ |F y-F x-f x*(y-x)|+|F x-F y-f y*(x-y)| := abs_add _ _
        _ ≤ _ := add_le_add hx hy'
    rw [abs_mul] at hsum
    have hmul : |f y-f x| * |y-x| ≤ (eps/2)*|y-x| := by linarith only [hsum]
    have hle : |f y-f x| ≤ eps/2 := le_of_mul_le_mul_right hmul hp
    linarith

/-- At any interior point the closed-interval difference quotient theorem
is an ordinary two-sided derivative assertion, with unrestricted y. -/
theorem spectral_increment_derivative_interior (F f : ℝ → ℝ) (a b x : ℝ)
    (h : SpectralUniformIncrement F f a b) (hax : a < x) (hxb : x < b) :
    ∀ eps > 0, ∃ delta > 0, ∀ y : ℝ, y ≠ x → |y-x| < delta →
      |(F y-F x)/(y-x)-f x| < eps := by
  intro eps he
  obtain ⟨d, hd, hi⟩ := spectral_increment_derivative_within F f a b x h hax.le hxb.le eps he
  refine ⟨min d (min (x-a) (b-x)), lt_min hd (lt_min (by linarith) (by linarith)), ?_⟩
  intro y hy hs
  have hleft : |y-x| < x-a := hs.trans_le ((min_le_right d _).trans (min_le_left _ _))
  have hright : |y-x| < b-x := hs.trans_le ((min_le_right d _).trans (min_le_right _ _))
  exact hi y (by linarith [(abs_lt.mp hleft).1]) (by linarith [(abs_lt.mp hright).2])
    hy (hs.trans_le (min_le_left _ _))

/-- Both derivative equations of the actual real ODE, expressed as
ordinary two-sided difference quotients at every interior point. -/
theorem spectral_ode_classical_interior (u p q : ℝ → ℝ) (a b x : ℝ)
    (hu : SpectralUniformIncrement u p a b)
    (hp : SpectralUniformIncrement p (fun y => q y*u y) a b)
    (hax : a < x) (hxb : x < b) :
    (∀ eps > 0, ∃ delta > 0, ∀ y : ℝ, y ≠ x → |y-x| < delta →
      |(u y-u x)/(y-x)-p x| < eps) ∧
    (∀ eps > 0, ∃ delta > 0, ∀ y : ℝ, y ≠ x → |y-x| < delta →
      |(p y-p x)/(y-x)-q x*u x| < eps) :=
  ⟨spectral_increment_derivative_interior u p a b x hu hax hxb,
    spectral_increment_derivative_interior p (fun y => q y*u y) a b x hp hax hxb⟩

/-- Subtracting the two increment equations is legitimate and leaves
the same coefficient q in the difference system. -/
theorem spectral_increment_subtract (F G f g : ℝ → ℝ) (a b : ℝ)
    (hF : SpectralUniformIncrement F f a b) (hG : SpectralUniformIncrement G g a b) :
    SpectralUniformIncrement (fun x => F x-G x) (fun x => f x-g x) a b := by
  simpa only [neg_one_mul, sub_eq_add_neg] using
    spectral_increment_linear F G f g a b (-1) hF hG

/-- Two bounded actual ODE solutions with the same coefficient and left
initial data agree at every point of the interval. -/
theorem spectral_ode_solution_unique (u p v r q : ℝ → ℝ) (a b C B : ℝ)
    (hab : a ≤ b) (hC : 1 ≤ C) (hB : 0 ≤ B)
    (hu : SpectralUniformIncrement u p a b)
    (hp : SpectralUniformIncrement p (fun x => q x*u x) a b)
    (hv : SpectralUniformIncrement v r a b)
    (hr : SpectralUniformIncrement r (fun x => q x*v x) a b)
    (hbd : ∀ x, a ≤ x → x ≤ b → |u x| ≤ B ∧ |p x| ≤ B ∧
      |v x| ≤ B ∧ |r x| ≤ B ∧ |q x| ≤ C)
    (hua : u a=v a) (hpa : p a=r a) :
    ∀ x, a ≤ x → x ≤ b → u x=v x ∧ p x=r x := by
  have hU := spectral_increment_subtract u v p r a b hu hv
  have hP0 := spectral_increment_subtract p r (fun x => q x*u x) (fun x => q x*v x) a b hp hr
  have hP : SpectralUniformIncrement (fun x => p x-r x) (fun x => q x*(u x-v x)) a b := by
    apply spectral_increment_congr _ _ _ a b hP0
    intro x _ _
    ring
  have hB' : 0 ≤ 2*B := by linarith
  have hbounds : ∀ x, a ≤ x → x ≤ b → |u x-v x| ≤ 2*B ∧ |p x-r x| ≤ 2*B ∧ |q x| ≤ C := by
    intro x hx hy
    obtain ⟨hu',hp',hv',hr',hq'⟩ := hbd x hx hy
    refine ⟨?_, ?_, hq'⟩
    · calc
        _ ≤ |u x|+|v x| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add (u x) (-v x)
        _ ≤ 2*B := by linarith
    · calc
        _ ≤ |p x|+|r x| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add (p x) (-r x)
        _ ≤ 2*B := by linarith
  intro x hx hy
  have hz := spectral_ode_zero_solution (fun y => u y-v y) (fun y => p y-r y) q
    a b C (2*B) hab hC hB' hU hP hbounds (sub_eq_zero.mpr hua) (sub_eq_zero.mpr hpa) x hx hy
  exact ⟨sub_eq_zero.mp hz.1, sub_eq_zero.mp hz.2⟩

end CampaignII
#print axioms CampaignII.spectral_increment_pair_estimate
#print axioms CampaignII.spectral_increment_derivative_within
#print axioms CampaignII.spectral_increment_continuous_within
#print axioms CampaignII.spectral_increment_derivative_uniform_continuous
#print axioms CampaignII.spectral_increment_derivative_interior
#print axioms CampaignII.spectral_ode_classical_interior
#print axioms CampaignII.spectral_increment_subtract
#print axioms CampaignII.spectral_ode_solution_unique
#check CampaignII.spectral_ode_classical_interior
#check CampaignII.spectral_ode_solution_unique
