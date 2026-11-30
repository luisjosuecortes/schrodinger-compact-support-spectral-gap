import CampaignII.SpectralIncrementClassical
import CampaignII.SpectralRobinBudget

/-! Actual real-interval Wronskian and Dirichlet estimates. The integrals
are the existing all-tag Riemann integrals; there is no grid ODE. -/
namespace CampaignII

/-- The Wronskian derivative for two different coefficient functions. -/
theorem spectral_wronskian_increment (u p v r q Q : ℝ → ℝ) (a b B : ℝ)
    (hB : 0 ≤ B)
    (hu : SpectralUniformIncrement u p a b)
    (hp : SpectralUniformIncrement p (fun x => q x*u x) a b)
    (hv : SpectralUniformIncrement v r a b)
    (hr : SpectralUniformIncrement r (fun x => Q x*v x) a b)
    (hbd : ∀ x, a ≤ x → x ≤ b → |u x| ≤ B ∧ |p x| ≤ B ∧
      |v x| ≤ B ∧ |r x| ≤ B ∧ |q x*u x| ≤ B ∧ |Q x*v x| ≤ B) :
    SpectralUniformIncrement (fun x => u x*r x-p x*v x)
      (fun x => (Q x-q x)*u x*v x) a b := by
  have h1 := spectral_increment_product u r p (fun x => Q x*v x) a b B hB hu hr
    (fun x hx hy => by
      obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hbd x hx hy
      exact ⟨h1,h4,h2,h6⟩)
  have h2 := spectral_increment_product p v (fun x => q x*u x) r a b B hB hp hv
    (fun x hx hy => by
      obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hbd x hx hy
      exact ⟨h2,h3,h5,h4⟩)
  have h := spectral_increment_subtract _ _ _ _ a b h1 h2
  apply spectral_increment_congr _ _ _ a b h
  intro x _ _
  ring

theorem spectral_wronskian_integral (u p v r q Q : ℝ → ℝ) (a b B : ℝ)
    (hab : a ≤ b) (hB : 0 ≤ B)
    (hu : SpectralUniformIncrement u p a b)
    (hp : SpectralUniformIncrement p (fun x => q x*u x) a b)
    (hv : SpectralUniformIncrement v r a b)
    (hr : SpectralUniformIncrement r (fun x => Q x*v x) a b)
    (hbd : ∀ x, a ≤ x → x ≤ b → |u x| ≤ B ∧ |p x| ≤ B ∧
      |v x| ≤ B ∧ |r x| ≤ B ∧ |q x*u x| ≤ B ∧ |Q x*v x| ≤ B) :
    HasSpectralRiemannIntegral (fun x => (Q x-q x)*u x*v x) a b
      ((u b*r b-p b*v b)-(u a*r a-p a*v a)) :=
  spectral_riemann_ftc _ _ a b hab (spectral_wronskian_increment u p v r q Q a b B hB hu hp hv hr hbd)

/-- Constant Wronskian for a common coefficient, at every actual point. -/
theorem spectral_wronskian_constant (u p v r q : ℝ → ℝ) (a b B : ℝ)
    (hB : 0 ≤ B)
    (hu : SpectralUniformIncrement u p a b)
    (hp : SpectralUniformIncrement p (fun x => q x*u x) a b)
    (hv : SpectralUniformIncrement v r a b)
    (hr : SpectralUniformIncrement r (fun x => q x*v x) a b)
    (hbd : ∀ x, a ≤ x → x ≤ b → |u x| ≤ B ∧ |p x| ≤ B ∧
      |v x| ≤ B ∧ |r x| ≤ B ∧ |q x*u x| ≤ B ∧ |q x*v x| ≤ B) :
    ∀ x, a ≤ x → x ≤ b → u x*r x-p x*v x = u a*r a-p a*v a := by
  have h := spectral_wronskian_increment u p v r q q a b B hB hu hp hv hr hbd
  have hz : SpectralUniformIncrement (fun x => u x*r x-p x*v x) (fun _ => 0) a b := by
    apply spectral_increment_congr _ _ _ a b h
    intro x _ _
    ring
  intro x hx hy
  have hi := spectral_increment_endpoint_bound _ _ a x 0 hx
    (spectral_increment_restrict _ _ a b a x le_rfl hy hz)
    (fun _ _ _ => by simp)
  simp only [zero_mul] at hi
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hi (abs_nonneg _)))

/-- Orthogonality for distinct shifts of one potential under separated
boundary conditions whose Wronskians vanish. Integrability of the product
is a conclusion, not a hypothesis. -/
theorem spectral_shift_orthogonality (u p v r V : ℝ → ℝ) (a b B E F : ℝ)
    (hab : a ≤ b) (hB : 0 ≤ B) (hne : E ≠ F)
    (hu : SpectralUniformIncrement u p a b)
    (hp : SpectralUniformIncrement p (fun x => (V x-E)*u x) a b)
    (hv : SpectralUniformIncrement v r a b)
    (hr : SpectralUniformIncrement r (fun x => (V x-F)*v x) a b)
    (hbd : ∀ x, a ≤ x → x ≤ b → |u x| ≤ B ∧ |p x| ≤ B ∧
      |v x| ≤ B ∧ |r x| ≤ B ∧ |(V x-E)*u x| ≤ B ∧ |(V x-F)*v x| ≤ B)
    (ha : u a*r a-p a*v a=0) (hb : u b*r b-p b*v b=0) :
    HasSpectralRiemannIntegral (fun x => u x*v x) a b 0 := by
  have hi := spectral_wronskian_integral u p v r (fun x => V x-E)
    (fun x => V x-F) a b B hab hB hu hp hv hr hbd
  rw [ha,hb,sub_zero] at hi
  have hs := spectral_riemann_scale _ a b 0 (1/(E-F)) hi
  have h0 : E-F ≠ 0 := sub_ne_zero.mpr hne
  have he : (fun x : ℝ => (1/(E-F))*(((V x-F)-(V x-E))*u x*v x)) =
      (fun x => u x*v x) := by
    funext x
    rw [show V x-F-(V x-E)=E-F by ring]
    calc
      _ = (1/(E-F)*(E-F))*(u x*v x) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ h0,one_mul]
  rw [he,mul_zero] at hs
  exact hs

/-- The proportionality consequence of uniqueness for a common q, when
both initial pairs obey one real linear boundary condition. -/
theorem spectral_ode_proportional (u p v r q : ℝ → ℝ) (a b C B : ℝ)
    (hab : a ≤ b) (hC : 1 ≤ C) (hB : 0 ≤ B)
    (hu : SpectralUniformIncrement u p a b)
    (hp : SpectralUniformIncrement p (fun x => q x*u x) a b)
    (hv : SpectralUniformIncrement v r a b)
    (hr : SpectralUniformIncrement r (fun x => q x*v x) a b)
    (hbd : ∀ x, a ≤ x → x ≤ b → |u x| ≤ B ∧ |p x| ≤ B ∧
      |v x| ≤ B ∧ |r x| ≤ B ∧ |q x| ≤ C)
    (hW : u a*r a-p a*v a=0) (hnonzero : v a ≠ 0 ∨ r a ≠ 0) :
    ∃ c : ℝ, ∀ x, a ≤ x → x ≤ b → u x=c*v x ∧ p x=c*r x := by
  have hc : ∃ c : ℝ, u a=c*v a ∧ p a=c*r a := by
    by_cases hv0 : v a=0
    · have hr0 : r a ≠ 0 := hnonzero.resolve_left (fun hn => hn hv0)
      refine ⟨p a/r a,?_,?_⟩
      · rw [hv0,mul_zero]
        rw [hv0,mul_zero,sub_zero] at hW
        exact (mul_eq_zero.mp hW).resolve_right hr0
      · rw [div_mul_cancel₀ _ hr0]
    · refine ⟨u a/v a, (div_mul_cancel₀ _ hv0).symm,?_⟩
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff hv0).mpr
      nlinarith only [hW]
  obtain ⟨c,hua,hpa⟩ := hc
  have h0 : SpectralUniformIncrement (fun _ => 0) (fun _ => 0) a b := by
    intro eps he
    refine ⟨1,by norm_num,?_⟩
    intro u z v hu huz hzv hv hs
    simp only [sub_zero,zero_mul,abs_zero]
    exact mul_nonneg he.le (sub_nonneg.mpr (huz.trans hzv))
  have hvc : SpectralUniformIncrement (fun x => c*v x) (fun x => c*r x) a b := by
    simpa only [zero_add] using spectral_increment_linear (fun _ => 0) v (fun _ => 0) r a b c h0 hv
  have hrc0 : SpectralUniformIncrement (fun x => c*r x) (fun x => c*(q x*v x)) a b := by
    simpa only [zero_add] using spectral_increment_linear (fun _ => 0) r (fun _ => 0)
      (fun x => q x*v x) a b c h0 hr
  have hrc : SpectralUniformIncrement (fun x => c*r x) (fun x => q x*(c*v x)) a b := by
    apply spectral_increment_congr _ _ _ a b hrc0
    intro x _ _
    ring
  let M := (1+|c|)*B
  have hM : 0 ≤ M := mul_nonneg (by linarith [abs_nonneg c]) hB
  have hBM : B ≤ M := by dsimp [M]; nlinarith [mul_nonneg (abs_nonneg c) hB]
  have hbd' : ∀ x, a ≤ x → x ≤ b → |u x| ≤ M ∧ |p x| ≤ M ∧
      |c*v x| ≤ M ∧ |c*r x| ≤ M ∧ |q x| ≤ C := by
    intro x hx hy
    obtain ⟨h1,h2,h3,h4,h5⟩ := hbd x hx hy
    refine ⟨h1.trans hBM,h2.trans hBM,?_,?_,h5⟩
    · rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left h3 (abs_nonneg c)).trans (by dsimp [M]; nlinarith)
    · rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left h4 (abs_nonneg c)).trans (by dsimp [M]; nlinarith)
  exact ⟨c,spectral_ode_solution_unique u p _ _ q a b C M hab hC hM hu hp hvc hrc hbd' hua hpa⟩

/-- Both solutions satisfy the same Dirichlet or Robin condition at x.
The Robin slope may have either sign and may vanish. -/
def SpectralCommonSeparatedBoundary (u p v r : ℝ → ℝ) (x : ℝ) : Prop :=
  (u x=0 ∧ v x=0) ∨ ∃ h : ℝ, p x=h*u x ∧ r x=h*v x

theorem spectral_common_boundary_wronskian_zero (u p v r : ℝ → ℝ) (x : ℝ)
    (h : SpectralCommonSeparatedBoundary u p v r x) : u x*r x-p x*v x=0 := by
  rcases h with ⟨hu,hv⟩ | ⟨h,hp,hr⟩
  · rw [hu,hv,zero_mul,mul_zero,sub_zero]
  · rw [hp,hr]
    ring

/-- Distinct real shifts with common separated endpoint conditions are
orthogonal in the actual Riemann integral. -/
theorem spectral_separated_orthogonality (u p v r V : ℝ → ℝ) (a b B E F : ℝ)
    (hab : a ≤ b) (hB : 0 ≤ B) (hne : E ≠ F)
    (hu : SpectralUniformIncrement u p a b)
    (hp : SpectralUniformIncrement p (fun x => (V x-E)*u x) a b)
    (hv : SpectralUniformIncrement v r a b)
    (hr : SpectralUniformIncrement r (fun x => (V x-F)*v x) a b)
    (hbd : ∀ x, a ≤ x → x ≤ b → |u x| ≤ B ∧ |p x| ≤ B ∧
      |v x| ≤ B ∧ |r x| ≤ B ∧ |(V x-E)*u x| ≤ B ∧ |(V x-F)*v x| ≤ B)
    (ha : SpectralCommonSeparatedBoundary u p v r a)
    (hb : SpectralCommonSeparatedBoundary u p v r b) :
    HasSpectralRiemannIntegral (fun x => u x*v x) a b 0 :=
  spectral_shift_orthogonality u p v r V a b B E F hab hB hne hu hp hv hr hbd
    (spectral_common_boundary_wronskian_zero u p v r a ha)
    (spectral_common_boundary_wronskian_zero u p v r b hb)

/-- Simplicity of the real solution space at a common separated boundary.
Nontriviality is imposed at an actual point, not on the initial data. -/
theorem spectral_separated_simplicity (u p v r q : ℝ → ℝ) (a b C B x0 : ℝ)
    (hab : a ≤ b) (hC : 1 ≤ C) (hB : 0 ≤ B)
    (hu : SpectralUniformIncrement u p a b)
    (hp : SpectralUniformIncrement p (fun x => q x*u x) a b)
    (hv : SpectralUniformIncrement v r a b)
    (hr : SpectralUniformIncrement r (fun x => q x*v x) a b)
    (hbd : ∀ x, a ≤ x → x ≤ b → |u x| ≤ B ∧ |p x| ≤ B ∧
      |v x| ≤ B ∧ |r x| ≤ B ∧ |q x| ≤ C)
    (ha : SpectralCommonSeparatedBoundary u p v r a)
    (hx0 : a ≤ x0) (hx1 : x0 ≤ b) (hnonzero : v x0 ≠ 0 ∨ r x0 ≠ 0) :
    ∃ c : ℝ, ∀ x, a ≤ x → x ≤ b → u x=c*v x ∧ p x=c*r x := by
  have hinit : v a ≠ 0 ∨ r a ≠ 0 := by
    by_contra! hn
    have hz := spectral_ode_zero_solution v r q a b C B hab hC hB hv hr
      (fun x hx hy => ⟨(hbd x hx hy).2.2.1,(hbd x hx hy).2.2.2.1,(hbd x hx hy).2.2.2.2⟩)
      hn.1 hn.2 x0 hx0 hx1
    exact hnonzero.elim (fun h => h hz.1) (fun h => h hz.2)
  exact spectral_ode_proportional u p v r q a b C B hab hC hB hu hp hv hr hbd
    (spectral_common_boundary_wronskian_zero u p v r a ha) hinit

/-- A nonnegative uniform increment coefficient makes its primitive
monotone on the actual interval, by the Riemann FTC. -/
theorem spectral_increment_monotone (F f : ℝ → ℝ) (a b : ℝ)
    (hF : SpectralUniformIncrement F f a b)
    (hf : ∀ x, a ≤ x → x ≤ b → 0 ≤ f x) :
    ∀ x y, a ≤ x → x ≤ y → y ≤ b → F x ≤ F y := by
  intro x y hx hxy hy
  have hi := spectral_riemann_ftc F f x y hxy
    (spectral_increment_restrict F f a b x y hx hy hF)
  have hz : HasSpectralRiemannIntegral (fun _ => (0:ℝ)) x y 0 := by
    simpa using spectral_riemann_constant x y 0
  have hh := spectral_riemann_mono (fun _ => (0:ℝ)) f x y 0 _ hxy hz hi
    (fun z hz hzy => hf z (hx.trans hz) (hzy.trans hy))
  linarith

/-- A primitive with monotone increment coefficient lies below its
chord. This is a genuine real-interval convexity inequality. -/
theorem spectral_increment_convex_chord (F f : ℝ → ℝ) (a b x : ℝ)
    (hF : SpectralUniformIncrement F f a b)
    (hf : ∀ y z, a ≤ y → y ≤ z → z ≤ b → f y ≤ f z)
    (hax : a ≤ x) (hxb : x ≤ b) :
    (b-a)*F x ≤ (b-x)*F a+(x-a)*F b := by
  have hleft := spectral_riemann_ftc F f a x hax
    (spectral_increment_restrict F f a b a x le_rfl hxb hF)
  have hright := spectral_riemann_ftc F f x b hxb
    (spectral_increment_restrict F f a b x b hax le_rfl hF)
  have h1 := spectral_riemann_mono f (fun _ => f x) a x _ _ hax hleft
    (spectral_riemann_constant a x (f x)) (fun y hy hyx => hf y x hy hyx hxb)
  have h2 := spectral_riemann_mono (fun _ => f x) f x b _ _ hxb
    (spectral_riemann_constant x b (f x)) hright (fun y hxy hy => hf x y hax hxy hy)
  have h3 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hxb)
  have h4 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hax)
  nlinarith only [h3,h4]

/-- An elementary parabola and its linear derivative satisfy the
uniform all-tag increment definition. -/
theorem spectral_parabola_increment (a b M : ℝ) :
    SpectralUniformIncrement (fun x => M/2*(x-a)*(b-x))
      (fun x => M/2*(a+b-2*x)) a b := by
  intro eps he
  have hden : 0 < |M/2|+1 := by linarith [abs_nonneg (M/2)]
  refine ⟨eps/(|M/2|+1),div_pos he hden,?_⟩
  intro u z v hu huz hzv hv hs
  have hgap : 0 ≤ v-u := sub_nonneg.mpr (huz.trans hzv)
  have hspan : |v+u-2*z| ≤ v-u := abs_le.mpr ⟨by linarith,by linarith⟩
  have hmul := (lt_div_iff₀ hden).mp hs
  have hm : |M/2| * (v-u) ≤ eps := by nlinarith only [hmul,hgap]
  have heq : M/2*(v-a)*(b-v)-M/2*(u-a)*(b-u)-M/2*(a+b-2*z)*(v-u) =
      -(M/2)*(v+u-2*z)*(v-u) := by ring
  rw [heq,abs_mul,abs_mul,abs_neg,abs_of_nonneg hgap]
  calc
    _ ≤ (|M/2| * (v-u))*(v-u) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hspan (abs_nonneg _)) hgap
    _ ≤ eps*(v-u) := mul_le_mul_of_nonneg_right hm hgap

theorem spectral_parabola_slope_increment (a b M : ℝ) :
    SpectralUniformIncrement (fun x => M/2*(a+b-2*x)) (fun _ => -M) a b := by
  intro eps he
  refine ⟨1,by norm_num,?_⟩
  intro u z v hu huz hzv hv hs
  rw [show M/2*(a+b-2*v)-M/2*(a+b-2*u)-(-M)*(v-u)=0 by ring,abs_zero]
  exact mul_nonneg he.le (sub_nonneg.mpr (huz.trans hzv))

/-- A Dirichlet primitive whose second derivative is at least -M is
bounded above by the elementary comparison parabola. -/
theorem spectral_dirichlet_parabola_upper (u p f : ℝ → ℝ) (a b M : ℝ)
    (hab : a < b)
    (hu : SpectralUniformIncrement u p a b)
    (hp : SpectralUniformIncrement p f a b)
    (hf : ∀ x, a ≤ x → x ≤ b → -M ≤ f x)
    (ha : u a=0) (hb : u b=0) :
    ∀ x, a ≤ x → x ≤ b → u x ≤ M/2*(x-a)*(b-x) := by
  have hU := spectral_increment_subtract u (fun x => M/2*(x-a)*(b-x))
    p (fun x => M/2*(a+b-2*x)) a b hu (spectral_parabola_increment a b M)
  have hP := spectral_increment_subtract p (fun x => M/2*(a+b-2*x))
    f (fun _ => -M) a b hp (spectral_parabola_slope_increment a b M)
  have hm := spectral_increment_monotone _ _ a b hP
    (fun y hy hy' => by dsimp; linarith [hf y hy hy'])
  intro x hx hy
  have hc := spectral_increment_convex_chord _ _ a b x hU hm hx hy
  simp only [ha,hb,sub_self,mul_zero,zero_mul,sub_zero,add_zero] at hc
  have h0 : 0 < b-a := sub_pos.mpr hab
  have hle : (b-a)*(u x-M/2*(x-a)*(b-x)) ≤ (b-a)*0 := by simpa using hc
  have he := le_of_mul_le_mul_left hle h0
  linarith

/-- Nonnegative nonzero Dirichlet solution on a nodal interval has
length squared at least 8/w² when q >= -w². No separate square integral
or a priori supremum attainment is used. -/
theorem spectral_nodal_length_lower (u p q : ℝ → ℝ) (a b w B x0 : ℝ)
    (hab : a < b)
    (hu : SpectralUniformIncrement u p a b)
    (hp : SpectralUniformIncrement p (fun x => q x*u x) a b)
    (hbd : ∀ x, a ≤ x → x ≤ b → 0 ≤ u x ∧ u x ≤ B)
    (hq : ∀ x, a ≤ x → x ≤ b → -(w^2) ≤ q x)
    (ha : u a=0) (hb : u b=0)
    (hx0 : a ≤ x0) (hx1 : x0 ≤ b) (hpos : 0 < u x0) :
    8 ≤ w^2*(b-a)^2 := by
  by_contra! hn
  let theta := w^2*(b-a)^2/8
  have ht0 : 0 ≤ theta := by dsimp [theta]; positivity
  have ht1 : theta < 1 := by dsimp [theta]; linarith
  let delta := (1-theta)*u x0
  have hd : 0 < delta := mul_pos (sub_pos.mpr ht1) hpos
  have hbound : ∀ n : ℕ, ∀ x, a ≤ x → x ≤ b → u x ≤ B-(n:ℝ)*delta := by
    intro n
    induction n with
    | zero => intro x hx hy; simpa using (hbd x hx hy).2
    | succ n ih =>
      let M := B-(n:ℝ)*delta
      have hm : u x0 ≤ M := ih x0 hx0 hx1
      have hM : 0 ≤ M := hpos.le.trans hm
      have hcurv : ∀ x, a ≤ x → x ≤ b → -(w^2*M) ≤ q x*u x := by
        intro x hx hy
        have h1 := mul_le_mul_of_nonneg_right (hq x hx hy) (hbd x hx hy).1
        have h2 := mul_le_mul_of_nonneg_left (ih x hx hy) (sq_nonneg w)
        change w^2*u x ≤ w^2*M at h2
        linarith only [h1,h2]
      intro x hx hy
      have hpar := spectral_dirichlet_parabola_upper u p (fun x => q x*u x)
        a b (w^2*M) hab hu hp hcurv ha hb x hx hy
      have hprod : (x-a)*(b-x) ≤ (b-a)^2/4 := by nlinarith [sq_nonneg (2*x-a-b)]
      have hsmall : u x ≤ theta*M := by
        calc
          _ ≤ (w^2*M)/2*(x-a)*(b-x) := hpar
          _ = (w^2*M)/2*((x-a)*(b-x)) := by ring
          _ ≤ (w^2*M)/2*((b-a)^2/4) := mul_le_mul_of_nonneg_left hprod (by positivity)
          _ = theta*M := by dsimp [theta]; ring
      have hdec := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr ht1.le)
      change delta ≤ (1-theta)*M at hdec
      rw [Nat.cast_succ]
      dsimp [M] at hsmall hdec
      nlinarith only [hsmall,hdec]
  obtain ⟨n,hn'⟩ := spectral_real_nat_upper (B/delta)
  have hb' := (div_lt_iff₀ hd).mp hn'
  have hc := hbound n x0 hx0 hx1
  nlinarith only [hb',hc,hpos]

end CampaignII
#print axioms CampaignII.spectral_wronskian_increment
#print axioms CampaignII.spectral_wronskian_integral
#print axioms CampaignII.spectral_wronskian_constant
#print axioms CampaignII.spectral_shift_orthogonality
#print axioms CampaignII.spectral_ode_proportional
#print axioms CampaignII.spectral_common_boundary_wronskian_zero
#print axioms CampaignII.spectral_separated_orthogonality
#print axioms CampaignII.spectral_separated_simplicity
#print axioms CampaignII.spectral_increment_monotone
#print axioms CampaignII.spectral_increment_convex_chord
#print axioms CampaignII.spectral_parabola_increment
#print axioms CampaignII.spectral_parabola_slope_increment
#print axioms CampaignII.spectral_dirichlet_parabola_upper
#print axioms CampaignII.spectral_nodal_length_lower
#check CampaignII.spectral_nodal_length_lower
#check CampaignII.spectral_separated_orthogonality
#check CampaignII.spectral_separated_simplicity
