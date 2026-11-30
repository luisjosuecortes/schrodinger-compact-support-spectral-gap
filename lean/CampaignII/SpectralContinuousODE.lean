import CampaignII.SpectralTailRiemann

/-! Genuine continuous ODE uniqueness and an energy obstruction for Robin
boundary data, proved in the tagged-partition Riemann framework. The
uniform first-order increment assumptions are explicit. No operator
domain, measurable-potential theory, or Mathlib integral equivalence
is asserted. -/
namespace CampaignII
open Finset
open scoped BigOperators

theorem spectral_increment_restrict (F f : ℝ → ℝ) (a b c d : ℝ)
    (hac : a ≤ c) (hdb : d ≤ b)
    (h : SpectralUniformIncrement F f a b) :
    SpectralUniformIncrement F f c d := by
  intro eps he
  obtain ⟨delta,hd,hinc⟩ := h eps he
  exact ⟨delta,hd,fun u z v hu huz hzv hv hs =>
    hinc u z v (hac.trans hu) huz hzv (hv.trans hdb) hs⟩

theorem spectral_riemann_mono (f g : ℝ → ℝ) (a b I J : ℝ)
    (hab : a ≤ b) (hf : HasSpectralRiemannIntegral f a b I)
    (hg : HasSpectralRiemannIntegral g a b J)
    (hle : ∀ x, a ≤ x → x ≤ b → f x ≤ g x) : I ≤ J := by
  by_contra! hn
  let eps := (I-J)/2
  have he : 0 < eps := by dsimp [eps]; linarith
  obtain ⟨df,hdf,hf'⟩ := hf eps he
  obtain ⟨dg,hdg,hg'⟩ := hg eps he
  obtain ⟨p,hp⟩ := spectral_fine_partition a b (min df dg) hab (lt_min hdf hdg)
  have h1 := abs_lt.mp (hf' p (fun i hi => (hp i hi).trans_le (min_le_left _ _)))
  have h2 := abs_lt.mp (hg' p (fun i hi => (hp i hi).trans_le (min_le_right _ _)))
  have hs : p.riemannSum f ≤ p.riemannSum g := by
    unfold SpectralTaggedPartition.riemannSum
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have ha : a ≤ p.tag i := by
      calc
        a = p.point 0 := p.first.symm
        _ ≤ p.point i := p.monotone_point (Nat.zero_le i)
        _ ≤ p.tag i := (p.tag_between i hi').1
    have hb : p.tag i ≤ b := by
      calc
        p.tag i ≤ p.point (i+1) := (p.tag_between i hi').2
        _ ≤ p.point p.n := p.monotone_point (Nat.succ_le_of_lt hi')
        _ = b := p.last
    exact mul_le_mul_of_nonneg_right (hle _ ha hb) (p.width_nonneg i)
  dsimp [eps] at h1 h2
  linarith [h1.1,h2.2]

/-- The true integral of a bounded derivative gives a global endpoint
increment estimate, even when the original mesh estimate is only local. -/
theorem spectral_increment_endpoint_bound (F f : ℝ → ℝ) (a b M : ℝ)
    (hab : a ≤ b) (h : SpectralUniformIncrement F f a b)
    (hbd : ∀ x, a ≤ x → x ≤ b → |f x| ≤ M) :
    |F b-F a| ≤ M*(b-a) := by
  have hi := spectral_riemann_ftc F f a b hab h
  have hlo := spectral_riemann_mono (fun _ => -M) f a b (-M*(b-a)) _
    hab (spectral_riemann_constant a b (-M)) hi
    (fun x ha hb => (abs_le.mp (hbd x ha hb)).1)
  have hhi := spectral_riemann_mono f (fun _ => M) a b _ (M*(b-a))
    hab hi (spectral_riemann_constant a b M)
    (fun x ha hb => (abs_le.mp (hbd x ha hb)).2)
  exact abs_le.mpr ⟨by linarith,hhi⟩

/-- Local uniqueness of the zero solution. Shrinking a uniform bound
repeatedly on a short real interval replaces an exponential Gronwall
estimate, so no exponential or topology imports are required. -/
theorem spectral_ode_zero_short (u p q : ℝ → ℝ) (a b C B : ℝ)
    (hab : a ≤ b) (hC : 1 ≤ C) (hB : 0 ≤ B)
    (hlen : b-a ≤ 1/(2*C))
    (hu : SpectralUniformIncrement u p a b)
    (hp : SpectralUniformIncrement p (fun x => q x*u x) a b)
    (hbd : ∀ x, a ≤ x → x ≤ b → |u x| ≤ B ∧ |p x| ≤ B ∧ |q x| ≤ C)
    (hua : u a = 0) (hpa : p a = 0) :
    ∀ x, a ≤ x → x ≤ b → u x = 0 ∧ p x = 0 := by
  have hC0 : 0 < C := by linarith
  have hC2 : 0 < 2*C := by positivity
  have hlen' : (b-a)*(2*C) ≤ 1 := (le_div_iff₀ hC2).mp hlen
  have hhalf : b-a ≤ 1/2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hC)]
  have hbound : ∀ n : ℕ, ∀ x, a ≤ x → x ≤ b →
      |u x| ≤ B/((n:ℝ)+1) ∧ |p x| ≤ B/((n:ℝ)+1) := by
    intro n
    induction n with
    | zero =>
      intro x ha hb
      simpa using And.intro (hbd x ha hb).1 (hbd x ha hb).2.1
    | succ n ih =>
      intro x hax hxb
      let M := B/((n:ℝ)+1)
      have hn : 0 < (n:ℝ)+1 := by positivity
      have hn2 : 0 < (n:ℝ)+2 := by positivity
      have hM : 0 ≤ M := div_nonneg hB hn.le
      have hu' := spectral_increment_restrict u p a b a x le_rfl hxb hu
      have hp' := spectral_increment_restrict p (fun y => q y*u y) a b a x le_rfl hxb hp
      have h1 := spectral_increment_endpoint_bound u p a x M hax hu'
        (fun y hy hyy => (ih y hy (hyy.trans hxb)).2)
      have h2 := spectral_increment_endpoint_bound p (fun y => q y*u y) a x (C*M) hax hp'
        (fun y hy hyy => by
          rw [abs_mul]
          exact mul_le_mul (hbd y hy (hyy.trans hxb)).2.2
            (ih y hy (hyy.trans hxb)).1 (abs_nonneg _) hC0.le)
      rw [hua,sub_zero] at h1
      rw [hpa,sub_zero] at h2
      have h1' : |u x| ≤ M/2 := by
        have h := mul_le_mul_of_nonneg_left (show x-a ≤ 1/2 by linarith) hM
        linarith
      have hCx : C*(x-a) ≤ 1/2 := by
        have h := mul_le_mul_of_nonneg_left (show x-a ≤ b-a by linarith) hC0.le
        linarith [show (b-a)*(2*C) = 2*(C*(b-a)) by ring]
      have h2' : |p x| ≤ M/2 := by
        have h := mul_le_mul_of_nonneg_left hCx hM
        nlinarith only [h2,h]
      have hnext : M/2 ≤ B/((n:ℝ)+2) := by
        dsimp [M]
        rw [div_div]
        apply (div_le_div_iff₀ (by positivity : 0 < ((n:ℝ)+1)*2) hn2).mpr
        nlinarith [mul_nonneg hB (show (0:ℝ) ≤ n by positivity)]
      rw [Nat.cast_succ, show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
      exact ⟨h1'.trans hnext,h2'.trans hnext⟩
  intro x hax hxb
  have hz (z : ℝ) (h : ∀ n : ℕ, |z| ≤ B/((n:ℝ)+1)) : z=0 := by
    by_cases hz0 : z=0
    · exact hz0
    · exfalso
      have hpz : 0 < |z| := abs_pos.mpr hz0
      obtain ⟨n,hn⟩ := spectral_real_nat_upper (B/|z|)
      have hn' : B < (n:ℝ)*|z| := (div_lt_iff₀ hpz).mp hn
      have hle := (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp (h n)
      nlinarith
  exact ⟨hz _ (fun n => (hbound n x hax hxb).1),
    hz _ (fun n => (hbound n x hax hxb).2)⟩

/-- Propagation across finitely many real subintervals. The conclusion is
about the actual functions at every point, not a discrete approximation. -/
theorem spectral_ode_zero_solution (u p q : ℝ → ℝ) (a b C B : ℝ)
    (hab : a ≤ b) (hC : 1 ≤ C) (hB : 0 ≤ B)
    (hu : SpectralUniformIncrement u p a b)
    (hp : SpectralUniformIncrement p (fun x => q x*u x) a b)
    (hbd : ∀ x, a ≤ x → x ≤ b → |u x| ≤ B ∧ |p x| ≤ B ∧ |q x| ≤ C)
    (hua : u a = 0) (hpa : p a = 0) :
    ∀ x, a ≤ x → x ≤ b → u x = 0 ∧ p x = 0 := by
  intro x hax hxb
  have hC0 : 0 < C := by linarith
  obtain ⟨P,hP⟩ := spectral_fine_partition a x (1/(2*C)) hax (by positivity)
  have hstep : ∀ i ≤ P.n, u (P.point i)=0 ∧ p (P.point i)=0 := by
    intro i
    induction i with
    | zero => intro _; rw [P.first]; exact ⟨hua,hpa⟩
    | succ i ih =>
      intro hi
      have hi' : i < P.n := hi
      have h0 := ih (Nat.le_of_succ_le hi)
      have hleft : a ≤ P.point i := by
        calc
          a = P.point 0 := P.first.symm
          _ ≤ P.point i := P.monotone_point (Nat.zero_le _)
      have hright : P.point (i+1) ≤ b := by
        calc
          _ ≤ P.point P.n := P.monotone_point hi
          _ = x := P.last
          _ ≤ b := hxb
      have horder := P.monotone_point (Nat.le_succ i)
      have hlen : P.point (i+1)-P.point i ≤ 1/(2*C) := (hP i hi').le
      exact spectral_ode_zero_short u p q _ _ C B horder hC hB hlen
        (spectral_increment_restrict u p a b _ _ hleft hright hu)
        (spectral_increment_restrict p (fun y => q y*u y) a b _ _ hleft hright hp)
        (fun y hy hy' => hbd y (hleft.trans hy) (hy'.trans hright))
        h0.1 h0.2 _ horder le_rfl
  simpa only [P.last] using hstep P.n le_rfl

/-- Energy identity for a variable real coefficient q=V+kappa². -/
theorem spectral_ode_energy (u p q : ℝ → ℝ) (a b B : ℝ)
    (hab : a ≤ b) (hB : 0 ≤ B)
    (hu : SpectralUniformIncrement u p a b)
    (hp : SpectralUniformIncrement p (fun x => q x*u x) a b)
    (hbd : ∀ x, a ≤ x → x ≤ b → |u x| ≤ B ∧ |p x| ≤ B ∧ |q x*u x| ≤ B) :
    HasSpectralRiemannIntegral (fun x => (p x)^2+q x*(u x)^2)
      a b (u b*p b-u a*p a) := by
  have hprod := spectral_increment_product u p p (fun x => q x*u x) a b B hB hu hp
    (fun x hx hy => ⟨(hbd x hx hy).1,(hbd x hx hy).2.1,
      (hbd x hx hy).2.1,(hbd x hx hy).2.2⟩)
  apply spectral_riemann_ftc (fun x => u x*p x) _ a b hab
  apply spectral_increment_congr _ _ _ a b hprod
  intro x _ _
  ring

/-- With positive left and nonnegative right outward Robin parameters,
a nonnegative q cannot support a nonzero solution of u''=q u.
This is a continuous ODE exclusion, not a statement about a separately
constructed self-adjoint operator. -/
theorem spectral_ode_robin_nonnegative_exclusion (u p q : ℝ → ℝ)
    (a b C B hL hR : ℝ) (hab : a ≤ b) (hC : 1 ≤ C) (hB : 0 ≤ B)
    (hLpos : 0 < hL) (hRnonneg : 0 ≤ hR)
    (hu : SpectralUniformIncrement u p a b)
    (hp : SpectralUniformIncrement p (fun x => q x*u x) a b)
    (hbd : ∀ x, a ≤ x → x ≤ b → |u x| ≤ B ∧ |p x| ≤ B ∧ |q x| ≤ C)
    (hq : ∀ x, a ≤ x → x ≤ b → 0 ≤ q x)
    (hleft : p a = hL*u a) (hright : p b = -hR*u b) :
    ∀ x, a ≤ x → x ≤ b → u x=0 ∧ p x=0 := by
  have hC0 : 0 ≤ C := by linarith
  have hBB : B ≤ C*B := by nlinarith [mul_nonneg (sub_nonneg.mpr hC) hB]
  have hCB : 0 ≤ C*B := mul_nonneg hC0 hB
  have hbounded : ∀ x, a ≤ x → x ≤ b →
      |u x| ≤ C*B ∧ |p x| ≤ C*B ∧ |q x*u x| ≤ C*B := by
    intro x hx hy
    refine ⟨(hbd x hx hy).1.trans hBB,(hbd x hx hy).2.1.trans hBB,?_⟩
    rw [abs_mul]
    exact mul_le_mul (hbd x hx hy).2.2 (hbd x hx hy).1 (abs_nonneg _) hC0
  have hi := spectral_ode_energy u p q a b (C*B) hab hCB hu hp hbounded
  have h0 : HasSpectralRiemannIntegral (fun _ => (0:ℝ)) a b 0 := by
    simpa using spectral_riemann_constant a b 0
  have hnon := spectral_riemann_mono (fun _ => (0:ℝ))
    (fun x => (p x)^2+q x*(u x)^2) a b 0 _ hab h0 hi
    (fun x hx hy => add_nonneg (sq_nonneg _) (mul_nonneg (hq x hx hy) (sq_nonneg _)))
  rw [hleft,hright] at hnon
  have hr := mul_nonneg hRnonneg (sq_nonneg (u b))
  have hua : u a=0 := by
    by_cases hn : u a=0
    · exact hn
    · exfalso
      have hl := mul_pos hLpos (sq_pos_of_ne_zero hn)
      nlinarith only [hnon,hr,hl]
  exact spectral_ode_zero_solution u p q a b C B hab hC hB hu hp hbd hua
    (by rw [hleft,hua,mul_zero])

end CampaignII
#print axioms CampaignII.spectral_increment_restrict
#print axioms CampaignII.spectral_riemann_mono
#print axioms CampaignII.spectral_increment_endpoint_bound
#print axioms CampaignII.spectral_ode_zero_short
#print axioms CampaignII.spectral_ode_zero_solution
#print axioms CampaignII.spectral_ode_energy
#print axioms CampaignII.spectral_ode_robin_nonnegative_exclusion
