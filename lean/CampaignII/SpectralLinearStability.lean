import CampaignII.SpectralPicardExistence

/-! Quantitative stability of actual continuous two-state systems with
two independent forcing terms. The row bound and interval subdivision
give explicit uniform estimates without exponential or topology imports. -/
namespace CampaignII

private theorem spectral_abs_add_increment (u v : ℝ) : |u| ≤ |u-v|+|v| := by
  calc
    _ = |(u-v)+v| := by rw [sub_add_cancel]
    _ ≤ _ := abs_add _ _

/-- Absolute row-sum bound, with a bounded forcing term. -/
theorem spectral_linear_row_force_bound (A B u p f M K T : ℝ)
    (hK : 0≤K) (hu : |u|≤K) (hp : |p|≤K)
    (hrow : |A|+|B|≤M) (hf : |f|≤T) :
    |A*u+B*p+f|≤M*K+T := by
  calc
    _ ≤ |A*u+B*p|+|f| := abs_add _ _
    _ ≤ (|A*u|+|B*p|)+|f| := add_le_add_right (abs_add _ _) _
    _ = |A| * |u| + |B| * |p| + |f| := by rw [abs_mul,abs_mul]
    _ ≤ |A| * K + |B| * K + T :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg A))
        (mul_le_mul_of_nonneg_left hp (abs_nonneg B))) hf
    _ = (|A|+|B|)*K+T := by ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hrow hK) _

/-- An exact short-interval estimate for the two forced increment
equations. It includes both zero-length intervals and zero row bound. -/
theorem spectral_linear_forced_short (A B C D f g u p : ℝ → ℝ)
    (a b M R T : ℝ) (hab : a≤b) (hM : 0≤M)
    (hR : 0≤R) (hT : 0≤T) (hlen : M*(b-a)≤1/2)
    (hu : SpectralUniformIncrement u (fun x => A x*u x+B x*p x+f x) a b)
    (hp : SpectralUniformIncrement p (fun x => C x*u x+D x*p x+g x) a b)
    (hrow : ∀ x, a≤x → x≤b → |A x|+|B x|≤M ∧ |C x|+|D x|≤M)
    (hforce : ∀ x, a≤x → x≤b → |f x|≤T ∧ |g x|≤T)
    (hinitu : |u a|≤R) (hinitp : |p a|≤R) :
    ∀ x, a≤x → x≤b → |u x|≤2*(R+T*(b-a)) ∧ |p x|≤2*(R+T*(b-a)) := by
  obtain ⟨Bu,hBu,hub⟩ := spectral_uniform_continuous_bounded u a b hab
    (spectral_increment_primitive_uc _ _ a b hab hu)
  obtain ⟨Bp,hBp,hpb⟩ := spectral_uniform_continuous_bounded p a b hab
    (spectral_increment_primitive_uc _ _ a b hab hp)
  let H := Bu+Bp
  have hH : 0≤H := by dsimp [H]; linarith
  have hbound (x : ℝ) (hx : a≤x) (hy : x≤b) : |u x|≤H ∧ |p x|≤H := by
    dsimp [H]
    exact ⟨by linarith [hub x hx hy],by linarith [hpb x hx hy]⟩
  let K := 2*(R+T*(b-a))
  have hK : 0≤K := by
    dsimp [K]
    exact mul_nonneg (by norm_num) (add_nonneg hR (mul_nonneg hT (sub_nonneg.mpr hab)))
  have hstep (J : ℝ) (hJ : 0≤J)
      (hj : ∀ x, a≤x → x≤b → |u x|≤J ∧ |p x|≤J) :
      ∀ x, a≤x → x≤b → |u x|≤R+T*(b-a)+J/2 ∧ |p x|≤R+T*(b-a)+J/2 := by
    intro x hx hy
    have h1 := spectral_increment_endpoint_bound _ _ a x (M*J+T) hx
      (spectral_increment_restrict _ _ a b a x le_rfl hy hu)
      (fun y ha hb => spectral_linear_row_force_bound _ _ _ _ _ _ _ _ hJ
        (hj y ha (hb.trans hy)).1 (hj y ha (hb.trans hy)).2
        (hrow y ha (hb.trans hy)).1 (hforce y ha (hb.trans hy)).1)
    have h2 := spectral_increment_endpoint_bound _ _ a x (M*J+T) hx
      (spectral_increment_restrict _ _ a b a x le_rfl hy hp)
      (fun y ha hb => spectral_linear_row_force_bound _ _ _ _ _ _ _ _ hJ
        (hj y ha (hb.trans hy)).1 (hj y ha (hb.trans hy)).2
        (hrow y ha (hb.trans hy)).2 (hforce y ha (hb.trans hy)).2)
    have hm := (mul_le_mul_of_nonneg_left (show x-a≤b-a by linarith) hM).trans hlen
    have hm' := mul_le_mul_of_nonneg_right hm hJ
    have ht := mul_le_mul_of_nonneg_left (show x-a≤b-a by linarith) hT
    have hbnd : (M*J+T)*(x-a)≤J/2+T*(b-a) := by nlinarith only [hm',ht]
    exact ⟨by linarith [spectral_abs_add_increment (u x) (u a)],
      by linarith [spectral_abs_add_increment (p x) (p a)]⟩
  have hiter : ∀ n : ℕ, ∀ x, a≤x → x≤b →
      |u x|≤K+H*(1/2:ℝ)^n ∧ |p x|≤K+H*(1/2:ℝ)^n := by
    intro n
    induction n with
    | zero =>
      intro x hx hy
      obtain ⟨h1,h2⟩ := hbound x hx hy
      simp only [pow_zero,mul_one]
      exact ⟨by linarith,by linarith⟩
    | succ n ih =>
      intro x hx hy
      have hJ : 0≤K+H*(1/2:ℝ)^n := by positivity
      obtain ⟨h1,h2⟩ := hstep _ hJ ih x hx hy
      rw [pow_succ]
      dsimp [K] at h1 h2 ⊢
      exact ⟨by linarith,by linarith⟩
  have hlim (z : ℝ) (hz : ∀ n : ℕ, |z|≤K+H*(1/2:ℝ)^n) : |z|≤K := by
    by_contra hn
    have hpos : 0 < |z|-K := by linarith
    obtain ⟨N,hN⟩ := spectral_half_power_eventually (|z|-K) H hpos hH
    linarith [hz N,hN N le_rfl]
  intro x hx hy
  exact ⟨hlim _ (fun n => (hiter n x hx hy).1),hlim _ (fun n => (hiter n x hx hy).2)⟩

/-- Full-interval forced stability with explicit subdivision count.
The forcing contribution retains the distance from the initial point. -/
theorem spectral_linear_forced_stability (A B C D f g u p : ℝ → ℝ)
    (a b M R T : ℝ) (n : ℕ) (hab : a≤b) (hM : 0≤M)
    (hR : 0≤R) (hT : 0≤T) (hn : 0<n) (hlen : 2*M*(b-a)≤(n:ℝ))
    (hu : SpectralUniformIncrement u (fun x => A x*u x+B x*p x+f x) a b)
    (hp : SpectralUniformIncrement p (fun x => C x*u x+D x*p x+g x) a b)
    (hrow : ∀ x, a≤x → x≤b → |A x|+|B x|≤M ∧ |C x|+|D x|≤M)
    (hforce : ∀ x, a≤x → x≤b → |f x|≤T ∧ |g x|≤T)
    (hinitu : |u a|≤R) (hinitp : |p a|≤R) :
    ∀ x, a≤x → x≤b → |u x|≤(2:ℝ)^n*(R+T*(x-a)) ∧
      |p x|≤(2:ℝ)^n*(R+T*(x-a)) := by
  intro x hax hxb
  have hnR : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  let h := (b-a)/(n:ℝ)
  have hdiv : (n:ℝ)*h=b-a := by dsimp [h]; rw [mul_div_cancel₀ _ hnR.ne']
  have hlenx : x-a≤(n:ℝ)*h := by rw [hdiv]; linarith
  have hMh : M*h≤1/2 := by
    dsimp [h]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hnR).mpr
    linarith
  obtain ⟨P,hPn,hP⟩ := spectral_partition_count a x h n hax hn hlenx
  have hstep : ∀ i≤P.n,
      |u (P.point i)|≤(2:ℝ)^i*(R+T*(P.point i-a)) ∧
      |p (P.point i)|≤(2:ℝ)^i*(R+T*(P.point i-a)) := by
    intro i
    induction i with
    | zero => intro _; rw [P.first]; simpa using And.intro hinitu hinitp
    | succ i ih =>
      intro hi
      have hleft : a≤P.point i := calc
        a = P.point 0 := P.first.symm
        _ ≤ _ := P.monotone_point (Nat.zero_le i)
      have hright : P.point (i+1)≤b := calc
        _ ≤ P.point P.n := P.monotone_point hi
        _ = x := P.last
        _ ≤ b := hxb
      have ho := P.monotone_point (Nat.le_succ i)
      have hlocal : M*(P.point (i+1)-P.point i)≤1/2 :=
        (mul_le_mul_of_nonneg_left (hP i hi) hM).trans hMh
      let J := (2:ℝ)^i*(R+T*(P.point i-a))
      have hJ : 0≤J := by
        dsimp [J]
        exact mul_nonneg (by positivity) (add_nonneg hR (mul_nonneg hT (sub_nonneg.mpr hleft)))
      obtain ⟨h1,h2⟩ := ih (Nat.le_of_succ_le hi)
      have hnxt := spectral_linear_forced_short A B C D f g u p
        (P.point i) (P.point (i+1)) M J T ho hM hJ hT hlocal
        (spectral_increment_restrict _ _ a b _ _ hleft hright hu)
        (spectral_increment_restrict _ _ a b _ _ hleft hright hp)
        (fun y ha hb => hrow y (hleft.trans ha) (hb.trans hright))
        (fun y ha hb => hforce y (hleft.trans ha) (hb.trans hright))
        h1 h2 _ ho le_rfl
      have hpow : (1:ℝ)≤(2:ℝ)^i := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
      have hmul := mul_le_mul_of_nonneg_right hpow
        (mul_nonneg hT (sub_nonneg.mpr ho))
      have hc : 2*(J+T*(P.point (i+1)-P.point i))≤
          (2:ℝ)^(i+1)*(R+T*(P.point (i+1)-a)) := by
        rw [pow_succ]
        dsimp [J]
        nlinarith only [hmul]
      exact ⟨hnxt.1.trans hc,hnxt.2.trans hc⟩
  have hf := hstep P.n le_rfl
  rw [P.last,hPn] at hf
  exact hf

/-- Explicit growth bound for a homogeneous matrix system. -/
theorem spectral_linear_homogeneous_bound (A B C D u p : ℝ → ℝ)
    (a b M R : ℝ) (n : ℕ) (hab : a≤b) (hM : 0≤M) (hR : 0≤R)
    (hn : 0<n) (hlen : 2*M*(b-a)≤(n:ℝ))
    (hu : SpectralUniformIncrement u (fun x => A x*u x+B x*p x) a b)
    (hp : SpectralUniformIncrement p (fun x => C x*u x+D x*p x) a b)
    (hrow : ∀ x, a≤x → x≤b → |A x|+|B x|≤M ∧ |C x|+|D x|≤M)
    (hinitu : |u a|≤R) (hinitp : |p a|≤R) :
    ∀ x, a≤x → x≤b → |u x|≤(2:ℝ)^n*R ∧ |p x|≤(2:ℝ)^n*R := by
  simpa only [zero_mul,add_zero] using spectral_linear_forced_stability
    A B C D (fun _ => 0) (fun _ => 0) u p a b M R 0 n hab hM hR le_rfl hn hlen
    (by simpa only [add_zero] using hu) (by simpa only [add_zero] using hp)
    hrow (fun _ _ _ => by simp) hinitu hinitp

/-- Stability with respect to both initial states and matrix coefficients.
The matrix discrepancy is measured by the absolute row sums. -/
theorem spectral_linear_coefficient_stability
    (A B C D A' B' C' D' u p v r : ℝ → ℝ)
    (a b M R S δ : ℝ) (n : ℕ) (hab : a≤b) (hM : 0≤M)
    (hR : 0≤R) (hS : 0≤S) (hδ : 0≤δ) (hn : 0<n)
    (hlen : 2*M*(b-a)≤(n:ℝ))
    (hu : SpectralUniformIncrement u (fun x => A x*u x+B x*p x) a b)
    (hp : SpectralUniformIncrement p (fun x => C x*u x+D x*p x) a b)
    (hv : SpectralUniformIncrement v (fun x => A' x*v x+B' x*r x) a b)
    (hr : SpectralUniformIncrement r (fun x => C' x*v x+D' x*r x) a b)
    (hrow : ∀ x, a≤x → x≤b → |A x|+|B x|≤M ∧ |C x|+|D x|≤M)
    (hrow' : ∀ x, a≤x → x≤b → |A' x|+|B' x|≤M ∧ |C' x|+|D' x|≤M)
    (hdiff : ∀ x, a≤x → x≤b →
      |A x-A' x|+|B x-B' x|≤δ ∧ |C x-C' x|+|D x-D' x|≤δ)
    (hinitu : |u a-v a|≤S) (hinitp : |p a-r a|≤S)
    (hinitv : |v a|≤R) (hinitr : |r a|≤R) :
    ∀ x, a≤x → x≤b → |u x-v x|≤(2:ℝ)^n*(S+δ*((2:ℝ)^n*R)*(x-a)) ∧
      |p x-r x|≤(2:ℝ)^n*(S+δ*((2:ℝ)^n*R)*(x-a)) := by
  have hvr := spectral_linear_homogeneous_bound A' B' C' D' v r
    a b M R n hab hM hR hn hlen hv hr hrow' hinitv hinitr
  let H := (2:ℝ)^n*R
  have hH : 0≤H := by dsimp [H]; positivity
  let f := fun x => (A x-A' x)*v x+(B x-B' x)*r x
  let g := fun x => (C x-C' x)*v x+(D x-D' x)*r x
  have hU : SpectralUniformIncrement (fun x => u x-v x)
      (fun x => A x*(u x-v x)+B x*(p x-r x)+f x) a b := by
    apply spectral_increment_congr _ _ _ a b (spectral_increment_subtract _ _ _ _ a b hu hv)
    intro x _ _
    dsimp [f]; ring
  have hP : SpectralUniformIncrement (fun x => p x-r x)
      (fun x => C x*(u x-v x)+D x*(p x-r x)+g x) a b := by
    apply spectral_increment_congr _ _ _ a b (spectral_increment_subtract _ _ _ _ a b hp hr)
    intro x _ _
    dsimp [g]; ring
  have hforcing (x : ℝ) (hx : a≤x) (hy : x≤b) : |f x|≤δ*H ∧ |g x|≤δ*H := by
    have h1 := hvr x hx hy
    have h2 := hdiff x hx hy
    refine ⟨?_,?_⟩
    · simpa only [f,add_zero] using spectral_linear_row_force_bound
        (A x-A' x) (B x-B' x) (v x) (r x) 0 δ H 0 hH h1.1 h1.2 h2.1 (by simp)
    · simpa only [g,add_zero] using spectral_linear_row_force_bound
        (C x-C' x) (D x-D' x) (v x) (r x) 0 δ H 0 hH h1.1 h1.2 h2.2 (by simp)
  exact spectral_linear_forced_stability A B C D f g (fun x => u x-v x)
    (fun x => p x-r x) a b M S (δ*H) n hab hM hS (mul_nonneg hδ hH)
    hn hlen hU hP hrow hforcing hinitu hinitp

end CampaignII

#print axioms CampaignII.spectral_linear_row_force_bound
#print axioms CampaignII.spectral_linear_forced_short
#print axioms CampaignII.spectral_linear_forced_stability
#print axioms CampaignII.spectral_linear_homogeneous_bound
#print axioms CampaignII.spectral_linear_coefficient_stability
