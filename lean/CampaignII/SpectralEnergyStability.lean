import CampaignII.SpectralIncrementClassical

/-! Uniform stability of actual real ODE solutions in the all-tag
increment framework. The finite subdivision is used only to propagate
exact interval estimates, never to approximate a solution. -/
namespace CampaignII

/-- An equally spaced subdivision with a prescribed positive number
of intervals; the mesh bound is non-strict. -/
theorem spectral_partition_count (a b d : ℝ) (n : ℕ)
    (hab : a ≤ b) (hn : 0 < n) (hlen : b-a ≤ (n : ℝ)*d) :
    ∃ P : SpectralTaggedPartition a b, P.n = n ∧
      ∀ i < P.n, P.width i ≤ d := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let h : ℝ := (b-a)/(n : ℝ)
  have hh : 0 ≤ h := div_nonneg (sub_nonneg.mpr hab) hnR.le
  have hhsmall : h ≤ d := by
    dsimp [h]
    apply (div_le_iff₀ hnR).2
    simpa only [mul_comm] using hlen
  let P : SpectralTaggedPartition a b :=
    { n := n
      point := fun i => a+(i : ℝ)*h
      tag := fun i => a+(i : ℝ)*h
      monotone_point := fun i j hij =>
        add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hh) a
      first := by simp
      last := by
        dsimp [h]
        rw [mul_div_cancel₀ _ (ne_of_gt hnR)]
        ring
      tag_between := fun i _ => ⟨le_rfl,
        add_le_add_left (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Nat.le_succ i)) hh) a⟩ }
  refine ⟨P,rfl,?_⟩
  intro i _
  have hwidth : P.width i = h := by
    dsimp [P,SpectralTaggedPartition.width]
    rw [Nat.cast_succ]
    ring
  rw [hwidth]
  exact hhsmall

/-- Uniform continuity on a bounded real interval implies boundedness,
using only the existing Archimedean and equal-subdivision API. -/
theorem spectral_uniform_continuous_bounded (f : ℝ → ℝ) (a b : ℝ)
    (hab : a ≤ b) (hf : SpectralUniformContinuousOn f a b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, a ≤ x → x ≤ b → |f x| ≤ B := by
  obtain ⟨d,hd,hmod⟩ := hf 1 (by norm_num)
  obtain ⟨n,hn⟩ := spectral_real_nat_upper ((b-a)/d)
  have hnR : 0 < (n : ℝ) :=
    lt_of_le_of_lt (div_nonneg (sub_nonneg.mpr hab) hd.le) hn
  have hnN : 0 < n := Nat.cast_pos.mp hnR
  have hlen : b-a < (n : ℝ)*d := (div_lt_iff₀ hd).mp hn
  refine ⟨|f a|+(n : ℝ),by positivity,?_⟩
  intro x hax hxb
  have hlen' : x-a < (n : ℝ)*d := by linarith
  let h : ℝ := (x-a)/(n : ℝ)
  have hh : h < d := (div_lt_iff₀ hnR).mpr (by simpa only [mul_comm] using hlen')
  have hh0 : 0 ≤ h := div_nonneg (sub_nonneg.mpr hax) hnR.le
  have heq : (n : ℝ)*h=x-a := by
    dsimp [h]
    rw [mul_div_cancel₀ _ (ne_of_gt hnR)]
  obtain ⟨P,hPn,hP⟩ := spectral_partition_count a x h n hax hnN (by rw [heq])
  have hstep : ∀ i ≤ P.n, |f (P.point i)| ≤ |f a|+(i : ℝ) := by
    intro i
    induction i with
    | zero => intro _; rw [P.first]; simp
    | succ i ih =>
      intro hi
      have hi0 : i < P.n := hi
      have hp := ih (Nat.le_of_succ_le hi)
      have hl : a ≤ P.point i := by
        calc
          a = P.point 0 := P.first.symm
          _ ≤ P.point i := P.monotone_point (Nat.zero_le i)
      have hr : P.point (i+1) ≤ b := by
        calc
          P.point (i+1) ≤ P.point P.n := P.monotone_point hi
          _ = x := P.last
          _ ≤ b := hxb
      have ho := P.monotone_point (Nat.le_succ i)
      have hgap : |P.point (i+1)-P.point i| < d := by
        rw [abs_of_nonneg (sub_nonneg.mpr ho)]
        exact (hP i hi0).trans_lt hh
      have hlocal := hmod (P.point i) (P.point (i+1)) hl (ho.trans hr)
        (hl.trans ho) hr hgap
      have htri : |f (P.point (i+1))| ≤
          |f (P.point (i+1))-f (P.point i)|+|f (P.point i)| := by
        calc
          _ = |(f (P.point (i+1))-f (P.point i))+f (P.point i)| := by
            rw [sub_add_cancel]
          _ ≤ _ := abs_add _ _
      rw [Nat.cast_succ]
      linarith
  have hfin := hstep P.n le_rfl
  rw [P.last,hPn] at hfin
  exact hfin

/-- Any all-tag increment pair admits a common finite bound. -/
theorem spectral_increment_pair_bounded (u p : ℝ → ℝ) (a b : ℝ)
    (hab : a ≤ b) (hu : SpectralUniformIncrement u p a b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, a ≤ x → x ≤ b →
      |u x| ≤ B ∧ |p x| ≤ B := by
  obtain ⟨M,hM,hp⟩ := spectral_uniform_continuous_bounded p a b hab
    (spectral_increment_derivative_uniform_continuous u p a b hu)
  let B := |u a|+M*(b-a)+M
  have hprod : 0 ≤ M*(b-a) := mul_nonneg hM (sub_nonneg.mpr hab)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  intro x hax hxb
  have hdiff := spectral_increment_endpoint_bound u p a x M hax
    (spectral_increment_restrict u p a b a x le_rfl hxb hu)
    (fun y hy hyx => hp y hy (hyx.trans hxb))
  have hmul := mul_le_mul_of_nonneg_left (show x-a ≤ b-a by linarith) hM
  have htri : |u x| ≤ |u x-u a|+|u a| := by
    calc
      _ = |(u x-u a)+u a| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add _ _
  dsimp [B]
  exact ⟨by linarith,by linarith [hp x hax hxb,abs_nonneg (u a)]⟩

/-- A genuine interval estimate for an inhomogeneous two-component
system. The auxiliary bound B disappears from the conclusion. -/
theorem spectral_ode_forced_short (u p q f : ℝ → ℝ)
    (a b C B D T : ℝ)
    (hab : a ≤ b) (hC : 1 ≤ C) (hB : 0 ≤ B)
    (hD : 0 ≤ D) (hT : 0 ≤ T) (hlen : C*(b-a) ≤ 1/2)
    (hu : SpectralUniformIncrement u p a b)
    (hp : SpectralUniformIncrement p (fun x => q x*u x+f x) a b)
    (hbd : ∀ x, a ≤ x → x ≤ b →
      |u x| ≤ B ∧ |p x| ≤ B ∧ |q x| ≤ C ∧ |f x| ≤ C*T)
    (hua : |u a| ≤ D) (hpa : |p a| ≤ D) :
    ∀ x, a ≤ x → x ≤ b → |u x| ≤ 2*D+T ∧ |p x| ≤ 2*D+T := by
  have hC0 : 0 ≤ C := by linarith
  have hhalf : b-a ≤ 1/2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hab)]
  have hstep (M : ℝ) (hM : 0 ≤ M)
      (hMbd : ∀ x, a ≤ x → x ≤ b → |u x| ≤ M ∧ |p x| ≤ M) :
      ∀ x, a ≤ x → x ≤ b →
        |u x| ≤ D+(M+T)/2 ∧ |p x| ≤ D+(M+T)/2 := by
    intro x hax hxb
    have hu' := spectral_increment_restrict u p a b a x le_rfl hxb hu
    have hp' := spectral_increment_restrict p (fun y => q y*u y+f y) a b a x le_rfl hxb hp
    have h1 := spectral_increment_endpoint_bound u p a x M hax hu'
      (fun y hy hyx => (hMbd y hy (hyx.trans hxb)).2)
    have h2 := spectral_increment_endpoint_bound p (fun y => q y*u y+f y)
      a x (C*(M+T)) hax hp' (fun y hy hyx => by
        obtain ⟨_,_,hq,hf⟩ := hbd y hy (hyx.trans hxb)
        calc
          _ ≤ |q y*u y|+|f y| := abs_add _ _
          _ ≤ C*M+C*T := by
            rw [abs_mul]
            exact add_le_add (mul_le_mul hq (hMbd y hy (hyx.trans hxb)).1
              (abs_nonneg _) hC0) hf
          _ = _ := by ring)
    have h1' : |u x-u a| ≤ M/2 := by
      have hm := mul_le_mul_of_nonneg_left (show x-a ≤ 1/2 by linarith) hM
      linarith
    have hCx : C*(x-a) ≤ 1/2 :=
      (mul_le_mul_of_nonneg_left (show x-a ≤ b-a by linarith) hC0).trans hlen
    have h2' : |p x-p a| ≤ (M+T)/2 := by
      have hm := mul_le_mul_of_nonneg_right hCx (add_nonneg hM hT)
      calc
        _ ≤ C*(M+T)*(x-a) := h2
        _ = C*(x-a)*(M+T) := by ring
        _ ≤ _ := by linarith
    have hut : |u x| ≤ |u x-u a|+|u a| := by
      calc
        _ = |(u x-u a)+u a| := by rw [sub_add_cancel]
        _ ≤ _ := abs_add _ _
    have hpt : |p x| ≤ |p x-p a|+|p a| := by
      calc
        _ = |(p x-p a)+p a| := by rw [sub_add_cancel]
        _ ≤ _ := abs_add _ _
    exact ⟨by linarith,by linarith⟩
  let K := 2*D+T
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hiter : ∀ n : ℕ, ∀ x, a ≤ x → x ≤ b →
      |u x| ≤ K+B/((n : ℝ)+1) ∧ |p x| ≤ K+B/((n : ℝ)+1) := by
    intro n
    induction n with
    | zero =>
      intro x hx hy
      simp only [Nat.cast_zero,zero_add,div_one]
      exact ⟨by linarith [(hbd x hx hy).1],by linarith [(hbd x hx hy).2.1]⟩
    | succ n ih =>
      let M := K+B/((n : ℝ)+1)
      have hM : 0 ≤ M := by dsimp [M]; positivity
      have hnext : B/((n : ℝ)+1)/2 ≤ B/((n : ℝ)+2) := by
        rw [div_div]
        apply (div_le_div_iff₀ (by positivity : 0 < ((n : ℝ)+1)*2)
          (by positivity : 0 < (n : ℝ)+2)).mpr
        nlinarith [mul_nonneg hB (show (0 : ℝ) ≤ n by positivity)]
      intro x hx hy
      obtain ⟨h1,h2⟩ := hstep M hM ih x hx hy
      rw [Nat.cast_succ,show (n : ℝ)+1+1=(n : ℝ)+2 by ring]
      change |u x| ≤ K+B/((n : ℝ)+2) ∧ |p x| ≤ K+B/((n : ℝ)+2)
      dsimp [M] at h1 h2
      have heq : D+(K+B/((n : ℝ)+1)+T)/2 = K+B/((n : ℝ)+1)/2 := by
        dsimp [K]
        ring
      rw [heq] at h1 h2
      exact ⟨h1.trans (add_le_add_left hnext K),h2.trans (add_le_add_left hnext K)⟩
  have hlim (z : ℝ) (hz : ∀ n : ℕ, |z| ≤ K+B/((n : ℝ)+1)) : |z| ≤ K := by
    by_contra hn
    have hpos : 0 < |z|-K := by linarith
    obtain ⟨n,hn⟩ := spectral_real_nat_upper (B/(|z|-K))
    have hlt := (div_lt_iff₀ hpos).mp hn
    have hle : |z|-K ≤ B/((n : ℝ)+1) := by linarith [hz n]
    have hh := (le_div_iff₀ (by positivity : 0 < (n : ℝ)+1)).mp hle
    nlinarith
  intro x hx hy
  exact ⟨hlim _ (fun n => (hiter n x hx hy).1),
    hlim _ (fun n => (hiter n x hx hy).2)⟩

/-- Quantitative propagation across a fixed number of exact real
intervals. Its input and output are functions on the whole interval. -/
theorem spectral_ode_forced_stability (u p q f : ℝ → ℝ)
    (a b C D T : ℝ) (n : ℕ)
    (hab : a ≤ b) (hC : 1 ≤ C) (hD : 0 ≤ D) (hT : 0 ≤ T)
    (hn : 0 < n) (hlen : 2*C*(b-a) ≤ (n : ℝ))
    (hu : SpectralUniformIncrement u p a b)
    (hp : SpectralUniformIncrement p (fun x => q x*u x+f x) a b)
    (hbd : ∀ x, a ≤ x → x ≤ b → |q x| ≤ C ∧ |f x| ≤ C*T)
    (hua : |u a| ≤ D) (hpa : |p a| ≤ D) :
    ∀ x, a ≤ x → x ≤ b →
      |u x|+T ≤ (2 : ℝ)^n*(D+T) ∧ |p x|+T ≤ (2 : ℝ)^n*(D+T) := by
  have hC0 : 0 < C := by linarith
  obtain ⟨B,hB,hpair⟩ := spectral_increment_pair_bounded u p a b hab hu
  intro x hax hxb
  have hlenx : x-a ≤ (n : ℝ)*(1/(2*C)) := by
    have hmul := mul_le_mul_of_nonneg_left (show x-a ≤ b-a by linarith)
      (show 0 ≤ 2*C by positivity)
    have hdiv : x-a ≤ (n : ℝ)/(2*C) := by
      apply (le_div_iff₀ (show 0 < 2*C by positivity)).mpr
      linarith
    simpa only [mul_one_div] using hdiv
  obtain ⟨P,hPn,hP⟩ := spectral_partition_count a x (1/(2*C)) n hax hn hlenx
  have hstep : ∀ i ≤ P.n,
      |u (P.point i)|+T ≤ (2 : ℝ)^i*(D+T) ∧
      |p (P.point i)|+T ≤ (2 : ℝ)^i*(D+T) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [P.first,pow_zero,one_mul]
      exact ⟨by linarith,by linarith⟩
    | succ i ih =>
      intro hi
      have hi' : i < P.n := hi
      obtain ⟨h0u,h0p⟩ := ih (Nat.le_of_succ_le hi)
      let M := (2 : ℝ)^i*(D+T)-T
      have hM : 0 ≤ M := by
        dsimp [M]
        linarith [abs_nonneg (u (P.point i))]
      have hleft : a ≤ P.point i := by
        calc
          a = P.point 0 := P.first.symm
          _ ≤ P.point i := P.monotone_point (Nat.zero_le _)
      have hright : P.point (i+1) ≤ b := by
        calc
          P.point (i+1) ≤ P.point P.n := P.monotone_point hi
          _ = x := P.last
          _ ≤ b := hxb
      have horder := P.monotone_point (Nat.le_succ i)
      have hlen' : C*(P.point (i+1)-P.point i) ≤ 1/2 := by
        have hh : P.point (i+1)-P.point i ≤ 1/(2*C) := hP i hi'
        have hm := (le_div_iff₀ (show 0 < 2*C by positivity)).mp hh
        nlinarith
      have hnext := spectral_ode_forced_short u p q f _ _ C B M T
        horder hC hB hM hT hlen'
        (spectral_increment_restrict u p a b _ _ hleft hright hu)
        (spectral_increment_restrict p (fun y => q y*u y+f y) a b _ _ hleft hright hp)
        (fun y hy hy' => ⟨(hpair y (hleft.trans hy) (hy'.trans hright)).1,
          (hpair y (hleft.trans hy) (hy'.trans hright)).2,
          (hbd y (hleft.trans hy) (hy'.trans hright)).1,
          (hbd y (hleft.trans hy) (hy'.trans hright)).2⟩)
        (by dsimp [M]; linarith) (by dsimp [M]; linarith) _ horder le_rfl
      rw [pow_succ]
      dsimp [M] at hnext
      obtain ⟨hu',hp'⟩ := hnext
      exact ⟨by linarith,by linarith⟩
  have hfin := hstep P.n le_rfl
  rw [P.last,hPn] at hfin
  exact hfin

/-- A normalized column has a solution-independent uniform bound. -/
theorem spectral_ode_normalized_bound (u p q : ℝ → ℝ)
    (a b C : ℝ) (n : ℕ)
    (hab : a ≤ b) (hC : 1 ≤ C) (hn : 0 < n)
    (hlen : 2*C*(b-a) ≤ (n : ℝ))
    (hu : SpectralUniformIncrement u p a b)
    (hp : SpectralUniformIncrement p (fun x => q x*u x) a b)
    (hq : ∀ x, a ≤ x → x ≤ b → |q x| ≤ C)
    (hua : |u a| ≤ 1) (hpa : |p a| ≤ 1) :
    ∀ x, a ≤ x → x ≤ b → |u x| ≤ (2 : ℝ)^n ∧ |p x| ≤ (2 : ℝ)^n := by
  have hh := spectral_ode_forced_stability u p q (fun _ => 0) a b C 1 0 n
    hab hC (by norm_num) (by norm_num) hn hlen hu
    (by simpa only [add_zero] using hp)
    (fun x hx hy => ⟨hq x hx hy,by simp⟩) hua hpa
  simpa only [add_zero,mul_one] using hh

/-- Uniform perturbation estimate for actual solutions of two different
coefficients, with arbitrary initial discrepancy and normalized second
column. The same subdivision count works for every evaluation point. -/
theorem spectral_ode_coefficient_stability (u p v r q s : ℝ → ℝ)
    (a b C D delta : ℝ) (n : ℕ)
    (hab : a ≤ b) (hC : 1 ≤ C) (hD : 0 ≤ D) (hdelta : 0 ≤ delta)
    (hn : 0 < n) (hlen : 2*C*(b-a) ≤ (n : ℝ))
    (hu : SpectralUniformIncrement u p a b)
    (hp : SpectralUniformIncrement p (fun x => q x*u x) a b)
    (hv : SpectralUniformIncrement v r a b)
    (hr : SpectralUniformIncrement r (fun x => s x*v x) a b)
    (hbd : ∀ x, a ≤ x → x ≤ b →
      |q x| ≤ C ∧ |s x| ≤ C ∧ |q x-s x| ≤ delta)
    (hua : |u a-v a| ≤ D) (hpa : |p a-r a| ≤ D)
    (hva : |v a| ≤ 1) (hra : |r a| ≤ 1) :
    ∀ x, a ≤ x → x ≤ b →
      |u x-v x| ≤ (2 : ℝ)^n*D+((2 : ℝ)^n-1)*((2 : ℝ)^n*delta/C) ∧
      |p x-r x| ≤ (2 : ℝ)^n*D+((2 : ℝ)^n-1)*((2 : ℝ)^n*delta/C) := by
  have hC0 : 0 < C := by linarith
  let T : ℝ := (2 : ℝ)^n*delta/C
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hCT : C*T=(2 : ℝ)^n*delta := by
    dsimp [T]
    rw [mul_comm C,div_mul_cancel₀ _ (ne_of_gt hC0)]
  have hvbound := spectral_ode_normalized_bound v r s a b C n hab hC hn hlen
    hv hr (fun x hx hy => (hbd x hx hy).2.1) hva hra
  have hU := spectral_increment_subtract u v p r a b hu hv
  have hP0 := spectral_increment_subtract p r (fun x => q x*u x)
    (fun x => s x*v x) a b hp hr
  have hP : SpectralUniformIncrement (fun x => p x-r x)
      (fun x => q x*(u x-v x)+(q x-s x)*v x) a b := by
    apply spectral_increment_congr _ _ _ a b hP0
    intro x _ _
    ring
  have hforcing (x : ℝ) (hx : a ≤ x) (hy : x ≤ b) :
      |q x| ≤ C ∧ |(q x-s x)*v x| ≤ C*T := by
    refine ⟨(hbd x hx hy).1,?_⟩
    rw [abs_mul,hCT,mul_comm ((2 : ℝ)^n) delta]
    exact mul_le_mul (hbd x hx hy).2.2 (hvbound x hx hy).1
      (abs_nonneg _) hdelta
  have hh := spectral_ode_forced_stability (fun x => u x-v x)
    (fun x => p x-r x) q (fun x => (q x-s x)*v x) a b C D T n
    hab hC hD hT hn hlen hU hP hforcing hua hpa
  intro x hx hy
  obtain ⟨h1,h2⟩ := hh x hx hy
  change |u x-v x|+T ≤ (2 : ℝ)^n*(D+T) at h1
  change |p x-r x|+T ≤ (2 : ℝ)^n*(D+T) at h2
  have heq : (2 : ℝ)^n*(D+T)-T =
      (2 : ℝ)^n*D+((2 : ℝ)^n-1)*T := by ring
  have ha : |u x-v x| ≤ (2 : ℝ)^n*(D+T)-T := by linarith
  have hb : |p x-r x| ≤ (2 : ℝ)^n*(D+T)-T := by linarith
  rw [heq] at ha hb
  exact ⟨ha,hb⟩

/-- In particular, the two normalized columns at different energies
have the same Lipschitz modulus. Here q=V-E and s=V-E'. -/
theorem spectral_energy_lipschitz (u p v r V : ℝ → ℝ)
    (a b C E E' : ℝ) (n : ℕ)
    (hab : a ≤ b) (hC : 1 ≤ C) (hn : 0 < n)
    (hlen : 2*C*(b-a) ≤ (n : ℝ))
    (hu : SpectralUniformIncrement u p a b)
    (hp : SpectralUniformIncrement p (fun x => (V x-E)*u x) a b)
    (hv : SpectralUniformIncrement v r a b)
    (hr : SpectralUniformIncrement r (fun x => (V x-E')*v x) a b)
    (hbd : ∀ x, a ≤ x → x ≤ b → |V x-E| ≤ C ∧ |V x-E'| ≤ C)
    (hua : u a=v a) (hpa : p a=r a)
    (hva : |v a| ≤ 1) (hra : |r a| ≤ 1) :
    ∀ x, a ≤ x → x ≤ b →
      |u x-v x| ≤ ((2 : ℝ)^n-1)*((2 : ℝ)^n*|E'-E|/C) ∧
      |p x-r x| ≤ ((2 : ℝ)^n-1)*((2 : ℝ)^n*|E'-E|/C) := by
  have hh := spectral_ode_coefficient_stability u p v r (fun x => V x-E)
    (fun x => V x-E') a b C 0 |E'-E| n hab hC le_rfl (abs_nonneg _) hn hlen
    hu hp hv hr
    (fun x hx hy => ⟨(hbd x hx hy).1,(hbd x hx hy).2,by
      rw [show V x-E-(V x-E')=E'-E by ring]⟩)
    (by rw [hua,sub_self,abs_zero]) (by rw [hpa,sub_self,abs_zero]) hva hra
  simpa only [mul_zero,zero_add] using hh

end CampaignII
#print axioms CampaignII.spectral_partition_count
#print axioms CampaignII.spectral_uniform_continuous_bounded
#print axioms CampaignII.spectral_increment_pair_bounded
#print axioms CampaignII.spectral_ode_forced_short
#print axioms CampaignII.spectral_ode_forced_stability
#print axioms CampaignII.spectral_ode_normalized_bound
#print axioms CampaignII.spectral_ode_coefficient_stability
#print axioms CampaignII.spectral_energy_lipschitz
