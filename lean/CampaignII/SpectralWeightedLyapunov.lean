import CampaignII.SpectralWronskianPoincare

/-! A signed Dirichlet energy estimate on actual real functions. The
kinetic primitive is explicit, so all subinterval kinetic integrals
are obtained from the certified tagged Riemann FTC. No sign condition
on the solution, Wronskian test, or discrete approximation is used. -/
namespace CampaignII

/-- A primitive constant on a nondegenerate closed interval has zero
increment coefficient at every point, including either endpoint. -/
theorem spectral_increment_constant_closed (F f : ℝ → ℝ) (a b c x : ℝ)
    (hab : a < b) (h : SpectralUniformIncrement F f a b)
    (hc : ∀ y, a ≤ y → y ≤ b → F y = c)
    (hax : a ≤ x) (hxb : x ≤ b) : f x = 0 := by
  by_contra hn
  have hf : 0 < |f x| := abs_pos.mpr hn
  obtain ⟨d,hd,hi⟩ := h (|f x|/2) (by positivity)
  by_cases hx : x < b
  · let t := min d (b-x)/2
    have ht : 0 < t := div_pos (lt_min hd (sub_pos.mpr hx)) (by norm_num)
    have htd : t < d := by dsimp [t]; linarith [min_le_left d (b-x)]
    have htb : x+t ≤ b := by dsimp [t]; linarith [min_le_right d (b-x)]
    have he := hi x x (x+t) hax le_rfl (by linarith) htb (by linarith)
    rw [hc (x+t) (by linarith) htb,hc x hax hxb,sub_self,zero_sub,abs_neg,
      show x+t-x=t by ring,abs_mul,abs_of_pos ht] at he
    nlinarith only [he,mul_pos hf ht]
  · have hxa : a < x := by linarith
    let t := min d (x-a)/2
    have ht : 0 < t := div_pos (lt_min hd (sub_pos.mpr hxa)) (by norm_num)
    have htd : t < d := by dsimp [t]; linarith [min_le_left d (x-a)]
    have hta : a ≤ x-t := by dsimp [t]; linarith [min_le_right d (x-a)]
    have he := hi (x-t) x x hta (by linarith) le_rfl hxb (by linarith)
    rw [hc x hax hxb,hc (x-t) hta (by linarith),sub_self,zero_sub,abs_neg,
      show x-(x-t)=t by ring,abs_mul,abs_of_pos ht] at he
    nlinarith only [he,mul_pos hf ht]

/-- Equality in the interval kinetic estimate forces the slope to be
the constant mean, including at both endpoints. -/
theorem spectral_kinetic_equality_constant (u p F : ℝ → ℝ) (a b : ℝ)
    (hab : a < b) (hu : SpectralUniformIncrement u p a b)
    (hF : SpectralUniformIncrement F (fun x => (p x)^2) a b)
    (he : (u b-u a)^2=(b-a)*(F b-F a)) :
    ∀ x, a ≤ x → x ≤ b → p x=(u b-u a)/(b-a) := by
  let m := (u b-u a)/(b-a)
  have hL : 0 < b-a := sub_pos.mpr hab
  have hm : m*(b-a)=u b-u a := div_mul_cancel₀ _ (ne_of_gt hL)
  let H := fun x => F x+(-2*m)*u x+m^2*x
  have h0 := spectral_increment_linear F u (fun x => (p x)^2) p a b (-2*m) hF hu
  have h1 := spectral_increment_linear _ (fun x => x) _ (fun _ => 1) a b (m^2)
    h0 (spectral_increment_id a b)
  have hH : SpectralUniformIncrement H (fun x => (p x-m)^2) a b := by
    apply spectral_increment_congr _ _ _ a b h1
    intro x _ _
    ring
  have hHb : H b=H a := by
    have hK : F b-F a=m^2*(b-a) := by
      apply (mul_left_cancel₀ (ne_of_gt hL) : (b-a)*(F b-F a) =
        (b-a)*(m^2*(b-a)) → F b-F a=m^2*(b-a))
      rw [← he,← hm]
      ring
    have hmul := congrArg (fun z : ℝ => m*z) hm
    change m*(m*(b-a))=m*(u b-u a) at hmul
    dsimp [H]
    nlinarith only [hK,hmul]
  have hmono := spectral_increment_monotone _ _ a b hH (fun x _ _ => sq_nonneg _)
  have hconst (x : ℝ) (hx : a ≤ x) (hy : x ≤ b) : H x=H a := by
    exact le_antisymm ((hmono x b hx hy le_rfl).trans_eq hHb) (hmono a x le_rfl hx hy)
  intro x hx hy
  have hz := spectral_increment_constant_closed H (fun x => (p x-m)^2)
    a b (H a) x hab hH hconst hx hy
  change (p x-m)^2=0 at hz
  have hzero : p x-m=0 := by
    apply Classical.byContradiction
    intro hh
    have hpos := sq_pos_of_ne_zero hh
    linarith
  exact sub_eq_zero.mp hzero

/-- Signed pointwise Dirichlet Green-diagonal energy bound, proved
using the actual kinetic integrals on both sides of x. -/
theorem spectral_dirichlet_green_bound (u p F : ℝ → ℝ) (a b : ℝ)
    (hab : a < b) (hu : SpectralUniformIncrement u p a b)
    (hF : SpectralUniformIncrement F (fun x => (p x)^2) a b)
    (ha : u a=0) (hb : u b=0)
    (x : ℝ) (hax : a ≤ x) (hxb : x ≤ b) :
    (b-a)*(u x)^2 ≤ (x-a)*(b-x)*(F b-F a) := by
  by_cases hleft : a=x
  · subst x
    simp [ha]
  by_cases hright : x=b
  · subst x
    simp [hb]
  have hax' := lt_of_le_of_ne hax hleft
  have hxb' := lt_of_le_of_ne hxb hright
  have hL := spectral_ode_endpoint_kinetic u p a x (F x-F a) hax'
    (spectral_increment_restrict u p a b a x le_rfl hxb hu)
    (spectral_riemann_ftc F _ a x hax
      (spectral_increment_restrict F _ a b a x le_rfl hxb hF))
  have hR := spectral_ode_endpoint_kinetic u p x b (F b-F x) hxb'
    (spectral_increment_restrict u p a b x b hax le_rfl hu)
    (spectral_riemann_ftc F _ x b hxb
      (spectral_increment_restrict F _ a b x b hax le_rfl hF))
  rw [ha,sub_zero] at hL
  rw [hb,zero_sub,neg_sq] at hR
  have hl := mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hxb)
  have hr := mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hax)
  nlinarith only [hl,hr]

/-- The kinetic primitive has strictly positive total increase if
the Dirichlet function has a nonzero value anywhere. -/
theorem spectral_dirichlet_kinetic_positive (u p F : ℝ → ℝ) (a b x : ℝ)
    (hab : a < b) (hu : SpectralUniformIncrement u p a b)
    (hF : SpectralUniformIncrement F (fun x => (p x)^2) a b)
    (ha : u a=0) (hb : u b=0)
    (hax : a ≤ x) (hxb : x ≤ b) (hx : u x≠0) : 0 < F b-F a := by
  have hG := spectral_dirichlet_green_bound u p F a b hab hu hF ha hb x hax hxb
  have hp := mul_pos (sub_pos.mpr hab) (sq_pos_of_ne_zero hx)
  by_contra! h
  have hn := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hxb)) h
  linarith

/-- With positive kinetic energy the Green-diagonal bound is strict
at every interior point. Equality would require both interval
mean slopes to equal the actual common slope p(x). -/
theorem spectral_dirichlet_green_strict (u p F : ℝ → ℝ) (a b : ℝ)
    (hab : a < b) (hu : SpectralUniformIncrement u p a b)
    (hF : SpectralUniformIncrement F (fun x => (p x)^2) a b)
    (ha : u a=0) (hb : u b=0) (hK : 0 < F b-F a)
    (x : ℝ) (hax : a < x) (hxb : x < b) :
    (b-a)*(u x)^2 < (x-a)*(b-x)*(F b-F a) := by
  have huL := spectral_increment_restrict u p a b a x le_rfl hxb.le hu
  have huR := spectral_increment_restrict u p a b x b hax.le le_rfl hu
  have hFL := spectral_increment_restrict F (fun x => (p x)^2) a b a x le_rfl hxb.le hF
  have hFR := spectral_increment_restrict F (fun x => (p x)^2) a b x b hax.le le_rfl hF
  have hL := spectral_ode_endpoint_kinetic u p a x (F x-F a) hax huL
    (spectral_riemann_ftc F _ a x hax.le hFL)
  have hR := spectral_ode_endpoint_kinetic u p x b (F b-F x) hxb huR
    (spectral_riemann_ftc F _ x b hxb.le hFR)
  have hA : 0 < x-a := sub_pos.mpr hax
  have hC : 0 < b-x := sub_pos.mpr hxb
  have hL' : (u x)^2 ≤ (x-a)*(F x-F a) := by simpa [ha] using hL
  have hR' : (u x)^2 ≤ (b-x)*(F b-F x) := by simpa [hb] using hR
  by_contra! hn
  have heL : (u x)^2=(x-a)*(F x-F a) := by
    by_contra he
    have hs := mul_lt_mul_of_pos_left (lt_of_le_of_ne hL' he) hC
    have ht := mul_le_mul_of_nonneg_left hR' hA.le
    nlinarith only [hn,hs,ht]
  have heR : (u x)^2=(b-x)*(F b-F x) := by
    by_contra he
    have hs := mul_lt_mul_of_pos_left (lt_of_le_of_ne hR' he) hA
    have ht := mul_le_mul_of_nonneg_left hL' hC.le
    nlinarith only [hn,hs,ht]
  have hpL := spectral_kinetic_equality_constant u p F a x hax huL hFL
    (by simpa [ha] using heL) x hax.le le_rfl
  have hpR := spectral_kinetic_equality_constant u p F x b hxb huR hFR
    (by simpa [hb] using heR) x le_rfl hxb.le
  have hl : p x*(x-a)=u x := by
    rw [hpL,ha,sub_zero,div_mul_cancel₀ _ (ne_of_gt hA)]
  have hr : p x*(b-x)= -u x := by
    rw [hpR,hb,zero_sub,div_mul_cancel₀ _ (ne_of_gt hC)]
  have hz : p x=0 := by
    have he : p x*(b-a)=0 := by nlinarith only [hl,hr]
    exact (mul_eq_zero.mp he).resolve_right (ne_of_gt (sub_pos.mpr hab))
  have hu0 : u x=0 := by rw [hz,zero_mul] at hl; exact hl.symm
  rw [hu0,zero_pow (by decide : (2:ℕ)≠0)] at heL heR
  have hFL0 : F x-F a=0 := (mul_eq_zero.mp heL.symm).resolve_left (ne_of_gt hA)
  have hFR0 : F b-F x=0 := (mul_eq_zero.mp heR.symm).resolve_left (ne_of_gt hC)
  linarith

/-- The weighted Green function is the diagonal of the Dirichlet
Green kernel on the interval. -/
noncomputable def spectralGreenDiagonal (a b x : ℝ) : ℝ :=
  (x-a)*(b-x)/(b-a)

theorem spectral_green_nonnegative (a b x : ℝ) (hab : a < b)
    (hx : a ≤ x) (hy : x ≤ b) : 0 ≤ spectralGreenDiagonal a b x :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)) (sub_pos.mpr hab).le

theorem spectral_green_upper (a b x : ℝ) (hab : a < b) :
    spectralGreenDiagonal a b x ≤ (b-a)/4 := by
  unfold spectralGreenDiagonal
  apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
  nlinarith [sq_nonneg (2*x-a-b)]

/-- A genuine signed weighted Lyapunov energy obstruction. Only the
weighted potential integral and the kinetic primitive are assumed,
not a sign of u or an independent integral of q u². -/
theorem spectral_dirichlet_weighted_energy (u p q F W : ℝ → ℝ)
    (a b B J x₀ : ℝ) (hab : a < b) (hB : 0 ≤ B)
    (hu : SpectralUniformIncrement u p a b)
    (hp : SpectralUniformIncrement p (fun x => q x*u x) a b)
    (hF : SpectralUniformIncrement F (fun x => (p x)^2) a b)
    (hbd : ∀ x, a ≤ x → x ≤ b → |u x| ≤ B ∧ |p x| ≤ B ∧ |q x*u x| ≤ B)
    (ha : u a=0) (hb : u b=0)
    (hx₀ : a ≤ x₀) (hx₁ : x₀ ≤ b) (hnz : u x₀≠0)
    (hW : ∀ x, a ≤ x → x ≤ b → 0 ≤ W x ∧ -W x ≤ q x)
    (hJ : HasSpectralRiemannIntegral (fun x => W x*spectralGreenDiagonal a b x) a b J) :
    1 ≤ J := by
  let K := F b-F a
  have hK : 0 < K := spectral_dirichlet_kinetic_positive u p F a b x₀ hab hu hF ha hb hx₀ hx₁ hnz
  have hpoint (x : ℝ) (hx : a ≤ x) (hy : x ≤ b) :
      (u x)^2 ≤ K*spectralGreenDiagonal a b x := by
    have hG := spectral_dirichlet_green_bound u p F a b hab hu hF ha hb x hx hy
    unfold spectralGreenDiagonal
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (sub_pos.mpr hab)).mpr
    dsimp [K]
    nlinarith only [hG]
  have hkin : HasSpectralRiemannIntegral (fun x => (p x)^2) a b K :=
    spectral_riemann_ftc F _ a b hab.le hF
  have hE := spectral_ode_energy u p q a b B hab.le hB hu hp hbd
  rw [ha,hb,zero_mul,zero_mul,sub_zero] at hE
  have hscaled := spectral_riemann_scale _ a b J (-K) hJ
  have hI := spectral_riemann_add _ _ a b K (-K*J) hkin hscaled
  have hle := spectral_riemann_mono
    (fun x => (p x)^2+(-K)*(W x*spectralGreenDiagonal a b x))
    (fun x => (p x)^2+q x*(u x)^2) a b _ 0 hab.le hI hE (by
      intro x hx hy
      have h := hW x hx hy
      have h1 := mul_le_mul_of_nonneg_left (hpoint x hx hy) h.1
      have h2 := mul_le_mul_of_nonneg_right h.2 (sq_nonneg (u x))
      change (p x)^2+(-K)*(W x*spectralGreenDiagonal a b x) ≤
        (p x)^2+q x*(u x)^2
      nlinarith only [h1,h2])
  have hm : K*1 ≤ K*J := by linarith only [hle]
  exact le_of_mul_le_mul_left hm hK

end CampaignII
#print axioms CampaignII.spectral_increment_constant_closed
#print axioms CampaignII.spectral_kinetic_equality_constant
#print axioms CampaignII.spectral_dirichlet_green_bound
#print axioms CampaignII.spectral_dirichlet_kinetic_positive
#print axioms CampaignII.spectral_dirichlet_green_strict
#print axioms CampaignII.spectral_green_nonnegative
#print axioms CampaignII.spectral_green_upper
#print axioms CampaignII.spectral_dirichlet_weighted_energy
#check CampaignII.spectral_dirichlet_weighted_energy
