import CampaignII.SpectralGaugeStieltjes

/-! Zero-energy positivity for the continuous primitive gauge. No
pointwise derivative of Q or uniform increment equation for p is used. -/
namespace CampaignII

theorem spectral_gauge_positive_short (u p z Q : ℝ → ℝ) (a b B : ℝ)
    (hab : a ≤ b) (hB : 1 ≤ B) (hlen : b-a ≤ 1/(2*B*B))
    (h : SpectralGaugeEquations u p z Q a b 0)
    (hQ : SpectralPrimitiveLipschitz Q a b B)
    (hm : SpectralPrimitiveMonotone Q a b)
    (hbd : ∀ x, a ≤ x → x ≤ b → |u x| ≤ B ∧ |p x| ≤ B ∧ |Q x| ≤ B)
    (hinit : (1 ≤ u a ∧ 0 ≤ p a) ∨ (0 ≤ u a ∧ 1 ≤ p a)) :
    ∀ x, a ≤ x → x ≤ b → u a ≤ u x ∧ p a ≤ p x := by
  have hB0 : 0 < B := by linarith
  have hden : 0 < 2*B*B := by positivity
  have hlen' := (le_div_iff₀ hden).mp hlen
  have hmul : ∀ x, a ≤ x → x ≤ b → B*B*(x-a) ≤ 1/2 := by
    intro x hx hy
    have hh := mul_le_mul_of_nonneg_left (show x-a ≤ b-a by linarith)
      (mul_nonneg hB0.le hB0.le)
    nlinarith only [hh,hlen']
  have hslope (x : ℝ) (hx : a ≤ x) (hy : x ≤ b) (c : ℝ)
      (hu : ∀ y, a ≤ y → y ≤ x → c ≤ u y) : c*(Q x-Q a) ≤ p x-p a :=
    spectral_gauge_slope_lower u p z Q a x B c hx hB
      (spectral_gauge_restrict u p z Q a b a x 0 le_rfl hy h)
      (fun y t hya hyt htx => hQ y t hya hyt (htx.trans hy))
      (fun y t hya hyt htx => hm y t hya hyt (htx.trans hy))
      (fun y hya hyx => ⟨(hbd y hya (hyx.trans hy)).2.2,
        (hbd y hya (hyx.trans hy)).2.1⟩) hu
  rcases hinit with hinit | hinit
  · have hupos : ∀ x, a ≤ x → x ≤ b → 0 ≤ u x := by
      intro x hx hy
      have hest := spectral_increment_endpoint_bound u p a x B hx
        (spectral_increment_restrict u p a b a x le_rfl hy h.1)
        (fun y hya hyx => (hbd y hya (hyx.trans hy)).2.1)
      have hlo := (abs_le.mp hest).1
      have hh : B*(x-a) ≤ B*B*(x-a) := by
        have hbb : B ≤ B*B := by nlinarith
        exact mul_le_mul_of_nonneg_right hbb (sub_nonneg.mpr hx)
      linarith [hmul x hx hy,hinit.1]
    have hpmono : ∀ x, a ≤ x → x ≤ b → p a ≤ p x := by
      intro x hx hy
      have hh := hslope x hx hy 0 (fun y hya hyx => hupos y hya (hyx.trans hy))
      linarith
    have humono := spectral_increment_monotone u p a b h.1
      (fun x hx hy => hinit.2.trans (hpmono x hx hy))
    intro x hx hy
    exact ⟨humono a x le_rfl hx hy,hpmono x hx hy⟩
  · have hppos : ∀ x, a ≤ x → x ≤ b → 0 ≤ p x := by
      intro x hx hy
      have hlo := hslope x hx hy (-B) (fun y hya hyx =>
        (abs_le.mp (hbd y hya (hyx.trans hy)).1).1)
      have hqu := (abs_le.mp (hQ a x le_rfl hx hy)).2
      have hmulq := mul_le_mul_of_nonneg_left hqu hB0.le
      linarith [hmul x hx hy,hinit.2]
    have humono := spectral_increment_monotone u p a b h.1 hppos
    have hupos : ∀ x, a ≤ x → x ≤ b → 0 ≤ u x :=
      fun x hx hy => hinit.1.trans (humono a x le_rfl hx hy)
    intro x hx hy
    have hlo := hslope x hx hy 0 (fun y hya hyx => hupos y hya (hyx.trans hy))
    exact ⟨humono a x le_rfl hx hy,by linarith⟩

theorem spectral_gauge_positive_growth (u p z Q : ℝ → ℝ) (a b B : ℝ)
    (hB : 1 ≤ B)
    (h : SpectralGaugeEquations u p z Q a b 0)
    (hQ : SpectralPrimitiveLipschitz Q a b B)
    (hm : SpectralPrimitiveMonotone Q a b)
    (hbd : ∀ x, a ≤ x → x ≤ b → |u x| ≤ B ∧ |p x| ≤ B ∧ |Q x| ≤ B)
    (hinit : (1 ≤ u a ∧ 0 ≤ p a) ∨ (0 ≤ u a ∧ 1 ≤ p a)) :
    ∀ x, a ≤ x → x ≤ b → u a ≤ u x ∧ p a ≤ p x := by
  intro x hx hy
  have hB0 : 0 < B := by linarith
  obtain ⟨P,hP⟩ := spectral_fine_partition a x (1/(2*B*B)) hx (by positivity)
  have hstep : ∀ i ≤ P.n, u a ≤ u (P.point i) ∧ p a ≤ p (P.point i) := by
    intro i
    induction i with
    | zero => intro _; rw [P.first]; exact ⟨le_rfl,le_rfl⟩
    | succ i ih =>
      intro hi
      have hi' : i < P.n := hi
      have h0 := ih (Nat.le_of_succ_le hi)
      have hleft : a ≤ P.point i := calc
        a = P.point 0 := P.first.symm
        _ ≤ P.point i := P.monotone_point (Nat.zero_le _)
      have hright : P.point (i+1) ≤ b := calc
        _ ≤ P.point P.n := P.monotone_point hi
        _ = x := P.last
        _ ≤ b := hy
      have horder := P.monotone_point (Nat.le_succ i)
      have hlen : P.point (i+1)-P.point i ≤ 1/(2*B*B) := (hP i hi').le
      have hstart : (1 ≤ u (P.point i) ∧ 0 ≤ p (P.point i)) ∨
          (0 ≤ u (P.point i) ∧ 1 ≤ p (P.point i)) := by
        rcases hinit with hinit | hinit
        · exact Or.inl ⟨hinit.1.trans h0.1,hinit.2.trans h0.2⟩
        · exact Or.inr ⟨hinit.1.trans h0.1,hinit.2.trans h0.2⟩
      have hnext := spectral_gauge_positive_short u p z Q _ _ B horder hB hlen
        (spectral_gauge_restrict u p z Q a b _ _ 0 hleft hright h)
        (fun y t hy₁ hyt ht₂ => hQ y t (hleft.trans hy₁) hyt (ht₂.trans hright))
        (fun y t hy₁ hyt ht₂ => hm y t (hleft.trans hy₁) hyt (ht₂.trans hright))
        (fun y hy₁ hy₂ => hbd y (hleft.trans hy₁) (hy₂.trans hright))
        hstart _ horder le_rfl
      exact ⟨h0.1.trans hnext.1,h0.2.trans hnext.2⟩
  simpa only [P.last] using hstep P.n le_rfl

/-- Entrywise zero-energy positivity and determinant one, now under a
nondecreasing Lipschitz primitive, not a classical potential derivative. -/
theorem spectral_gauge_zero_transfer (u p z v r w Q : ℝ → ℝ) (a b B : ℝ)
    (hab : a < b) (hB : 1 ≤ B) (hpos : Q a < Q b)
    (hu : SpectralGaugeEquations u p z Q a b 0)
    (hv : SpectralGaugeEquations v r w Q a b 0)
    (hQ : SpectralPrimitiveLipschitz Q a b B)
    (hm : SpectralPrimitiveMonotone Q a b)
    (hbd : ∀ x, a ≤ x → x ≤ b → |u x| ≤ B ∧ |p x| ≤ B ∧ |z x| ≤ B ∧
      |v x| ≤ B ∧ |r x| ≤ B ∧ |w x| ≤ B ∧ |Q x| ≤ B ∧
      |Q x*p x| ≤ B ∧ |Q x*r x| ≤ B)
    (hua : u a=1) (hpa : p a=0) (hva : v a=0) (hra : r a=1) :
    1 ≤ u b ∧ b-a ≤ v b ∧ Q b-Q a ≤ p b ∧ 1 ≤ r b ∧
      0 < p b ∧ u b*r b-p b*v b=1 := by
  have hbdU : ∀ x, a ≤ x → x ≤ b → |u x| ≤ B ∧ |p x| ≤ B ∧ |Q x| ≤ B := by
    intro x hx hy
    obtain ⟨hu,hp,hz,hv,hr,hw,hq,hqp,hqr⟩ := hbd x hx hy
    exact ⟨hu,hp,hq⟩
  have hbdV : ∀ x, a ≤ x → x ≤ b → |v x| ≤ B ∧ |r x| ≤ B ∧ |Q x| ≤ B := by
    intro x hx hy
    obtain ⟨hu,hp,hz,hv,hr,hw,hq,hqp,hqr⟩ := hbd x hx hy
    exact ⟨hv,hr,hq⟩
  have hgU := spectral_gauge_positive_growth u p z Q a b B hB hu hQ hm hbdU
    (Or.inl ⟨by rw [hua],by rw [hpa]⟩)
  have hgV := spectral_gauge_positive_growth v r w Q a b B hB hv hQ hm hbdV
    (Or.inr ⟨by rw [hva],by rw [hra]⟩)
  have hu1 : ∀ x, a ≤ x → x ≤ b → 1 ≤ u x := by
    intro x hx hy; rw [← hua]; exact (hgU x hx hy).1
  have hr1 : ∀ x, a ≤ x → x ≤ b → 1 ≤ r x := by
    intro x hx hy; rw [← hra]; exact (hgV x hx hy).2
  have hc := spectral_gauge_slope_lower u p z Q a b B 1 hab.le hB hu hQ hm
    (fun x hx hy => ⟨(hbdU x hx hy).2.2,(hbdU x hx hy).2.1⟩) hu1
  rw [hpa,sub_zero,one_mul] at hc
  have hV := spectral_riemann_mono (fun _ => 1) r a b _ _ hab.le
    (spectral_riemann_constant a b 1) (spectral_riemann_ftc v r a b hab.le hv.1) hr1
  rw [hva,sub_zero,one_mul] at hV
  have hw0 := spectral_gauge_wronskian u p z v r w Q a b B 0 0
    (by linarith) hu hv (fun x hx hy => by
      obtain ⟨hu,hp,hz,hv,hr,hw,hq,hqp,hqr⟩ := hbd x hx hy
      exact ⟨hu,hp,hz,hv,hr,hw,by simpa only [zero_mul,sub_zero,neg_mul,abs_neg] using hqp,
        by simpa only [zero_mul,sub_zero,neg_mul,abs_neg] using hqr⟩)
  have hwZ : SpectralUniformIncrement (fun x => u x*w x-z x*v x) (fun _ => 0) a b := by
    simpa only [sub_self,zero_mul] using hw0
  have hwB := spectral_increment_endpoint_bound _ _ a b 0 hab.le hwZ (fun _ _ _ => by simp)
  have hwEq : u b*w b-z b*v b=u a*w a-z a*v a := by
    simp only [zero_mul] at hwB
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hwB (abs_nonneg _)))
  have hphys (x : ℝ) (hx : a ≤ x) (hy : x ≤ b) :
      u x*r x-p x*v x=u x*w x-z x*v x := by
    rw [hu.2.2 x hx hy,hv.2.2 x hx hy]; ring
  have hdet := (hphys b hab.le le_rfl).trans (hwEq.trans (hphys a le_rfl hab.le).symm)
  rw [hua,hpa,hva,hra] at hdet
  norm_num at hdet
  exact ⟨hu1 b hab.le le_rfl,hV,hc,hr1 b hab.le le_rfl, (sub_pos.mpr hpos).trans_le hc,hdet⟩

end CampaignII

#print axioms CampaignII.spectral_gauge_positive_short
#print axioms CampaignII.spectral_gauge_positive_growth
#print axioms CampaignII.spectral_gauge_zero_transfer
