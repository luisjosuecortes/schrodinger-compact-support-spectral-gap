import CampaignII.SpectralGlobalTransfer

/-! Finite gluing of actual local solutions of a general two-state
first-order system. The local existence theorem is supplied separately;
the conclusion is a single pair of real functions on the whole interval. -/
namespace CampaignII

/-- The right-hand sides may depend on position and both states. -/
def SpectralStatePairOn (f g : ℝ → ℝ → ℝ → ℝ)
    (u p : ℝ → ℝ) (a b : ℝ) : Prop :=
  SpectralUniformIncrement u (fun x => f x (u x) (p x)) a b ∧
  SpectralUniformIncrement p (fun x => g x (u x) (p x)) a b

/-- Both states must agree at the joining point. Since the right-hand
sides use the same functions f and g, their values then also agree. -/
theorem spectral_state_pair_join (f g : ℝ → ℝ → ℝ → ℝ)
    (u p v r : ℝ → ℝ) (a c b : ℝ)
    (hac : a ≤ c) (hcb : c ≤ b)
    (hL : SpectralStatePairOn f g u p a c)
    (hR : SpectralStatePairOn f g v r c b)
    (hu : u c=v c) (hp : p c=r c) :
    SpectralStatePairOn f g (fun x => if x≤c then u x else v x)
      (fun x => if x≤c then p x else r x) a b := by
  let U := fun x => if x≤c then u x else v x
  let P := fun x => if x≤c then p x else r x
  have hleft (x : ℝ) (hx : x≤c) : U x=u x ∧ P x=p x := by
    simp [U,P,hx]
  have hright (x : ℝ) (hx : c≤x) : U x=v x ∧ P x=r x := by
    by_cases h : x=c
    · subst x
      simp [U,P,hu,hp]
    · have hn : ¬ x≤c := not_le.mpr (lt_of_le_of_ne hx (Ne.symm h))
      simp [U,P,hn]
  change SpectralStatePairOn f g U P a b
  constructor
  · apply spectral_increment_join _ _ a c b hac hcb
    · apply spectral_increment_congr_both _ _ _ _ a c hL.1
      · intro x _ hx
        exact (hleft x hx).1.symm
      · intro x _ hx
        rw [(hleft x hx).1,(hleft x hx).2]
    · apply spectral_increment_congr_both _ _ _ _ c b hR.1
      · intro x hx _
        exact (hright x hx).1.symm
      · intro x hx _
        rw [(hright x hx).1,(hright x hx).2]
  · apply spectral_increment_join _ _ a c b hac hcb
    · apply spectral_increment_congr_both _ _ _ _ a c hL.2
      · intro x _ hx
        exact (hleft x hx).2.symm
      · intro x _ hx
        rw [(hleft x hx).1,(hleft x hx).2]
    · apply spectral_increment_congr_both _ _ _ _ c b hR.2
      · intro x hx _
        exact (hright x hx).2.symm
      · intro x hx _
        rw [(hright x hx).1,(hright x hx).2]

/-- A single strictly positive local existence radius, uniform over
subintervals and initial states, suffices for global existence on the
closed bounded interval. No uniqueness or extra limit is needed here. -/
theorem spectral_state_pair_global_exists (f g : ℝ → ℝ → ℝ → ℝ)
    (a b δ s t : ℝ) (hab : a ≤ b) (hδ : 0<δ)
    (hlocal : ∀ c d : ℝ, a≤c → c≤d → d≤b → d-c<δ →
      ∀ U P : ℝ, ∃ u p : ℝ → ℝ, u c=U ∧ p c=P ∧
        SpectralStatePairOn f g u p c d) :
    ∃ u p : ℝ → ℝ, u a=s ∧ p a=t ∧ SpectralStatePairOn f g u p a b := by
  obtain ⟨T,hT⟩ := spectral_fine_partition a b δ hab hδ
  have hstep : ∀ i≤T.n, ∃ u p : ℝ → ℝ,
      u a=s ∧ p a=t ∧ SpectralStatePairOn f g u p a (T.point i) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [T.first]
      exact hlocal a a le_rfl le_rfl hab (by simpa using hδ) s t
    | succ i ih =>
      intro hi
      have hleft : a≤T.point i := calc
        a = T.point 0 := T.first.symm
        _ ≤ _ := T.monotone_point (Nat.zero_le i)
      have hright : T.point (i+1)≤b := calc
        _ ≤ T.point T.n := T.monotone_point hi
        _ = b := T.last
      have horder := T.monotone_point (Nat.le_succ i)
      obtain ⟨u,p,hu,hp,hL⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨v,r,hv,hr,hR⟩ := hlocal (T.point i) (T.point (i+1))
        hleft horder hright (hT i hi) (u (T.point i)) (p (T.point i))
      refine ⟨fun x => if x≤T.point i then u x else v x,
        fun x => if x≤T.point i then p x else r x,?_,?_,?_⟩
      · simp [hleft,hu]
      · simp [hleft,hp]
      · exact spectral_state_pair_join f g u p v r a (T.point i) (T.point (i+1))
          hleft horder hL hR hv.symm hr.symm
  simpa only [T.last] using hstep T.n le_rfl

/-- Convenient specialization to the linear 2-by-2 system. This
form matches the independent short-interval Picard theorem, so its
future use requires only supplying that theorem as an argument. -/
theorem spectral_linear_global_of_short
    (A B C D : ℝ → ℝ) (a b M s t : ℝ)
    (hab : a ≤ b) (hM : 0 ≤ M)
    (hA : SpectralUniformContinuousOn A a b)
    (hB : SpectralUniformContinuousOn B a b)
    (hC : SpectralUniformContinuousOn C a b)
    (hD : SpectralUniformContinuousOn D a b)
    (hrow : ∀ x, a≤x → x≤b → |A x|+|B x|≤M ∧ |C x|+|D x|≤M)
    (hshort : ∀ c d U P : ℝ, c≤d → M*(d-c)≤1/2 →
      SpectralUniformContinuousOn A c d → SpectralUniformContinuousOn B c d →
      SpectralUniformContinuousOn C c d → SpectralUniformContinuousOn D c d →
      (∀ x, c≤x → x≤d → |A x|+|B x|≤M ∧ |C x|+|D x|≤M) →
      ∃ u p : ℝ → ℝ, u c=U ∧ p c=P ∧
        SpectralUniformIncrement u (fun x => A x*u x+B x*p x) c d ∧
        SpectralUniformIncrement p (fun x => C x*u x+D x*p x) c d) :
    ∃ u p : ℝ → ℝ, u a=s ∧ p a=t ∧
      SpectralUniformIncrement u (fun x => A x*u x+B x*p x) a b ∧
      SpectralUniformIncrement p (fun x => C x*u x+D x*p x) a b := by
  let δ := 1/(2*(M+1))
  have hden : 0 < 2*(M+1) := by linarith
  have hδ : 0 < δ := div_pos (by norm_num) hden
  apply spectral_state_pair_global_exists
    (fun x u p => A x*u+B x*p) (fun x u p => C x*u+D x*p)
    a b δ s t hab hδ
  intro c d hac hcd hdb hlen U P
  have hlen' : (d-c)*(2*(M+1)) < 1 :=
    (lt_div_iff₀ hden).mp hlen
  have hsmall : M*(d-c)≤1/2 := by
    nlinarith only [hlen',sub_nonneg.mpr hcd]
  have restrict (F : ℝ → ℝ) (hF : SpectralUniformContinuousOn F a b) :
      SpectralUniformContinuousOn F c d := by
    intro e he
    obtain ⟨ρ,hρ,h⟩ := hF e he
    exact ⟨ρ,hρ,fun x y hcx hxd hcy hyd hxy =>
      h x y (hac.trans hcx) (hxd.trans hdb) (hac.trans hcy) (hyd.trans hdb) hxy⟩
  exact hshort c d U P hcd hsmall (restrict A hA) (restrict B hB)
    (restrict C hC) (restrict D hD) (fun x hx hy => hrow x (hac.trans hx) (hy.trans hdb))

end CampaignII

#print axioms CampaignII.spectral_state_pair_join
#print axioms CampaignII.spectral_state_pair_global_exists
#print axioms CampaignII.spectral_linear_global_of_short
