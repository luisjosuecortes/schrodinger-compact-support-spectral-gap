import CampaignII.SpectralIncrementClassical
import CampaignII.SpectralRealCompleteness

/-! Actual primitives of uniformly continuous coefficients on closed intervals. -/
namespace CampaignII
open Finset
open scoped BigOperators
noncomputable section

/-- The exact primitive of the step slope on a tagged partition,
extended to all real x by clipped subinterval lengths. -/
def SpectralTaggedPartition.clippedPrimitive {a b : ℝ}
    (p : SpectralTaggedPartition a b) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ range p.n, f (p.tag i) *
    (min x (p.point (i+1))-min x (p.point i))

private def spectralClippedWeight (l r u v : ℝ) : ℝ :=
  (min v r-min v l)-(min u r-min u l)

private theorem spectralClippedWeight_nonneg (l r u v : ℝ)
    (hlr : l ≤ r) (huv : u ≤ v) : 0 ≤ spectralClippedWeight l r u v := by
  unfold spectralClippedWeight
  by_cases hul : u ≤ l
  · rw [min_eq_left hul, min_eq_left (hul.trans hlr), sub_self, sub_zero]
    exact sub_nonneg.mpr (min_le_min_left _ hlr)
  · have hlu := le_of_not_ge hul
    rw [min_eq_right hlu, min_eq_right (hlu.trans huv)]
    exact sub_nonneg.mpr (sub_le_sub_right (min_le_min_right r huv) l)

private theorem spectralClippedWeight_overlap (l r u v : ℝ)
    (hlr : l ≤ r) (huv : u ≤ v)
    (hw : spectralClippedWeight l r u v ≠ 0) : u < r ∧ l < v := by
  constructor
  · by_contra! h
    apply hw
    unfold spectralClippedWeight
    rw [min_eq_right (h.trans huv),min_eq_right (hlr.trans (h.trans huv)),
      min_eq_right h,min_eq_right (hlr.trans h),sub_self]
  · by_contra! h
    apply hw
    unfold spectralClippedWeight
    rw [min_eq_left (h.trans hlr),min_eq_left h,
      min_eq_left (huv.trans (h.trans hlr)),min_eq_left (huv.trans h),sub_self,sub_self,sub_self]

theorem SpectralTaggedPartition.clippedPrimitive_left {a b : ℝ}
    (p : SpectralTaggedPartition a b) (f : ℝ → ℝ) :
    p.clippedPrimitive f a = 0 := by
  unfold SpectralTaggedPartition.clippedPrimitive
  apply Finset.sum_eq_zero
  intro i _
  have hi : a ≤ p.point i := calc
    a = p.point 0 := p.first.symm
    _ ≤ p.point i := p.monotone_point (Nat.zero_le _)
  have hj := hi.trans (p.monotone_point (Nat.le_succ i))
  rw [min_eq_left hi,min_eq_left hj,sub_self,mul_zero]

private theorem spectralClippedWeight_sum {a b : ℝ}
    (p : SpectralTaggedPartition a b) (u v : ℝ)
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    (∑ i ∈ range p.n, spectralClippedWeight (p.point i) (p.point (i+1)) u v) = v-u := by
  unfold spectralClippedWeight
  rw [Finset.sum_sub_distrib,
    spectral_telescoping (fun i => min v (p.point i)) p.n,
    spectral_telescoping (fun i => min u (p.point i)) p.n,p.first,p.last,
    min_eq_left hvb,min_eq_right (hau.trans huv),min_eq_left (huv.trans hvb),min_eq_right hau]
  ring

/-- All-tag approximate increment estimate for the clipped primitive.
Both the construction mesh and the tested increment must be small. -/
theorem spectral_clipped_increment (f : ℝ → ℝ) (a b : ℝ)
    (hf : SpectralUniformContinuousOn f a b) (e : ℝ) (he : 0 < e) :
    ∃ d > 0, ∀ p : SpectralTaggedPartition a b, p.fine d →
      ∀ u z v : ℝ, a ≤ u → u ≤ z → z ≤ v → v ≤ b → v-u < d →
        |p.clippedPrimitive f v-p.clippedPrimitive f u-f z*(v-u)| ≤ e*(v-u) := by
  obtain ⟨d,hd,hf'⟩ := hf e he
  refine ⟨d/2,by positivity,?_⟩
  intro p hp u z v hau huz hzv hvb hs
  have huv := huz.trans hzv
  let w : ℕ → ℝ := fun i => spectralClippedWeight (p.point i) (p.point (i+1)) u v
  have hw (i : ℕ) : 0 ≤ w i :=
    spectralClippedWeight_nonneg _ _ _ _ (p.monotone_point (Nat.le_succ i)) huv
  have hsum : (∑ i ∈ range p.n, w i) = v-u :=
    spectralClippedWeight_sum p u v hau huv hvb
  have hloc : ∀ i ∈ range p.n, |(f (p.tag i)-f z)*w i| ≤ e*w i := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    by_cases hzero : w i=0
    · simp [hzero]
    · have hov := spectralClippedWeight_overlap _ _ _ _
        (p.monotone_point (Nat.le_succ i)) huv hzero
      have ht := p.tag_between i hi'
      have hleft : a ≤ p.point i := calc
        a = p.point 0 := p.first.symm
        _ ≤ p.point i := p.monotone_point (Nat.zero_le _)
      have hright : p.point (i+1) ≤ b := calc
        _ ≤ p.point p.n := p.monotone_point (Nat.succ_le_of_lt hi')
        _ = b := p.last
      have hmesh := hp i hi'
      unfold SpectralTaggedPartition.width at hmesh
      have hdist : |p.tag i-z| < d := by
        apply abs_lt.mpr
        constructor <;> linarith [hov.1,hov.2,ht.1,ht.2]
      have hfc := hf' z (p.tag i) (hau.trans huz) (hzv.trans hvb)
        (hleft.trans ht.1) (ht.2.trans hright) hdist
      rw [abs_mul,abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_right hfc.le (hw i)
  have heq : p.clippedPrimitive f v-p.clippedPrimitive f u-f z*(v-u) =
      ∑ i ∈ range p.n, (f (p.tag i)-f z)*w i := by
    rw [← hsum]
    unfold SpectralTaggedPartition.clippedPrimitive
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [w,spectralClippedWeight]
    ring
  rw [heq]
  calc
    _ ≤ ∑ i ∈ range p.n, |(f (p.tag i)-f z)*w i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range p.n, e*w i := Finset.sum_le_sum hloc
    _ = _ := by rw [← Finset.mul_sum,hsum]

/-- The sequence of clipped primitives at a point is Cauchy. Its local
increments are compared on one common fine partition of [a,x]. -/
theorem spectral_clipped_cauchy (f : ℝ → ℝ) (a b : ℝ)
    (hf : SpectralUniformContinuousOn f a b)
    (P : ℕ → SpectralTaggedPartition a b)
    (hP : ∀ n, (P n).fine (1/((n:ℝ)+1))) (x : ℝ)
    (hax : a ≤ x) (hxb : x ≤ b) :
    ∀ e > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      |(P n).clippedPrimitive f x-(P m).clippedPrimitive f x| < e := by
  intro e he
  let eta := e/(2*(b-a+1))
  have hden : 0 < 2*(b-a+1) := by linarith
  have heta : 0 < eta := div_pos he hden
  obtain ⟨d,hd,hd'⟩ := spectral_clipped_increment f a b hf eta heta
  obtain ⟨N,hN⟩ := spectral_reciprocal_eventually d hd
  obtain ⟨T,hT⟩ := spectral_fine_partition a x d hax hd
  refine ⟨N,fun n hn m hm => ?_⟩
  let F := (P n).clippedPrimitive f
  let G := (P m).clippedPrimitive f
  have hFn : (P n).fine d := fun i hi => (hP n i hi).trans (hN n hn)
  have hGm : (P m).fine d := fun i hi => (hP m i hi).trans (hN m hm)
  have hloc : ∀ i ∈ range T.n,
      |(F (T.point (i+1))-G (T.point (i+1)))-
        (F (T.point i)-G (T.point i))| ≤ (2*eta)*T.width i := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hleft : a ≤ T.point i := calc
      a = T.point 0 := T.first.symm
      _ ≤ T.point i := T.monotone_point (Nat.zero_le _)
    have hright : T.point (i+1) ≤ b := by
      calc
        _ ≤ T.point T.n := T.monotone_point (Nat.succ_le_of_lt hi')
        _ = x := T.last
        _ ≤ b := hxb
    have ht := T.tag_between i hi'
    have h1 := hd' (P n) hFn _ _ _ hleft ht.1 ht.2 hright (hT i hi')
    have h2 := hd' (P m) hGm _ _ _ hleft ht.1 ht.2 hright (hT i hi')
    change |F (T.point (i+1))-F (T.point i)-f (T.tag i)*T.width i| ≤ eta*T.width i at h1
    change |G (T.point (i+1))-G (T.point i)-f (T.tag i)*T.width i| ≤ eta*T.width i at h2
    calc
      _ = |(F (T.point (i+1))-F (T.point i)-f (T.tag i)*T.width i) -
          (G (T.point (i+1))-G (T.point i)-f (T.tag i)*T.width i)| := by congr 1; ring
      _ ≤ |F (T.point (i+1))-F (T.point i)-f (T.tag i)*T.width i|+
          |G (T.point (i+1))-G (T.point i)-f (T.tag i)*T.width i| := by
        let A := F (T.point (i+1))-F (T.point i)-f (T.tag i)*T.width i
        let B := G (T.point (i+1))-G (T.point i)-f (T.tag i)*T.width i
        change |A-B| ≤ |A|+|B|
        simpa only [sub_eq_add_neg,abs_neg] using abs_add A (-B)
      _ ≤ _ := by linarith
  have htel := spectral_telescoping (fun i => F (T.point i)-G (T.point i)) T.n
  have hFa : F a = 0 := (P n).clippedPrimitive_left f
  have hGa : G a = 0 := (P m).clippedPrimitive_left f
  rw [T.first,T.last,hFa,hGa,sub_self,sub_zero] at htel
  change |F x-G x| < e
  rw [← htel]
  calc
    _ ≤ ∑ i ∈ range T.n,
      |(F (T.point (i+1))-G (T.point (i+1)))-(F (T.point i)-G (T.point i))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range T.n, (2*eta)*T.width i := Finset.sum_le_sum hloc
    _ = (2*eta)*(x-a) := by rw [← Finset.mul_sum,T.width_sum]
    _ < e := by
      have hcancel : eta*(2*(b-a+1)) = e := div_mul_cancel₀ _ (ne_of_gt hden)
      have hh := mul_le_mul_of_nonneg_left (show x-a ≤ b-a by linarith) heta.le
      linarith only [hcancel,hh,heta]

/-- Actual primitive existence for every uniformly continuous real
coefficient on a closed bounded interval, with an arbitrary initial
value available by translation. No primitive or integrability premise. -/
theorem spectral_primitive_exists (f : ℝ → ℝ) (a b : ℝ)
    (hab : a ≤ b) (hf : SpectralUniformContinuousOn f a b) :
    ∃ F : ℝ → ℝ, F a = 0 ∧ SpectralUniformIncrement F f a b := by
  classical
  have hp (n : ℕ) : ∃ p : SpectralTaggedPartition a b, p.fine (1/((n:ℝ)+1)) :=
    spectral_fine_partition a b _ hab (by positivity)
  choose P hP using hp
  have hex (x : ℝ) : ∃ y : ℝ, a ≤ x → x ≤ b →
      ∀ e > 0, ∃ N : ℕ, ∀ n ≥ N, |(P n).clippedPrimitive f x-y| < e := by
    by_cases hx : a ≤ x ∧ x ≤ b
    · obtain ⟨y,hy⟩ := spectral_real_cauchy_limit
        (fun n => (P n).clippedPrimitive f x) (spectral_clipped_cauchy f a b hf P hP x hx.1 hx.2)
      exact ⟨y,fun _ _ => hy⟩
    · exact ⟨0,fun ha hb => False.elim (hx ⟨ha,hb⟩)⟩
  choose F hF using hex
  have hFa : F a = 0 := by
    by_contra hne
    have hpos : 0 < |F a| := abs_pos.mpr hne
    obtain ⟨N,hN⟩ := hF a le_rfl hab |F a| hpos
    have h := hN N le_rfl
    rw [(P N).clippedPrimitive_left,zero_sub,abs_neg] at h
    exact (lt_irrefl _ h)
  refine ⟨F,hFa,?_⟩
  intro e he
  obtain ⟨d,hd,hd'⟩ := spectral_clipped_increment f a b hf (e/2) (by positivity)
  obtain ⟨M,hM⟩ := spectral_reciprocal_eventually d hd
  refine ⟨d,hd,?_⟩
  intro u z v hau huz hzv hvb hs
  have huv := huz.trans hzv
  by_cases hzero : u=v
  · simp [hzero]
  · have hgap : 0 < v-u := sub_pos.mpr (lt_of_le_of_ne huv hzero)
    let tol := e*(v-u)/4
    have htol : 0 < tol := by dsimp [tol]; positivity
    obtain ⟨N,hN⟩ := hF u hau (huv.trans hvb) tol htol
    obtain ⟨K,hK⟩ := hF v (hau.trans huv) hvb tol htol
    let n := max M (max N K)
    have hnM : M ≤ n := le_max_left _ _
    have hnN : N ≤ n := (le_max_left N K).trans (le_max_right M _)
    have hnK : K ≤ n := (le_max_right N K).trans (le_max_right M _)
    have hpu := hN n hnN
    have hpv := hK n hnK
    have hinc := hd' (P n) (fun i hi => (hP n i hi).trans (hM n hnM))
      u z v hau huz hzv hvb hs
    calc
      _ = |(F v-(P n).clippedPrimitive f v)+
          ((P n).clippedPrimitive f v-(P n).clippedPrimitive f u-f z*(v-u))+
          ((P n).clippedPrimitive f u-F u)| := by congr 1; ring
      _ ≤ |F v-(P n).clippedPrimitive f v|+
          |(P n).clippedPrimitive f v-(P n).clippedPrimitive f u-f z*(v-u)|+
          |(P n).clippedPrimitive f u-F u| :=
        (abs_add _ _).trans (add_le_add_right (abs_add _ _) _)
      _ ≤ e*(v-u) := by
        rw [abs_sub_comm (F v)]
        dsimp [tol] at hpu hpv
        linarith only [hpv,hpu,hinc]

/-- Every uniformly continuous coefficient has a literal tagged integral
on every subinterval, and the same primitive realizes all its values. -/
theorem spectral_uniform_continuous_integral_exists (f : ℝ → ℝ) (a b : ℝ)
    (hab : a ≤ b) (hf : SpectralUniformContinuousOn f a b) :
    ∃ F : ℝ → ℝ, F a=0 ∧ SpectralUniformIncrement F f a b ∧
      ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
        HasSpectralRiemannIntegral f u v (F v-F u) := by
  obtain ⟨F,hFa,hF⟩ := spectral_primitive_exists f a b hab hf
  exact ⟨F,hFa,hF,fun u v hu huv hv =>
    spectral_riemann_ftc F f u v huv (spectral_increment_restrict F f a b u v hu hv hF)⟩

end
end CampaignII

#print axioms CampaignII.spectral_clipped_increment
#print axioms CampaignII.spectral_clipped_cauchy
#print axioms CampaignII.spectral_primitive_exists
#print axioms CampaignII.spectral_uniform_continuous_integral_exists
