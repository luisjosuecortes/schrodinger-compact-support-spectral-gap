import CampaignII.SpectralWeightedLyapunov

/-! Strict integral obstruction for the signed Dirichlet ODE.
The positive-integral lemma uses the original all-tag sums and a
clipped affine telescoping function, not a compactness or measure
theory axiom. -/
namespace CampaignII
open Finset
open scoped BigOperators

/-- An integrable nonnegative function bounded positively on a
nondegenerate interior subinterval has strictly positive integral. -/
theorem spectral_riemann_local_positive (f : ℝ → ℝ) (a b I c d r : ℝ)
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (hr : 0 < r)
    (hi : HasSpectralRiemannIntegral f a b I)
    (hnon : ∀ x, a ≤ x → x ≤ b → 0 ≤ f x)
    (hloc : ∀ x, c ≤ x → x ≤ d → r ≤ f x) : 0 < I := by
  let l := (2*c+d)/3
  let h := (c+2*d)/3
  let m := (d-c)/3
  have hm : 0 < m := by dsimp [m]; linarith
  have hl : l=c+m := by dsimp [l,m]; ring
  have hh : h=d-m := by dsimp [h,m]; ring
  have hlh : 0 < h-l := by dsimp [l,h]; linarith
  let G := fun x : ℝ => min (max (x-l) 0) (h-l)
  have hbelow (x : ℝ) (hx : x ≤ l) : G x=0 := by
    dsimp [G]
    rw [max_eq_right (sub_nonpos.mpr hx),min_eq_left hlh.le]
  have habove (x : ℝ) (hx : h ≤ x) : G x=h-l := by
    dsimp [G]
    apply min_eq_right
    exact (show h-l≤x-l by linarith).trans (le_max_left _ _)
  have hG (s t : ℝ) (hst : s ≤ t) : 0 ≤ G t-G s ∧ G t-G s ≤ t-s := by
    have hmono : G s ≤ G t := min_le_min (max_le_max (sub_le_sub_right hst l) le_rfl) le_rfl
    refine ⟨sub_nonneg.mpr hmono,?_⟩
    by_cases hs : s ≤ l
    · rw [hbelow s hs,sub_zero]
      by_cases ht : t ≤ l
      · rw [hbelow t ht]
        linarith
      · have hgt : G t ≤ t-l := by
          dsimp [G]
          exact (min_le_left _ _).trans_eq (max_eq_left (by linarith : 0≤t-l))
        linarith
    · by_cases hs' : h ≤ s
      · rw [habove s hs',habove t (hs'.trans hst)]
        linarith
      · have hgs : G s=s-l := by
          dsimp [G]
          rw [max_eq_left (by linarith : 0≤s-l),min_eq_left (by linarith : s-l≤h-l)]
        have hgt : G t≤t-l := by
          dsimp [G]
          exact (min_le_left _ _).trans_eq (max_eq_left (by linarith : 0≤t-l))
        rw [hgs]
        linarith
  have hGa : G a=0 := hbelow a (by linarith)
  have hGb : G b=h-l := habove b (by linarith)
  let eps := r*(h-l)/2
  have hep : 0 < eps := by dsimp [eps]; positivity
  obtain ⟨delta,hd,he⟩ := hi eps hep
  obtain ⟨P,hP⟩ := spectral_fine_partition a b (min delta m) (by linarith) (lt_min hd hm)
  have hterm (i : ℕ) (hi' : i ∈ range P.n) :
      r*(G (P.point (i+1))-G (P.point i)) ≤ f (P.tag i)*P.width i := by
    have hiN := mem_range.mp hi'
    have horder := P.monotone_point (Nat.le_succ i)
    have htg := P.tag_between i hiN
    have hwidth := P.width_nonneg i
    have hmesh := (hP i hiN).trans_le (min_le_right delta m)
    have haTag : a ≤ P.tag i := by
      calc
        a = P.point 0 := P.first.symm
        _ ≤ P.point i := P.monotone_point (Nat.zero_le i)
        _ ≤ P.tag i := htg.1
    have hbTag : P.tag i ≤ b := by
      calc
        P.tag i ≤ P.point (i+1) := htg.2
        _ ≤ P.point P.n := P.monotone_point (Nat.succ_le_of_lt hiN)
        _ = b := P.last
    have hGinc := hG (P.point i) (P.point (i+1)) horder
    by_cases hinc : 0 < G (P.point (i+1))-G (P.point i)
    · have hv : l < P.point (i+1) := by
        apply lt_of_not_ge
        intro hn
        rw [hbelow _ hn,hbelow _ (horder.trans hn),sub_self] at hinc
        exact (lt_irrefl _ hinc)
      have hu : P.point i < h := by
        apply lt_of_not_ge
        intro hn
        rw [habove _ hn,habove _ (hn.trans horder),sub_self] at hinc
        exact (lt_irrefl _ hinc)
      change P.point (i+1)-P.point i < m at hmesh
      have hcTag : c ≤ P.tag i := by linarith [htg.1]
      have hdTag : P.tag i ≤ d := by linarith [htg.2]
      exact (mul_le_mul_of_nonneg_left hGinc.2 hr.le).trans
        (mul_le_mul_of_nonneg_right (hloc _ hcTag hdTag) hwidth)
    · have hz : G (P.point (i+1))-G (P.point i)=0 := le_antisymm (le_of_not_gt hinc) hGinc.1
      rw [hz,mul_zero]
      exact mul_nonneg (hnon _ haTag hbTag) hwidth
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum,spectral_telescoping (fun i => G (P.point i)),P.first,P.last,hGa,hGb,sub_zero] at hsum
  change r*(h-l) ≤ P.riemannSum f at hsum
  have hb := abs_lt.mp (he P (fun i hi' => (hP i hi').trans_le (min_le_left _ _)))
  dsimp [eps] at hb
  linarith [hb.2,mul_pos hr hlh]

/-- The strict signed Lyapunov bound on a real Dirichlet interval.
The weight needs only its given tagged integral, not continuity or
a differentiable primitive. -/
theorem spectral_dirichlet_weighted_energy_strict (u p q F W : ℝ → ℝ)
    (a b B J x₀ : ℝ) (hab : a < b) (hB : 0 ≤ B)
    (hu : SpectralUniformIncrement u p a b)
    (hp : SpectralUniformIncrement p (fun x => q x*u x) a b)
    (hF : SpectralUniformIncrement F (fun x => (p x)^2) a b)
    (hbd : ∀ x, a ≤ x → x ≤ b → |u x| ≤ B ∧ |p x| ≤ B ∧ |q x*u x| ≤ B)
    (ha : u a=0) (hb : u b=0)
    (hx₀ : a ≤ x₀) (hx₁ : x₀ ≤ b) (hnz : u x₀≠0)
    (hW : ∀ x, a ≤ x → x ≤ b → 0 ≤ W x ∧ -W x ≤ q x)
    (hJ : HasSpectralRiemannIntegral (fun x => W x*spectralGreenDiagonal a b x) a b J) :
    1 < J := by
  let K := F b-F a
  let G := spectralGreenDiagonal a b
  let Q := fun x => q x*(u x)^2
  let H := fun x => K*G x-(u x)^2
  have hK : 0 < K := spectral_dirichlet_kinetic_positive u p F a b x₀ hab hu hF ha hb hx₀ hx₁ hnz
  have hpoint (x : ℝ) (hx : a ≤ x) (hy : x ≤ b) : 0 ≤ H x := by
    have hG := spectral_dirichlet_green_bound u p F a b hab hu hF ha hb x hx hy
    apply sub_nonneg.mpr
    change (u x)^2 ≤ K*spectralGreenDiagonal a b x
    unfold spectralGreenDiagonal
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (sub_pos.mpr hab)).mpr
    dsimp [K]
    nlinarith only [hG]
  have hstrict (x : ℝ) (hx : a < x) (hy : x < b) : 0 < H x := by
    have hG := spectral_dirichlet_green_strict u p F a b hab hu hF ha hb hK x hx hy
    apply sub_pos.mpr
    change (u x)^2 < K*spectralGreenDiagonal a b x
    unfold spectralGreenDiagonal
    rw [← mul_div_assoc]
    apply (lt_div_iff₀ (sub_pos.mpr hab)).mpr
    dsimp [K]
    nlinarith only [hG]
  have hprod := spectral_increment_product u p p (fun x => q x*u x) a b B hB hu hp
    (fun x hx hy => ⟨(hbd x hx hy).1,(hbd x hx hy).2.1,
      (hbd x hx hy).2.1,(hbd x hx hy).2.2⟩)
  have hsub := spectral_increment_subtract _ F _ (fun x => (p x)^2) a b hprod hF
  have hQ : SpectralUniformIncrement (fun x => u x*p x-F x) Q a b := by
    apply spectral_increment_congr _ _ _ a b hsub
    intro x _ _
    dsimp [Q]
    ring
  have hQI : HasSpectralRiemannIntegral Q a b (-K) := by
    have hh := spectral_riemann_ftc _ Q a b hab.le hQ
    rw [ha,hb,zero_mul,zero_mul,zero_sub,zero_sub] at hh
    convert hh using 1
    dsimp [K]
    ring
  have hneg : ∃ y : ℝ, a ≤ y ∧ y ≤ b ∧ Q y<0 := by
    apply Classical.byContradiction
    intro h
    have h0 : HasSpectralRiemannIntegral (fun _ => (0:ℝ)) a b 0 := by
      simpa using spectral_riemann_constant a b 0
    have hle := spectral_riemann_mono _ Q a b 0 (-K) hab.le h0 hQI
      (fun x hx hy => le_of_not_gt (fun hh => h ⟨x,hx,hy,hh⟩))
    linarith
  obtain ⟨y,hy₁,hy₂,hyneg⟩ := hneg
  have hya : a < y := by
    by_contra! h
    have he : y=a := le_antisymm h hy₁
    rw [he] at hyneg
    simp [Q,ha] at hyneg
  have hyb : y < b := by
    by_contra! h
    have he : y=b := le_antisymm hy₂ h
    rw [he] at hyneg
    simp [Q,hb] at hyneg
  have hyH : 0 < H y := hstrict y hya hyb
  have hpar := spectral_parabola_increment a b (2*(K/(b-a)))
  have hparEq : (fun x : ℝ => (2*(K/(b-a)))/2*(x-a)*(b-x)) =
      (fun x => K*G x) := by
    funext x
    dsimp [G,spectralGreenDiagonal]
    ring
  rw [hparEq] at hpar
  have huSq := spectral_increment_product u u p p a b B hB hu hu
    (fun x hx hy => ⟨(hbd x hx hy).1,(hbd x hx hy).1,(hbd x hx hy).2.1,(hbd x hx hy).2.1⟩)
  have hH := spectral_increment_subtract _ _ _ _ a b hpar huSq
  have hH' : SpectralUniformIncrement H
      (fun x => (2*(K/(b-a)))/2*(a+b-2*x)-(p x*u x+u x*p x)) a b := by
    simpa only [H,pow_two] using hH
  obtain ⟨dQ,hdQ,hqcont⟩ := spectral_increment_derivative_uniform_continuous _ Q a b hQ
    (-Q y/2) (by linarith)
  obtain ⟨dH,hdH,hhcont⟩ := spectral_increment_continuous_within H _ a b y hH' hy₁ hy₂
    (H y/2) (by positivity)
  let δ := min dQ (min dH (min (y-a) (b-y)))/2
  have hδ : 0 < δ := div_pos (lt_min hdQ (lt_min hdH (lt_min (sub_pos.mpr hya) (sub_pos.mpr hyb)))) (by norm_num)
  have hδQ : δ<dQ := by dsimp [δ]; linarith [min_le_left dQ (min dH (min (y-a) (b-y)))]
  have hδH : δ<dH := by
    dsimp [δ]
    have hh := (min_le_right dQ (min dH (min (y-a) (b-y)))).trans (min_le_left dH _)
    linarith
  have hδa : δ≤y-a := by
    dsimp [δ]
    have hh := (min_le_right dQ _).trans ((min_le_right dH _).trans (min_le_left (y-a) (b-y)))
    linarith
  have hδb : δ≤b-y := by
    dsimp [δ]
    have hh := (min_le_right dQ _).trans ((min_le_right dH _).trans (min_le_right (y-a) (b-y)))
    linarith
  let κ := (-Q y/2)/(B^2+1)
  have hκ : 0 < κ := div_pos (by linarith) (by positivity)
  let T := fun x => Q x+K*(W x*G x)
  have hT (x : ℝ) (hx : a ≤ x) (hy : x ≤ b) : W x*H x≤T x := by
    have hh := mul_le_mul_of_nonneg_right (hW x hx hy).2 (sq_nonneg (u x))
    dsimp [H,T,Q]
    nlinarith only [hh]
  have hTnon (x : ℝ) (hx : a ≤ x) (hy : x ≤ b) : 0 ≤ T x :=
    (mul_nonneg (hW x hx hy).1 (hpoint x hx hy)).trans (hT x hx hy)
  have hTloc (x : ℝ) (hx : y-δ≤x) (hy : x≤y+δ) : κ*(H y/2)≤T x := by
    have hax : a≤x := by linarith
    have hxb : x≤b := by linarith
    have hdist : |x-y|≤δ := abs_le.mpr ⟨by linarith,by linarith⟩
    have hqabs := hqcont y x hy₁ hy₂ hax hxb (hdist.trans_lt hδQ)
    have hhabs := hhcont x hax hxb (hdist.trans_lt hδH)
    have hQneg : Q x ≤ Q y/2 := by linarith [(abs_lt.mp hqabs).2]
    have hHpos : H y/2 ≤ H x := by linarith [(abs_lt.mp hhabs).1]
    have hW0 := (hW x hax hxb).1
    have hWq := mul_le_mul_of_nonneg_right (hW x hax hxb).2 (sq_nonneg (u x))
    have huBound := abs_le.mp (hbd x hax hxb).1
    have hsq : (u x)^2≤B^2 := by
      nlinarith [mul_nonneg (show 0≤B-u x by linarith) (show 0≤B+u x by linarith)]
    have hWB := mul_le_mul_of_nonneg_left hsq hW0
    change -W x*(u x)^2≤Q x at hWq
    have hWκ : κ≤W x := by
      dsimp [κ]
      apply (div_le_iff₀ (by positivity : 0<B^2+1)).mpr
      nlinarith only [hWB,hWq,hQneg,hW0]
    exact (mul_le_mul hWκ hHpos (by positivity) hW0).trans (hT x hax hxb)
  have hTI : HasSpectralRiemannIntegral T a b (-K+K*J) :=
    spectral_riemann_add _ _ a b _ _ hQI (spectral_riemann_scale _ a b J K hJ)
  have hpositive := spectral_riemann_local_positive T a b (-K+K*J) (y-δ) (y+δ) (κ*(H y/2))
    (by linarith) (by linarith) (by linarith) (by positivity) hTI hTnon hTloc
  have hh : K*1<K*J := by linarith only [hpositive]
  exact lt_of_mul_lt_mul_left hh hK.le

/-- Classical strict Lyapunov bound follows from the weighted
estimate and the exact pointwise diagonal maximum L/4. -/
theorem spectral_dirichlet_lyapunov_strict (u p q F W : ℝ → ℝ)
    (a b B J I x₀ : ℝ) (hab : a < b) (hB : 0 ≤ B)
    (hu : SpectralUniformIncrement u p a b)
    (hp : SpectralUniformIncrement p (fun x => q x*u x) a b)
    (hF : SpectralUniformIncrement F (fun x => (p x)^2) a b)
    (hbd : ∀ x, a ≤ x → x ≤ b → |u x| ≤ B ∧ |p x| ≤ B ∧ |q x*u x| ≤ B)
    (ha : u a=0) (hb : u b=0)
    (hx₀ : a ≤ x₀) (hx₁ : x₀ ≤ b) (hnz : u x₀≠0)
    (hW : ∀ x, a ≤ x → x ≤ b → 0 ≤ W x ∧ -W x ≤ q x)
    (hJ : HasSpectralRiemannIntegral (fun x => W x*spectralGreenDiagonal a b x) a b J)
    (hI : HasSpectralRiemannIntegral W a b I) : 4/(b-a)<I := by
  have hj := spectral_dirichlet_weighted_energy_strict u p q F W a b B J x₀ hab hB
    hu hp hF hbd ha hb hx₀ hx₁ hnz hW hJ
  have hi := spectral_riemann_mono _ _ a b J ((b-a)/4*I) hab.le hJ
    (spectral_riemann_scale W a b I ((b-a)/4) hI)
    (fun x hx hy => by
      have h := mul_le_mul_of_nonneg_left (spectral_green_upper a b x hab) (hW x hx hy).1
      change W x*spectralGreenDiagonal a b x≤(b-a)/4*W x
      linarith)
  apply (div_lt_iff₀ (sub_pos.mpr hab)).mpr
  nlinarith only [hj,hi]

end CampaignII
#print axioms CampaignII.spectral_riemann_local_positive
#print axioms CampaignII.spectral_dirichlet_weighted_energy_strict
#print axioms CampaignII.spectral_dirichlet_lyapunov_strict
#check CampaignII.spectral_dirichlet_weighted_energy_strict
