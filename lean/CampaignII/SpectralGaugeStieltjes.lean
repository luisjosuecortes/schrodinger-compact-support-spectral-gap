import CampaignII.SpectralWronskianPoincare

/-! The continuous primitive gauge avoids differentiating the potential's
primitive at every point. Mixed sums integrate `g dx + F dQ`, with Q
Lipschitz, and the actual uniform increment equations give their limit.
No Lebesgue FTC, existence of a potential primitive, or operator domain
is asserted in this lightweight module. -/
namespace CampaignII
open Finset
open scoped BigOperators

def SpectralPrimitiveLipschitz (Q : ℝ → ℝ) (a b B : ℝ) : Prop :=
  ∀ x y, a ≤ x → x ≤ y → y ≤ b → |Q y-Q x| ≤ B*(y-x)

def SpectralPrimitiveMonotone (Q : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x y, a ≤ x → x ≤ y → y ≤ b → Q x ≤ Q y

def SpectralTaggedPartition.mixedSum {a b : ℝ}
    (P : SpectralTaggedPartition a b) (g F Q : ℝ → ℝ) : ℝ :=
  ∑ i ∈ range P.n, (g (P.tag i)*P.width i +
    F (P.tag i)*(Q (P.point (i+1))-Q (P.point i)))

def HasSpectralMixedIntegral (g F Q : ℝ → ℝ) (a b I : ℝ) : Prop :=
  ∀ eps > 0, ∃ delta > 0, ∀ P : SpectralTaggedPartition a b,
    P.fine delta → |P.mixedSum g F Q-I| < eps

/-- Product integration with a Lipschitz, possibly nondifferentiable,
primitive. The conclusion quantifies over every sufficiently fine tagged
partition, not a single chosen numerical mesh. -/
theorem spectral_mixed_ftc (F Z f g Q : ℝ → ℝ) (a b B : ℝ)
    (hab : a ≤ b) (hB : 1 ≤ B)
    (hF : SpectralUniformIncrement F f a b)
    (hZ : SpectralUniformIncrement Z (fun x => g x-Q x*f x) a b)
    (hQ : SpectralPrimitiveLipschitz Q a b B)
    (hbd : ∀ x, a ≤ x → x ≤ b → |Q x| ≤ B ∧ |f x| ≤ B) :
    HasSpectralMixedIntegral g F Q a b
      ((Z b+Q b*F b)-(Z a+Q a*F a)) := by
  intro eps he
  let C := 1+B+2*B*(B+1)
  have hB0 : 0 ≤ B := by linarith
  have hC : 0 < C := by dsimp [C]; positivity
  let eta := min 1 (eps/(C*(b-a+1)))
  have hden : 0 < C*(b-a+1) := mul_pos hC (by linarith)
  have heta : 0 < eta := lt_min (by norm_num) (div_pos he hden)
  have heta1 : eta ≤ 1 := min_le_left _ _
  obtain ⟨dF,hdF,hFin⟩ := hF eta heta
  obtain ⟨dZ,hdZ,hZin⟩ := hZ eta heta
  refine ⟨min dF (min dZ eta),lt_min hdF (lt_min hdZ heta),?_⟩
  intro P hP
  let W := fun x => Z x+Q x*F x
  let err := fun i : ℕ => W (P.point (i+1))-W (P.point i)-
    (g (P.tag i)*P.width i+F (P.tag i)*(Q (P.point (i+1))-Q (P.point i)))
  have hl : ∀ i ∈ range P.n, |err i| ≤ C*eta*P.width i := by
    intro i hi
    have hi' := mem_range.mp hi
    let x := P.point i
    let t := P.tag i
    let y := P.point (i+1)
    have hx : a ≤ x := P.first ▸ P.monotone_point (Nat.zero_le i)
    have hy : y ≤ b := P.last ▸ P.monotone_point (Nat.succ_le_of_lt hi')
    have hxt : x ≤ t := (P.tag_between i hi').1
    have hty : t ≤ y := (P.tag_between i hi').2
    have hw : 0 ≤ y-x := sub_nonneg.mpr (hxt.trans hty)
    have hsmall : y-x < min dF (min dZ eta) := hP i hi'
    have hsF : y-x < dF := hsmall.trans_le (min_le_left _ _)
    have hsZ : y-x < dZ := hsmall.trans_le ((min_le_right dF _).trans (min_le_left _ _))
    have hsE : y-x ≤ eta := hsmall.le.trans ((min_le_right dF _).trans (min_le_right _ _))
    have hb := hbd t (hx.trans hxt) (hty.trans hy)
    have eF := hFin x t y hx hxt hty hy hsF
    have eZ := hZin x t y hx hxt hty hy hsZ
    have ex := hFin x t t hx hxt le_rfl (hty.trans hy)
      (lt_of_le_of_lt (by linarith : t-x ≤ y-x) hsF)
    have ey := hFin t t y (hx.trans hxt) le_rfl hty hy
      (lt_of_le_of_lt (by linarith : y-t ≤ y-x) hsF)
    have hFx : |F x-F t| ≤ (B+1)*(y-x) := by
      rw [abs_sub_comm]
      exact (spectral_increment_lipschitz F f x t t B eta hxt heta1 hb.2 ex).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have hFy : |F y-F t| ≤ (B+1)*(y-x) :=
      (spectral_increment_lipschitz F f t t y B eta hty heta1 hb.2 ey).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have hQx : |Q x-Q t| ≤ B*(y-x) := by
      rw [abs_sub_comm]
      exact (hQ x t hx hxt (hty.trans hy)).trans
        (mul_le_mul_of_nonneg_left (by linarith) hB0)
    have hQy : |Q y-Q t| ≤ B*(y-x) :=
      (hQ t y (hx.trans hxt) hty hy).trans
        (mul_le_mul_of_nonneg_left (by linarith) hB0)
    let e1 := Z y-Z x-(g t-Q t*f t)*(y-x)
    let e2 := Q t*(F y-F x-f t*(y-x))
    let e3 := (Q y-Q t)*(F y-F t)
    let e4 := -( (Q x-Q t)*(F x-F t))
    have h1 : |e1| ≤ eta*(y-x) := eZ
    have h2 : |e2| ≤ B*eta*(y-x) := by
      dsimp [e2]
      rw [abs_mul, mul_assoc]
      exact mul_le_mul hb.1 eF (abs_nonneg _) hB0
    have cross (qv fv : ℝ) (hqv : |qv| ≤ B*(y-x))
        (hfv : |fv| ≤ (B+1)*(y-x)) :
        |qv*fv| ≤ B*(B+1)*eta*(y-x) := by
      rw [abs_mul]
      calc
        _ ≤ (B*(y-x))*((B+1)*(y-x)) :=
          mul_le_mul hqv hfv (abs_nonneg _) (mul_nonneg hB0 hw)
        _ = (B*(B+1)*(y-x))*(y-x) := by ring
        _ ≤ (B*(B+1)*eta)*(y-x) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsE (by positivity)) hw
    have h3 : |e3| ≤ B*(B+1)*eta*(y-x) := cross _ _ hQy hFy
    have h4 : |e4| ≤ B*(B+1)*eta*(y-x) := by
      dsimp [e4]
      rw [abs_neg]
      exact cross _ _ hQx hFx
    change |W y-W x-(g t*(y-x)+F t*(Q y-Q x))| ≤ C*eta*(y-x)
    have heq : W y-W x-(g t*(y-x)+F t*(Q y-Q x))=e1+e2+e3+e4 := by
      dsimp [W,e1,e2,e3,e4]; ring
    rw [heq]
    calc
      _ ≤ |e1+e2+e3|+|e4| := abs_add _ _
      _ ≤ |e1+e2|+|e3|+|e4| := add_le_add_right (abs_add _ _) _
      _ ≤ |e1|+|e2|+|e3|+|e4| := add_le_add_right (add_le_add_right (abs_add _ _) _) _
      _ ≤ C*eta*(y-x) := by dsimp [C]; linarith only [h1,h2,h3,h4]
  have hsum : (∑ i ∈ range P.n, err i) = W b-W a-P.mixedSum g F Q := by
    unfold err SpectralTaggedPartition.mixedSum
    rw [sum_sub_distrib]
    have ht := spectral_telescoping (fun i => W (P.point i)) P.n
    rw [ht, P.first,P.last]
  have hbnd : |W b-W a-P.mixedSum g F Q| ≤ C*eta*(b-a) := calc
    _ = |∑ i ∈ range P.n, err i| := by rw [hsum]
    _ ≤ ∑ i ∈ range P.n, |err i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range P.n, C*eta*P.width i := sum_le_sum hl
    _ = _ := by rw [← mul_sum, P.width_sum]
  have hcoeff : eta*(C*(b-a+1)) ≤ eps :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  have hstrict : C*eta*(b-a) < eps := by
    nlinarith only [hcoeff,mul_pos hC heta]
  change |P.mixedSum g F Q-(W b-W a)| < eps
  rw [abs_sub_comm]
  exact hbnd.trans_lt hstrict

/-- Positive comparison for actual mixed integrals when the primitive
is nondecreasing. No a.e. derivative of Q is needed. -/
theorem spectral_mixed_lower (g F Q : ℝ → ℝ) (a b I m c : ℝ)
    (hab : a ≤ b) (hI : HasSpectralMixedIntegral g F Q a b I)
    (hQ : SpectralPrimitiveMonotone Q a b)
    (hg : ∀ x, a ≤ x → x ≤ b → m ≤ g x)
    (hF : ∀ x, a ≤ x → x ≤ b → c ≤ F x) :
    m*(b-a)+c*(Q b-Q a) ≤ I := by
  by_contra hn
  have hp : 0 < m*(b-a)+c*(Q b-Q a)-I := by linarith
  obtain ⟨delta,hd,hint⟩ := hI _ (half_pos hp)
  obtain ⟨P,hP⟩ := spectral_fine_partition a b delta hab hd
  have hl : ∀ i ∈ range P.n,
      m*P.width i+c*(Q (P.point (i+1))-Q (P.point i)) ≤
      g (P.tag i)*P.width i+F (P.tag i)*(Q (P.point (i+1))-Q (P.point i)) := by
    intro i hi
    have hi' := mem_range.mp hi
    have hx : a ≤ P.point i := calc
      a = P.point 0 := P.first.symm
      _ ≤ _ := P.monotone_point (Nat.zero_le i)
    have hy : P.point (i+1) ≤ b := calc
      _ ≤ P.point P.n := P.monotone_point (Nat.succ_le_of_lt hi')
      _ = b := P.last
    have ht := P.tag_between i hi'
    have hq := hQ _ _ hx (P.monotone_point (Nat.le_succ i)) hy
    exact add_le_add (mul_le_mul_of_nonneg_right (hg _ (hx.trans ht.1) (ht.2.trans hy)) (P.width_nonneg i))
      (mul_le_mul_of_nonneg_right (hF _ (hx.trans ht.1) (ht.2.trans hy)) (sub_nonneg.mpr hq))
  have hs := sum_le_sum hl
  have ht := spectral_telescoping (fun i => Q (P.point i)) P.n
  rw [sum_add_distrib,← mul_sum, P.width_sum, ← mul_sum, ht, P.first,P.last] at hs
  have hi := hint P hP
  change m*(b-a)+c*(Q b-Q a) ≤ P.mixedSum g F Q at hs
  linarith [(abs_lt.mp hi).2]

/-- Gauge system with physical slope p=z+Qu and energy E. -/
def SpectralGaugeEquations (u p z Q : ℝ → ℝ) (a b E : ℝ) : Prop :=
  SpectralUniformIncrement u p a b ∧
  SpectralUniformIncrement z (fun x => -Q x*p x-E*u x) a b ∧
  ∀ x, a ≤ x → x ≤ b → p x=z x+Q x*u x

theorem spectral_gauge_restrict (u p z Q : ℝ → ℝ) (a b c d E : ℝ)
    (hac : a ≤ c) (hdb : d ≤ b) (h : SpectralGaugeEquations u p z Q a b E) :
    SpectralGaugeEquations u p z Q c d E :=
  ⟨spectral_increment_restrict _ _ _ _ _ _ hac hdb h.1,
    spectral_increment_restrict _ _ _ _ _ _ hac hdb h.2.1,
    fun x hx hy => h.2.2 x (hac.trans hx) (hy.trans hdb)⟩

/-- Zero-energy slopes are Stieltjes primitives of the actual value. -/
theorem spectral_gauge_slope_lower (u p z Q : ℝ → ℝ) (a b B c : ℝ)
    (hab : a ≤ b) (hB : 1 ≤ B)
    (h : SpectralGaugeEquations u p z Q a b 0)
    (hQ : SpectralPrimitiveLipschitz Q a b B)
    (hm : SpectralPrimitiveMonotone Q a b)
    (hbd : ∀ x, a ≤ x → x ≤ b → |Q x| ≤ B ∧ |p x| ≤ B)
    (hu : ∀ x, a ≤ x → x ≤ b → c ≤ u x) :
    c*(Q b-Q a) ≤ p b-p a := by
  have hz : SpectralUniformIncrement z (fun x => (0:ℝ)-Q x*p x) a b := by
    apply spectral_increment_congr _ _ _ a b h.2.1
    intro x _ _; ring
  have hi := spectral_mixed_ftc u z p (fun _ => 0) Q a b B hab hB h.1 hz hQ hbd
  rw [← h.2.2 b hab le_rfl,← h.2.2 a le_rfl hab] at hi
  have hl := spectral_mixed_lower (fun _ => 0) u Q a b _ 0 c hab hi hm
    (fun _ _ _ => le_rfl) hu
  simpa only [zero_mul,zero_add] using hl

/-- The gauge Wronskian needs no regularity assumption on the derivative
of Q. The physical Wronskian equals the modified one algebraically. -/
theorem spectral_gauge_wronskian (u p z v r w Q : ℝ → ℝ) (a b B E F : ℝ)
    (hB : 0 ≤ B)
    (hu : SpectralGaugeEquations u p z Q a b E)
    (hv : SpectralGaugeEquations v r w Q a b F)
    (hbd : ∀ x, a ≤ x → x ≤ b → |u x| ≤ B ∧ |p x| ≤ B ∧ |z x| ≤ B ∧
      |v x| ≤ B ∧ |r x| ≤ B ∧ |w x| ≤ B ∧
      |-Q x*p x-E*u x| ≤ B ∧ |-Q x*r x-F*v x| ≤ B) :
    SpectralUniformIncrement (fun x => u x*w x-z x*v x)
      (fun x => (E-F)*u x*v x) a b := by
  have h1 := spectral_increment_product u w p (fun x => -Q x*r x-F*v x) a b B hB hu.1 hv.2.1
    (fun x hx hy => by
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := hbd x hx hy
      exact ⟨h1,h6,h2,h8⟩)
  have h2 := spectral_increment_product z v (fun x => -Q x*p x-E*u x) r a b B hB hu.2.1 hv.1
    (fun x hx hy => by
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := hbd x hx hy
      exact ⟨h3,h4,h7,h5⟩)
  have h := spectral_increment_subtract _ _ _ _ a b h1 h2
  apply spectral_increment_congr _ _ _ a b h
  intro x hx hy
  dsimp only
  rw [hu.2.2 x hx hy, hv.2.2 x hx hy]
  ring

/-- Mixed energy of the physical Dirichlet equation. -/
theorem spectral_gauge_energy (u p z Q : ℝ → ℝ) (a b B E : ℝ)
    (hab : a ≤ b) (hB : 1 ≤ B)
    (h : SpectralGaugeEquations u p z Q a b E)
    (hQ : SpectralPrimitiveLipschitz Q a b B)
    (hbd : ∀ x, a ≤ x → x ≤ b → |u x| ≤ B ∧ |p x| ≤ B ∧ |z x| ≤ B ∧
      |Q x| ≤ B ∧ |-Q x*p x-E*u x| ≤ B) :
    HasSpectralMixedIntegral (fun x => p x*p x-E*u x*u x)
      (fun x => u x*u x) Q a b (u b*p b-u a*p a) := by
  have hB0 : 0 ≤ B := by linarith
  have hF := spectral_increment_product u u p p a b B hB0 h.1 h.1
    (fun x hx hy => by
      obtain ⟨hu,hp,_,_,_⟩ := hbd x hx hy
      exact ⟨hu,hu,hp,hp⟩)
  have hZ0 := spectral_increment_product u z p (fun x => -Q x*p x-E*u x) a b B hB0 h.1 h.2.1
    (fun x hx hy => by
      obtain ⟨hu,hp,hz,_,hz'⟩ := hbd x hx hy
      exact ⟨hu,hz,hp,hz'⟩)
  have hZ : SpectralUniformIncrement (fun x => u x*z x)
      (fun x => p x*p x-E*u x*u x-Q x*(p x*u x+u x*p x)) a b := by
    apply spectral_increment_congr _ _ _ a b hZ0
    intro x hx hy
    dsimp only
    rw [h.2.2 x hx hy]
    ring
  let C := B+2*B*B
  have hBC : B ≤ C := by dsimp [C]; nlinarith
  have hC : 1 ≤ C := hB.trans hBC
  have hQC : SpectralPrimitiveLipschitz Q a b C := fun x y hx hxy hy =>
    (hQ x y hx hxy hy).trans (mul_le_mul_of_nonneg_right hBC (sub_nonneg.mpr hxy))
  have hi := spectral_mixed_ftc (fun x => u x*u x) (fun x => u x*z x)
    (fun x => p x*u x+u x*p x) (fun x => p x*p x-E*u x*u x) Q a b C hab hC hF hZ hQC
    (fun x hx hy => by
      obtain ⟨hu,hp,hz,hq,hzp⟩ := hbd x hx hy
      refine ⟨hq.trans hBC,?_⟩
      calc
        _ ≤ |p x*u x|+|u x*p x| := abs_add _ _
        _ = |p x| * |u x| + |u x| * |p x| := by rw [abs_mul,abs_mul]
        _ ≤ B*B+B*B := add_le_add (mul_le_mul hp hu (abs_nonneg _) hB0)
          (mul_le_mul hu hp (abs_nonneg _) hB0)
        _ ≤ C := by dsimp [C]; linarith)
  have he : (u b*z b+Q b*(u b*u b))-(u a*z a+Q a*(u a*u a)) = u b*p b-u a*p a := by
    rw [h.2.2 b hab le_rfl,h.2.2 a le_rfl hab]; ring
  change HasSpectralMixedIntegral (fun x => p x*p x-E*u x*u x) (fun x => u x*u x) Q a b
    ((u b*z b+Q b*(u b*u b))-(u a*z a+Q a*(u a*u a))) at hi
  rwa [he] at hi

end CampaignII

#print axioms CampaignII.spectral_mixed_ftc
#print axioms CampaignII.spectral_mixed_lower
#print axioms CampaignII.spectral_gauge_slope_lower
#print axioms CampaignII.spectral_gauge_wronskian
#print axioms CampaignII.spectral_gauge_energy
