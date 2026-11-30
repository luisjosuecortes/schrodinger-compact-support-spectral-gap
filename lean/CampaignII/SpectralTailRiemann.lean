import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A genuine real tagged-partition integral, with no topology or measure
theory imports. We use the ordinary epsilon-delta Riemann definition
over all monotone tagged partitions of a closed bounded interval.
This file proves existence of arbitrarily fine partitions, uniqueness,
a uniform-increment fundamental theorem, and explicit zero-energy
free-tail mass and kinetic integrals. The latter concern actual affine
functions on the real interval. No claim of formalizing the negative
energy sinh/cosh case or the absolutely continuous Prüfer ODE is made. -/

namespace CampaignII

open Finset
open scoped BigOperators

noncomputable section

/-- A finite partition, with nondecreasing points and arbitrary tags
inside each subinterval. Repeated points have zero contribution. -/
structure SpectralTaggedPartition (a b : ℝ) where
  n : ℕ
  point : ℕ → ℝ
  tag : ℕ → ℝ
  monotone_point : Monotone point
  first : point 0 = a
  last : point n = b
  tag_between : ∀ i < n, point i ≤ tag i ∧ tag i ≤ point (i+1)

def SpectralTaggedPartition.width {a b : ℝ}
    (p : SpectralTaggedPartition a b) (i : ℕ) : ℝ :=
  p.point (i+1)-p.point i

def SpectralTaggedPartition.riemannSum {a b : ℝ}
    (p : SpectralTaggedPartition a b) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ range p.n, f (p.tag i)*p.width i

def SpectralTaggedPartition.fine {a b : ℝ}
    (p : SpectralTaggedPartition a b) (delta : ℝ) : Prop :=
  ∀ i < p.n, p.width i < delta

/-- The full tagged-partition definition, not a single sequence of sums. -/
def HasSpectralRiemannIntegral (f : ℝ → ℝ) (a b I : ℝ) : Prop :=
  ∀ eps > 0, ∃ delta > 0, ∀ p : SpectralTaggedPartition a b,
    p.fine delta → |p.riemannSum f-I| < eps

theorem spectral_telescoping (g : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (g (i+1)-g i)) = g n-g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem SpectralTaggedPartition.width_nonneg {a b : ℝ}
    (p : SpectralTaggedPartition a b) (i : ℕ) : 0 ≤ p.width i :=
  sub_nonneg.mpr (p.monotone_point (Nat.le_succ i))

theorem SpectralTaggedPartition.width_sum {a b : ℝ}
    (p : SpectralTaggedPartition a b) :
    (∑ i ∈ range p.n, p.width i) = b-a := by
  unfold SpectralTaggedPartition.width
  rw [spectral_telescoping, p.first, p.last]

/-- Archimedean upper bound derived directly from the cached Cauchy
construction of the real numbers, without an Archimedean import. -/
theorem spectral_real_nat_upper (x : ℝ) : ∃ n : ℕ, x < (n : ℝ) := by
  induction x using Real.ind_mk with
  | h f =>
    obtain ⟨q, hq, hbound⟩ := f.bounded' 0
    have hreal : Real.mk f ≤ (q : ℝ) :=
      Real.mk_le_of_forall_le ⟨0, fun i _ =>
        Rat.cast_le.2 (le_of_lt ((abs_lt.1 (hbound i)).2))⟩
    have hnum : 0 ≤ (q.num : ℝ) :=
      Int.cast_nonneg.mpr (Rat.num_nonneg.mpr hq.le)
    have hden : 1 ≤ (q.den : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr q.den_nz)
    have hqnum : (q : ℝ) ≤ (q.num : ℝ) := by
      rw [Rat.cast_def]
      exact div_le_self hnum hden
    have habs : (q.num : ℝ) ≤ (q.num.natAbs : ℝ) := by
      simpa only [Int.cast_natCast] using
        (Int.cast_le.mpr (Int.le_natAbs (a := q.num)) :
          (q.num : ℝ) ≤ ((q.num.natAbs : ℤ) : ℝ))
    refine ⟨q.num.natAbs+1, ?_⟩
    rw [Nat.cast_succ]
    linarith

/-- Fine partitions exist for every positive mesh bound. -/
theorem spectral_fine_partition (a b delta : ℝ)
    (hab : a ≤ b) (hd : 0 < delta) :
    ∃ p : SpectralTaggedPartition a b, p.fine delta := by
  obtain ⟨n, hn⟩ := spectral_real_nat_upper ((b-a)/delta)
  have hnpos : 0 < (n : ℝ) := lt_of_le_of_lt
    (div_nonneg (sub_nonneg.mpr hab) hd.le) hn
  let h : ℝ := (b-a)/(n : ℝ)
  have hh : 0 ≤ h := div_nonneg (sub_nonneg.mpr hab) hnpos.le
  have hhsmall : h < delta := by
    change (b-a)/(n : ℝ) < delta
    apply (div_lt_iff₀ hnpos).2
    have ht := (div_lt_iff₀ hd).1 hn
    simpa [mul_comm] using ht
  let p : SpectralTaggedPartition a b :=
    { n := n
      point := fun i => a+(i : ℝ)*h
      tag := fun i => a+(i : ℝ)*h
      monotone_point := fun i j hij =>
        add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hh) a
      first := by simp
      last := by
        dsimp [h]
        rw [mul_div_cancel₀ _ (ne_of_gt hnpos)]
        ring
      tag_between := fun i _ => ⟨le_rfl,
        add_le_add_left (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Nat.le_succ i)) hh) a⟩ }
  refine ⟨p, ?_⟩
  intro i _
  have hwidth : p.width i = h := by
    dsimp [p, SpectralTaggedPartition.width]
    rw [Nat.cast_succ]
    ring
  rw [hwidth]
  exact hhsmall

theorem spectral_riemann_unique (f : ℝ → ℝ) (a b I J : ℝ)
    (hab : a ≤ b) (hI : HasSpectralRiemannIntegral f a b I)
    (hJ : HasSpectralRiemannIntegral f a b J) : I = J := by
  by_contra hne
  have hp : 0 < |I-J| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨dI, hdI, hsumI⟩ := hI (|I-J|/2) (div_pos hp (by norm_num))
  obtain ⟨dJ, hdJ, hsumJ⟩ := hJ (|I-J|/2) (div_pos hp (by norm_num))
  obtain ⟨p, hpmesh⟩ := spectral_fine_partition a b (min dI dJ) hab
    (lt_min hdI hdJ)
  have hi := hsumI p (fun i hi => (hpmesh i hi).trans_le (min_le_left _ _))
  have hj := hsumJ p (fun i hi => (hpmesh i hi).trans_le (min_le_right _ _))
  have ht : |I-J| ≤ |p.riemannSum f-I|+|p.riemannSum f-J| := by
    have he : I-J = (I-p.riemannSum f)+(p.riemannSum f-J) := by ring
    calc
      |I-J| = |(I-p.riemannSum f)+(p.riemannSum f-J)| := congrArg abs he
      _ ≤ |I-p.riemannSum f|+|p.riemannSum f-J| := abs_add _ _
      _ = _ := by rw [abs_sub_comm I (p.riemannSum f)]
  linarith

/-- Uniform first-order increment hypothesis. For a C¹ primitive on
a compact interval this follows from uniform continuity of its derivative
and the mean value theorem; that implication is not asserted here. -/
def SpectralUniformIncrement (F f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ eps > 0, ∃ delta > 0, ∀ u z v : ℝ,
    a ≤ u → u ≤ z → z ≤ v → v ≤ b → v-u < delta →
      |F v-F u-f z*(v-u)| ≤ eps*(v-u)

/-- Actual Riemann fundamental theorem under the uniform increment
hypothesis. The proof works for arbitrary real functions satisfying it. -/
theorem spectral_riemann_ftc (F f : ℝ → ℝ) (a b : ℝ)
    (hab : a ≤ b) (h : SpectralUniformIncrement F f a b) :
    HasSpectralRiemannIntegral f a b (F b-F a) := by
  intro eps he
  let eta := eps/(b-a+1)
  have hden : 0 < b-a+1 := by linarith
  have heta : 0 < eta := div_pos he hden
  obtain ⟨delta, hd, hincr⟩ := h eta heta
  refine ⟨delta, hd, fun p hp => ?_⟩
  let err : ℕ → ℝ := fun i => F (p.point (i+1))-F (p.point i) -
    f (p.tag i)*p.width i
  have hlocal : ∀ i ∈ range p.n, |err i| ≤ eta*p.width i := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hu : a ≤ p.point i := calc
      a = p.point 0 := p.first.symm
      _ ≤ _ := p.monotone_point (Nat.zero_le i)
    have hv : p.point (i+1) ≤ b := calc
      p.point (i+1) ≤ p.point p.n := p.monotone_point (Nat.succ_le_of_lt hi')
      _ = b := p.last
    exact hincr _ _ _ hu (p.tag_between i hi').1
      (p.tag_between i hi').2 hv (hp i hi')
  have hsumErr : (∑ i ∈ range p.n, err i) = F b-F a-p.riemannSum f := by
    unfold err SpectralTaggedPartition.riemannSum
    rw [Finset.sum_sub_distrib]
    have htel := spectral_telescoping (fun i => F (p.point i)) p.n
    rw [htel, p.first, p.last]
  have hbound : |F b-F a-p.riemannSum f| ≤ eta*(b-a) := calc
    _ = |∑ i ∈ range p.n, err i| := by rw [hsumErr]
    _ ≤ ∑ i ∈ range p.n, |err i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range p.n, eta*p.width i := Finset.sum_le_sum hlocal
    _ = _ := by rw [← Finset.mul_sum, p.width_sum]
  have hlt : eta*(b-a) < eps := by
    have heq : eta*(b-a+1) = eps := div_mul_cancel₀ _ (ne_of_gt hden)
    linarith
  rw [abs_sub_comm]
  exact hbound.trans_lt hlt

/-- Multiplication by any real constant preserves the integral. -/
theorem spectral_riemann_scale (f : ℝ → ℝ) (a b I c : ℝ)
    (h : HasSpectralRiemannIntegral f a b I) :
    HasSpectralRiemannIntegral (fun x => c*f x) a b (c*I) := by
  intro eps he
  have hden : 0 < |c|+1 := by linarith [abs_nonneg c]
  obtain ⟨delta, hd, hsum⟩ := h (eps/(|c|+1)) (div_pos he hden)
  refine ⟨delta, hd, fun p hp => ?_⟩
  have hs : p.riemannSum (fun x => c*f x) = c*p.riemannSum f := by
    unfold SpectralTaggedPartition.riemannSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs, ← mul_sub, abs_mul]
  have hi := hsum p hp
  have hmul := mul_le_mul_of_nonneg_left hi.le (abs_nonneg c)
  have hcancel : (eps/(|c|+1))*(|c|+1) = eps :=
    div_mul_cancel₀ _ (ne_of_gt hden)
  have hpos : 0 < eps/(|c|+1) := div_pos he hden
  linarith

/-- A constant real function has the exact rectangle integral. -/
theorem spectral_riemann_constant (a b c : ℝ) :
    HasSpectralRiemannIntegral (fun _ => c) a b (c*(b-a)) := by
  intro eps he
  refine ⟨1, by norm_num, fun p _ => ?_⟩
  unfold SpectralTaggedPartition.riemannSum
  rw [← Finset.mul_sum, p.width_sum, sub_self, abs_zero]
  exact he

/-- Uniform first-order control of the cubic primitive on [0,d].
The proof uses bounds for the actual function x² at arbitrary real tags. -/
theorem spectral_square_increment (d : ℝ) (hd : 0 ≤ d) :
    SpectralUniformIncrement (fun x => x^3/3) (fun x => x^2) 0 d := by
  intro eps he
  let delta := eps/(2*d+1)
  have hden : 0 < 2*d+1 := by linarith
  have hdelta : 0 < delta := div_pos he hden
  refine ⟨delta, hdelta, ?_⟩
  intro u z v hu huz hzv hv hmesh
  have hz : 0 ≤ z := hu.trans huz
  have huv := huz.trans hzv
  have hgap : 0 ≤ v-u := sub_nonneg.mpr huv
  have hv0 : 0 ≤ v := hz.trans hzv
  have hsqU : u^2 ≤ z^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr huz) (add_nonneg hz hu)]
  have hsqV : z^2 ≤ v^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hzv) (add_nonneg hv0 hz)]
  have huvprod : u^2 ≤ v*u := by
    nlinarith [mul_nonneg hu hgap]
  have hvuprod : v*u ≤ v^2 := by
    nlinarith [mul_nonneg hv0 hgap]
  let m := (v^2+v*u+u^2)/3
  have hmlo : u^2 ≤ m := by dsimp [m]; linarith
  have hmhi : m ≤ v^2 := by dsimp [m]; linarith
  have habs : |m-z^2| ≤ v^2-u^2 := by
    apply abs_le.mpr
    constructor <;> linarith
  have hupper : v^2-u^2 ≤ (2*d)*(v-u) := by
    nlinarith [mul_nonneg hgap (show 0 ≤ 2*d-v-u by linarith)]
  have hsmall : (2*d)*(v-u) ≤ eps := by
    have hle := mul_le_mul_of_nonneg_left hmesh.le
      (show 0 ≤ 2*d by linarith)
    have hcancel : delta*(2*d+1) = eps :=
      div_mul_cancel₀ _ (ne_of_gt hden)
    linarith
  have heq : v^3/3-u^3/3-z^2*(v-u) = (m-z^2)*(v-u) := by
    dsimp [m]
    ring
  dsimp only
  rw [heq, abs_mul, abs_of_nonneg hgap]
  exact mul_le_mul_of_nonneg_right (habs.trans (hupper.trans hsmall)) hgap

/-- Exact integral of the square on a genuine real interval. -/
theorem spectral_riemann_square (d : ℝ) (hd : 0 ≤ d) :
    HasSpectralRiemannIntegral (fun x => x^2) 0 d (d^3/3) := by
  have h := spectral_riemann_ftc (fun x => x^3/3) (fun x => x^2) 0 d hd
    (spectral_square_increment d hd)
  simpa using h

/-- Zero-energy Dirichlet exterior solution u(x)=s*x, mass integral. -/
theorem spectral_zero_tail_mass (d s : ℝ) (hd : 0 ≤ d) :
    HasSpectralRiemannIntegral (fun x => (s*x)^2) 0 d (s^2*d^3/3) := by
  have h := spectral_riemann_scale (fun x => x^2) 0 d (d^3/3) (s^2)
    (spectral_riemann_square d hd)
  have hfun : (fun x : ℝ => s^2*x^2) = (fun x : ℝ => (s*x)^2) := by
    funext x
    ring
  have hval : s^2*(d^3/3) = s^2*d^3/3 := by ring
  rwa [hfun, hval] at h

/-- Zero-energy Dirichlet exterior solution u(x)=s*x, kinetic integral.
Its ordinary derivative is the constant s (derivative API unavailable). -/
theorem spectral_zero_tail_kinetic (d s : ℝ) :
    HasSpectralRiemannIntegral (fun _ => s^2) 0 d (s^2*d) := by
  simpa using spectral_riemann_constant 0 d (s^2)

/-! The following product rule derives the continuous energy identity
from uniform first-order increments of actual bounded functions. -/

/-- A local increment estimate from a uniformly controlled derivative. -/
theorem spectral_increment_lipschitz (F f : ℝ → ℝ) (u z v B eta : ℝ)
    (huv : u ≤ v) (heta : eta ≤ 1)
    (hf : |f z| ≤ B)
    (h : |F v-F u-f z*(v-u)| ≤ eta*(v-u)) :
    |F v-F u| ≤ (B+1)*(v-u) := by
  have hgap : 0 ≤ v-u := sub_nonneg.mpr huv
  have ht : |F v-F u| ≤
      |F v-F u-f z*(v-u)|+|f z*(v-u)| := by
    calc
      _ = |(F v-F u-f z*(v-u))+f z*(v-u)| := by
        congr 1
        ring
      _ ≤ _ := abs_add _ _
  rw [abs_mul, abs_of_nonneg hgap] at ht
  calc
    _ ≤ eta*(v-u)+|f z| * (v-u) := ht.trans (add_le_add_right h _)
    _ ≤ 1*(v-u)+B*(v-u) := add_le_add
      (mul_le_mul_of_nonneg_right heta hgap)
      (mul_le_mul_of_nonneg_right hf hgap)
    _ = _ := by ring

/-- Product rule for uniformly differentiable, bounded real functions
on the interval, proved with quantitative finite increment estimates. -/
theorem spectral_increment_product (F G f g : ℝ → ℝ) (a b B : ℝ)
    (hB : 0 ≤ B)
    (hF : SpectralUniformIncrement F f a b)
    (hG : SpectralUniformIncrement G g a b)
    (hbd : ∀ x, a ≤ x → x ≤ b →
      |F x| ≤ B ∧ |G x| ≤ B ∧ |f x| ≤ B ∧ |g x| ≤ B) :
    SpectralUniformIncrement (fun x => F x*G x)
      (fun x => f x*G x+F x*g x) a b := by
  intro eps he
  let C := B+1
  have hC : 0 < C := by dsimp [C]; linarith
  have hC1 : 1 ≤ C := by dsimp [C]; linarith
  have hBC : B ≤ C := by dsimp [C]; linarith
  have hC2 : C ≤ C^2 := by
    nlinarith [mul_nonneg hC.le (sub_nonneg.mpr hC1)]
  have hden : 0 < 4*C^2 := mul_pos (by norm_num) (pow_pos hC _)
  let eta := min 1 (eps/(4*C^2))
  have heta : 0 < eta := lt_min (by norm_num) (div_pos he hden)
  have heta1 : eta ≤ 1 := min_le_left _ _
  have hetae : eta ≤ eps/(4*C^2) := min_le_right _ _
  obtain ⟨dF, hdF, hFin⟩ := hF eta heta
  obtain ⟨dG, hdG, hGin⟩ := hG eta heta
  refine ⟨min dF (min dG eta), lt_min hdF (lt_min hdG heta), ?_⟩
  intro u z v hu huz hzv hv hsmall
  have huv := huz.trans hzv
  have hgap : 0 ≤ v-u := sub_nonneg.mpr huv
  have hsmallF : v-u < dF := hsmall.trans_le (min_le_left _ _)
  have hsmallG : v-u < dG := hsmall.trans_le
    ((min_le_right dF _).trans (min_le_left _ _))
  have hsmalleta : v-u ≤ eta := hsmall.le.trans
    ((min_le_right dF _).trans (min_le_right _ _))
  have hbu := hbd u hu (huv.trans hv)
  have hbz := hbd z (hu.trans huz) (hzv.trans hv)
  have hbv := hbd v (hu.trans huv) hv
  have hFerr := hFin u z v hu huz hzv hv hsmallF
  have hGerr := hGin u z v hu huz hzv hv hsmallG
  have hFuz := hFin u z z hu huz le_rfl (hzv.trans hv)
    (lt_of_le_of_lt (by linarith : z-u ≤ v-u) hsmallF)
  have hGzv := hGin z z v (hu.trans huz) le_rfl hzv hv
    (lt_of_le_of_lt (by linarith : v-z ≤ v-u) hsmallG)
  have hFu : |F u-F z| ≤ C*(v-u) := by
    rw [abs_sub_comm]
    exact (spectral_increment_lipschitz F f u z z B eta huz heta1 hbz.2.2.1 hFuz).trans
      (mul_le_mul_of_nonneg_left (by linarith : z-u ≤ v-u) hC.le)
  have hGv : |G v-G z| ≤ C*(v-u) :=
    (spectral_increment_lipschitz G g z z v B eta hzv heta1 hbz.2.2.2 hGzv).trans
      (mul_le_mul_of_nonneg_left (by linarith : v-z ≤ v-u) hC.le)
  have herrmul (x y : ℝ) (hx : |x| ≤ eta*(v-u)) (hy : |y| ≤ C) :
      |x*y| ≤ C^2*eta*(v-u) := by
    rw [abs_mul]
    calc
      _ ≤ (eta*(v-u))*C := mul_le_mul hx hy (abs_nonneg _) (mul_nonneg heta.le hgap)
      _ = C*(eta*(v-u)) := by ring
      _ ≤ C^2*(eta*(v-u)) := mul_le_mul_of_nonneg_right hC2 (mul_nonneg heta.le hgap)
      _ = _ := by ring
  have hcross (x y : ℝ) (hx : |x| ≤ C) (hy : |y| ≤ C*(v-u)) :
      |x*(v-u)*y| ≤ C^2*eta*(v-u) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hgap]
    have hx' : |x| * (v-u) ≤ C*(v-u) := mul_le_mul_of_nonneg_right hx hgap
    calc
      _ ≤ (C*(v-u))*(C*(v-u)) :=
        mul_le_mul hx' hy (abs_nonneg _) (mul_nonneg hC.le hgap)
      _ = (C^2*(v-u))*(v-u) := by ring
      _ ≤ (C^2*eta)*(v-u) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsmalleta (sq_nonneg C)) hgap
      _ = _ := by ring
  let E1 := (F v-F u-f z*(v-u))*G v
  let E2 := f z*(v-u)*(G v-G z)
  let E3 := (G v-G u-g z*(v-u))*F u
  let E4 := g z*(v-u)*(F u-F z)
  have h1 : |E1| ≤ C^2*eta*(v-u) := herrmul _ _ hFerr (hbv.2.1.trans hBC)
  have h2 : |E2| ≤ C^2*eta*(v-u) := hcross _ _ (hbz.2.2.1.trans hBC) hGv
  have h3 : |E3| ≤ C^2*eta*(v-u) := herrmul _ _ hGerr (hbu.1.trans hBC)
  have h4 : |E4| ≤ C^2*eta*(v-u) := hcross _ _ (hbz.2.2.2.trans hBC) hFu
  have heq : F v*G v-F u*G u-(f z*G z+F z*g z)*(v-u) =
      E1+E2+E3+E4 := by dsimp [E1,E2,E3,E4]; ring
  have hcoeff : 4*C^2*eta ≤ eps := by
    calc
      _ ≤ (4*C^2)*(eps/(4*C^2)) := mul_le_mul_of_nonneg_left hetae hden.le
      _ = eps := mul_div_cancel₀ _ (ne_of_gt hden)
  change |F v*G v-F u*G u-(f z*G z+F z*g z)*(v-u)| ≤ eps*(v-u)
  rw [heq]
  calc
    _ ≤ |E1+E2+E3|+|E4| := abs_add _ _
    _ ≤ |E1+E2|+|E3|+|E4| := add_le_add_right (abs_add _ _) _
    _ ≤ |E1|+|E2|+|E3|+|E4| :=
      add_le_add_right (add_le_add_right (abs_add _ _) _) _
    _ ≤ (4*C^2*eta)*(v-u) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff hgap

/-- The exact continuous endpoint identity for free negative-energy tails,
expressed for actual functions and their uniformly controlled derivatives.
This is a Riemann integral theorem, not a finite-dimensional budget lemma.
The hypotheses hold for a smooth solution of u'=p, p'=k²u on [0,d];
that smooth-to-uniform-increment implication and the construction of
sinh/cosh are outside the cached formal scope. -/
theorem spectral_negative_tail_energy (u p : ℝ → ℝ) (d k B : ℝ)
    (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hu : SpectralUniformIncrement u p 0 d)
    (hp : SpectralUniformIncrement p (fun x => k^2*u x) 0 d)
    (hbd : ∀ x, 0 ≤ x → x ≤ d →
      |u x| ≤ B ∧ |p x| ≤ B ∧ |k^2*u x| ≤ B)
    (h0 : u 0 = 0) :
    HasSpectralRiemannIntegral (fun x => (p x)^2+k^2*(u x)^2)
      0 d (u d*p d) := by
  have hprod := spectral_increment_product u p p (fun x => k^2*u x) 0 d B
    hB hu hp (fun x hx hxd =>
      ⟨(hbd x hx hxd).1, (hbd x hx hxd).2.1,
        (hbd x hx hxd).2.1, (hbd x hx hxd).2.2⟩)
  have h := spectral_riemann_ftc (fun x => u x*p x)
    (fun x => p x*p x+u x*(k^2*u x)) 0 d hd hprod
  have heq : (fun x => p x*p x+u x*(k^2*u x)) =
      (fun x => (p x)^2+k^2*(u x)^2) := by funext x; ring
  rw [heq] at h
  simpa [h0] using h

/-! The conserved free-tail quantity and the two separate endpoint
integrals. All identities below refer to the tagged integral above. -/

theorem spectral_increment_linear (F G f g : ℝ → ℝ) (a b c : ℝ)
    (hF : SpectralUniformIncrement F f a b)
    (hG : SpectralUniformIncrement G g a b) :
    SpectralUniformIncrement (fun x => F x+c*G x)
      (fun x => f x+c*g x) a b := by
  intro eps he
  have hden : 0 < |c|+1 := by linarith [abs_nonneg c]
  let eta := eps/(|c|+1)
  have heta : 0 < eta := div_pos he hden
  obtain ⟨dF,hdF,hFin⟩ := hF eta heta
  obtain ⟨dG,hdG,hGin⟩ := hG eta heta
  refine ⟨min dF dG, lt_min hdF hdG, ?_⟩
  intro u z v hu huz hzv hv hs
  have hA := hFin u z v hu huz hzv hv (hs.trans_le (min_le_left _ _))
  have hB := hGin u z v hu huz hzv hv (hs.trans_le (min_le_right _ _))
  let A := F v-F u-f z*(v-u)
  let B := G v-G u-g z*(v-u)
  have heq : (F v+c*G v)-(F u+c*G u)-(f z+c*g z)*(v-u) = A+c*B := by
    dsimp [A,B]
    ring
  change |(F v+c*G v)-(F u+c*G u)-(f z+c*g z)*(v-u)| ≤ eps*(v-u)
  rw [heq]
  have hcancel : eta*(|c|+1) = eps := div_mul_cancel₀ _ (ne_of_gt hden)
  calc
    _ ≤ |A|+|c*B| := abs_add _ _
    _ = |A|+|c| * |B| := by rw [abs_mul]
    _ ≤ eta*(v-u)+|c| * (eta*(v-u)) :=
      add_le_add hA (mul_le_mul_of_nonneg_left hB (abs_nonneg c))
    _ = (eta*(|c|+1))*(v-u) := by ring
    _ = _ := by rw [hcancel]

theorem spectral_increment_congr (F f g : ℝ → ℝ) (a b : ℝ)
    (h : SpectralUniformIncrement F f a b)
    (he : ∀ x, a ≤ x → x ≤ b → f x = g x) :
    SpectralUniformIncrement F g a b := by
  intro eps hpos
  obtain ⟨delta,hd,hh⟩ := h eps hpos
  refine ⟨delta,hd,?_⟩
  intro u z v hu huz hzv hv hs
  rw [← he z (hu.trans huz) (hzv.trans hv)]
  exact hh u z v hu huz hzv hv hs

theorem spectral_increment_id (a b : ℝ) :
    SpectralUniformIncrement (fun x => x) (fun _ => 1) a b := by
  intro eps he
  refine ⟨1, by norm_num, ?_⟩
  intro u z v hu huz hzv hv _
  simp only [one_mul,sub_self,abs_zero]
  exact mul_nonneg he.le (sub_nonneg.mpr (huz.trans hzv))

/-- Conservation of the free negative-energy quantity, on the whole
real interval. No spectral eigenfunction identification is assumed. -/
theorem spectral_negative_tail_invariant (u p : ℝ → ℝ) (d k B : ℝ)
    (hB : 0 ≤ B)
    (hu : SpectralUniformIncrement u p 0 d)
    (hp : SpectralUniformIncrement p (fun x => k^2*u x) 0 d)
    (hbd : ∀ x, 0 ≤ x → x ≤ d →
      |u x| ≤ B ∧ |p x| ≤ B ∧ |k^2*u x| ≤ B)
    (h0 : u 0 = 0) (x : ℝ) (hx : 0 ≤ x) (hxd : x ≤ d) :
    (p x)^2-k^2*(u x)^2 = (p 0)^2 := by
  have hpp := spectral_increment_product p p (fun t => k^2*u t)
    (fun t => k^2*u t) 0 d B hB hp hp (fun t ht htd =>
      ⟨(hbd t ht htd).2.1, (hbd t ht htd).2.1,
        (hbd t ht htd).2.2, (hbd t ht htd).2.2⟩)
  have huu := spectral_increment_product u u p p 0 d B hB hu hu
    (fun t ht htd => ⟨(hbd t ht htd).1,(hbd t ht htd).1,
      (hbd t ht htd).2.1,(hbd t ht htd).2.1⟩)
  let Q := fun t => p t*p t+(-(k^2))*(u t*u t)
  have hq := spectral_increment_linear (fun t => p t*p t) (fun t => u t*u t)
    (fun t => k^2*u t*p t+p t*(k^2*u t))
    (fun t => p t*u t+u t*p t) 0 d (-(k^2)) hpp huu
  have hzero : SpectralUniformIncrement Q (fun _ => 0) 0 d := by
    apply spectral_increment_congr Q _ (fun _ => 0) 0 d hq
    intro t _ _
    ring
  have hsub : SpectralUniformIncrement Q (fun _ => 0) 0 x := by
    intro eps he
    obtain ⟨delta,hd,hh⟩ := hzero eps he
    refine ⟨delta,hd,?_⟩
    intro a z b ha haz hzb hb hs
    exact hh a z b ha haz hzb (hb.trans hxd) hs
  have hqint := spectral_riemann_ftc Q (fun _ => 0) 0 x hx hsub
  have hconst : HasSpectralRiemannIntegral (fun _ => (0:ℝ)) 0 x 0 := by
    simpa using spectral_riemann_constant 0 x 0
  have heq := spectral_riemann_unique (fun _ => 0) 0 x (Q x-Q 0) 0 hx hqint hconst
  dsimp [Q] at heq
  rw [h0] at heq
  nlinarith

/-- Separate mass and kinetic energy integrals for a nonzero-energy
free tail, stated in a denominator-free normalization. The derivative
premises are uniform increment estimates on actual functions. -/
theorem spectral_negative_tail_separate (u p : ℝ → ℝ) (d k B : ℝ)
    (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hu : SpectralUniformIncrement u p 0 d)
    (hp : SpectralUniformIncrement p (fun x => k^2*u x) 0 d)
    (hbd : ∀ x, 0 ≤ x → x ≤ d →
      |u x| ≤ B ∧ |p x| ≤ B ∧ |k^2*u x| ≤ B)
    (h0 : u 0 = 0) :
    HasSpectralRiemannIntegral (fun x => 2*k^2*(u x)^2)
      0 d (u d*p d-(p 0)^2*d) ∧
    HasSpectralRiemannIntegral (fun x => 2*(p x)^2)
      0 d (u d*p d+(p 0)^2*d) := by
  have hprod := spectral_increment_product u p p (fun x => k^2*u x) 0 d B
    hB hu hp (fun x hx hxd =>
      ⟨(hbd x hx hxd).1,(hbd x hx hxd).2.1,
        (hbd x hx hxd).2.1,(hbd x hx hxd).2.2⟩)
  have hinv := spectral_negative_tail_invariant u p d k B hB hu hp hbd h0
  have hM := spectral_increment_linear (fun x => u x*p x) (fun x => x)
    (fun x => p x*p x+u x*(k^2*u x)) (fun _ => 1)
    0 d (-(p 0)^2) hprod (spectral_increment_id 0 d)
  have hK := spectral_increment_linear (fun x => u x*p x) (fun x => x)
    (fun x => p x*p x+u x*(k^2*u x)) (fun _ => 1)
    0 d ((p 0)^2) hprod (spectral_increment_id 0 d)
  have hm : SpectralUniformIncrement (fun x => u x*p x+(-(p 0)^2)*x)
      (fun x => 2*k^2*(u x)^2) 0 d := by
    apply spectral_increment_congr _ _ _ 0 d hM
    intro x hx hxd
    have h := hinv x hx hxd
    change p x*p x+u x*(k^2*u x)+(-(p 0)^2)*1 = 2*k^2*(u x)^2
    rw [mul_one]
    nlinarith only [h]
  have hk : SpectralUniformIncrement (fun x => u x*p x+(p 0)^2*x)
      (fun x => 2*(p x)^2) 0 d := by
    apply spectral_increment_congr _ _ _ 0 d hK
    intro x hx hxd
    have h := hinv x hx hxd
    change p x*p x+u x*(k^2*u x)+(p 0)^2*1 = 2*(p x)^2
    rw [mul_one]
    nlinarith only [h]
  constructor
  · have h := spectral_riemann_ftc _ _ 0 d hd hm
    have he : (u d*p d+(-(p 0)^2)*d)-(u 0*p 0+(-(p 0)^2)*0) =
        u d*p d-(p 0)^2*d := by rw [h0]; ring
    rw [he] at h
    exact h
  · have h := spectral_riemann_ftc _ _ 0 d hd hk
    simpa [h0] using h

end

#print axioms spectral_increment_linear
#print axioms spectral_increment_congr
#print axioms spectral_increment_id
#print axioms spectral_negative_tail_invariant
#print axioms spectral_negative_tail_separate
#print axioms spectral_increment_lipschitz
#print axioms spectral_increment_product
#print axioms spectral_negative_tail_energy
#print axioms spectral_real_nat_upper
#print axioms spectral_fine_partition
#print axioms spectral_riemann_unique
#print axioms spectral_riemann_ftc
#print axioms spectral_riemann_scale
#print axioms spectral_riemann_constant
#print axioms spectral_square_increment
#print axioms spectral_riemann_square
#print axioms spectral_zero_tail_mass
#print axioms spectral_zero_tail_kinetic

end CampaignII

/-!
## Conventional continuous refinement (not kernel-verified)

Under the hypotheses of the separate continuous Prüfer phase-defect
theorem, let N=n+1, omega>0, W=V+M>=0, and
D = integral W sin(theta)^2 / omega. Let P = integral min(W,eps)
for eps>0. Both endpoint phases lie in [0,N*pi], and the lifted
angle is absolutely continuous with theta'=omega-W*sin(theta)^2/omega.

For 0<beta<=pi/2, put r(y)=dist(y,pi*Z) and let
g(y)=max(0,1-r(y)^2/beta^2). This continuous pi-periodic cutoff takes
values in [0,1], and its integral over one period equals
2*integral_0^beta (1-r^2/beta^2) dr = 4*beta/3.
Its primitive G is C^1. The absolutely continuous chain rule gives
  omega*integral g(theta) = G(theta(b))-G(theta(a))
                            + integral g(theta)*W*sin(theta)^2/omega
                         <= 4*N*beta/3 + D.
The endpoint bound follows from monotonicity of G, not theta.

Writing f=min(W,eps), pointwise f <= eps*g(theta)+(1-g(theta))*W.
The sine chord inequality on [0,pi/2] implies
  1-g(theta) <= r(theta)^2/beta^2
             <= pi^2*sin(theta)^2/(4*beta^2).
Consequently
  P <= 4*eps*N*beta/(3*omega)
       + (eps/omega+pi^2*omega/(4*beta^2))*D.
When P>0 choose beta=min(pi/2,3*omega*P/(8*eps*N)).
Then D >= P/[2*(eps/omega+pi^2*omega/(4*beta^2))].
In the range omega*P<=4*pi*eps*N/3 this is
  D >= omega*P^3/[2*eps*P^2+(32/9)*pi^2*eps^2*N^2].
Otherwise the bound is omega*P/[2*(eps+omega^2)].
For P=0 use D>=0. The small-P cubic denominator improves the
previous chord-based coefficient 8 to 32/9. This is not a claim of
improvement over every possible optimized exact-sine bound, nor a
claim of publication novelty.

## Independent conventional audit

The other-authored spectral-truncated-potential-rigidity proof
uses the discontinuous indicator cutoff instead. The primitive is
Lipschitz; the only nondifferentiable levels are k*pi plus or minus beta.
For each level the derivative of an absolutely continuous theta
vanishes almost everywhere on its preimage, so the composition
chain rule holds almost everywhere there too. Integrating gives the
claimed occupation bound; outside that set sin^2(theta)>=sin^2(beta).
The balance beta=min(pi/4,omega*P/(4*eps*N)) and the factor 8 in the
cubic denominator are correct. No global monotonicity of theta is
needed. The current SpectralTruncatedRigidity.lean proves the four
conditional scalar rearrangements, not the analytic hypotheses.
The quadratic cutoff above avoids exceptional-level chain rules.

## Cached-analysis boundary

The pinned cache lacks Mathlib.Analysis and Mathlib.MeasureTheory
compiled artifacts, including Mathlib.Analysis.SpecialFunctions.
Trigonometric.Deriv, Mathlib.Analysis.Calculus.Deriv.Mul,
Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic and
Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus.
The genuine tagged-integral/ODE identities in this module do not
certify the conventional cutoff refinement, the usual calculus API,
sinh/cosh construction, the AC chain rule or Schrödinger spectral theory.
-/
