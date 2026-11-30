import CampaignII.SpectralWeightedLyapunovStrict
import CampaignII.SpectralGaugeStieltjes
import CampaignII.SpectralUniformCalculus

/-! Nonpositive-energy exclusion for actual scalar and gauge
Dirichlet solutions with nonnegative potential. The kinetic
primitive is constructed from the increment equations. -/
namespace CampaignII
open Finset
open scoped BigOperators

/-- The kinetic primitive no longer needs to be supplied as a
hypothesis once primitive existence is available. -/
theorem spectral_kinetic_primitive_exists (u p : ℝ → ℝ) (a b : ℝ)
    (hab : a ≤ b) (hu : SpectralUniformIncrement u p a b) :
    ∃ F : ℝ → ℝ, F a=0 ∧ SpectralUniformIncrement F (fun x => (p x)^2) a b := by
  have hp := spectral_increment_derivative_uniform_continuous u p a b hu
  have hsq := spectral_uc_mul p p a b hab hp hp
  exact spectral_primitive_exists _ a b hab (by simpa only [pow_two] using hsq)

/-- Discharge the kinetic primitive in the signed strict weighted
Lyapunov theorem using the actual primitive existence theorem. -/
theorem spectral_dirichlet_weighted_energy_strict_auto (u p q W : ℝ → ℝ)
    (a b B J x₀ : ℝ) (hab : a < b) (hB : 0 ≤ B)
    (hu : SpectralUniformIncrement u p a b)
    (hp : SpectralUniformIncrement p (fun x => q x*u x) a b)
    (hbd : ∀ x, a ≤ x → x ≤ b → |u x| ≤ B ∧ |p x| ≤ B ∧ |q x*u x| ≤ B)
    (ha : u a=0) (hb : u b=0)
    (hx₀ : a ≤ x₀) (hx₁ : x₀ ≤ b) (hnz : u x₀≠0)
    (hW : ∀ x, a ≤ x → x ≤ b → 0 ≤ W x ∧ -W x ≤ q x)
    (hJ : HasSpectralRiemannIntegral (fun x => W x*spectralGreenDiagonal a b x) a b J) :
    1 < J := by
  obtain ⟨F,_,hF⟩ := spectral_kinetic_primitive_exists u p a b hab.le hu
  exact spectral_dirichlet_weighted_energy_strict u p q F W a b B J x₀
    hab hB hu hp hF hbd ha hb hx₀ hx₁ hnz hW hJ

/-- A mixed integral with monotone Stieltjes primitive dominates
an ordinary Riemann integral when its time integrand dominates
the latter and its Stieltjes integrand is nonnegative. -/
theorem spectral_mixed_riemann_domination (f g h Q : ℝ → ℝ) (a b I J : ℝ)
    (hab : a ≤ b)
    (hf : HasSpectralRiemannIntegral f a b I)
    (hg : HasSpectralMixedIntegral g h Q a b J)
    (hQ : SpectralPrimitiveMonotone Q a b)
    (hle : ∀ x, a ≤ x → x ≤ b → f x≤g x ∧ 0≤h x) : I≤J := by
  apply le_of_not_gt
  intro hn
  let eps := (I-J)/2
  have he : 0<eps := by dsimp [eps]; linarith
  obtain ⟨df,hdf,hf'⟩ := hf eps he
  obtain ⟨dg,hdg,hg'⟩ := hg eps he
  obtain ⟨P,hP⟩ := spectral_fine_partition a b (min df dg) hab (lt_min hdf hdg)
  have hterm (i : ℕ) (hi : i∈range P.n) :
      f (P.tag i)*P.width i ≤
        g (P.tag i)*P.width i+h (P.tag i)*(Q (P.point (i+1))-Q (P.point i)) := by
    have hi' := mem_range.mp hi
    have ht := P.tag_between i hi'
    have hx : a≤P.point i := calc
      a = P.point 0 := P.first.symm
      _ ≤ _ := P.monotone_point (Nat.zero_le i)
    have hy : P.point (i+1)≤b := calc
      P.point (i+1) ≤ P.point P.n := P.monotone_point (Nat.succ_le_of_lt hi')
      _ = b := P.last
    have hpt := hle (P.tag i) (hx.trans ht.1) (ht.2.trans hy)
    have h1 := mul_le_mul_of_nonneg_right hpt.1 (P.width_nonneg i)
    have h2 := mul_nonneg hpt.2
      (sub_nonneg.mpr (hQ _ _ hx (P.monotone_point (Nat.le_succ i)) hy))
    linarith only [h1,h2]
  have hs := Finset.sum_le_sum hterm
  change P.riemannSum f ≤ P.mixedSum g h Q at hs
  have h1 := abs_lt.mp (hf' P (fun i hi => (hP i hi).trans_le (min_le_left _ _)))
  have h2 := abs_lt.mp (hg' P (fun i hi => (hP i hi).trans_le (min_le_right _ _)))
  dsimp [eps] at h1 h2
  linarith [h1.1,h2.2]

/-- If a Dirichlet function has nonpositive total kinetic primitive
increase, both it and its actual slope vanish everywhere. -/
theorem spectral_dirichlet_zero_of_kinetic_nonpositive (u p F : ℝ → ℝ)
    (a b : ℝ) (hab : a<b)
    (hu : SpectralUniformIncrement u p a b)
    (hF : SpectralUniformIncrement F (fun x => (p x)^2) a b)
    (ha : u a=0) (hb : u b=0) (hK : F b-F a≤0) :
    ∀ x, a≤x → x≤b → u x=0 ∧ p x=0 := by
  have hzero (x : ℝ) (hx : a≤x) (hy : x≤b) : u x=0 := by
    apply Classical.byContradiction
    intro hn
    have hpos := spectral_dirichlet_kinetic_positive u p F a b x hab hu hF ha hb hx hy hn
    linarith
  intro x hx hy
  exact ⟨hzero x hx hy,spectral_increment_constant_closed u p a b 0 x hab hu hzero hx hy⟩

/-- The literal scalar Schrödinger equation with pointwise
nonnegative potential cannot have a nontrivial Dirichlet solution
at E<=0. No energy identity or kinetic primitive is an assumption. -/
theorem spectral_dirichlet_nonpositive_energy_zero (u p V : ℝ → ℝ)
    (a b E B : ℝ) (hab : a<b) (hB : 0≤B) (hE : E≤0)
    (hu : SpectralUniformIncrement u p a b)
    (hp : SpectralUniformIncrement p (fun x => (V x-E)*u x) a b)
    (hbd : ∀ x, a≤x → x≤b → |u x|≤B ∧ |p x|≤B ∧ |(V x-E)*u x|≤B)
    (hV : ∀ x, a≤x → x≤b → 0≤V x)
    (ha : u a=0) (hb : u b=0) :
    ∀ x, a≤x → x≤b → u x=0 ∧ p x=0 := by
  obtain ⟨F,_,hF⟩ := spectral_kinetic_primitive_exists u p a b hab.le hu
  have hkin := spectral_riemann_ftc F (fun x => (p x)^2) a b hab.le hF
  have henergy := spectral_ode_energy u p (fun x => V x-E) a b B hab.le hB hu hp hbd
  rw [ha,hb,zero_mul,zero_mul,sub_zero] at henergy
  have hK := spectral_riemann_mono (fun x => (p x)^2)
    (fun x => (p x)^2+(V x-E)*(u x)^2) a b _ 0 hab.le hkin henergy
    (fun x hx hy => by
      have hh := mul_nonneg (sub_nonneg.mpr (hE.trans (hV x hx hy))) (sq_nonneg (u x))
      change (p x)^2≤(p x)^2+(V x-E)*(u x)^2
      linarith)
  exact spectral_dirichlet_zero_of_kinetic_nonpositive u p F a b hab hu hF ha hb hK

/-- The scalar Dirichlet eigenvalue condition implies positive
energy when there is an actual nonzero solution value. -/
theorem spectral_dirichlet_positive_energy (u p V : ℝ → ℝ)
    (a b E B x₀ : ℝ) (hab : a<b) (hB : 0≤B)
    (hu : SpectralUniformIncrement u p a b)
    (hp : SpectralUniformIncrement p (fun x => (V x-E)*u x) a b)
    (hbd : ∀ x, a≤x → x≤b → |u x|≤B ∧ |p x|≤B ∧ |(V x-E)*u x|≤B)
    (hV : ∀ x, a≤x → x≤b → 0≤V x)
    (ha : u a=0) (hb : u b=0)
    (hx₀ : a≤x₀) (hx₁ : x₀≤b) (hnz : u x₀≠0) : 0<E := by
  apply lt_of_not_ge
  intro hE
  exact hnz (spectral_dirichlet_nonpositive_energy_zero u p V a b E B
    hab hB hE hu hp hbd hV ha hb x₀ hx₀ hx₁).1

/-- The same exclusion holds in the gauge formulation. The primitive
Q may be nondifferentiable: monotonicity expresses nonnegative
potential and the mixed energy theorem supplies its actual integral. -/
theorem spectral_gauge_dirichlet_nonpositive_energy_zero (u p z Q : ℝ → ℝ)
    (a b E B : ℝ) (hab : a<b) (hB : 1≤B) (hE : E≤0)
    (h : SpectralGaugeEquations u p z Q a b E)
    (hQ : SpectralPrimitiveLipschitz Q a b B)
    (hm : SpectralPrimitiveMonotone Q a b)
    (hbd : ∀ x, a≤x → x≤b → |u x|≤B ∧ |p x|≤B ∧ |z x|≤B ∧
      |Q x|≤B ∧ |-Q x*p x-E*u x|≤B)
    (ha : u a=0) (hb : u b=0) :
    ∀ x, a≤x → x≤b → u x=0 ∧ p x=0 ∧ z x=0 := by
  obtain ⟨F,_,hF⟩ := spectral_kinetic_primitive_exists u p a b hab.le h.1
  have hkin := spectral_riemann_ftc F (fun x => (p x)^2) a b hab.le hF
  have henergy := spectral_gauge_energy u p z Q a b B E hab.le hB h hQ hbd
  rw [ha,hb,zero_mul,zero_mul,sub_zero] at henergy
  have hK := spectral_mixed_riemann_domination (fun x => (p x)^2)
    (fun x => p x*p x-E*u x*u x) (fun x => u x*u x) Q a b _ 0
    hab.le hkin henergy hm (fun x hx hy => by
      have h1 := mul_nonneg (neg_nonneg.mpr hE) (sq_nonneg (u x))
      change (p x)^2≤p x*p x-E*u x*u x ∧ 0≤u x*u x
      constructor
      · nlinarith only [h1]
      · nlinarith only [sq_nonneg (u x)])
  have hzero := spectral_dirichlet_zero_of_kinetic_nonpositive u p F a b hab h.1 hF ha hb hK
  intro x hx hy
  obtain ⟨hu,hp⟩ := hzero x hx hy
  have hz := h.2.2 x hx hy
  rw [hu,hp,mul_zero,add_zero] at hz
  exact ⟨hu,hp,hz.symm⟩

theorem spectral_gauge_dirichlet_positive_energy (u p z Q : ℝ → ℝ)
    (a b E B x₀ : ℝ) (hab : a<b) (hB : 1≤B)
    (h : SpectralGaugeEquations u p z Q a b E)
    (hQ : SpectralPrimitiveLipschitz Q a b B)
    (hm : SpectralPrimitiveMonotone Q a b)
    (hbd : ∀ x, a≤x → x≤b → |u x|≤B ∧ |p x|≤B ∧ |z x|≤B ∧
      |Q x|≤B ∧ |-Q x*p x-E*u x|≤B)
    (ha : u a=0) (hb : u b=0)
    (hx₀ : a≤x₀) (hx₁ : x₀≤b) (hnz : u x₀≠0) : 0<E := by
  apply lt_of_not_ge
  intro hE
  exact hnz (spectral_gauge_dirichlet_nonpositive_energy_zero u p z Q a b E B
    hab hB hE h hQ hm hbd ha hb x₀ hx₀ hx₁).1

end CampaignII
#print axioms CampaignII.spectral_kinetic_primitive_exists
#print axioms CampaignII.spectral_dirichlet_weighted_energy_strict_auto
#print axioms CampaignII.spectral_mixed_riemann_domination
#print axioms CampaignII.spectral_dirichlet_zero_of_kinetic_nonpositive
#print axioms CampaignII.spectral_dirichlet_nonpositive_energy_zero
#print axioms CampaignII.spectral_dirichlet_positive_energy
#print axioms CampaignII.spectral_gauge_dirichlet_nonpositive_energy_zero
#print axioms CampaignII.spectral_gauge_dirichlet_positive_energy
#check CampaignII.spectral_dirichlet_positive_energy
#check CampaignII.spectral_gauge_dirichlet_positive_energy
