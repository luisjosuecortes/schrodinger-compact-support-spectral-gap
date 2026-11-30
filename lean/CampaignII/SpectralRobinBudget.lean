import CampaignII.SpectralContinuousODE

/-! Actual real-interval energy and endpoint coupling for the continuous
ODE. Integrability premises are explicit tagged Riemann integrals. -/
namespace CampaignII
open Finset
open scoped BigOperators

theorem spectral_riemann_add (f g : ℝ → ℝ) (a b I J : ℝ)
    (hf : HasSpectralRiemannIntegral f a b I)
    (hg : HasSpectralRiemannIntegral g a b J) :
    HasSpectralRiemannIntegral (fun x => f x+g x) a b (I+J) := by
  intro eps he
  obtain ⟨df,hdf,hf'⟩ := hf (eps/2) (by positivity)
  obtain ⟨dg,hdg,hg'⟩ := hg (eps/2) (by positivity)
  refine ⟨min df dg,lt_min hdf hdg,?_⟩
  intro p hp
  have hsum : p.riemannSum (fun x => f x+g x) =
      p.riemannSum f+p.riemannSum g := by
    unfold SpectralTaggedPartition.riemannSum
    simp only [add_mul,Finset.sum_add_distrib]
  rw [hsum,show p.riemannSum f+p.riemannSum g-(I+J)=
    (p.riemannSum f-I)+(p.riemannSum g-J) by ring]
  have h1 := hf' p (fun i hi => (hp i hi).trans_le (min_le_left _ _))
  have h2 := hg' p (fun i hi => (hp i hi).trans_le (min_le_right _ _))
  exact (abs_add _ _).trans_lt (by linarith)

/-- Nonnegative square of f minus its mean gives the true integral
Cauchy--Schwarz inequality for the constant function one. -/
theorem spectral_riemann_mean_square (f : ℝ → ℝ) (a b I K : ℝ)
    (hab : a < b)
    (hf : HasSpectralRiemannIntegral f a b I)
    (hk : HasSpectralRiemannIntegral (fun x => (f x)^2) a b K) :
    I^2 ≤ (b-a)*K := by
  let L := b-a
  let c := I/L
  have hL : 0 < L := sub_pos.mpr hab
  have hscale := spectral_riemann_scale f a b I (-2*c) hf
  have hconst := spectral_riemann_constant a b (c^2)
  have h := spectral_riemann_add _ _ a b _ _
    (spectral_riemann_add _ _ a b _ _ hk hscale) hconst
  have he : (fun x => (f x)^2+(-2*c)*f x+c^2) =
      (fun x => (f x-c)^2) := by funext x; ring
  rw [he] at h
  have hzero : HasSpectralRiemannIntegral (fun _ => (0:ℝ)) a b 0 := by
    simpa using spectral_riemann_constant a b 0
  have hnon := spectral_riemann_mono (fun _ => (0:ℝ))
    (fun x => (f x-c)^2) a b 0 _ hab.le hzero h
    (fun x _ _ => sq_nonneg _)
  have hc : c*L=I := div_mul_cancel₀ _ (ne_of_gt hL)
  change 0 ≤ K+(-2*c)*I+c^2*L at hnon
  have hnon' : 0 ≤ K-c*I := by
    rw [show c^2*L=c*(c*L) by ring,hc] at hnon
    linarith
  have hm := mul_nonneg hL.le hnon'
  change I^2 ≤ L*K
  rw [show L*(K-c*I)=L*K-(c*L)*I by ring,hc] at hm
  nlinarith only [hm]

theorem spectral_ode_endpoint_kinetic (u p : ℝ → ℝ) (a b K : ℝ)
    (hab : a < b) (hu : SpectralUniformIncrement u p a b)
    (hk : HasSpectralRiemannIntegral (fun x => (p x)^2) a b K) :
    (u b-u a)^2 ≤ (b-a)*K :=
  spectral_riemann_mean_square p a b (u b-u a) K hab
    (spectral_riemann_ftc u p a b hab.le hu) hk

/-- Integrated shifted energy bound on an actual continuous solution
with real q >= -w^2 and outgoing Robin parameters. -/
theorem spectral_ode_robin_energy_budget (u p q : ℝ → ℝ)
    (a b B w hL hR I K : ℝ)
    (hab : a ≤ b) (hB : 0 ≤ B)
    (hu : SpectralUniformIncrement u p a b)
    (hp : SpectralUniformIncrement p (fun x => q x*u x) a b)
    (hbd : ∀ x, a ≤ x → x ≤ b → |u x| ≤ B ∧ |p x| ≤ B ∧ |q x*u x| ≤ B)
    (hq : ∀ x, a ≤ x → x ≤ b → -(w^2) ≤ q x)
    (hleft : p a = hL*u a) (hright : p b = -hR*u b)
    (hmass : HasSpectralRiemannIntegral (fun x => (u x)^2) a b I)
    (hkin : HasSpectralRiemannIntegral (fun x => (p x)^2) a b K) :
    K+hL*(u a)^2+hR*(u b)^2 ≤ w^2*I := by
  have hE := spectral_ode_energy u p q a b B hab hB hu hp hbd
  have hS := spectral_riemann_scale (fun x => (u x)^2) a b I (-(w^2)) hmass
  have hbase := spectral_riemann_add _ _ a b _ _ hkin hS
  have hineq := spectral_riemann_mono
    (fun x => (p x)^2+(-(w^2))*(u x)^2)
    (fun x => (p x)^2+q x*(u x)^2) a b _ _ hab hbase hE
    (fun x hx hy => add_le_add_left
      (mul_le_mul_of_nonneg_right (hq x hx hy) (sq_nonneg _)) _)
  rw [hleft,hright] at hineq
  nlinarith only [hineq]

/-- Coupling term in the continuous Robin energy budget. In particular,
opposite boundary signs strengthen the bound by the square of their
sum in absolute value. No discrete shooting approximation is used. -/
theorem spectral_ode_robin_endpoint_budget (u p q : ℝ → ℝ)
    (a b B w hL hR I K : ℝ)
    (hab : a < b) (hB : 0 ≤ B)
    (hu : SpectralUniformIncrement u p a b)
    (hp : SpectralUniformIncrement p (fun x => q x*u x) a b)
    (hbd : ∀ x, a ≤ x → x ≤ b → |u x| ≤ B ∧ |p x| ≤ B ∧ |q x*u x| ≤ B)
    (hq : ∀ x, a ≤ x → x ≤ b → -(w^2) ≤ q x)
    (hleft : p a = hL*u a) (hright : p b = -hR*u b)
    (hmass : HasSpectralRiemannIntegral (fun x => (u x)^2) a b I)
    (hkin : HasSpectralRiemannIntegral (fun x => (p x)^2) a b K) :
    (u b-u a)^2/(b-a)+hL*(u a)^2+hR*(u b)^2 ≤ w^2*I := by
  have he := spectral_ode_robin_energy_budget u p q a b B w hL hR I K
    hab.le hB hu hp hbd hq hleft hright hmass hkin
  have hk := spectral_ode_endpoint_kinetic u p a b K hab hu hkin
  have hd : (u b-u a)^2/(b-a) ≤ K :=
    (div_le_iff₀ (sub_pos.mpr hab)).mpr (by simpa only [mul_comm] using hk)
  linarith only [he,hd]

end CampaignII
#print axioms CampaignII.spectral_riemann_add
#print axioms CampaignII.spectral_riemann_mean_square
#print axioms CampaignII.spectral_ode_endpoint_kinetic
#print axioms CampaignII.spectral_ode_robin_energy_budget
#print axioms CampaignII.spectral_ode_robin_endpoint_budget
