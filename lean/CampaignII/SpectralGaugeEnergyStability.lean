import CampaignII.SpectralLinearStability
import CampaignII.SpectralGaugeStieltjes

/-! Uniform energy stability of the continuous primitive-gauge system.
The same primitive Q is used at both energies. No derivative of Q
or pointwise potential is required. -/
namespace CampaignII

/-- Convert the physical-slope gauge equations to the continuous
two-state system in the value and modified slope. -/
theorem spectral_gauge_linear_equations (u p z Q : ℝ → ℝ) (a b E : ℝ)
    (h : SpectralGaugeEquations u p z Q a b E) :
    SpectralUniformIncrement u (fun x => Q x*u x+1*z x) a b ∧
    SpectralUniformIncrement z (fun x => (-(Q x)^2-E)*u x+(-Q x)*z x) a b := by
  constructor
  · apply spectral_increment_congr _ _ _ a b h.1
    intro x hx hy
    rw [h.2.2 x hx hy]
    ring
  · apply spectral_increment_congr _ _ _ a b h.2.1
    intro x hx hy
    rw [h.2.2 x hx hy]
    ring

/-- Energy perturbation for arbitrary initial discrepancies, including
the physical slopes. Only boundedness of the common primitive and of
the two energies is needed in addition to the literal gauge equations. -/
theorem spectral_gauge_energy_stability
    (u p z v r w Q : ℝ → ℝ) (a b B L E F R S : ℝ) (n : ℕ)
    (hab : a≤b) (hB : 0≤B) (hL : 0≤L) (hR : 0≤R) (hS : 0≤S)
    (hE : |E|≤L) (hF : |F|≤L) (hn : 0<n)
    (hlen : 2*(B^2+B+L+1)*(b-a)≤(n:ℝ))
    (hu : SpectralGaugeEquations u p z Q a b E)
    (hv : SpectralGaugeEquations v r w Q a b F)
    (hQ : ∀ x, a≤x → x≤b → |Q x|≤B)
    (hiu : |u a-v a|≤S) (hiz : |z a-w a|≤S)
    (hiv : |v a|≤R) (hiw : |w a|≤R) :
    ∀ x, a≤x → x≤b →
      |u x-v x|≤(2:ℝ)^n*(S+|E-F| * ((2:ℝ)^n*R)*(x-a)) ∧
      |z x-w x|≤(2:ℝ)^n*(S+|E-F| * ((2:ℝ)^n*R)*(x-a)) ∧
      |p x-r x|≤(B+1)*((2:ℝ)^n*(S+|E-F| * ((2:ℝ)^n*R)*(x-a))) := by
  let M := B^2+B+L+1
  have hM : 0≤M := by dsimp [M]; positivity
  have hrow (G : ℝ) (hG : |G|≤L) (x : ℝ) (hx : a≤x) (hy : x≤b) :
      |Q x|+|(1:ℝ)|≤M ∧ |-(Q x)^2-G|+|-Q x|≤M := by
    have hq := hQ x hx hy
    have hsq : (Q x)^2≤B^2 := by
      rw [← sq_abs (Q x)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hq) (add_nonneg hB (abs_nonneg (Q x)))]
    have ha : |-(Q x)^2-G|≤(Q x)^2+|G| := by
      have ht := abs_add (-(Q x)^2) (-G)
      rw [abs_neg,abs_of_nonneg (sq_nonneg (Q x)),abs_neg] at ht
      simpa only [sub_eq_add_neg] using ht
    dsimp [M]
    rw [abs_one,abs_neg]
    exact ⟨by nlinarith [sq_nonneg B],by linarith⟩
  have hdiff (x : ℝ) (hx : a≤x) (hy : x≤b) :
      |Q x-Q x|+|(1:ℝ)-1|≤|E-F| ∧
      |(-(Q x)^2-E)-(-(Q x)^2-F)|+|-Q x-(-Q x)|≤|E-F| := by
    rw [show -(Q x)^2-E-(-(Q x)^2-F)=F-E by ring,abs_sub_comm F E]
    simp [abs_nonneg (E-F)]
  have he := spectral_gauge_linear_equations u p z Q a b E hu
  have hf := spectral_gauge_linear_equations v r w Q a b F hv
  have h := spectral_linear_coefficient_stability Q (fun _ => 1)
    (fun x => -(Q x)^2-E) (fun x => -Q x)
    Q (fun _ => 1) (fun x => -(Q x)^2-F) (fun x => -Q x)
    u z v w a b M R S |E-F| n hab hM hR hS (abs_nonneg _) hn hlen
    he.1 he.2 hf.1 hf.2 (hrow E hE) (hrow F hF) hdiff hiu hiz hiv hiw
  intro x hx hy
  obtain ⟨h1,h2⟩ := h x hx hy
  refine ⟨h1,h2,?_⟩
  let K := (2:ℝ)^n*(S+|E-F| * ((2:ℝ)^n*R)*(x-a))
  have hK : 0≤K := h1.trans' (abs_nonneg _)
  change |p x-r x|≤(B+1)*K
  rw [hu.2.2 x hx hy,hv.2.2 x hx hy]
  calc
    _ = |(z x-w x)+Q x*(u x-v x)| := by congr 1; ring
    _ ≤ |z x-w x|+|Q x*(u x-v x)| := abs_add _ _
    _ = |z x-w x|+|Q x| * |u x-v x| := by rw [abs_mul]
    _ ≤ K+B*K := add_le_add h2 (mul_le_mul (hQ x hx hy) h1 (abs_nonneg _) hB)
    _ = _ := by ring

/-- With identical normalized initial values the gauge state is
Lipschitz in energy, with a single explicit modulus on the whole
interval. The physical slope also has an explicit modulus. -/
theorem spectral_gauge_energy_lipschitz
    (u p z v r w Q : ℝ → ℝ) (a b B L E F : ℝ) (n : ℕ)
    (hab : a≤b) (hB : 0≤B) (hL : 0≤L) (hE : |E|≤L) (hF : |F|≤L)
    (hn : 0<n) (hlen : 2*(B^2+B+L+1)*(b-a)≤(n:ℝ))
    (hu : SpectralGaugeEquations u p z Q a b E)
    (hv : SpectralGaugeEquations v r w Q a b F)
    (hQ : ∀ x, a≤x → x≤b → |Q x|≤B)
    (hiu : u a=v a) (hiz : z a=w a) (hiv : |v a|≤1) (hiw : |w a|≤1) :
    ∀ x, a≤x → x≤b →
      |u x-v x|≤((2:ℝ)^n)^2*(b-a)*|E-F| ∧
      |z x-w x|≤((2:ℝ)^n)^2*(b-a)*|E-F| ∧
      |p x-r x|≤(B+1)*(((2:ℝ)^n)^2*(b-a)*|E-F|) := by
  have h := spectral_gauge_energy_stability u p z v r w Q a b B L E F 1 0 n
    hab hB hL (by norm_num) le_rfl hE hF hn hlen hu hv hQ
    (by rw [hiu,sub_self,abs_zero]) (by rw [hiz,sub_self,abs_zero]) hiv hiw
  intro x hx hy
  obtain ⟨h1,h2,h3⟩ := h x hx hy
  have hmono : (2:ℝ)^n*(0+|E-F| * ((2:ℝ)^n*1)*(x-a))≤
      ((2:ℝ)^n)^2*(b-a)*|E-F| := by
    have hh := mul_le_mul_of_nonneg_left (show x-a≤b-a by linarith)
      (show 0≤((2:ℝ)^n)^2*|E-F| by positivity)
    nlinarith only [hh]
  exact ⟨h1.trans hmono,h2.trans hmono,h3.trans (mul_le_mul_of_nonneg_left hmono (by linarith))⟩

end CampaignII

#print axioms CampaignII.spectral_gauge_linear_equations
#print axioms CampaignII.spectral_gauge_energy_stability
#print axioms CampaignII.spectral_gauge_energy_lipschitz
