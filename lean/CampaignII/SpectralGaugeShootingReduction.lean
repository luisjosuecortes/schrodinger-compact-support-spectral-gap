import CampaignII.SpectralGaugeFamilies
import CampaignII.SpectralGaugeTransferExistence
import CampaignII.SpectralCharacteristicPhase
import CampaignII.SpectralDirichletPositiveEnergy

/-! From the actual Dirichlet shooting predicate to a literal
characteristic for a canonical central transfer family. Nonpositive
energies are excluded separately, with all solution bounds derived. -/
namespace CampaignII

theorem spectral_gauge_shooting_positive (Q : ℝ → ℝ) (a b d E M : ℝ)
    (hab : a<b) (hd : 0≤d) (hM : 0≤M)
    (hQ : SpectralPrimitiveLipschitz Q (a-d) (b+d) M)
    (hm : SpectralPrimitiveMonotone Q (a-d) (b+d))
    (hS : SpectralGaugeDirichlet E d a b Q) : 0<E := by
  rcases hS with ⟨U,ha,hp,hb⟩
  have hlen : a-d<b+d := by linarith
  obtain ⟨B,hB,hbd⟩ := spectral_gauge_solution_bounded U.value U.slope U.gauge Q
    (a-d) (b+d) E hlen.le (spectral_primitive_lipschitz_uc Q _ _ M hM hQ) U.equations
  let C := B+M
  have hC : 1≤C := by dsimp [C]; linarith
  have hBC : B≤C := by dsimp [C]; linarith
  have hMC : M≤C := by dsimp [C]; linarith
  have hQC : SpectralPrimitiveLipschitz Q (a-d) (b+d) C := by
    intro x y hx hxy hy
    exact (hQ x y hx hxy hy).trans
      (mul_le_mul_of_nonneg_right hMC (sub_nonneg.mpr hxy))
  have hbdC : ∀ x, a-d≤x → x≤b+d →
      |U.value x|≤C ∧ |U.slope x|≤C ∧ |U.gauge x|≤C ∧
      |Q x|≤C ∧ |-Q x*U.slope x-E*U.value x|≤C := by
    intro x hx hy
    obtain ⟨h1,h2,h3,h4,h5⟩ := hbd x hx hy
    exact ⟨h1.trans hBC,h2.trans hBC,h3.trans hBC,h4.trans hBC,h5.trans hBC⟩
  by_contra! hn
  have hz := spectral_gauge_dirichlet_nonpositive_energy_zero U.value U.slope U.gauge Q
    (a-d) (b+d) E C hlen hC hn U.equations hQC hm hbdC ha hb
  exact hp (hz (a-d) le_rfl hlen.le).2.1

theorem spectral_gauge_shooting_characteristic (Q : ℝ → ℝ) (a b M d k : ℝ)
    (hab : a≤b) (hM : 0≤M) (hQ : SpectralPrimitiveLipschitz Q a b M)
    (hd : 0≤d) (hk : 0<k) (hlen : k*d≤8)
    (hL : ∀ x, a-d≤x → x≤a → Q x=Q a)
    (hR : ∀ x, b≤x → x≤b+d → Q x=Q b)
    (c s : ℝ → ℝ)
    (hc0 : c 0=1) (hs0 : s 0=0)
    (hc : SpectralUniformIncrement c (fun x => -s x) 0 8)
    (hs : SpectralUniformIncrement s c 0 8) :
    let T := spectralGaugeFamily Q a b M hab hM hQ
    let A := fun E => (T E).left.value b
    let B := fun E => (T E).right.value b
    let C := fun E => (T E).left.slope b
    let D := fun E => (T E).right.slope b
    SpectralGaugeDirichlet (k^2) d a b Q ↔
      spectralCharacteristic A B C D c s d k=0 := by
  dsimp only
  obtain ⟨F,hF⟩ := spectral_scaled_free_basis c s k d hk hd hlen hc0 hs0 hc hs
  have h := spectral_global_gauge_dirichlet_characteristic (k^2) d a b Q hd hab hL hR
    F (spectralGaugeFamily Q a b M hab hM hQ (k^2))
  obtain ⟨hl,_,hr,_⟩ := hF d
  rw [hl,hr] at h
  exact h

end CampaignII
#print axioms CampaignII.spectral_gauge_shooting_positive
#print axioms CampaignII.spectral_gauge_shooting_characteristic
