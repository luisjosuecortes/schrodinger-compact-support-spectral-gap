import CampaignII.SpectralPhysicalCubicGap

/-! The real solution space with a left Dirichlet condition has
dimension at most one, in the physical integral formulation. This
ensures that the two distinct lowest energies are not obtained by
discarding a multiplicity in the real ODE solution space. -/
namespace CampaignII

theorem spectral_physical_left_dirichlet_proportional
    (u p v r Q : ℝ → ℝ) (a b E M : ℝ)
    (hab : a≤b) (hM : 0≤M) (hQ : SpectralPrimitiveLipschitz Q a b M)
    (hu : SpectralPhysicalIntegralEquations u p Q a b E)
    (hv : SpectralPhysicalIntegralEquations v r Q a b E)
    (hua : u a=0) (hva : v a=0)
    (hn : ∃ x, a≤x ∧ x≤b ∧ v x≠0) :
    ∃ c : ℝ, ∀ x, a≤x → x≤b → u x=c*v x ∧ p x=c*r x := by
  obtain ⟨z,hz⟩ := spectral_physical_integral_to_gauge u p Q a b E M hab hM hQ hu
  obtain ⟨w,hw⟩ := spectral_physical_integral_to_gauge v r Q a b E M hab hM hQ hv
  let U := SpectralGaugeSolutionOn.ofEquations hab hz
  let V := SpectralGaugeSolutionOn.ofEquations hab hw
  let T := spectralGaugeFamily Q a b M hab hM hQ E
  have hU (x : ℝ) (hx : a≤x) (hy : x≤b) :
      u x=p a*T.right.value x ∧ p x=p a*T.right.slope x := by
    have h := spectral_gauge_fundamental_representation T U x hx hy
    change u x=u a*T.left.value x+p a*T.right.value x ∧
      p x=u a*T.left.slope x+p a*T.right.slope x ∧ _ at h
    rw [hua,zero_mul,zero_add,zero_mul,zero_add] at h
    exact ⟨h.1,h.2.1⟩
  have hV (x : ℝ) (hx : a≤x) (hy : x≤b) :
      v x=r a*T.right.value x ∧ r x=r a*T.right.slope x := by
    have h := spectral_gauge_fundamental_representation T V x hx hy
    change v x=v a*T.left.value x+r a*T.right.value x ∧
      r x=v a*T.left.slope x+r a*T.right.slope x ∧ _ at h
    rw [hva,zero_mul,zero_add,zero_mul,zero_add] at h
    exact ⟨h.1,h.2.1⟩
  have hra : r a≠0 := by
    intro he
    obtain ⟨x,hx,hy,hx0⟩ := hn
    have h := (hV x hx hy).1
    rw [he,zero_mul] at h
    exact hx0 h
  refine ⟨p a/r a,?_⟩
  intro x hx hy
  have h := hU x hx hy
  have h' := hV x hx hy
  have hc : (p a/r a)*r a=p a := div_mul_cancel₀ _ hra
  constructor
  · rw [h.1,h'.1,←mul_assoc,hc]
  · rw [h.2,h'.2,←mul_assoc,hc]

end CampaignII
#print axioms CampaignII.spectral_physical_left_dirichlet_proportional
