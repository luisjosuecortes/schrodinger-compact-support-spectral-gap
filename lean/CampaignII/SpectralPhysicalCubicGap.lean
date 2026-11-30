import CampaignII.SpectralPhysicalIntegral

/-! The full cubic gap for the physical integral Dirichlet equation.
This final statement quantifies over actual real functions satisfying
literal Riemann--Stieltjes integral equations on all subintervals.
No existence, transfer, root or gap hypothesis is supplied. -/
namespace CampaignII

theorem spectral_physical_cubic_gap
    (Q : ℝ → ℝ) (a b M : ℝ)
    (hab : a<b) (hM : 0≤M)
    (hQ : ∀ x y : ℝ, x≤y → |Q y-Q x|≤M*(y-x))
    (hm : ∀ x y : ℝ, x≤y → Q x≤Q y)
    (hqpos : Q a<Q b)
    (hL : ∀ x≤a, Q x=Q a)
    (hR : ∀ x≥b, Q x=Q b) :
    let T := spectralGaugeFamily Q a b M hab.le hM
      (fun x y _ hxy _ => hQ x y hxy)
    ∃ c s : ℝ → ℝ, ∃ β d₀ K R : ℝ,
      c 0=1 ∧ s 0=0 ∧
      SpectralUniformIncrement c (fun x => -s x) 0 8 ∧
      SpectralUniformIncrement s c 0 8 ∧
      2≤β ∧ β≤6 ∧ s β=0 ∧ (∀ x, 0<x → x<β → 0<s x) ∧
      0<d₀ ∧ 0<K ∧ 0≤R ∧ 0<(T 0).left.slope b ∧
      K=16*β^2*spectralDiscriminantRoot ((T 0).left.value b)
        ((T 0).right.slope b)/(T 0).left.slope b ∧
      ∀ d, d₀≤d → ∃ E₀ E₁ : ℝ,
        0<E₀ ∧ E₀<E₁ ∧ E₁<(β/d)^2 ∧
        SpectralPhysicalDirichlet E₀ d a b Q ∧
        SpectralPhysicalDirichlet E₁ d a b Q ∧
        (∀ E, E≤(β/d)^2 →
          (SpectralPhysicalDirichlet E d a b Q ↔ E=E₀ ∨ E=E₁)) ∧
        |(2*d+(b-a))^3*(E₁-E₀)-K|≤R/(2*d+(b-a)) ∧
        K/2≤(2*d+(b-a))^3*(E₁-E₀) ∧
        (2*d+(b-a))^3*(E₁-E₀)≤3*K/2 := by
  obtain ⟨c,s,β,d₀,K,R,hc0,hs0,hc,hs,hβl,hβu,hβzero,hβpos,
    hd₀,hK,hR0,hC0,hKeq,hmain⟩ :=
    spectral_gauge_cubic_gap Q a b M hab hM hQ hm hqpos hL hR
  refine ⟨c,s,β,d₀,K,R,hc0,hs0,hc,hs,hβl,hβu,hβzero,hβpos,
    hd₀,hK,hR0,hC0,hKeq,?_⟩
  intro d hd
  have hlen : a-d≤b+d := by linarith
  have hQg : SpectralPrimitiveLipschitz Q (a-d) (b+d) M :=
    fun x y _ hxy _ => hQ x y hxy
  have heq (E : ℝ) := spectral_physical_dirichlet_iff_gauge E d a b M Q hlen hM hQg
  obtain ⟨E₀,E₁,hE₀,hE₀₁,hcut,hsol₀,hsol₁,hclass,herror,hlo,hhi⟩ := hmain d hd
  exact ⟨E₀,E₁,hE₀,hE₀₁,hcut,(heq _).mpr hsol₀,(heq _).mpr hsol₁,
    fun E hE => (heq E).trans (hclass E hE),herror,hlo,hhi⟩

end CampaignII
#print axioms CampaignII.spectral_physical_cubic_gap
#check CampaignII.spectral_physical_cubic_gap
