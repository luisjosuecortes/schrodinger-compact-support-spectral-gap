import CampaignII.SpectralGaugeCubicGap

/-! Exact equivalence of the continuous primitive gauge and the
physical integral Schrödinger equation. The latter does not refer to
a modified slope, a transfer matrix, or pointwise derivatives of Q.
Integrals are actual all-tag limits on every real subinterval. -/
namespace CampaignII

theorem spectral_mixed_unique (g F Q : ℝ → ℝ) (a b I J : ℝ)
    (hab : a≤b) (hI : HasSpectralMixedIntegral g F Q a b I)
    (hJ : HasSpectralMixedIntegral g F Q a b J) : I=J := by
  by_contra hne
  have hp : 0 < |I-J| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨dI,hdI,hI'⟩ := hI (|I-J|/2) (div_pos hp (by norm_num))
  obtain ⟨dJ,hdJ,hJ'⟩ := hJ (|I-J|/2) (div_pos hp (by norm_num))
  obtain ⟨P,hP⟩ := spectral_fine_partition a b (min dI dJ) hab (lt_min hdI hdJ)
  have hi := hI' P (fun i hi => (hP i hi).trans_le (min_le_left _ _))
  have hj := hJ' P (fun i hi => (hP i hi).trans_le (min_le_right _ _))
  have ht : |I-J|≤|P.mixedSum g F Q-I|+|P.mixedSum g F Q-J| := by
    have he : I-J=(I-P.mixedSum g F Q)+(P.mixedSum g F Q-J) := by ring
    calc
      _ = |(I-P.mixedSum g F Q)+(P.mixedSum g F Q-J)| := congrArg abs he
      _ ≤ |I-P.mixedSum g F Q|+|P.mixedSum g F Q-J| := abs_add _ _
      _ = _ := by rw [abs_sub_comm I (P.mixedSum g F Q)]
  linarith

/-- Physical equations u(y)-u(x)=∫p dx and
p(y)-p(x)=∫(-Eu) dx+∫u dQ, for every subinterval. -/
def SpectralPhysicalIntegralEquations
    (u p Q : ℝ → ℝ) (a b E : ℝ) : Prop :=
  SpectralUniformContinuousOn p a b ∧
  ∀ x y, a≤x → x≤y → y≤b →
    HasSpectralRiemannIntegral p x y (u y-u x) ∧
    HasSpectralMixedIntegral (fun t => -E*u t) u Q x y (p y-p x)

/-- Every actual gauge solution obeys the physical integral equations. -/
theorem spectral_gauge_to_physical_integral
    (u p z Q : ℝ → ℝ) (a b E M : ℝ)
    (hab : a≤b) (hM : 0≤M) (hQ : SpectralPrimitiveLipschitz Q a b M)
    (h : SpectralGaugeEquations u p z Q a b E) :
    SpectralPhysicalIntegralEquations u p Q a b E := by
  have hQUC := spectral_primitive_lipschitz_uc Q a b M hM hQ
  obtain ⟨B,hB,hbd⟩ := spectral_gauge_solution_bounded u p z Q a b E hab hQUC h
  let C := B+M
  have hC : 1≤C := by dsimp [C]; linarith
  have hBC : B≤C := by dsimp [C]; linarith
  have hMC : M≤C := by dsimp [C]; linarith
  refine ⟨spectral_increment_derivative_uniform_continuous _ _ a b h.1,?_⟩
  intro x y hx hxy hy
  have hu := spectral_increment_restrict _ _ a b x y hx hy h.1
  have hz : SpectralUniformIncrement z (fun t => -E*u t-Q t*p t) x y := by
    apply spectral_increment_congr _ _ _ x y
      (spectral_increment_restrict _ _ a b x y hx hy h.2.1)
    intro t _ _
    ring
  have hQ' : SpectralPrimitiveLipschitz Q x y C := by
    intro r s hr hrs hs
    exact (hQ r s (hx.trans hr) hrs (hs.trans hy)).trans
      (mul_le_mul_of_nonneg_right hMC (sub_nonneg.mpr hrs))
  have hi := spectral_mixed_ftc u z p (fun t => -E*u t) Q x y C
    hxy hC hu hz hQ' (fun t ht ht' => by
      have h' := hbd t (hx.trans ht) (ht'.trans hy)
      exact ⟨h'.2.2.2.1.trans hBC,h'.2.1.trans hBC⟩)
  rw [← h.2.2 y (hx.trans hxy) hy,← h.2.2 x hx (hxy.trans hy)] at hi
  exact ⟨spectral_riemann_ftc u p x y hxy hu,hi⟩

/-- Conversely the integral equations construct a genuine gauge
solution, using only the proved existence of continuous primitives
and uniqueness of actual tagged integrals. -/
theorem spectral_physical_integral_to_gauge
    (u p Q : ℝ → ℝ) (a b E M : ℝ)
    (hab : a≤b) (hM : 0≤M) (hQ : SpectralPrimitiveLipschitz Q a b M)
    (h : SpectralPhysicalIntegralEquations u p Q a b E) :
    ∃ z : ℝ → ℝ, SpectralGaugeEquations u p z Q a b E := by
  obtain ⟨F,hF0,hF⟩ := spectral_primitive_exists p a b hab h.1
  have hUeq : ∀ x, a≤x → x≤b → u a+F x=u x := by
    intro x hx hy
    have hI := (h.2 a x le_rfl hx hy).1
    have hJ := spectral_riemann_ftc F p a x hx
      (spectral_increment_restrict _ _ a b a x le_rfl hy hF)
    have he := spectral_riemann_unique p a x _ _ hx hI hJ
    rw [hF0] at he
    linarith
  have hu : SpectralUniformIncrement u p a b :=
    spectral_increment_congr_both _ _ _ _ a b
      (spectral_increment_add_constant F p a b (u a) hF)
      hUeq (fun _ _ _ => rfl)
  have hUUC := spectral_increment_primitive_uc u p a b hab hu
  have hQUC := spectral_primitive_lipschitz_uc Q a b M hM hQ
  have hGUC : SpectralUniformContinuousOn (fun t => -E*u t-Q t*p t) a b := by
    have h1 := spectral_uc_mul (fun _ => -E) u a b hab
      (spectral_uc_const a b (-E)) hUUC
    have h2 := spectral_uc_mul Q p a b hab hQUC h.1
    have h3 := spectral_uc_mul (fun _ => -1) (fun t => Q t*p t) a b hab
      (spectral_uc_const a b (-1)) h2
    simpa only [neg_one_mul,sub_eq_add_neg] using
      spectral_uc_add (fun t => -E*u t) (fun t => (-1)*(Q t*p t)) a b h1 h3
  obtain ⟨Z,hZ0,hZ⟩ := spectral_primitive_exists _ a b hab hGUC
  let z := fun t => (p a-Q a*u a)+Z t
  have hz : SpectralUniformIncrement z (fun t => -E*u t-Q t*p t) a b :=
    spectral_increment_add_constant Z _ a b _ hZ
  obtain ⟨P,hP,hPbd⟩ := spectral_uniform_continuous_bounded p a b hab h.1
  obtain ⟨R,hR,hRbd⟩ := spectral_uniform_continuous_bounded Q a b hab hQUC
  let C := 1+M+P+R
  have hC : 1≤C := by dsimp [C]; linarith
  have hPC : P≤C := by dsimp [C]; linarith
  have hRC : R≤C := by dsimp [C]; linarith
  have hMC : M≤C := by dsimp [C]; linarith
  have hQ' : SpectralPrimitiveLipschitz Q a b C := by
    intro x y hx hxy hy
    exact (hQ x y hx hxy hy).trans (mul_le_mul_of_nonneg_right hMC (sub_nonneg.mpr hxy))
  have hza : z a+Q a*u a=p a := by dsimp [z]; rw [hZ0]; ring
  have hphys : ∀ x, a≤x → x≤b → p x=z x+Q x*u x := by
    intro x hx hy
    have hI := (h.2 a x le_rfl hx hy).2
    have hJ := spectral_mixed_ftc u z p (fun t => -E*u t) Q a x C hx hC
      (spectral_increment_restrict _ _ a b a x le_rfl hy hu)
      (spectral_increment_restrict _ _ a b a x le_rfl hy hz)
      (fun r s hr hrs hs => hQ' r s hr hrs (hs.trans hy))
      (fun t ht ht' => ⟨(hRbd t ht (ht'.trans hy)).trans hRC,
        (hPbd t ht (ht'.trans hy)).trans hPC⟩)
    have he := spectral_mixed_unique _ _ _ a x _ _ hx hI hJ
    rw [hza] at he
    linarith
  refine ⟨z,hu,?_,hphys⟩
  apply spectral_increment_congr _ _ _ a b hz
  intro t _ _
  ring

theorem spectral_physical_integral_iff_gauge
    (u p Q : ℝ → ℝ) (a b E M : ℝ)
    (hab : a≤b) (hM : 0≤M) (hQ : SpectralPrimitiveLipschitz Q a b M) :
    SpectralPhysicalIntegralEquations u p Q a b E ↔
      ∃ z : ℝ → ℝ, SpectralGaugeEquations u p z Q a b E :=
  ⟨spectral_physical_integral_to_gauge u p Q a b E M hab hM hQ,
    fun ⟨z,h⟩ => spectral_gauge_to_physical_integral u p z Q a b E M hab hM hQ h⟩

/-- The spectral predicate is stated directly in the physical variables,
with the actual integral equations and nonzero value on the interval. -/
def SpectralPhysicalDirichlet (E d a b : ℝ) (Q : ℝ → ℝ) : Prop :=
  ∃ u p : ℝ → ℝ,
    SpectralPhysicalIntegralEquations u p Q (a-d) (b+d) E ∧
    u (a-d)=0 ∧ u (b+d)=0 ∧
    ∃ x, a-d≤x ∧ x≤b+d ∧ u x≠0

theorem spectral_physical_dirichlet_iff_gauge
    (E d a b M : ℝ) (Q : ℝ → ℝ)
    (hab : a-d≤b+d) (hM : 0≤M)
    (hQ : SpectralPrimitiveLipschitz Q (a-d) (b+d) M) :
    SpectralPhysicalDirichlet E d a b Q ↔
      SpectralGaugeDirichletNontrivial E d a b Q := by
  constructor
  · rintro ⟨u,p,h,ha,hb,x,hx,hy,hn⟩
    obtain ⟨z,hz⟩ := spectral_physical_integral_to_gauge u p Q
      (a-d) (b+d) E M hab hM hQ h
    exact ⟨SpectralGaugeSolutionOn.ofEquations hab hz,ha,hb,x,hx,hy,hn⟩
  · rintro ⟨U,ha,hb,x,hx,hy,hn⟩
    exact ⟨U.value,U.slope,
      spectral_gauge_to_physical_integral U.value U.slope U.gauge Q
        (a-d) (b+d) E M hab hM hQ U.equations,ha,hb,x,hx,hy,hn⟩

end CampaignII
#print axioms CampaignII.spectral_mixed_unique
#print axioms CampaignII.spectral_gauge_to_physical_integral
#print axioms CampaignII.spectral_physical_integral_to_gauge
#print axioms CampaignII.spectral_physical_integral_iff_gauge
#print axioms CampaignII.spectral_physical_dirichlet_iff_gauge
