import CampaignII.SpectralImpedanceRoots

/-! Uniform bounds and Lipschitz estimates for the two actual negative
impedance branches. The common root separation is derived from the
determinant, without assuming a spectral gap. -/
namespace CampaignII

theorem spectral_impedance_branch_lipschitz
    (A C D A' C' D' Z Z' M c K e σ : ℝ)
    (hM : 0 ≤ M) (hc : 0 < c) (hC : c≤C) (hC' : c≤C')
    (hK : 0 ≤ K) (he : 0 ≤ e) (hσ : |σ|≤1)
    (hA : |A|≤M) (hD : |D|≤M) (hA' : |A'|≤M) (hD' : |D'|≤M)
    (hda : |A'-A|≤e) (hdc : |C'-C|≤e) (hdd : |D'-D|≤e)
    (hZ : 2*C*Z=-(A+D)+σ*spectralDiscriminantRoot A D)
    (hZ' : 2*C'*Z'=-(A'+D')+σ*spectralDiscriminantRoot A' D')
    (hZbd : |Z|≤K) :
    |Z'-Z|≤((1+M+K)*e)/c := by
  let R := spectralDiscriminantRoot A D
  let S := spectralDiscriminantRoot A' D'
  have hdR := spectral_discriminant_lipschitz A D A' D' M e hM he
    hA hD hA' hD' hda hdd
  change |S-R|≤2*M*e at hdR
  have h1 : |-(A'-A+D'-D)|≤2*e := by
    rw [abs_neg,show A'-A+D'-D=(A'-A)+(D'-D) by ring]
    exact (abs_add _ _).trans (by linarith)
  have h2 : |σ*(S-R)|≤2*M*e := by
    rw [abs_mul]
    calc
      _ ≤ 1*(2*M*e) := mul_le_mul hσ hdR (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have h3 : |-(2*(C'-C)*Z)|≤2*e*K := by
    rw [abs_neg,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have h := mul_le_mul hdc hZbd (abs_nonneg _) he
    nlinarith only [h]
  have hEq : 2*C'*(Z'-Z)=-(A'-A+D'-D)+σ*(S-R)-(2*(C'-C)*Z) := by
    change 2*C*Z=-(A+D)+σ*R at hZ
    change 2*C'*Z'=-(A'+D')+σ*S at hZ'
    linarith only [hZ,hZ']
  have hbd : |2*C'*(Z'-Z)|≤2*e+2*M*e+2*e*K := by
    rw [hEq,sub_eq_add_neg]
    calc
      _ ≤ |-(A'-A+D'-D)+σ*(S-R)|+|-(2*(C'-C)*Z)| := abs_add _ _
      _ ≤ (|-(A'-A+D'-D)|+|σ*(S-R)|)+|-(2*(C'-C)*Z)| :=
        add_le_add_right (abs_add _ _) _
      _ ≤ _ := by linarith
  have hC0 : 0<C' := hc.trans_le hC'
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*C')] at hbd
  have hlow := mul_le_mul_of_nonneg_right hC' (abs_nonneg (Z'-Z))
  apply (le_div_iff₀ hc).mpr
  nlinarith only [hbd,hlow]

theorem spectral_impedance_branch_eq (A C D : ℝ) (hC : 0<C) :
    2*C*spectralImpedanceLow A C D=-(A+D)+(-1)*spectralDiscriminantRoot A D ∧
    2*C*spectralImpedanceHigh A C D=-(A+D)+1*spectralDiscriminantRoot A D := by
  have hden : 2*C≠0 := by positivity
  constructor
  · unfold spectralImpedanceLow
    rw [mul_comm,div_mul_cancel₀ _ hden]
    ring
  · unfold spectralImpedanceHigh
    rw [mul_comm,div_mul_cancel₀ _ hden]
    ring

/-- All energy-dependent branch data required by the quantization
theorem follow from positive determinant-one transfer entries and
an explicit Lipschitz bound for those entries. -/
theorem spectral_impedance_family
    (A B C D : ℝ → ℝ) (e0 M c J : ℝ)
    (hM : 0<M) (hc : 0<c) (hJ : 0≤J)
    (hpos : ∀ E, 0≤E → E≤e0 →
      0<B E ∧ c≤C E ∧ C E≤M ∧ 0<A E+D E)
    (hbd : ∀ E, 0≤E → E≤e0 → |A E|≤M ∧ |D E|≤M)
    (hdet : ∀ E, 0≤E → E≤e0 → A E*D E-B E*C E=1)
    (hlip : ∀ E F, 0≤E → E≤F → F≤e0 →
      |A F-A E|≤J*(F-E) ∧ |C F-C E|≤J*(F-E) ∧ |D F-D E|≤J*(F-E)) :
    ∃ z₁ z₂ : ℝ → ℝ,
      (∀ E, 0≤E → E≤e0 →
        -(2*M/c)≤z₁ E ∧ z₁ E<z₂ E ∧ z₂ E<0 ∧
        2/M≤z₂ E-z₁ E ∧
        ∀ z, C E*z^2+(A E+D E)*z+B E=0 ↔ z=z₁ E ∨ z=z₂ E) ∧
      (∀ E F, 0≤E → E≤F → F≤e0 →
        |z₁ F-z₁ E|≤((1+M+2*M/c)*J/c)*(F-E) ∧
        |z₂ F-z₂ E|≤((1+M+2*M/c)*J/c)*(F-E)) := by
  let z₁ := fun E => spectralImpedanceLow (A E) (C E) (D E)
  let z₂ := fun E => spectralImpedanceHigh (A E) (C E) (D E)
  have Kpos : 0≤2*M/c := by positivity
  have point (E : ℝ) (hE : 0≤E) (hEe : E≤e0) :
      -(2*M/c)≤z₁ E ∧ z₁ E<z₂ E ∧ z₂ E<0 ∧
        2/M≤z₂ E-z₁ E ∧
        ∀ z, C E*z^2+(A E+D E)*z+B E=0 ↔ z=z₁ E ∨ z=z₂ E := by
    obtain ⟨hB,hC,hCM,hT⟩ := hpos E hE hEe
    obtain ⟨hA,hD⟩ := hbd E hE hEe
    have hdet' := hdet E hE hEe
    have hC0 := hc.trans_le hC
    obtain ⟨ho,hn,_,hf⟩ := spectral_impedance_roots _ _ _ _ hC0 hB hT hdet'
    obtain ⟨hl,_,hs⟩ := spectral_impedance_size _ _ _ _ M c hM hc hC hB hT hA hD hCM hdet'
    exact ⟨hl,ho,hn,hs,hf⟩
  refine ⟨z₁,z₂,point,?_⟩
  intro E F hE hEF hF
  have hEe := hEF.trans hF
  have hF0 := hE.trans hEF
  have hP := point E hE hEe
  have hB1 : |z₁ E|≤2*M/c := abs_le.mpr ⟨hP.1,by linarith [hP.2.1,hP.2.2.1]⟩
  have hB2 : |z₂ E|≤2*M/c := abs_le.mpr ⟨by linarith [hP.1,hP.2.1],by linarith [hP.2.2.1]⟩
  obtain ⟨hA,hD⟩ := hbd E hE hEe
  obtain ⟨hAF,hDF⟩ := hbd F hF0 hF
  have hC := (hpos E hE hEe).2.1
  have hCF := (hpos F hF0 hF).2.1
  have he : 0≤J*(F-E) := mul_nonneg hJ (sub_nonneg.mpr hEF)
  obtain ⟨hdA,hdC,hdD⟩ := hlip E F hE hEF hF
  have hEqE := spectral_impedance_branch_eq (A E) (C E) (D E) (hc.trans_le hC)
  have hEqF := spectral_impedance_branch_eq (A F) (C F) (D F) (hc.trans_le hCF)
  have h1 := spectral_impedance_branch_lipschitz (A E) (C E) (D E)
    (A F) (C F) (D F) (z₁ E) (z₁ F) M c (2*M/c) (J*(F-E)) (-1)
    hM.le hc hC hCF Kpos he (by norm_num) hA hD hAF hDF hdA hdC hdD hEqE.1 hEqF.1 hB1
  have h2 := spectral_impedance_branch_lipschitz (A E) (C E) (D E)
    (A F) (C F) (D F) (z₂ E) (z₂ F) M c (2*M/c) (J*(F-E)) 1
    hM.le hc hC hCF Kpos he (by norm_num) hA hD hAF hDF hdA hdC hdD hEqE.2 hEqF.2 hB2
  have heq : ((1+M+2*M/c)*(J*(F-E)))/c =
      ((1+M+2*M/c)*J/c)*(F-E) := by ring
  rw [heq] at h1 h2
  exact ⟨h1,h2⟩

end CampaignII
#print axioms CampaignII.spectral_impedance_branch_lipschitz
#print axioms CampaignII.spectral_impedance_branch_eq
#print axioms CampaignII.spectral_impedance_family
