import CampaignII.SpectralUniformCalculus
import CampaignII.SpectralRootIVT
import CampaignII.SpectralTransferAlgebra

/-! The two actual real impedance roots are constructed from real
completeness, not supplied as parameters. The separation and regularity
estimates use only scalar ordered-field algebra and the proved IVT. -/
namespace CampaignII

theorem spectral_nonnegative_square_root (X : ℝ) (hX : 0 ≤ X) :
    ∃ R : ℝ, 0 ≤ R ∧ R^2=X := by
  have hid : SpectralUniformContinuousOn (fun x => x) 0 (X+1) := by
    intro eps he
    exact ⟨eps,he,fun _ _ _ _ _ _ h => h⟩
  have hab : (0:ℝ) ≤ X+1 := by linarith
  have huc := spectral_uc_add _ _ 0 (X+1)
    (spectral_uc_mul _ _ 0 (X+1) hab hid hid)
    (spectral_uc_const 0 (X+1) (-X))
  obtain ⟨R,hR,_,hr⟩ := spectral_uniform_ivt_zero
    (fun x => x*x+(-X)) 0 (X+1) hab huc
    (by simpa using neg_nonpos.mpr hX)
    (by change 0 ≤ (X+1)*(X+1)+(-X); nlinarith [sq_nonneg X])
  exact ⟨R,hR,by nlinarith only [hr]⟩

noncomputable def spectralDiscriminantRoot (A D : ℝ) : ℝ :=
  Classical.choose (spectral_nonnegative_square_root ((A-D)^2+4)
    (by positivity))

theorem spectral_discriminant_root_spec (A D : ℝ) :
    2 ≤ spectralDiscriminantRoot A D ∧
      (spectralDiscriminantRoot A D)^2=(A-D)^2+4 := by
  have h := Classical.choose_spec (spectral_nonnegative_square_root ((A-D)^2+4)
    (by positivity))
  change 0 ≤ spectralDiscriminantRoot A D ∧
      (spectralDiscriminantRoot A D)^2=(A-D)^2+4 at h
  refine ⟨?_,h.2⟩
  by_contra! hn
  have hh := mul_pos (sub_pos.mpr hn)
    (show 0 < 2+spectralDiscriminantRoot A D by linarith [h.1])
  nlinarith only [hh,h.2,sq_nonneg (A-D)]

noncomputable def spectralImpedanceLow (A C D : ℝ) : ℝ :=
  (-(A+D)-spectralDiscriminantRoot A D)/(2*C)

noncomputable def spectralImpedanceHigh (A C D : ℝ) : ℝ :=
  (-(A+D)+spectralDiscriminantRoot A D)/(2*C)

/-- Both quadratic roots exist, are strictly negative, and exhaust
the literal polynomial zeros. Their separation is a positive real
quantity determined by the determinant-one transfer. -/
theorem spectral_impedance_roots (A B C D : ℝ)
    (hC : 0 < C) (hB : 0 < B) (hT : 0 < A+D)
    (hdet : A*D-B*C=1) :
    spectralImpedanceLow A C D < spectralImpedanceHigh A C D ∧
    spectralImpedanceHigh A C D < 0 ∧
    C*(spectralImpedanceHigh A C D-spectralImpedanceLow A C D)=
      spectralDiscriminantRoot A D ∧
    ∀ z : ℝ, C*z^2+(A+D)*z+B=0 ↔
      z=spectralImpedanceLow A C D ∨ z=spectralImpedanceHigh A C D := by
  let R := spectralDiscriminantRoot A D
  let L := spectralImpedanceLow A C D
  let H := spectralImpedanceHigh A C D
  have hR := spectral_discriminant_root_spec A D
  change 2≤R ∧ R^2=(A-D)^2+4 at hR
  have hR2 : R^2=(A+D)^2-4*B*C :=
    hR.2.trans (impedance_discriminant A B C D hdet).symm
  have hRlt : R<A+D := by
    by_contra! hn
    have hh := mul_nonneg (sub_nonneg.mpr hn)
      (show 0≤R+(A+D) by linarith [hR.1])
    nlinarith only [hh,hR2,mul_pos hB hC]
  have hden : 0 < 2*C := by positivity
  have hL : (2*C)*L=-(A+D)-R := by
    dsimp [L,spectralImpedanceLow,R]
    rw [mul_comm,div_mul_cancel₀ _ hden.ne']
  have hH : (2*C)*H=-(A+D)+R := by
    dsimp [H,spectralImpedanceHigh,R]
    rw [mul_comm,div_mul_cancel₀ _ hden.ne']
  have hsep : C*(H-L)=R := by nlinarith only [hL,hH]
  have horder : L<H := by
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos hC.le (sub_nonpos.mpr hn)
    linarith [hR.1]
  have hneg : H<0 := by
    by_contra! hn
    have hh := mul_nonneg hden.le hn
    linarith
  refine ⟨horder,hneg,hsep,?_⟩
  intro z
  change C*z^2+(A+D)*z+B=0 ↔ z=L ∨ z=H
  have hidentity : (2*C*z+(A+D))^2-R^2=4*C*(C*z^2+(A+D)*z+B) := by
    rw [hR2]
    ring
  constructor
  · intro hz
    rw [hz,mul_zero] at hidentity
    have hh : (2*C*z+(A+D)-R)*(2*C*z+(A+D)+R)=0 := by
      calc
        _ = (2*C*z+(A+D))^2-R^2 := by ring
        _ = 0 := hidentity
    rcases mul_eq_zero.mp hh with h | h
    · right
      have h' : (2*C)*z=(2*C)*H := by linarith only [h,hH]
      exact mul_left_cancel₀ hden.ne' h'
    · left
      have h' : (2*C)*z=(2*C)*L := by linarith only [h,hL]
      exact mul_left_cancel₀ hden.ne' h'
  · rintro (hz|hz)
    · have hh : 2*C*z+(A+D)=-R := by rw [hz]; linarith only [hL]
      rw [hh,neg_sq,sub_self] at hidentity
      exact (mul_eq_zero.mp hidentity.symm).resolve_left (by positivity)
    · have hh : 2*C*z+(A+D)=R := by rw [hz]; linarith only [hH]
      rw [hh,sub_self] at hidentity
      exact (mul_eq_zero.mp hidentity.symm).resolve_left (by positivity)

/-- Explicit uniform size and separation estimates from common entry
bounds. The determinant is used, not an assumed root gap. -/
theorem spectral_impedance_size (A B C D M c : ℝ)
    (hM : 0 < M) (hc : 0 < c) (hC : c ≤ C)
    (hB : 0 < B) (hT : 0 < A+D)
    (hA : |A| ≤ M) (hD : |D| ≤ M) (hC' : C ≤ M)
    (hdet : A*D-B*C=1) :
    -(2*M/c)≤spectralImpedanceLow A C D ∧
    spectralImpedanceHigh A C D<0 ∧
    2/M≤spectralImpedanceHigh A C D-spectralImpedanceLow A C D := by
  have hC0 := hc.trans_le hC
  obtain ⟨horder,hneg,hsep,_⟩ := spectral_impedance_roots A B C D hC0 hB hT hdet
  let R := spectralDiscriminantRoot A D
  let L := spectralImpedanceLow A C D
  let H := spectralImpedanceHigh A C D
  have hR := spectral_discriminant_root_spec A D
  change 2≤R ∧ R^2=(A-D)^2+4 at hR
  have hR2 : R^2=(A+D)^2-4*B*C :=
    hR.2.trans (impedance_discriminant A B C D hdet).symm
  have hRle : R≤A+D := by
    by_contra! hn
    have hh := mul_pos (sub_pos.mpr hn)
      (show 0<R+(A+D) by linarith [hR.1])
    nlinarith only [hh,hR2,mul_pos hB hC0]
  have hL : (2*C)*L=-(A+D)-R := by
    dsimp [L,spectralImpedanceLow,R]
    rw [mul_comm,div_mul_cancel₀ _ (show 2*C≠0 by positivity)]
  have hLneg : L<0 := horder.trans hneg
  have hh := mul_le_mul_of_nonneg_right hC (show 0≤-L by linarith)
  have hsize : (-L)*c≤2*M := by
    nlinarith only [hh,hL,hRle,(abs_le.mp hA).2,(abs_le.mp hD).2]
  have hgap : 0≤H-L := sub_nonneg.mpr horder.le
  have hm := mul_le_mul_of_nonneg_right hC' hgap
  change C*(H-L)=R at hsep
  refine ⟨?_,hneg,?_⟩
  · have h := (le_div_iff₀ hc).mpr hsize
    linarith
  · apply (div_le_iff₀ hM).mpr
    nlinarith only [hm,hsep,hR.1]

/-- Quantitative continuity of the discriminant square root. -/
theorem spectral_discriminant_lipschitz (A D A' D' M e : ℝ)
    (hM : 0 ≤ M) (he : 0 ≤ e)
    (hA : |A|≤M) (hD : |D|≤M) (hA' : |A'|≤M) (hD' : |D'|≤M)
    (h1 : |A'-A|≤e) (h2 : |D'-D|≤e) :
    |spectralDiscriminantRoot A' D'-spectralDiscriminantRoot A D|≤2*M*e := by
  let R := spectralDiscriminantRoot A D
  let S := spectralDiscriminantRoot A' D'
  have hr := spectral_discriminant_root_spec A D
  have hs := spectral_discriminant_root_spec A' D'
  change 2≤R ∧ R^2=(A-D)^2+4 at hr
  change 2≤S ∧ S^2=(A'-D')^2+4 at hs
  have hdiff : |(A'-D')-(A-D)|≤2*e := by
    calc
      _ = |(A'-A)+(D-D')| := by congr 1; ring
      _ ≤ |A'-A|+|D-D'| := abs_add _ _
      _ ≤ _ := by rw [abs_sub_comm D D']; linarith
  have hsum : |(A'-D')+(A-D)|≤4*M := by
    apply abs_le.mpr
    have hA0 := abs_le.mp hA
    have hD0 := abs_le.mp hD
    have hA1 := abs_le.mp hA'
    have hD1 := abs_le.mp hD'
    constructor <;> linarith
  have hprod : |(S-R)*(S+R)|≤2*e*(4*M) := by
    rw [show (S-R)*(S+R)=S^2-R^2 by ring,hr.2,hs.2,
      show (A'-D')^2+4-((A-D)^2+4)=((A'-D')-(A-D))*((A'-D')+(A-D)) by ring,
      abs_mul]
    exact mul_le_mul hdiff hsum (abs_nonneg _) (by positivity)
  rw [abs_mul,abs_of_nonneg (show 0≤S+R by linarith [hr.1,hs.1])] at hprod
  have hlow := mul_le_mul_of_nonneg_left
    (show 4≤S+R by linarith [hr.1,hs.1]) (abs_nonneg (S-R))
  change |S-R|≤2*M*e
  nlinarith only [hprod,hlow]

end CampaignII
#print axioms CampaignII.spectral_nonnegative_square_root
#print axioms CampaignII.spectral_discriminant_root_spec
#print axioms CampaignII.spectral_impedance_roots
#print axioms CampaignII.spectral_impedance_size
#print axioms CampaignII.spectral_discriminant_lipschitz
