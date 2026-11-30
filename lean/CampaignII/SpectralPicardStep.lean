import CampaignII.SpectralUniformCalculus

/-! A genuine Picard map on pairs of uniformly continuous real
functions. The primitives are supplied by the independently checked
continuous-primitive theorem. This map is not an Euler discretization. -/
namespace CampaignII

structure SpectralContinuousPair (a b : ℝ) where
  value : ℝ → ℝ
  slope : ℝ → ℝ
  uc_value : SpectralUniformContinuousOn value a b
  uc_slope : SpectralUniformContinuousOn slope a b

def SpectralContinuousPair.const (a b s t : ℝ) : SpectralContinuousPair a b :=
  ⟨fun _ => s,fun _ => t,spectral_uc_const a b s,spectral_uc_const a b t⟩

structure SpectralLinearData (a b M : ℝ) where
  A : ℝ → ℝ
  B : ℝ → ℝ
  C : ℝ → ℝ
  D : ℝ → ℝ
  hA : SpectralUniformContinuousOn A a b
  hB : SpectralUniformContinuousOn B a b
  hC : SpectralUniformContinuousOn C a b
  hD : SpectralUniformContinuousOn D a b
  row_bound : ∀ x, a ≤ x → x ≤ b →
    |A x|+|B x| ≤ M ∧ |C x|+|D x| ≤ M

structure SpectralPrimitiveOn (f : ℝ → ℝ) (a b : ℝ) where
  value : ℝ → ℝ
  at_left : value a=0
  increment : SpectralUniformIncrement value f a b

noncomputable def spectralPrimitiveOn (f : ℝ → ℝ) (a b : ℝ)
    (hab : a ≤ b) (hf : SpectralUniformContinuousOn f a b) :
    SpectralPrimitiveOn f a b :=
  let h := spectral_primitive_exists f a b hab hf
  ⟨Classical.choose h,(Classical.choose_spec h).1,(Classical.choose_spec h).2⟩

noncomputable def SpectralLinearData.primitiveValue {a b M : ℝ}
    (Q : SpectralLinearData a b M) (hab : a ≤ b)
    (U : SpectralContinuousPair a b) :
    SpectralPrimitiveOn (fun x => Q.A x*U.value x+Q.B x*U.slope x) a b :=
  spectralPrimitiveOn _ a b hab
    (spectral_uc_add _ _ a b (spectral_uc_mul _ _ a b hab Q.hA U.uc_value)
      (spectral_uc_mul _ _ a b hab Q.hB U.uc_slope))

noncomputable def SpectralLinearData.primitiveSlope {a b M : ℝ}
    (Q : SpectralLinearData a b M) (hab : a ≤ b)
    (U : SpectralContinuousPair a b) :
    SpectralPrimitiveOn (fun x => Q.C x*U.value x+Q.D x*U.slope x) a b :=
  spectralPrimitiveOn _ a b hab
    (spectral_uc_add _ _ a b (spectral_uc_mul _ _ a b hab Q.hC U.uc_value)
      (spectral_uc_mul _ _ a b hab Q.hD U.uc_slope))

noncomputable def SpectralLinearData.step {a b M : ℝ}
    (Q : SpectralLinearData a b M) (hab : a ≤ b)
    (s t : ℝ) (U : SpectralContinuousPair a b) : SpectralContinuousPair a b where
  value := fun x => s+(Q.primitiveValue hab U).value x
  slope := fun x => t+(Q.primitiveSlope hab U).value x
  uc_value := spectral_increment_primitive_uc _ _ a b hab
    (spectral_increment_add_constant _ _ a b s (Q.primitiveValue hab U).increment)
  uc_slope := spectral_increment_primitive_uc _ _ a b hab
    (spectral_increment_add_constant _ _ a b t (Q.primitiveSlope hab U).increment)

theorem spectral_picard_step_initial {a b M : ℝ}
    (Q : SpectralLinearData a b M) (hab : a ≤ b)
    (s t : ℝ) (U : SpectralContinuousPair a b) :
    (Q.step hab s t U).value a=s ∧ (Q.step hab s t U).slope a=t := by
  change s+(Q.primitiveValue hab U).value a=s ∧ t+(Q.primitiveSlope hab U).value a=t
  rw [(Q.primitiveValue hab U).at_left,(Q.primitiveSlope hab U).at_left]
  simp

theorem spectral_picard_step_equations {a b M : ℝ}
    (Q : SpectralLinearData a b M) (hab : a ≤ b)
    (s t : ℝ) (U : SpectralContinuousPair a b) :
    SpectralUniformIncrement (Q.step hab s t U).value
      (fun x => Q.A x*U.value x+Q.B x*U.slope x) a b ∧
    SpectralUniformIncrement (Q.step hab s t U).slope
      (fun x => Q.C x*U.value x+Q.D x*U.slope x) a b :=
  ⟨spectral_increment_add_constant _ _ a b s (Q.primitiveValue hab U).increment,
    spectral_increment_add_constant _ _ a b t (Q.primitiveSlope hab U).increment⟩

def SpectralPairDistance {a b : ℝ}
    (U V : SpectralContinuousPair a b) (K : ℝ) : Prop :=
  ∀ x, a ≤ x → x ≤ b →
    |U.value x-V.value x| ≤ K ∧ |U.slope x-V.slope x| ≤ K

theorem spectral_pair_distance_refl {a b : ℝ} (U : SpectralContinuousPair a b) :
    SpectralPairDistance U U 0 := by
  intro x hx hy
  simp

theorem spectral_pair_distance_mono {a b : ℝ}
    (U V : SpectralContinuousPair a b) (K L : ℝ)
    (h : SpectralPairDistance U V K) (hle : K ≤ L) :
    SpectralPairDistance U V L :=
  fun x hx hy => ⟨(h x hx hy).1.trans hle,(h x hx hy).2.trans hle⟩

theorem spectral_pair_distance_symm {a b : ℝ}
    (U V : SpectralContinuousPair a b) (K : ℝ)
    (h : SpectralPairDistance U V K) : SpectralPairDistance V U K := by
  intro x hx hy
  rw [abs_sub_comm (V.value x),abs_sub_comm (V.slope x)]
  exact h x hx hy

theorem spectral_pair_distance_triangle {a b : ℝ}
    (U V W : SpectralContinuousPair a b) (K L : ℝ)
    (h : SpectralPairDistance U V K) (h' : SpectralPairDistance V W L) :
    SpectralPairDistance U W (K+L) := by
  intro x hx hy
  obtain ⟨h1,h2⟩ := h x hx hy
  obtain ⟨h3,h4⟩ := h' x hx hy
  constructor
  · calc
      _ = |(U.value x-V.value x)+(V.value x-W.value x)| := by congr 1; ring
      _ ≤ |U.value x-V.value x|+|V.value x-W.value x| := abs_add _ _
      _ ≤ _ := add_le_add h1 h3
  · calc
      _ = |(U.slope x-V.slope x)+(V.slope x-W.slope x)| := by congr 1; ring
      _ ≤ |U.slope x-V.slope x|+|V.slope x-W.slope x| := abs_add _ _
      _ ≤ _ := add_le_add h2 h4

theorem spectral_pair_distance_exists {a b : ℝ}
    (hab : a ≤ b) (U V : SpectralContinuousPair a b) :
    ∃ K : ℝ, 0 ≤ K ∧ SpectralPairDistance U V K := by
  obtain ⟨B,hB,h1⟩ := spectral_uniform_continuous_bounded U.value a b hab U.uc_value
  obtain ⟨C,hC,h2⟩ := spectral_uniform_continuous_bounded U.slope a b hab U.uc_slope
  obtain ⟨D,hD,h3⟩ := spectral_uniform_continuous_bounded V.value a b hab V.uc_value
  obtain ⟨E,hE,h4⟩ := spectral_uniform_continuous_bounded V.slope a b hab V.uc_slope
  refine ⟨B+C+D+E,by linarith,?_⟩
  intro x hx hy
  have ht (u v : ℝ) : |u-v| ≤ |u|+|v| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add u (-v)
  exact ⟨by linarith [ht (U.value x) (V.value x),h1 x hx hy,h3 x hx hy],
    by linarith [ht (U.slope x) (V.slope x),h2 x hx hy,h4 x hx hy]⟩

/-- The actual Picard map on a short interval is a contraction with
factor one half in the componentwise supremum bound. -/
theorem spectral_picard_contraction {a b M : ℝ}
    (Q : SpectralLinearData a b M) (hab : a ≤ b) (hM : 0 ≤ M)
    (hlen : M*(b-a) ≤ 1/2) (s t K : ℝ) (hK : 0 ≤ K)
    (U V : SpectralContinuousPair a b) (h : SpectralPairDistance U V K) :
    SpectralPairDistance (Q.step hab s t U) (Q.step hab s t V) (K/2) := by
  have hU := spectral_picard_step_equations Q hab s t U
  have hV := spectral_picard_step_equations Q hab s t V
  have hi := spectral_picard_step_initial Q hab s t U
  have hj := spectral_picard_step_initial Q hab s t V
  have hf := spectral_increment_subtract _ _ _ _ a b hU.1 hV.1
  have hg := spectral_increment_subtract _ _ _ _ a b hU.2 hV.2
  have hbound (A B u p v r : ℝ)
      (h1 : |u-v| ≤ K) (h2 : |p-r| ≤ K) (h3 : |A|+|B| ≤ M) :
      |(A*u+B*p)-(A*v+B*r)| ≤ M*K := by
    calc
      _ = |A*(u-v)+B*(p-r)| := by congr 1; ring
      _ ≤ |A*(u-v)|+|B*(p-r)| := abs_add _ _
      _ = |A| * |u-v|+|B| * |p-r| := by rw [abs_mul,abs_mul]
      _ ≤ |A| * K+|B| * K :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      _ = (|A|+|B|)*K := by ring
      _ ≤ M*K := mul_le_mul_of_nonneg_right h3 hK
  intro x hx hy
  have hv := spectral_increment_endpoint_bound _ _ a x (M*K) hx
    (spectral_increment_restrict _ _ a b a x le_rfl hy hf)
    (fun y hya hyx => hbound _ _ _ _ _ _ (h y hya (hyx.trans hy)).1
      (h y hya (hyx.trans hy)).2 (Q.row_bound y hya (hyx.trans hy)).1)
  have hp := spectral_increment_endpoint_bound _ _ a x (M*K) hx
    (spectral_increment_restrict _ _ a b a x le_rfl hy hg)
    (fun y hya hyx => hbound _ _ _ _ _ _ (h y hya (hyx.trans hy)).1
      (h y hya (hyx.trans hy)).2 (Q.row_bound y hya (hyx.trans hy)).2)
  rw [hi.1,hj.1,sub_self,sub_zero] at hv
  rw [hi.2,hj.2,sub_self,sub_zero] at hp
  have hsmall : M*K*(x-a) ≤ K/2 := by
    have hMx := mul_le_mul_of_nonneg_left (show x-a≤b-a by linarith) hM
    have h0 := mul_le_mul_of_nonneg_right (hMx.trans hlen) hK
    nlinarith only [h0]
  exact ⟨hv.trans hsmall,hp.trans hsmall⟩

end CampaignII
#print axioms CampaignII.spectral_picard_step_equations
#print axioms CampaignII.spectral_pair_distance_triangle
#print axioms CampaignII.spectral_picard_contraction
