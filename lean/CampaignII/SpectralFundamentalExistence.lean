import CampaignII.SpectralPicardExistence

/-! The fundamental columns of a uniformly continuous scalar
coefficient exist on every actual closed bounded real interval.
All boundedness fields are conclusions of the increment calculus. -/
namespace CampaignII

theorem spectral_solution_exists (q : ℝ → ℝ) (a b s t : ℝ)
    (hab : a ≤ b) (hq : SpectralUniformContinuousOn q a b) :
    ∃ U : SpectralSolutionOn q a b, U.value a=s ∧ U.slope a=t := by
  obtain ⟨M,hM,hbd⟩ := spectral_uniform_continuous_bounded q a b hab hq
  obtain ⟨u,p,hu,hp,h1,h2⟩ :=
    spectral_linear_global_exists (fun _ => 0) (fun _ => 1) q (fun _ => 0)
      a b (M+1) s t hab (by linarith)
      (spectral_uc_const a b 0) (spectral_uc_const a b 1) hq
      (spectral_uc_const a b 0) (fun x hx hy => by
        simp only [abs_zero,abs_one,zero_add,add_zero]
        exact ⟨by linarith,(hbd x hx hy).trans (by linarith)⟩)
  simp only [zero_mul,one_mul,zero_add,add_zero] at h1 h2
  obtain ⟨B,hB,hU⟩ := spectral_increment_pair_bounded u p a b hab h1
  obtain ⟨C,hC,hP⟩ := spectral_increment_pair_bounded p (fun x => q x*u x) a b hab h2
  let U : SpectralSolutionOn q a b :=
    ⟨u,p,h1,h2,⟨B+C,add_nonneg hB hC,fun x hx hy => ⟨
      (hU x hx hy).1.trans (by linarith),
      (hU x hx hy).2.trans (by linarith),
      (hP x hx hy).2.trans (by linarith)⟩⟩⟩
  exact ⟨U,hu,hp⟩

theorem spectral_fundamental_exists (q : ℝ → ℝ) (a b : ℝ)
    (hab : a ≤ b) (hq : SpectralUniformContinuousOn q a b) :
    Nonempty (SpectralFundamentalOn q a b) := by
  obtain ⟨U,hu,hp⟩ := spectral_solution_exists q a b 1 0 hab hq
  obtain ⟨V,hv,hr⟩ := spectral_solution_exists q a b 0 1 hab hq
  exact ⟨⟨U,V,hu,hp,hv,hr⟩⟩

noncomputable def spectralEnergyBasis (V : ℝ → ℝ) (a b : ℝ)
    (hab : a ≤ b) (hV : SpectralUniformContinuousOn V a b) (E : ℝ) :
    SpectralFundamentalOn (fun x => V x-E) a b :=
  Classical.choice (spectral_fundamental_exists _ a b hab
    (by simpa only [sub_eq_add_neg] using (spectral_uc_add V (fun _ => -E) a b hV (spectral_uc_const a b (-E)))))

noncomputable def spectralFreeBasis (E a b : ℝ) (hab : a ≤ b) :
    SpectralFundamentalOn (fun _ => -E) a b :=
  Classical.choice (spectral_fundamental_exists _ a b hab (spectral_uc_const a b (-E)))

end CampaignII
#print axioms CampaignII.spectral_solution_exists
#print axioms CampaignII.spectral_fundamental_exists
