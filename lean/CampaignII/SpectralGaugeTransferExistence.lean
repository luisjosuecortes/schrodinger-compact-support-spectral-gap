import CampaignII.SpectralGaugeTransfer
import CampaignII.SpectralGaugeExistence
import CampaignII.SpectralFundamentalExistence
import CampaignII.SpectralWeightedLyapunov

/-! Package the separately established actual gauge existence theorem
and remove the initial-slope convention from global nontriviality.
This module does not repeat the existence argument. -/
namespace CampaignII

theorem spectral_gauge_fundamental_record_exists (Q : ℝ → ℝ) (a b E M : ℝ)
    (hab : a≤b) (hM : 0≤M) (hQ : SpectralPrimitiveLipschitz Q a b M) :
    Nonempty (SpectralGaugeFundamentalOn Q a b E) := by
  obtain ⟨u,p,z,v,r,w,hu,hv,hua,hpa,hva,hra⟩ :=
    spectral_gauge_fundamental_exists Q a b E M hab hM hQ
  exact ⟨⟨SpectralGaugeSolutionOn.ofEquations hab hu,
    SpectralGaugeSolutionOn.ofEquations hab hv,hua,hpa,hva,hra⟩⟩

noncomputable def spectralGaugeBasis (Q : ℝ → ℝ) (a b E M : ℝ)
    (hab : a≤b) (hM : 0≤M) (hQ : SpectralPrimitiveLipschitz Q a b M) :
    SpectralGaugeFundamentalOn Q a b E :=
  Classical.choice (spectral_gauge_fundamental_record_exists Q a b E M hab hM hQ)

/-- On a nondegenerate interval the nonzero initial physical slope
condition is equivalent to a nonzero value at an actual interval point,
provided the left endpoint is Dirichlet and a normalized basis exists. -/
theorem spectral_gauge_dirichlet_nontrivial {Q : ℝ → ℝ} {a b E : ℝ}
    (hab : a<b) (T : SpectralGaugeFundamentalOn Q a b E)
    (U : SpectralGaugeSolutionOn Q a b E) (ha : U.value a=0) :
    U.slope a≠0 ↔ ∃ x, a≤x ∧ x≤b ∧ U.value x≠0 := by
  constructor
  · intro hp
    apply Classical.byContradiction
    intro h
    have hzero : ∀ x, a≤x → x≤b → U.value x=0 := by
      intro x hx hy
      apply Classical.byContradiction
      intro hn
      exact h ⟨x,hx,hy,hn⟩
    exact hp (spectral_increment_constant_closed U.value U.slope
      a b 0 a hab U.equations.1 hzero le_rfl hab.le)
  · rintro ⟨x,hx,hy,hn⟩ hp
    have hv := (spectral_gauge_fundamental_representation T U x hx hy).1
    rw [ha,hp,zero_mul,zero_mul,zero_add] at hv
    exact hn hv

/-- Nontrivial global Dirichlet solution expressed by a nonzero value
witness, rather than the shooting normalization convention. -/
def SpectralGaugeDirichletNontrivial (E d a b : ℝ) (Q : ℝ → ℝ) : Prop :=
  ∃ U : SpectralGaugeSolutionOn Q (a-d) (b+d) E,
    U.value (a-d)=0 ∧ U.value (b+d)=0 ∧
      ∃ x, a-d≤x ∧ x≤b+d ∧ U.value x≠0

theorem spectral_gauge_dirichlet_iff_nontrivial (E d a b M : ℝ) (Q : ℝ → ℝ)
    (hlen : a-d<b+d) (hM : 0≤M)
    (hQ : SpectralPrimitiveLipschitz Q (a-d) (b+d) M) :
    SpectralGaugeDirichlet E d a b Q ↔
      SpectralGaugeDirichletNontrivial E d a b Q := by
  let T := spectralGaugeBasis Q (a-d) (b+d) E M hlen.le hM hQ
  constructor
  · rintro ⟨U,ha,hp,hb⟩
    exact ⟨U,ha,hb,(spectral_gauge_dirichlet_nontrivial hlen T U ha).mp hp⟩
  · rintro ⟨U,ha,hb,hx⟩
    exact ⟨U,ha,(spectral_gauge_dirichlet_nontrivial hlen T U ha).mpr hx,hb⟩

/-- All actual bases in the characteristic can be constructed from the
separately certified scalar and gauge existence theorems. The statement
is for a literal nontrivial global gauge Dirichlet solution. -/
theorem spectral_global_gauge_dirichlet_lipschitz (E d a b M : ℝ) (Q : ℝ → ℝ)
    (hd : 0≤d) (hab : a≤b) (hlen : a-d<b+d) (hM : 0≤M)
    (hQ : SpectralPrimitiveLipschitz Q (a-d) (b+d) M)
    (hL : ∀ x, a-d≤x → x≤a → Q x=Q a)
    (hR : ∀ x, b≤x → x≤b+d → Q x=Q b) :
    let F := spectralFreeBasis E 0 d hd
    let T := spectralGaugeBasis Q a b E M hab hM
      (fun x y hx hxy hy => hQ x y (by linarith) hxy (by linarith))
    SpectralGaugeDirichletNontrivial E d a b Q ↔
      T.right.value b*(F.left.value d)^2+T.left.slope b*(F.right.value d)^2+
        (T.left.value b+T.right.slope b)*F.right.value d*F.left.value d=0 := by
  dsimp only
  exact (spectral_gauge_dirichlet_iff_nontrivial E d a b M Q hlen hM hQ).symm.trans
    (spectral_global_gauge_dirichlet_characteristic E d a b Q hd hab hL hR _ _)

end CampaignII
#print axioms CampaignII.spectral_gauge_fundamental_record_exists
#print axioms CampaignII.spectral_gauge_dirichlet_nontrivial
#print axioms CampaignII.spectral_gauge_dirichlet_iff_nontrivial
#print axioms CampaignII.spectral_global_gauge_dirichlet_lipschitz
#check CampaignII.spectral_global_gauge_dirichlet_lipschitz
