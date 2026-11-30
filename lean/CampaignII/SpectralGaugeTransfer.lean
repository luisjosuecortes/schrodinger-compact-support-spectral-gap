import CampaignII.SpectralGaugeGluing

/-! Exact Dirichlet transfer criterion for actual gauge equations with
equal free tails. The primitive Q is one function on the whole interval,
constant on each closed tail (the two constants need not coincide). -/
namespace CampaignII

/-- Literal global Dirichlet shooting, with nonzero initial physical
slope. No operator or formal matrix eigenvector is used. -/
def SpectralGaugeDirichlet (E d a b : ℝ) (Q : ℝ → ℝ) : Prop :=
  ∃ U : SpectralGaugeSolutionOn Q (a-d) (b+d) E,
    U.value (a-d)=0 ∧ U.slope (a-d)≠0 ∧ U.value (b+d)=0

/-- Actual scalar free tails and a central gauge solution, matched in
physical value and slope at the two interfaces. -/
def SpectralGaugePiecewiseDirichlet (E d a b : ℝ) (Q : ℝ → ℝ) : Prop :=
  ∃ L : SpectralSolutionOn (fun _ => -E) 0 d,
  ∃ U : SpectralGaugeSolutionOn Q a b E,
  ∃ R : SpectralSolutionOn (fun _ => -E) 0 d,
    L.value 0=0 ∧ L.slope 0≠0 ∧
    U.value a=L.value d ∧ U.slope a=L.slope d ∧
    R.value 0=U.value b ∧ R.slope 0=U.slope b ∧ R.value d=0

/-- Restriction and gluing are inverse at the level of the existence
of actual Dirichlet solutions. No coefficient derivative at a join
is assumed; only the common primitive and physical matching matter. -/
theorem spectral_global_gauge_dirichlet_iff_piecewise (E d a b : ℝ) (Q : ℝ → ℝ)
    (hd : 0≤d) (hab : a≤b)
    (hL : ∀ x, a-d≤x → x≤a → Q x=Q a)
    (hR : ∀ x, b≤x → x≤b+d → Q x=Q b) :
    SpectralGaugeDirichlet E d a b Q ↔ SpectralGaugePiecewiseDirichlet E d a b Q := by
  have ha : a-d≤a := by linarith
  have hb : b≤b+d := by linarith
  constructor
  · rintro ⟨U,hU,hp,hEnd⟩
    let L := ((U.restrict (a-d) a le_rfl (hab.trans hb)).toFree ha (Q a) hL).translateTo
      (r := fun _ => -E) 0 d (a-d) (by ring) (by ring) (fun _ _ _ => rfl)
    let M := U.restrict a b ha hb
    let R := ((U.restrict b (b+d) (ha.trans hab) le_rfl).toFree hb (Q b) hR).translateTo
      (r := fun _ => -E) 0 d b (by ring) (by ring) (fun _ _ _ => rfl)
    refine ⟨L,M,R,?_,?_,?_,?_,?_,?_,?_⟩
    · change U.value (0+(a-d))=0
      simpa only [zero_add] using hU
    · change U.slope (0+(a-d))≠0
      simpa only [zero_add] using hp
    · change U.value a=U.value (d+(a-d))
      congr 1
      ring
    · change U.slope a=U.slope (d+(a-d))
      congr 1
      ring
    · change U.value (0+b)=U.value b
      rw [zero_add]
    · change U.slope (0+b)=U.slope b
      rw [zero_add]
    · change U.value (d+b)=0
      exact (congrArg U.value (add_comm d b)).trans hEnd
  · rintro ⟨L,M,R,hU,hp,hMv,hMp,hRv,hRp,hEnd⟩
    let L' := SpectralGaugeSolutionOn.ofFree (Q := Q)
      (L.translateTo (r := fun _ => -E) (a-d) a (d-a) (by ring) (by ring) (fun _ _ _ => rfl))
      ha (Q a) hL
    let R' := SpectralGaugeSolutionOn.ofFree (Q := Q)
      (R.translateTo (r := fun _ => -E) b (b+d) (-b) (by ring) (by ring) (fun _ _ _ => rfl))
      hb (Q b) hR
    have hlv : L'.value a=M.value a := by
      change L.value (a+(d-a))=M.value a
      rw [show a+(d-a)=d by ring,hMv]
    have hlp : L'.slope a=M.slope a := by
      change L.slope (a+(d-a))=M.slope a
      rw [show a+(d-a)=d by ring,hMp]
    let P := L'.join M ha hab hlv hlp
    have hrv : P.value b=R'.value b := by
      have hh := spectral_gauge_join_right L' M ha hab hlv hlp b hab
      change (L'.join M ha hab hlv hlp).value b=R.value (b+ -b)
      rw [hh.1,add_neg_cancel,hRv]
    have hrp : P.slope b=R'.slope b := by
      have hh := spectral_gauge_join_right L' M ha hab hlv hlp b hab
      change (L'.join M ha hab hlv hlp).slope b=R.slope (b+ -b)
      rw [hh.2.1,add_neg_cancel,hRp]
    let U := P.join R' (ha.trans hab) hb hrv hrp
    have hleft := spectral_gauge_join_left P R' (ha.trans hab) hb hrv hrp (a-d) (ha.trans hab)
    have hleft' := spectral_gauge_join_left L' M ha hab hlv hlp (a-d) ha
    have hright := spectral_gauge_join_right P R' (ha.trans hab) hb hrv hrp (b+d) hb
    refine ⟨U,?_,?_,?_⟩
    · change (P.join R' (ha.trans hab) hb hrv hrp).value (a-d)=0
      rw [hleft.1]
      change (L'.join M ha hab hlv hlp).value (a-d)=0
      rw [hleft'.1]
      change L.value (a-d+(d-a))=0
      rwa [show a-d+(d-a)=0 by ring]
    · change (P.join R' (ha.trans hab) hb hrv hrp).slope (a-d)≠0
      rw [hleft.2.1]
      change (L'.join M ha hab hlv hlp).slope (a-d)≠0
      rw [hleft'.2.1]
      change L.slope (a-d+(d-a))≠0
      rwa [show a-d+(d-a)=0 by ring]
    · change (P.join R' (ha.trans hab) hb hrv hrp).value (b+d)=0
      rw [hright.1]
      change R.value (b+d+ -b)=0
      rwa [show b+d+ -b=d by ring]

/-- The scalar free-tail matrix and the central physical gauge
matrix give exactly the upper-right Dirichlet characteristic. -/
theorem spectral_gauge_piecewise_dirichlet_iff (E d a b : ℝ) (Q : ℝ → ℝ)
    (hd : 0≤d) (hab : a≤b)
    (F : SpectralFundamentalOn (fun _ => -E) 0 d)
    (T : SpectralGaugeFundamentalOn Q a b E) :
    SpectralGaugePiecewiseDirichlet E d a b Q ↔
    T.right.value b*(F.left.value d)^2+T.left.slope b*(F.right.value d)^2+
      (T.left.value b+T.right.slope b)*F.right.value d*F.left.value d=0 := by
  have hF := spectral_free_fundamental_shape E 0 d F d hd le_rfl
  constructor
  · rintro ⟨L,U,R,hL,hn,hUa,hPa,hRa,hSa,hR⟩
    have h1 := spectral_fundamental_representation F L d hd le_rfl
    have h2 := spectral_gauge_fundamental_representation T U b hab le_rfl
    have h3 := spectral_fundamental_representation F R d hd le_rfl
    rw [hL,zero_mul,zero_mul,zero_add,zero_add,hF.1] at h1
    have h2v := h2.1
    have h2p := h2.2.1
    rw [hUa,hPa,h1.1,h1.2] at h2v h2p
    rw [hRa,hSa,h2v,h2p,hR] at h3
    have hmul : L.slope 0 *
      (T.right.value b*(F.left.value d)^2+T.left.slope b*(F.right.value d)^2+
        (T.left.value b+T.right.slope b)*F.right.value d*F.left.value d)=0 := by
      calc
        _ = (L.slope 0 * F.right.value d * T.left.value b + L.slope 0 * F.left.value d * T.right.value b) * F.left.value d +
          (L.slope 0 * F.right.value d * T.left.slope b + L.slope 0 * F.left.value d * T.right.slope b) * F.right.value d := by ring
        _ = 0 := h3.1.symm
    exact (mul_eq_zero.mp hmul).resolve_left hn
  · intro h
    obtain ⟨L,hL,hLp,hLall⟩ := spectral_fundamental_realize F 0 1
    obtain ⟨U,hU,hUp,hUall⟩ := spectral_gauge_fundamental_realize T hab (L.value d) (L.slope d)
    obtain ⟨R,hR,hRp,hRall⟩ := spectral_fundamental_realize F (U.value b) (U.slope b)
    refine ⟨L,U,R,hL,by rw [hLp]; norm_num,hU,hUp,hR,hRp,?_⟩
    rw [(hRall d).1,(hUall b).1,(hUall b).2.1,(hLall d).1,(hLall d).2,hF.1]
    simp only [zero_mul,zero_add,one_mul]
    calc
      _ = T.right.value b*(F.left.value d)^2+T.left.slope b*(F.right.value d)^2+
          (T.left.value b+T.right.slope b)*F.right.value d*F.left.value d := by ring
      _ = 0 := h

/-- Exact global characteristic for literal gauge solutions, with no
operator-domain assumption and no requirement Q(a)=Q(b)=0. -/
theorem spectral_global_gauge_dirichlet_characteristic (E d a b : ℝ) (Q : ℝ → ℝ)
    (hd : 0≤d) (hab : a≤b)
    (hL : ∀ x, a-d≤x → x≤a → Q x=Q a)
    (hR : ∀ x, b≤x → x≤b+d → Q x=Q b)
    (F : SpectralFundamentalOn (fun _ => -E) 0 d)
    (T : SpectralGaugeFundamentalOn Q a b E) :
    SpectralGaugeDirichlet E d a b Q ↔
    T.right.value b*(F.left.value d)^2+T.left.slope b*(F.right.value d)^2+
      (T.left.value b+T.right.slope b)*F.right.value d*F.left.value d=0 :=
  (spectral_global_gauge_dirichlet_iff_piecewise E d a b Q hd hab hL hR).trans
    (spectral_gauge_piecewise_dirichlet_iff E d a b Q hd hab F T)

end CampaignII
#print axioms CampaignII.spectral_global_gauge_dirichlet_iff_piecewise
#print axioms CampaignII.spectral_gauge_piecewise_dirichlet_iff
#print axioms CampaignII.spectral_global_gauge_dirichlet_characteristic
#check CampaignII.spectral_global_gauge_dirichlet_characteristic
