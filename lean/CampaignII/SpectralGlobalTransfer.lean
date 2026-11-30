import CampaignII.SpectralFundamentalTransfer

/-! Actual gluing of uniform-increment solutions and a global Dirichlet
shooting criterion with two free tails. All interval and coefficient
compatibilities are explicit. This is not an operator-domain theorem. -/
namespace CampaignII

theorem spectral_increment_congr_both (F G f g : ℝ → ℝ) (a b : ℝ)
    (h : SpectralUniformIncrement F f a b)
    (hF : ∀ x, a ≤ x → x ≤ b → F x=G x)
    (hf : ∀ x, a ≤ x → x ≤ b → f x=g x) :
    SpectralUniformIncrement G g a b := by
  intro eps he
  obtain ⟨δ,hδ,hi⟩ := h eps he
  refine ⟨δ,hδ,?_⟩
  intro u z v hu huz hzv hv hs
  rw [← hF u hu (huz.trans (hzv.trans hv)),
    ← hF v (hu.trans (huz.trans hzv)) hv,
    ← hf z (hu.trans huz) (hzv.trans hv)]
  exact hi u z v hu huz hzv hv hs

theorem spectral_increment_translate (F f : ℝ → ℝ) (a b c d s : ℝ)
    (h : SpectralUniformIncrement F f a b) (ha : c+s=a) (hb : d+s=b) :
    SpectralUniformIncrement (fun x => F (x+s)) (fun x => f (x+s)) c d := by
  intro eps he
  obtain ⟨δ,hδ,hi⟩ := h eps he
  refine ⟨δ,hδ,?_⟩
  intro u z v hu huz hzv hv hs
  have h1 : a ≤ u+s := by linarith
  have h2 : u+s ≤ z+s := by linarith
  have h3 : z+s ≤ v+s := by linarith
  have h4 : v+s ≤ b := by linarith
  have hlen : v+s-(u+s)=v-u := by ring
  have he' := hi (u+s) (z+s) (v+s) h1 h2 h3 h4 (by rwa [hlen])
  rw [hlen] at he'
  exact he'

/-- A common function and increment coefficient on adjacent closed
intervals have the same uniform increment equation on their union.
The common value at the interface and the all-tag continuity of the
coefficient are essential. -/
theorem spectral_increment_join (F f : ℝ → ℝ) (a c b : ℝ)
    (hac : a ≤ c) (hcb : c ≤ b)
    (hL : SpectralUniformIncrement F f a c)
    (hR : SpectralUniformIncrement F f c b) :
    SpectralUniformIncrement F f a b := by
  intro eps he
  obtain ⟨dl,hdl,hl⟩ := hL (eps/2) (by positivity)
  obtain ⟨dr,hdr,hr⟩ := hR (eps/2) (by positivity)
  obtain ⟨el,hel,hcl⟩ :=
    spectral_increment_derivative_uniform_continuous F f a c hL (eps/2) (by positivity)
  obtain ⟨er,her,hcr⟩ :=
    spectral_increment_derivative_uniform_continuous F f c b hR (eps/2) (by positivity)
  refine ⟨min (min dl dr) (min el er),lt_min (lt_min hdl hdr) (lt_min hel her),?_⟩
  intro u z v hu huz hzv hv hs
  have hdL : v-u < dl := hs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hdR : v-u < dr := hs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have heL : v-u < el := hs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have heR : v-u < er := hs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hlen : 0 ≤ v-u := sub_nonneg.mpr (huz.trans hzv)
  have hh : eps/2*(v-u) ≤ eps*(v-u) :=
    mul_le_mul_of_nonneg_right (by linarith) hlen
  by_cases hvc : v ≤ c
  · exact (hl u z v hu huz hzv hvc hdL).trans hh
  by_cases hcu : c ≤ u
  · exact (hr u z v hcu huz hzv hv hdR).trans hh
  have huc : u ≤ c := (lt_of_not_ge hcu).le
  have hcv : c ≤ v := (lt_of_not_ge hvc).le
  have hlenL : c-u < dl := by linarith
  have hlenR : v-c < dr := by linarith
  have hnL : 0 ≤ c-u := sub_nonneg.mpr huc
  have hnR : 0 ≤ v-c := sub_nonneg.mpr hcv
  by_cases hzc : z ≤ c
  · have h1 := hl u z c hu huz hzc le_rfl hlenL
    have h2 := hr c c v le_rfl le_rfl hcv hv hlenR
    have hzdist : |c-z| < el := by
      rw [abs_of_nonneg (sub_nonneg.mpr hzc)]
      linarith
    have h3 := (hcl z c (hu.trans huz) hzc hac le_rfl hzdist).le
    have h4 : |(f c-f z)*(v-c)| ≤ eps/2*(v-c) := by
      rw [abs_mul,abs_of_nonneg hnR]
      exact mul_le_mul_of_nonneg_right h3 hnR
    calc
      _ = |(F c-F u-f z*(c-u))+(F v-F c-f c*(v-c))+(f c-f z)*(v-c)| := by
        congr 1
        ring
      _ ≤ |(F c-F u-f z*(c-u))+(F v-F c-f c*(v-c))|+|(f c-f z)*(v-c)| :=
        abs_add _ _
      _ ≤ (|F c-F u-f z*(c-u)|+|F v-F c-f c*(v-c)|)+|(f c-f z)*(v-c)| :=
        add_le_add_right (abs_add _ _) _
      _ ≤ (eps/2*(c-u)+eps/2*(v-c))+eps/2*(v-c) :=
        add_le_add (add_le_add h1 h2) h4
      _ ≤ eps*(v-u) := by nlinarith [mul_nonneg he.le hnL]
  · have hcz : c ≤ z := (lt_of_not_ge hzc).le
    have h1 := hl u c c hu huc le_rfl le_rfl hlenL
    have h2 := hr c z v le_rfl hcz hzv hv hlenR
    have hzdist : |c-z| < er := by
      rw [abs_of_nonpos (sub_nonpos.mpr hcz)]
      linarith
    have h3 := (hcr z c hcz (hzv.trans hv) le_rfl hcb hzdist).le
    have h4 : |(f c-f z)*(c-u)| ≤ eps/2*(c-u) := by
      rw [abs_mul,abs_of_nonneg hnL]
      exact mul_le_mul_of_nonneg_right h3 hnL
    calc
      _ = |(F c-F u-f c*(c-u))+(F v-F c-f z*(v-c))+(f c-f z)*(c-u)| := by
        congr 1
        ring
      _ ≤ |(F c-F u-f c*(c-u))+(F v-F c-f z*(v-c))|+|(f c-f z)*(c-u)| :=
        abs_add _ _
      _ ≤ (|F c-F u-f c*(c-u)|+|F v-F c-f z*(v-c)|)+|(f c-f z)*(c-u)| :=
        add_le_add_right (abs_add _ _) _
      _ ≤ (eps/2*(c-u)+eps/2*(v-c))+eps/2*(c-u) :=
        add_le_add (add_le_add h1 h2) h4
      _ ≤ eps*(v-u) := by nlinarith [mul_nonneg he.le hnR]

def SpectralSolutionOn.restrict {q : ℝ → ℝ} {a b : ℝ}
    (U : SpectralSolutionOn q a b) (c d : ℝ) (ha : a ≤ c) (hb : d ≤ b) :
    SpectralSolutionOn q c d where
  value := U.value
  slope := U.slope
  first := spectral_increment_restrict _ _ a b c d ha hb U.first
  second := spectral_increment_restrict _ _ a b c d ha hb U.second
  bounded := by
    obtain ⟨B,hB,hU⟩ := U.bounded
    exact ⟨B,hB,fun x hx hy => hU x (ha.trans hx) (hy.trans hb)⟩

def SpectralSolutionOn.translateTo {q r : ℝ → ℝ} {a b : ℝ}
    (U : SpectralSolutionOn q a b) (c d s : ℝ)
    (ha : c+s=a) (hb : d+s=b)
    (hq : ∀ x, c ≤ x → x ≤ d → q (x+s)=r x) :
    SpectralSolutionOn r c d where
  value := fun x => U.value (x+s)
  slope := fun x => U.slope (x+s)
  first := spectral_increment_translate _ _ a b c d s U.first ha hb
  second := by
    have h := spectral_increment_translate _ _ a b c d s U.second ha hb
    apply spectral_increment_congr _ _ _ c d h
    intro x hx hy
    dsimp
    rw [hq x hx hy]
  bounded := by
    obtain ⟨B,hB,hU⟩ := U.bounded
    refine ⟨B,hB,?_⟩
    intro x hx hy
    rw [← hq x hx hy]
    exact hU (x+s) (by linarith) (by linarith)

/-- Adjacent actual solutions for the same coefficient glue exactly when
their value and slope agree at the common endpoint. -/
noncomputable def SpectralSolutionOn.join {q : ℝ → ℝ} {a c b : ℝ}
    (L : SpectralSolutionOn q a c) (R : SpectralSolutionOn q c b)
    (hac : a ≤ c) (hcb : c ≤ b)
    (hv : L.value c=R.value c) (hp : L.slope c=R.slope c) :
    SpectralSolutionOn q a b where
  value := fun x => if x≤c then L.value x else R.value x
  slope := fun x => if x≤c then L.slope x else R.slope x
  first := by
    apply spectral_increment_join _ _ a c b hac hcb
    · apply spectral_increment_congr_both _ _ _ _ a c L.first
      · intro x hx hy
        simp [hy]
      · intro x hx hy
        simp [hy]
    · apply spectral_increment_congr_both _ _ _ _ c b R.first
      · intro x hx hy
        by_cases he : x=c
        · subst x
          simp [hv]
        · simp [show ¬ x≤c from not_le.mpr (lt_of_le_of_ne hx (Ne.symm he))]
      · intro x hx hy
        by_cases he : x=c
        · subst x
          simp [hp]
        · simp [show ¬ x≤c from not_le.mpr (lt_of_le_of_ne hx (Ne.symm he))]
  second := by
    apply spectral_increment_join _ _ a c b hac hcb
    · apply spectral_increment_congr_both _ _ _ _ a c L.second
      · intro x hx hy
        simp [hy]
      · intro x hx hy
        simp [hy]
    · apply spectral_increment_congr_both _ _ _ _ c b R.second
      · intro x hx hy
        by_cases he : x=c
        · subst x
          simp [hp]
        · simp [show ¬ x≤c from not_le.mpr (lt_of_le_of_ne hx (Ne.symm he))]
      · intro x hx hy
        by_cases he : x=c
        · subst x
          simp [hv]
        · simp [show ¬ x≤c from not_le.mpr (lt_of_le_of_ne hx (Ne.symm he))]
  bounded := by
    obtain ⟨B,hB,hL⟩ := L.bounded
    obtain ⟨C,hC,hR⟩ := R.bounded
    refine ⟨B+C,add_nonneg hB hC,?_⟩
    intro x hx hy
    by_cases hc : x≤c
    · simp only [if_pos hc]
      obtain ⟨h1,h2,h3⟩ := hL x hx hc
      exact ⟨h1.trans (by linarith),h2.trans (by linarith),h3.trans (by linarith)⟩
    · simp only [if_neg hc]
      obtain ⟨h1,h2,h3⟩ := hR x (le_of_not_ge hc) hy
      exact ⟨h1.trans (by linarith),h2.trans (by linarith),h3.trans (by linarith)⟩

theorem spectral_join_left {q : ℝ → ℝ} {a c b : ℝ}
    (L : SpectralSolutionOn q a c) (R : SpectralSolutionOn q c b)
    (hac : a ≤ c) (hcb : c ≤ b) (hv : L.value c=R.value c) (hp : L.slope c=R.slope c)
    (x : ℝ) (hx : x≤c) :
    (L.join R hac hcb hv hp).value x=L.value x ∧
    (L.join R hac hcb hv hp).slope x=L.slope x := by
  simp [SpectralSolutionOn.join,hx]

theorem spectral_join_right {q : ℝ → ℝ} {a c b : ℝ}
    (L : SpectralSolutionOn q a c) (R : SpectralSolutionOn q c b)
    (hac : a ≤ c) (hcb : c ≤ b) (hv : L.value c=R.value c) (hp : L.slope c=R.slope c)
    (x : ℝ) (hx : c≤x) :
    (L.join R hac hcb hv hp).value x=R.value x ∧
    (L.join R hac hcb hv hp).slope x=R.slope x := by
  by_cases he : x=c
  · subst x
    simp [SpectralSolutionOn.join,hv,hp]
  · have hn : ¬ x≤c := not_le.mpr (lt_of_le_of_ne hx (Ne.symm he))
    simp [SpectralSolutionOn.join,hn]

/-- The piecewise shooting condition is equivalent to the existence of
a single global actual uniform-increment solution with Dirichlet data,
provided the coefficient agrees with the free coefficient on both
closed tails. No assumption on the spectrum of an operator is used. -/
theorem spectral_global_dirichlet_iff_piecewise (E d a b : ℝ) (q : ℝ → ℝ)
    (hd : 0 ≤ d) (hab : a ≤ b)
    (hL : ∀ x, a-d ≤ x → x ≤ a → q x = -E)
    (hR : ∀ x, b ≤ x → x ≤ b+d → q x = -E) :
    (∃ U : SpectralSolutionOn q (a-d) (b+d),
      U.value (a-d)=0 ∧ U.slope (a-d)≠0 ∧ U.value (b+d)=0) ↔
      SpectralPiecewiseDirichlet E d a b q := by
  have ha : a-d≤a := by linarith
  have hb : b≤b+d := by linarith
  constructor
  · rintro ⟨U,hU,hp,hEnd⟩
    let L := (U.restrict (a-d) a le_rfl (hab.trans hb)).translateTo
      (r := fun _ => -E) 0 d (a-d) (by ring) (by ring)
      (fun x hx hy => hL _ (by linarith) (by linarith))
    let M := U.restrict a b ha hb
    let R := (U.restrict b (b+d) (ha.trans hab) le_rfl).translateTo
      (r := fun _ => -E) 0 d b (by ring) (by ring)
      (fun x hx hy => hR _ (by linarith) (by linarith))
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
    let L' := L.translateTo (r := q) (a-d) a (d-a) (by ring) (by ring)
      (fun x hx hy => (hL x hx hy).symm)
    let R' := R.translateTo (r := q) b (b+d) (-b) (by ring) (by ring)
      (fun x hx hy => (hR x hx hy).symm)
    have hlv : L'.value a=M.value a := by
      change L.value (a+(d-a))=M.value a
      rw [show a+(d-a)=d by ring, hMv]
    have hlp : L'.slope a=M.slope a := by
      change L.slope (a+(d-a))=M.slope a
      rw [show a+(d-a)=d by ring,hMp]
    let P := L'.join M ha hab hlv hlp
    have hrv : P.value b=R'.value b := by
      have hh := spectral_join_right L' M ha hab hlv hlp b hab
      change (L'.join M ha hab hlv hlp).value b=R.value (b+ -b)
      rw [hh.1,add_neg_cancel,hRv]
    have hrp : P.slope b=R'.slope b := by
      have hh := spectral_join_right L' M ha hab hlv hlp b hab
      change (L'.join M ha hab hlv hlp).slope b=R.slope (b+ -b)
      rw [hh.2,add_neg_cancel,hRp]
    let U := P.join R' (ha.trans hab) hb hrv hrp
    have hleft := spectral_join_left P R' (ha.trans hab) hb hrv hrp (a-d) (ha.trans hab)
    have hleft' := spectral_join_left L' M ha hab hlv hlp (a-d) ha
    have hright := spectral_join_right P R' (ha.trans hab) hb hrv hrp (b+d) hb
    refine ⟨U,?_,?_,?_⟩
    · change (P.join R' (ha.trans hab) hb hrv hrp).value (a-d)=0
      rw [hleft.1]
      change (L'.join M ha hab hlv hlp).value (a-d)=0
      rw [hleft'.1]
      change L.value (a-d+(d-a))=0
      rwa [show a-d+(d-a)=0 by ring]
    · change (P.join R' (ha.trans hab) hb hrv hrp).slope (a-d)≠0
      rw [hleft.2]
      change (L'.join M ha hab hlv hlp).slope (a-d)≠0
      rw [hleft'.2]
      change L.slope (a-d+(d-a))≠0
      rwa [show a-d+(d-a)=0 by ring]
    · change (P.join R' (ha.trans hab) hb hrv hrp).value (b+d)=0
      rw [hright.1]
      change R.value (b+d+ -b)=0
      rwa [show b+d+ -b=d by ring]

theorem spectral_global_dirichlet_characteristic (E d a b : ℝ) (q : ℝ → ℝ)
    (hd : 0 ≤ d) (hab : a ≤ b)
    (hL : ∀ x, a-d ≤ x → x ≤ a → q x = -E)
    (hR : ∀ x, b ≤ x → x ≤ b+d → q x = -E)
    (F : SpectralFundamentalOn (fun _ => -E) 0 d)
    (T : SpectralFundamentalOn q a b) :
    (∃ U : SpectralSolutionOn q (a-d) (b+d),
      U.value (a-d)=0 ∧ U.slope (a-d)≠0 ∧ U.value (b+d)=0) ↔
    T.right.value b*(F.left.value d)^2+T.left.slope b*(F.right.value d)^2+
      (T.left.value b+T.right.slope b)*F.right.value d*F.left.value d=0 :=
  (spectral_global_dirichlet_iff_piecewise E d a b q hd hab hL hR).trans
    (spectral_piecewise_dirichlet_iff E d a b q hd hab F T)

end CampaignII
#print axioms CampaignII.spectral_increment_translate
#print axioms CampaignII.spectral_increment_join
#print axioms CampaignII.spectral_global_dirichlet_iff_piecewise
#print axioms CampaignII.spectral_global_dirichlet_characteristic
