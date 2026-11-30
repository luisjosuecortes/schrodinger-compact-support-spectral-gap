import CampaignII.SpectralFirstZero
import CampaignII.SpectralFundamentalTransfer
import CampaignII.SpectralUniformCalculus

/-! The first two quadrants of the actual normalized free oscillator,
constructed from the increment equations alone, without trigonometry. -/
namespace CampaignII

theorem spectral_oscillator_unit_norm (c s : ℝ → ℝ) (a b : ℝ)
    (hab : a ≤ b)
    (hc : SpectralUniformIncrement c (fun x => -s x) a b)
    (hs : SpectralUniformIncrement s c a b)
    (hca : c a=1) (hsa : s a=0) :
    ∀ x, a ≤ x → x ≤ b → (c x)^2+(s x)^2=1 := by
  obtain ⟨B,hB,hbd⟩ := spectral_increment_pair_bounded s c a b hab hs
  have h1 := spectral_increment_product c c (fun x => -s x) (fun x => -s x)
    a b B hB hc hc (fun x hx hy => by
      obtain ⟨hS,hC⟩ := hbd x hx hy
      exact ⟨hC,hC,by simpa using hS,by simpa using hS⟩)
  have h2 := spectral_increment_product s s c c a b B hB hs hs
    (fun x hx hy => by
      obtain ⟨hS,hC⟩ := hbd x hx hy
      exact ⟨hS,hS,hC,hC⟩)
  have h := spectral_increment_linear _ _ _ _ a b 1 h1 h2
  have hz : SpectralUniformIncrement (fun x => c x*c x+1*(s x*s x))
      (fun _ => 0) a b := by
    apply spectral_increment_congr _ _ _ a b h
    intro x _ _
    ring
  intro x hx hy
  have he := spectral_increment_endpoint_bound _ _ a x 0 hx
    (spectral_increment_restrict _ _ a b a x le_rfl hy hz)
    (fun _ _ _ => by simp)
  simp only [zero_mul] at he
  have heq := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm he (abs_nonneg _)))
  change c x*c x+1*(s x*s x)=c a*c a+1*(s a*s a) at heq
  rw [hca,hsa] at heq
  nlinarith only [heq]

theorem spectral_oscillator_unit_bounds (c s : ℝ → ℝ) (a b : ℝ)
    (hc : SpectralUniformIncrement c (fun x => -s x) a b)
    (hs : SpectralUniformIncrement s c a b)
    (hn : ∀ x, a ≤ x → x ≤ b → (c x)^2+(s x)^2=1) :
    (∀ x, a ≤ x → x ≤ b → |c x|≤1 ∧ |s x|≤1) ∧
    (∀ x y, a ≤ x → x ≤ b → a ≤ y → y ≤ b →
      |c y-c x|≤|y-x| ∧ |s y-s x|≤|y-x|) := by
  have absbound (z : ℝ) (h : z^2≤1) : |z|≤1 := by
    by_cases hz : |z|≤1
    · exact hz
    · exfalso
      have hpos : 1 < |z| := lt_of_not_ge hz
      have hsq : |z|^2≤1 := by rwa [sq_abs]
      nlinarith only [hsq,mul_pos (sub_pos.mpr hpos)
        (show 0 < |z|+1 by linarith)]
  have hbd (x : ℝ) (hx : a≤x) (hy : x≤b) : |c x|≤1 ∧ |s x|≤1 := by
    have h := hn x hx hy
    exact ⟨absbound _ (by nlinarith [sq_nonneg (s x)]),
      absbound _ (by nlinarith [sq_nonneg (c x)])⟩
  refine ⟨hbd,?_⟩
  have hcl := spectral_increment_global_lipschitz c (fun x => -s x) a b 1 hc
    (fun x hx hy => by simpa using (hbd x hx hy).2)
  have hsl := spectral_increment_global_lipschitz s c a b 1 hs
    (fun x hx hy => (hbd x hx hy).1)
  intro x y hx hx' hy hy'
  exact ⟨by simpa using hcl x y hx hx' hy hy',
    by simpa using hsl x y hx hx' hy hy'⟩

/-- First quarter of the actual oscillator. Its first c-zero is no
later than three units, and s is positive before it and equals one
at it. The lower length bound follows from unit Lipschitz continuity. -/
theorem spectral_oscillator_first_quarter (c s : ℝ → ℝ) (a b : ℝ)
    (hlen : a+3≤b)
    (hc : SpectralUniformIncrement c (fun x => -s x) a b)
    (hs : SpectralUniformIncrement s c a b)
    (hca : c a=1) (hsa : s a=0) :
    ∃ t, a+1≤t ∧ t≤a+3 ∧ c t=0 ∧ s t=1 ∧
      (∀ x, a≤x → x<t → 0<c x) ∧
      (∀ x, a<x → x≤t → 0<s x) := by
  have hab : a≤b := by linarith
  have hn := spectral_oscillator_unit_norm c s a b hab hc hs hca hsa
  obtain ⟨hbd,hlip⟩ := spectral_oscillator_unit_bounds c s a b hc hs hn
  have hcLower (x : ℝ) (hx : a≤x) (hy : x≤b) : 1-(x-a)≤c x := by
    have h := (hlip a x le_rfl hab hx hy).1
    rw [hca,abs_of_nonneg (sub_nonneg.mpr hx)] at h
    linarith [(abs_le.mp h).1]
  have hbad : ∃ x, a≤x ∧ x≤a+3 ∧ c x≤0 := by
    by_cases h : ∃ x, a≤x ∧ x≤a+3 ∧ c x≤0
    · exact h
    exfalso
    have hpos (x : ℝ) (hx : a≤x) (hy : x≤a+3) : 0<c x :=
      lt_of_not_ge (fun he => h ⟨x,hx,hy,he⟩)
    have hsm := spectral_increment_monotone s c a (a+3)
      (spectral_increment_restrict _ _ a b a (a+3) le_rfl hlen hs)
      (fun x hx hy => (hpos x hx hy).le)
    let F := fun x : ℝ => (1:ℝ)/2*(x-a)*(a+2-x)
    let f := fun x : ℝ => (1:ℝ)/2*(a+(a+2)-2*x)
    have hF : SpectralUniformIncrement F f a (a+1) :=
      spectral_increment_restrict _ _ a (a+2) a (a+1) le_rfl (by linarith)
        (spectral_parabola_increment a (a+2) 1)
    have hI := spectral_riemann_ftc F f a (a+1) (by linarith) hF
    have hJ := spectral_riemann_ftc s c a (a+1) (by linarith)
      (spectral_increment_restrict _ _ a b a (a+1) le_rfl (by linarith) hs)
    have hmono := spectral_riemann_mono f c a (a+1) _ _ (by linarith) hI hJ
      (fun x hx hy => by
        dsimp [f]
        linarith [hcLower x hx (by linarith : x≤b)])
    have hsone : 1/2≤s (a+1) := by
      dsimp [F] at hmono
      rw [hsa] at hmono
      nlinarith only [hmono]
    have hI' := spectral_riemann_ftc c (fun x => -s x) (a+1) (a+3) (by linarith)
      (spectral_increment_restrict _ _ a b (a+1) (a+3) (by linarith) hlen hc)
    have hmono' := spectral_riemann_mono (fun x => -s x) (fun _ => -(1:ℝ)/2)
      (a+1) (a+3) _ _ (by linarith) hI'
      (spectral_riemann_constant (a+1) (a+3) (-(1:ℝ)/2))
      (fun x hx hy => by
        have hh := hsm (a+1) x (by linarith) hx hy
        linarith)
    have hcap : c (a+1)≤1 :=
      (abs_le.mp (hbd (a+1) (by linarith) (by linarith)).1).2
    linarith [hpos (a+3) (by linarith) le_rfl]
  obtain ⟨t,hat,htb,hct,hcpos⟩ := spectral_first_zero c a (a+3) 1
    (by linarith) (by norm_num)
    (fun x y hx hx' hy hy' => by
      simpa using (hlip x y hx (hx'.trans hlen) hy (hy'.trans hlen)).1)
    (by rw [hca]; norm_num) hbad
  have htb' := htb.trans hlen
  have htime : a+1≤t := by
    have h := (hlip a t le_rfl hab hat.le htb').1
    rw [hca,hct,abs_of_nonneg (sub_nonneg.mpr hat.le)] at h
    norm_num at h
    linarith
  have hcn (x : ℝ) (hx : a≤x) (hy : x≤t) : 0≤c x := by
    rcases lt_or_eq_of_le hy with h|h
    · exact (hcpos x hx h).le
    · rw [h,hct]
  have hsm := spectral_increment_monotone s c a t
    (spectral_increment_restrict _ _ a b a t le_rfl htb' hs) hcn
  have hspos (x : ℝ) (hx : a<x) (hy : x≤t) : 0<s x := by
    let y := min x (a+1/2)
    have hay : a<y := lt_min hx (by linarith)
    have hyx : y≤x := min_le_left _ _
    have hyt : y≤t := hyx.trans hy
    have hsmall : y≤a+1/2 := min_le_right _ _
    have hi := spectral_riemann_ftc s c a y hay.le
      (spectral_increment_restrict _ _ a b a y le_rfl (hyt.trans htb') hs)
    have hm := spectral_riemann_mono (fun _ => (1:ℝ)/2) c a y _ _ hay.le
      (spectral_riemann_constant a y (1/2)) hi (fun z hz hzy => by
        have hh := hcLower z hz (hzy.trans (hyt.trans htb'))
        linarith)
    have h1 := hsm y x hay.le hyx hy
    rw [hsa] at hm
    linarith
  have hst : s t=1 := by
    have h := hn t hat.le htb'
    rw [hct] at h
    have hmul : (s t-1)*(s t+1)=0 := by nlinarith only [h]
    rcases mul_eq_zero.mp hmul with he|he
    · linarith
    · linarith [hspos t hat le_rfl]
  exact ⟨t,htime,htb,hct,hst,hcpos,hspos⟩

/-- The first positive s-zero of the actual unit oscillator is the
second quadrant endpoint. The two intervals have length between one
and three, and the signs are determined throughout. -/
theorem spectral_oscillator_first_half (c s : ℝ → ℝ)
    (hc : SpectralUniformIncrement c (fun x => -s x) 0 8)
    (hs : SpectralUniformIncrement s c 0 8)
    (hca : c 0=1) (hsa : s 0=0) :
    ∃ α β : ℝ, 1≤α ∧ α≤3 ∧ α+1≤β ∧ β≤α+3 ∧ β≤6 ∧
      c α=0 ∧ s α=1 ∧ s β=0 ∧ c β= -1 ∧
      (∀ x, 0≤x → x<α → 0<c x) ∧
      (∀ x, α<x → x≤β → c x<0) ∧
      (∀ x, 0<x → x<β → 0<s x) := by
  obtain ⟨α,ha1,ha3,hca0,hsa1,hcp,hsp⟩ :=
    spectral_oscillator_first_quarter c s 0 8 (by norm_num) hc hs hca hsa
  have ha0 : 0≤α := by linarith
  have hlen : α+3≤8 := by linarith
  have hs' : SpectralUniformIncrement s (fun x => -(-c x)) α 8 := by
    apply spectral_increment_congr _ _ _ α 8
      (spectral_increment_restrict _ _ 0 8 α 8 ha0 le_rfl hs)
    intro x _ _
    ring
  have hc' : SpectralUniformIncrement (fun x => -c x) s α 8 := by
    have h := spectral_increment_scale c (fun x => -s x) α 8 (-1)
      (spectral_increment_restrict _ _ 0 8 α 8 ha0 le_rfl hc)
    simpa only [neg_one_mul,neg_neg] using h
  obtain ⟨β,hb1,hb3,hsb0,hcb1,hsp',hcp'⟩ :=
    spectral_oscillator_first_quarter s (fun x => -c x) α 8 hlen hs' hc'
      hsa1 (by change -c α=0; rw [hca0,neg_zero])
  refine ⟨α,β,by linarith,by linarith,hb1,hb3,by linarith,hca0,hsa1,
    hsb0,by linarith,hcp,?_,?_⟩
  · intro x hx hy
    have hh := hcp' x hx hy
    linarith
  · intro x hx hy
    by_cases h : x≤α
    · exact hsp x hx h
    · exact hsp' x (le_of_lt (lt_of_not_ge h)) hy

end CampaignII
#print axioms CampaignII.spectral_oscillator_unit_norm
#print axioms CampaignII.spectral_oscillator_unit_bounds
#print axioms CampaignII.spectral_oscillator_first_quarter
#print axioms CampaignII.spectral_oscillator_first_half
