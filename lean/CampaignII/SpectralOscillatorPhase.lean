import CampaignII.SpectralOscillatorZeros
import CampaignII.SpectralArctanPrimitive

/-! Exact local phase of an actual unit oscillator. No trigonometric
function or assumed angle parametrization enters the proof. -/
namespace CampaignII

/-- If the cosine component stays at most -1/2, the ratio s/c has
the uniform all-tag derivative 1/c². -/
theorem spectral_oscillator_ratio_increment (c s : ℝ → ℝ) (a b : ℝ)
    (hc : SpectralUniformIncrement c (fun x => -s x) a b)
    (hs : SpectralUniformIncrement s c a b)
    (hn : ∀ x, a≤x → x≤b → (c x)^2+(s x)^2=1)
    (hneg : ∀ x, a≤x → x≤b → c x≤ -(1:ℝ)/2) :
    SpectralUniformIncrement (fun x => s x/c x) (fun x => 1/(c x)^2) a b := by
  obtain ⟨hbd,hlip⟩ := spectral_oscillator_unit_bounds c s a b hc hs hn
  intro eps he
  let eta := eps/16
  have heta : 0<eta := by dsimp [eta]; positivity
  obtain ⟨dc,hdc,hci⟩ := hc eta heta
  obtain ⟨ds,hds,hsi⟩ := hs eta heta
  refine ⟨min dc (min ds (eps/80)),lt_min hdc (lt_min hds (by positivity)),?_⟩
  intro u z v hu huz hzv hv hmesh
  have huv := huz.trans hzv
  have hgap : 0≤v-u := sub_nonneg.mpr huv
  have huz' : |u-z|≤v-u := by rw [abs_of_nonpos (sub_nonpos.mpr huz)]; linarith
  have hvz' : |v-z|≤v-u := by rw [abs_of_nonneg (sub_nonneg.mpr hzv)]; linarith
  have hbu := hbd u hu (huv.trans hv)
  have hbz := hbd z (hu.trans huz) (hzv.trans hv)
  have hbv := hbd v (hu.trans huv) hv
  have hcu := hneg u hu (huv.trans hv)
  have hcz := hneg z (hu.trans huz) (hzv.trans hv)
  have hcv := hneg v (hu.trans huv) hv
  have hcu0 : c u ≠ 0 := by linarith
  have hcz0 : c z ≠ 0 := by linarith
  have hcv0 : c v ≠ 0 := by linarith
  let D := c v*c u
  let J := (c z)^2
  have hD : 1/4≤D := by
    dsimp [D]
    have hh := mul_le_mul (show (1:ℝ)/2≤ -c v by linarith)
      (show (1:ℝ)/2≤ -c u by linarith) (by norm_num : (0:ℝ)≤1/2)
      (show 0≤ -c v by linarith)
    nlinarith only [hh]
  have hJ : 1/4≤J := by
    dsimp [J]
    have hh := mul_le_mul (show (1:ℝ)/2≤ -c z by linarith)
      (show (1:ℝ)/2≤ -c z by linarith) (by norm_num : (0:ℝ)≤1/2)
      (show 0≤ -c z by linarith)
    nlinarith only [hh]
  have hDp : 0<D := by linarith
  have hJp : 0<J := by linarith
  have hclu := ((hlip z u (hu.trans huz) (hzv.trans hv) hu (huv.trans hv)).1).trans huz'
  have hclv := ((hlip z v (hu.trans huz) (hzv.trans hv) (hu.trans huv) hv).1).trans hvz'
  have hslu := ((hlip z u (hu.trans huz) (hzv.trans hv) hu (huv.trans hv)).2).trans huz'
  have hce := hci u z v hu huz hzv hv (hmesh.trans_le (min_le_left _ _))
  have hse := hsi u z v hu huz hzv hv
    (hmesh.trans_le ((min_le_right dc _).trans (min_le_left _ _)))
  let N := c u*(s v-s u)-s u*(c v-c u)
  have hsmall (x y : ℝ) (hx : |x|≤1) (hy : |y|≤v-u) :
      |x*y|≤v-u := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hx hy (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  have herr (x y : ℝ) (hx : |x|≤1) (hy : |y|≤eta*(v-u)) :
      |x*y|≤eta*(v-u) := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hx hy (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  have hN : |N-(v-u)|≤2*eta*(v-u)+2*(v-u)^2 := by
    let X := c u*(s v-s u-c z*(v-u))
    let Y := -s u*(c v-c u-(-s z)*(v-u))
    let Z := c z*(c u-c z)+s z*(s u-s z)
    have hx : |X|≤eta*(v-u) := herr _ _ hbu.1 hse
    have hy : |Y|≤eta*(v-u) := herr _ _ (by simpa using hbu.2) hce
    have hz' : |Z|≤2*(v-u) := by
      dsimp [Z]
      have ht := abs_add (c z*(c u-c z)) (s z*(s u-s z))
      have h1 := hsmall (c z) (c u-c z) hbz.1 hclu
      have h2 := hsmall (s z) (s u-s z) hbz.2 hslu
      linarith
    have hz'' : |Z*(v-u)|≤2*(v-u)^2 := by
      rw [abs_mul,abs_of_nonneg hgap]
      have h := mul_le_mul_of_nonneg_right hz' hgap
      nlinarith only [h]
    have heq : N-(v-u)=X+Y+Z*(v-u) := by
      dsimp [N,X,Y,Z]
      have hnz := hn z (hu.trans huz) (hzv.trans hv)
      have hmul := congrArg (fun t : ℝ => t*(v-u)) hnz
      change ((c z)^2+(s z)^2)*(v-u)=1*(v-u) at hmul
      nlinarith only [hmul]
    rw [heq]
    have h1 := abs_add (X+Y) (Z*(v-u))
    have h2 := abs_add X Y
    linarith
  have hDJ : |D-J|≤2*(v-u) := by
    have heq : D-J=(c v-c z)*c u+c z*(c u-c z) := by dsimp [D,J]; ring
    rw [heq]
    have h1 := hsmall (c u) (c v-c z) hbu.1 hclv
    rw [mul_comm (c u)] at h1
    have h2 := hsmall (c z) (c u-c z) hbz.1 hclu
    have hh := abs_add ((c v-c z)*c u) (c z*(c u-c z))
    linarith
  have hfirst : |(N-(v-u))/D|≤4*(2*eta*(v-u)+2*(v-u)^2) := by
    rw [abs_div,abs_of_pos hDp]
    apply (div_le_iff₀ hDp).mpr
    have hM : 0≤2*eta*(v-u)+2*(v-u)^2 := by positivity
    have hm := mul_le_mul_of_nonneg_left hD (show 0≤4*(2*eta*(v-u)+2*(v-u)^2) by positivity)
    nlinarith only [hm,hN]
  have hsecond : |1/D-1/J|≤32*(v-u) := by
    have heq : 1/D-1/J=(J-D)/(D*J) := by
      rw [div_sub_div _ _ hDp.ne' hJp.ne',one_mul,mul_one]
    rw [heq,abs_div,abs_of_pos (mul_pos hDp hJp),abs_sub_comm]
    apply (div_le_iff₀ (mul_pos hDp hJp)).mpr
    have hprod : (1:ℝ)/16≤D*J := by
      have hh := mul_le_mul hD hJ (by norm_num : (0:ℝ)≤1/4) hDp.le
      nlinarith only [hh]
    have hh := mul_le_mul_of_nonneg_left hprod (show 0≤32*(v-u) by positivity)
    nlinarith only [hh,hDJ]
  have hsecond' : |(v-u)*(1/D-1/J)|≤32*(v-u)^2 := by
    rw [abs_mul,abs_of_nonneg hgap]
    have hh := mul_le_mul_of_nonneg_left hsecond hgap
    nlinarith only [hh]
  have hratio : s v/c v-s u/c u=N/D := by
    dsimp [N,D]
    rw [div_sub_div _ _ hcv0 hcu0]
    congr 1
    ring
  have heq : s v/c v-s u/c u-(1/(c z)^2)*(v-u)=
      (N-(v-u))/D+(v-u)*(1/D-1/J) := by
    rw [hratio]
    change N/D-1/J*(v-u)=(N-(v-u))/D+(v-u)*(1/D-1/J)
    rw [sub_div]
    ring
  have hsmallgap : v-u≤eps/80 := hmesh.le.trans
    ((min_le_right dc _).trans (min_le_right ds _))
  change |s v/c v-s u/c u-(1/(c z)^2)*(v-u)|≤eps*(v-u)
  rw [heq]
  have hsum := abs_add ((N-(v-u))/D) ((v-u)*(1/D-1/J))
  have hmul := mul_le_mul_of_nonneg_right hsmallgap hgap
  dsimp [eta] at hfirst
  linarith [show 40*(v-u)^2≤(eps/2)*(v-u) by nlinarith only [hmul]]

/-- On the negative-cosine chart the ratio has strictly positive
secants, with constants 1 and 4. -/
theorem spectral_oscillator_ratio_secant (c s : ℝ → ℝ) (a b : ℝ)
    (hR : SpectralUniformIncrement (fun x => s x/c x) (fun x => 1/(c x)^2) a b)
    (hn : ∀ x, a≤x → x≤b → (c x)^2+(s x)^2=1)
    (hneg : ∀ x, a≤x → x≤b → c x≤ -(1:ℝ)/2)
    (x y : ℝ) (hx : a≤x) (hxy : x≤y) (hy : y≤b) :
    y-x≤s y/c y-s x/c x ∧ s y/c y-s x/c x≤4*(y-x) := by
  have hcoef (z : ℝ) (hz : x≤z) (hzy : z≤y) : 1≤1/(c z)^2 ∧ 1/(c z)^2≤4 := by
    have h := hn z (hx.trans hz) (hzy.trans hy)
    have hn' := hneg z (hx.trans hz) (hzy.trans hy)
    have hlo : 1/4≤(c z)^2 := by
      have hh := mul_le_mul (show (1:ℝ)/2≤ -c z by linarith)
        (show (1:ℝ)/2≤ -c z by linarith) (by norm_num : (0:ℝ)≤1/2)
        (show 0≤ -c z by linarith)
      nlinarith only [hh]
    have hp : 0<(c z)^2 := by linarith
    exact ⟨(le_div_iff₀ hp).mpr (by nlinarith [sq_nonneg (s z)]),
      (div_le_iff₀ hp).mpr (by linarith)⟩
  have hi := spectral_riemann_ftc _ _ x y hxy
    (spectral_increment_restrict _ _ a b x y hx hy hR)
  have h1 := spectral_riemann_mono (fun _ => (1:ℝ)) _ x y _ _ hxy
    (spectral_riemann_constant x y 1) hi (fun z hz hzy => (hcoef z hz hzy).1)
  have h2 := spectral_riemann_mono _ (fun _ => (4:ℝ)) x y _ _ hxy hi
    (spectral_riemann_constant x y 4) (fun z hz hzy => (hcoef z hz hzy).2)
  exact ⟨by simpa using h1,h2⟩

/-- Exact phase matching near the first positive sine zero (or any
other sine zero where c=-1), with no assumed inverse trigonometry. -/
theorem spectral_oscillator_phase_near_zero (c s φ : ℝ → ℝ) (β : ℝ)
    (hβ : 1/2≤β) (hβ' : β+1/2≤8)
    (hc : SpectralUniformIncrement c (fun x => -s x) 0 8)
    (hs : SpectralUniformIncrement s c 0 8)
    (hc0 : c 0=1) (hs0 : s 0=0)
    (hcβ : c β= -1) (hsβ : s β=0)
    (hφ0 : φ 0=0)
    (hφ : SpectralUniformIncrement φ spectralArctanDerivative (-1) 1) :
    (∀ x, β-1/2≤x → x≤β+1/2 → c x≤ -(1:ℝ)/2 ∧ |s x/c x|≤1 ∧
      φ (s x/c x)=x-β) ∧
    (∀ x y, β-1/2≤x → x≤y → y≤β+1/2 →
      y-x≤s y/c y-s x/c x ∧ s y/c y-s x/c x≤4*(y-x)) := by
  let a := β-1/2
  let b := β+1/2
  have ha : 0≤a := by dsimp [a]; linarith
  have hb : b≤8 := hβ'
  have hab : a≤b := by dsimp [a,b]; linarith
  have haβ : a≤β := by dsimp [a]; linarith
  have hβb : β≤b := by dsimp [b]; linarith
  have hn := spectral_oscillator_unit_norm c s 0 8 (by norm_num) hc hs hc0 hs0
  obtain ⟨hbd,hlip⟩ := spectral_oscillator_unit_bounds c s 0 8 hc hs hn
  have hdist (x : ℝ) (hx : a≤x) (hy : x≤b) : |x-β|≤1/2 := by
    apply abs_le.mpr
    dsimp [a,b] at hx hy
    constructor <;> linarith
  have hneg (x : ℝ) (hx : a≤x) (hy : x≤b) : c x≤ -(1:ℝ)/2 := by
    have h := (hlip β x (ha.trans haβ) (hβb.trans hb) (ha.trans hx) (hy.trans hb)).1
    rw [hcβ] at h
    have hh := (abs_le.mp (h.trans (hdist x hx hy))).2
    linarith
  let R := fun x => s x/c x
  have hRbd (x : ℝ) (hx : a≤x) (hy : x≤b) : |R x|≤1 := by
    have h := (hlip β x (ha.trans haβ) (hβb.trans hb) (ha.trans hx) (hy.trans hb)).2
    rw [hsβ,sub_zero] at h
    have hS := h.trans (hdist x hx hy)
    have hC : 1/2≤|c x| := by rw [abs_of_nonpos (by linarith [hneg x hx hy])]; linarith [hneg x hx hy]
    have hp : 0 < |c x| := by linarith
    dsimp [R]
    rw [abs_div]
    exact (div_le_iff₀ hp).mpr (by linarith)
  have hN (x : ℝ) (hx : a≤x) (hy : x≤b) : (c x)^2+(s x)^2=1 :=
    hn x (ha.trans hx) (hy.trans hb)
  have hR := spectral_oscillator_ratio_increment c s a b
    (spectral_increment_restrict _ _ 0 8 a b ha hb hc)
    (spectral_increment_restrict _ _ 0 8 a b ha hb hs) hN hneg
  have hsec := spectral_oscillator_ratio_secant c s a b hR hN hneg
  have hprod (x : ℝ) (hx : a≤x) (hy : x≤b) :
      spectralArctanDerivative (R x)*(1/(c x)^2)=1 := by
    have hcne : c x≠0 := by linarith [hneg x hx hy]
    have hc2 : (c x)^2≠0 := pow_ne_zero _ hcne
    have heq : 1+(R x)^2=1/(c x)^2 := by
      dsimp [R]
      rw [div_pow]
      calc
        _ = (c x)^2/(c x)^2+(s x)^2/(c x)^2 := by rw [div_self hc2]
        _ = ((c x)^2+(s x)^2)/(c x)^2 := by rw [add_div]
        _ = _ := by rw [hN x hx hy]
    unfold spectralArctanDerivative
    rw [← heq,one_div_mul_cancel (by positivity : 1+(R x)^2≠0)]
  have hinc : SpectralUniformIncrement (fun x => φ (R x)) (fun _ => 1) a b := by
    intro eps he
    obtain ⟨d,hd,hφi⟩ := hφ (eps/8) (by positivity)
    obtain ⟨e,he',hRi⟩ := hR (eps/2) (by positivity)
    refine ⟨min e (d/4),lt_min he' (by positivity),?_⟩
    intro u z v hu huz hzv hv hmesh
    have huv := huz.trans hzv
    have h1 := hsec u z hu huz (hzv.trans hv)
    have h2 := hsec z v (hu.trans huz) hzv hv
    have h3 := hsec u v hu huv hv
    have hr1 : R u≤R z := by dsimp [R]; linarith [h1.1]
    have hr2 : R z≤R v := by dsimp [R]; linarith [h2.1]
    have hr3 : R v-R u≤4*(v-u) := h3.2
    have hsmall : R v-R u<d := by
      have hh := hmesh.trans_le (min_le_right _ _)
      linarith
    have hhφ := hφi (R u) (R z) (R v)
      (abs_le.mp (hRbd u hu (huv.trans hv))).1 hr1 hr2
      (abs_le.mp (hRbd v (hu.trans huv) hv)).2 hsmall
    have hhR := hRi u z v hu huz hzv hv (hmesh.trans_le (min_le_left _ _))
    change |R v-R u-(1/(c z)^2)*(v-u)|≤(eps/2)*(v-u) at hhR
    let F := spectralArctanDerivative (R z)
    have hF : |F|≤1 := by
      obtain ⟨hl,hr⟩ := spectral_arctan_derivative_bounds (R z)
        (abs_le.mp (hRbd z (hu.trans huz) (hzv.trans hv))).1
        (abs_le.mp (hRbd z (hu.trans huz) (hzv.trans hv))).2
      dsimp [F]
      rw [abs_of_nonneg (by linarith)]
      exact hr
    have hFprod : F*(1/(c z)^2)=1 := hprod z (hu.trans huz) (hzv.trans hv)
    have hE : |F*(R v-R u-(1/(c z)^2)*(v-u))|≤(eps/2)*(v-u) := by
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul hF hhR (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    change |φ (R v)-φ (R u)-1*(v-u)|≤eps*(v-u)
    have heq : φ (R v)-φ (R u)-1*(v-u)=
        (φ (R v)-φ (R u)-F*(R v-R u))+
          F*(R v-R u-(1/(c z)^2)*(v-u)) := by
      have hh := congrArg (fun t : ℝ => t*(v-u)) hFprod
      change (F*(1/(c z)^2))*(v-u)=1*(v-u) at hh
      nlinarith only [hh]
    rw [heq]
    have hbound := mul_le_mul_of_nonneg_left hr3 (show 0≤eps/8 by positivity)
    have hsum := abs_add (φ (R v)-φ (R u)-F*(R v-R u))
      (F*(R v-R u-(1/(c z)^2)*(v-u)))
    change |φ (R v)-φ (R u)-F*(R v-R u)|≤(eps/8)*(R v-R u) at hhφ
    linarith
  have hzero : SpectralUniformIncrement (fun x => φ (R x)-x) (fun _ => 0) a b := by
    have h := spectral_increment_subtract _ _ _ _ a b hinc (spectral_increment_id a b)
    simpa only [sub_self] using h
  have hconst (x : ℝ) (hx : a≤x) (hy : x≤b) : φ (R x)-x=φ (R β)-β := by
    have h := spectral_increment_global_lipschitz _ _ a b 0 hzero
      (fun _ _ _ => by simp) β x haβ hβb hx hy
    simp only [zero_mul] at h
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
  refine ⟨?_,hsec⟩
  intro x hx hy
  have hh := hconst x hx hy
  have hRβ : R β=0 := by dsimp [R]; rw [hsβ,zero_div]
  rw [hRβ,hφ0] at hh
  exact ⟨hneg x hx hy,hRbd x hx hy,by linarith⟩

end CampaignII
#print axioms CampaignII.spectral_oscillator_ratio_increment
#print axioms CampaignII.spectral_oscillator_ratio_secant
#print axioms CampaignII.spectral_oscillator_phase_near_zero
