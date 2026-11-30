import CampaignII.SpectralFundamentalExistence

/-! Actual free oscillator propagation, derived from real ODE existence
and dilation. Neither sine/cosine from a missing library nor the free
propagator matrix is assumed. -/
namespace CampaignII

theorem spectral_oscillator_exists :
    ∃ c s : ℝ → ℝ, c 0=1 ∧ s 0=0 ∧
      SpectralUniformIncrement c (fun x => -s x) 0 8 ∧
      SpectralUniformIncrement s c 0 8 := by
  let T := spectralFreeBasis 1 0 8 (by norm_num)
  refine ⟨T.left.value,T.right.value,T.left_value,T.right_value,?_,?_⟩
  · apply spectral_increment_congr _ _ _ 0 8 T.left.first
    intro x hx hy
    simpa only [neg_one_mul] using (spectral_free_fundamental_shape 1 0 8 T x hx hy).2
  · exact spectral_increment_congr _ _ _ 0 8 T.right.first
      (fun x hx hy => (spectral_free_fundamental_shape 1 0 8 T x hx hy).1)

theorem spectral_increment_dilate (F f : ℝ → ℝ) (k d : ℝ)
    (hk : 0<k) (hd : k*d≤8)
    (h : SpectralUniformIncrement F f 0 8) :
    SpectralUniformIncrement (fun x => F (k*x)) (fun x => k*f (k*x)) 0 d := by
  intro eps he
  obtain ⟨δ,hδ,hi⟩ := h (eps/k) (div_pos he hk)
  refine ⟨δ/k,div_pos hδ hk,?_⟩
  intro u z v hu huz hzv hv hs
  have h1 : 0≤k*u := mul_nonneg hk.le hu
  have h2 := mul_le_mul_of_nonneg_left huz hk.le
  have h3 := mul_le_mul_of_nonneg_left hzv hk.le
  have h4 := (mul_le_mul_of_nonneg_left hv hk.le).trans hd
  have hlen : k*v-k*u=k*(v-u) := by ring
  have hshort : k*v-k*u<δ := by
    rw [hlen,mul_comm]
    exact (lt_div_iff₀ hk).mp hs
  have hh := hi (k*u) (k*z) (k*v) h1 h2 h3 h4 hshort
  rw [hlen] at hh
  have heq : (eps/k)*(k*(v-u))=eps*(v-u) := by
    rw [← mul_assoc,div_mul_cancel₀ _ hk.ne']
  rw [heq] at hh
  change |F (k*v)-F (k*u)-k*f (k*z)*(v-u)|≤eps*(v-u)
  convert hh using 1 <;> ring

/-- Build a bounded actual solution record from its two increment
equations; the common finite bounds need not be supplied separately. -/
def spectralSolutionOfIncrements (u p q : ℝ → ℝ) (a b : ℝ)
    (hab : a≤b) (hu : SpectralUniformIncrement u p a b)
    (hp : SpectralUniformIncrement p (fun x => q x*u x) a b) :
    SpectralSolutionOn q a b where
  value := u
  slope := p
  first := hu
  second := hp
  bounded := by
    obtain ⟨B,hB,hU⟩ := spectral_increment_pair_bounded u p a b hab hu
    obtain ⟨C,hC,hP⟩ := spectral_increment_pair_bounded p (fun x => q x*u x) a b hab hp
    exact ⟨B+C,add_nonneg hB hC,fun x hx hy => ⟨
      (hU x hx hy).1.trans (by linarith),
      (hU x hx hy).2.trans (by linarith),
      (hP x hx hy).2.trans (by linarith)⟩⟩

/-- For any positive wave number, the exact normalized free basis is
obtained by scaling one unit oscillator. This supplies the actual
functions behind the usual trigonometric transfer matrix. -/
theorem spectral_scaled_free_basis (c s : ℝ → ℝ) (k d : ℝ)
    (hk : 0<k) (hd : 0≤d) (hlen : k*d≤8)
    (hc0 : c 0=1) (hs0 : s 0=0)
    (hc : SpectralUniformIncrement c (fun x => -s x) 0 8)
    (hs : SpectralUniformIncrement s c 0 8) :
    ∃ T : SpectralFundamentalOn (fun _ => -k^2) 0 d,
      (∀ x, T.left.value x=c (k*x) ∧
        T.left.slope x= -k*s (k*x) ∧
        T.right.value x=(1/k)*s (k*x) ∧ T.right.slope x=c (k*x)) := by
  have hcd := spectral_increment_dilate c (fun x => -s x) k d hk hlen hc
  have hsd := spectral_increment_dilate s c k d hk hlen hs
  have hU : SpectralUniformIncrement (fun x => c (k*x))
      (fun x => -k*s (k*x)) 0 d :=
    spectral_increment_congr _ _ _ 0 d hcd (fun x _ _ => by ring)
  have hP0 := spectral_increment_scale _ _ 0 d (-k) hsd
  have hP : SpectralUniformIncrement (fun x => -k*s (k*x))
      (fun x => (-k^2)*c (k*x)) 0 d :=
    spectral_increment_congr _ _ _ 0 d hP0 (fun x _ _ => by ring)
  have hV0 := spectral_increment_scale _ _ 0 d (1/k) hsd
  have hV : SpectralUniformIncrement (fun x => (1/k)*s (k*x))
      (fun x => c (k*x)) 0 d := by
    apply spectral_increment_congr _ _ _ 0 d hV0
    intro x _ _
    rw [← mul_assoc,div_mul_cancel₀ _ hk.ne',one_mul]
  have hR : SpectralUniformIncrement (fun x => c (k*x))
      (fun x => (-k^2)*((1/k)*s (k*x))) 0 d := by
    apply spectral_increment_congr _ _ _ 0 d hcd
    intro x _ _
    have hInv : (1/k)*k=1 := div_mul_cancel₀ _ hk.ne'
    calc
      _ = -k*s (k*x) := by ring
      _ = (-k^2)*((1/k)*s (k*x)) := by
        calc
          _ = (-k*s (k*x))*((1/k)*k) := by rw [hInv,mul_one]
          _ = _ := by ring
  let U := spectralSolutionOfIncrements _ _ (fun _ => -k^2) 0 d hd hU hP
  let V := spectralSolutionOfIncrements _ _ (fun _ => -k^2) 0 d hd hV hR
  have hu0 : U.value 0=1 := by
    change c (k*0)=1
    rw [mul_zero,hc0]
  have hp0 : U.slope 0=0 := by
    change -k*s (k*0)=0
    rw [mul_zero,hs0,mul_zero]
  have hv0 : V.value 0=0 := by
    change (1/k)*s (k*0)=0
    rw [mul_zero,hs0,mul_zero]
  have hr0 : V.slope 0=1 := by
    change c (k*0)=1
    rw [mul_zero,hc0]
  exact ⟨⟨U,V,hu0,hp0,hv0,hr0⟩,fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩

end CampaignII
#print axioms CampaignII.spectral_oscillator_exists
#print axioms CampaignII.spectral_increment_dilate
#print axioms CampaignII.spectral_scaled_free_basis
