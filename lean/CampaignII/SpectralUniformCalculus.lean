import CampaignII.SpectralPrimitiveExistence
import CampaignII.SpectralEnergyStability

/-! Uniform calculus in the explicit epsilon-delta real-interval
framework. In particular uniform Cauchy convergence is proved using
the checked real Cauchy completeness theorem, not assumed. -/
namespace CampaignII

theorem spectral_uc_const (a b k : ℝ) :
    SpectralUniformContinuousOn (fun _ => k) a b := by
  intro eps he
  exact ⟨1,by norm_num,fun _ _ _ _ _ _ _ => by simpa using he⟩

theorem spectral_uc_add (f g : ℝ → ℝ) (a b : ℝ)
    (hf : SpectralUniformContinuousOn f a b)
    (hg : SpectralUniformContinuousOn g a b) :
    SpectralUniformContinuousOn (fun x => f x+g x) a b := by
  intro eps he
  obtain ⟨d,hd,hf'⟩ := hf (eps/2) (by positivity)
  obtain ⟨e,he',hg'⟩ := hg (eps/2) (by positivity)
  refine ⟨min d e,lt_min hd he',?_⟩
  intro x y hx hy hx' hy' hxy
  have h1 := hf' x y hx hy hx' hy' (hxy.trans_le (min_le_left _ _))
  have h2 := hg' x y hx hy hx' hy' (hxy.trans_le (min_le_right _ _))
  change |f y+g y-(f x+g x)| < eps
  calc
    _ = |(f y-f x)+(g y-g x)| := by congr 1; ring
    _ ≤ |f y-f x|+|g y-g x| := abs_add _ _
    _ < eps := by linarith

theorem spectral_uc_mul (f g : ℝ → ℝ) (a b : ℝ)
    (hab : a ≤ b) (hf : SpectralUniformContinuousOn f a b)
    (hg : SpectralUniformContinuousOn g a b) :
    SpectralUniformContinuousOn (fun x => f x*g x) a b := by
  obtain ⟨B,hB,hfb⟩ := spectral_uniform_continuous_bounded f a b hab hf
  obtain ⟨C,hC,hgb⟩ := spectral_uniform_continuous_bounded g a b hab hg
  intro eps he
  let eta := eps/(B+C+1)
  have hden : 0 < B+C+1 := by linarith
  have heta : 0 < eta := div_pos he hden
  obtain ⟨d,hd,hf'⟩ := hf eta heta
  obtain ⟨e,he',hg'⟩ := hg eta heta
  refine ⟨min d e,lt_min hd he',?_⟩
  intro x y hx hy hx' hy' hxy
  have h1 := hf' x y hx hy hx' hy' (hxy.trans_le (min_le_left _ _))
  have h2 := hg' x y hx hy hx' hy' (hxy.trans_le (min_le_right _ _))
  have h3 : |f y-f x| * |g y| ≤ eta*C :=
    mul_le_mul h1.le (hgb y hx' hy') (abs_nonneg _) heta.le
  have h4 : |f x| * |g y-g x| ≤ B*eta :=
    mul_le_mul (hfb x hx hy) h2.le (abs_nonneg _) hB
  have hcancel : eta*(B+C+1)=eps := div_mul_cancel₀ _ hden.ne'
  change |f y*g y-f x*g x| < eps
  calc
    _ = |(f y-f x)*g y+f x*(g y-g x)| := by congr 1; ring
    _ ≤ |(f y-f x)*g y|+|f x*(g y-g x)| := abs_add _ _
    _ = |f y-f x| * |g y|+|f x| * |g y-g x| := by rw [abs_mul,abs_mul]
    _ ≤ eta*C+B*eta := add_le_add h3 h4
    _ < eps := by nlinarith only [hcancel,heta]

theorem spectral_increment_global_lipschitz (F f : ℝ → ℝ) (a b M : ℝ)
    (h : SpectralUniformIncrement F f a b)
    (hbd : ∀ x, a ≤ x → x ≤ b → |f x| ≤ M) :
    ∀ x y, a ≤ x → x ≤ b → a ≤ y → y ≤ b →
      |F y-F x| ≤ M*|y-x| := by
  intro x y hx hx' hy hy'
  by_cases hxy : x≤y
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact spectral_increment_endpoint_bound F f x y M hxy
      (spectral_increment_restrict _ _ a b x y hx hy' h)
      (fun z hz hz' => hbd z (hx.trans hz) (hz'.trans hy'))
  · have hyx : y≤x := (le_of_not_ge hxy)
    rw [abs_sub_comm (F y) (F x),abs_sub_comm y x,
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact spectral_increment_endpoint_bound F f y x M hyx
      (spectral_increment_restrict _ _ a b y x hy hx' h)
      (fun z hz hz' => hbd z (hy.trans hz) (hz'.trans hx'))

theorem spectral_increment_primitive_uc (F f : ℝ → ℝ) (a b : ℝ)
    (hab : a ≤ b) (h : SpectralUniformIncrement F f a b) :
    SpectralUniformContinuousOn F a b := by
  obtain ⟨M,hM,hbd⟩ := spectral_uniform_continuous_bounded f a b hab
    (spectral_increment_derivative_uniform_continuous F f a b h)
  intro eps he
  have hden : 0 < M+1 := by linarith
  refine ⟨eps/(M+1),div_pos he hden,?_⟩
  intro x y hx hx' hy hy' hs
  have hl := spectral_increment_global_lipschitz F f a b M h hbd x y hx hx' hy hy'
  have hsmall := (lt_div_iff₀ hden).mp hs
  have hn := abs_nonneg (y-x)
  nlinarith only [hl,hsmall,hn]

theorem spectral_increment_add_constant (F f : ℝ → ℝ) (a b k : ℝ)
    (h : SpectralUniformIncrement F f a b) :
    SpectralUniformIncrement (fun x => k+F x) f a b := by
  intro eps he
  obtain ⟨d,hd,hi⟩ := h eps he
  refine ⟨d,hd,?_⟩
  intro u z v hu huz hzv hv hs
  change |k+F v-(k+F u)-f z*(v-u)| ≤ eps*(v-u)
  rw [show k+F v-(k+F u)=F v-F u by ring]
  exact hi u z v hu huz hzv hv hs

/-- Uniformly Cauchy sequences of uniformly continuous real functions
have a uniformly continuous real limit. Both uniformities concern the
actual closed interval, not any finite mesh. -/
theorem spectral_uniform_cauchy_limit (f : ℕ → ℝ → ℝ) (a b : ℝ)
    (huc : ∀ n, SpectralUniformContinuousOn (f n) a b)
    (hc : ∀ eps > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      ∀ x, a ≤ x → x ≤ b → |f n x-f m x| < eps) :
    ∃ F : ℝ → ℝ, SpectralUniformContinuousOn F a b ∧
      ∀ eps > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x, a ≤ x → x ≤ b →
        |f n x-F x| < eps := by
  classical
  have hex (x : ℝ) : ∃ y : ℝ, a ≤ x → x ≤ b →
      ∀ eps > 0, ∃ N : ℕ, ∀ n ≥ N, |f n x-y| < eps := by
    by_cases hx : a ≤ x ∧ x ≤ b
    · obtain ⟨y,hy⟩ := spectral_real_cauchy_limit (fun n => f n x)
        (fun eps he => by
          obtain ⟨N,hN⟩ := hc eps he
          exact ⟨N,fun n hn m hm => hN n hn m hm x hx.1 hx.2⟩)
      exact ⟨y,fun _ _ => hy⟩
    · exact ⟨0,fun h1 h2 => False.elim (hx ⟨h1,h2⟩)⟩
  choose F hF using hex
  have hunif : ∀ eps > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x, a ≤ x → x ≤ b →
      |f n x-F x| < eps := by
    intro eps he
    obtain ⟨N,hN⟩ := hc (eps/2) (by positivity)
    refine ⟨N,?_⟩
    intro n hn x hx hy
    obtain ⟨M,hM⟩ := hF x hx hy (eps/2) (by positivity)
    have h1 := hN n hn (max N M) (le_max_left _ _) x hx hy
    have h2 := hM (max N M) (le_max_right _ _)
    calc
      _ = |(f n x-f (max N M) x)+(f (max N M) x-F x)| := by congr 1; ring
      _ ≤ |f n x-f (max N M) x|+|f (max N M) x-F x| := abs_add _ _
      _ < eps := by linarith
  refine ⟨F,?_,hunif⟩
  intro eps he
  obtain ⟨N,hN⟩ := hunif (eps/3) (by positivity)
  obtain ⟨d,hd,hh⟩ := huc N (eps/3) (by positivity)
  refine ⟨d,hd,?_⟩
  intro x y hx hx' hy hy' hs
  have h1 := hN N le_rfl y hy hy'
  have h2 := hh x y hx hx' hy hy' hs
  have h3 := hN N le_rfl x hx hx'
  calc
    _ = |(F y-f N y)+(f N y-f N x)+(f N x-F x)| := by congr 1; ring
    _ ≤ |(F y-f N y)+(f N y-f N x)|+|f N x-F x| := abs_add _ _
    _ ≤ (|F y-f N y|+|f N y-f N x|)+|f N x-F x| :=
      add_le_add_right (abs_add _ _) _
    _ < eps := by rw [abs_sub_comm (F y) (f N y)]; linarith

/-- The elementary geometric contraction factor tends to zero; no
topological or exponential import is required. -/
theorem spectral_half_power_eventually (eps D : ℝ) (he : 0 < eps) (hD : 0 ≤ D) :
    ∃ N : ℕ, ∀ n ≥ N, D*(1/2:ℝ)^n < eps := by
  obtain ⟨N,hN⟩ := spectral_reciprocal_eventually (eps/(D+1))
    (div_pos he (by linarith))
  refine ⟨N,?_⟩
  intro n hn
  have hpow (k : ℕ) : (k:ℝ)+1 ≤ (2:ℝ)^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.cast_succ,pow_succ]
      have hk0 : 0 ≤ (k:ℝ) := by positivity
      linarith
  have hle : (1/2:ℝ)^n ≤ 1/((n:ℝ)+1) := by
    rw [div_pow,one_pow]
    exact (div_le_div_iff₀ (by positivity : 0 < (2:ℝ)^n)
      (by positivity : 0 < (n:ℝ)+1)).mpr (by simpa using hpow n)
  have hsmall := (lt_div_iff₀ (show 0 < D+1 by linarith)).mp (hN n hn)
  have hm := mul_le_mul_of_nonneg_left hle hD
  have hn0 : 0 ≤ 1/((n:ℝ)+1) := by positivity
  nlinarith only [hsmall,hm,hn0]

end CampaignII
#print axioms CampaignII.spectral_uc_add
#print axioms CampaignII.spectral_uc_mul
#print axioms CampaignII.spectral_increment_primitive_uc
#print axioms CampaignII.spectral_uniform_cauchy_limit
#print axioms CampaignII.spectral_half_power_eventually
