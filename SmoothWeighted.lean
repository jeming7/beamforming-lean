import SmoothThreshold

/-!
# Continuity of the selected power bound at each admissible spatial density

An auxiliary envelope dominates the absolute difference of two angular
magnitudes. A positive regularization permits use of the strict threshold
even when the difference vanishes everywhere.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
open Beamforming.Rigidity Beamforming.Profile Beamforming.Packing
noncomputable section
namespace Beamforming.Polar

variable {n : ℕ} {δ : ℝ}
    {U V D : Direction (Space (n+1)) → ℝ}
    {f : Vec (n+1) → ℝ}

lemma square_estimate {a b d t : ℝ} (ht : 0 < t) (hb : 0 ≤ b) (hd : |a-b| ≤ d) :
    |a^2-b^2| ≤ t*b^2 + (1+1/t)*d^2 := by
  have hs : (a-b)^2 ≤ d^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
  have h₁ : 2*b*d ≤ t*b^2 + d^2/t := by
    rw [← sub_le_iff_le_add', le_div_iff₀ ht]
    nlinarith [sq_nonneg (t*b-d)]
  obtain ⟨hlo,hhi⟩ := abs_le.mp hd
  rw [abs_le, add_mul 1 (1/t), one_mul, one_div, inv_mul_eq_div]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hlo hb, sq_nonneg (a-b), sq_nonneg d]
  · nlinarith [mul_le_mul_of_nonneg_left hhi hb]

lemma weight_estimate (hδ : 0 < δ) {t : ℝ} (ht : 0 < t)
    (hV : ∀ u, 0 ≤ V u) (hD : ∀ u, |U u - V u| ≤ D u) (x : Vec (n+1)) :
    |spatialWeight δ U x - spatialWeight δ V x| ≤
      t * spatialWeight δ V x + (1+1/t) * spatialWeight δ D x := by
  by_cases hx : euclidean (n+1) x = 0
  · simp [spatialWeight,weight,hx]
  let u := (homeomorphUnitSphereProd (Space (n+1)) ⟨euclidean (n+1) x,hx⟩).1
  let K := amplitude (n+1 : ℕ) (unitBall (n+1)) (waveConstant (n+1)) δ /
    ‖euclidean (n+1) x‖ ^ n
  have hk : 0 ≤ K := div_nonneg (physical_amplitude_pos hδ n).le (by positivity)
  have he (Z : Direction (Space (n+1)) → ℝ) :
      spatialWeight δ Z x = K * (Z u)^2 := by
    rw [spatialWeight, Function.comp_apply, weight, dif_neg hx]
    unfold K u
    ring
  rw [he, he, he, ← mul_sub, abs_mul, abs_of_nonneg hk]
  exact (mul_le_mul_of_nonneg_left (square_estimate ht (hV u) (hD u)) hk).trans_eq (by ring)

def spatialIntegral (δ : ℝ) (f : Vec (n+1) → ℝ)
    (Z : Direction (Space (n+1)) → ℝ) : ℝ := ∫ x, spatialWeight δ Z x * f x

lemma integral_estimate (hδ : 0 < δ) {t : ℝ} (ht : 0 < t)
    (hf : Admissible volume (centerDensity (n+1) δ) f)
    (hV : ∀ u, 0 ≤ V u) (hD : ∀ u, |U u - V u| ≤ D u)
    (hU' : Integrable (fun x => spatialWeight δ U x * f x))
    (hV' : Integrable (fun x => spatialWeight δ V x * f x))
    (hD' : Integrable (fun x => spatialWeight δ D x * f x)) :
    |spatialIntegral δ f U - spatialIntegral δ f V| ≤
      t * spatialIntegral δ f V + (1+1/t) * spatialIntegral δ f D := by
  unfold spatialIntegral
  rw [← integral_sub hU' hV', ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hV'.const_mul _) (hD'.const_mul _), ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hV'.const_mul t).add (hD'.const_mul (1+1/t))) ?_
  filter_upwards [hf.bounds] with x hx
  change ‖spatialWeight δ U x * f x - spatialWeight δ V x * f x‖ ≤
    t * (spatialWeight δ V x * f x) + (1+1/t) * (spatialWeight δ D x * f x)
  rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg hx.1]
  exact (mul_le_mul_of_nonneg_right (weight_estimate hδ ht hV hD x) hx.1).trans_eq (by ring)

section Norms

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : ℝ≥0∞} [Fact (1 ≤ q)]

def margin (j : ℕ) : ℝ := ((j:ℝ)+1)⁻¹

lemma margin_pos (j : ℕ) : 0 < margin j := by unfold margin; positivity

lemma margin_tendsto : Tendsto margin atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun j : ℕ =>
    show (j:ℝ) ≤ (j:ℝ)+1 from le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)

def regularize (j : ℕ) (g : Lp ℝ q μ) : Lp ℝ q μ :=
  lipschitzWith_one_norm.compLp norm_zero g +
    margin j • (memLp_const (μ := μ) (p := q) (1:ℝ)).toLp (fun _ => 1)

lemma regularize_tendsto {g : ℕ → Lp ℝ q μ} (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun j => regularize j (g j)) atTop (𝓝 0) := by
  have ha : Tendsto (fun j => lipschitzWith_one_norm.compLp norm_zero (g j)) atTop
      (𝓝 (lipschitzWith_one_norm.compLp norm_zero (0 : Lp ℝ q μ))) :=
    (lipschitzWith_one_norm.continuous_compLp norm_zero).continuousAt.tendsto.comp hg
  let one := (memLp_const (μ := μ) (p := q) (1:ℝ)).toLp (fun _ => 1)
  have hb := margin_tendsto.smul (tendsto_const_nhds (x := one))
  simpa only [LipschitzWith.compLp_zero, zero_smul, zero_add] using ha.add hb

omit [Fact (1 ≤ q)] in
lemma regularize_ae {g : Lp ℝ q μ} {G : Ω → ℝ} (hg : g =ᵐ[μ] G) (j : ℕ) :
    regularize j g =ᵐ[μ] fun u => |G u| + margin j := by
  let one := (memLp_const (μ := μ) (p := q) (1:ℝ)).toLp (fun _ => 1)
  have ho : one =ᵐ[μ] (fun _ => 1) := (memLp_const _).coeFn_toLp
  refine (Lp.coeFn_add _ _).trans ?_
  filter_upwards [hg, ho, lipschitzWith_one_norm.coeFn_compLp norm_zero g,
    Lp.coeFn_smul (margin j) one] with u hu hu' hnorm hsmul
  change lipschitzWith_one_norm.compLp norm_zero g u + (margin j • one) u = _
  rw [hnorm,hsmul,Function.comp_apply,hu,Pi.smul_apply,hu',Real.norm_eq_abs,smul_eq_mul,mul_one]

omit [Fact (1 ≤ q)] in
lemma positive_moment {g : Lp ℝ q μ} {G : Ω → ℝ} (hg : g =ᵐ[μ] G)
    (hG : ∀ u, 0 < G u) (hq0 : q ≠ 0) (hq : q ≠ ∞) :
    Integrable (fun u => G u ^ q.toReal) μ ∧ 0 < ∫ u, G u ^ q.toReal ∂μ ∧
    ‖g‖^2 = lpSq μ q.toReal G := by
  have h : MemLp G q μ := (Lp.memLp g).ae_eq hg
  have he : (fun u => ‖G u‖ ^ q.toReal) = fun u => G u ^ q.toReal :=
    funext fun u => by rw [Real.norm_of_nonneg (hG u).le]
  have hi := (integrable_norm_rpow_iff h.1 hq0 hq).mpr h
  rw [he] at hi
  have hnn : 0 ≤ (fun u => G u ^ q.toReal) := fun u => Real.rpow_nonneg (hG u).le _
  have hp : 0 < ∫ u, G u ^ q.toReal ∂μ := by
    refine (integral_nonneg hnn).lt_of_ne ?_
    intro heq
    obtain ⟨u, hu⟩ := ((integral_eq_zero_iff_of_nonneg hnn hi).mp heq.symm).exists
    exact (Real.rpow_pos_of_pos (hG u) q.toReal).ne' hu
  refine ⟨hi,hp,?_⟩
  rw [Lp.norm_def, eLpNorm_congr_ae hg, h.eLpNorm_eq_integral_rpow_norm hq0 hq, he,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hp.le _), ← Real.rpow_mul_natCast hp.le, lpSq,
    div_eq_mul_inv, mul_comm q.toReal⁻¹]
  norm_num

end Norms

lemma spatial_integral_tendsto (hm : n+1 = 2 ∨ n+1 = 3) (hδ : 0 < δ)
    (hf : Admissible volume (centerDensity (n+1) δ) f)
    {U D : ℕ → Direction (Space (n+1)) → ℝ} (hV : ∀ u, 0 ≤ V u)
    (hV' : Integrable (fun x => spatialWeight δ V x * f x))
    (hU' : ∀ᶠ j in atTop, Integrable (fun x => spatialWeight δ (U j) x * f x))
    (hD : ∀ j u, |U j u - V u| ≤ D j u)
    (hpos : ∀ j u, 0 < D j u) (hmeas : ∀ j, Measurable (D j))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq0 : q ≠ 0) (hq : q ≠ ∞)
    (hqt : q.toReal = dualExp (n+1 : ℕ))
    {G : ℕ → Lp ℝ q (directions (n+1))} (hG : ∀ j, G j =ᵐ[directions (n+1)] D j)
    (hlim : Tendsto G atTop (𝓝 0)) :
    Tendsto (fun j => spatialIntegral δ f (U j)) atTop (𝓝 (spatialIntegral δ f V)) := by
  have hbound (j : ℕ) :
      Integrable (fun x => spatialWeight δ (D j) x * f x) ∧
      spatialIntegral δ f (D j) ≤ powerFactor (n+1) δ * ‖G j‖^2 := by
    obtain ⟨hi,hp,he⟩ := positive_moment (hG j) (hpos j) hq0 hq
    rw [hqt] at hi hp he
    obtain ⟨ht,heq⟩ := spatial_threshold hm hδ (hmeas j) (fun u => (hpos j u).le) hi hp
    refine ⟨weighted_integrable ht hf,?_⟩
    rw [he, ← heq]
    exact (le_add_of_nonneg_right (mul_nonneg ht.positive.le
      (sub_nonneg.mpr hf.budget))).trans (bathtub ht hf)
  have hsmall : Tendsto (fun j => powerFactor (n+1) δ * ‖G j‖^2) atTop (𝓝 0) := by
    simpa using (hlim.norm.pow 2).const_mul (powerFactor (n+1) δ)
  have hI : 0 ≤ spatialIntegral δ f V := by
    apply integral_nonneg_of_ae
    filter_upwards [hf.bounds] with x hx
    exact mul_nonneg (spatialWeight_nonneg hδ V x) hx.1
  rw [Metric.tendsto_nhds]
  intro ε hε
  let t := ε/2 / (spatialIntegral δ f V + 1)
  have ht : 0 < t := by unfold t; positivity
  have htI : t * spatialIntegral δ f V < ε/2 := by
    calc
      _ < t * (spatialIntegral δ f V + 1) :=
        mul_lt_mul_of_pos_left (lt_add_one _) ht
      _ = ε/2 := div_mul_cancel₀ _ (by positivity)
  have hsmall' : Tendsto (fun j => (1+1/t) * (powerFactor (n+1) δ * ‖G j‖^2)) atTop (𝓝 0) :=
    by simpa using hsmall.const_mul (1+1/t)
  filter_upwards [hU',hsmall'.eventually (gt_mem_nhds (half_pos hε))] with j hj hsmallj
  rw [Real.dist_eq]
  refine (integral_estimate hδ ht hf hV (hD j) hj hV' (hbound j).1).trans_lt ?_
  have h := (mul_le_mul_of_nonneg_left (hbound j).2 (by positivity : 0 ≤ 1+1/t)).trans_lt hsmallj
  linarith only [htI,h]

/-- One fixed sequence approximates the actual pairing and the collected
power majorant at any admissible limiting density. -/
theorem polynomial_weighted_approximation (hm : n+1 = 2 ∨ n+1 = 3) (hδ : 0 < δ)
    {d : Fields (n+1)} (hd : d ≠ 0)
    (hf : Admissible volume (centerDensity (n+1) δ) f) :
    ∃ g : ℕ → polynomials (n+1), (∀ j, polyField (g j) ≠ 0) ∧
      Tendsto (fun j => ‖⟪polyField (g j),d⟫_ℂ‖ ^ 2) atTop (𝓝 (pairingSq (n+1 : ℕ) d)) ∧
      Tendsto (fun j => ∫ x, polyWeight δ (g j) x * f x) atTop
        (𝓝 (∫ x, cubeWeight δ d x * f x)) := by
  let m : ℝ := (n+1 : ℕ)
  have hm' : 1 < m := by unfold m; exact_mod_cast (show 1 < n+1 by omega)
  let q := ENNReal.ofReal (dualExp m)
  have hq2 : 2 ≤ q := two_le_dualExp hm'
  have hq0 : q ≠ 0 := (lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞) < 2) hq2).ne'
  have hq : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hqt : q.toReal = dualExp m := ENNReal.toReal_ofReal (dual_pos hm').le
  haveI : Fact (1 ≤ q) := ⟨le_trans (by norm_num : (1:ℝ≥0∞) ≤ 2) hq2⟩
  have hA : MeasurePreserving antipode (directions (n+1)) (directions (n+1)) :=
    antipode_preserving _
  let z := dualTest m antipode d
  have hz : MemLp z q (directions (n+1)) :=
    dual_mem hm' (Lp.memLp d) hA antipode_involutive
  let Z := hz.toLp z
  obtain ⟨g,hg⟩ := approx_polynomial hq Z
  let zg := fun j => ContinuousMap.toLp q (directions (n+1)) ℂ (g j).val
  change Tendsto zg atTop (𝓝 Z) at hg
  have hp : Tendsto (fun j => ‖⟪polyField (g j),d⟫_ℂ‖^2) atTop (𝓝 (pairingSq m d)) := by
    have hg2 : Tendsto (fun j => inL2 hq2 (zg j)) atTop (𝓝 (inL2 hq2 Z)) :=
      ((inL2_continuous hq2).tendsto Z).comp hg
    have ht : Tendsto (fun j => ‖⟪inL2 hq2 (zg j),d⟫_ℂ‖ ^ 2) atTop
        (𝓝 (‖⟪inL2 hq2 Z,d⟫_ℂ‖ ^ 2)) := (hg2.inner tendsto_const_nhds).norm.pow 2
    have he := inL2_pairing hq2 d hz.coeFn_toLp
    change ⟪inL2 hq2 Z,d⟫_ℂ = _ at he
    rw [he] at ht
    simpa only [zg, poly_inL2] using ht
  have hp0 : 0 < pairingSq m d := by
    have hi := peak_moment_pos (m := m) (by linarith) hd
    rw [pairingSq, dual_pairing hm' (Lp.memLp d) hA antipode_involutive]
    exact pow_pos (half_pos hi) 2
  have hne : ∀ᶠ j in atTop, polyField (g j) ≠ 0 := by
    filter_upwards [hp.eventually (lt_mem_nhds hp0)] with j hj
    intro he
    simp [he] at hj
  let V := envelope antipode z
  let U := fun j => envelope antipode (g j).val
  have hV : ∀ u, 0 ≤ V u := fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hVm : Measurable V := by
    have h := (Lp.stronglyMeasurable d).measurable
    have he : V = fun u => peak antipode d u ^ (exponent m - 1) :=
      funext (envelope_eq hm' antipode_involutive)
    rw [he]
    exact (h.norm.max (h.comp hA.measurable).norm).pow_const _
  have hw : spatialWeight δ V = cubeWeight δ d := by
    simp only [spatialWeight,V,z,m,cubeWeight,selectedWeight,Nat.cast_succ,unitBall]
  have hVi : Integrable (fun x => spatialWeight δ V x * f x) := by
    obtain ⟨_,ha,hβ⟩ := constants_pos hm
    have hdim : Module.finrank ℝ (Space (n+1)) = n+1 := by simp [Space]
    obtain ⟨ht,_,_,_⟩ := selected_threshold hdim (by omega) ha hβ hδ hd
    have ht' := (pull_threshold (coordinates_preserving (n+1)) ht).1
    rw [hw]
    unfold centerDensity at hf
    rw [Nat.cast_succ] at hf
    exact weighted_integrable ht' hf
  have hUi : ∀ᶠ j in atTop, Integrable (fun x => spatialWeight δ (U j) x * f x) :=
    hne.mono fun _ hj => weighted_integrable (polynomial_threshold hm hδ hj).1 hf
  let D := fun j u => |U j u - V u| + margin j
  let G := fun j => regularize j (pairMagnitude hA (zg j) - pairMagnitude hA Z)
  have hG (j : ℕ) : G j =ᵐ[directions (n+1)] D j := by
    have hgj : zg j =ᵐ[directions (n+1)] (g j).val := ContinuousMap.coeFn_toLp _ _
    apply regularize_ae (G := fun u => U j u - V u)
    refine (Lp.coeFn_sub _ _).trans ?_
    exact (pairMagnitude_ae hA hgj).sub (pairMagnitude_ae hA hz.coeFn_toLp)
  have hzero : Tendsto G atTop (𝓝 0) := by
    apply regularize_tendsto
    have h := ((pairMagnitude_continuous hA).tendsto Z).comp hg
    simpa only [sub_self] using h.sub (tendsto_const_nhds (x := pairMagnitude hA Z))
  have hint := spatial_integral_tendsto hm hδ hf hV hVi hUi (D := D)
    (fun j u => le_add_of_nonneg_right (margin_pos j).le)
    (fun j u => add_pos_of_nonneg_of_pos (abs_nonneg _) (margin_pos j))
    (fun j => (((polyEnvelope_continuous (g j)).measurable.sub hVm).norm).add measurable_const)
    hq0 hq hqt hG hzero
  unfold spatialIntegral at hint
  rw [hw] at hint
  obtain ⟨J,hJ⟩ := eventually_atTop.1 hne
  have hshift : Tendsto (fun j : ℕ => j + J) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) tendsto_id
  exact ⟨fun j => g (j+J),fun j => hJ _ (Nat.le_add_left _ _),hp.comp hshift,hint.comp hshift⟩

end Beamforming.Polar
end
