import TestPowerCut
import TestPowerShell
import Saturation

/-!
# Fixed-test upper estimates along vague limits

We compare the scaled power of separated arrays against an envelope that
is continuous off the origin. Only a uniform asymptotic envelope on each
fixed annulus is needed. The constants in the decay estimate may depend
on the chosen test, but are independent of the layout and the team size.
-/
open Filter Topology MeasureTheory Finset
open Beamforming.Rigidity Beamforming.Asymptotic
namespace Beamforming.Packing
noncomputable section

variable {m : ℕ} {δ ν C a ε : ℝ} {P W φ : Vec m → ℝ}
    {X : (n : ℕ) → Fin (n+1) → Vec m} {R : ℕ → ℝ}

private theorem outside_sum (hm : 1 < m) {n : ℕ} (hr : 0 < R n)
    (hscale : (R n)^m = ((n+1 : ℕ) : ℝ)) (hε : 0 < ε) (hφ : ∀ x, 0 ≤ φ x)
    (hout : ∀ x, a * R n ≤ ‖x‖ → (R n)^(m-1)*P x ≤ φ ((R n)⁻¹ • x) + ε) :
    (∑ i ∈ univ.filter (fun i => ¬ ‖X n i‖ ≤ a * R n), P (X n i)) / R n ≤
      empirical (sequence R X) n φ + ε := by
  let S := univ.filter (fun i => ¬ ‖X n i‖ ≤ a * R n)
  have hs : (R n)^(m-1)*(∑ i ∈ S, P (X n i)) ≤ ∑ i, (φ (sequence R X n i) + ε) := by
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun i _ _ => add_nonneg (hφ (sequence R X n i)) hε.le))
    refine sum_le_sum fun i hi => ?_
    have he : sequence R X n i = (R n)⁻¹ • X n i := by
      funext j
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
      rfl
    rw [he]
    exact hout _ (le_of_not_ge (mem_filter.mp hi).2)
  have hn : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have h := div_le_div_of_nonneg_right hs hn.le
  rw [add_div, mul_div_cancel_left₀ _ hn.ne'] at h
  refine le_trans (le_of_eq ?_) h
  rw [← hscale, ← pow_sub_one_mul (by omega : m ≠ 0) (R n)]
  exact (mul_div_mul_left _ _ (pow_ne_zero _ hr.ne')).symm

/-- Passage to the limit against the actual density, before maximizing
over all possible limiting densities. -/
theorem test_power_along (hm : 1 < m) (hδ : 0 < δ) (hν : 0 < ν) (hC : 0 < C)
    (pack : PeriodicBound m δ ν) (sep : ∀ n, Spaced δ (X n))
    (hr : ∀ n, 0 < R n) (hscale : ∀ n, (R n)^m = ((n+1 : ℕ) : ℝ))
    {s : ℕ → ℕ} (hs : StrictMono s) {f : Vec m → ℝ}
    (hv : VagueAlong volume (sequence R X) s f) (hf : Integrable f volume)
    (hdecay : ∀ x, P x ≤ C / (1+‖x‖)^(m-1))
    (hw : ∀ x, 0 ≤ W x) (hc : ∀ x, x ≠ 0 → ContinuousAt W x)
    (he : AnnularEstimate m P W) (hi : Integrable (fun x => W x * f x) volume)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (∑ i, P (X (s n) i)) / R (s n) ≤ (∫ x, W x * f x) + ε := by
  let K := innerConstant m C δ ν
  have hK : 0 < K := by unfold K innerConstant; positivity
  let a := ε/(4*K)
  have ha : 0 < a := by unfold a; positivity
  have hKa : K*a = ε/4 := by unfold a; field_simp
  have hε' : 0 < ε/4 := by positivity
  obtain ⟨N,hN⟩ := outside_estimate hm hC hdecay hw he ha hε'
  let φ := testCut W a N
  have hφ := hv φ (testCut_continuous ha hc N) (testCut_support W a N)
  have hlim := (scales_diverge m hr hscale).comp hs.tendsto_atTop
  have ht := (tendsto_const_nhds (x := K)).div_atTop hlim
  have hlow := testCut_integral ha hc hw hf (density_nonneg hf hv) hi N
  have hsmall : ∀ᶠ n in atTop, K / R (s n) < ε / 4 :=
    ht.eventually (gt_mem_nhds hε')
  have htest : ∀ᶠ n in atTop, empirical (sequence R X) (s n) φ <
      (∫ x, W x * f x) + ε/4 :=
    hφ.eventually (gt_mem_nhds (hlow.trans_lt (lt_add_of_pos_right _ hε')))
  filter_upwards [hsmall, htest, hlim.eventually hN] with n hn hn' hN'
  have hr' := hr (s n)
  let inside := fun i => ‖X (s n) i‖ ≤ a * R (s n)
  have hin := origin_sum (by omega : 0 < m) hδ hν hC pack (sep (s n)) hdecay
    (univ.filter inside) (mul_nonneg ha.le hr'.le) (fun _ h => (mem_filter.mp h).2)
  have hin' := div_le_div_of_nonneg_right hin hr'.le
  rw [show innerConstant m C δ ν * (1 + a * R (s n)) / R (s n) =
      K / R (s n) + K*a by change K * _ / _ = _; field_simp] at hin'
  have hout := outside_sum (X := X) (P := P) (a := a) (φ := φ) hm hr' (hscale _) hε'
    (fun x => (testCut_bounds hw a N x).1) hN'
  rw [← sum_filter_add_sum_filter_not univ inside, add_div]
  apply (add_le_add hin' hout).trans
  linarith only [hn,hn',hKa,hε]


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {g : Vec m → V} {z : V} {k χ : ℝ}

/-- Scale physical power to cancel the wavenumber prefactor in the lower bound. -/
def testPower (k δ : ℝ) (z : V) (g : Vec m → V) (x : Vec m) : ℝ :=
  (k * δ)^((m:ℝ)-1) * power z (g x)

theorem collected_eq (hm : 1 < m) (hk : 0 < k) (hδ : 0 < δ) (hχ : 0 < χ)
    {n : ℕ} (hr : 0 < R n) (hscale : (R n)^m = ((n+1 : ℕ) : ℝ)) :
    collected X g k δ χ z n = (∑ i, testPower k δ z g (X n i)) / R n := by
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have hroot : ((n+1:ℕ):ℝ) ^ (1/(m:ℝ)) = R n := by
    rw [← hscale, ← Real.rpow_natCast_mul hr.le, show (m:ℝ) * (1/(m:ℝ)) = 1 by field_simp, Real.rpow_one]
  unfold collected scale testPower
  rw [hroot, ← Finset.mul_sum]
  field_simp

/-- Fixed-layout version of the estimate, in the normalization used by the
shape theorem. Integrability of the weighted limit is supplied by the threshold. -/
theorem collected_along (hm : 1 < m) (hk : 0 < k) (hδ : 0 < δ) (hχ : 0 < χ) (hC : 0 < C)
    (pack : PeriodicBound m δ ν) (sep : ∀ n, Spaced δ (X n))
    (hr : ∀ n, 0 < R n) (hscale : ∀ n, (R n)^m = ((n+1 : ℕ) : ℝ))
    {s : ℕ → ℕ} (hs : StrictMono s) {f : Vec m → ℝ}
    (hv : VagueAlong volume (sequence R X) s f) (hf : Integrable f volume)
    (hdecay : ∀ x, testPower k δ z g x ≤ C / (1+‖x‖)^(m-1))
    (hw : ∀ x, 0 ≤ W x) (hc : ∀ x, x ≠ 0 → ContinuousAt W x)
    (he : AnnularEstimate m (testPower k δ z g) W)
    {τ : ℝ} (T : Threshold volume W ν τ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, collected X g k δ χ z (s n) ≤ (∫ x, W x * f x) + ε := by
  have ha := admissible pack hδ sep hr hscale hs hf hv
  filter_upwards [test_power_along hm hδ T.cap hC pack sep hr hscale hs hv hf hdecay hw hc he
      (weighted_integrable T ha) ε hε] with n hn
  rw [collected_eq hm hk hδ hχ (hr (s n)) (hscale (s n))]
  exact hn


/-- Integer growth scale of the array indexed by n+1. -/
def testScale (m n : ℕ) : ℝ := ((n+1 : ℕ):ℝ) ^ (1/(m:ℝ))

theorem testScale_positive (m n : ℕ) : 0 < testScale m n := by
  unfold testScale
  positivity

theorem testScale_power (hm : 1 < m) (n : ℕ) : testScale m n ^ m = ((n+1:ℕ):ℝ) := by
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [testScale, ← Real.rpow_mul_natCast (by positivity), one_div, inv_mul_cancel₀ hm'.ne',
    Real.rpow_one]

private theorem exists_layout (hm : 1 < m) (hδ : 0 < δ) (N : ℕ) :
    ∃ Y : Fin N → Vec m, Spaced δ Y := by
  refine ⟨fun i _ => δ * i.val, ?_⟩
  intro i j hij
  have hg : (1:ℝ) ≤ |(i.val:ℝ) - j.val| := by
    rcases lt_or_gt_of_ne hij with h|h
    · rw [abs_sub_comm]
      apply le_trans _ (le_abs_self _)
      rw [le_sub_iff_add_le, add_comm]
      exact_mod_cast (Nat.succ_le_iff.mpr (show i.val < j.val from h))
    · apply le_trans _ (le_abs_self _)
      rw [le_sub_iff_add_le, add_comm]
      exact_mod_cast (Nat.succ_le_iff.mpr (show j.val < i.val from h))
  let l : Fin m := ⟨0, by omega⟩
  refine le_trans ?_ (single_le_sum (f := fun _ : Fin m => (δ * i.val - δ * j.val)^2)
    (fun _ _ => sq_nonneg _) (mem_univ l))
  rw [← mul_sub]
  have hh := pow_le_pow_left₀ hδ.le (le_mul_of_one_le_right hδ.le hg) 2
  simpa only [mul_pow,sq_abs] using hh

/-- Uniformity over all layouts follows by contradiction and vague extraction.
Only the existence of subsequential densities is used from compactness. -/
theorem uniform_test_power (hm : 1 < m) (hk : 0 < k) (hδ : 0 < δ) (hχ : 0 < χ) (hC : 0 < C)
    (pack : PeriodicBound m δ ν)
    (hdecay : ∀ x, testPower k δ z g x ≤ C / (1+‖x‖)^(m-1))
    (hw : ∀ x, 0 ≤ W x) (hc : ∀ x, x ≠ 0 → ContinuousAt W x)
    (he : AnnularEstimate m (testPower k δ z g) W)
    {τ : ℝ} (T : Threshold volume W ν τ)
    (compact : ∀ Y : (n : ℕ) → Fin (n+1) → Vec m, (∀ n, Spaced δ (Y n)) →
      ∀ s : ℕ → ℕ, StrictMono s → ∃ (t:ℕ→ℕ) (f : Vec m → ℝ), StrictMono t ∧
        VagueAlong volume (sequence (testScale m) Y) (s ∘ t) f ∧ Admissible volume ν f)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ Y : Fin N → Vec m, Spaced δ Y →
      χ * (∑ i, power z (g (Y i))) / scale k δ χ m N ≤
        (∫ x, W x * filled W ν τ x) + ε := by
  classical
  let B := ∫ x, W x * filled W ν τ x
  let bad := fun (n : ℕ) (Y : Fin (n+1) → Vec m) =>
    B + ε < χ * (∑ i, power z (g (Y i))) / scale k δ χ m (n+1)
  by_contra hbad
  have hb : ∃ᶠ n : ℕ in atTop, ∃ Y, Spaced δ Y ∧ bad n Y := by
    by_contra h
    have h' : ∀ᶠ n : ℕ in atTop, ¬ ∃ Y, Spaced δ Y ∧ bad n Y := not_frequently.mp h
    obtain ⟨N,hN⟩ := eventually_atTop.mp h'
    apply hbad
    refine eventually_atTop.mpr ⟨N+1, ?_⟩
    rintro (_ | n) hn
    · omega
    intro Y hY
    exact le_of_not_gt (fun hgt => hN n (by omega) ⟨Y,hY,hgt⟩)
  have chooseY (n : ℕ) : ∃ Y, Spaced δ Y ∧ ((∃ Z, Spaced δ Z ∧ bad n Z) → bad n Y) := by
    by_cases h : ∃ Z, Spaced δ Z ∧ bad n Z
    · obtain ⟨Z,hZ,hZ'⟩ := h
      exact ⟨Z,hZ,fun _ => hZ'⟩
    · obtain ⟨Z,hZ⟩ := exists_layout hm hδ (n+1)
      exact ⟨Z,hZ,fun he => (h he).elim⟩
  choose Y hY hYbad using chooseY
  obtain ⟨s,hs,hb'⟩ := extraction_of_frequently_atTop hb
  obtain ⟨t,f,ht,hv,hf⟩ := compact Y hY s hs
  obtain ⟨n,hn⟩ := (collected_along hm hk hδ hχ hC pack hY (testScale_positive m)
    (testScale_power hm) (hs.comp ht) hv hf.integrable hdecay hw hc he T ε hε).exists
  have hbound : (∫ x, W x * f x) ≤ B :=
    (le_add_of_nonneg_right (mul_nonneg T.positive.le (sub_nonneg.mpr hf.budget))).trans
      (bathtub T hf)
  have hfalse : B + ε < collected Y g k δ χ z (s (t n)) := hYbad _ (hb' (t n))
  exact hfalse.not_ge (hn.trans (add_le_add_left hbound ε))

end
end Beamforming.Packing
