import Mathlib

/-!
# Theorem 3 and Corollary 3b for a three-bidder allocation

Notation:
* `k s = L(s)/s`, so `L(s) = s * k s` and `lam' = L`.
* In the band, the second-highest bidder's allocation is
  `mu(a,c) = (2 lam(a) + lam(c))/(2c) - a^2 J(a,c)/(c (a-c)^2)`, where
  `J(a,c) = ∫_c^a L(s)(1 - c/s) ds = ∫_c^a k(s)(s - c) ds`.
Every statement below writes `mu` out in full, so it needs no definitions.

Each statement must be proved exactly as written. Do not weaken or edit it.
-/

open MeasureTheory intervalIntegral Filter Topology Set

namespace MaxminN3Verify

/-- Helper: a primitive based at `0` of an interval-integrable function tends to `0` at `0+`. -/
theorem tendsto_primitive_zero_right {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 a) :
    Tendsto (fun c : ℝ => ∫ t in (0 : ℝ)..c, f t) (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousOn (fun c : ℝ => ∫ t in (0 : ℝ)..c, f t) (uIcc 0 a) :=
    intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc
  have h0 : Tendsto (fun c : ℝ => ∫ t in (0 : ℝ)..c, f t) (𝓝[uIcc 0 a] 0)
      (𝓝 (∫ t in (0 : ℝ)..0, f t)) := (hcont 0 left_mem_uIcc).tendsto
  rw [intervalIntegral.integral_same] at h0
  refine h0.mono_left (nhdsWithin_le_iff.mpr ?_)
  rw [uIcc_of_le ha.le]
  exact Icc_mem_nhdsGT ha

/-- Theorem 3, core: a strictly increasing integrable `k` makes the limit weight integral negative.
(The weight `1 - 2s/a` integrates to zero on `(0, a)`.) -/
theorem thm3_core (a : ℝ) (ha : 0 < a) (k : ℝ → ℝ)
    (hmono : StrictMonoOn k (Ioc 0 a))
    (hint : IntervalIntegrable k volume 0 a) :
    ∫ s in (0 : ℝ)..a, k s * (1 - 2 * s / a) < 0 := by
  have hm0 : 0 < a / 2 := by positivity
  have hma : a / 2 < a := by linarith
  have hw : Continuous (fun s : ℝ => 1 - 2 * s / a) := by fun_prop
  have hkw : IntervalIntegrable (fun s => k s * (1 - 2 * s / a)) volume 0 a :=
    hint.mul_continuousOn hw.continuousOn
  have hcw : IntervalIntegrable (fun s => k (a / 2) * (1 - 2 * s / a)) volume 0 a :=
    (continuous_const.mul hw).intervalIntegrable 0 a
  have hg : IntervalIntegrable
      (fun s => k (a / 2) * (1 - 2 * s / a) - k s * (1 - 2 * s / a)) volume 0 a := hcw.sub hkw
  have hmem : a / 2 ∈ uIcc 0 a := by
    rw [uIcc_of_le ha.le]; exact ⟨hm0.le, hma.le⟩
  have hg1 : IntervalIntegrable
      (fun s => k (a / 2) * (1 - 2 * s / a) - k s * (1 - 2 * s / a)) volume 0 (a / 2) :=
    hg.mono_set (uIcc_subset_uIcc left_mem_uIcc hmem)
  have hg2 : IntervalIntegrable
      (fun s => k (a / 2) * (1 - 2 * s / a) - k s * (1 - 2 * s / a)) volume (a / 2) a :=
    hg.mono_set (uIcc_subset_uIcc hmem right_mem_uIcc)
  have h1 : 0 < ∫ s in (0 : ℝ)..(a / 2),
      (k (a / 2) * (1 - 2 * s / a) - k s * (1 - 2 * s / a)) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hg1 (fun s hs => ?_) hm0
    have hk : k s < k (a / 2) := hmono ⟨hs.1, by linarith [hs.2]⟩ ⟨hm0, hma.le⟩ hs.2
    have hpos : 0 < 1 - 2 * s / a := by
      rw [sub_pos, div_lt_one ha]; linarith [hs.2]
    nlinarith [mul_pos (sub_pos.mpr hk) hpos]
  have h2 : 0 < ∫ s in (a / 2)..a,
      (k (a / 2) * (1 - 2 * s / a) - k s * (1 - 2 * s / a)) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hg2 (fun s hs => ?_) hma
    have hk : k (a / 2) < k s := hmono ⟨hm0, hma.le⟩ ⟨by linarith [hs.1], hs.2.le⟩ hs.1
    have hneg : 0 < 2 * s / a - 1 := by
      rw [sub_pos, one_lt_div ha]; linarith [hs.1]
    nlinarith [mul_pos (sub_pos.mpr hk) hneg]
  have hsum := intervalIntegral.integral_add_adjacent_intervals hg1 hg2
  have hsub := intervalIntegral.integral_sub hcw hkw
  have hconst : ∫ s in (0 : ℝ)..a, k (a / 2) * (1 - 2 * s / a) = 0 := by
    have hF : ∀ s ∈ uIcc 0 a, HasDerivAt (fun s : ℝ => k (a / 2) * (s - s ^ 2 / a))
        (k (a / 2) * (1 - 2 * s / a)) s := by
      intro s _
      have h := ((hasDerivAt_id' s).sub ((hasDerivAt_pow 2 s).div_const a)).const_mul (k (a / 2))
      convert h using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcw]
    field_simp
    ring
  linarith

/-- Theorem 3, limit: with `lam(0+) = 0`, as `c → 0+` the band allocation `mu(a,c)` tends to
`∫_0^a k(s)(1 - 2s/a) ds`. -/
theorem thm3_limit (a : ℝ) (ha : 0 < a) (k lam : ℝ → ℝ)
    (hint : IntervalIntegrable k volume 0 a)
    (hlam : ∀ s ∈ Icc 0 a, lam s = ∫ t in (0 : ℝ)..s, t * k t) :
    Tendsto
      (fun c : ℝ => (2 * lam a + lam c) / (2 * c)
        - a ^ 2 * (∫ s in c..a, k s * (s - c)) / (c * (a - c) ^ 2))
      (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..a, k s * (1 - 2 * s / a))) := by
  -- integrability facts
  have hsk : IntervalIntegrable (fun t => t * k t) volume 0 a :=
    hint.continuousOn_mul continuousOn_id
  have hsub_left : ∀ c ∈ Icc 0 a, uIcc 0 c ⊆ uIcc 0 a := fun c hc =>
    uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le ha.le]; exact hc)
  have hsub_right : ∀ c ∈ Icc 0 a, uIcc c a ⊆ uIcc 0 a := fun c hc =>
    uIcc_subset_uIcc (by rw [uIcc_of_le ha.le]; exact hc) right_mem_uIcc
  have haI : a ∈ Icc 0 a := right_mem_Icc.mpr ha.le
  have ha0 : a ≠ 0 := ha.ne'
  -- the limit value, in closed form
  have hval : ∫ s in (0 : ℝ)..a, k s * (1 - 2 * s / a)
      = (∫ s in (0 : ℝ)..a, k s) - 2 / a * lam a := by
    rw [hlam a haI]
    have h : ∀ s, k s * (1 - 2 * s / a) = k s - 2 / a * (s * k s) := fun s => by ring
    simp only [h]
    rw [intervalIntegral.integral_sub hint (hsk.const_mul _),
      intervalIntegral.integral_const_mul]
  -- on `(0, a)` the allocation is an explicit combination of three pieces
  have hev : (fun c : ℝ => lam a * ((c - 2 * a) / (a - c) ^ 2)
        + lam c / c * (1 / 2 + a ^ 2 / (a - c) ^ 2)
        + ((∫ s in (0 : ℝ)..a, k s) - ∫ s in (0 : ℝ)..c, k s) * (a ^ 2 / (a - c) ^ 2))
      =ᶠ[𝓝[>] 0] (fun c : ℝ => (2 * lam a + lam c) / (2 * c)
        - a ^ 2 * (∫ s in c..a, k s * (s - c)) / (c * (a - c) ^ 2)) := by
    filter_upwards [Ioo_mem_nhdsGT ha] with c hc
    have hc0 : c ≠ 0 := hc.1.ne'
    have hac : a - c ≠ 0 := (sub_pos.mpr hc.2).ne'
    have hcI : c ∈ Icc 0 a := ⟨hc.1.le, hc.2.le⟩
    have hJ : ∫ s in c..a, k s * (s - c)
        = (lam a - lam c) - c * ((∫ s in (0 : ℝ)..a, k s) - ∫ s in (0 : ℝ)..c, k s) := by
      have h : ∀ s, k s * (s - c) = s * k s - c * k s := fun s => by ring
      simp only [h]
      rw [intervalIntegral.integral_sub (hsk.mono_set (hsub_right c hcI))
          ((hint.mono_set (hsub_right c hcI)).const_mul c),
        intervalIntegral.integral_const_mul, hlam a haI, hlam c hcI,
        intervalIntegral.integral_interval_sub_left hsk (hsk.mono_set (hsub_left c hcI)),
        intervalIntegral.integral_interval_sub_left hint (hint.mono_set (hsub_left c hcI))]
    rw [hJ]
    field_simp
    ring
  refine Tendsto.congr' hev ?_
  rw [hval]
  -- the three limits
  have hid : Tendsto (fun c : ℝ => c) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun c : ℝ => (a - c) ^ 2) (𝓝[>] 0) (𝓝 ((a - 0) ^ 2)) :=
    (hid.const_sub a).pow 2
  have hden0 : (a - 0) ^ 2 ≠ 0 := by rw [sub_zero]; exact pow_ne_zero 2 ha0
  have hP : Tendsto (fun c : ℝ => (c - 2 * a) / (a - c) ^ 2) (𝓝[>] 0) (𝓝 (-(2 / a))) := by
    have h := (hid.sub_const (2 * a)).div hden hden0
    have e : (0 - 2 * a) / (a - 0) ^ 2 = -(2 / a) := by
      rw [sub_zero, zero_sub, neg_div, pow_two, mul_div_mul_right _ _ ha0]
    rwa [e] at h
  have hQ : Tendsto (fun c : ℝ => a ^ 2 / (a - c) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := a ^ 2) (f := 𝓝[>] (0 : ℝ))).div hden hden0
    have e : a ^ 2 / (a - 0) ^ 2 = 1 := by
      rw [sub_zero, div_self (pow_ne_zero 2 ha0)]
    rwa [e] at h
  have hK : Tendsto (fun c : ℝ => ∫ s in (0 : ℝ)..c, k s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_primitive_zero_right ha hint
  have hL : Tendsto (fun c : ℝ => lam c / c) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_primitive_zero_right ha hint.abs)
    filter_upwards [Ioo_mem_nhdsGT ha] with c hc
    have hcI : c ∈ Icc 0 a := ⟨hc.1.le, hc.2.le⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hc.1, div_le_iff₀ hc.1, hlam c hcI]
    calc |∫ t in (0 : ℝ)..c, t * k t|
        ≤ ∫ t in (0 : ℝ)..c, |t * k t| :=
          intervalIntegral.abs_integral_le_integral_abs hc.1.le
      _ ≤ ∫ t in (0 : ℝ)..c, c * |k t| := by
          refine intervalIntegral.integral_mono_on hc.1.le
            (hsk.mono_set (hsub_left c hcI)).abs
            ((hint.mono_set (hsub_left c hcI)).abs.const_mul c) (fun t ht => ?_)
          rw [abs_mul, abs_of_nonneg ht.1]
          exact mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
      _ = (∫ t in (0 : ℝ)..c, |k t|) * c := by
          rw [intervalIntegral.integral_const_mul, mul_comm]
  have hfin := ((hP.const_mul (lam a)).add (hL.mul (hQ.const_add (1 / 2)))).add
    ((hK.const_sub (∫ s in (0 : ℝ)..a, k s)).mul hQ)
  convert hfin using 2
  ring

/-- Theorem 3 as stated by the team: if `k = L/s` is strictly increasing on `(0, a]`, then
`mu(a,c) < 0` for every small enough `c > 0`. -/
theorem thm3_negative (a : ℝ) (ha : 0 < a) (k lam : ℝ → ℝ)
    (hmono : StrictMonoOn k (Ioc 0 a))
    (hint : IntervalIntegrable k volume 0 a)
    (hlam : ∀ s ∈ Icc 0 a, lam s = ∫ t in (0 : ℝ)..s, t * k t) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ),
      (2 * lam a + lam c) / (2 * c)
        - a ^ 2 * (∫ s in c..a, k s * (s - c)) / (c * (a - c) ^ 2) < 0 := by
  exact (thm3_limit a ha k lam hint hlam).eventually
    (gt_mem_nhds (thm3_core a ha k hmono hint))

/-- Corollary 3b, the chain: if `k' ≥ kap` on `[c, a]`, then
`mu(a,c) ≤ c A(c)/2 - kap (a^2 - c^2)/6`, where `c A(c)/2 = (3 lam(c)/c - L(c))/2 = mu(c,c)`.
This combines identity (I2), identity (I3), the bound `∫_c^b (k(s) - k(b))(s - c) ds ≤ -kap (b-c)^3/6`,
and integration in `b` from `c` to `a`. -/
theorem cor3b_chain (a c kap : ℝ) (hc : 0 < c) (hca : c < a) (k k' lam : ℝ → ℝ)
    (hderiv : ∀ s ∈ Icc c a, HasDerivAt k (k' s) s)
    (hkap : ∀ s ∈ Icc c a, kap ≤ k' s)
    (hlam : ∀ s ∈ Icc c a, lam s = lam c + ∫ t in c..s, t * k t) :
    (2 * lam a + lam c) / (2 * c)
        - a ^ 2 * (∫ s in c..a, k s * (s - c)) / (c * (a - c) ^ 2)
      ≤ (3 * lam c / c - c * k c) / 2 - kap * (a ^ 2 - c ^ 2) / 6 := by
  have hd : 0 < a - c := sub_pos.mpr hca
  have h2ac : 0 < 2 * a - c := by linarith
  have hcq : 0 < c * (2 * a - c) := mul_pos hc h2ac
  have hkc : ContinuousOn k (Icc c a) := fun s hs =>
    (hderiv s hs).continuousAt.continuousWithinAt
  have hkc' : ContinuousOn k (uIcc c a) := by rwa [uIcc_of_le hca.le]
  have hki : IntervalIntegrable k volume c a := hkc'.intervalIntegrable
  -- `h s = k s - kap * s` is monotone on `[c, a]`
  have hmono : MonotoneOn (fun s => k s - kap * s) (Icc c a) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => k' s - kap * 1)
      (convex_Icc c a) (hkc.sub (by fun_prop)) (fun x hx => ?_) (fun x hx => ?_)
    · exact ((hderiv x (interior_subset hx)).sub
        ((hasDerivAt_id' x).const_mul kap)).hasDerivWithinAt
    · have := hkap x (interior_subset hx)
      simp only [mul_one]
      linarith
  -- the zero `σ` of the weight `(a - c)^2 s - a^2 (s - c) = c (2a - c) (σ - s)`
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = a ^ 2 / (2 * a - c) := ⟨_, rfl⟩
  have hσ' : σ * (2 * a - c) = a ^ 2 := by rw [hσ, div_mul_cancel₀ _ h2ac.ne']
  have hσc : c < σ := by
    rw [hσ, lt_div_iff₀ h2ac]; nlinarith [mul_pos hd hd]
  have hσa : σ < a := by
    rw [hσ, div_lt_iff₀ h2ac]; nlinarith [mul_pos (hc.trans hca) hd]
  have hσI : σ ∈ Icc c a := ⟨hσc.le, hσa.le⟩
  have hcI : c ∈ Icc c a := left_mem_Icc.mpr hca.le
  have haI : a ∈ Icc c a := right_mem_Icc.mpr hca.le
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = k σ - kap * σ := ⟨_, rfl⟩
  have hHc : k c - kap * c ≤ H := by rw [hH]; exact hmono hcI hσI hσc.le
  have hw : ∀ s : ℝ, (a - c) ^ 2 * s - a ^ 2 * (s - c) = c * (2 * a - c) * (σ - s) := by
    intro s
    linear_combination (-c) * hσ'
  -- pointwise comparison of `k` with the affine function `H + kap * s` against the weight
  have hpt : ∀ s ∈ Icc c a, k s * ((a - c) ^ 2 * s - a ^ 2 * (s - c))
      ≤ (H + kap * s) * ((a - c) ^ 2 * s - a ^ 2 * (s - c)) := by
    intro s hs
    rw [hw s]
    rcases le_total s σ with h | h
    · have h1 : k s - kap * s ≤ H := by rw [hH]; exact hmono hs hσI h
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg hcq.le (sub_nonneg.mpr h))]
    · have h1 : H ≤ k s - kap * s := by rw [hH]; exact hmono hσI hs h
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg hcq.le (sub_nonneg.mpr h))]
  -- integrability of the pieces
  have hI1 : IntervalIntegrable (fun s => s * k s) volume c a :=
    hki.continuousOn_mul continuousOn_id
  have hI2 : IntervalIntegrable (fun s => k s * (s - c)) volume c a :=
    hki.mul_continuousOn (by fun_prop)
  have hI3 : IntervalIntegrable (fun s => k s * ((a - c) ^ 2 * s - a ^ 2 * (s - c))) volume c a :=
    hki.mul_continuousOn (by fun_prop)
  have hI4 : IntervalIntegrable
      (fun s => (H + kap * s) * ((a - c) ^ 2 * s - a ^ 2 * (s - c))) volume c a :=
    Continuous.intervalIntegrable (by fun_prop) c a
  -- linearity
  have hlin : ∫ s in c..a, k s * ((a - c) ^ 2 * s - a ^ 2 * (s - c))
      = (a - c) ^ 2 * (∫ s in c..a, s * k s) - a ^ 2 * ∫ s in c..a, k s * (s - c) := by
    have h : ∀ s, k s * ((a - c) ^ 2 * s - a ^ 2 * (s - c))
        = (a - c) ^ 2 * (s * k s) - a ^ 2 * (k s * (s - c)) := fun s => by ring
    simp only [h]
    rw [intervalIntegral.integral_sub (hI1.const_mul _) (hI2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  -- the affine comparison integral, in closed form
  have hpoly : ∫ s in c..a, (H + kap * s) * ((a - c) ^ 2 * s - a ^ 2 * (s - c))
      = -(H + kap * c) * c ^ 2 * (a - c) ^ 2 / 2 - kap * c * (a + c) * (a - c) ^ 3 / 6 := by
    have hF : ∀ s ∈ uIcc c a, HasDerivAt
        (fun s : ℝ => H * a ^ 2 * c * s
          + (kap * a ^ 2 * c - H * (c * (2 * a - c))) * s ^ 2 / 2
          - kap * (c * (2 * a - c)) * s ^ 3 / 3)
        ((H + kap * s) * ((a - c) ^ 2 * s - a ^ 2 * (s - c))) s := by
      intro s _
      have h := (((hasDerivAt_id' s).const_mul (H * a ^ 2 * c)).add
        (((hasDerivAt_pow 2 s).const_mul (kap * a ^ 2 * c - H * (c * (2 * a - c)))).div_const 2)).sub
        (((hasDerivAt_pow 3 s).const_mul (kap * (c * (2 * a - c)))).div_const 3)
      convert h using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hI4]
    ring
  have hkey : (a - c) ^ 2 * (∫ s in c..a, s * k s) - a ^ 2 * (∫ s in c..a, k s * (s - c))
      ≤ -(k c) * c ^ 2 * (a - c) ^ 2 / 2 - kap * c * (a + c) * (a - c) ^ 3 / 6 := by
    rw [← hlin]
    refine (intervalIntegral.integral_mono_on hca.le hI3 hI4 hpt).trans ?_
    rw [hpoly]
    nlinarith [mul_nonneg (sub_nonneg.mpr hHc) (mul_pos (mul_pos hc hc) (mul_pos hd hd)).le]
  have hcd : 0 < c * (a - c) ^ 2 := by positivity
  have hc0 : c ≠ 0 := hc.ne'
  have hd0 : a - c ≠ 0 := hd.ne'
  rw [hlam a haI]
  have e1 : (2 * (lam c + ∫ t in c..a, t * k t) + lam c) / (2 * c)
        - a ^ 2 * (∫ s in c..a, k s * (s - c)) / (c * (a - c) ^ 2)
      = 3 * lam c / (2 * c) + ((a - c) ^ 2 * (∫ s in c..a, s * k s)
        - a ^ 2 * (∫ s in c..a, k s * (s - c))) / (c * (a - c) ^ 2) := by
    field_simp
    ring
  have e2 : (3 * lam c / c - c * k c) / 2 - kap * (a ^ 2 - c ^ 2) / 6
      = 3 * lam c / (2 * c) + (-(k c) * c ^ 2 * (a - c) ^ 2 / 2
        - kap * c * (a + c) * (a - c) ^ 3 / 6) / (c * (a - c) ^ 2) := by
    field_simp
    ring
  rw [e1, e2]
  exact add_le_add_right (div_le_div_of_nonneg_right hkey hcd.le) _

/-- Corollary 3b, the explicit profile: with `k' ≥ 1.09` on `[1e-35, 1e-17]` and
`A(1e-35) = 3 lam(c)/c^2 - k(c) ≤ 1.542130`, we get `mu(1e-17, 1e-35) ≤ -1.0e-35`.
The two numerical bounds remain hypotheses here. -/
theorem cor3b_instance (k k' lam : ℝ → ℝ)
    (hderiv : ∀ s ∈ Icc (1e-35 : ℝ) 1e-17, HasDerivAt k (k' s) s)
    (hkap : ∀ s ∈ Icc (1e-35 : ℝ) 1e-17, (1.09 : ℝ) ≤ k' s)
    (hlam : ∀ s ∈ Icc (1e-35 : ℝ) 1e-17, lam s = lam 1e-35 + ∫ t in (1e-35 : ℝ)..s, t * k t)
    (hA : 3 * lam 1e-35 / (1e-35 : ℝ) ^ 2 - k 1e-35 ≤ 1.542130) :
    (2 * lam 1e-17 + lam 1e-35) / (2 * (1e-35 : ℝ))
        - (1e-17 : ℝ) ^ 2 * (∫ s in (1e-35 : ℝ)..1e-17, k s * (s - 1e-35))
          / ((1e-35 : ℝ) * ((1e-17 : ℝ) - 1e-35) ^ 2)
      ≤ -1.0e-35 := by
  have hc : (0 : ℝ) < 1e-35 := by norm_num
  have hchain := cor3b_chain (1e-17) (1e-35) 1.09 hc (by norm_num) k k' lam hderiv hkap hlam
  refine hchain.trans ?_
  have hB : 3 * lam 1e-35 / (1e-35 : ℝ) - 1e-35 * k 1e-35
      = 1e-35 * (3 * lam 1e-35 / (1e-35 : ℝ) ^ 2 - k 1e-35) := by
    field_simp
  have hB' : 3 * lam 1e-35 / (1e-35 : ℝ) - 1e-35 * k 1e-35 ≤ 1e-35 * 1.542130 := by
    rw [hB]
    exact mul_le_mul_of_nonneg_left hA hc.le
  have hnum : (1e-35 : ℝ) * 1.542130 / 2 - 1.09 * ((1e-17 : ℝ) ^ 2 - (1e-35 : ℝ) ^ 2) / 6
      ≤ -1.0e-35 := by norm_num
  linarith

end MaxminN3Verify
