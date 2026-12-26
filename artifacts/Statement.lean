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

/-- Theorem 3, core: a strictly increasing integrable `k` makes the limit weight integral negative.
(The weight `1 - 2s/a` integrates to zero on `(0, a)`.) -/
theorem thm3_core (a : ℝ) (ha : 0 < a) (k : ℝ → ℝ)
    (hmono : StrictMonoOn k (Ioc 0 a))
    (hint : IntervalIntegrable k volume 0 a) :
    ∫ s in (0 : ℝ)..a, k s * (1 - 2 * s / a) < 0 := by
  sorry

/-- Theorem 3, limit: with `lam(0+) = 0`, as `c → 0+` the band allocation `mu(a,c)` tends to
`∫_0^a k(s)(1 - 2s/a) ds`. -/
theorem thm3_limit (a : ℝ) (ha : 0 < a) (k lam : ℝ → ℝ)
    (hint : IntervalIntegrable k volume 0 a)
    (hlam : ∀ s ∈ Icc 0 a, lam s = ∫ t in (0 : ℝ)..s, t * k t) :
    Tendsto
      (fun c : ℝ => (2 * lam a + lam c) / (2 * c)
        - a ^ 2 * (∫ s in c..a, k s * (s - c)) / (c * (a - c) ^ 2))
      (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..a, k s * (1 - 2 * s / a))) := by
  sorry

/-- Theorem 3 as stated by the team: if `k = L/s` is strictly increasing on `(0, a]`, then
`mu(a,c) < 0` for every small enough `c > 0`. -/
theorem thm3_negative (a : ℝ) (ha : 0 < a) (k lam : ℝ → ℝ)
    (hmono : StrictMonoOn k (Ioc 0 a))
    (hint : IntervalIntegrable k volume 0 a)
    (hlam : ∀ s ∈ Icc 0 a, lam s = ∫ t in (0 : ℝ)..s, t * k t) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ),
      (2 * lam a + lam c) / (2 * c)
        - a ^ 2 * (∫ s in c..a, k s * (s - c)) / (c * (a - c) ^ 2) < 0 := by
  sorry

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
  sorry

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
  sorry

end MaxminN3Verify
