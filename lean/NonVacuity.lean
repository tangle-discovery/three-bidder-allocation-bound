import Mathlib

/-!
# The hypotheses of the five frozen theorems can be met

Supplement to `Proof.lean`, separate from the five-theorem verification. A theorem whose hypotheses contradict each
other is true for no reason. These two witnesses show that the hypothesis sets of the frozen statements
are satisfiable, so the five theorems are not vacuous.
-/

open MeasureTheory intervalIntegral Filter Topology Set

namespace MaxminN3VerifyWitness

/-- The hypotheses of `thm3_core`, `thm3_limit` and `thm3_negative` hold for `a = 1`, `k s = s`,
`lam s = s^3/3`. -/
theorem thm3_hypotheses_satisfiable :
    ∃ (a : ℝ) (k lam : ℝ → ℝ), 0 < a ∧ StrictMonoOn k (Ioc 0 a) ∧
      IntervalIntegrable k volume 0 a ∧
      (∀ s ∈ Icc 0 a, lam s = ∫ t in (0 : ℝ)..s, t * k t) := by
  refine ⟨1, fun s => s, fun s => s ^ 3 / 3, one_pos, ?_, ?_, ?_⟩
  · exact strictMono_id.strictMonoOn _
  · exact continuous_id.intervalIntegrable 0 1
  · intro s _
    have h : ∀ t : ℝ, t * t = t ^ 2 := fun t => (sq t).symm
    simp only [h, integral_pow]
    norm_num

/-- The hypotheses of `cor3b_instance` (hence of `cor3b_chain` at `c = 1e-35`, `a = 1e-17`,
`kap = 1.09`) hold for `k s = 1.09 s`, `k' = 1.09`, `lam s = ∫_c^s t k(t) dt`. -/
theorem cor3b_hypotheses_satisfiable :
    ∃ (k k' lam : ℝ → ℝ),
      (∀ s ∈ Icc (1e-35 : ℝ) 1e-17, HasDerivAt k (k' s) s) ∧
      (∀ s ∈ Icc (1e-35 : ℝ) 1e-17, (1.09 : ℝ) ≤ k' s) ∧
      (∀ s ∈ Icc (1e-35 : ℝ) 1e-17,
        lam s = lam 1e-35 + ∫ t in (1e-35 : ℝ)..s, t * k t) ∧
      3 * lam 1e-35 / (1e-35 : ℝ) ^ 2 - k 1e-35 ≤ 1.542130 := by
  refine ⟨fun s => 1.09 * s, fun _ => 1.09,
    fun s => ∫ t in (1e-35 : ℝ)..s, t * (1.09 * t), ?_, ?_, ?_, ?_⟩
  · intro s _
    simpa using (hasDerivAt_id s).const_mul (1.09 : ℝ)
  · intro s _
    exact le_rfl
  · intro s _
    simp only [intervalIntegral.integral_same, zero_add]
  · simp only [intervalIntegral.integral_same, mul_zero, zero_div, zero_sub]
    norm_num

end MaxminN3VerifyWitness

#print axioms MaxminN3VerifyWitness.thm3_hypotheses_satisfiable
#print axioms MaxminN3VerifyWitness.cor3b_hypotheses_satisfiable
