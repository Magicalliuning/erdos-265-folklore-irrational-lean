module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Erdős Problem 265: Folklore Doubly-Exponential Irrationality Criterion

This Challenge states verbatim both folklore variants from `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/265.lean`):

1. `Erdos265.erdos_265.variants.folklore_irrational`: if `a : ℕ → ℕ` is strictly increasing with
   `1 ≤ a 0` and `(a n)^(1 / 2^n) → ∞`, then `∑' n, 1 / (a n : ℝ)` is irrational.
2. `Erdos265.erdos_265.variants.folklore_upper_bound`: no rational-pair sequence `a` satisfies
   `(a n)^(1 / 2^n) → ∞`.

This is a 100% unconditional, pure-Mathlib result with no external hypotheses or dependencies.
-/

@[expose] public section

open Filter

namespace Erdos265

/-- A strictly increasing sequence of positive integers for which both reciprocal series
`∑ 1 / a_n` and `∑ 1 / (a_n - 1)` converge to rational numbers. Verbatim copy of
`Erdos265.IsRationalPairSequence` from `FormalConjectures/ErdosProblems/265.lean`. -/
def IsRationalPairSequence (a : ℕ → ℕ) : Prop :=
  StrictMono a ∧ 1 ≤ a 0 ∧
    (∃ q : ℚ, HasSum (fun n ↦ (1 : ℝ) / a n) (q : ℝ)) ∧
    (∃ q : ℚ, HasSum (fun n : {n : ℕ // a n ≠ 1} ↦
      (1 : ℝ) / ((a n : ℝ) - 1)) (q : ℝ))

/-- **Folklore irrationality criterion (Erdős Problem 265)**: if `a : ℕ → ℕ` is strictly
increasing with `1 ≤ a 0` and `a_n^(1/2^n) → ∞`, then `∑' n, 1 / a_n` is irrational. -/
theorem erdos_265.variants.folklore_irrational (a : ℕ → ℕ) (ha : StrictMono a)
    (h₀ : 1 ≤ a 0)
    (hg : Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (2 ^ n : ℝ))) atTop atTop) :
    Irrational (∑' n, (1 : ℝ) / (a n : ℝ)) := by
  sorry

/-- No rational-pair sequence can satisfy `a_n^(1/2^n) → ∞`. -/
theorem erdos_265.variants.folklore_upper_bound (a : ℕ → ℕ)
    (hg : Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (2 ^ n : ℝ))) atTop atTop) :
    ¬ IsRationalPairSequence a := by
  sorry

end Erdos265
