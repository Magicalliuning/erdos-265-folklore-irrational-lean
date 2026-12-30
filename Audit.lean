import Erdos265Folklore

open Filter

namespace Audit

/-- Exact verbatim check against `Erdos265.erdos_265.variants.folklore_irrational`
from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/265.lean`). -/
theorem erdos_265_folklore_irrational (a : ℕ → ℕ) (ha : StrictMono a)
    (h₀ : 1 ≤ a 0)
    (hg : Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (2 ^ n : ℝ))) atTop atTop) :
    Irrational (∑' n, (1 : ℝ) / (a n : ℝ)) :=
  Erdos265.erdos_265.variants.folklore_irrational a ha h₀ hg

/-- Exact verbatim check against `Erdos265.erdos_265.variants.folklore_upper_bound`
from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/265.lean`). -/
theorem erdos_265_folklore_upper_bound (a : ℕ → ℕ)
    (hg : Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (2 ^ n : ℝ))) atTop atTop) :
    ¬ Erdos265.IsRationalPairSequence a :=
  Erdos265.erdos_265.variants.folklore_upper_bound a hg

/-- info: 'Audit.erdos_265_folklore_irrational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Audit.erdos_265_folklore_irrational

/-- info: 'Audit.erdos_265_folklore_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Audit.erdos_265_folklore_upper_bound

end Audit
