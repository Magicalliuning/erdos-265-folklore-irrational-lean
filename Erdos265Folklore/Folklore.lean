module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.Complex.ExponentialBounds


@[expose] public section

open Filter BigOperators

namespace Erdos265

/-- A strictly increasing sequence of positive integers for which both reciprocal series
converge to rational numbers. Verbatim copy of `Erdos265.IsRationalPairSequence` from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/265.lean`). -/
def IsRationalPairSequence (a : ℕ → ℕ) : Prop :=
  StrictMono a ∧ 1 ≤ a 0 ∧
    (∃ q : ℚ, HasSum (fun n ↦ (1 : ℝ) / a n) (q : ℝ)) ∧
    (∃ q : ℚ, HasSum (fun n : {n : ℕ // a n ≠ 1} ↦
      (1 : ℝ) / ((a n : ℝ) - 1)) (q : ℝ))

private lemma pow_two_pow_le_of_rpow_le {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (n : ℕ)
    (h : c ≤ x ^ (1 / (2 ^ n : ℝ))) : c ^ (2 ^ n) ≤ x := by
  have h2 : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have h1 : c ^ (2 ^ n : ℝ) ≤ (x ^ (1 / (2 ^ n : ℝ))) ^ (2 ^ n : ℝ) :=
    Real.rpow_le_rpow hc h h2.le
  rw [← Real.rpow_mul hx, one_div_mul_cancel h2.ne', Real.rpow_one] at h1
  have hcast : ((2 ^ n : ℕ) : ℝ) = (2 ^ n : ℝ) := by push_cast; rfl
  rwa [← hcast, Real.rpow_natCast] at h1

private lemma add_le_mul_two_pow (A k : ℕ) (hA : 1 ≤ A) : A + k ≤ A * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
    have hAk : A ≤ A * 2 ^ k := Nat.le_mul_of_pos_right A hpow
    calc
      A + (k + 1) = (A + k) + 1 := by omega
      _ ≤ A * 2 ^ k + A := by omega
      _ ≤ A * 2 ^ k + A * 2 ^ k := by omega
      _ = A * 2 ^ (k + 1) := by ring

private lemma sum_inv_two_pow_succ (m : ℕ) :
    ∑ j ∈ Finset.range m, (1 : ℝ) / 2 ^ (j + 1) = 1 - 1 / 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    field_simp
    ring

private lemma sum_mul_inv_two_pow_succ (m : ℕ) :
    ∑ j ∈ Finset.range m, (j : ℝ) / 2 ^ (j + 1) = 1 - ((m : ℝ) + 1) / 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

private lemma telescope_bound (u : ℕ → ℝ) (A B : ℝ)
    (hstep : ∀ m : ℕ, u (m + 1) ≤ 2 * u m + A + (m : ℝ) * B) :
    ∀ m : ℕ,
      u m / 2 ^ m ≤ u 0 + A * (∑ j ∈ Finset.range m, (1 : ℝ) / 2 ^ (j + 1)) +
        B * (∑ j ∈ Finset.range m, (j : ℝ) / 2 ^ (j + 1)) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    have hdiv : u (m + 1) / 2 ^ (m + 1) ≤
        u m / 2 ^ m + A * (1 / 2 ^ (m + 1)) + B * ((m : ℝ) / 2 ^ (m + 1)) := by
      rw [div_le_iff₀ h2pos]
      have h1 := hstep m
      have hpow : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      calc
        u (m + 1) ≤ 2 * u m + A + (m : ℝ) * B := h1
        _ = (u m / 2 ^ m + A * (1 / 2 ^ (m + 1)) + B * ((m : ℝ) / 2 ^ (m + 1))) *
              2 ^ (m + 1) := by
          rw [hpow]
          field_simp [h2m]
    linarith

/-- A folklore result states that $\sum 1/a_n$ is irrational whenever
$a_n^{1/2^n}\to\infty$. -/
theorem erdos_265.variants.folklore_irrational (a : ℕ → ℕ) (ha : StrictMono a)
    (h₀ : 1 ≤ a 0)
    (hg : Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (2 ^ n : ℝ))) atTop atTop) :
    Irrational (∑' n, (1 : ℝ) / (a n : ℝ)) := by
  have ha_ge_one : ∀ n : ℕ, 1 ≤ a n := fun n ↦ le_trans h₀ (ha.monotone (Nat.zero_le n))
  have ha_pos : ∀ n : ℕ, (0 : ℝ) < (a n : ℝ) := fun n ↦ by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (ha_ge_one n))
  -- Eventually `a n ≥ 4 ^ (2 ^ n)`.
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ n ≥ N₀, (4 : ℝ) ^ (2 ^ n) ≤ (a n : ℝ) := by
    have hev := (tendsto_atTop.mp hg) 4
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N₀, hN⟩ := hev
    exact ⟨N₀, fun n hn ↦ pow_two_pow_le_of_rpow_le (by norm_num) (ha_pos n).le n (hN n hn)⟩
  -- The reciprocal series is summable.
  have hf_summable : Summable (fun n : ℕ ↦ (1 : ℝ) / (a n : ℝ)) := by
    rw [← summable_nat_add_iff N₀]
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) summable_geometric_two
    have hge : (4 : ℝ) ^ (2 ^ (k + N₀)) ≤ (a (k + N₀) : ℝ) := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
    have h2le : (2 : ℝ) ^ k ≤ (4 : ℝ) ^ (2 ^ (k + N₀)) := by
      have hk1 : k ≤ 2 ^ (k + N₀) := le_trans (Nat.lt_two_pow_self.le)
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right k N₀))
      calc
        (2 : ℝ) ^ k ≤ (4 : ℝ) ^ k := by gcongr; norm_num
        _ ≤ (4 : ℝ) ^ (2 ^ (k + N₀)) :=
          pow_le_pow_right₀ (by norm_num) hk1
    have hle : (2 : ℝ) ^ k ≤ (a (k + N₀) : ℝ) := le_trans h2le hge
    calc
      (1 : ℝ) / (a (k + N₀) : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ k :=
        one_div_le_one_div_of_le (by positivity) hle
      _ = ((1 : ℝ) / 2) ^ k := by rw [one_div_pow]
  -- Assume for contradiction that the sum is rational `r = p / q`.
  rintro ⟨r, hr⟩
  set q : ℕ := r.den with hq_def
  set p : ℤ := r.num with hp_def
  have hq_pos : 0 < q := r.den_pos
  have hq_ge_one : 1 ≤ q := hq_pos
  have hsum_eq : (q : ℝ) * (∑' n, (1 : ℝ) / (a n : ℝ)) = (p : ℝ) := by
    rw [← hr, Rat.cast_def, ← hq_def, ← hp_def]
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    field_simp [hq0]
  -- Define `P n = ∏_{k < n} a k` and `X n = 4 * q * P n`.
  let P : ℕ → ℕ := fun n ↦ ∏ k ∈ Finset.range n, a k
  let X : ℕ → ℝ := fun n ↦ 4 * (q : ℝ) * (P n : ℝ)
  have hP_ge_one : ∀ n : ℕ, 1 ≤ P n := fun n ↦
    Finset.one_le_prod fun k _ ↦ ha_ge_one k
  have hP_pos : ∀ n : ℕ, (0 : ℝ) < (P n : ℝ) := fun n ↦ by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hP_ge_one n))
  have hX_ge_four : ∀ n : ℕ, (4 : ℝ) ≤ X n := fun n ↦ by
    dsimp [X]
    have h1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge_one
    have h2 : (1 : ℝ) ≤ (P n : ℝ) := by exact_mod_cast hP_ge_one n
    nlinarith
  have hX_pos : ∀ n : ℕ, 0 < X n := fun n ↦ lt_of_lt_of_le (by norm_num) (hX_ge_four n)
  have hlogX_gt_one : ∀ n : ℕ, 1 < Real.log (X n) := fun n ↦ by
    rw [Real.lt_log_iff_exp_lt (hX_pos n)]
    linarith [Real.exp_one_lt_d9, hX_ge_four n]
  -- Integrality lower bound on the tail: `1 ≤ q * P n * ∑' k, 1 / a (k + n)`.
  have htail_lb : ∀ n : ℕ,
      (1 : ℝ) ≤ (q : ℝ) * (P n : ℝ) * (∑' k, (1 : ℝ) / (a (k + n) : ℝ)) := by
    intro n
    have hsplit : (∑ k ∈ Finset.range n, (1 : ℝ) / (a k : ℝ)) +
        (∑' k, (1 : ℝ) / (a (k + n) : ℝ)) = ∑' k, (1 : ℝ) / (a k : ℝ) :=
      hf_summable.sum_add_tsum_nat_add n
    have hpref_int : (P n : ℝ) * (∑ k ∈ Finset.range n, (1 : ℝ) / (a k : ℝ)) =
        ((∑ k ∈ Finset.range n, P n / a k : ℕ) : ℝ) := by
      rw [Finset.mul_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hdvd : a k ∣ P n := Finset.dvd_prod_of_mem a hk
      rw [mul_one_div, Nat.cast_div hdvd (ha_pos k).ne']
    set S_nat : ℕ := q * ∑ k ∈ Finset.range n, P n / a k
    set z : ℤ := p * (P n : ℤ) - (S_nat : ℤ)
    have hprod_eq : (q : ℝ) * (P n : ℝ) * (∑' k, (1 : ℝ) / (a (k + n) : ℝ)) = (z : ℝ) := by
      have h1 : (q : ℝ) * (P n : ℝ) * (∑ k ∈ Finset.range n, (1 : ℝ) / (a k : ℝ)) +
          (q : ℝ) * (P n : ℝ) * (∑' k, (1 : ℝ) / (a (k + n) : ℝ)) =
          (q : ℝ) * (P n : ℝ) * (∑' k, (1 : ℝ) / (a k : ℝ)) := by
        rw [← mul_add, hsplit]
      have h2 : (q : ℝ) * (P n : ℝ) * (∑' k, (1 : ℝ) / (a k : ℝ)) =
          ((p * (P n : ℤ) : ℤ) : ℝ) := by
        push_cast
        calc
          (q : ℝ) * (P n : ℝ) * (∑' k, (1 : ℝ) / (a k : ℝ))
              = (P n : ℝ) * ((q : ℝ) * (∑' k, (1 : ℝ) / (a k : ℝ))) := by ring
          _ = (P n : ℝ) * (p : ℝ) := by rw [hsum_eq]
          _ = (p : ℝ) * (P n : ℝ) := by ring
      have h3 : (q : ℝ) * (P n : ℝ) * (∑ k ∈ Finset.range n, (1 : ℝ) / (a k : ℝ)) =
          (S_nat : ℝ) := by
        simp only [S_nat, Nat.cast_mul, mul_assoc, hpref_int]
      have hz_cast : (z : ℝ) = ((p * (P n : ℤ) : ℤ) : ℝ) - (S_nat : ℝ) := by
        dsimp [z]
        push_cast
        rfl
      linarith
    have htail_pos : 0 < ∑' k, (1 : ℝ) / (a (k + n) : ℝ) := by
      have hs : Summable (fun k : ℕ ↦ (1 : ℝ) / (a (k + n) : ℝ)) :=
        (summable_nat_add_iff n).mpr hf_summable
      have h0 : (1 : ℝ) / (a (0 + n) : ℝ) ≤ ∑' k, (1 : ℝ) / (a (k + n) : ℝ) :=
        hs.le_tsum 0 fun k _ ↦ by positivity
      exact lt_of_lt_of_le (div_pos one_pos (ha_pos (0 + n))) h0
    have hz_pos_real : (0 : ℝ) < (z : ℝ) := by
      rw [← hprod_eq]
      exact mul_pos (mul_pos (by positivity) (hP_pos n)) htail_pos
    have hz_pos : (0 : ℤ) < z := by exact_mod_cast hz_pos_real
    have hz_ge_one : (1 : ℤ) ≤ z := hz_pos
    rw [hprod_eq]
    exact_mod_cast hz_ge_one
  -- Key recursion for `X`: for every `n ≥ N₀`, `X (n + 1) ≤ (X n) ^ 2 * (Real.log (X n) + 2)`.
  have hX_step : ∀ n ≥ N₀, X (n + 1) ≤ (X n) ^ 2 * (Real.log (X n) + 2) := by
    intro n hn
    set L : ℕ := Nat.ceil (Real.log (X n)) + 1 with hL_def
    have hL_le : (L : ℝ) ≤ Real.log (X n) + 2 := by
      have hc : (Nat.ceil (Real.log (X n)) : ℝ) < Real.log (X n) + 1 :=
        Nat.ceil_lt_add_one (lt_trans zero_lt_one (hlogX_gt_one n)).le
      rw [hL_def]
      push_cast
      linarith
    have hlog_le_L : Real.log (X n) ≤ (L : ℝ) := by
      have hc : Real.log (X n) ≤ (Nat.ceil (Real.log (X n)) : ℝ) := Nat.le_ceil _
      rw [hL_def]
      push_cast
      linarith
    have hs_n : Summable (fun k : ℕ ↦ (1 : ℝ) / (a (k + n) : ℝ)) :=
      (summable_nat_add_iff n).mpr hf_summable
    have hsplitL : (∑ k ∈ Finset.range L, (1 : ℝ) / (a (k + n) : ℝ)) +
        (∑' k, (1 : ℝ) / (a (k + L + n) : ℝ)) = ∑' k, (1 : ℝ) / (a (k + n) : ℝ) := by
      simpa [add_assoc] using hs_n.sum_add_tsum_nat_add L
    -- Bound the first `L` terms by `L / a n`.
    have hhead_le : ∑ k ∈ Finset.range L, (1 : ℝ) / (a (k + n) : ℝ) ≤ (L : ℝ) / (a n : ℝ) := by
      calc
        ∑ k ∈ Finset.range L, (1 : ℝ) / (a (k + n) : ℝ)
            ≤ ∑ _k ∈ Finset.range L, (1 : ℝ) / (a n : ℝ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact one_div_le_one_div_of_le (ha_pos n)
            (by exact_mod_cast ha.monotone (Nat.le_add_left n k))
        _ = (L : ℝ) / (a n : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    -- Bound the remaining tail by `(4 / 3) / 4 ^ (2 ^ (L + n))`.
    have hrem_le : ∑' k, (1 : ℝ) / (a (k + L + n) : ℝ) ≤
        (4 / 3 : ℝ) / (4 : ℝ) ^ (2 ^ (L + n)) := by
      have hs_rem : Summable (fun k : ℕ ↦ (1 : ℝ) / (a (k + L + n) : ℝ)) := by
        simpa [add_assoc] using (summable_nat_add_iff (L + n)).mpr hf_summable
      have hs_geom : Summable (fun k : ℕ ↦
          ((1 : ℝ) / (4 : ℝ) ^ (2 ^ (L + n))) * ((1 : ℝ) / 4) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hterm : ∀ k : ℕ, (1 : ℝ) / (a (k + L + n) : ℝ) ≤
          ((1 : ℝ) / (4 : ℝ) ^ (2 ^ (L + n))) * ((1 : ℝ) / 4) ^ k := by
        intro k
        have hge : (4 : ℝ) ^ (2 ^ (k + L + n)) ≤ (a (k + L + n) : ℝ) :=
          hN₀ (k + L + n) (by omega)
        have hexp : 2 ^ (L + n) + k ≤ 2 ^ (k + L + n) := by
          have h1 : 1 ≤ 2 ^ (L + n) := Nat.one_le_pow _ _ (by norm_num)
          calc
            2 ^ (L + n) + k ≤ 2 ^ (L + n) * 2 ^ k := add_le_mul_two_pow _ k h1
            _ = 2 ^ (L + n + k) := by rw [← pow_add]
            _ = 2 ^ (k + L + n) := by ring_nf
        have hpow_le : (4 : ℝ) ^ (2 ^ (L + n)) * (4 : ℝ) ^ k ≤ (4 : ℝ) ^ (2 ^ (k + L + n)) := by
          rw [← pow_add]
          exact pow_le_pow_right₀ (by norm_num) hexp
        have hden : (4 : ℝ) ^ (2 ^ (L + n)) * (4 : ℝ) ^ k ≤ (a (k + L + n) : ℝ) :=
          le_trans hpow_le hge
        calc
          (1 : ℝ) / (a (k + L + n) : ℝ)
              ≤ (1 : ℝ) / ((4 : ℝ) ^ (2 ^ (L + n)) * (4 : ℝ) ^ k) :=
            one_div_le_one_div_of_le (by positivity) hden
          _ = ((1 : ℝ) / (4 : ℝ) ^ (2 ^ (L + n))) * ((1 : ℝ) / 4) ^ k := by
            rw [one_div_pow]
            ring
      calc
        ∑' k, (1 : ℝ) / (a (k + L + n) : ℝ)
            ≤ ∑' k, ((1 : ℝ) / (4 : ℝ) ^ (2 ^ (L + n))) * ((1 : ℝ) / 4) ^ k :=
          hs_rem.tsum_le_tsum hterm hs_geom
        _ = ((1 : ℝ) / (4 : ℝ) ^ (2 ^ (L + n))) * (∑' k, ((1 : ℝ) / 4) ^ k) :=
          tsum_mul_left
        _ = ((1 : ℝ) / (4 : ℝ) ^ (2 ^ (L + n))) * (1 - (1 : ℝ) / 4)⁻¹ := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        _ = (4 / 3 : ℝ) / (4 : ℝ) ^ (2 ^ (L + n)) := by ring
    -- Compare `X n ≤ 4 ^ (2 ^ (L + n))`.
    have hX_le_4pow : X n ≤ (4 : ℝ) ^ (2 ^ (L + n)) := by
      have hL_le_2pow : (L : ℝ) ≤ (2 ^ (L + n) : ℕ) := by
        exact_mod_cast le_trans Nat.lt_two_pow_self.le
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right L n))
      have hlog_le : Real.log (X n) ≤ ((2 ^ (L + n) : ℕ) : ℝ) := le_trans hlog_le_L hL_le_2pow
      calc
        X n = Real.exp (Real.log (X n)) := (Real.exp_log (hX_pos n)).symm
        _ ≤ Real.exp (((2 ^ (L + n) : ℕ) : ℝ) * 1) := by
          rw [mul_one]
          exact Real.exp_le_exp.mpr hlog_le
        _ = (Real.exp 1) ^ (2 ^ (L + n)) := Real.exp_nat_mul 1 (2 ^ (L + n))
        _ ≤ (4 : ℝ) ^ (2 ^ (L + n)) := by
          gcongr
          linarith [Real.exp_one_lt_d9]
    have hrem_le2 : (q : ℝ) * (P n : ℝ) * (∑' k, (1 : ℝ) / (a (k + L + n) : ℝ)) ≤ 1 / 3 := by
      have h1 : (4 / 3 : ℝ) / (4 : ℝ) ^ (2 ^ (L + n)) ≤ (4 / 3 : ℝ) / X n :=
        div_le_div_of_nonneg_left (by norm_num) (hX_pos n) hX_le_4pow
      have h2 : ∑' k, (1 : ℝ) / (a (k + L + n) : ℝ) ≤ (4 / 3 : ℝ) / X n := le_trans hrem_le h1
      have hqP_pos : 0 < (q : ℝ) * (P n : ℝ) := mul_pos (by positivity) (hP_pos n)
      have h3 := mul_le_mul_of_nonneg_left h2 hqP_pos.le
      have hsimp : (q : ℝ) * (P n : ℝ) * ((4 / 3 : ℝ) / X n) = 1 / 3 := by
        dsimp [X]
        have hq0 : (q : ℝ) ≠ 0 := by positivity
        have hP0 : (P n : ℝ) ≠ 0 := (hP_pos n).ne'
        field_simp [hq0, hP0]
      linarith
    have h1_le : (1 : ℝ) ≤ (q : ℝ) * (P n : ℝ) * ((L : ℝ) / (a n : ℝ)) + 1 / 3 := by
      have hlb := htail_lb n
      rw [← hsplitL, mul_add] at hlb
      have hq_rpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
      have hhead_mul := mul_le_mul_of_nonneg_left hhead_le (mul_pos hq_rpos (hP_pos n)).le
      linarith
    have ha_le : (a n : ℝ) ≤ X n * (L : ℝ) := by
      have ha0 : (0 : ℝ) < (a n : ℝ) := ha_pos n
      have h23 : (2 / 3 : ℝ) ≤ (q : ℝ) * (P n : ℝ) * (L : ℝ) / (a n : ℝ) := by
        have : (q : ℝ) * (P n : ℝ) * ((L : ℝ) / (a n : ℝ)) =
            (q : ℝ) * (P n : ℝ) * (L : ℝ) / (a n : ℝ) := by ring
        linarith
      have hmul : (2 / 3 : ℝ) * (a n : ℝ) ≤ (q : ℝ) * (P n : ℝ) * (L : ℝ) :=
        (le_div_iff₀ ha0).mp h23
      dsimp [X]
      have hqPL_nonneg : 0 ≤ (q : ℝ) * (P n : ℝ) * (L : ℝ) := by positivity
      linarith
    have hX_succ : X (n + 1) = X n * (a n : ℝ) := by
      dsimp [X, P]
      rw [Finset.prod_range_succ, Nat.cast_mul]
      ring
    calc
      X (n + 1) = X n * (a n : ℝ) := hX_succ
      _ ≤ X n * (X n * (L : ℝ)) := mul_le_mul_of_nonneg_left ha_le (hX_pos n).le
      _ = (X n) ^ 2 * (L : ℝ) := by ring
      _ ≤ (X n) ^ 2 * (Real.log (X n) + 2) :=
        mul_le_mul_of_nonneg_left hL_le (by positivity)
  -- Convert the recursion to `u m := Real.log (X (N₀ + m))`.
  let u : ℕ → ℝ := fun m ↦ Real.log (X (N₀ + m))
  have hu_gt_one : ∀ m : ℕ, 1 < u m := fun m ↦ hlogX_gt_one (N₀ + m)
  have hu_step : ∀ m : ℕ, u (m + 1) ≤ 2 * u m + Real.log (u m + 2) := by
    intro m
    have hstep := hX_step (N₀ + m) (Nat.le_add_right N₀ m)
    have hpos1 : 0 < X (N₀ + m + 1) := hX_pos _
    have hpos2 : 0 < (X (N₀ + m)) ^ 2 := sq_pos_of_pos (hX_pos _)
    have hpos3 : 0 < u m + 2 := by linarith [hu_gt_one m]
    have hlog := Real.log_le_log hpos1 hstep
    rw [Real.log_mul hpos2.ne' hpos3.ne', Real.log_pow] at hlog
    simpa [u, add_assoc] using hlog
  -- Crude bound `u m ≤ u 0 * 4 ^ m`.
  have hu_crude : ∀ m : ℕ, u m ≤ u 0 * (4 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : Real.log (u m + 2) ≤ u m + 1 := by
        have hpos : 0 < u m + 2 := by linarith [hu_gt_one m]
        linarith [Real.log_le_sub_one_of_pos hpos]
      have h2 : u (m + 1) ≤ 4 * u m := by
        linarith [hu_step m, hu_gt_one m]
      calc
        u (m + 1) ≤ 4 * u m := h2
        _ ≤ 4 * (u 0 * (4 : ℝ) ^ m) := by linarith
        _ = u 0 * (4 : ℝ) ^ (m + 1) := by ring
  -- Sharper linear recursion `u (m + 1) ≤ 2 * u m + A + m * B`.
  set A : ℝ := Real.log (u 0 + 2)
  set B : ℝ := Real.log 4
  have hA_nonneg : 0 ≤ A := Real.log_nonneg (by linarith [hu_gt_one 0])
  have hB_nonneg : 0 ≤ B := Real.log_nonneg (by norm_num)
  have hu_lin : ∀ m : ℕ, u (m + 1) ≤ 2 * u m + A + (m : ℝ) * B := by
    intro m
    have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hbound : u m + 2 ≤ (u 0 + 2) * (4 : ℝ) ^ m := by
      have := hu_crude m
      nlinarith
    have hlog_le : Real.log (u m + 2) ≤ A + (m : ℝ) * B := by
      have hpos1 : 0 < u m + 2 := by linarith [hu_gt_one m]
      have hpos2 : 0 < u 0 + 2 := by linarith [hu_gt_one 0]
      have hpos3 : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
      calc
        Real.log (u m + 2) ≤ Real.log ((u 0 + 2) * (4 : ℝ) ^ m) :=
          Real.log_le_log hpos1 hbound
        _ = Real.log (u 0 + 2) + Real.log ((4 : ℝ) ^ m) :=
          Real.log_mul hpos2.ne' hpos3.ne'
        _ = A + (m : ℝ) * B := by rw [Real.log_pow]
    linarith [hu_step m]
  -- Telescope to get `u m ≤ K * 2 ^ m` for all `m`.
  set K : ℝ := u 0 + A + B
  have hu_exp : ∀ m : ℕ, u m ≤ K * (2 : ℝ) ^ m := by
    intro m
    have htel := telescope_bound u A B hu_lin m
    have hs1 : ∑ j ∈ Finset.range m, (1 : ℝ) / 2 ^ (j + 1) ≤ 1 := by
      rw [sum_inv_two_pow_succ]
      have : (0 : ℝ) < 1 / 2 ^ m := by positivity
      linarith
    have hs2 : ∑ j ∈ Finset.range m, (j : ℝ) / 2 ^ (j + 1) ≤ 1 := by
      rw [sum_mul_inv_two_pow_succ]
      have : (0 : ℝ) < ((m : ℝ) + 1) / 2 ^ m := by positivity
      linarith
    have hdiv : u m / (2 : ℝ) ^ m ≤ K := by
      dsimp [K]
      nlinarith
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mp hdiv
  -- Deduce `a (N₀ + m) ^ (1 / 2 ^ (N₀ + m)) ≤ exp (2 * K)` for all `m`, contradicting `hg`.
  have hK_nonneg : 0 ≤ K := by dsimp [K]; linarith [hu_gt_one 0]
  have hbound_rpow : ∀ n ≥ N₀, (a n : ℝ) ^ (1 / (2 ^ n : ℝ)) ≤ Real.exp (2 * K) := by
    intro n hn
    set m : ℕ := n - N₀ with hm_def
    have hn_eq : N₀ + m = n := Nat.add_sub_of_le hn
    have ha_le_P : a n ≤ P (n + 1) := by
      have hdvd : a n ∣ P (n + 1) := Finset.dvd_prod_of_mem a (Finset.mem_range.mpr (Nat.lt_succ_self n))
      exact Nat.le_of_dvd (lt_of_lt_of_le Nat.zero_lt_one (hP_ge_one (n + 1))) hdvd
    have ha_le_X : (a n : ℝ) ≤ X (N₀ + (m + 1)) := by
      rw [show N₀ + (m + 1) = n + 1 by omega]
      dsimp [X]
      have h1 : (a n : ℝ) ≤ (P (n + 1) : ℝ) := by exact_mod_cast ha_le_P
      have h2 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge_one
      have h3 : (0 : ℝ) ≤ (P (n + 1) : ℝ) := (hP_pos _).le
      nlinarith
    have hlog_a : Real.log (a n : ℝ) ≤ 2 * K * (2 ^ n : ℝ) := by
      calc
        Real.log (a n : ℝ) ≤ Real.log (X (N₀ + (m + 1))) := Real.log_le_log (ha_pos n) ha_le_X
        _ = u (m + 1) := rfl
        _ ≤ K * (2 : ℝ) ^ (m + 1) := hu_exp (m + 1)
        _ = 2 * K * (2 : ℝ) ^ m := by ring
        _ ≤ 2 * K * (2 : ℝ) ^ n := by
          have hmn : m ≤ n := by omega
          have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hmn
          nlinarith
    rw [Real.rpow_def_of_pos (ha_pos n)]
    apply Real.exp_le_exp.mpr
    have h2n : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    calc
      Real.log (a n : ℝ) * (1 / (2 ^ n : ℝ))
          = Real.log (a n : ℝ) / (2 ^ n : ℝ) := by ring
      _ ≤ (2 * K * (2 ^ n : ℝ)) / (2 ^ n : ℝ) := div_le_div_of_nonneg_right hlog_a h2n.le
      _ = 2 * K := mul_div_cancel_right₀ (2 * K) h2n.ne'
  have hev := (tendsto_atTop.mp hg) (Real.exp (2 * K) + 1)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₁, hN₁⟩ := hev
  let n := max N₀ N₁
  have h1 := hbound_rpow n (le_max_left N₀ N₁)
  have h2 := hN₁ n (le_max_right N₀ N₁)
  linarith

/-- Such a sequence cannot satisfy $a_n^{1/2^n}\to\infty$, by the folklore irrationality
criterion. -/
theorem erdos_265.variants.folklore_upper_bound (a : ℕ → ℕ)
    (hg : Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (2 ^ n : ℝ))) atTop atTop) :
    ¬ IsRationalPairSequence a := by
  rintro ⟨ha, h₀, ⟨q, hq⟩, -⟩
  exact erdos_265.variants.folklore_irrational a ha h₀ hg ⟨q, hq.tsum_eq.symm⟩

end Erdos265
