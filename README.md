# Erdős Problem 265 (Folklore Doubly-Exponential Irrationality Criterion)

**100% Pure-Mathlib, Zero-Hypothesis** Lean 4 (`v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`) formalization of the two folklore irrationality theorems in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/265.lean):

1. **`Erdos265.erdos_265.variants.folklore_irrational`**: If $1 \le a_0 < a_1 < \cdots$ is a strictly increasing sequence of positive integers with $a_n^{1/2^n} \to \infty$, then $\sum_{n=0}^\infty \frac{1}{a_n}$ is irrational.
2. **`Erdos265.erdos_265.variants.folklore_upper_bound`**: No rational pair sequence (`Erdos265.IsRationalPairSequence`) can satisfy $a_n^{1/2^n} \to \infty$.

## Unconditional & Standalone

- **Zero external assumptions, zero custom axioms, zero `sorry`, zero `admit`, zero `native_decide`.**
- Depends **strictly on Mathlib** and proves both exact verbatim statements from `FormalConjectures/ErdosProblems/265.lean`.

## Proof Outline

Assuming for contradiction that $\sum_{n=0}^\infty 1/a_n = p/q \in \mathbb{Q}$ ($q > 0$), pick $N_0$ such that $a_n \ge 4^{2^n}$ for all $n \ge N_0$. For each $n \ge N_0$, set $P_n = \prod_{k < n} a_k$, $X_n = 4 q P_n \ge 4$, and $L = \lceil \log X_n \rceil + 1$. Clearing denominators on the finite prefix gives the integrality lower bound $1 \le q P_n \sum_{k \ge 0} 1/a_{k+n}$. Splitting the tail at $L$ bounds the first $L$ terms by $L / a_n$ and the remainder by $(4/3)/4^{2^{L+n}} \le (1/3)/(q P_n)$, yielding $a_n \le X_n L$ and hence $X_{n+1} = X_n a_n \le X_n^2 (\log X_n + 2)$. Setting $u_m = \log X_{N_0 + m}$ gives $u_{m+1} \le 2 u_m + \log(u_m + 2)$, from which $u_m \le u_0 4^m$ and then $u_{m+1} \le 2 u_m + A + m B$. Telescoping $u_m / 2^m$ with exact finite geometric identities gives $u_m \le K 2^m$ for all $m$, forcing $a_n^{1/2^n} \le e^{2K}$ eventually and contradicting $a_n^{1/2^n} \to \infty$. `folklore_upper_bound` follows immediately.

## Verification

Run `./replay.sh` (or `lake build Erdos265Folklore Audit && lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Audit.lean`). Both theorems pass `#guard_msgs in #print axioms` with strictly `[propext, Classical.choice, Quot.sound]`.
