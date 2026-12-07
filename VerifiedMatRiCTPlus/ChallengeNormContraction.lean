import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
MatRiCT+ (Esgin, Zhao, Steinfeld, Liu, Liu, IEEE S&P 2022, ePrint 2021/545)
uses a weight-60 ternary challenge. Each secret coefficient is bounded by `B_s`,
so the inner product `⟨c, s⟩` contracts to at most `60 * B_s`. Masks are drawn
uniformly in `[-M, M]` with slack `ω = 60 * B_s`, and rejection stays inside
that box. No bimodal discrete Gaussian is required.
-/

namespace VerifiedMatRiCTPlus.ChallengeNormContraction

open Finset BigOperators

/-- A weight-`S.card` ternary challenge contracts against a `B_s`-bounded secret. -/
theorem sparse_ternary_inner_bound
    {d : ℕ} (B_s : ℤ) (hB : 0 ≤ B_s)
    (s : Fin d → ℤ) (hs : ∀ i : Fin d, |s i| ≤ B_s)
    (c : Fin d → ℤ) (S : Finset (Fin d))
    (hzero : ∀ i : Fin d, i ∉ S → c i = 0)
    (hone : ∀ i : Fin d, i ∈ S → |c i| ≤ 1) :
    |∑ i : Fin d, c i * s i| ≤ (S.card : ℤ) * B_s := by
  have hsum : ∑ i : Fin d, c i * s i = ∑ i ∈ S, c i * s i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro i _ hi
    rw [hzero i hi]
    ring
  rw [hsum]
  calc
    |∑ i ∈ S, c i * s i| ≤ ∑ i ∈ S, |c i * s i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ S, |c i| * |s i| := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.natAbs_mul]
      norm_cast
    _ ≤ ∑ i ∈ S, B_s := by
      refine Finset.sum_le_sum ?_
      intro i hi
      have hc : |c i| ≤ (1 : ℤ) := hone i hi
      have hs' : |s i| ≤ B_s := hs i
      have hmul : |s i| * |c i| ≤ B_s * 1 :=
        mul_le_mul hs' hc (abs_nonneg (c i)) hB
      have hcomm : |c i| * |s i| = |s i| * |c i| := mul_comm _ _
      have honeB : B_s * 1 = B_s := mul_one B_s
      linarith
    _ = (S.card : ℤ) * B_s := by
      rw [Finset.sum_const, nsmul_eq_mul]

/-- Unit secrets (`B_s = 1`) contract exactly to the Hamming weight of `c`. -/
theorem sparse_ternary_unit_secret
    {d : ℕ} (s : Fin d → ℤ) (hs : ∀ i : Fin d, |s i| ≤ 1)
    (c : Fin d → ℤ) (S : Finset (Fin d))
    (hzero : ∀ i : Fin d, i ∉ S → c i = 0)
    (hone : ∀ i : Fin d, i ∈ S → |c i| ≤ 1) :
    |∑ i : Fin d, c i * s i| ≤ (S.card : ℤ) := by
  have h :=
    sparse_ternary_inner_bound (1 : ℤ) (by decide) s hs c S hzero hone
  simpa using h

/-- If the mask sits `ω` inside `[-M, M]` and `|sc| ≤ ω`, then `z - sc` stays in the box. -/
theorem matrict_plus_uniform_rejection_safe
    {M ω z sc : ℤ} (hz : |z| ≤ M - ω) (hsc : |sc| ≤ ω) :
    -M ≤ z - sc ∧ z - sc ≤ M := by
  rw [abs_le] at hz hsc
  constructor <;> linarith

/-- MatRiCT+ parameters: weight `ω = 60`, mask `M = 65536`.
The safe window has `130953` integers and the full box has `131073`,
so one uniform draw is accepted more than `99.9%` of the time. -/
theorem matrict_plus_concrete_margin :
    let ω : ℤ := 60
    let M : ℤ := 65536
    M - ω = 65476 ∧
      2 * (M - ω) + 1 = 130953 ∧
      2 * M + 1 = 131073 ∧
      130953 * 1000 > 131073 * 999 := by
  decide

/-- A mask only one past the slack, subtracted from a challenge of `-60`, leaves the box. -/
theorem rejection_overflow_if_mask_too_small :
    let M : ℤ := 65536
    let ω : ℤ := 60
    let z : ℤ := M - ω + 1
    let sc : ℤ := -60
    z = 65477 ∧ z - sc = 65537 ∧ (65537 : ℤ) > M := by
  decide

end VerifiedMatRiCTPlus.ChallengeNormContraction
