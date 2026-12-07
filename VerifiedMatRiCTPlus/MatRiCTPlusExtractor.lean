import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
MatRiCT+ extracts binary openings from three challenges. A vanished CRT slot lets
an out-of-range digit pass the masked check; degree-4 slots replace modulus `q` by `q ^ 4`.
-/

namespace VerifiedMatRiCTPlus.MatRiCTPlusExtractor

variable {R : Type} [CommRing R]

/-- In `ℤ × ℤ`, `Δc = (1, 0)` is nonzero yet zero in slot 1, so the non-bit `5`
in `(1, 5)` satisfies the masked extraction equation `(1, 0) * (0, -20) = 0`. -/
theorem vanishing_crt_slot_bit_forgery_counterexample :
    let Δc : ℤ × ℤ := (1, 0)
    let b_bad : ℤ × ℤ := (1, 5)
    Δc ≠ (0, 0) ∧ ((5 : ℤ) ≠ 0 ∧ (5 : ℤ) ≠ 1) ∧
      b_bad * (1 - b_bad) = (0, -20) ∧ b_bad * (1 - b_bad) ≠ (0, 0) ∧
      (Δc ^ 2) * (b_bad * (1 - b_bad)) = (0, 0) ∧
      Δc * ((0, -20) : ℤ × ℤ) = (0, 0) := by
  dsimp
  refine ⟨?_, ⟨by decide, by decide⟩, ?_, by decide, ?_, ?_⟩
  · decide
  · apply Prod.ext <;> norm_num
  · apply Prod.ext <;> norm_num
  · apply Prod.ext <;> norm_num

/-- Three challenges with slotwise unit gaps force every CRT digit to be a bit. -/
theorem all_slots_unit_extracts_all_bits
    (r : ℕ) (b x0 x1 x2 e1 e0 u10 u20 u21 : Fin r → R)
    (h0 : ∀ j, x0 j ^ 2 * (b j * (1 - b j)) + x0 j * e1 j + e0 j = 0)
    (h1 : ∀ j, x1 j ^ 2 * (b j * (1 - b j)) + x1 j * e1 j + e0 j = 0)
    (h2 : ∀ j, x2 j ^ 2 * (b j * (1 - b j)) + x2 j * e1 j + e0 j = 0)
    (hu10 : ∀ j, (x1 j - x0 j) * u10 j = 1)
    (hu20 : ∀ j, (x2 j - x0 j) * u20 j = 1)
    (hu21 : ∀ j, (x2 j - x1 j) * u21 j = 1) :
    ∀ j : Fin r, b j * (1 - b j) = 0 := by
  intro j
  let δ : R := b j * (1 - b j)
  have eq0 : x0 j ^ 2 * δ + x0 j * e1 j + e0 j = 0 := h0 j
  have eq1 : x1 j ^ 2 * δ + x1 j * e1 j + e0 j = 0 := h1 j
  have eq2 : x2 j ^ 2 * δ + x2 j * e1 j + e0 j = 0 := h2 j
  have diff10 : (x1 j - x0 j) * ((x0 j + x1 j) * δ + e1 j) = 0 := by
    have h :
        (x1 j ^ 2 * δ + x1 j * e1 j + e0 j) -
          (x0 j ^ 2 * δ + x0 j * e1 j + e0 j) = 0 := by
      rw [eq1, eq0]; ring
    convert h using 1
    ring
  have diff20 : (x2 j - x0 j) * ((x0 j + x2 j) * δ + e1 j) = 0 := by
    have h :
        (x2 j ^ 2 * δ + x2 j * e1 j + e0 j) -
          (x0 j ^ 2 * δ + x0 j * e1 j + e0 j) = 0 := by
      rw [eq2, eq0]; ring
    convert h using 1
    ring
  have kill10 : (x0 j + x1 j) * δ + e1 j = 0 := by
    have h : ((x1 j - x0 j) * u10 j) * ((x0 j + x1 j) * δ + e1 j) = 0 := by
      calc
        ((x1 j - x0 j) * u10 j) * ((x0 j + x1 j) * δ + e1 j)
            = u10 j * ((x1 j - x0 j) * ((x0 j + x1 j) * δ + e1 j)) := by ring
        _ = 0 := by rw [diff10]; ring
    simpa [hu10 j, one_mul] using h
  have kill20 : (x0 j + x2 j) * δ + e1 j = 0 := by
    have h : ((x2 j - x0 j) * u20 j) * ((x0 j + x2 j) * δ + e1 j) = 0 := by
      calc
        ((x2 j - x0 j) * u20 j) * ((x0 j + x2 j) * δ + e1 j)
            = u20 j * ((x2 j - x0 j) * ((x0 j + x2 j) * δ + e1 j)) := by ring
        _ = 0 := by rw [diff20]; ring
    simpa [hu20 j, one_mul] using h
  have gap : (x2 j - x1 j) * δ = 0 := by
    have same : (x0 j + x1 j) * δ = (x0 j + x2 j) * δ := by
      rw [eq_neg_of_add_eq_zero_left kill10, eq_neg_of_add_eq_zero_left kill20]
    have sub0 : (x0 j + x1 j) * δ - (x0 j + x2 j) * δ = 0 := by rw [same]; ring
    have rearr : (x2 j - x1 j) * δ =
        -((x0 j + x1 j) * δ - (x0 j + x2 j) * δ) := by ring
    rw [rearr, sub0, neg_zero]
  have closed : ((x2 j - x1 j) * u21 j) * δ = 0 := by
    calc
      ((x2 j - x1 j) * u21 j) * δ = u21 j * ((x2 j - x1 j) * δ) := by ring
      _ = 0 := by rw [gap]; ring
  simpa [hu21 j, one_mul, δ] using closed

/-- `d = 256` as `64` degree-`4` slots: `2 ^ 128 = (2 ^ 32) ^ 4 ≫ 2 ^ 32`, and
`64 * q < 256 * q ^ 4` is the cleared form of `64 / q ^ 4 < 256 / q`. -/
theorem partially_split_field_size_advantage :
    256 = 64 * 4 ∧ 32 * 4 = 128 ∧
      (2 : ℤ) ^ 128 > (2 : ℤ) ^ 32 ∧
      (2 : ℤ) ^ 128 = ((2 : ℤ) ^ 32) ^ 4 ∧
      (64 : ℤ) * (2 : ℤ) ^ 32 < (256 : ℤ) * (2 : ℤ) ^ 128 := by
  refine ⟨by decide, by decide, by norm_num, by norm_num, by norm_num⟩

/-- Subtracting two SIS transcripts with the same image cancels `u`. -/
theorem two_challenge_sis_slotwise (A z1 z2 c1 c2 t u : R)
    (h1 : A * z1 - c1 * t = u) (h2 : A * z2 - c2 * t = u) :
    A * (z1 - z2) = (c1 - c2) * t := by
  have diff0 : A * (z1 - z2) - (c1 - c2) * t = 0 := by
    calc
      A * (z1 - z2) - (c1 - c2) * t = (A * z1 - c1 * t) - (A * z2 - c2 * t) := by ring
      _ = u - u := by rw [h1, h2]
      _ = 0 := by ring
  exact sub_eq_zero.mp diff0

end VerifiedMatRiCTPlus.MatRiCTPlusExtractor

