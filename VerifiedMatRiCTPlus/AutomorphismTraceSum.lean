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
MatRiCT+ (Esgin, Zhao, Steinfeld, Liu, Liu, IEEE S&P 2022, ePrint 2021/545)
reconstructs an integer from binary CRT slots by a weighted trace. The Galois
group of the cyclotomic slot ring acts by cyclic shifts. Summing those
conjugates copies one scalar inner product into every slot at once, so the
verifier reads `crtValue` from any coordinate.
-/

namespace VerifiedMatRiCTPlus.AutomorphismTraceSum

open Finset BigOperators

/-- Place-value reconstruction of an `r`-slot bit vector. -/
def crtValue (r : ℕ) (b : Fin r → ℤ) : ℤ :=
  ∑ j : Fin r, (2 ^ j.val) * b j

/-- Expand a sum over the four CRT slots into an explicit addition. -/
theorem sum_four (f : Fin 4 → ℤ) :
    (∑ j : Fin 4, f j) = f 0 + f 1 + f 2 + f 3 := by
  have h : (univ : Finset (Fin 4)) = ({0, 1, 2, 3} : Finset (Fin 4)) := by decide
  rw [h, sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))),
    sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
    sum_singleton]
  abel

/-- A bit slot contributes a weight between `0` and `2^j`. -/
theorem bit_slot_weight_bounds (b : Fin 4 → ℤ) (hb : ∀ j : Fin 4, b j = 0 ∨ b j = 1)
    (j : Fin 4) :
    0 ≤ (2 ^ j.val : ℤ) * b j ∧ (2 ^ j.val : ℤ) * b j ≤ (2 ^ j.val : ℤ) := by
  rcases hb j with h | h
  · simp [h]
  · constructor
    · simp [h, mul_one]
    · simp [h, mul_one]

/-- Four binary CRT slots reconstruct an integer in `0, …, 15`. -/
theorem crtValue_four_bit_range (b : Fin 4 → ℤ) (hb : ∀ j : Fin 4, b j = 0 ∨ b j = 1) :
    0 ≤ crtValue 4 b ∧ crtValue 4 b ≤ 15 := by
  have hslot := bit_slot_weight_bounds b hb
  constructor
  · unfold crtValue
    exact sum_nonneg fun j _ => (hslot j).1
  · unfold crtValue
    have hle : (∑ j : Fin 4, (2 ^ j.val : ℤ) * b j) ≤ ∑ j : Fin 4, (2 ^ j.val : ℤ) :=
      sum_le_sum fun j _ => (hslot j).2
    have hpow : (∑ j : Fin 4, (2 ^ j.val : ℤ)) = 15 := by
      rw [sum_four]
      norm_num
    linarith

/-- Place-value is linear in the slot vector. -/
theorem crtValue_linear_add (r : ℕ) (b1 b2 : Fin r → ℤ) :
    crtValue r (fun j => b1 j + b2 j) = crtValue r b1 + crtValue r b2 := by
  unfold crtValue
  simp [mul_add, sum_add_distrib]

/-- Cyclic shift of a 4-slot vector: the Galois action on CRT coordinates. -/
def rot {R : Type} (v : Fin 4 → R) (k : Fin 4) (j : Fin 4) : R :=
  v ⟨(j.val + k.val) % 4, by omega⟩

/-- Summing the four cyclic conjugates yields the same scalar at every slot. -/
theorem galois_cyclic_automorphism_trace_sum {R : Type} [CommRing R]
    (v : Fin 4 → R) (j : Fin 4) :
    rot v 0 j + rot v 1 j + rot v 2 j + rot v 3 j = v 0 + v 1 + v 2 + v 3 := by
  rcases j with ⟨j, hj⟩
  have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj4 with rfl | rfl | rfl | rfl
  · simp [rot]
  · simp [rot]; ring
  · simp [rot]; ring
  · simp [rot]; ring

/-- The trace of the weighted slots is `crtValue 4 b` at slot `0` and at every slot. -/
theorem weighted_automorphism_inner_product (b : Fin 4 → ℤ) (j : Fin 4) :
    rot (fun i => (2 ^ i.val) * b i) 0 j +
        rot (fun i => (2 ^ i.val) * b i) 1 j +
        rot (fun i => (2 ^ i.val) * b i) 2 j +
        rot (fun i => (2 ^ i.val) * b i) 3 j =
      crtValue 4 b := by
  have htrace :=
    galois_cyclic_automorphism_trace_sum (fun i : Fin 4 => (2 ^ i.val) * b i) j
  have hexpand :
      (fun i : Fin 4 => (2 ^ i.val) * b i) 0 +
          (fun i : Fin 4 => (2 ^ i.val) * b i) 1 +
          (fun i : Fin 4 => (2 ^ i.val) * b i) 2 +
          (fun i : Fin 4 => (2 ^ i.val) * b i) 3 =
        crtValue 4 b := by
    unfold crtValue
    rw [sum_four]
  exact htrace.trans hexpand

/-- The zero slot vector reconstructs to zero, and the all-ones vector to `15`. -/
theorem crtValue_zero_and_ones :
    crtValue 4 (fun _ : Fin 4 => (0 : ℤ)) = 0 ∧
      crtValue 4 (fun _ : Fin 4 => (1 : ℤ)) = 15 := by
  constructor
  · unfold crtValue
    simp
  · unfold crtValue
    rw [sum_four]; norm_num

end VerifiedMatRiCTPlus.AutomorphismTraceSum
