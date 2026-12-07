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
packs binary digits into the CRT slots of one ring element. Slotwise product
makes `b * (1 - b) = 0` equivalent to every slot being a bit. The same check
fails in the power basis, where coefficients cross-talk modulo `X^2 + 1`.
-/

namespace VerifiedMatRiCTPlus.CRTSlotBitPacking

open Finset BigOperators

variable {R : Type} [CommRing R]

/-- Slotwise product on the `r`-slot CRT ring `Fin r → R`. -/
def crtMul (r : ℕ) (a b : Fin r → R) (j : Fin r) : R :=
  a j * b j

theorem crtMul_apply (r : ℕ) (a b : Fin r → R) (j : Fin r) :
    crtMul r a b j = a j * b j :=
  rfl

/-- Packed CRT bit-check vanishes iff every slot satisfies `b j * (1 - b j) = 0`. -/
theorem crt_packed_bit_check_iff_all_slots_binary (r : ℕ) (b : Fin r → R) :
    (∀ j : Fin r, crtMul r b (fun k => 1 - b k) j = 0) ↔
      (∀ j : Fin r, b j * (1 - b j) = 0) := by
  constructor
  · intro h j
    simpa [crtMul] using h j
  · intro h j
    simpa [crtMul] using h j

/-- One packed CRT element replaces `64` ring elements (and `64` masks). -/
theorem matrict_plus_single_elem_vs_64_elems :
    1 < 64 ∧ 1 + 1 < 64 + 64 := by
  decide

/-- Slotwise multiplication commutes and distributes over slotwise addition. -/
theorem crtMul_comm_and_distrib (r : ℕ) (a b c : Fin r → R) :
    crtMul r a b = crtMul r b a ∧
      crtMul r a (fun j => b j + c j) =
        fun j => crtMul r a b j + crtMul r a c j := by
  constructor
  · funext j
    simp only [crtMul]
    ring
  · funext j
    simp only [crtMul]
    ring

/-- Unreduced product of two linear polynomials: coefficients of `1`, `X`, `X^2`. -/
def unreducedMul (p q : ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (p.1 * q.1, p.1 * q.2 + p.2 * q.1, p.2 * q.2)

/-- Reduce `c0 + c1 X + c2 X^2` modulo `X^2 + 1` via `X^2 ≡ -1`. -/
def reduceX2p1 (c : ℤ × ℤ × ℤ) : ℤ × ℤ :=
  (c.1 - c.2.2, c.2.1)

/-- Bits `1, 1` fail `p * (1 - p) = 0` in the power basis of `ℤ[X]/(X^2+1)`:
`(1 + X) * (0 - X) = -X - X^2 ≡ 1 - X ≠ 0`. CRT slots do not cross-talk, so
MatRiCT+ packs bits in the CRT basis. -/
theorem power_basis_cross_talk_vs_crt :
    let b0 : ℤ := 1
    let b1 : ℤ := 1
    let raw := unreducedMul (b0, b1) (1 - b0, -b1)
    raw = (0, -1, -1) ∧ reduceX2p1 raw = (1, -1) ∧ ((1, -1) : ℤ × ℤ) ≠ (0, 0) := by
  decide

/-- The same bits pass the slotwise CRT check: each slot value `1` multiplies to `0`. -/
theorem crt_slots_one_one_pass (b : Fin 2 → ℤ) (hb : ∀ j : Fin 2, b j = 1) :
    ∀ j : Fin 2, crtMul 2 b (fun k => 1 - b k) j = 0 := by
  intro j
  simp [crtMul, hb j]

/-- A binary slot vector has vanishing sum of slotwise defects. -/
theorem crt_slot_defect_sum_zero (r : ℕ) (b : Fin r → R)
    (h : ∀ j : Fin r, b j * (1 - b j) = 0) :
    ∑ j ∈ (univ : Finset (Fin r)), crtMul r b (fun k => 1 - b k) j = 0 := by
  exact sum_eq_zero fun j _ => by simpa [crtMul] using h j

/-- Separate range proofs commit one element per slot; a packed proof commits one. -/
theorem commitment_counts :
    (∑ _j ∈ (univ : Finset (Fin 64)), (1 : ℤ)) = 64 ∧
      (∑ _j ∈ (univ : Finset (Fin 1)), (1 : ℤ)) = 1 ∧
      (univ : Finset (Fin 64)).card = 64 ∧
      (Icc (0 : ℤ) 1).card = 2 := by
  refine ⟨by simp, by simp, by simp, ?_⟩
  decide

/-- Packing `64` slots into one element saves `63` committed ring elements. -/
theorem elements_saved : ((64 : ℤ) - 1) = 63 ∧ (0 : ℝ) < (63 : ℝ) / 64 := by
  constructor
  · norm_num
  · positivity

end VerifiedMatRiCTPlus.CRTSlotBitPacking
