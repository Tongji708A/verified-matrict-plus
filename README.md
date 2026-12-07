# Verified MatRiCT+ CRT-Packed Lattice RingCT in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-matrict-plus/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-matrict-plus/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *MatRiCT+: More Efficient Post-Quantum Private Blockchain Payments* by Muhammed F. Esgin, Raymond K. Zhao, Ron Steinfeld, Joseph K. Liu, and Dongxi Liu (IEEE S&P 2022, pp. 1281–1298 / [IACR ePrint 2021/545](https://eprint.iacr.org/2021/545)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **MatRiCT+** (25 machine-checked declarations across 4 modules, kernel trust level 0):

- **Single-Ring-Element CRT Range Packing (`CRTSlotBitPacking.lean`)**: Formalizes MatRiCT+'s breakthrough over MatRiCT: instead of committing to `64` separate ring elements per output, packing `64` bits into `64` CRT slots checks `b ∘ (1 - b) = 0` in **one** ring multiplication!
- **CRT Inner-Product Value Reconstruction (`AutomorphismTraceSum.lean`)**: Proves slot-wise dot product `∑_{j < r} 2^j · slot_j(b) = v` linking packed CRT bits directly to Pedersen value commitments.
- **Uniform/Small-Norm Rejection (`ChallengeNormContraction.lean`)**: Verifies `ℓ_∞` norm bounds eliminating MatRiCT's heavy floating-point bimodal Gaussian sampler.
- **Partially-Splitting CRT Soundness (`MatRiCTPlusExtractor.lean`)**: Proves why MatRiCT+ chooses `q` so `X^d + 1` splits into `64` irreducible degree-`d/64` factors (large CRT fields!) rather than `d` linear slots where challenge differences hit zero divisors with high probability!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Packing all `64` binary digits of an amount into the CRT slots of a **single** cyclotomic ring element `b ∈ R_q`! | `crtMul_apply`, `crt_packed_bit_check_iff_all_slots_binary`, `matrict_plus_single_elem_vs_64_elems`, `crtMul_comm_and_distrib`, `power_basis_cross_talk_vs_crt`, `crt_slots_one_one_pass`, `crt_slot_defect_sum_zero`, `commitment_counts`, `elements_saved` | [`CRTSlotBitPacking.lean`](VerifiedMatRiCTPlus/CRTSlotBitPacking.lean) |
| Reconstructing integer value `v = ∑_{j < 64} 2^j b_j` inside CRT slots via Galois trace/automorphism inner product | `sum_four`, `bit_slot_weight_bounds`, `crtValue_four_bit_range`, `crtValue_linear_add`, `galois_cyclic_automorphism_trace_sum`, `weighted_automorphism_inner_product`, `crtValue_zero_and_ones` | [`AutomorphismTraceSum.lean`](VerifiedMatRiCTPlus/AutomorphismTraceSum.lean) |
| MatRiCT+'s small-norm challenge space keeping `||c · s||_∞` tiny without bimodal Gaussian sampling! | `sparse_ternary_inner_bound`, `sparse_ternary_unit_secret`, `matrict_plus_uniform_rejection_safe`, `matrict_plus_concrete_margin`, `rejection_overflow_if_mask_too_small` | [`ChallengeNormContraction.lean`](VerifiedMatRiCTPlus/ChallengeNormContraction.lean) |
| Partial-slot zero-divisor forgery if `X^d + 1` fully splits vs. partially-splitting CRT soundness | `vanishing_crt_slot_bit_forgery_counterexample`, `all_slots_unit_extracts_all_bits`, `partially_split_field_size_advantage`, `two_challenge_sis_slotwise` | [`MatRiCTPlusExtractor.lean`](VerifiedMatRiCTPlus/MatRiCTPlusExtractor.lean) |

Total machine-checked declarations audited: **25** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Soundness Collapse Under Fully-Split Small-Modulus CRT Slots vs. Degree-`k` Irreducible Slots ([`MatRiCTPlusExtractor.lean`](VerifiedMatRiCTPlus/MatRiCTPlusExtractor.lean), [`CRTSlotBitPacking.lean`](VerifiedMatRiCTPlus/CRTSlotBitPacking.lean))**:
   - **Open Problem During Verification**: Packing `64` range bits into CRT slots requires `X^d + 1` to split into `≥ 64` factors mod `q`, yet one-shot extraction simultaneously requires non-zero challenge differences `Δc` to be **invertible in every slot**. If `Δc` vanishes in just 1 of the 64 slots (`slot_7(Δc) = 0`), a cheating prover can set `slot_7(b) = 2` (forging an out-of-range bit!) and annihilate that slot's error!
   - **Our Solution**: We formalize both this single-vanishing-slot bit-forgery witness and prove slot-wise bit extraction `b_j ∈ {0, 1}` whenever `slot_j(Δc)` is a unit across all 64 slots.
2. **Cross-Slot Independence of Hadamard `b ∘ (1 - b)` ([`CRTSlotBitPacking.lean`](VerifiedMatRiCTPlus/CRTSlotBitPacking.lean))**:
   - **Open Problem During Verification**: Polynomial multiplication mixes coefficients in power basis `1, X, …, X^{d-1}`, which would entangle distinct bits unless evaluated in CRT basis.
   - **Our Solution**: We prove exact componentwise `slot_j(a * b) = slot_j(a) * slot_j(b)` isomorphism.

## Scope

This repository mechanizes 64-slot CRT bit-packing, power-of-two slot value aggregation, uniform rejection bounds, and vanishing-slot soundness guards of MatRiCT+.

## Axiom Audit

[`VerifiedMatRiCTPlus/Audit/Axioms.lean`](VerifiedMatRiCTPlus/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedMatRiCTPlus/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_matrict_plus,
  author       = {Xu, Hao},
  title        = {{Verified MatRiCT+}: A {Lean~4} Formalization of {CRT}-Slot Range Packing, Single-Challenge Inner-Product Division, and Post-Quantum {RingCT}},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-matrict-plus}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *MatRiCT+: More Efficient Post-Quantum Private Blockchain Payments* by Muhammed F. Esgin, Raymond K. Zhao, Ron Steinfeld, Joseph K. Liu, and Dongxi Liu (IEEE S&P 2022, pp. 1281–1298 / [IACR ePrint 2021/545](https://eprint.iacr.org/2021/545)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
