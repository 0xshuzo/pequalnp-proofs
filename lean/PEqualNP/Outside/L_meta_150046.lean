import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150046

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.not, [0, 0]⟩, ⟨GateOp.not, [6, 6]⟩,
    ⟨GateOp.not, [7, 7]⟩, ⟨GateOp.and, [8, 5]⟩,
    ⟨GateOp.not, [1, 1]⟩, ⟨GateOp.or, [4, 10]⟩,
    ⟨GateOp.and, [9, 5]⟩, ⟨GateOp.or, [12, 11]⟩], 13⟩

theorem ok0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem ev0 : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    C0.eval [b0, b1, b2, b3, b4, b5] =
      (18446593956012569395 : ℕ).testBit
        ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)) := by
  decide +kernel

theorem ofFn6 (x : Fin 6 → Bool) : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5] := by
  simp [List.ofFn_succ]

theorem idx6 (x : Fin 6 → Bool) :
    tableIndex x = (if x 0 then 1 else 0) +
          (if x 1 then 2 else 0) +
          (if x 2 then 4 else 0) +
          (if x 3 then 8 else 0) +
          (if x 4 then 16 else 0) +
          (if x 5 then 32 else 0) := by
  unfold tableIndex
  rw [Fin.sum_univ_six]
  simp

end PEqualNP.Outside.L_meta_150046

theorem PEqualNP.Outside.L_meta_150046 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446593956012569395 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_150046.C0, PEqualNP.Outside.L_meta_150046.ok0, by decide, fun x => by
    rw [PEqualNP.Outside.L_meta_150046.ofFn6]
    show PEqualNP.Outside.L_meta_150046.C0.eval [x 0, x 1, x 2, x 3, x 4, x 5] =
      (18446593956012569395 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
    rw [PEqualNP.Outside.L_meta_150046.idx6]
    exact PEqualNP.Outside.L_meta_150046.ev0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)⟩
