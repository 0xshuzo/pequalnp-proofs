import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152538

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.not, [2, 2]⟩, ⟨GateOp.or, [6, 1]⟩,
    ⟨GateOp.and, [7, 5]⟩, ⟨GateOp.or, [0, 8]⟩,
    ⟨GateOp.not, [9, 9]⟩], 10⟩

theorem ok0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

theorem ev0 : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    C0.eval [b0, b1, b2, b3, b4, b5] =
      (1157442766571394389 : ℕ).testBit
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

end PEqualNP.Outside.L_meta_152538

theorem PEqualNP.Outside.L_meta_152538 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1157442766571394389 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_152538.C0, PEqualNP.Outside.L_meta_152538.ok0, by decide, fun x => by
    rw [PEqualNP.Outside.L_meta_152538.ofFn6]
    show PEqualNP.Outside.L_meta_152538.C0.eval [x 0, x 1, x 2, x 3, x 4, x 5] =
      (1157442766571394389 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
    rw [PEqualNP.Outside.L_meta_152538.idx6]
    exact PEqualNP.Outside.L_meta_152538.ev0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)⟩
