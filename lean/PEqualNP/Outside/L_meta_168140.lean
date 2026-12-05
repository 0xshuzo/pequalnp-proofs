import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168140

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [3]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [6, 8]⟩,
    ⟨GateOp.and, [7, 6]⟩, ⟨GateOp.and, [5, 7]⟩, ⟨GateOp.and, [10, 9]⟩, ⟨GateOp.or, [11, 12]⟩], 13⟩

theorem witness_fanInTwo : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_size : witness.size ≤ 8 := by
  decide +kernel

theorem witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) =
    (18422818331332968616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_168140

theorem PEqualNP.Outside.L_meta_168140 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818331332968616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  ⟨PEqualNP.Outside.L_meta_168140.witness, PEqualNP.Outside.L_meta_168140.witness_fanInTwo,
    PEqualNP.Outside.L_meta_168140.witness_size, PEqualNP.Outside.L_meta_168140.witness_eval⟩
