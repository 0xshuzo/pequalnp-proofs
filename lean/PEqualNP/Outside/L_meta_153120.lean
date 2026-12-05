import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153120

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.not, [8]⟩,
    ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.and, [10, 7]⟩, ⟨GateOp.and, [11, 9]⟩], 12⟩

theorem witness_fanInTwo : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_size : witness.size ≤ 7 := by
  decide +kernel

theorem witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) =
    (20480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_153120

theorem PEqualNP.Outside.L_meta_153120 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (20480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_153120.witness, PEqualNP.Outside.L_meta_153120.witness_fanInTwo,
    PEqualNP.Outside.L_meta_153120.witness_size, PEqualNP.Outside.L_meta_153120.witness_eval⟩
