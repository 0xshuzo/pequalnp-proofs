import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139751

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [4, 0]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [8, 5]⟩], 9⟩

theorem witness_fanInTwo : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

theorem witness_size : witness.size ≤ 4 := by
  decide +kernel

theorem witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) =
    (18446744073692708092 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_139751

theorem PEqualNP.Outside.L_meta_139751 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073692708092 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) :=
  ⟨PEqualNP.Outside.L_meta_139751.witness, PEqualNP.Outside.L_meta_139751.witness_fanInTwo,
    PEqualNP.Outside.L_meta_139751.witness_size, PEqualNP.Outside.L_meta_139751.witness_eval⟩
