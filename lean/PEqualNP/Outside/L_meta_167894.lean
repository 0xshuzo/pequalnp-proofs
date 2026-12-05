import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167894

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [2, 1]⟩, ⟨GateOp.and, [4, 0]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.and, [9, 10]⟩], 11⟩

theorem witness_fanInTwo : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_size : witness.size ≤ 7 := by
  decide +kernel

theorem witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) =
    (18446687779219488960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_167894

theorem PEqualNP.Outside.L_meta_167894 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687779219488960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_167894.witness, PEqualNP.Outside.L_meta_167894.witness_fanInTwo,
    PEqualNP.Outside.L_meta_167894.witness_size, PEqualNP.Outside.L_meta_167894.witness_eval⟩
