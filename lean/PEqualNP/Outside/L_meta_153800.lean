import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153800

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [2, 4]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [3, 4]⟩, ⟨GateOp.and, [7, 8]⟩,
    ⟨GateOp.or, [6, 9]⟩], 10⟩

theorem witness_fanInTwo : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_size : witness.size ≤ 5 := by
  decide +kernel

theorem witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) =
    (18370182884321394688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_153800

theorem PEqualNP.Outside.L_meta_153800 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18370182884321394688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_153800.witness, PEqualNP.Outside.L_meta_153800.witness_fanInTwo,
    PEqualNP.Outside.L_meta_153800.witness_size, PEqualNP.Outside.L_meta_153800.witness_eval⟩
