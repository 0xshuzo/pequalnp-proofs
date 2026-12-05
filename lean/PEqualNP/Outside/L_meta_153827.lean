import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153827

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 1]⟩, ⟨GateOp.and, [5, 3]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [4, 4]⟩,
    ⟨GateOp.and, [9, 8]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [7, 11]⟩], 12⟩

theorem witness_fanInTwo : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_size : witness.size ≤ 7 := by
  decide +kernel

theorem witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) =
    (18374967950356774911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_153827

theorem PEqualNP.Outside.L_meta_153827 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967950356774911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_153827.witness, PEqualNP.Outside.L_meta_153827.witness_fanInTwo,
    PEqualNP.Outside.L_meta_153827.witness_size, PEqualNP.Outside.L_meta_153827.witness_eval⟩
