import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149308

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [0]⟩, ⟨GateOp.or, [6, 1]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [8, 4]⟩,
    ⟨GateOp.and, [9, 5]⟩], 10⟩

theorem witness_fanInTwo : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_size : witness.size ≤ 5 := by
  decide +kernel

theorem witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) =
    (18446743923385696256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_149308

theorem PEqualNP.Outside.L_meta_149308 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743923385696256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_149308.witness, PEqualNP.Outside.L_meta_149308.witness_fanInTwo,
    PEqualNP.Outside.L_meta_149308.witness_size, PEqualNP.Outside.L_meta_149308.witness_eval⟩
