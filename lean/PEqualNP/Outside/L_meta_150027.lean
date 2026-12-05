import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150027

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [4, 0]⟩, ⟨GateOp.or, [3, 1]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.and, [4, 8]⟩,
    ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [10, 6]⟩], 11⟩

theorem witness_fanInTwo : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_size : witness.size ≤ 6 := by
  decide +kernel

theorem witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) =
    (18446744072278966272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_150027

theorem PEqualNP.Outside.L_meta_150027 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072278966272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_150027.witness, PEqualNP.Outside.L_meta_150027.witness_fanInTwo,
    PEqualNP.Outside.L_meta_150027.witness_size, PEqualNP.Outside.L_meta_150027.witness_eval⟩
