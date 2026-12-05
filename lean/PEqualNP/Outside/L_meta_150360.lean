import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150360

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨GateOp.not, [4]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.or, [7, 2]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.or, [9, 3]⟩], 10⟩

theorem fanin : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

theorem size_le : C.size ≤ 5 := by decide

theorem eval_eq : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (18379188996951506691 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_150360

theorem PEqualNP.Outside.L_meta_150360 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379188996951506691 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_150360.C, PEqualNP.Outside.L_meta_150360.fanin, PEqualNP.Outside.L_meta_150360.size_le, PEqualNP.Outside.L_meta_150360.eval_eq⟩
