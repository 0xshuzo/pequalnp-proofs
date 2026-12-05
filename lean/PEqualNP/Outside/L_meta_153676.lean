import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153676

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨GateOp.and, [2, 0]⟩, ⟨GateOp.and, [6, 5]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [8, 3]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [10, 6]⟩], 11⟩

theorem fanin : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem size_le : C.size ≤ 6 := by decide

theorem eval_eq : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (160 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_153676

theorem PEqualNP.Outside.L_meta_153676 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_153676.C, PEqualNP.Outside.L_meta_153676.fanin, PEqualNP.Outside.L_meta_153676.size_le, PEqualNP.Outside.L_meta_153676.eval_eq⟩
