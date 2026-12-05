import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169681

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.and, [7, 8]⟩, ⟨GateOp.and, [6, 9]⟩, ⟨GateOp.or, [10, 11]⟩], 12⟩

theorem ok0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem size0 : C0.size ≤ 7 := by decide

theorem ev0 : ∀ x : Fin 6 → Bool,
    C0.eval (List.ofFn x) = ((8228765030149157426 : ℕ).testBit
      (PEqualNP.MetaComplexity.tableIndex x)) := by
  decide +kernel

end PEqualNP.Outside.L_meta_169681

theorem PEqualNP.Outside.L_meta_169681 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8228765030149157426 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_169681.C0, PEqualNP.Outside.L_meta_169681.ok0,
    PEqualNP.Outside.L_meta_169681.size0, PEqualNP.Outside.L_meta_169681.ev0⟩
