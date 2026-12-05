import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171109

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.not, [1]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.and, [8, 9]⟩, ⟨GateOp.or, [10, 11]⟩], 12⟩

theorem ok0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem size0 : C0.size ≤ 7 := by decide

theorem ev0 : ∀ x : Fin 6 → Bool,
    C0.eval (List.ofFn x) = ((18445617813025193899 : ℕ).testBit
      (PEqualNP.MetaComplexity.tableIndex x)) := by
  decide +kernel

end PEqualNP.Outside.L_meta_171109

theorem PEqualNP.Outside.L_meta_171109 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445617813025193899 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_171109.C0, PEqualNP.Outside.L_meta_171109.ok0,
    PEqualNP.Outside.L_meta_171109.size0, PEqualNP.Outside.L_meta_171109.ev0⟩
