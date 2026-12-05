import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156209

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.and, [1, 3]⟩, ⟨GateOp.and, [2, 8]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [9, 11]⟩], 12⟩

theorem ok0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem size0 : C0.size ≤ 7 := by decide

theorem ev0 : ∀ x : Fin 6 → Bool,
    C0.eval (List.ofFn x) = ((14920371757307133951 : ℕ).testBit
      (PEqualNP.MetaComplexity.tableIndex x)) := by
  decide +kernel

end PEqualNP.Outside.L_meta_156209

theorem PEqualNP.Outside.L_meta_156209 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14920371757307133951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_156209.C0, PEqualNP.Outside.L_meta_156209.ok0,
    PEqualNP.Outside.L_meta_156209.size0, PEqualNP.Outside.L_meta_156209.ev0⟩
