import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168671

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [3, 5]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.or, [0, 6]⟩, ⟨GateOp.and, [1, 2]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [7, 10]⟩, ⟨GateOp.and, [8, 11]⟩], 12⟩

theorem ok0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem size0 : C0.size ≤ 7 := by decide

theorem ev0 : ∀ x : Fin 6 → Bool,
    C0.eval (List.ofFn x) = ((281470681792640 : ℕ).testBit
      (PEqualNP.MetaComplexity.tableIndex x)) := by
  decide +kernel

end PEqualNP.Outside.L_meta_168671

theorem PEqualNP.Outside.L_meta_168671 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470681792640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_168671.C0, PEqualNP.Outside.L_meta_168671.ok0,
    PEqualNP.Outside.L_meta_168671.size0, PEqualNP.Outside.L_meta_168671.ev0⟩
