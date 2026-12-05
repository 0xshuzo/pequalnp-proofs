import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151620

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.not, [3]⟩, ⟨GateOp.and, [7, 8]⟩, ⟨GateOp.or, [4, 9]⟩], 10⟩

theorem ok0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

theorem size0 : C0.size ≤ 5 := by decide

theorem ev0 : ∀ x : Fin 6 → Bool,
    C0.eval (List.ofFn x) = ((18446463698244403438 : ℕ).testBit
      (PEqualNP.MetaComplexity.tableIndex x)) := by
  decide +kernel

end PEqualNP.Outside.L_meta_151620

theorem PEqualNP.Outside.L_meta_151620 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463698244403438 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_151620.C0, PEqualNP.Outside.L_meta_151620.ok0,
    PEqualNP.Outside.L_meta_151620.size0, PEqualNP.Outside.L_meta_151620.ev0⟩
