import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157505

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 0]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 7]⟩ ],
    10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
theorem eval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (17050852492291604480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by decide +kernel

end PEqualNP.Outside.L_meta_157505

theorem PEqualNP.Outside.L_meta_157505 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17050852492291604480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_157505.C, PEqualNP.Outside.L_meta_157505.fan, by decide, PEqualNP.Outside.L_meta_157505.eval⟩
