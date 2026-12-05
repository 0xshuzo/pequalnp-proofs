import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167571

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 1]⟩ ],
    11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
theorem eval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (4919056692999880704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by decide +kernel

end PEqualNP.Outside.L_meta_167571

theorem PEqualNP.Outside.L_meta_167571 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4919056692999880704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_167571.C, PEqualNP.Outside.L_meta_167571.fan, by decide, PEqualNP.Outside.L_meta_167571.eval⟩
