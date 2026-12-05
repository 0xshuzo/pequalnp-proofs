import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170184

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 0]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 11]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
theorem eval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (17154679741974839295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by decide +kernel

end PEqualNP.Outside.L_meta_170184

theorem PEqualNP.Outside.L_meta_170184 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17154679741974839295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_170184.C, PEqualNP.Outside.L_meta_170184.fan, by decide, PEqualNP.Outside.L_meta_170184.eval⟩