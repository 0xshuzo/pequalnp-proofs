import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169913

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 0]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
theorem eval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (12150711794645598208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by decide +kernel

end PEqualNP.Outside.L_meta_169913

theorem PEqualNP.Outside.L_meta_169913 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12150711794645598208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_169913.C, PEqualNP.Outside.L_meta_169913.fan, by decide, PEqualNP.Outside.L_meta_169913.eval⟩
