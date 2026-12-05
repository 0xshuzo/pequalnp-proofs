import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147401

-- Eight gates (the desk's circuit), checked on all 64 inputs.

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 0]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 0]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
theorem eval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (286332181 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by decide +kernel

end PEqualNP.Outside.L_meta_147401

theorem PEqualNP.Outside.L_meta_147401 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (286332181 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_147401.C, PEqualNP.Outside.L_meta_147401.fan, by decide, PEqualNP.Outside.L_meta_147401.eval⟩
