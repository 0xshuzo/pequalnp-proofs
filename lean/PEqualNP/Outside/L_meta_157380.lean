import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157380

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 0]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
theorem eval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (506381209867061007 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by decide +kernel

end PEqualNP.Outside.L_meta_157380

theorem PEqualNP.Outside.L_meta_157380 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (506381209867061007 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  ⟨PEqualNP.Outside.L_meta_157380.C, PEqualNP.Outside.L_meta_157380.fan, by decide, PEqualNP.Outside.L_meta_157380.eval⟩
