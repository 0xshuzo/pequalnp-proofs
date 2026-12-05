import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166343

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
theorem eval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (1297036688387735552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by decide +kernel

end PEqualNP.Outside.L_meta_166343

theorem PEqualNP.Outside.L_meta_166343 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1297036688387735552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_166343.C, PEqualNP.Outside.L_meta_166343.fan, by decide, PEqualNP.Outside.L_meta_166343.eval⟩
