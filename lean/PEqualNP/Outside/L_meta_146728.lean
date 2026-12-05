import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146728

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 0]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 1]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
theorem eval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (9799982359381051528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by decide +kernel

end PEqualNP.Outside.L_meta_146728

theorem PEqualNP.Outside.L_meta_146728 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9799982359381051528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  ⟨PEqualNP.Outside.L_meta_146728.C, PEqualNP.Outside.L_meta_146728.fan, by decide, PEqualNP.Outside.L_meta_146728.eval⟩
