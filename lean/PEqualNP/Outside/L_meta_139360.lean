import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139360

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 7]⟩], 8⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
theorem eval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (13889366167627297008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by decide +kernel

end PEqualNP.Outside.L_meta_139360

theorem PEqualNP.Outside.L_meta_139360 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889366167627297008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_139360.C, PEqualNP.Outside.L_meta_139360.fan, by decide, PEqualNP.Outside.L_meta_139360.eval⟩
