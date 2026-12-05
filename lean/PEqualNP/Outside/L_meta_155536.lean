import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155536

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 7]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
theorem eval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (14699961118026154176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by decide +kernel

end PEqualNP.Outside.L_meta_155536

theorem PEqualNP.Outside.L_meta_155536 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699961118026154176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_155536.C, PEqualNP.Outside.L_meta_155536.fan, by decide, PEqualNP.Outside.L_meta_155536.eval⟩
