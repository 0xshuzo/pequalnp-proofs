import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144028

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [0]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 2]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
theorem eval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (4629771060558954496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by decide +kernel

end PEqualNP.Outside.L_meta_144028

theorem PEqualNP.Outside.L_meta_144028 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4629771060558954496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) :=
  ⟨PEqualNP.Outside.L_meta_144028.C, PEqualNP.Outside.L_meta_144028.fan, by decide, PEqualNP.Outside.L_meta_144028.eval⟩
