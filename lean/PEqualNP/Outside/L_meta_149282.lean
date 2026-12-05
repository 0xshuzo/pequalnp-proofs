import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149282_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149282_aux

theorem PEqualNP.Outside.L_meta_149282 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12252886178957295375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_149282_aux.witness, PEqualNP.Outside.L_meta_149282_aux.basis, by decide, ?_⟩
  decide +kernel
