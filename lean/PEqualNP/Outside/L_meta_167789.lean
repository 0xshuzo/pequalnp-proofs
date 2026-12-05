import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167789_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.and, [11, 1]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167789_aux

theorem PEqualNP.Outside.L_meta_167789 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14755143407613824196 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_167789_aux.witness, PEqualNP.Outside.L_meta_167789_aux.basis, by decide, ?_⟩
  decide +kernel
