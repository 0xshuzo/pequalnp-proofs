import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149077_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [6, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149077_aux

theorem PEqualNP.Outside.L_meta_149077 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395255532650511 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149077_aux.witness, PEqualNP.Outside.L_meta_149077_aux.basis, by decide, ?_⟩
  decide +kernel
