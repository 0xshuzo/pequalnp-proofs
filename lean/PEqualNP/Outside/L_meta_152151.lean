import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152151_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152151_aux

theorem PEqualNP.Outside.L_meta_152151 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229765281350418431 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_152151_aux.witness, PEqualNP.Outside.L_meta_152151_aux.basis, by decide, ?_⟩
  decide +kernel
