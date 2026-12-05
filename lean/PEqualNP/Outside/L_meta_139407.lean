import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139407_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139407_aux

theorem PEqualNP.Outside.L_meta_139407 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5859553998519926784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_139407_aux.witness, PEqualNP.Outside.L_meta_139407_aux.basis, by decide, ?_⟩
  decide +kernel
