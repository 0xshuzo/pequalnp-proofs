import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166249_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166249_aux

theorem PEqualNP.Outside.L_meta_166249 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17678035912312750080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_166249_aux.witness, PEqualNP.Outside.L_meta_166249_aux.basis, by decide, ?_⟩
  decide +kernel
