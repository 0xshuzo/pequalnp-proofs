import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158382_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [10, 0]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158382_aux

theorem PEqualNP.Outside.L_meta_158382 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12285961072866787456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158382_aux.witness, PEqualNP.Outside.L_meta_158382_aux.basis, by decide, ?_⟩
  decide +kernel
