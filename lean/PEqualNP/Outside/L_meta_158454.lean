import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158454_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158454_aux

theorem PEqualNP.Outside.L_meta_158454 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16131706217580942677 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158454_aux.witness, PEqualNP.Outside.L_meta_158454_aux.basis, by decide, ?_⟩
  decide +kernel
