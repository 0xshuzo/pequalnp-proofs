import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170905_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170905_aux

theorem PEqualNP.Outside.L_meta_170905 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23925665094893823 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_170905_aux.witness, PEqualNP.Outside.L_meta_170905_aux.basis, by decide, ?_⟩
  decide +kernel
