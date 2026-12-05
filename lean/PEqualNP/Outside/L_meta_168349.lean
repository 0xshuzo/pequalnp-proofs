import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168349_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168349_aux

theorem PEqualNP.Outside.L_meta_168349 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217021601654453247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_168349_aux.witness, PEqualNP.Outside.L_meta_168349_aux.basis, by decide, ?_⟩
  decide +kernel
