import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169087_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.and, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169087_aux

theorem PEqualNP.Outside.L_meta_169087 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689347710918472242 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_169087_aux.witness, PEqualNP.Outside.L_meta_169087_aux.basis, by decide, ?_⟩
  decide +kernel
