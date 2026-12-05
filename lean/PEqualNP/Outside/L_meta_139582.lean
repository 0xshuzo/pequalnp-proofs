import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139582_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139582_aux

theorem PEqualNP.Outside.L_meta_139582 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17870432859148290048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_139582_aux.witness, PEqualNP.Outside.L_meta_139582_aux.basis, by decide, ?_⟩
  decide +kernel
