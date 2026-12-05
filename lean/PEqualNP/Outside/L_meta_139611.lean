import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139611_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [1, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139611_aux

theorem PEqualNP.Outside.L_meta_139611 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229726866665635839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139611_aux.witness, PEqualNP.Outside.L_meta_139611_aux.basis, by decide, ?_⟩
  decide +kernel
