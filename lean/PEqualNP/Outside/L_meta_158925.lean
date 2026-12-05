import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158925_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [9, 2]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158925_aux

theorem PEqualNP.Outside.L_meta_158925 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67555025207951440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_158925_aux.witness, PEqualNP.Outside.L_meta_158925_aux.basis, by decide, ?_⟩
  decide +kernel
