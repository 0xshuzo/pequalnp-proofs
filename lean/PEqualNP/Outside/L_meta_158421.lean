import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158421_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158421_aux

theorem PEqualNP.Outside.L_meta_158421 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085120390915628863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_158421_aux.witness, PEqualNP.Outside.L_meta_158421_aux.basis, by decide, ?_⟩
  decide +kernel
