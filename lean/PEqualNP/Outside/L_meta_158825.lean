import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158825_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158825_aux

theorem PEqualNP.Outside.L_meta_158825 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470681743411 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_158825_aux.witness, PEqualNP.Outside.L_meta_158825_aux.basis, by decide, ?_⟩
  decide +kernel
