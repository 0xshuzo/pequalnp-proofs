import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159154_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.or, [12, 11]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159154_aux

theorem PEqualNP.Outside.L_meta_159154 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18227471721010887764 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_159154_aux.witness, PEqualNP.Outside.L_meta_159154_aux.basis, by decide, ?_⟩
  decide +kernel
