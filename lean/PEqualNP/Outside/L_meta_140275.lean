import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140275_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 4]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [9, 0]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140275_aux

theorem PEqualNP.Outside.L_meta_140275 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382439340168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140275_aux.witness, PEqualNP.Outside.L_meta_140275_aux.basis, by decide, ?_⟩
  decide +kernel
