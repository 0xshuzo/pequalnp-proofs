import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140300_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [1, 7]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140300_aux

theorem PEqualNP.Outside.L_meta_140300 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216960989433360076 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140300_aux.witness, PEqualNP.Outside.L_meta_140300_aux.basis, by decide, ?_⟩
  decide +kernel
