import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140216_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [2, 7]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140216_aux

theorem PEqualNP.Outside.L_meta_140216 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294087486712115440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140216_aux.witness, PEqualNP.Outside.L_meta_140216_aux.basis, by decide, ?_⟩
  decide +kernel
