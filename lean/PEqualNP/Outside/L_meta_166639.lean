import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166639_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166639_aux

theorem PEqualNP.Outside.L_meta_166639 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18419982652162493440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_166639_aux.witness, PEqualNP.Outside.L_meta_166639_aux.basis, by decide, ?_⟩
  decide +kernel
