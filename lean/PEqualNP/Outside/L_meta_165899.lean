import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165899_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [8, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165899_aux

theorem PEqualNP.Outside.L_meta_165899 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6151166491050726741 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165899_aux.witness, PEqualNP.Outside.L_meta_165899_aux.basis, by decide, ?_⟩
  decide +kernel
