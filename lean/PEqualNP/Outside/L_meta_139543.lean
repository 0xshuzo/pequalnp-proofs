import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139543_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [0, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139543_aux

theorem PEqualNP.Outside.L_meta_139543 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18428729400322162687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_139543_aux.witness, PEqualNP.Outside.L_meta_139543_aux.basis, by decide, ?_⟩
  decide +kernel
