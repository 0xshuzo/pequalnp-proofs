import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145658_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [2, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145658_aux

theorem PEqualNP.Outside.L_meta_145658 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17938111029534847216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨PEqualNP.Outside.L_meta_145658_aux.witness, PEqualNP.Outside.L_meta_145658_aux.basis, by decide, ?_⟩
  decide +kernel
