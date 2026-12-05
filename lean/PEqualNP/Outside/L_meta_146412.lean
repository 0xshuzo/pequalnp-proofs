import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146412_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [2]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [7, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146412_aux

theorem PEqualNP.Outside.L_meta_146412 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472310635372683810 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_146412_aux.witness, PEqualNP.Outside.L_meta_146412_aux.basis, by decide, ?_⟩
  decide +kernel
