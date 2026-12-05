import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145272_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [2, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145272_aux

theorem PEqualNP.Outside.L_meta_145272 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12749885092893077744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_145272_aux.witness, PEqualNP.Outside.L_meta_145272_aux.basis, by decide, ?_⟩
  decide +kernel
