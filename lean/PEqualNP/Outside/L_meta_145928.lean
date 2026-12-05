import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145928_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [6, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145928_aux

theorem PEqualNP.Outside.L_meta_145928 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727515549515968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_145928_aux.witness, PEqualNP.Outside.L_meta_145928_aux.basis, by decide, ?_⟩
  decide +kernel
