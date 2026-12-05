import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148604_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [1]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [0]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [6, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148604_aux

theorem PEqualNP.Outside.L_meta_148604 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527612320711424819 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_148604_aux.witness, PEqualNP.Outside.L_meta_148604_aux.basis, by decide, ?_⟩
  decide +kernel
