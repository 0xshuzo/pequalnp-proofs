import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150582_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [1]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [8, 2]⟩, ⟨.not, [9]⟩, ⟨.and, [9, 11]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150582_aux

theorem PEqualNP.Outside.L_meta_150582 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481327148080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_150582_aux.witness, PEqualNP.Outside.L_meta_150582_aux.basis, by decide, ?_⟩
  decide +kernel
