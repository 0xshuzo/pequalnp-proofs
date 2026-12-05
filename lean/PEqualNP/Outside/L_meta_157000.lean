import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157000_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [5, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157000_aux

theorem PEqualNP.Outside.L_meta_157000 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578591351937695744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_157000_aux.witness, PEqualNP.Outside.L_meta_157000_aux.basis, by decide, ?_⟩
  decide +kernel
