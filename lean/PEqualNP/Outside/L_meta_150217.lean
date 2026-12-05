import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150217_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [6, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150217_aux

theorem PEqualNP.Outside.L_meta_150217 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297830483416318723 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_150217_aux.witness, PEqualNP.Outside.L_meta_150217_aux.basis, by decide, ?_⟩
  decide +kernel
