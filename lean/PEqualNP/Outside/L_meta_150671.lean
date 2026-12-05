import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150671_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150671_aux

theorem PEqualNP.Outside.L_meta_150671 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217021605090426879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_150671_aux.witness, PEqualNP.Outside.L_meta_150671_aux.basis, by decide, ?_⟩
  decide +kernel
