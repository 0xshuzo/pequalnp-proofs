import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157138_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [2]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [8, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157138_aux

theorem PEqualNP.Outside.L_meta_157138 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17269615721105588224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_157138_aux.witness, PEqualNP.Outside.L_meta_157138_aux.basis, by decide, ?_⟩
  decide +kernel
