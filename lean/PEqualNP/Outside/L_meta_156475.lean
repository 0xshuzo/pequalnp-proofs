import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156475_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [7, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156475_aux

theorem PEqualNP.Outside.L_meta_156475 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442240255038848972 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_156475_aux.witness, PEqualNP.Outside.L_meta_156475_aux.basis, by decide, ?_⟩
  decide +kernel
