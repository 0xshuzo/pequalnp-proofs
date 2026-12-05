import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156965_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 9]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156965_aux

theorem PEqualNP.Outside.L_meta_156965 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9852618948841801983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_156965_aux.witness, PEqualNP.Outside.L_meta_156965_aux.basis, by decide, ?_⟩
  decide +kernel
