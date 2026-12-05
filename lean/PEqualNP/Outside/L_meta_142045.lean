import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142045_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [1, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142045_aux

theorem PEqualNP.Outside.L_meta_142045 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757170082422229128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_142045_aux.witness, PEqualNP.Outside.L_meta_142045_aux.basis, by decide, ?_⟩
  decide +kernel
