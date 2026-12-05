import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147044_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩, ⟨.not, [3]⟩, ⟨.or, [3, 0]⟩, ⟨.not, [4]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [9, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147044_aux

theorem PEqualNP.Outside.L_meta_147044 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (211655988396160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_147044_aux.witness, PEqualNP.Outside.L_meta_147044_aux.basis, by decide, ?_⟩
  decide +kernel
