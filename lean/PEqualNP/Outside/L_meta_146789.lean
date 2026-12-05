import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146789_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [8, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146789_aux

theorem PEqualNP.Outside.L_meta_146789 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1157425104234217472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_146789_aux.witness, PEqualNP.Outside.L_meta_146789_aux.basis, by decide, ?_⟩
  decide +kernel
