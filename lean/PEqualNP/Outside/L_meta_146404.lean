import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146404_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [5]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146404_aux

theorem PEqualNP.Outside.L_meta_146404 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (144680349937434623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_146404_aux.witness, PEqualNP.Outside.L_meta_146404_aux.basis, by decide, ?_⟩
  decide +kernel
