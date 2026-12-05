import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150222_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [2, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150222_aux

theorem PEqualNP.Outside.L_meta_150222 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5764871409851494400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_150222_aux.witness, PEqualNP.Outside.L_meta_150222_aux.basis, by decide, ?_⟩
  decide +kernel
