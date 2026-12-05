import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146719_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [4]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [7, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146719_aux

theorem PEqualNP.Outside.L_meta_146719 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11529391655123722400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_146719_aux.witness, PEqualNP.Outside.L_meta_146719_aux.basis, by decide, ?_⟩
  decide +kernel
