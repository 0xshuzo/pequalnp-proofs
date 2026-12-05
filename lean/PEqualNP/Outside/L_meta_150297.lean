import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150297_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150297_aux

theorem PEqualNP.Outside.L_meta_150297 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16842752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_150297_aux.witness, PEqualNP.Outside.L_meta_150297_aux.basis, by decide, ?_⟩
  decide +kernel
