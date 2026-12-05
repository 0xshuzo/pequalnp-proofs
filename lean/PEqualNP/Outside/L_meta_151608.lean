import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151608_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [1]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151608_aux

theorem PEqualNP.Outside.L_meta_151608 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1157442765409222656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_151608_aux.witness, PEqualNP.Outside.L_meta_151608_aux.basis, by decide, ?_⟩
  decide +kernel
