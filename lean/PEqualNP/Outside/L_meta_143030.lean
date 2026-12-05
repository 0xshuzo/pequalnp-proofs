import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143030_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [7, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143030_aux

theorem PEqualNP.Outside.L_meta_143030 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743249075830591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨PEqualNP.Outside.L_meta_143030_aux.witness, PEqualNP.Outside.L_meta_143030_aux.basis, by decide, ?_⟩
  decide +kernel
