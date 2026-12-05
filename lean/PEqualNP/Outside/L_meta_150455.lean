import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150455_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [8, 0]⟩, ⟨.not, [10]⟩, ⟨.and, [1, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150455_aux

theorem PEqualNP.Outside.L_meta_150455 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5533882484624510156 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_150455_aux.witness, PEqualNP.Outside.L_meta_150455_aux.basis, by decide, ?_⟩
  decide +kernel
