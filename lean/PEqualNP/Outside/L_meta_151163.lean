import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151163_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [5]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.not, [10]⟩, ⟨.or, [1, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151163_aux

theorem PEqualNP.Outside.L_meta_151163 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757451553107332351 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_151163_aux.witness, PEqualNP.Outside.L_meta_151163_aux.basis, by decide, ?_⟩
  decide +kernel
