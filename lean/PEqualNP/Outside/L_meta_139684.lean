import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139684_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.not, [8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139684_aux

theorem PEqualNP.Outside.L_meta_139684 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746783780317118463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139684_aux.witness, PEqualNP.Outside.L_meta_139684_aux.basis, by decide, ?_⟩
  decide +kernel
