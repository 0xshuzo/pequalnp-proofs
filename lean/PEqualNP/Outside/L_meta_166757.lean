import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166757_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [11, 6]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166757_aux

theorem PEqualNP.Outside.L_meta_166757 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085025548445204672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166757_aux.witness, PEqualNP.Outside.L_meta_166757_aux.basis, by decide, ?_⟩
  decide +kernel
