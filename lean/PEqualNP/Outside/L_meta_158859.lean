import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158859_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.and, [11, 3]⟩,
    ⟨.or, [12, 10]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158859_aux

theorem PEqualNP.Outside.L_meta_158859 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17327599566056325119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_158859_aux.witness, PEqualNP.Outside.L_meta_158859_aux.basis, by decide, ?_⟩
  decide +kernel
