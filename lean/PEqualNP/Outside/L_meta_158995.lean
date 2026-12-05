import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158995_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.and, [11, 9]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158995_aux

theorem PEqualNP.Outside.L_meta_158995 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18080539541000683520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158995_aux.witness, PEqualNP.Outside.L_meta_158995_aux.basis, by decide, ?_⟩
  decide +kernel
