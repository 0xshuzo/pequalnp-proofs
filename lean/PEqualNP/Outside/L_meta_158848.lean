import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158848_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158848_aux

theorem PEqualNP.Outside.L_meta_158848 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18014398512837427200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158848_aux.witness, PEqualNP.Outside.L_meta_158848_aux.basis, by decide, ?_⟩
  decide +kernel
