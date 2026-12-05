import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158953_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158953_aux

theorem PEqualNP.Outside.L_meta_158953 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18081952508086845440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158953_aux.witness, PEqualNP.Outside.L_meta_158953_aux.basis, by decide, ?_⟩
  decide +kernel
