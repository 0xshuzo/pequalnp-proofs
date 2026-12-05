import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158366_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.and, [11, 9]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158366_aux

theorem PEqualNP.Outside.L_meta_158366 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1083695155873751200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158366_aux.witness, PEqualNP.Outside.L_meta_158366_aux.basis, by decide, ?_⟩
  decide +kernel
