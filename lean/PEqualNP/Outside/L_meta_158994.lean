import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158994_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158994_aux

theorem PEqualNP.Outside.L_meta_158994 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (91625968981 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158994_aux.witness, PEqualNP.Outside.L_meta_158994_aux.basis, by decide, ?_⟩
  decide +kernel
