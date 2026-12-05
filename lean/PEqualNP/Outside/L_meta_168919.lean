import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168919_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168919_aux

theorem PEqualNP.Outside.L_meta_168919 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72057589758623726 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168919_aux.witness, PEqualNP.Outside.L_meta_168919_aux.basis, by decide, ?_⟩
  decide +kernel
