import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170411_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [11, 7]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170411_aux

theorem PEqualNP.Outside.L_meta_170411 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17354041540801327317 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_170411_aux.witness, PEqualNP.Outside.L_meta_170411_aux.basis, by decide, ?_⟩
  decide +kernel
