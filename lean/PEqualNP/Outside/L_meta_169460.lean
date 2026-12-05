import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169460_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169460_aux

theorem PEqualNP.Outside.L_meta_169460 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17870503227087177728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_169460_aux.witness, PEqualNP.Outside.L_meta_169460_aux.basis, by decide, ?_⟩
  decide +kernel
