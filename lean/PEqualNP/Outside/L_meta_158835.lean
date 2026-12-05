import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158835_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.or, [11, 3]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158835_aux

theorem PEqualNP.Outside.L_meta_158835 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443083803794800384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158835_aux.witness, PEqualNP.Outside.L_meta_158835_aux.basis, by decide, ?_⟩
  decide +kernel
