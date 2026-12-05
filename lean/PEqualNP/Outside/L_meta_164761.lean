import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164761_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.or, [11, 9]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164761_aux

theorem PEqualNP.Outside.L_meta_164761 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11533437237828976655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_164761_aux.witness, PEqualNP.Outside.L_meta_164761_aux.basis, by decide, ?_⟩
  decide +kernel
