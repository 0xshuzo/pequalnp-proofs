import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158890_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.and, [11, 9]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158890_aux

theorem PEqualNP.Outside.L_meta_158890 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23925665078181888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158890_aux.witness, PEqualNP.Outside.L_meta_158890_aux.basis, by decide, ?_⟩
  decide +kernel
