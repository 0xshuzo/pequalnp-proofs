import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169116_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169116_aux

theorem PEqualNP.Outside.L_meta_169116 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14355717736824947 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_169116_aux.witness, PEqualNP.Outside.L_meta_169116_aux.basis, by decide, ?_⟩
  decide +kernel
