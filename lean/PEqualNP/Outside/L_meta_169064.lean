import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169064_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [11, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169064_aux

theorem PEqualNP.Outside.L_meta_169064 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6147507297741111290 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_169064_aux.witness, PEqualNP.Outside.L_meta_169064_aux.basis, by decide, ?_⟩
  decide +kernel
