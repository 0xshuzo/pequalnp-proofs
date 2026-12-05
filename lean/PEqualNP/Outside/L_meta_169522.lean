import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169522_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.and, [11, 4]⟩,
    ⟨.not, [12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169522_aux

theorem PEqualNP.Outside.L_meta_169522 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281472108199935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_169522_aux.witness, PEqualNP.Outside.L_meta_169522_aux.basis, by decide, ?_⟩
  decide +kernel
