import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157632_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [12, 11]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157632_aux

theorem PEqualNP.Outside.L_meta_157632 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470681808636 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_157632_aux.witness, PEqualNP.Outside.L_meta_157632_aux.basis, by decide, ?_⟩
  decide +kernel
