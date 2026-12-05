import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159118_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [11, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159118_aux

theorem PEqualNP.Outside.L_meta_159118 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521540784324736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_159118_aux.witness, PEqualNP.Outside.L_meta_159118_aux.basis, by decide, ?_⟩
  decide +kernel
