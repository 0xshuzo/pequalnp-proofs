import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169583_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [12, 8]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169583_aux

theorem PEqualNP.Outside.L_meta_169583 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18437736737012514764 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_169583_aux.witness, PEqualNP.Outside.L_meta_169583_aux.basis, by decide, ?_⟩
  decide +kernel
