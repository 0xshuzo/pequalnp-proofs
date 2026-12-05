import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167299_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167299_aux

theorem PEqualNP.Outside.L_meta_167299 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574475895164947584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_167299_aux.witness, PEqualNP.Outside.L_meta_167299_aux.basis, by decide, ?_⟩
  decide +kernel
