import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158840_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158840_aux

theorem PEqualNP.Outside.L_meta_158840 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4611967490540830719 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158840_aux.witness, PEqualNP.Outside.L_meta_158840_aux.basis, by decide, ?_⟩
  decide +kernel
