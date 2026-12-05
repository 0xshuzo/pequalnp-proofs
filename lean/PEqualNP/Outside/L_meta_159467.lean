import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159467_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 9]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159467_aux

theorem PEqualNP.Outside.L_meta_159467 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (788394848556216560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159467_aux.witness, PEqualNP.Outside.L_meta_159467_aux.basis, by decide, ?_⟩
  decide +kernel
