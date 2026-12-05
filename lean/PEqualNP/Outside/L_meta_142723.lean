import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142723_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [2, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142723_aux

theorem PEqualNP.Outside.L_meta_142723 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889101254031835136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142723_aux.witness, PEqualNP.Outside.L_meta_142723_aux.basis, by decide, ?_⟩
  decide +kernel
