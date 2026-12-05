import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147389_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147389_aux

theorem PEqualNP.Outside.L_meta_147389 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446725377716907774 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147389_aux.witness, PEqualNP.Outside.L_meta_147389_aux.basis, by decide, ?_⟩
  decide +kernel
