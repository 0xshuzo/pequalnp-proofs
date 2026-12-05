import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141926_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141926_aux

theorem PEqualNP.Outside.L_meta_141926 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (940422246760252677 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141926_aux.witness, PEqualNP.Outside.L_meta_141926_aux.basis, by decide, ?_⟩
  decide +kernel
