import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142381_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142381_aux

theorem PEqualNP.Outside.L_meta_142381 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (360293467747778560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_142381_aux.witness, PEqualNP.Outside.L_meta_142381_aux.basis, by decide, ?_⟩
  decide +kernel
