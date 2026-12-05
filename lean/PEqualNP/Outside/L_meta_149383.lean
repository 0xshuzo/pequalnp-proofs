import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149383_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149383_aux

theorem PEqualNP.Outside.L_meta_149383 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18378344609316908556 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_149383_aux.witness, PEqualNP.Outside.L_meta_149383_aux.basis, by decide, ?_⟩
  decide +kernel
