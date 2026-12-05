import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166040_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166040_aux

theorem PEqualNP.Outside.L_meta_166040 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6868094230289469520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166040_aux.witness, PEqualNP.Outside.L_meta_166040_aux.basis, by decide, ?_⟩
  decide +kernel
