import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158869_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [11, 1]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158869_aux

theorem PEqualNP.Outside.L_meta_158869 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742969616624876 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158869_aux.witness, PEqualNP.Outside.L_meta_158869_aux.basis, by decide, ?_⟩
  decide +kernel
