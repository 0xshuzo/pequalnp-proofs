import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165059_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [10, 6]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165059_aux

theorem PEqualNP.Outside.L_meta_165059 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15948878251545709636 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165059_aux.witness, PEqualNP.Outside.L_meta_165059_aux.basis, by decide, ?_⟩
  decide +kernel
