import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158980_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [9, 0]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158980_aux

theorem PEqualNP.Outside.L_meta_158980 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9845019008500271264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_158980_aux.witness, PEqualNP.Outside.L_meta_158980_aux.basis, by decide, ?_⟩
  decide +kernel
