import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159429_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159429_aux

theorem PEqualNP.Outside.L_meta_159429 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (61568356253695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159429_aux.witness, PEqualNP.Outside.L_meta_159429_aux.basis, by decide, ?_⟩
  decide +kernel
