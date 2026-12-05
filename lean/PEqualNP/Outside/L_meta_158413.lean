import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158413_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.or, [10, 4]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158413_aux

theorem PEqualNP.Outside.L_meta_158413 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446612720724705280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158413_aux.witness, PEqualNP.Outside.L_meta_158413_aux.basis, by decide, ?_⟩
  decide +kernel
