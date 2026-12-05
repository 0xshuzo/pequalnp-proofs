import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167021_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167021_aux

theorem PEqualNP.Outside.L_meta_167021 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (360293467837236565 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_167021_aux.witness, PEqualNP.Outside.L_meta_167021_aux.basis, by decide, ?_⟩
  decide +kernel
