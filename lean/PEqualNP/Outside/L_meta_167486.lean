import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167486_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.or, [7, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167486_aux

theorem PEqualNP.Outside.L_meta_167486 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743322078805840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_167486_aux.witness, PEqualNP.Outside.L_meta_167486_aux.basis, by decide, ?_⟩
  decide +kernel
