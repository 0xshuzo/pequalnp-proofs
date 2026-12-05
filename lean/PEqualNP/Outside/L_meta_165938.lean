import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165938_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.or, [10, 3]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165938_aux

theorem PEqualNP.Outside.L_meta_165938 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18375248398816182016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165938_aux.witness, PEqualNP.Outside.L_meta_165938_aux.basis, by decide, ?_⟩
  decide +kernel
