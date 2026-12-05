import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149311_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.or, [6, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149311_aux

theorem PEqualNP.Outside.L_meta_149311 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709537416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149311_aux.witness, PEqualNP.Outside.L_meta_149311_aux.basis, by decide, ?_⟩
  decide +kernel
