import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165901_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165901_aux

theorem PEqualNP.Outside.L_meta_165901 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1463686200111927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165901_aux.witness, PEqualNP.Outside.L_meta_165901_aux.basis, by decide, ?_⟩
  decide +kernel
