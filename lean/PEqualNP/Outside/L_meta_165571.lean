import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165571_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165571_aux

theorem PEqualNP.Outside.L_meta_165571 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723551759400188 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165571_aux.witness, PEqualNP.Outside.L_meta_165571_aux.basis, by decide, ?_⟩
  decide +kernel
