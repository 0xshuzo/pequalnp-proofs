import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145963_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [0, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145963_aux

theorem PEqualNP.Outside.L_meta_145963 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297266389569809056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_145963_aux.witness, PEqualNP.Outside.L_meta_145963_aux.basis, by decide, ?_⟩
  decide +kernel
