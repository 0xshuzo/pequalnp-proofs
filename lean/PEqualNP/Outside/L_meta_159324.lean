import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159324_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [10, 2]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159324_aux

theorem PEqualNP.Outside.L_meta_159324 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158500503351194623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159324_aux.witness, PEqualNP.Outside.L_meta_159324_aux.basis, by decide, ?_⟩
  decide +kernel
