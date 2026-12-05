import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145864_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145864_aux

theorem PEqualNP.Outside.L_meta_145864 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (220398269724819471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145864_aux.witness, PEqualNP.Outside.L_meta_145864_aux.basis, by decide, ?_⟩
  decide +kernel
