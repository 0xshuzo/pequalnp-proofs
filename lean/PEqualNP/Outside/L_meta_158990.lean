import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158990_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158990_aux

theorem PEqualNP.Outside.L_meta_158990 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2867768046 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158990_aux.witness, PEqualNP.Outside.L_meta_158990_aux.basis, by decide, ?_⟩
  decide +kernel
