import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161331_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_161331_aux

theorem PEqualNP.Outside.L_meta_161331 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868135060815805692 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_161331_aux.witness, PEqualNP.Outside.L_meta_161331_aux.basis, by decide, ?_⟩
  decide +kernel
