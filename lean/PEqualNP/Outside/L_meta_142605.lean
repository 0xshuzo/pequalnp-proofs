import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142605_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142605_aux

theorem PEqualNP.Outside.L_meta_142605 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043209519168240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_142605_aux.witness, PEqualNP.Outside.L_meta_142605_aux.basis, by decide, ?_⟩
  decide +kernel
