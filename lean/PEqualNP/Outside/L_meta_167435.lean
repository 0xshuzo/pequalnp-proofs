import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167435_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.and, [10, 4]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167435_aux

theorem PEqualNP.Outside.L_meta_167435 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1011621066499424256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_167435_aux.witness, PEqualNP.Outside.L_meta_167435_aux.basis, by decide, ?_⟩
  decide +kernel
