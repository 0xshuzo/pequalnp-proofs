import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167637_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.or, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167637_aux

theorem PEqualNP.Outside.L_meta_167637 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297923206033606792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_167637_aux.witness, PEqualNP.Outside.L_meta_167637_aux.basis, by decide, ?_⟩
  decide +kernel
