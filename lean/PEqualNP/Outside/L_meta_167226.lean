import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167226_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.or, [10, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167226_aux

theorem PEqualNP.Outside.L_meta_167226 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12912720853878387507 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_167226_aux.witness, PEqualNP.Outside.L_meta_167226_aux.basis, by decide, ?_⟩
  decide +kernel
