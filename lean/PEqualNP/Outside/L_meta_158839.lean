import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158839_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158839_aux

theorem PEqualNP.Outside.L_meta_158839 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3545794386152730933 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158839_aux.witness, PEqualNP.Outside.L_meta_158839_aux.basis, by decide, ?_⟩
  decide +kernel
