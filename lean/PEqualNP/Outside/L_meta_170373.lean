import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170373_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170373_aux

theorem PEqualNP.Outside.L_meta_170373 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6340892353477214207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_170373_aux.witness, PEqualNP.Outside.L_meta_170373_aux.basis, by decide, ?_⟩
  decide +kernel
