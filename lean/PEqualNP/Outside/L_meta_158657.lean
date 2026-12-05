import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158657_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.and, [11, 3]⟩,
    ⟨.and, [12, 1]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158657_aux

theorem PEqualNP.Outside.L_meta_158657 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835277960828995584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_158657_aux.witness, PEqualNP.Outside.L_meta_158657_aux.basis, by decide, ?_⟩
  decide +kernel
