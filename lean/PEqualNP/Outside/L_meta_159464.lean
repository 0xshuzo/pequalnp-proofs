import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159464_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159464_aux

theorem PEqualNP.Outside.L_meta_159464 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398881599544710485 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159464_aux.witness, PEqualNP.Outside.L_meta_159464_aux.basis, by decide, ?_⟩
  decide +kernel
