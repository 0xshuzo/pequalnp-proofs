import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142743_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [8, 3]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142743_aux

theorem PEqualNP.Outside.L_meta_142743 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859414937600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142743_aux.witness, PEqualNP.Outside.L_meta_142743_aux.basis, by decide, ?_⟩
  decide +kernel
