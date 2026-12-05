import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159131_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [12, 9]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159131_aux

theorem PEqualNP.Outside.L_meta_159131 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12614582552759369727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_159131_aux.witness, PEqualNP.Outside.L_meta_159131_aux.basis, by decide, ?_⟩
  decide +kernel
