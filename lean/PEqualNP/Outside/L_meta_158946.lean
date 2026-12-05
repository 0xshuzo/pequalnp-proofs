import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158946_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158946_aux

theorem PEqualNP.Outside.L_meta_158946 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777141279162592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158946_aux.witness, PEqualNP.Outside.L_meta_158946_aux.basis, by decide, ?_⟩
  decide +kernel
