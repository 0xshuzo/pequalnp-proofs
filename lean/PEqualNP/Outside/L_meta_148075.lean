import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148075_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148075_aux

theorem PEqualNP.Outside.L_meta_148075 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1096648359935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148075_aux.witness, PEqualNP.Outside.L_meta_148075_aux.basis, by decide, ?_⟩
  decide +kernel
