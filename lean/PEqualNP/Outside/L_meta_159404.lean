import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159404_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [6, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159404_aux

theorem PEqualNP.Outside.L_meta_159404 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321755117710147839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159404_aux.witness, PEqualNP.Outside.L_meta_159404_aux.basis, by decide, ?_⟩
  decide +kernel
