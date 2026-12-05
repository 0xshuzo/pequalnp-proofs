import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159391_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159391_aux

theorem PEqualNP.Outside.L_meta_159391 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12583249364020932256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159391_aux.witness, PEqualNP.Outside.L_meta_159391_aux.basis, by decide, ?_⟩
  decide +kernel
