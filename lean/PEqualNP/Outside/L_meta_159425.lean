import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159425_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 4]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159425_aux

theorem PEqualNP.Outside.L_meta_159425 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (33685504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159425_aux.witness, PEqualNP.Outside.L_meta_159425_aux.basis, by decide, ?_⟩
  decide +kernel
