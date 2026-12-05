import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159098_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159098_aux

theorem PEqualNP.Outside.L_meta_159098 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1225222090999782656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159098_aux.witness, PEqualNP.Outside.L_meta_159098_aux.basis, by decide, ?_⟩
  decide +kernel
