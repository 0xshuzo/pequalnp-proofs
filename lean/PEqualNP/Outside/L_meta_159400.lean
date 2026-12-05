import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159400_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159400_aux

theorem PEqualNP.Outside.L_meta_159400 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (280366875209454 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159400_aux.witness, PEqualNP.Outside.L_meta_159400_aux.basis, by decide, ?_⟩
  decide +kernel
