import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152064_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152064_aux

theorem PEqualNP.Outside.L_meta_152064 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67555089642946800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_152064_aux.witness, PEqualNP.Outside.L_meta_152064_aux.basis, by decide, ?_⟩
  decide +kernel
