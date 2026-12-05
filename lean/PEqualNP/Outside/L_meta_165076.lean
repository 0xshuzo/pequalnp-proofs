import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165076_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.or, [11, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165076_aux

theorem PEqualNP.Outside.L_meta_165076 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967954647351295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_165076_aux.witness, PEqualNP.Outside.L_meta_165076_aux.basis, by decide, ?_⟩
  decide +kernel
