import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169511_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169511_aux

theorem PEqualNP.Outside.L_meta_169511 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470951292927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_169511_aux.witness, PEqualNP.Outside.L_meta_169511_aux.basis, by decide, ?_⟩
  decide +kernel
