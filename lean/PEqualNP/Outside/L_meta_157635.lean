import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157635_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157635_aux

theorem PEqualNP.Outside.L_meta_157635 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6194138334641913855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_157635_aux.witness, PEqualNP.Outside.L_meta_157635_aux.basis, by decide, ?_⟩
  decide +kernel
