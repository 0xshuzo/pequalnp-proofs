import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158941_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158941_aux

theorem PEqualNP.Outside.L_meta_158941 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18397204477796941823 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158941_aux.witness, PEqualNP.Outside.L_meta_158941_aux.basis, by decide, ?_⟩
  decide +kernel
