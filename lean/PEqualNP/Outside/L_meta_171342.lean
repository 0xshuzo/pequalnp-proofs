import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171342_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171342_aux

theorem PEqualNP.Outside.L_meta_171342 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16140725142635380735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_171342_aux.witness, PEqualNP.Outside.L_meta_171342_aux.basis, by decide, ?_⟩
  decide +kernel
