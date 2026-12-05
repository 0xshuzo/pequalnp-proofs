import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158968_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [11, 5]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158968_aux

theorem PEqualNP.Outside.L_meta_158968 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069414649838 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158968_aux.witness, PEqualNP.Outside.L_meta_158968_aux.basis, by decide, ?_⟩
  decide +kernel
