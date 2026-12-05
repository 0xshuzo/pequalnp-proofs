import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159084_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [11, 4]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159084_aux

theorem PEqualNP.Outside.L_meta_159084 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446648403313010940 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159084_aux.witness, PEqualNP.Outside.L_meta_159084_aux.basis, by decide, ?_⟩
  decide +kernel
