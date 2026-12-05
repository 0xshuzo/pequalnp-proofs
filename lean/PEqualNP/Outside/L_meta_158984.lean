import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158984_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158984_aux

theorem PEqualNP.Outside.L_meta_158984 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (280444168830735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_158984_aux.witness, PEqualNP.Outside.L_meta_158984_aux.basis, by decide, ?_⟩
  decide +kernel
