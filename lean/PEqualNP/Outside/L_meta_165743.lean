import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165743_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [9, 4]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165743_aux

theorem PEqualNP.Outside.L_meta_165743 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443647853259653120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_165743_aux.witness, PEqualNP.Outside.L_meta_165743_aux.basis, by decide, ?_⟩
  decide +kernel
