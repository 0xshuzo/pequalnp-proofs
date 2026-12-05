import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158368_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158368_aux

theorem PEqualNP.Outside.L_meta_158368 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743853605109952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_158368_aux.witness, PEqualNP.Outside.L_meta_158368_aux.basis, by decide, ?_⟩
  decide +kernel
