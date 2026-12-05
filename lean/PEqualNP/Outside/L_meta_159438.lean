import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159438_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 2]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159438_aux

theorem PEqualNP.Outside.L_meta_159438 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361658038237330684 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_159438_aux.witness, PEqualNP.Outside.L_meta_159438_aux.basis, by decide, ?_⟩
  decide +kernel
