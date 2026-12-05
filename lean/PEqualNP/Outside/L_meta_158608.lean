import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158608_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.or, [9, 4]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158608_aux

theorem PEqualNP.Outside.L_meta_158608 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446740556131335420 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_158608_aux.witness, PEqualNP.Outside.L_meta_158608_aux.basis, by decide, ?_⟩
  decide +kernel
