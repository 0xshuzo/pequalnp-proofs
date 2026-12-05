import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142870_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 7]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142870_aux

theorem PEqualNP.Outside.L_meta_142870 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659530248010858495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142870_aux.witness, PEqualNP.Outside.L_meta_142870_aux.basis, by decide, ?_⟩
  decide +kernel
