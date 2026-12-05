import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159354_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [9, 6]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159354_aux

theorem PEqualNP.Outside.L_meta_159354 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446550907538657280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_159354_aux.witness, PEqualNP.Outside.L_meta_159354_aux.basis, by decide, ?_⟩
  decide +kernel
