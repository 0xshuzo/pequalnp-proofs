import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149346_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149346_aux

theorem PEqualNP.Outside.L_meta_149346 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17197782430871243776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149346_aux.witness, PEqualNP.Outside.L_meta_149346_aux.basis, by decide, ?_⟩
  decide +kernel
