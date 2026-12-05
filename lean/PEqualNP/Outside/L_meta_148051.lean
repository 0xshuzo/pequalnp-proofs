import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148051_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [4, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148051_aux

theorem PEqualNP.Outside.L_meta_148051 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446466996779287551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148051_aux.witness, PEqualNP.Outside.L_meta_148051_aux.basis, by decide, ?_⟩
  decide +kernel
