import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145014_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [6, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145014_aux

theorem PEqualNP.Outside.L_meta_145014 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742977633845248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_145014_aux.witness, PEqualNP.Outside.L_meta_145014_aux.basis, by decide, ?_⟩
  decide +kernel
