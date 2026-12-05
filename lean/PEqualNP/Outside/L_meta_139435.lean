import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139435_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 0]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [8, 7]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139435_aux

theorem PEqualNP.Outside.L_meta_139435 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9871759539315902719 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139435_aux.witness, PEqualNP.Outside.L_meta_139435_aux.basis, by decide, ?_⟩
  decide +kernel
