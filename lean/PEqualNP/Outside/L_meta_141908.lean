import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141908_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [4, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141908_aux

theorem PEqualNP.Outside.L_meta_141908 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445055228143861760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141908_aux.witness, PEqualNP.Outside.L_meta_141908_aux.basis, by decide, ?_⟩
  decide +kernel
