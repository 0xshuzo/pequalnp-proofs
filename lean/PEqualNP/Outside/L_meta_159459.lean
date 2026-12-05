import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159459_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 3]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159459_aux

theorem PEqualNP.Outside.L_meta_159459 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777218002411007 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159459_aux.witness, PEqualNP.Outside.L_meta_159459_aux.basis, by decide, ?_⟩
  decide +kernel
