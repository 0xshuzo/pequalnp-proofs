import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159218_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.and, [11, 9]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159218_aux

theorem PEqualNP.Outside.L_meta_159218 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743708385341610 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159218_aux.witness, PEqualNP.Outside.L_meta_159218_aux.basis, by decide, ?_⟩
  decide +kernel
