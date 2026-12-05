import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165640_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [11, 0]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165640_aux

theorem PEqualNP.Outside.L_meta_165640 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18157101901721283242 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165640_aux.witness, PEqualNP.Outside.L_meta_165640_aux.basis, by decide, ?_⟩
  decide +kernel
