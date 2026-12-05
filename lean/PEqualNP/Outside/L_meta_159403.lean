import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159403_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159403_aux

theorem PEqualNP.Outside.L_meta_159403 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374873400926601045 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159403_aux.witness, PEqualNP.Outside.L_meta_159403_aux.basis, by decide, ?_⟩
  decide +kernel
