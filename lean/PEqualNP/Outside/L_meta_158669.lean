import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158669_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [12, 3]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158669_aux

theorem PEqualNP.Outside.L_meta_158669 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374950362462355200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_158669_aux.witness, PEqualNP.Outside.L_meta_158669_aux.basis, by decide, ?_⟩
  decide +kernel
