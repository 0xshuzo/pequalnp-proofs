import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165075_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [12, 3]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165075_aux

theorem PEqualNP.Outside.L_meta_165075 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859414961921 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_165075_aux.witness, PEqualNP.Outside.L_meta_165075_aux.basis, by decide, ?_⟩
  decide +kernel
