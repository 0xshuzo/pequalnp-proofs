import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159076_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.or, [12, 9]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159076_aux

theorem PEqualNP.Outside.L_meta_159076 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603022172330 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_159076_aux.witness, PEqualNP.Outside.L_meta_159076_aux.basis, by decide, ?_⟩
  decide +kernel
