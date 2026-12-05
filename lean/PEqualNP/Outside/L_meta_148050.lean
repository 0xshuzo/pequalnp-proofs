import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148050_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148050_aux

theorem PEqualNP.Outside.L_meta_148050 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914734186192735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148050_aux.witness, PEqualNP.Outside.L_meta_148050_aux.basis, by decide, ?_⟩
  decide +kernel
