import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168248_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.and, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168248_aux

theorem PEqualNP.Outside.L_meta_168248 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689555080546348748 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_168248_aux.witness, PEqualNP.Outside.L_meta_168248_aux.basis, by decide, ?_⟩
  decide +kernel
