import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140578_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140578_aux

theorem PEqualNP.Outside.L_meta_140578 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14970193589198454528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_140578_aux.witness, PEqualNP.Outside.L_meta_140578_aux.basis, by decide, ?_⟩
  decide +kernel
