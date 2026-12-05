import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152157_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152157_aux

theorem PEqualNP.Outside.L_meta_152157 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743197536223163 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_152157_aux.witness, PEqualNP.Outside.L_meta_152157_aux.basis, by decide, ?_⟩
  decide +kernel
