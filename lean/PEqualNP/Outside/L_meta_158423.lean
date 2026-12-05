import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158423_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 5]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158423_aux

theorem PEqualNP.Outside.L_meta_158423 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069414649615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_158423_aux.witness, PEqualNP.Outside.L_meta_158423_aux.basis, by decide, ?_⟩
  decide +kernel
