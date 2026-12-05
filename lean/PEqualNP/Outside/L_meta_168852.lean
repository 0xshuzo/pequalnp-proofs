import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168852_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [9, 0]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168852_aux

theorem PEqualNP.Outside.L_meta_168852 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382473023488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_168852_aux.witness, PEqualNP.Outside.L_meta_168852_aux.basis, by decide, ?_⟩
  decide +kernel
