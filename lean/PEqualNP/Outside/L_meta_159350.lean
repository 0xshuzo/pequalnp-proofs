import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159350_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [11, 4]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159350_aux

theorem PEqualNP.Outside.L_meta_159350 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446531923799916300 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159350_aux.witness, PEqualNP.Outside.L_meta_159350_aux.basis, by decide, ?_⟩
  decide +kernel
