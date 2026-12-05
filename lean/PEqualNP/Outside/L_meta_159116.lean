import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159116_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [11, 2]⟩,
    ⟨.and, [12, 2]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159116_aux

theorem PEqualNP.Outside.L_meta_159116 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472539402460262448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_159116_aux.witness, PEqualNP.Outside.L_meta_159116_aux.basis, by decide, ?_⟩
  decide +kernel
