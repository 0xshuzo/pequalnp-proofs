import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149606_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149606_aux

theorem PEqualNP.Outside.L_meta_149606 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16557098969770 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_149606_aux.witness, PEqualNP.Outside.L_meta_149606_aux.basis, by decide, ?_⟩
  decide +kernel
