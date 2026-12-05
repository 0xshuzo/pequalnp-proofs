import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145484_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 0]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145484_aux

theorem PEqualNP.Outside.L_meta_145484 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659529142856822446 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_145484_aux.C0, PEqualNP.Outside.L_meta_145484_aux.fan, by decide, by decide +kernel⟩
