import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156459_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.not, [5]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156459_aux

theorem PEqualNP.Outside.L_meta_156459 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446481294725480447 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_156459_aux.C0, PEqualNP.Outside.L_meta_156459_aux.fan, by decide, by decide +kernel⟩
