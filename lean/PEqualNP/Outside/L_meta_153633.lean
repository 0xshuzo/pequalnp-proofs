import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153633_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153633_aux

theorem PEqualNP.Outside.L_meta_153633 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443779206244824951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_153633_aux.C0, PEqualNP.Outside.L_meta_153633_aux.fan, by decide, by decide +kernel⟩
