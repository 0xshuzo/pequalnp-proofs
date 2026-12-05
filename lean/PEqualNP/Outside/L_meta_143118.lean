import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143118_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143118_aux

theorem PEqualNP.Outside.L_meta_143118 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462577256890282 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_143118_aux.C0, PEqualNP.Outside.L_meta_143118_aux.fan, by decide, by decide +kernel⟩
