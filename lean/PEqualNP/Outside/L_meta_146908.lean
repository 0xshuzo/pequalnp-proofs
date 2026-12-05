import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146908_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [9, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146908_aux

theorem PEqualNP.Outside.L_meta_146908 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361695366632243205 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_146908_aux.C0, PEqualNP.Outside.L_meta_146908_aux.fan, by decide, by decide +kernel⟩
