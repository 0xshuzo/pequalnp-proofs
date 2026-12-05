import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146547_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [12, 9]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146547_aux

theorem PEqualNP.Outside.L_meta_146547 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462598985484810 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_146547_aux.C0, PEqualNP.Outside.L_meta_146547_aux.fan, by decide, by decide +kernel⟩
