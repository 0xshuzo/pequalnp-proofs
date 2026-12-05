import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158547_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [8, 3]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [11, 2]⟩, ⟨.and, [12, 9]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158547_aux

theorem PEqualNP.Outside.L_meta_158547 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223583143087308800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_158547_aux.C0, PEqualNP.Outside.L_meta_158547_aux.fan, by decide, by decide +kernel⟩

