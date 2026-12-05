import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165379_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [11, 0]⟩, ⟨.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165379_aux

theorem PEqualNP.Outside.L_meta_165379 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446556426588386805 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_165379_aux.C0, PEqualNP.Outside.L_meta_165379_aux.fan, by decide, by decide +kernel⟩

