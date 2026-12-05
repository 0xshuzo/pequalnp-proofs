import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146193_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146193_aux

theorem PEqualNP.Outside.L_meta_146193 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (56087977931523 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_146193_aux.C0, PEqualNP.Outside.L_meta_146193_aux.fan, by decide, by decide +kernel⟩
