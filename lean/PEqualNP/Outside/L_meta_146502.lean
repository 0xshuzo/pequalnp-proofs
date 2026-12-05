import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146502_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [11, 8]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146502_aux

theorem PEqualNP.Outside.L_meta_146502 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18440832828614311872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_146502_aux.C0, PEqualNP.Outside.L_meta_146502_aux.fan, by decide, by decide +kernel⟩
