import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146551_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 3]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146551_aux

theorem PEqualNP.Outside.L_meta_146551 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859429445597 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146551_aux.C0, PEqualNP.Outside.L_meta_146551_aux.fan, by decide, by decide +kernel⟩
