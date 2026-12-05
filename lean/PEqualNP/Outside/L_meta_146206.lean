import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146206_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [10, 4]⟩, ⟨.and, [11, 5]⟩, ⟨.or, [9, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146206_aux

theorem PEqualNP.Outside.L_meta_146206 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940283389633409200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9) := by
  exact ⟨PEqualNP.Outside.L_meta_146206_aux.C0, PEqualNP.Outside.L_meta_146206_aux.fan, by decide, by decide +kernel⟩
