import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150386_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.not, [0]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150386_aux

theorem PEqualNP.Outside.L_meta_150386 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603016601685 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_150386_aux.C0, PEqualNP.Outside.L_meta_150386_aux.fan, by decide, by decide +kernel⟩
