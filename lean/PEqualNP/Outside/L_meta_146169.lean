import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146169_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [0]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146169_aux

theorem PEqualNP.Outside.L_meta_146169 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709542911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_146169_aux.C0, PEqualNP.Outside.L_meta_146169_aux.fan, by decide, by decide +kernel⟩
