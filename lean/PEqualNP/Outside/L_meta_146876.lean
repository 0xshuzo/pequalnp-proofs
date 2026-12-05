import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146876_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146876_aux

theorem PEqualNP.Outside.L_meta_146876 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072280789651350756 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146876_aux.C0, PEqualNP.Outside.L_meta_146876_aux.fan, by decide, by decide +kernel⟩
