import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146968_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.not, [3]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [11, 2]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146968_aux

theorem PEqualNP.Outside.L_meta_146968 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446738575898767600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_146968_aux.C0, PEqualNP.Outside.L_meta_146968_aux.fan, by decide, by decide +kernel⟩
