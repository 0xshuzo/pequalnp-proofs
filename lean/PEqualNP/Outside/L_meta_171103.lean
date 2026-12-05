import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171103_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [9, 6]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 2]⟩, ⟨.or, [12, 5]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171103_aux

theorem PEqualNP.Outside.L_meta_171103 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069417730048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_171103_aux.C0, PEqualNP.Outside.L_meta_171103_aux.fan, by decide, by decide +kernel⟩
