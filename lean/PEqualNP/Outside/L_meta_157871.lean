import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157871_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.not, [0]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [6, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157871_aux

theorem PEqualNP.Outside.L_meta_157871 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1157442696420261888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_157871_aux.C0, PEqualNP.Outside.L_meta_157871_aux.fan, by decide, by decide +kernel⟩
