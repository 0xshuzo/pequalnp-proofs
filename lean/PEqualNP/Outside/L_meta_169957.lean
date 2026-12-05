import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169957_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.not, [2]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169957_aux

theorem PEqualNP.Outside.L_meta_169957 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085042174684695050 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_169957_aux.C0, PEqualNP.Outside.L_meta_169957_aux.fan, by decide, by decide +kernel⟩
