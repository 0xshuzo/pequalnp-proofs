import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167144_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 5]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167144_aux

theorem PEqualNP.Outside.L_meta_167144 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23981959214530560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_167144_aux.C0, PEqualNP.Outside.L_meta_167144_aux.fan, by decide, by decide +kernel⟩
