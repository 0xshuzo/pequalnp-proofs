import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169343_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169343_aux

theorem PEqualNP.Outside.L_meta_169343 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18413247821328744277 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_169343_aux.C0, PEqualNP.Outside.L_meta_169343_aux.fan, by decide, by decide +kernel⟩
