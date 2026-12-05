import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158128_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.not, [6]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [11, 0]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158128_aux

theorem PEqualNP.Outside.L_meta_158128 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072282374143 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158128_aux.C0, PEqualNP.Outside.L_meta_158128_aux.fan, by decide, by decide +kernel⟩
