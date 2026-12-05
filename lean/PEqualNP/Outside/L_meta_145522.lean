import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145522_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [10, 1]⟩, ⟨.not, [11]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [13, 0]⟩], 14⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145522_aux

theorem PEqualNP.Outside.L_meta_145522 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382473034666 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  exact ⟨PEqualNP.Outside.L_meta_145522_aux.C0, PEqualNP.Outside.L_meta_145522_aux.fan, by decide, by decide +kernel⟩
