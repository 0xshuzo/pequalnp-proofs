import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156410_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [4, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156410_aux

theorem PEqualNP.Outside.L_meta_156410 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909327753779216384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_156410_aux.C0, PEqualNP.Outside.L_meta_156410_aux.fan, by decide, by decide +kernel⟩
