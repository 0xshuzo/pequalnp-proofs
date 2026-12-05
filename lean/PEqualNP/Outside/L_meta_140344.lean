import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140344_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [8, 3]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140344_aux

theorem PEqualNP.Outside.L_meta_140344 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743665687658240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_140344_aux.C0, PEqualNP.Outside.L_meta_140344_aux.fan, by decide, by decide +kernel⟩
