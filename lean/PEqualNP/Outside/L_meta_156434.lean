import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156434_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [4, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 0]⟩, ⟨.and, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156434_aux

theorem PEqualNP.Outside.L_meta_156434 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (547356672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_156434_aux.C0, PEqualNP.Outside.L_meta_156434_aux.fan, by decide, by decide +kernel⟩
