import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169057_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169057_aux

theorem PEqualNP.Outside.L_meta_169057 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374954696067576816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_169057_aux.C0, PEqualNP.Outside.L_meta_169057_aux.fan, by decide, by decide +kernel⟩
