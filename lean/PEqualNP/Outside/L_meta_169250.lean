import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169250_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.not, [2]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [4]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169250_aux

theorem PEqualNP.Outside.L_meta_169250 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281473629269935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_169250_aux.C0, PEqualNP.Outside.L_meta_169250_aux.fan, by decide, by decide +kernel⟩
