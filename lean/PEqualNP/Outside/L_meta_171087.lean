import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171087_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [0, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171087_aux

theorem PEqualNP.Outside.L_meta_171087 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216960843685228202 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_171087_aux.C0, PEqualNP.Outside.L_meta_171087_aux.fan, by decide, by decide +kernel⟩
