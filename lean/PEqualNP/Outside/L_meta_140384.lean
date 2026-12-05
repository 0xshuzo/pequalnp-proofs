import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140384_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 1]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140384_aux

theorem PEqualNP.Outside.L_meta_140384 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771750701826559487 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_140384_aux.C0, PEqualNP.Outside.L_meta_140384_aux.fan, by decide, by decide +kernel⟩
