import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156077_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [1]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [8, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156077_aux

theorem PEqualNP.Outside.L_meta_156077 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744022169940211 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_156077_aux.C0, PEqualNP.Outside.L_meta_156077_aux.fan, by decide, by decide +kernel⟩
