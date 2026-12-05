import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158710_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [11, 0]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158710_aux

theorem PEqualNP.Outside.L_meta_158710 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650323163397051 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158710_aux.C0, PEqualNP.Outside.L_meta_158710_aux.fan, by decide, by decide +kernel⟩
