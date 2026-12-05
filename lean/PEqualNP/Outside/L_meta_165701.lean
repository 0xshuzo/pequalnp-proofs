import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165701_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165701_aux

theorem PEqualNP.Outside.L_meta_165701 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16140725142098501631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165701_aux.C0, PEqualNP.Outside.L_meta_165701_aux.fan, by decide, by decide +kernel⟩

