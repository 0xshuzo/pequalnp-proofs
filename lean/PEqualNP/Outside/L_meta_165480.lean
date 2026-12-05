import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165480_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 3]⟩, ⟨.and, [11, 8]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165480_aux

theorem PEqualNP.Outside.L_meta_165480 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (360292368320037888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165480_aux.C0, PEqualNP.Outside.L_meta_165480_aux.fan, by decide, by decide +kernel⟩
