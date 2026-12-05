import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155995_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [0]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [8, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155995_aux

theorem PEqualNP.Outside.L_meta_155995 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374779942454886400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_155995_aux.C0, PEqualNP.Outside.L_meta_155995_aux.fan, by decide, by decide +kernel⟩
