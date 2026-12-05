import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146954_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [11, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [13, 12]⟩], 14⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146954_aux

theorem PEqualNP.Outside.L_meta_146954 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446741728657407453 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  exact ⟨PEqualNP.Outside.L_meta_146954_aux.C0, PEqualNP.Outside.L_meta_146954_aux.fan, by decide, by decide +kernel⟩
