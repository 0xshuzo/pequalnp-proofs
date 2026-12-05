import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151722_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 4]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151722_aux

theorem PEqualNP.Outside.L_meta_151722 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446567383049920332 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_151722_aux.C0, PEqualNP.Outside.L_meta_151722_aux.fan, by decide, by decide +kernel⟩
