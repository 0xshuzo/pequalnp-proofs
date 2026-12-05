import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159100_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [4]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159100_aux

theorem PEqualNP.Outside.L_meta_159100 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603027744527 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_159100_aux.C0, PEqualNP.Outside.L_meta_159100_aux.fan, by decide, by decide +kernel⟩
