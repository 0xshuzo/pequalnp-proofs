import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153390_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [0]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [7, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153390_aux

theorem PEqualNP.Outside.L_meta_153390 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987103138366462361 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_153390_aux.C0, PEqualNP.Outside.L_meta_153390_aux.fan, by decide, by decide +kernel⟩
