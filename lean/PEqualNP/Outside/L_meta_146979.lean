import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146979_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146979_aux

theorem PEqualNP.Outside.L_meta_146979 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446647905096804488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146979_aux.C0, PEqualNP.Outside.L_meta_146979_aux.fan, by decide, by decide +kernel⟩
