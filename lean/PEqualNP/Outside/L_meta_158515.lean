import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158515_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [5, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158515_aux

theorem PEqualNP.Outside.L_meta_158515 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069420286039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_158515_aux.C0, PEqualNP.Outside.L_meta_158515_aux.fan, by decide, by decide +kernel⟩
