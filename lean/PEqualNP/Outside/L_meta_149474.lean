import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149474_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [12, 11]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149474_aux

theorem PEqualNP.Outside.L_meta_149474 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743124521778979 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_149474_aux.C0, PEqualNP.Outside.L_meta_149474_aux.fan, by decide, by decide +kernel⟩
