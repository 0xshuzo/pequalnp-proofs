import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153802_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [4]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [5, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153802_aux

theorem PEqualNP.Outside.L_meta_153802 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073423204271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_153802_aux.C0, PEqualNP.Outside.L_meta_153802_aux.fan, by decide, by decide +kernel⟩
