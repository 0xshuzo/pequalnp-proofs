import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150213_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [5, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150213_aux

theorem PEqualNP.Outside.L_meta_150213 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073692695756 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_150213_aux.C0, PEqualNP.Outside.L_meta_150213_aux.fan, by decide, by decide +kernel⟩
