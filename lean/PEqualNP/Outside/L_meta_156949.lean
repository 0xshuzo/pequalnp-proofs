import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156949_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [7, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156949_aux

theorem PEqualNP.Outside.L_meta_156949 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073703976618 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_156949_aux.C0, PEqualNP.Outside.L_meta_156949_aux.fan, by decide, by decide +kernel⟩
