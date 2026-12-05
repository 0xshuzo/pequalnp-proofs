import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157265_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [3, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [9, 7]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157265_aux

theorem PEqualNP.Outside.L_meta_157265 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14767584587843436528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_157265_aux.C0, PEqualNP.Outside.L_meta_157265_aux.fan, by decide, by decide +kernel⟩
