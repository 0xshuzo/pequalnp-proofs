import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150564_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.not, [5]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [6, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150564_aux

theorem PEqualNP.Outside.L_meta_150564 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574427655692329120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_150564_aux.C0, PEqualNP.Outside.L_meta_150564_aux.fan, by decide, by decide +kernel⟩
