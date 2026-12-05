import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166678_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.not, [1]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [0]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [4, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166678_aux

theorem PEqualNP.Outside.L_meta_166678 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148820870530269184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_166678_aux.C0, PEqualNP.Outside.L_meta_166678_aux.fan, by decide, by decide +kernel⟩
