import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152512_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152512_aux

theorem PEqualNP.Outside.L_meta_152512 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216979826587271150 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_152512_aux.C0, PEqualNP.Outside.L_meta_152512_aux.fan, by decide, by decide +kernel⟩
