import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149556_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [3]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149556_aux

theorem PEqualNP.Outside.L_meta_149556 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (724809103264647690 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_149556_aux.C0, PEqualNP.Outside.L_meta_149556_aux.fan, by decide, by decide +kernel⟩
