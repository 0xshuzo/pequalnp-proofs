import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155903_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [3]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155903_aux

theorem PEqualNP.Outside.L_meta_155903 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18086174628459249663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_155903_aux.C0, PEqualNP.Outside.L_meta_155903_aux.fan, by decide, by decide +kernel⟩
