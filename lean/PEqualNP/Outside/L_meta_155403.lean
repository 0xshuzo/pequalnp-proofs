import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155403_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [0]⟩, ⟨.and, [1, 8]⟩, ⟨.not, [4]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [7, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155403_aux

theorem PEqualNP.Outside.L_meta_155403 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069667245903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_155403_aux.C0, PEqualNP.Outside.L_meta_155403_aux.fan, by decide, by decide +kernel⟩
