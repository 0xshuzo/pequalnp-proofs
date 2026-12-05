import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150742_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 3]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150742_aux

theorem PEqualNP.Outside.L_meta_150742 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158698419739207680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_150742_aux.C0, PEqualNP.Outside.L_meta_150742_aux.fan, by decide, by decide +kernel⟩
