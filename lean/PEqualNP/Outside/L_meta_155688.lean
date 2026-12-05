import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155688_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [1, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 5]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155688_aux

theorem PEqualNP.Outside.L_meta_155688 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069423532168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_155688_aux.C0, PEqualNP.Outside.L_meta_155688_aux.fan, by decide, by decide +kernel⟩
