import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153026_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153026_aux

theorem PEqualNP.Outside.L_meta_153026 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (280375465148245 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_153026_aux.C0, PEqualNP.Outside.L_meta_153026_aux.fan, by decide, by decide +kernel⟩
