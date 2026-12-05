import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153233_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [2]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153233_aux

theorem PEqualNP.Outside.L_meta_153233 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12587190073252678796 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_153233_aux.C0, PEqualNP.Outside.L_meta_153233_aux.fan, by decide, by decide +kernel⟩
