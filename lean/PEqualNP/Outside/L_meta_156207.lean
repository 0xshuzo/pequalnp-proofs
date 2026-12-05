import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156207_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [9]⟩, ⟨.or, [3, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156207_aux

theorem PEqualNP.Outside.L_meta_156207 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967748473192447 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_156207_aux.C0, PEqualNP.Outside.L_meta_156207_aux.fan, by decide, by decide +kernel⟩
