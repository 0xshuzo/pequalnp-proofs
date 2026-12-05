import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150339_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150339_aux

theorem PEqualNP.Outside.L_meta_150339 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15408465644963093981 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_150339_aux.C0, PEqualNP.Outside.L_meta_150339_aux.fan, by decide, by decide +kernel⟩
