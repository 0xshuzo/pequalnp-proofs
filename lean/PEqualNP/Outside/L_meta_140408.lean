import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140408_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [4]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140408_aux

theorem PEqualNP.Outside.L_meta_140408 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6149102339065118719 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_140408_aux.C0, PEqualNP.Outside.L_meta_140408_aux.fan, by decide, by decide +kernel⟩
