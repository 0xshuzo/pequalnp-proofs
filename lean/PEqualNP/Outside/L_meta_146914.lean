import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146914_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [10, 4]⟩, ⟨.and, [11, 3]⟩, ⟨.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146914_aux

theorem PEqualNP.Outside.L_meta_146914 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4971973988617027583 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_146914_aux.C0, PEqualNP.Outside.L_meta_146914_aux.fan, by decide, by decide +kernel⟩
