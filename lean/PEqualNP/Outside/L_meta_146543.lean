import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146543_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [2]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146543_aux

theorem PEqualNP.Outside.L_meta_146543 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723672160828194815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146543_aux.C0, PEqualNP.Outside.L_meta_146543_aux.fan, by decide, by decide +kernel⟩
