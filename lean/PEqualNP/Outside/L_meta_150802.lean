import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150802_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150802_aux

theorem PEqualNP.Outside.L_meta_150802 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374874129644956330 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_150802_aux.C0, PEqualNP.Outside.L_meta_150802_aux.fan, by decide, by decide +kernel⟩
