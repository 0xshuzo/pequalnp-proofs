import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166524_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [11, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166524_aux

theorem PEqualNP.Outside.L_meta_166524 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13546827678844120814 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_166524_aux.C0, PEqualNP.Outside.L_meta_166524_aux.fan, by decide, by decide +kernel⟩
