import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152977_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.not, [0]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152977_aux

theorem PEqualNP.Outside.L_meta_152977 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18037191731975334400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_152977_aux.C0, PEqualNP.Outside.L_meta_152977_aux.fan, by decide, by decide +kernel⟩
