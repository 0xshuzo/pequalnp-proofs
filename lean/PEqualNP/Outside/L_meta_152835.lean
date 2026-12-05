import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152835_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152835_aux

theorem PEqualNP.Outside.L_meta_152835 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085089346639364096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_152835_aux.C0, PEqualNP.Outside.L_meta_152835_aux.fan, by decide, by decide +kernel⟩
