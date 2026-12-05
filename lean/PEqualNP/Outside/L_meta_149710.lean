import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149710_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 4]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149710_aux

theorem PEqualNP.Outside.L_meta_149710 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8646629813869543424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_149710_aux.C0, PEqualNP.Outside.L_meta_149710_aux.fan, by decide, by decide +kernel⟩
