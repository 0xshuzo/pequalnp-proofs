import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144584_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [1, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144584_aux

theorem PEqualNP.Outside.L_meta_144584 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395258967591948 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_144584_aux.C0, PEqualNP.Outside.L_meta_144584_aux.fan, by decide, by decide +kernel⟩
