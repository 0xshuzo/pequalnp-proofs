import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147452_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [5]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147452_aux

theorem PEqualNP.Outside.L_meta_147452 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868068828377779212 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_147452_aux.C0, PEqualNP.Outside.L_meta_147452_aux.fan, by decide, by decide +kernel⟩
