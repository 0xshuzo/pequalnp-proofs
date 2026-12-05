import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153643_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [5, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153643_aux

theorem PEqualNP.Outside.L_meta_153643 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10304252440098111488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_153643_aux.C0, PEqualNP.Outside.L_meta_153643_aux.fan, by decide, by decide +kernel⟩
