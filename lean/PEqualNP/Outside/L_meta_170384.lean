import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170384_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170384_aux

theorem PEqualNP.Outside.L_meta_170384 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374686548374323215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_170384_aux.C0, PEqualNP.Outside.L_meta_170384_aux.fan, by decide, by decide +kernel⟩
