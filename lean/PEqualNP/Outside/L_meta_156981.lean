import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156981_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [5, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [11, 6]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156981_aux

theorem PEqualNP.Outside.L_meta_156981 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17169109659276996334 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_156981_aux.C0, PEqualNP.Outside.L_meta_156981_aux.fan, by decide, by decide +kernel⟩
