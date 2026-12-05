import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155228_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [6, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155228_aux

theorem PEqualNP.Outside.L_meta_155228 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (280396939984640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_155228_aux.C0, PEqualNP.Outside.L_meta_155228_aux.fan, by decide, by decide +kernel⟩
