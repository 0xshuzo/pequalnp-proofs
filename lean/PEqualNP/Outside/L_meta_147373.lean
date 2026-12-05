import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147373_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147373_aux

theorem PEqualNP.Outside.L_meta_147373 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (187466732579456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_147373_aux.C0, PEqualNP.Outside.L_meta_147373_aux.fan, by decide, by decide +kernel⟩
