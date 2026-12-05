import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154704_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 3]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154704_aux

theorem PEqualNP.Outside.L_meta_154704 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967684048682752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_154704_aux.C0, PEqualNP.Outside.L_meta_154704_aux.fan, by decide, by decide +kernel⟩
