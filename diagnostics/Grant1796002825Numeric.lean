import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18963

theorem residual {A B U s : ℕ} {D : Finset (Fin 13)} {loss : Fin 13 → ℕ}
    (account : 52 + A + B ≤ s + U + 1)
    (small : B ≤ 3 → 64 ≤ s) (each : ∀ d ∈ D, 13 ≤ A + loss d)
    (avg : ∃ d ∈ D, 4 * loss d ≤ U)
    (posted : s ≤ 63 → 4 ≤ B → 4 ≤ U → (∀ d ∈ D, B < U + loss d) → 13+U ≤ A+B) :
    64 ≤ s := by
  by_contra! hs
  have hc : s ≤ 63 := by omega
  have hb : 4 ≤ B := by
    by_contra! h
    have := small (by omega)
    omega
  have hu : 4 ≤ U := by
    by_contra! h
    obtain ⟨d, hd, hav⟩ := avg
    have := each d hd
    omega
  have hstrict : ∀ d ∈ D, B < U + loss d := by
    intro d hd
    have := each d hd
    omega
  have := posted hc hb hu hstrict
  omega

end PEqualNP.Outside.L_meta_18963
