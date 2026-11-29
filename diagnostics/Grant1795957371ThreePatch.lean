import PEqualNP.Defs

namespace ThreePatch

def cell : Fin 4 → Fin 3 → Nat :=
  ![![3,5,6], ![3,5,7], ![3,6,7], ![5,6,7]]

def response (r : Fin 4) (output probe : Fin 3) : Bool :=
  (cell r probe).testBit output.val

theorem distinctColumns : ∀ (r : Fin 4) (i j : Fin 3), i ≠ j →
    ∃ p : Fin 3, response r i p ≠ response r j p := by decide +kernel

theorem multipleProbes : ∀ (r : Fin 4) (i : Fin 3),
    ∃ p q : Fin 3, p ≠ q ∧ response r i p = true ∧ response r i q = true := by decide +kernel

/-- Raw signed literals depend on at most one of the three singleton perturbations.
    Sites projecting to constants have no perturbations. Thus after clamping the
    remaining raw inputs, each of the three output columns needs its own binary site. -/
theorem threeSites (r : Fin 4) (gates : Nat) (trace : Fin gates → Fin 3 → Bool)
    (realizes : ∀ i : Fin 3,
      (∀ p q : Fin 3, response r i p = true → response r i q = true → p = q) ∨
      ∃ g : Fin gates, ∀ p, response r i p = trace g p) :
    3 ≤ gates := by
  classical
  have owns (i : Fin 3) : ∃ g : Fin gates, ∀ p, response r i p = trace g p := by
    rcases realizes i with single | owned
    · obtain ⟨p,q,different,hp,hq⟩ := multipleProbes r i
      exact False.elim (different (single p q hp hq))
    · exact owned
  choose site site_spec using owns
  have inj : Function.Injective site := by
    intro i j same
    by_contra unequal
    obtain ⟨p,conflict⟩ := distinctColumns r i j unequal
    exact conflict ((site_spec i p).trans (by rw [same, ← site_spec j p]))
  simpa using Fintype.card_le_of_injective site inj

end ThreePatch
