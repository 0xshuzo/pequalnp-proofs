import PEqualNP.Defs

namespace MatchingFrontier

/-- Any reachable signature that is pointwise below the actual interface gives a
    sound positive guess. Completeness can always use the actual signature. -/
theorem reachable {X I : Type*} (actual : X → Set I) (suffix : X → Set I → Prop)
    (mono : ∀ x A B, A ⊆ B → suffix x A → suffix x B) (x : X) :
    suffix x (actual x) ↔ ∃ A ∈ Set.range actual, (∀ i∈A, i∈actual x) ∧ suffix x A := by
  constructor
  · intro h
    exact ⟨actual x,⟨x,rfl⟩,fun _ hi => hi,h⟩
  · rintro ⟨A,_,sub,h⟩
    exact mono x A (actual x) sub h

/-- It suffices to cover the minimal accepting signatures of the suffix. -/
theorem cofinal {X I : Type*} (actual : X → Set I) (suffix : X → Set I → Prop)
    (mono : ∀ x A B, A ⊆ B → suffix x A → suffix x B) (bank : Set (Set I))
    (complete : ∀ x, suffix x (actual x) → ∃ A∈bank, A⊆actual x ∧ suffix x A)
    (x : X) : suffix x (actual x) ↔ ∃ A∈bank, (∀ i∈A, i∈actual x) ∧ suffix x A := by
  exact ⟨complete x,fun ⟨A,_,sa,h⟩ => mono x A (actual x) sa h⟩

/-- If a recursive cut uses at most B direct-program calls and raw leaves have
    cost at most S, the entire direct program uses at most S*B^h switched rows. -/
theorem balanced (T : ℕ → ℕ) (S B : ℕ) (start : T 0 ≤ S)
    (split : ∀ h, T (h+1) ≤ B*T h) (h : ℕ) : T h ≤ S*B^h := by
  induction h with
  | zero => simpa using start
  | succ h ih =>
    calc
      T (h+1) ≤ B*T h := split h
      _ ≤ B*(S*B^h) := Nat.mul_le_mul_left _ ih
      _ = S*B^(h+1) := by rw [pow_succ]; ring

end MatchingFrontier
