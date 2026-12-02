import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_179.PrivateCube

def fits {I : Type} (p : I → Option Bool) (y : I → Bool) : Prop :=
  ∀ i b, p i = some b → y i = b

def flip {I : Type} [DecidableEq I] (y : I → Bool) (i : I) (j : I) : Bool :=
  if i = j then !(y j) else y j

theorem flip_free {I : Type} [DecidableEq I] {p : I → Option Bool} {y : I → Bool}
    (hy : fits p y) {i : I} (free : p i = none) : fits p (flip y i) := by
  intro j b z
  have ne : i ≠ j := by
    rintro rfl
    rw [free] at z
    contradiction
  simpa [flip,ne] using hy j b z

/-- A rectangle containing the same one-hot word on both boards has fixed
the colliding physical hole throughout both its factors. -/
theorem whole_fibre {I A B : Type} {L : A → I → Bool} {R : B → I → Bool}
    {P : A → Prop} {Q : B → Prop} {a : A} {b : B} {h : I}
    (pa : P a) (qb : Q b)
    (sa : ∀ j, L a j = true ↔ j = h) (sb : ∀ j, R b j = true ↔ j = h)
    (valid : ∀ x y, P x → Q y → ∃ j, L x j = true ∧ R y j = true) :
    (∀x, P x → L x h = true) ∧ (∀y, Q y → R y h = true) := by
  constructor
  · intro x px
    obtain ⟨j,s,t⟩ := valid x b px qb
    exact (sb j).mp t ▸ s
  · intro y qy
    obtain ⟨j,s,t⟩ := valid a y pa qy
    exact (sa j).mp s ▸ t

/-- Every code bit that changes this physical hole is pinned to its value at
the singleton. This applies to unilateral changes of basis of arbitrary width. -/
theorem price_support {I J : Type} [DecidableEq I] {D : (I → Bool) → J → Bool}
    {p : I → Option Bool} {a : I → Bool} {h : J}
    (base : fits p a) (fixed : ∀x, fits p x → D x h = true)
    (i : I) (changes : D (flip a i) h ≠ D a h) : p i = some (a i) := by
  cases e : p i with
  | none =>
    have x := fixed (flip a i) (flip_free base e)
    have y := fixed a base
    exact False.elim (changes (x.trans y.symm))
  | some b =>
    have y := base i b e
    rw [y]

theorem private_rectangle {I J : Type} [DecidableEq I]
    {L R : (I → Bool) → J → Bool} {p q : I → Option Bool} {a b : I → Bool} {h : J}
    (left : fits p a) (right : fits q b)
    (la : ∀j,L a j = true ↔ j = h) (rb : ∀j,R b j = true ↔ j = h)
    (valid : ∀ x y, fits p x → fits q y → ∃ j,L x j = true ∧ R y j = true) :
    (∀i, L (flip a i) h ≠ L a h → p i = some (a i)) ∧
    (∀i, R (flip b i) h ≠ R b h → q i = some (b i)) := by
  have fixed := whole_fibre left right la rb valid
  exact ⟨fun i c => price_support left fixed.1 i c,
    fun i c => price_support right fixed.2 i c⟩

end PEqualNP.Outside.L_pcx_179.PrivateCube
