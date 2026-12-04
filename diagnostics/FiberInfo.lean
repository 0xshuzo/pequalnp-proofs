import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9755_aux.FiberInfo

/-- On one selector fiber, distinct residual Boolean functions must give
different local codes, even when the contextual part of the decoder is arbitrary. -/
theorem local_codes {n t : Nat} {C : Type} (target : Fin n → C → Bool)
    (code : Fin n → Fin t → Bool) (decode : (Fin t → Bool) → C → Bool)
    (works : ∀ i c, decode (code i) c = target i c)
    (distinguish : ∀ i j, i ≠ j → ∃ c, target i c ≠ target j c) : n ≤ 2 ^ t := by
  have inj : Function.Injective code := by
    intro i j eq
    by_contra ne
    obtain ⟨c,h⟩ := distinguish i j ne
    exact h (by rw [← works i c, ← works j c, eq])
  have le := Fintype.card_le_of_injective code inj
  simpa using le

/-- Outside raw channels are separately necessary when a pair differing on
one coordinate, at fixed local input, is separated by the residual target. -/
theorem outside_reads {I A : Type} [DecidableEq I] (R : Finset I)
    (f : A → (I → Bool) → Bool) (active : A → Prop)
    (agrees : ∀ a, active a → ∀ x y, (∀ i ∈ R, x i = y i) → f a x = f a y)
    (i : I) (w : ∃ a x y, active a ∧ (∀ j, j ≠ i → x j = y j) ∧ f a x ≠ f a y) :
    i ∈ R := by
  by_contra no
  obtain ⟨a,x,y,act,same,diff⟩ := w
  apply diff (agrees a act x y ?_)
  intro j hj
  exact same j (fun eq => no (eq ▸ hj))

/-- If both data cones need eight binary sites, a dedicated four-site
selector plus four-site decoder forces six shared data sites at cap 18. -/
theorem six_shared {I : Type} [DecidableEq I] (A B : Finset I)
    (l : 8 ≤ A.card) (h : 8 ≤ B.card) (cap : (A ∪ B).card + 8 ≤ 18) :
    6 ≤ (A ∩ B).card := by
  have q := Finset.card_union_add_card_inter A B
  omega

end PEqualNP.Outside.L_meta_9755_aux.FiberInfo
