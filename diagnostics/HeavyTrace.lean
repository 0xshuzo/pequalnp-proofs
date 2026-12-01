import Mathlib

namespace HeavyTrace

variable {P L : Type*}
variable (inc : P → L → Bool) (mu : P → L → ℕ)

def heavy (p : P) (l : L) : Prop := 6 ≤ mu p l

theorem symmetry
    (oneWay : ∀ p l q j, inc p j ≠ inc q l → mu p l + mu q j ≤ 11)
    {p q l j} (hp : heavy mu p l) (hq : heavy mu q j) :
    inc p j = inc q l := by
  by_contra h
  have b := oneWay p l q j h
  change 6 ≤ mu p l at hp
  change 6 ≤ mu q j at hq
  omega

def SameTraces (p q : P) : Prop :=
  ∀ j, (∃ z, heavy mu z j) → inc p j = inc q j

theorem sameRowTraces
    (oneWay : ∀ p l q j, inc p j ≠ inc q l → mu p l + mu q j ≤ 11)
    {p q l} (hp : heavy mu p l) (hq : heavy mu q l) :
    SameTraces inc mu p q := by
  intro j hj
  obtain ⟨z,hz⟩ := hj
  exact (symmetry inc mu oneWay hp hz).trans (symmetry inc mu oneWay hq hz).symm

theorem tracePath
    (oneWay : ∀ p l q j, inc p j ≠ inc q l → mu p l + mu q j ≤ 11)
    {p q} (h : Relation.ReflTransGen
        (fun a b : P => ∃ j, heavy mu a j ∧ heavy mu b j) p q) :
    SameTraces inc mu p q := by
  induction h with
  | refl => exact fun _ _ => rfl
  | tail h edge ih =>
    obtain ⟨j,ha,hb⟩ := edge
    intro k hk
    exact (ih k hk).trans (sameRowTraces inc mu oneWay ha hb k hk)

theorem heavyHull
    (conflict : ∀ p l q j, inc p j = true → mu p l + mu q j ≤ 13)
    {p l} (a : ∃ j, 7 ≤ mu p j) (b : ∃ q, 7 ≤ mu q l) :
    inc p l = false := by
  obtain ⟨j,hj⟩ := a
  obtain ⟨q,hq⟩ := b
  cases h : inc p l with
  | false => rfl
  | true =>
    have v := conflict p j q l h
    omega

end HeavyTrace
