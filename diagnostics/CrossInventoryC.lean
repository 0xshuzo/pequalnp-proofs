import Mathlib
namespace CrossInventory
open Finset
open scoped BigOperators
variable {P L I : Type*} [DecidableEq P] [DecidableEq L] [DecidableEq I]

theorem localBound (p : I → P) (l : I → L)
    (pi : Function.Injective p) (li : Function.Injective l)
    (s : Finset I) (light : Finset (P × L))
    (cross : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (p i,l j) ∈ light) :
    2*s.card ≤ 2+light.card := by
  have bound : s.offDiag.card ≤ light.card := by
    apply Finset.card_le_card_of_injOn (fun a : I × I => (p a.1,l a.2))
    · intro a ha
      obtain ⟨hl,hr,hd⟩ := Finset.mem_offDiag.mp ha
      exact cross _ hl _ hr hd
    · intro a ha b hb eq
      exact Prod.ext (pi (congrArg Prod.fst eq)) (li (congrArg Prod.snd eq))
  have form : s.offDiag.card = s.card * (s.card - 1) := by
    rw [Finset.offDiag_card,Nat.mul_sub,Nat.mul_one]
  rw [form] at bound
  cases hs : s.card with
  | zero => omega
  | succ n =>
    rw [hs] at bound
    simp only [Nat.succ_sub_one] at bound
    cases n with
    | zero => omega
    | succ k =>
      change (k+2)*(k+1) ≤ light.card at bound
      change 2*(k+2) ≤ 2+light.card
      nlinarith only [bound, Nat.zero_le k, Nat.zero_le (k*k)]

abbrev Pair17 := {z : Fin 17 × Fin 17 // z.1 < z.2}

theorem acrossPairs (p : I → P) (l : I → L)
    (pi : Function.Injective p) (li : Function.Injective l)
    (seen : Pair17 → Finset I) (light : Pair17 → Finset (P × L))
    (cross : ∀ z, ∀ i ∈ seen z, ∀ j ∈ seen z, i ≠ j → (p i,l j) ∈ light z) :
    2*(∑ z, (seen z).card) ≤ 272 + ∑ z, (light z).card := by
  have all := Finset.sum_le_sum (s := (univ : Finset Pair17))
    (fun z _ => localBound p l pi li (seen z) (light z) (cross z))
  have card : Fintype.card Pair17 = 136 := by decide +kernel
  simpa [Finset.mul_sum,Finset.sum_add_distrib,card] using all

def held (A : Fin 17 → Finset P) (B : Fin 17 → Finset L)
    (z : Pair17) (x : P × L) : Prop :=
  x.1 ∈ A z.val.1 ∧ x.1 ∈ A z.val.2 ∧ x.2 ∈ B z.val.1 ∧ x.2 ∈ B z.val.2

theorem physical [Fintype I] (p : I → P) (l : I → L)
    (pi : Function.Injective p) (li : Function.Injective l)
    (A : Fin 17 → Finset P) (B : Fin 17 → Finset L) (light : Finset (P × L))
    (small : ∀ z i j, i ≠ j → held A B z (p i,l i) → held A B z (p j,l j) →
      (p i,l j) ∈ light) :
    let seen := fun (z : Pair17) => univ.filter (fun i : I => p i ∈ A z.val.1 ∧ p i ∈ A z.val.2 ∧
      l i ∈ B z.val.1 ∧ l i ∈ B z.val.2)
    2*(∑ z : Pair17, (seen z).card) ≤ 272 + ∑ z : Pair17,
      (light.filter (fun x => x.1 ∈ A z.val.1 ∧ x.1 ∈ A z.val.2 ∧
        x.2 ∈ B z.val.1 ∧ x.2 ∈ B z.val.2)).card := by
  dsimp only
  apply acrossPairs p l pi li
  intro z i hi j hj ne
  have a := (Finset.mem_filter.mp hi).2
  have b := (Finset.mem_filter.mp hj).2
  exact Finset.mem_filter.mpr ⟨small z i j ne a b, a.1, a.2.1, b.2.2.1, b.2.2.2⟩

end CrossInventory
