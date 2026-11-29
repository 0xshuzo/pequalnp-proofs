import PEqualNP.Outside.L_meta_25875

namespace PrivateCone
open Finset PEqualNP.Outside.L_meta_25875.Retained
abbrev V := I 6
def G : V → V → Bool := dot
theorem zero (j : V) : G 0 j = false := by simp [G,dot]
theorem noTwo (S T : Finset V) (a b : V) (ha : a∈S) (hb : b∈S)
    (ha0 : a≠0) (hb0 : b≠0) (hab : a≠b) (ht : T.card≤7)
    (fac : Fact S univ T G (fun _=>false)) : False := by
  obtain ⟨p,q,miss⟩ := fact_misses fac ha hb
  let f : V → Bool := fun _ => false
  have err0 (x : V) : (err G (table f f) univ x).card ≤ 0 := by
    apply Nat.le_of_eq
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro y _ neq
    apply neq
    change G x y = ((G x y != false) != false)
    cases G x y <;> decide
  obtain ⟨j,hj,hjT,x,y⟩ := robust_three (k:=6) (e:=0) (by decide) f f G univ T 0 a b
    ha0.symm hb0.symm hab p q (err0 _) (err0 _) (err0 _) (by
      change 64-64+T.card+0 < 8
      omega)
  apply miss j hj hjT
  rw [zero] at x y
  simpa only [Bool.false_xor,Bool.xor_false] using And.intro x y

theorem atMostOne (S T : Finset V) (zeroFree : 0∉S) (ht : T.card≤7)
    (fac : Fact S univ T G (fun _=>false)) : S.card ≤ 1 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp h
  exact noTwo S T a b ha hb (fun e=>zeroFree (e ▸ ha)) (fun e=>zeroFree (e ▸ hb)) hab ht fac
end PrivateCone
