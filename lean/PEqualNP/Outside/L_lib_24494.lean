import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24494

open Classical in

theorem ie {α ι : Type*} [Fintype α] [DecidableEq ι] (A : ι → α → Prop) (K : Finset ι) :
    ∀ (P : α → Prop),
    ((Finset.univ.filter (fun x => P x ∧ ∀ i ∈ K, ¬ A i x)).card : ℤ) =
    ∑ T ∈ K.powerset, (-1 : ℤ) ^ T.card * ((Finset.univ.filter (fun x => P x ∧ ∀ i ∈ T, A i x)).card : ℤ) := by
  classical
  induction K using Finset.induction_on with
  | empty => intro P; simp
  | @insert a K ha ih =>
    intro P
    rw [Finset.sum_powerset_insert ha]
    have split : ((Finset.univ.filter (fun x => P x ∧ ∀ i ∈ K, ¬ A i x)).card : ℤ) =
        ((Finset.univ.filter (fun x => P x ∧ ∀ i ∈ insert a K, ¬ A i x)).card : ℤ) +
        ((Finset.univ.filter (fun x => (P x ∧ A a x) ∧ ∀ i ∈ K, ¬ A i x)).card : ℤ) := by
      rw [← Nat.cast_add, ← Finset.card_union_of_disjoint]
      · congr 2
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_insert,
          forall_eq_or_imp]
        tauto
      · rw [Finset.disjoint_filter]
        intro x _ h1 h2
        exact h1.2 a (Finset.mem_insert_self a K) h2.1.2
    have hsec : ∑ T ∈ K.powerset, (-1 : ℤ) ^ (insert a T).card *
          ((Finset.univ.filter (fun x => P x ∧ ∀ i ∈ insert a T, A i x)).card : ℤ) =
        -∑ T ∈ K.powerset, (-1 : ℤ) ^ T.card *
          ((Finset.univ.filter (fun x => (P x ∧ A a x) ∧ ∀ i ∈ T, A i x)).card : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro T hT
      rw [Finset.card_insert_of_notMem (fun h => ha (Finset.mem_powerset.mp hT h)), pow_succ]
      have : Finset.univ.filter (fun x => P x ∧ ∀ i ∈ insert a T, A i x) =
          Finset.univ.filter (fun x => (P x ∧ A a x) ∧ ∀ i ∈ T, A i x) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, forall_eq_or_imp]
        tauto
      rw [this]
      ring
    have h3 : ((Finset.univ.filter (fun x => (P x ∧ A a x) ∧ ∀ i ∈ K, ¬ A i x)).card : ℤ) =
        ∑ T ∈ K.powerset, (-1 : ℤ) ^ T.card *
          ((Finset.univ.filter (fun x => (P x ∧ A a x) ∧ ∀ i ∈ T, A i x)).card : ℤ) := by
      convert ih (fun x => P x ∧ A a x)
    have h4 := ih P
    rw [hsec]
    convert (by linarith [split, h3] : ((Finset.univ.filter (fun x => P x ∧ ∀ i ∈ insert a K, ¬ A i x)).card : ℤ) =
      ((Finset.univ.filter (fun x => P x ∧ ∀ i ∈ K, ¬ A i x)).card : ℤ) + -∑ T ∈ K.powerset, (-1 : ℤ) ^ T.card *
          ((Finset.univ.filter (fun x => (P x ∧ A a x) ∧ ∀ i ∈ T, A i x)).card : ℤ)) using 2
    exact h4.symm

end PEqualNP.Outside.L_lib_24494

theorem PEqualNP.Outside.L_lib_24494 : (
  ∀ (n m : ℕ) (tri : Fin m → Fin 3 → Fin n) (K : Finset (Fin m)),
    ((Finset.univ.filter (fun x : Fin n → Bool =>
        (∀ i, xor (xor (x (tri i 0)) (x (tri i 1))) (x (tri i 2)) = true) ∧
        ∀ i ∈ K, ¬ ∀ j, x (tri i j) = true)).card : ℤ) =
    ∑ T ∈ K.powerset, (-1 : ℤ) ^ T.card *
      ((Finset.univ.filter (fun x : Fin n → Bool =>
        (∀ i, xor (xor (x (tri i 0)) (x (tri i 1))) (x (tri i 2)) = true) ∧
        ∀ i ∈ T, ∀ j, x (tri i j) = true)).card : ℤ)
  ) := by
  intro n m tri K
  convert PEqualNP.Outside.L_lib_24494.ie (fun i (x : Fin n → Bool) => ∀ j, x (tri i j) = true) K
    (fun x => ∀ i, xor (xor (x (tri i 0)) (x (tri i 1))) (x (tri i 2)) = true)
