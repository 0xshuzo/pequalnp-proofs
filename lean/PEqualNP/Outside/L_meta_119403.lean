import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_119403_aux

def cube : Nat → (List Bool → Nat) → Nat
  | 0, f => f []
  | n+1, f => cube n (fun xs => f (true :: xs)) + cube n (fun xs => f (false :: xs))

theorem cube_eq (n : Nat) (f : List Bool → Nat) :
    cube n f = ∑ x : Fin n → Bool, f (List.ofFn x) := by
  induction n generalizing f with
  | zero => simp [cube]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
    rw [← e.sum_comp (fun x => f (List.ofFn x)), Fintype.sum_prod_type, Fintype.sum_bool]
    simp [cube, ih, e, Fin.consEquiv]

theorem cube_split (a b : Nat) (f : List Bool → Nat) :
    cube (a+b) f = cube a (fun xs => cube b (fun ys => f (xs ++ ys))) := by
  induction a generalizing f with
  | zero => simp [cube]
  | succ a ih => simp only [Nat.succ_add, cube, ih, List.cons_append]

private def deg (xs : List Bool) (a : Fin 6) : Nat := (Finset.univ.filter (fun b : Fin 6 => b ≠ a ∧ xs.getD (max (a : ℕ) (b : ℕ) * (max (a : ℕ) (b : ℕ) - 1) / 2 + min (a : ℕ) (b : ℕ)) false = true)).card
private abbrev free (xs : List Bool) : Prop := ¬ (∃ S : Finset (Fin 6), S.card = 4 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → xs.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)
private def weight (xs : List Bool) : Nat :=
  if xs.count true = 7 then
    if ∀ a : Fin 6, deg xs a ≠ 2 then
      if ¬ (∃ S : Finset (Fin 6), S.card = 4 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → xs.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) then 1 else 0
    else 0
  else 0
private lemma match_weight (xs : List Bool) : (if (
    xs.count true = 7 ∧
    ¬ (∃ S : Finset (Fin 6), S.card = 4 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → xs.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ∧
    ∀ a : Fin 6, (Finset.univ.filter (fun b : Fin 6 => b ≠ a ∧ xs.getD (max (a : ℕ) (b : ℕ) * (max (a : ℕ) (b : ℕ) - 1) / 2 + min (a : ℕ) (b : ℕ)) false = true)).card ≤ 1 ∨ 3 ≤ (Finset.univ.filter (fun b : Fin 6 => b ≠ a ∧ xs.getD (max (a : ℕ) (b : ℕ) * (max (a : ℕ) (b : ℕ) - 1) / 2 + min (a : ℕ) (b : ℕ)) false = true)).card) then 1 else 0) = weight xs := by
  let P := ∀ a : Fin 6, deg xs a ≤ 1 ∨ 3 ≤ deg xs a
  letI : Decidable P := inferInstanceAs (Decidable (∀ a : Fin 6, deg xs a ≤ 1 ∨ 3 ≤ deg xs a))
  change (if xs.count true = 7 ∧ free xs ∧ P then 1 else 0) = _
  have hp : P ↔ ∀ a : Fin 6, deg xs a ≠ 2 := by
    constructor
    · intro h a
      have ha := h a
      omega
    · intro h a
      have ha := h a
      omega
  by_cases q : ∀ a : Fin 6, deg xs a ≠ 2
  · have h := hp.mpr q
    by_cases e : xs.count true = 7 <;> simp [e, q, h, weight, free]
  · have h : ¬ P := fun t => q (hp.mp t)
    by_cases e : xs.count true = 7 <;> simp [e, q, h, weight, free]

private abbrev goodDeg (xs : List Bool) : Prop :=
  ((if (xs.getD 0 false) = true then 1 else 0) + (if (xs.getD 1 false) = true then 1 else 0) + (if (xs.getD 3 false) = true then 1 else 0) + (if (xs.getD 6 false) = true then 1 else 0) + (if (xs.getD 10 false) = true then 1 else 0) : Nat) ≠ 2 ∧
  ((if (xs.getD 0 false) = true then 1 else 0) + (if (xs.getD 2 false) = true then 1 else 0) + (if (xs.getD 4 false) = true then 1 else 0) + (if (xs.getD 7 false) = true then 1 else 0) + (if (xs.getD 11 false) = true then 1 else 0) : Nat) ≠ 2 ∧
  ((if (xs.getD 1 false) = true then 1 else 0) + (if (xs.getD 2 false) = true then 1 else 0) + (if (xs.getD 5 false) = true then 1 else 0) + (if (xs.getD 8 false) = true then 1 else 0) + (if (xs.getD 12 false) = true then 1 else 0) : Nat) ≠ 2 ∧
  ((if (xs.getD 3 false) = true then 1 else 0) + (if (xs.getD 4 false) = true then 1 else 0) + (if (xs.getD 5 false) = true then 1 else 0) + (if (xs.getD 9 false) = true then 1 else 0) + (if (xs.getD 13 false) = true then 1 else 0) : Nat) ≠ 2 ∧
  ((if (xs.getD 6 false) = true then 1 else 0) + (if (xs.getD 7 false) = true then 1 else 0) + (if (xs.getD 8 false) = true then 1 else 0) + (if (xs.getD 9 false) = true then 1 else 0) + (if (xs.getD 14 false) = true then 1 else 0) : Nat) ≠ 2 ∧
  ((if (xs.getD 10 false) = true then 1 else 0) + (if (xs.getD 11 false) = true then 1 else 0) + (if (xs.getD 12 false) = true then 1 else 0) + (if (xs.getD 13 false) = true then 1 else 0) + (if (xs.getD 14 false) = true then 1 else 0) : Nat) ≠ 2
private abbrev noK (xs : List Bool) : Prop := ¬ (((xs.getD 0 false) = true ∧ (xs.getD 1 false) = true ∧ (xs.getD 3 false) = true ∧ (xs.getD 2 false) = true ∧ (xs.getD 4 false) = true ∧ (xs.getD 5 false) = true) ∨ ((xs.getD 0 false) = true ∧ (xs.getD 1 false) = true ∧ (xs.getD 6 false) = true ∧ (xs.getD 2 false) = true ∧ (xs.getD 7 false) = true ∧ (xs.getD 8 false) = true) ∨ ((xs.getD 0 false) = true ∧ (xs.getD 1 false) = true ∧ (xs.getD 10 false) = true ∧ (xs.getD 2 false) = true ∧ (xs.getD 11 false) = true ∧ (xs.getD 12 false) = true) ∨ ((xs.getD 0 false) = true ∧ (xs.getD 3 false) = true ∧ (xs.getD 6 false) = true ∧ (xs.getD 4 false) = true ∧ (xs.getD 7 false) = true ∧ (xs.getD 9 false) = true) ∨ ((xs.getD 0 false) = true ∧ (xs.getD 3 false) = true ∧ (xs.getD 10 false) = true ∧ (xs.getD 4 false) = true ∧ (xs.getD 11 false) = true ∧ (xs.getD 13 false) = true) ∨ ((xs.getD 0 false) = true ∧ (xs.getD 6 false) = true ∧ (xs.getD 10 false) = true ∧ (xs.getD 7 false) = true ∧ (xs.getD 11 false) = true ∧ (xs.getD 14 false) = true) ∨ ((xs.getD 1 false) = true ∧ (xs.getD 3 false) = true ∧ (xs.getD 6 false) = true ∧ (xs.getD 5 false) = true ∧ (xs.getD 8 false) = true ∧ (xs.getD 9 false) = true) ∨ ((xs.getD 1 false) = true ∧ (xs.getD 3 false) = true ∧ (xs.getD 10 false) = true ∧ (xs.getD 5 false) = true ∧ (xs.getD 12 false) = true ∧ (xs.getD 13 false) = true) ∨ ((xs.getD 1 false) = true ∧ (xs.getD 6 false) = true ∧ (xs.getD 10 false) = true ∧ (xs.getD 8 false) = true ∧ (xs.getD 12 false) = true ∧ (xs.getD 14 false) = true) ∨ ((xs.getD 3 false) = true ∧ (xs.getD 6 false) = true ∧ (xs.getD 10 false) = true ∧ (xs.getD 9 false) = true ∧ (xs.getD 13 false) = true ∧ (xs.getD 14 false) = true) ∨ ((xs.getD 2 false) = true ∧ (xs.getD 4 false) = true ∧ (xs.getD 7 false) = true ∧ (xs.getD 5 false) = true ∧ (xs.getD 8 false) = true ∧ (xs.getD 9 false) = true) ∨ ((xs.getD 2 false) = true ∧ (xs.getD 4 false) = true ∧ (xs.getD 11 false) = true ∧ (xs.getD 5 false) = true ∧ (xs.getD 12 false) = true ∧ (xs.getD 13 false) = true) ∨ ((xs.getD 2 false) = true ∧ (xs.getD 7 false) = true ∧ (xs.getD 11 false) = true ∧ (xs.getD 8 false) = true ∧ (xs.getD 12 false) = true ∧ (xs.getD 14 false) = true) ∨ ((xs.getD 4 false) = true ∧ (xs.getD 7 false) = true ∧ (xs.getD 11 false) = true ∧ (xs.getD 9 false) = true ∧ (xs.getD 13 false) = true ∧ (xs.getD 14 false) = true) ∨ ((xs.getD 5 false) = true ∧ (xs.getD 8 false) = true ∧ (xs.getD 12 false) = true ∧ (xs.getD 9 false) = true ∧ (xs.getD 13 false) = true ∧ (xs.getD 14 false) = true))

private theorem small_deg (xs : List Bool) :
    (∀ a : Fin 6, deg xs a ≠ 2) ↔ goodDeg xs := by
  have rep (a : Fin 6) : deg xs a = ∑ b : Fin 6, if b ≠ a ∧ xs.getD (max (a : ℕ) (b : ℕ) * (max (a : ℕ) (b : ℕ) - 1) / 2 + min (a : ℕ) (b : ℕ)) false = true then (1:Nat) else 0 :=
    (Finset.sum_boole (R := Nat) _ Finset.univ).symm
  simp only [rep, Fin.forall_fin_succ, Fin.sum_univ_succ, goodDeg]
  norm_num [Fin.val_succ, Nat.add_assoc]

private theorem small_free (xs : List Bool) : free xs ↔ noK xs := by
  let G := fun (S : Finset (Fin 6)) => ∀ i ∈ S, ∀ j ∈ S, (i:Nat) < (j:Nat) → xs.getD ((j:Nat)*((j:Nat)-1)/2+(i:Nat)) false = true
  have list4 : (Finset.univ.filter (fun S : Finset (Fin 6) => S.card = 4)) = {({0,1,2,3} : Finset (Fin 6)),({0,1,2,4} : Finset (Fin 6)),({0,1,2,5} : Finset (Fin 6)),({0,1,3,4} : Finset (Fin 6)),({0,1,3,5} : Finset (Fin 6)),({0,1,4,5} : Finset (Fin 6)),({0,2,3,4} : Finset (Fin 6)),({0,2,3,5} : Finset (Fin 6)),({0,2,4,5} : Finset (Fin 6)),({0,3,4,5} : Finset (Fin 6)),({1,2,3,4} : Finset (Fin 6)),({1,2,3,5} : Finset (Fin 6)),({1,2,4,5} : Finset (Fin 6)),({1,3,4,5} : Finset (Fin 6)),({2,3,4,5} : Finset (Fin 6))} := by decide
  have h : free xs ↔ ¬ ∃ S ∈ (Finset.univ.filter (fun S : Finset (Fin 6) => S.card = 4)), G S := by simp [free,G]
  rw [h,list4]
  simp only [Finset.exists_mem_insert, Finset.mem_singleton, exists_eq_left, G, Finset.forall_mem_insert, forall_eq, noK]
  norm_num

private def quickFree (xs : List Bool) : Bool := !(((xs.getD 0 false) && (xs.getD 1 false) && (xs.getD 3 false) && (xs.getD 2 false) && (xs.getD 4 false) && (xs.getD 5 false)) || ((xs.getD 0 false) && (xs.getD 1 false) && (xs.getD 6 false) && (xs.getD 2 false) && (xs.getD 7 false) && (xs.getD 8 false)) || ((xs.getD 0 false) && (xs.getD 1 false) && (xs.getD 10 false) && (xs.getD 2 false) && (xs.getD 11 false) && (xs.getD 12 false)) || ((xs.getD 0 false) && (xs.getD 3 false) && (xs.getD 6 false) && (xs.getD 4 false) && (xs.getD 7 false) && (xs.getD 9 false)) || ((xs.getD 0 false) && (xs.getD 3 false) && (xs.getD 10 false) && (xs.getD 4 false) && (xs.getD 11 false) && (xs.getD 13 false)) || ((xs.getD 0 false) && (xs.getD 6 false) && (xs.getD 10 false) && (xs.getD 7 false) && (xs.getD 11 false) && (xs.getD 14 false)) || ((xs.getD 1 false) && (xs.getD 3 false) && (xs.getD 6 false) && (xs.getD 5 false) && (xs.getD 8 false) && (xs.getD 9 false)) || ((xs.getD 1 false) && (xs.getD 3 false) && (xs.getD 10 false) && (xs.getD 5 false) && (xs.getD 12 false) && (xs.getD 13 false)) || ((xs.getD 1 false) && (xs.getD 6 false) && (xs.getD 10 false) && (xs.getD 8 false) && (xs.getD 12 false) && (xs.getD 14 false)) || ((xs.getD 3 false) && (xs.getD 6 false) && (xs.getD 10 false) && (xs.getD 9 false) && (xs.getD 13 false) && (xs.getD 14 false)) || ((xs.getD 2 false) && (xs.getD 4 false) && (xs.getD 7 false) && (xs.getD 5 false) && (xs.getD 8 false) && (xs.getD 9 false)) || ((xs.getD 2 false) && (xs.getD 4 false) && (xs.getD 11 false) && (xs.getD 5 false) && (xs.getD 12 false) && (xs.getD 13 false)) || ((xs.getD 2 false) && (xs.getD 7 false) && (xs.getD 11 false) && (xs.getD 8 false) && (xs.getD 12 false) && (xs.getD 14 false)) || ((xs.getD 4 false) && (xs.getD 7 false) && (xs.getD 11 false) && (xs.getD 9 false) && (xs.getD 13 false) && (xs.getD 14 false)) || ((xs.getD 5 false) && (xs.getD 8 false) && (xs.getD 12 false) && (xs.getD 9 false) && (xs.getD 13 false) && (xs.getD 14 false)))
private lemma quick_ok (xs : List Bool) : quickFree xs = true ↔ free xs := by
  rw [small_free]
  have neg (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  simp only [quickFree, noK, neg, Bool.or_eq_true_iff, Bool.and_eq_true_iff, and_assoc, or_assoc]

private def fastWeight (xs : List Bool) : Nat :=
  if xs.count true = 7 then if goodDeg xs then if quickFree xs then 1 else 0 else 0 else 0
private lemma eq_fast (xs : List Bool) : weight xs = fastWeight xs := by
  by_cases e : xs.count true = 7
  · by_cases g : ∀ a : Fin 6, deg xs a ≠ 2
    · have h := (small_deg xs).mp g
      by_cases fr : ¬ (∃ S : Finset (Fin 6), S.card = 4 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → xs.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)
      · have q := (quick_ok xs).mpr fr
        simp only [weight, fastWeight, if_pos e, if_pos g, if_pos h, if_pos fr, if_pos q]
      · have q : quickFree xs ≠ true := fun v => fr ((quick_ok xs).mp v)
        simp only [weight, fastWeight, if_pos e, if_pos g, if_pos h, if_neg fr, if_neg q]
    · have h : ¬ goodDeg xs := fun t => g ((small_deg xs).mpr t)
      simp only [weight, fastWeight, if_pos e, if_neg g, if_neg h]
  · simp only [weight, fastWeight, if_neg e]
private def packedWeight : List Bool → Nat
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14] => if [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14].count true = 7 then if ((if a0 = true then 1 else 0) + (if a1 = true then 1 else 0) + (if a3 = true then 1 else 0) + (if a6 = true then 1 else 0) + (if a10 = true then 1 else 0) : Nat) ≠ 2 ∧
  ((if a0 = true then 1 else 0) + (if a2 = true then 1 else 0) + (if a4 = true then 1 else 0) + (if a7 = true then 1 else 0) + (if a11 = true then 1 else 0) : Nat) ≠ 2 ∧
  ((if a1 = true then 1 else 0) + (if a2 = true then 1 else 0) + (if a5 = true then 1 else 0) + (if a8 = true then 1 else 0) + (if a12 = true then 1 else 0) : Nat) ≠ 2 ∧
  ((if a3 = true then 1 else 0) + (if a4 = true then 1 else 0) + (if a5 = true then 1 else 0) + (if a9 = true then 1 else 0) + (if a13 = true then 1 else 0) : Nat) ≠ 2 ∧
  ((if a6 = true then 1 else 0) + (if a7 = true then 1 else 0) + (if a8 = true then 1 else 0) + (if a9 = true then 1 else 0) + (if a14 = true then 1 else 0) : Nat) ≠ 2 ∧
  ((if a10 = true then 1 else 0) + (if a11 = true then 1 else 0) + (if a12 = true then 1 else 0) + (if a13 = true then 1 else 0) + (if a14 = true then 1 else 0) : Nat) ≠ 2 then if !((a0 && a1 && a3 && a2 && a4 && a5) || (a0 && a1 && a6 && a2 && a7 && a8) || (a0 && a1 && a10 && a2 && a11 && a12) || (a0 && a3 && a6 && a4 && a7 && a9) || (a0 && a3 && a10 && a4 && a11 && a13) || (a0 && a6 && a10 && a7 && a11 && a14) || (a1 && a3 && a6 && a5 && a8 && a9) || (a1 && a3 && a10 && a5 && a12 && a13) || (a1 && a6 && a10 && a8 && a12 && a14) || (a3 && a6 && a10 && a9 && a13 && a14) || (a2 && a4 && a7 && a5 && a8 && a9) || (a2 && a4 && a11 && a5 && a12 && a13) || (a2 && a7 && a11 && a8 && a12 && a14) || (a4 && a7 && a11 && a9 && a13 && a14) || (a5 && a8 && a12 && a9 && a13 && a14)) then 1 else 0 else 0 else 0
  | xs => fastWeight xs

private theorem eq_packed (xs : List Bool) : fastWeight xs = packedWeight xs := by
  cases xs with
  | nil => rfl
  | cons x0 xs =>
    cases xs with
    | nil => rfl
    | cons x1 xs =>
      cases xs with
      | nil => rfl
      | cons x2 xs =>
        cases xs with
        | nil => rfl
        | cons x3 xs =>
          cases xs with
          | nil => rfl
          | cons x4 xs =>
            cases xs with
            | nil => rfl
            | cons x5 xs =>
              cases xs with
              | nil => rfl
              | cons x6 xs =>
                cases xs with
                | nil => rfl
                | cons x7 xs =>
                  cases xs with
                  | nil => rfl
                  | cons x8 xs =>
                    cases xs with
                    | nil => rfl
                    | cons x9 xs =>
                      cases xs with
                      | nil => rfl
                      | cons x10 xs =>
                        cases xs with
                        | nil => rfl
                        | cons x11 xs =>
                          cases xs with
                          | nil => rfl
                          | cons x12 xs =>
                            cases xs with
                            | nil => rfl
                            | cons x13 xs =>
                              cases xs with
                              | nil => rfl
                              | cons x14 xs =>
                                cases xs with
                                | nil => rfl
                                | cons x15 xs => rfl

private def branch (n : Nat) (xs : List Bool) := cube n (fun ys => packedWeight (xs ++ ys))
private theorem fork (n : Nat) (xs : List Bool) :
    branch (n+1) xs = branch n (xs ++ [true]) + branch n (xs ++ [false]) := by
  simp [branch, cube, List.append_assoc]
private theorem join_counts (n : Nat) (xs left right : List Bool) (a b : Nat)
    (hl : xs ++ [true] = left) (hr : xs ++ [false] = right)
    (la : branch n left = a) (rb : branch n right = b) :
    branch (n+1) xs = a+b := by rw [fork, hl, hr, la, rb]

private theorem card_sum {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = ∑ x, if p x then (1:Nat) else 0 :=
  (Finset.sum_boole (R := Nat) p Finset.univ).symm
private theorem h8_0 : branch 7 [false, false, false, false, false, false, false, false] = 0 := by
  decide +kernel
private theorem h8_1 : branch 7 [true, false, false, false, false, false, false, false] = 0 := by decide +kernel
private theorem h8_2 : branch 7 [false, true, false, false, false, false, false, false] = 0 := by decide +kernel
private theorem h8_3 : branch 7 [true, true, false, false, false, false, false, false] = 1 := by decide +kernel
private theorem h8_4 : branch 7 [false, false, true, false, false, false, false, false] = 0 := by decide +kernel
private theorem h8_5 : branch 7 [true, false, true, false, false, false, false, false] = 1 := by decide +kernel
private theorem h8_6 : branch 7 [false, true, true, false, false, false, false, false] = 0 := by decide +kernel
private theorem h8_7 : branch 7 [true, true, true, false, false, false, false, false] = 1 := by decide +kernel
private theorem h8_8 : branch 7 [false, false, false, true, false, false, false, false] = 0 := by decide +kernel
private theorem h8_9 : branch 7 [true, false, false, true, false, false, false, false] = 1 := by decide +kernel
private theorem h8_10 : branch 7 [false, true, false, true, false, false, false, false] = 0 := by decide +kernel
private theorem h8_11 : branch 7 [true, true, false, true, false, false, false, false] = 0 := by decide +kernel
private theorem h8_12 : branch 7 [false, false, true, true, false, false, false, false] = 1 := by decide +kernel
private theorem h8_13 : branch 7 [true, false, true, true, false, false, false, false] = 2 := by decide +kernel
private theorem h8_14 : branch 7 [false, true, true, true, false, false, false, false] = 1 := by decide +kernel
private theorem h8_15 : branch 7 [true, true, true, true, false, false, false, false] = 1 := by decide +kernel
private theorem h8_16 : branch 7 [false, false, false, false, true, false, false, false] = 0 := by
  decide +kernel
private theorem h8_17 : branch 7 [true, false, false, false, true, false, false, false] = 1 := by decide +kernel
private theorem h8_18 : branch 7 [false, true, false, false, true, false, false, false] = 1 := by decide +kernel
private theorem h8_19 : branch 7 [true, true, false, false, true, false, false, false] = 2 := by decide +kernel
private theorem h8_20 : branch 7 [false, false, true, false, true, false, false, false] = 0 := by decide +kernel
private theorem h8_21 : branch 7 [true, false, true, false, true, false, false, false] = 0 := by decide +kernel
private theorem h8_22 : branch 7 [false, true, true, false, true, false, false, false] = 1 := by decide +kernel
private theorem h8_23 : branch 7 [true, true, true, false, true, false, false, false] = 1 := by decide +kernel
private theorem h8_24 : branch 7 [false, false, false, true, true, false, false, false] = 0 := by decide +kernel
private theorem h8_25 : branch 7 [true, false, false, true, true, false, false, false] = 1 := by decide +kernel
private theorem h8_26 : branch 7 [false, true, false, true, true, false, false, false] = 1 := by decide +kernel
private theorem h8_27 : branch 7 [true, true, false, true, true, false, false, false] = 1 := by decide +kernel
private theorem h8_28 : branch 7 [false, false, true, true, true, false, false, false] = 1 := by decide +kernel
private theorem h8_29 : branch 7 [true, false, true, true, true, false, false, false] = 1 := by decide +kernel
private theorem h8_30 : branch 7 [false, true, true, true, true, false, false, false] = 0 := by decide +kernel
private theorem h8_31 : branch 7 [true, true, true, true, true, false, false, false] = 2 := by decide +kernel
private theorem h8_32 : branch 7 [false, false, false, false, false, true, false, false] = 0 := by
  decide +kernel
private theorem h8_33 : branch 7 [true, false, false, false, false, true, false, false] = 0 := by decide +kernel
private theorem h8_34 : branch 7 [false, true, false, false, false, true, false, false] = 1 := by decide +kernel
private theorem h8_35 : branch 7 [true, true, false, false, false, true, false, false] = 1 := by decide +kernel
private theorem h8_36 : branch 7 [false, false, true, false, false, true, false, false] = 1 := by decide +kernel
private theorem h8_37 : branch 7 [true, false, true, false, false, true, false, false] = 1 := by decide +kernel
private theorem h8_38 : branch 7 [false, true, true, false, false, true, false, false] = 0 := by decide +kernel
private theorem h8_39 : branch 7 [true, true, true, false, false, true, false, false] = 1 := by decide +kernel
private theorem h8_40 : branch 7 [false, false, false, true, false, true, false, false] = 1 := by decide +kernel
private theorem h8_41 : branch 7 [true, false, false, true, false, true, false, false] = 1 := by decide +kernel
private theorem h8_42 : branch 7 [false, true, false, true, false, true, false, false] = 2 := by decide +kernel
private theorem h8_43 : branch 7 [true, true, false, true, false, true, false, false] = 2 := by decide +kernel
private theorem h8_44 : branch 7 [false, false, true, true, false, true, false, false] = 0 := by decide +kernel
private theorem h8_45 : branch 7 [true, false, true, true, false, true, false, false] = 0 := by decide +kernel
private theorem h8_46 : branch 7 [false, true, true, true, false, true, false, false] = 1 := by decide +kernel
private theorem h8_47 : branch 7 [true, true, true, true, false, true, false, false] = 1 := by decide +kernel
private theorem h8_48 : branch 7 [false, false, false, false, true, true, false, false] = 1 := by
  decide +kernel
private theorem h8_49 : branch 7 [true, false, false, false, true, true, false, false] = 1 := by decide +kernel
private theorem h8_50 : branch 7 [false, true, false, false, true, true, false, false] = 0 := by decide +kernel
private theorem h8_51 : branch 7 [true, true, false, false, true, true, false, false] = 0 := by decide +kernel
private theorem h8_52 : branch 7 [false, false, true, false, true, true, false, false] = 2 := by decide +kernel
private theorem h8_53 : branch 7 [true, false, true, false, true, true, false, false] = 2 := by decide +kernel
private theorem h8_54 : branch 7 [false, true, true, false, true, true, false, false] = 1 := by decide +kernel
private theorem h8_55 : branch 7 [true, true, true, false, true, true, false, false] = 1 := by decide +kernel
private theorem h8_56 : branch 7 [false, false, false, true, true, true, false, false] = 0 := by decide +kernel
private theorem h8_57 : branch 7 [true, false, false, true, true, true, false, false] = 1 := by decide +kernel
private theorem h8_58 : branch 7 [false, true, false, true, true, true, false, false] = 1 := by decide +kernel
private theorem h8_59 : branch 7 [true, true, false, true, true, true, false, false] = 1 := by decide +kernel
private theorem h8_60 : branch 7 [false, false, true, true, true, true, false, false] = 1 := by decide +kernel
private theorem h8_61 : branch 7 [true, false, true, true, true, true, false, false] = 1 := by decide +kernel
private theorem h8_62 : branch 7 [false, true, true, true, true, true, false, false] = 0 := by decide +kernel
private theorem h8_63 : branch 7 [true, true, true, true, true, true, false, false] = 0 := by decide +kernel
private theorem h8_64 : branch 7 [false, false, false, false, false, false, true, false] = 0 := by
  decide +kernel
private theorem h8_65 : branch 7 [true, false, false, false, false, false, true, false] = 0 := by decide +kernel
private theorem h8_66 : branch 7 [false, true, false, false, false, false, true, false] = 1 := by decide +kernel
private theorem h8_67 : branch 7 [true, true, false, false, false, false, true, false] = 1 := by decide +kernel
private theorem h8_68 : branch 7 [false, false, true, false, false, false, true, false] = 0 := by decide +kernel
private theorem h8_69 : branch 7 [true, false, true, false, false, false, true, false] = 1 := by decide +kernel
private theorem h8_70 : branch 7 [false, true, true, false, false, false, true, false] = 2 := by decide +kernel
private theorem h8_71 : branch 7 [true, true, true, false, false, false, true, false] = 2 := by decide +kernel
private theorem h8_72 : branch 7 [false, false, false, true, false, false, true, false] = 1 := by decide +kernel
private theorem h8_73 : branch 7 [true, false, false, true, false, false, true, false] = 1 := by decide +kernel
private theorem h8_74 : branch 7 [false, true, false, true, false, false, true, false] = 2 := by decide +kernel
private theorem h8_75 : branch 7 [true, true, false, true, false, false, true, false] = 0 := by decide +kernel
private theorem h8_76 : branch 7 [false, false, true, true, false, false, true, false] = 1 := by decide +kernel
private theorem h8_77 : branch 7 [true, false, true, true, false, false, true, false] = 0 := by decide +kernel
private theorem h8_78 : branch 7 [false, true, true, true, false, false, true, false] = 1 := by decide +kernel
private theorem h8_79 : branch 7 [true, true, true, true, false, false, true, false] = 0 := by decide +kernel
private theorem h8_80 : branch 7 [false, false, false, false, true, false, true, false] = 0 := by
  decide +kernel
private theorem h8_81 : branch 7 [true, false, false, false, true, false, true, false] = 1 := by decide +kernel
private theorem h8_82 : branch 7 [false, true, false, false, true, false, true, false] = 1 := by decide +kernel
private theorem h8_83 : branch 7 [true, true, false, false, true, false, true, false] = 0 := by decide +kernel
private theorem h8_84 : branch 7 [false, false, true, false, true, false, true, false] = 2 := by decide +kernel
private theorem h8_85 : branch 7 [true, false, true, false, true, false, true, false] = 0 := by decide +kernel
private theorem h8_86 : branch 7 [false, true, true, false, true, false, true, false] = 1 := by decide +kernel
private theorem h8_87 : branch 7 [true, true, true, false, true, false, true, false] = 1 := by decide +kernel
private theorem h8_88 : branch 7 [false, false, false, true, true, false, true, false] = 2 := by decide +kernel
private theorem h8_89 : branch 7 [true, false, false, true, true, false, true, false] = 2 := by decide +kernel
private theorem h8_90 : branch 7 [false, true, false, true, true, false, true, false] = 1 := by decide +kernel
private theorem h8_91 : branch 7 [true, true, false, true, true, false, true, false] = 0 := by decide +kernel
private theorem h8_92 : branch 7 [false, false, true, true, true, false, true, false] = 1 := by decide +kernel
private theorem h8_93 : branch 7 [true, false, true, true, true, false, true, false] = 1 := by decide +kernel
private theorem h8_94 : branch 7 [false, true, true, true, true, false, true, false] = 0 := by decide +kernel
private theorem h8_95 : branch 7 [true, true, true, true, true, false, true, false] = 0 := by decide +kernel
private theorem h8_96 : branch 7 [false, false, false, false, false, true, true, false] = 1 := by
  decide +kernel
private theorem h8_97 : branch 7 [true, false, false, false, false, true, true, false] = 2 := by decide +kernel
private theorem h8_98 : branch 7 [false, true, false, false, false, true, true, false] = 1 := by decide +kernel
private theorem h8_99 : branch 7 [true, true, false, false, false, true, true, false] = 1 := by decide +kernel
private theorem h8_100 : branch 7 [false, false, true, false, false, true, true, false] = 1 := by decide +kernel
private theorem h8_101 : branch 7 [true, false, true, false, false, true, true, false] = 1 := by decide +kernel
private theorem h8_102 : branch 7 [false, true, true, false, false, true, true, false] = 0 := by decide +kernel
private theorem h8_103 : branch 7 [true, true, true, false, false, true, true, false] = 0 := by decide +kernel
private theorem h8_104 : branch 7 [false, false, false, true, false, true, true, false] = 1 := by decide +kernel
private theorem h8_105 : branch 7 [true, false, false, true, false, true, true, false] = 1 := by decide +kernel
private theorem h8_106 : branch 7 [false, true, false, true, false, true, true, false] = 1 := by decide +kernel
private theorem h8_107 : branch 7 [true, true, false, true, false, true, true, false] = 0 := by decide +kernel
private theorem h8_108 : branch 7 [false, false, true, true, false, true, true, false] = 2 := by decide +kernel
private theorem h8_109 : branch 7 [true, false, true, true, false, true, true, false] = 0 := by decide +kernel
private theorem h8_110 : branch 7 [false, true, true, true, false, true, true, false] = 1 := by decide +kernel
private theorem h8_111 : branch 7 [true, true, true, true, false, true, true, false] = 0 := by decide +kernel
private theorem h8_112 : branch 7 [false, false, false, false, true, true, true, false] = 1 := by
  decide +kernel
private theorem h8_113 : branch 7 [true, false, false, false, true, true, true, false] = 1 := by decide +kernel
private theorem h8_114 : branch 7 [false, true, false, false, true, true, true, false] = 2 := by decide +kernel
private theorem h8_115 : branch 7 [true, true, false, false, true, true, true, false] = 0 := by decide +kernel
private theorem h8_116 : branch 7 [false, false, true, false, true, true, true, false] = 1 := by decide +kernel
private theorem h8_117 : branch 7 [true, false, true, false, true, true, true, false] = 0 := by decide +kernel
private theorem h8_118 : branch 7 [false, true, true, false, true, true, true, false] = 0 := by decide +kernel
private theorem h8_119 : branch 7 [true, true, true, false, true, true, true, false] = 1 := by decide +kernel
private theorem h8_120 : branch 7 [false, false, false, true, true, true, true, false] = 0 := by decide +kernel
private theorem h8_121 : branch 7 [true, false, false, true, true, true, true, false] = 0 := by decide +kernel
private theorem h8_122 : branch 7 [false, true, false, true, true, true, true, false] = 1 := by decide +kernel
private theorem h8_123 : branch 7 [true, true, false, true, true, true, true, false] = 0 := by decide +kernel
private theorem h8_124 : branch 7 [false, false, true, true, true, true, true, false] = 0 := by decide +kernel
private theorem h8_125 : branch 7 [true, false, true, true, true, true, true, false] = 1 := by decide +kernel
private theorem h8_126 : branch 7 [false, true, true, true, true, true, true, false] = 1 := by decide +kernel
private theorem h8_127 : branch 7 [true, true, true, true, true, true, true, false] = 0 := by decide +kernel
private theorem h8_128 : branch 7 [false, false, false, false, false, false, false, true] = 0 := by
  decide +kernel
private theorem h8_129 : branch 7 [true, false, false, false, false, false, false, true] = 0 := by decide +kernel
private theorem h8_130 : branch 7 [false, true, false, false, false, false, false, true] = 0 := by decide +kernel
private theorem h8_131 : branch 7 [true, true, false, false, false, false, false, true] = 1 := by decide +kernel
private theorem h8_132 : branch 7 [false, false, true, false, false, false, false, true] = 1 := by decide +kernel
private theorem h8_133 : branch 7 [true, false, true, false, false, false, false, true] = 1 := by decide +kernel
private theorem h8_134 : branch 7 [false, true, true, false, false, false, false, true] = 2 := by decide +kernel
private theorem h8_135 : branch 7 [true, true, true, false, false, false, false, true] = 2 := by decide +kernel
private theorem h8_136 : branch 7 [false, false, false, true, false, false, false, true] = 0 := by decide +kernel
private theorem h8_137 : branch 7 [true, false, false, true, false, false, false, true] = 1 := by decide +kernel
private theorem h8_138 : branch 7 [false, true, false, true, false, false, false, true] = 2 := by decide +kernel
private theorem h8_139 : branch 7 [true, true, false, true, false, false, false, true] = 0 := by decide +kernel
private theorem h8_140 : branch 7 [false, false, true, true, false, false, false, true] = 1 := by decide +kernel
private theorem h8_141 : branch 7 [true, false, true, true, false, false, false, true] = 0 := by decide +kernel
private theorem h8_142 : branch 7 [false, true, true, true, false, false, false, true] = 1 := by decide +kernel
private theorem h8_143 : branch 7 [true, true, true, true, false, false, false, true] = 1 := by decide +kernel
private theorem h8_144 : branch 7 [false, false, false, false, true, false, false, true] = 1 := by
  decide +kernel
private theorem h8_145 : branch 7 [true, false, false, false, true, false, false, true] = 1 := by decide +kernel
private theorem h8_146 : branch 7 [false, true, false, false, true, false, false, true] = 1 := by decide +kernel
private theorem h8_147 : branch 7 [true, true, false, false, true, false, false, true] = 0 := by decide +kernel
private theorem h8_148 : branch 7 [false, false, true, false, true, false, false, true] = 2 := by decide +kernel
private theorem h8_149 : branch 7 [true, false, true, false, true, false, false, true] = 0 := by decide +kernel
private theorem h8_150 : branch 7 [false, true, true, false, true, false, false, true] = 1 := by decide +kernel
private theorem h8_151 : branch 7 [true, true, true, false, true, false, false, true] = 0 := by decide +kernel
private theorem h8_152 : branch 7 [false, false, false, true, true, false, false, true] = 2 := by decide +kernel
private theorem h8_153 : branch 7 [true, false, false, true, true, false, false, true] = 2 := by decide +kernel
private theorem h8_154 : branch 7 [false, true, false, true, true, false, false, true] = 1 := by decide +kernel
private theorem h8_155 : branch 7 [true, true, false, true, true, false, false, true] = 1 := by decide +kernel
private theorem h8_156 : branch 7 [false, false, true, true, true, false, false, true] = 1 := by decide +kernel
private theorem h8_157 : branch 7 [true, false, true, true, true, false, false, true] = 0 := by decide +kernel
private theorem h8_158 : branch 7 [false, true, true, true, true, false, false, true] = 0 := by decide +kernel
private theorem h8_159 : branch 7 [true, true, true, true, true, false, false, true] = 0 := by decide +kernel
private theorem h8_160 : branch 7 [false, false, false, false, false, true, false, true] = 1 := by
  decide +kernel
private theorem h8_161 : branch 7 [true, false, false, false, false, true, false, true] = 2 := by decide +kernel
private theorem h8_162 : branch 7 [false, true, false, false, false, true, false, true] = 1 := by decide +kernel
private theorem h8_163 : branch 7 [true, true, false, false, false, true, false, true] = 1 := by decide +kernel
private theorem h8_164 : branch 7 [false, false, true, false, false, true, false, true] = 1 := by decide +kernel
private theorem h8_165 : branch 7 [true, false, true, false, false, true, false, true] = 1 := by decide +kernel
private theorem h8_166 : branch 7 [false, true, true, false, false, true, false, true] = 0 := by decide +kernel
private theorem h8_167 : branch 7 [true, true, true, false, false, true, false, true] = 0 := by decide +kernel
private theorem h8_168 : branch 7 [false, false, false, true, false, true, false, true] = 1 := by decide +kernel
private theorem h8_169 : branch 7 [true, false, false, true, false, true, false, true] = 1 := by decide +kernel
private theorem h8_170 : branch 7 [false, true, false, true, false, true, false, true] = 1 := by decide +kernel
private theorem h8_171 : branch 7 [true, true, false, true, false, true, false, true] = 0 := by decide +kernel
private theorem h8_172 : branch 7 [false, false, true, true, false, true, false, true] = 2 := by decide +kernel
private theorem h8_173 : branch 7 [true, false, true, true, false, true, false, true] = 0 := by decide +kernel
private theorem h8_174 : branch 7 [false, true, true, true, false, true, false, true] = 0 := by decide +kernel
private theorem h8_175 : branch 7 [true, true, true, true, false, true, false, true] = 1 := by decide +kernel
private theorem h8_176 : branch 7 [false, false, false, false, true, true, false, true] = 1 := by
  decide +kernel
private theorem h8_177 : branch 7 [true, false, false, false, true, true, false, true] = 1 := by decide +kernel
private theorem h8_178 : branch 7 [false, true, false, false, true, true, false, true] = 2 := by decide +kernel
private theorem h8_179 : branch 7 [true, true, false, false, true, true, false, true] = 0 := by decide +kernel
private theorem h8_180 : branch 7 [false, false, true, false, true, true, false, true] = 1 := by decide +kernel
private theorem h8_181 : branch 7 [true, false, true, false, true, true, false, true] = 0 := by decide +kernel
private theorem h8_182 : branch 7 [false, true, true, false, true, true, false, true] = 1 := by decide +kernel
private theorem h8_183 : branch 7 [true, true, true, false, true, true, false, true] = 0 := by decide +kernel
private theorem h8_184 : branch 7 [false, false, false, true, true, true, false, true] = 0 := by decide +kernel
private theorem h8_185 : branch 7 [true, false, false, true, true, true, false, true] = 0 := by decide +kernel
private theorem h8_186 : branch 7 [false, true, false, true, true, true, false, true] = 0 := by decide +kernel
private theorem h8_187 : branch 7 [true, true, false, true, true, true, false, true] = 1 := by decide +kernel
private theorem h8_188 : branch 7 [false, false, true, true, true, true, false, true] = 1 := by decide +kernel
private theorem h8_189 : branch 7 [true, false, true, true, true, true, false, true] = 0 := by decide +kernel
private theorem h8_190 : branch 7 [false, true, true, true, true, true, false, true] = 1 := by decide +kernel
private theorem h8_191 : branch 7 [true, true, true, true, true, true, false, true] = 0 := by decide +kernel
private theorem h8_192 : branch 7 [false, false, false, false, false, false, true, true] = 0 := by
  decide +kernel
private theorem h8_193 : branch 7 [true, false, false, false, false, false, true, true] = 2 := by decide +kernel
private theorem h8_194 : branch 7 [false, true, false, false, false, false, true, true] = 1 := by decide +kernel
private theorem h8_195 : branch 7 [true, true, false, false, false, false, true, true] = 1 := by decide +kernel
private theorem h8_196 : branch 7 [false, false, true, false, false, false, true, true] = 1 := by decide +kernel
private theorem h8_197 : branch 7 [true, false, true, false, false, false, true, true] = 1 := by decide +kernel
private theorem h8_198 : branch 7 [false, true, true, false, false, false, true, true] = 0 := by decide +kernel
private theorem h8_199 : branch 7 [true, true, true, false, false, false, true, true] = 1 := by decide +kernel
private theorem h8_200 : branch 7 [false, false, false, true, false, false, true, true] = 1 := by decide +kernel
private theorem h8_201 : branch 7 [true, false, false, true, false, false, true, true] = 1 := by decide +kernel
private theorem h8_202 : branch 7 [false, true, false, true, false, false, true, true] = 0 := by decide +kernel
private theorem h8_203 : branch 7 [true, true, false, true, false, false, true, true] = 0 := by decide +kernel
private theorem h8_204 : branch 7 [false, false, true, true, false, false, true, true] = 1 := by decide +kernel
private theorem h8_205 : branch 7 [true, false, true, true, false, false, true, true] = 2 := by decide +kernel
private theorem h8_206 : branch 7 [false, true, true, true, false, false, true, true] = 1 := by decide +kernel
private theorem h8_207 : branch 7 [true, true, true, true, false, false, true, true] = 0 := by decide +kernel
private theorem h8_208 : branch 7 [false, false, false, false, true, false, true, true] = 1 := by
  decide +kernel
private theorem h8_209 : branch 7 [true, false, false, false, true, false, true, true] = 1 := by decide +kernel
private theorem h8_210 : branch 7 [false, true, false, false, true, false, true, true] = 1 := by decide +kernel
private theorem h8_211 : branch 7 [true, true, false, false, true, false, true, true] = 2 := by decide +kernel
private theorem h8_212 : branch 7 [false, false, true, false, true, false, true, true] = 0 := by decide +kernel
private theorem h8_213 : branch 7 [true, false, true, false, true, false, true, true] = 0 := by decide +kernel
private theorem h8_214 : branch 7 [false, true, true, false, true, false, true, true] = 1 := by decide +kernel
private theorem h8_215 : branch 7 [true, true, true, false, true, false, true, true] = 0 := by decide +kernel
private theorem h8_216 : branch 7 [false, false, false, true, true, false, true, true] = 0 := by decide +kernel
private theorem h8_217 : branch 7 [true, false, false, true, true, false, true, true] = 1 := by decide +kernel
private theorem h8_218 : branch 7 [false, true, false, true, true, false, true, true] = 1 := by decide +kernel
private theorem h8_219 : branch 7 [true, true, false, true, true, false, true, true] = 0 := by decide +kernel
private theorem h8_220 : branch 7 [false, false, true, true, true, false, true, true] = 1 := by decide +kernel
private theorem h8_221 : branch 7 [true, false, true, true, true, false, true, true] = 0 := by decide +kernel
private theorem h8_222 : branch 7 [false, true, true, true, true, false, true, true] = 0 := by decide +kernel
private theorem h8_223 : branch 7 [true, true, true, true, true, false, true, true] = 0 := by decide +kernel
private theorem h8_224 : branch 7 [false, false, false, false, false, true, true, true] = 0 := by
  decide +kernel
private theorem h8_225 : branch 7 [true, false, false, false, false, true, true, true] = 0 := by decide +kernel
private theorem h8_226 : branch 7 [false, true, false, false, false, true, true, true] = 1 := by decide +kernel
private theorem h8_227 : branch 7 [true, true, false, false, false, true, true, true] = 1 := by decide +kernel
private theorem h8_228 : branch 7 [false, false, true, false, false, true, true, true] = 1 := by decide +kernel
private theorem h8_229 : branch 7 [true, false, true, false, false, true, true, true] = 1 := by decide +kernel
private theorem h8_230 : branch 7 [false, true, true, false, false, true, true, true] = 0 := by decide +kernel
private theorem h8_231 : branch 7 [true, true, true, false, false, true, true, true] = 1 := by decide +kernel
private theorem h8_232 : branch 7 [false, false, false, true, false, true, true, true] = 1 := by decide +kernel
private theorem h8_233 : branch 7 [true, false, false, true, false, true, true, true] = 1 := by decide +kernel
private theorem h8_234 : branch 7 [false, true, false, true, false, true, true, true] = 2 := by decide +kernel
private theorem h8_235 : branch 7 [true, true, false, true, false, true, true, true] = 0 := by decide +kernel
private theorem h8_236 : branch 7 [false, false, true, true, false, true, true, true] = 0 := by decide +kernel
private theorem h8_237 : branch 7 [true, false, true, true, false, true, true, true] = 0 := by decide +kernel
private theorem h8_238 : branch 7 [false, true, true, true, false, true, true, true] = 0 := by decide +kernel
private theorem h8_239 : branch 7 [true, true, true, true, false, true, true, true] = 0 := by decide +kernel
private theorem h8_240 : branch 7 [false, false, false, false, true, true, true, true] = 1 := by
  decide +kernel
private theorem h8_241 : branch 7 [true, false, false, false, true, true, true, true] = 1 := by decide +kernel
private theorem h8_242 : branch 7 [false, true, false, false, true, true, true, true] = 0 := by decide +kernel
private theorem h8_243 : branch 7 [true, true, false, false, true, true, true, true] = 0 := by decide +kernel
private theorem h8_244 : branch 7 [false, false, true, false, true, true, true, true] = 2 := by decide +kernel
private theorem h8_245 : branch 7 [true, false, true, false, true, true, true, true] = 0 := by decide +kernel
private theorem h8_246 : branch 7 [false, true, true, false, true, true, true, true] = 0 := by decide +kernel
private theorem h8_247 : branch 7 [true, true, true, false, true, true, true, true] = 0 := by decide +kernel
private theorem h8_248 : branch 7 [false, false, false, true, true, true, true, true] = 0 := by decide +kernel
private theorem h8_249 : branch 7 [true, false, false, true, true, true, true, true] = 1 := by decide +kernel
private theorem h8_250 : branch 7 [false, true, false, true, true, true, true, true] = 0 := by decide +kernel
private theorem h8_251 : branch 7 [true, true, false, true, true, true, true, true] = 0 := by decide +kernel
private theorem h8_252 : branch 7 [false, false, true, true, true, true, true, true] = 0 := by decide +kernel
private theorem h8_253 : branch 7 [true, false, true, true, true, true, true, true] = 0 := by decide +kernel
private theorem h8_254 : branch 7 [false, true, true, true, true, true, true, true] = 0 := by decide +kernel
private theorem h8_255 : branch 7 [true, true, true, true, true, true, true, true] = 0 := by decide +kernel

private theorem h7_0 : branch 8 [false, false, false, false, false, false, false] = 0 := by
  exact join_counts 7 [false, false, false, false, false, false, false] [false, false, false, false, false, false, false, true] [false, false, false, false, false, false, false, false] 0 0 rfl rfl h8_128 h8_0
private theorem h7_1 : branch 8 [true, false, false, false, false, false, false] = 0 := by
  exact join_counts 7 [true, false, false, false, false, false, false] [true, false, false, false, false, false, false, true] [true, false, false, false, false, false, false, false] 0 0 rfl rfl h8_129 h8_1
private theorem h7_2 : branch 8 [false, true, false, false, false, false, false] = 0 := by
  exact join_counts 7 [false, true, false, false, false, false, false] [false, true, false, false, false, false, false, true] [false, true, false, false, false, false, false, false] 0 0 rfl rfl h8_130 h8_2
private theorem h7_3 : branch 8 [true, true, false, false, false, false, false] = 2 := by
  exact join_counts 7 [true, true, false, false, false, false, false] [true, true, false, false, false, false, false, true] [true, true, false, false, false, false, false, false] 1 1 rfl rfl h8_131 h8_3
private theorem h7_4 : branch 8 [false, false, true, false, false, false, false] = 1 := by
  exact join_counts 7 [false, false, true, false, false, false, false] [false, false, true, false, false, false, false, true] [false, false, true, false, false, false, false, false] 1 0 rfl rfl h8_132 h8_4
private theorem h7_5 : branch 8 [true, false, true, false, false, false, false] = 2 := by
  exact join_counts 7 [true, false, true, false, false, false, false] [true, false, true, false, false, false, false, true] [true, false, true, false, false, false, false, false] 1 1 rfl rfl h8_133 h8_5
private theorem h7_6 : branch 8 [false, true, true, false, false, false, false] = 2 := by
  exact join_counts 7 [false, true, true, false, false, false, false] [false, true, true, false, false, false, false, true] [false, true, true, false, false, false, false, false] 2 0 rfl rfl h8_134 h8_6
private theorem h7_7 : branch 8 [true, true, true, false, false, false, false] = 3 := by
  exact join_counts 7 [true, true, true, false, false, false, false] [true, true, true, false, false, false, false, true] [true, true, true, false, false, false, false, false] 2 1 rfl rfl h8_135 h8_7
private theorem h7_8 : branch 8 [false, false, false, true, false, false, false] = 0 := by
  exact join_counts 7 [false, false, false, true, false, false, false] [false, false, false, true, false, false, false, true] [false, false, false, true, false, false, false, false] 0 0 rfl rfl h8_136 h8_8
private theorem h7_9 : branch 8 [true, false, false, true, false, false, false] = 2 := by
  exact join_counts 7 [true, false, false, true, false, false, false] [true, false, false, true, false, false, false, true] [true, false, false, true, false, false, false, false] 1 1 rfl rfl h8_137 h8_9
private theorem h7_10 : branch 8 [false, true, false, true, false, false, false] = 2 := by
  exact join_counts 7 [false, true, false, true, false, false, false] [false, true, false, true, false, false, false, true] [false, true, false, true, false, false, false, false] 2 0 rfl rfl h8_138 h8_10
private theorem h7_11 : branch 8 [true, true, false, true, false, false, false] = 0 := by
  exact join_counts 7 [true, true, false, true, false, false, false] [true, true, false, true, false, false, false, true] [true, true, false, true, false, false, false, false] 0 0 rfl rfl h8_139 h8_11
private theorem h7_12 : branch 8 [false, false, true, true, false, false, false] = 2 := by
  exact join_counts 7 [false, false, true, true, false, false, false] [false, false, true, true, false, false, false, true] [false, false, true, true, false, false, false, false] 1 1 rfl rfl h8_140 h8_12
private theorem h7_13 : branch 8 [true, false, true, true, false, false, false] = 2 := by
  exact join_counts 7 [true, false, true, true, false, false, false] [true, false, true, true, false, false, false, true] [true, false, true, true, false, false, false, false] 0 2 rfl rfl h8_141 h8_13
private theorem h7_14 : branch 8 [false, true, true, true, false, false, false] = 2 := by
  exact join_counts 7 [false, true, true, true, false, false, false] [false, true, true, true, false, false, false, true] [false, true, true, true, false, false, false, false] 1 1 rfl rfl h8_142 h8_14
private theorem h7_15 : branch 8 [true, true, true, true, false, false, false] = 2 := by
  exact join_counts 7 [true, true, true, true, false, false, false] [true, true, true, true, false, false, false, true] [true, true, true, true, false, false, false, false] 1 1 rfl rfl h8_143 h8_15
private theorem h7_16 : branch 8 [false, false, false, false, true, false, false] = 1 := by
  exact join_counts 7 [false, false, false, false, true, false, false] [false, false, false, false, true, false, false, true] [false, false, false, false, true, false, false, false] 1 0 rfl rfl h8_144 h8_16
private theorem h7_17 : branch 8 [true, false, false, false, true, false, false] = 2 := by
  exact join_counts 7 [true, false, false, false, true, false, false] [true, false, false, false, true, false, false, true] [true, false, false, false, true, false, false, false] 1 1 rfl rfl h8_145 h8_17
private theorem h7_18 : branch 8 [false, true, false, false, true, false, false] = 2 := by
  exact join_counts 7 [false, true, false, false, true, false, false] [false, true, false, false, true, false, false, true] [false, true, false, false, true, false, false, false] 1 1 rfl rfl h8_146 h8_18
private theorem h7_19 : branch 8 [true, true, false, false, true, false, false] = 2 := by
  exact join_counts 7 [true, true, false, false, true, false, false] [true, true, false, false, true, false, false, true] [true, true, false, false, true, false, false, false] 0 2 rfl rfl h8_147 h8_19
private theorem h7_20 : branch 8 [false, false, true, false, true, false, false] = 2 := by
  exact join_counts 7 [false, false, true, false, true, false, false] [false, false, true, false, true, false, false, true] [false, false, true, false, true, false, false, false] 2 0 rfl rfl h8_148 h8_20
private theorem h7_21 : branch 8 [true, false, true, false, true, false, false] = 0 := by
  exact join_counts 7 [true, false, true, false, true, false, false] [true, false, true, false, true, false, false, true] [true, false, true, false, true, false, false, false] 0 0 rfl rfl h8_149 h8_21
private theorem h7_22 : branch 8 [false, true, true, false, true, false, false] = 2 := by
  exact join_counts 7 [false, true, true, false, true, false, false] [false, true, true, false, true, false, false, true] [false, true, true, false, true, false, false, false] 1 1 rfl rfl h8_150 h8_22
private theorem h7_23 : branch 8 [true, true, true, false, true, false, false] = 1 := by
  exact join_counts 7 [true, true, true, false, true, false, false] [true, true, true, false, true, false, false, true] [true, true, true, false, true, false, false, false] 0 1 rfl rfl h8_151 h8_23
private theorem h7_24 : branch 8 [false, false, false, true, true, false, false] = 2 := by
  exact join_counts 7 [false, false, false, true, true, false, false] [false, false, false, true, true, false, false, true] [false, false, false, true, true, false, false, false] 2 0 rfl rfl h8_152 h8_24
private theorem h7_25 : branch 8 [true, false, false, true, true, false, false] = 3 := by
  exact join_counts 7 [true, false, false, true, true, false, false] [true, false, false, true, true, false, false, true] [true, false, false, true, true, false, false, false] 2 1 rfl rfl h8_153 h8_25
private theorem h7_26 : branch 8 [false, true, false, true, true, false, false] = 2 := by
  exact join_counts 7 [false, true, false, true, true, false, false] [false, true, false, true, true, false, false, true] [false, true, false, true, true, false, false, false] 1 1 rfl rfl h8_154 h8_26
private theorem h7_27 : branch 8 [true, true, false, true, true, false, false] = 2 := by
  exact join_counts 7 [true, true, false, true, true, false, false] [true, true, false, true, true, false, false, true] [true, true, false, true, true, false, false, false] 1 1 rfl rfl h8_155 h8_27
private theorem h7_28 : branch 8 [false, false, true, true, true, false, false] = 2 := by
  exact join_counts 7 [false, false, true, true, true, false, false] [false, false, true, true, true, false, false, true] [false, false, true, true, true, false, false, false] 1 1 rfl rfl h8_156 h8_28
private theorem h7_29 : branch 8 [true, false, true, true, true, false, false] = 1 := by
  exact join_counts 7 [true, false, true, true, true, false, false] [true, false, true, true, true, false, false, true] [true, false, true, true, true, false, false, false] 0 1 rfl rfl h8_157 h8_29
private theorem h7_30 : branch 8 [false, true, true, true, true, false, false] = 0 := by
  exact join_counts 7 [false, true, true, true, true, false, false] [false, true, true, true, true, false, false, true] [false, true, true, true, true, false, false, false] 0 0 rfl rfl h8_158 h8_30
private theorem h7_31 : branch 8 [true, true, true, true, true, false, false] = 2 := by
  exact join_counts 7 [true, true, true, true, true, false, false] [true, true, true, true, true, false, false, true] [true, true, true, true, true, false, false, false] 0 2 rfl rfl h8_159 h8_31
private theorem h7_32 : branch 8 [false, false, false, false, false, true, false] = 1 := by
  exact join_counts 7 [false, false, false, false, false, true, false] [false, false, false, false, false, true, false, true] [false, false, false, false, false, true, false, false] 1 0 rfl rfl h8_160 h8_32
private theorem h7_33 : branch 8 [true, false, false, false, false, true, false] = 2 := by
  exact join_counts 7 [true, false, false, false, false, true, false] [true, false, false, false, false, true, false, true] [true, false, false, false, false, true, false, false] 2 0 rfl rfl h8_161 h8_33
private theorem h7_34 : branch 8 [false, true, false, false, false, true, false] = 2 := by
  exact join_counts 7 [false, true, false, false, false, true, false] [false, true, false, false, false, true, false, true] [false, true, false, false, false, true, false, false] 1 1 rfl rfl h8_162 h8_34
private theorem h7_35 : branch 8 [true, true, false, false, false, true, false] = 2 := by
  exact join_counts 7 [true, true, false, false, false, true, false] [true, true, false, false, false, true, false, true] [true, true, false, false, false, true, false, false] 1 1 rfl rfl h8_163 h8_35
private theorem h7_36 : branch 8 [false, false, true, false, false, true, false] = 2 := by
  exact join_counts 7 [false, false, true, false, false, true, false] [false, false, true, false, false, true, false, true] [false, false, true, false, false, true, false, false] 1 1 rfl rfl h8_164 h8_36
private theorem h7_37 : branch 8 [true, false, true, false, false, true, false] = 2 := by
  exact join_counts 7 [true, false, true, false, false, true, false] [true, false, true, false, false, true, false, true] [true, false, true, false, false, true, false, false] 1 1 rfl rfl h8_165 h8_37
private theorem h7_38 : branch 8 [false, true, true, false, false, true, false] = 0 := by
  exact join_counts 7 [false, true, true, false, false, true, false] [false, true, true, false, false, true, false, true] [false, true, true, false, false, true, false, false] 0 0 rfl rfl h8_166 h8_38
private theorem h7_39 : branch 8 [true, true, true, false, false, true, false] = 1 := by
  exact join_counts 7 [true, true, true, false, false, true, false] [true, true, true, false, false, true, false, true] [true, true, true, false, false, true, false, false] 0 1 rfl rfl h8_167 h8_39
private theorem h7_40 : branch 8 [false, false, false, true, false, true, false] = 2 := by
  exact join_counts 7 [false, false, false, true, false, true, false] [false, false, false, true, false, true, false, true] [false, false, false, true, false, true, false, false] 1 1 rfl rfl h8_168 h8_40
private theorem h7_41 : branch 8 [true, false, false, true, false, true, false] = 2 := by
  exact join_counts 7 [true, false, false, true, false, true, false] [true, false, false, true, false, true, false, true] [true, false, false, true, false, true, false, false] 1 1 rfl rfl h8_169 h8_41
private theorem h7_42 : branch 8 [false, true, false, true, false, true, false] = 3 := by
  exact join_counts 7 [false, true, false, true, false, true, false] [false, true, false, true, false, true, false, true] [false, true, false, true, false, true, false, false] 1 2 rfl rfl h8_170 h8_42
private theorem h7_43 : branch 8 [true, true, false, true, false, true, false] = 2 := by
  exact join_counts 7 [true, true, false, true, false, true, false] [true, true, false, true, false, true, false, true] [true, true, false, true, false, true, false, false] 0 2 rfl rfl h8_171 h8_43
private theorem h7_44 : branch 8 [false, false, true, true, false, true, false] = 2 := by
  exact join_counts 7 [false, false, true, true, false, true, false] [false, false, true, true, false, true, false, true] [false, false, true, true, false, true, false, false] 2 0 rfl rfl h8_172 h8_44
private theorem h7_45 : branch 8 [true, false, true, true, false, true, false] = 0 := by
  exact join_counts 7 [true, false, true, true, false, true, false] [true, false, true, true, false, true, false, true] [true, false, true, true, false, true, false, false] 0 0 rfl rfl h8_173 h8_45
private theorem h7_46 : branch 8 [false, true, true, true, false, true, false] = 1 := by
  exact join_counts 7 [false, true, true, true, false, true, false] [false, true, true, true, false, true, false, true] [false, true, true, true, false, true, false, false] 0 1 rfl rfl h8_174 h8_46
private theorem h7_47 : branch 8 [true, true, true, true, false, true, false] = 2 := by
  exact join_counts 7 [true, true, true, true, false, true, false] [true, true, true, true, false, true, false, true] [true, true, true, true, false, true, false, false] 1 1 rfl rfl h8_175 h8_47
private theorem h7_48 : branch 8 [false, false, false, false, true, true, false] = 2 := by
  exact join_counts 7 [false, false, false, false, true, true, false] [false, false, false, false, true, true, false, true] [false, false, false, false, true, true, false, false] 1 1 rfl rfl h8_176 h8_48
private theorem h7_49 : branch 8 [true, false, false, false, true, true, false] = 2 := by
  exact join_counts 7 [true, false, false, false, true, true, false] [true, false, false, false, true, true, false, true] [true, false, false, false, true, true, false, false] 1 1 rfl rfl h8_177 h8_49
private theorem h7_50 : branch 8 [false, true, false, false, true, true, false] = 2 := by
  exact join_counts 7 [false, true, false, false, true, true, false] [false, true, false, false, true, true, false, true] [false, true, false, false, true, true, false, false] 2 0 rfl rfl h8_178 h8_50
private theorem h7_51 : branch 8 [true, true, false, false, true, true, false] = 0 := by
  exact join_counts 7 [true, true, false, false, true, true, false] [true, true, false, false, true, true, false, true] [true, true, false, false, true, true, false, false] 0 0 rfl rfl h8_179 h8_51
private theorem h7_52 : branch 8 [false, false, true, false, true, true, false] = 3 := by
  exact join_counts 7 [false, false, true, false, true, true, false] [false, false, true, false, true, true, false, true] [false, false, true, false, true, true, false, false] 1 2 rfl rfl h8_180 h8_52
private theorem h7_53 : branch 8 [true, false, true, false, true, true, false] = 2 := by
  exact join_counts 7 [true, false, true, false, true, true, false] [true, false, true, false, true, true, false, true] [true, false, true, false, true, true, false, false] 0 2 rfl rfl h8_181 h8_53
private theorem h7_54 : branch 8 [false, true, true, false, true, true, false] = 2 := by
  exact join_counts 7 [false, true, true, false, true, true, false] [false, true, true, false, true, true, false, true] [false, true, true, false, true, true, false, false] 1 1 rfl rfl h8_182 h8_54
private theorem h7_55 : branch 8 [true, true, true, false, true, true, false] = 1 := by
  exact join_counts 7 [true, true, true, false, true, true, false] [true, true, true, false, true, true, false, true] [true, true, true, false, true, true, false, false] 0 1 rfl rfl h8_183 h8_55
private theorem h7_56 : branch 8 [false, false, false, true, true, true, false] = 0 := by
  exact join_counts 7 [false, false, false, true, true, true, false] [false, false, false, true, true, true, false, true] [false, false, false, true, true, true, false, false] 0 0 rfl rfl h8_184 h8_56
private theorem h7_57 : branch 8 [true, false, false, true, true, true, false] = 1 := by
  exact join_counts 7 [true, false, false, true, true, true, false] [true, false, false, true, true, true, false, true] [true, false, false, true, true, true, false, false] 0 1 rfl rfl h8_185 h8_57
private theorem h7_58 : branch 8 [false, true, false, true, true, true, false] = 1 := by
  exact join_counts 7 [false, true, false, true, true, true, false] [false, true, false, true, true, true, false, true] [false, true, false, true, true, true, false, false] 0 1 rfl rfl h8_186 h8_58
private theorem h7_59 : branch 8 [true, true, false, true, true, true, false] = 2 := by
  exact join_counts 7 [true, true, false, true, true, true, false] [true, true, false, true, true, true, false, true] [true, true, false, true, true, true, false, false] 1 1 rfl rfl h8_187 h8_59
private theorem h7_60 : branch 8 [false, false, true, true, true, true, false] = 2 := by
  exact join_counts 7 [false, false, true, true, true, true, false] [false, false, true, true, true, true, false, true] [false, false, true, true, true, true, false, false] 1 1 rfl rfl h8_188 h8_60
private theorem h7_61 : branch 8 [true, false, true, true, true, true, false] = 1 := by
  exact join_counts 7 [true, false, true, true, true, true, false] [true, false, true, true, true, true, false, true] [true, false, true, true, true, true, false, false] 0 1 rfl rfl h8_189 h8_61
private theorem h7_62 : branch 8 [false, true, true, true, true, true, false] = 1 := by
  exact join_counts 7 [false, true, true, true, true, true, false] [false, true, true, true, true, true, false, true] [false, true, true, true, true, true, false, false] 1 0 rfl rfl h8_190 h8_62
private theorem h7_63 : branch 8 [true, true, true, true, true, true, false] = 0 := by
  exact join_counts 7 [true, true, true, true, true, true, false] [true, true, true, true, true, true, false, true] [true, true, true, true, true, true, false, false] 0 0 rfl rfl h8_191 h8_63
private theorem h7_64 : branch 8 [false, false, false, false, false, false, true] = 0 := by
  exact join_counts 7 [false, false, false, false, false, false, true] [false, false, false, false, false, false, true, true] [false, false, false, false, false, false, true, false] 0 0 rfl rfl h8_192 h8_64
private theorem h7_65 : branch 8 [true, false, false, false, false, false, true] = 2 := by
  exact join_counts 7 [true, false, false, false, false, false, true] [true, false, false, false, false, false, true, true] [true, false, false, false, false, false, true, false] 2 0 rfl rfl h8_193 h8_65
private theorem h7_66 : branch 8 [false, true, false, false, false, false, true] = 2 := by
  exact join_counts 7 [false, true, false, false, false, false, true] [false, true, false, false, false, false, true, true] [false, true, false, false, false, false, true, false] 1 1 rfl rfl h8_194 h8_66
private theorem h7_67 : branch 8 [true, true, false, false, false, false, true] = 2 := by
  exact join_counts 7 [true, true, false, false, false, false, true] [true, true, false, false, false, false, true, true] [true, true, false, false, false, false, true, false] 1 1 rfl rfl h8_195 h8_67
private theorem h7_68 : branch 8 [false, false, true, false, false, false, true] = 1 := by
  exact join_counts 7 [false, false, true, false, false, false, true] [false, false, true, false, false, false, true, true] [false, false, true, false, false, false, true, false] 1 0 rfl rfl h8_196 h8_68
private theorem h7_69 : branch 8 [true, false, true, false, false, false, true] = 2 := by
  exact join_counts 7 [true, false, true, false, false, false, true] [true, false, true, false, false, false, true, true] [true, false, true, false, false, false, true, false] 1 1 rfl rfl h8_197 h8_69
private theorem h7_70 : branch 8 [false, true, true, false, false, false, true] = 2 := by
  exact join_counts 7 [false, true, true, false, false, false, true] [false, true, true, false, false, false, true, true] [false, true, true, false, false, false, true, false] 0 2 rfl rfl h8_198 h8_70
private theorem h7_71 : branch 8 [true, true, true, false, false, false, true] = 3 := by
  exact join_counts 7 [true, true, true, false, false, false, true] [true, true, true, false, false, false, true, true] [true, true, true, false, false, false, true, false] 1 2 rfl rfl h8_199 h8_71
private theorem h7_72 : branch 8 [false, false, false, true, false, false, true] = 2 := by
  exact join_counts 7 [false, false, false, true, false, false, true] [false, false, false, true, false, false, true, true] [false, false, false, true, false, false, true, false] 1 1 rfl rfl h8_200 h8_72
private theorem h7_73 : branch 8 [true, false, false, true, false, false, true] = 2 := by
  exact join_counts 7 [true, false, false, true, false, false, true] [true, false, false, true, false, false, true, true] [true, false, false, true, false, false, true, false] 1 1 rfl rfl h8_201 h8_73
private theorem h7_74 : branch 8 [false, true, false, true, false, false, true] = 2 := by
  exact join_counts 7 [false, true, false, true, false, false, true] [false, true, false, true, false, false, true, true] [false, true, false, true, false, false, true, false] 0 2 rfl rfl h8_202 h8_74
private theorem h7_75 : branch 8 [true, true, false, true, false, false, true] = 0 := by
  exact join_counts 7 [true, true, false, true, false, false, true] [true, true, false, true, false, false, true, true] [true, true, false, true, false, false, true, false] 0 0 rfl rfl h8_203 h8_75
private theorem h7_76 : branch 8 [false, false, true, true, false, false, true] = 2 := by
  exact join_counts 7 [false, false, true, true, false, false, true] [false, false, true, true, false, false, true, true] [false, false, true, true, false, false, true, false] 1 1 rfl rfl h8_204 h8_76
private theorem h7_77 : branch 8 [true, false, true, true, false, false, true] = 2 := by
  exact join_counts 7 [true, false, true, true, false, false, true] [true, false, true, true, false, false, true, true] [true, false, true, true, false, false, true, false] 2 0 rfl rfl h8_205 h8_77
private theorem h7_78 : branch 8 [false, true, true, true, false, false, true] = 2 := by
  exact join_counts 7 [false, true, true, true, false, false, true] [false, true, true, true, false, false, true, true] [false, true, true, true, false, false, true, false] 1 1 rfl rfl h8_206 h8_78
private theorem h7_79 : branch 8 [true, true, true, true, false, false, true] = 0 := by
  exact join_counts 7 [true, true, true, true, false, false, true] [true, true, true, true, false, false, true, true] [true, true, true, true, false, false, true, false] 0 0 rfl rfl h8_207 h8_79
private theorem h7_80 : branch 8 [false, false, false, false, true, false, true] = 1 := by
  exact join_counts 7 [false, false, false, false, true, false, true] [false, false, false, false, true, false, true, true] [false, false, false, false, true, false, true, false] 1 0 rfl rfl h8_208 h8_80
private theorem h7_81 : branch 8 [true, false, false, false, true, false, true] = 2 := by
  exact join_counts 7 [true, false, false, false, true, false, true] [true, false, false, false, true, false, true, true] [true, false, false, false, true, false, true, false] 1 1 rfl rfl h8_209 h8_81
private theorem h7_82 : branch 8 [false, true, false, false, true, false, true] = 2 := by
  exact join_counts 7 [false, true, false, false, true, false, true] [false, true, false, false, true, false, true, true] [false, true, false, false, true, false, true, false] 1 1 rfl rfl h8_210 h8_82
private theorem h7_83 : branch 8 [true, true, false, false, true, false, true] = 2 := by
  exact join_counts 7 [true, true, false, false, true, false, true] [true, true, false, false, true, false, true, true] [true, true, false, false, true, false, true, false] 2 0 rfl rfl h8_211 h8_83
private theorem h7_84 : branch 8 [false, false, true, false, true, false, true] = 2 := by
  exact join_counts 7 [false, false, true, false, true, false, true] [false, false, true, false, true, false, true, true] [false, false, true, false, true, false, true, false] 0 2 rfl rfl h8_212 h8_84
private theorem h7_85 : branch 8 [true, false, true, false, true, false, true] = 0 := by
  exact join_counts 7 [true, false, true, false, true, false, true] [true, false, true, false, true, false, true, true] [true, false, true, false, true, false, true, false] 0 0 rfl rfl h8_213 h8_85
private theorem h7_86 : branch 8 [false, true, true, false, true, false, true] = 2 := by
  exact join_counts 7 [false, true, true, false, true, false, true] [false, true, true, false, true, false, true, true] [false, true, true, false, true, false, true, false] 1 1 rfl rfl h8_214 h8_86
private theorem h7_87 : branch 8 [true, true, true, false, true, false, true] = 1 := by
  exact join_counts 7 [true, true, true, false, true, false, true] [true, true, true, false, true, false, true, true] [true, true, true, false, true, false, true, false] 0 1 rfl rfl h8_215 h8_87
private theorem h7_88 : branch 8 [false, false, false, true, true, false, true] = 2 := by
  exact join_counts 7 [false, false, false, true, true, false, true] [false, false, false, true, true, false, true, true] [false, false, false, true, true, false, true, false] 0 2 rfl rfl h8_216 h8_88
private theorem h7_89 : branch 8 [true, false, false, true, true, false, true] = 3 := by
  exact join_counts 7 [true, false, false, true, true, false, true] [true, false, false, true, true, false, true, true] [true, false, false, true, true, false, true, false] 1 2 rfl rfl h8_217 h8_89
private theorem h7_90 : branch 8 [false, true, false, true, true, false, true] = 2 := by
  exact join_counts 7 [false, true, false, true, true, false, true] [false, true, false, true, true, false, true, true] [false, true, false, true, true, false, true, false] 1 1 rfl rfl h8_218 h8_90
private theorem h7_91 : branch 8 [true, true, false, true, true, false, true] = 0 := by
  exact join_counts 7 [true, true, false, true, true, false, true] [true, true, false, true, true, false, true, true] [true, true, false, true, true, false, true, false] 0 0 rfl rfl h8_219 h8_91
private theorem h7_92 : branch 8 [false, false, true, true, true, false, true] = 2 := by
  exact join_counts 7 [false, false, true, true, true, false, true] [false, false, true, true, true, false, true, true] [false, false, true, true, true, false, true, false] 1 1 rfl rfl h8_220 h8_92
private theorem h7_93 : branch 8 [true, false, true, true, true, false, true] = 1 := by
  exact join_counts 7 [true, false, true, true, true, false, true] [true, false, true, true, true, false, true, true] [true, false, true, true, true, false, true, false] 0 1 rfl rfl h8_221 h8_93
private theorem h7_94 : branch 8 [false, true, true, true, true, false, true] = 0 := by
  exact join_counts 7 [false, true, true, true, true, false, true] [false, true, true, true, true, false, true, true] [false, true, true, true, true, false, true, false] 0 0 rfl rfl h8_222 h8_94
private theorem h7_95 : branch 8 [true, true, true, true, true, false, true] = 0 := by
  exact join_counts 7 [true, true, true, true, true, false, true] [true, true, true, true, true, false, true, true] [true, true, true, true, true, false, true, false] 0 0 rfl rfl h8_223 h8_95
private theorem h7_96 : branch 8 [false, false, false, false, false, true, true] = 1 := by
  exact join_counts 7 [false, false, false, false, false, true, true] [false, false, false, false, false, true, true, true] [false, false, false, false, false, true, true, false] 0 1 rfl rfl h8_224 h8_96
private theorem h7_97 : branch 8 [true, false, false, false, false, true, true] = 2 := by
  exact join_counts 7 [true, false, false, false, false, true, true] [true, false, false, false, false, true, true, true] [true, false, false, false, false, true, true, false] 0 2 rfl rfl h8_225 h8_97
private theorem h7_98 : branch 8 [false, true, false, false, false, true, true] = 2 := by
  exact join_counts 7 [false, true, false, false, false, true, true] [false, true, false, false, false, true, true, true] [false, true, false, false, false, true, true, false] 1 1 rfl rfl h8_226 h8_98
private theorem h7_99 : branch 8 [true, true, false, false, false, true, true] = 2 := by
  exact join_counts 7 [true, true, false, false, false, true, true] [true, true, false, false, false, true, true, true] [true, true, false, false, false, true, true, false] 1 1 rfl rfl h8_227 h8_99
private theorem h7_100 : branch 8 [false, false, true, false, false, true, true] = 2 := by
  exact join_counts 7 [false, false, true, false, false, true, true] [false, false, true, false, false, true, true, true] [false, false, true, false, false, true, true, false] 1 1 rfl rfl h8_228 h8_100
private theorem h7_101 : branch 8 [true, false, true, false, false, true, true] = 2 := by
  exact join_counts 7 [true, false, true, false, false, true, true] [true, false, true, false, false, true, true, true] [true, false, true, false, false, true, true, false] 1 1 rfl rfl h8_229 h8_101
private theorem h7_102 : branch 8 [false, true, true, false, false, true, true] = 0 := by
  exact join_counts 7 [false, true, true, false, false, true, true] [false, true, true, false, false, true, true, true] [false, true, true, false, false, true, true, false] 0 0 rfl rfl h8_230 h8_102
private theorem h7_103 : branch 8 [true, true, true, false, false, true, true] = 1 := by
  exact join_counts 7 [true, true, true, false, false, true, true] [true, true, true, false, false, true, true, true] [true, true, true, false, false, true, true, false] 1 0 rfl rfl h8_231 h8_103
private theorem h7_104 : branch 8 [false, false, false, true, false, true, true] = 2 := by
  exact join_counts 7 [false, false, false, true, false, true, true] [false, false, false, true, false, true, true, true] [false, false, false, true, false, true, true, false] 1 1 rfl rfl h8_232 h8_104
private theorem h7_105 : branch 8 [true, false, false, true, false, true, true] = 2 := by
  exact join_counts 7 [true, false, false, true, false, true, true] [true, false, false, true, false, true, true, true] [true, false, false, true, false, true, true, false] 1 1 rfl rfl h8_233 h8_105
private theorem h7_106 : branch 8 [false, true, false, true, false, true, true] = 3 := by
  exact join_counts 7 [false, true, false, true, false, true, true] [false, true, false, true, false, true, true, true] [false, true, false, true, false, true, true, false] 2 1 rfl rfl h8_234 h8_106
private theorem h7_107 : branch 8 [true, true, false, true, false, true, true] = 0 := by
  exact join_counts 7 [true, true, false, true, false, true, true] [true, true, false, true, false, true, true, true] [true, true, false, true, false, true, true, false] 0 0 rfl rfl h8_235 h8_107
private theorem h7_108 : branch 8 [false, false, true, true, false, true, true] = 2 := by
  exact join_counts 7 [false, false, true, true, false, true, true] [false, false, true, true, false, true, true, true] [false, false, true, true, false, true, true, false] 0 2 rfl rfl h8_236 h8_108
private theorem h7_109 : branch 8 [true, false, true, true, false, true, true] = 0 := by
  exact join_counts 7 [true, false, true, true, false, true, true] [true, false, true, true, false, true, true, true] [true, false, true, true, false, true, true, false] 0 0 rfl rfl h8_237 h8_109
private theorem h7_110 : branch 8 [false, true, true, true, false, true, true] = 1 := by
  exact join_counts 7 [false, true, true, true, false, true, true] [false, true, true, true, false, true, true, true] [false, true, true, true, false, true, true, false] 0 1 rfl rfl h8_238 h8_110
private theorem h7_111 : branch 8 [true, true, true, true, false, true, true] = 0 := by
  exact join_counts 7 [true, true, true, true, false, true, true] [true, true, true, true, false, true, true, true] [true, true, true, true, false, true, true, false] 0 0 rfl rfl h8_239 h8_111
private theorem h7_112 : branch 8 [false, false, false, false, true, true, true] = 2 := by
  exact join_counts 7 [false, false, false, false, true, true, true] [false, false, false, false, true, true, true, true] [false, false, false, false, true, true, true, false] 1 1 rfl rfl h8_240 h8_112
private theorem h7_113 : branch 8 [true, false, false, false, true, true, true] = 2 := by
  exact join_counts 7 [true, false, false, false, true, true, true] [true, false, false, false, true, true, true, true] [true, false, false, false, true, true, true, false] 1 1 rfl rfl h8_241 h8_113
private theorem h7_114 : branch 8 [false, true, false, false, true, true, true] = 2 := by
  exact join_counts 7 [false, true, false, false, true, true, true] [false, true, false, false, true, true, true, true] [false, true, false, false, true, true, true, false] 0 2 rfl rfl h8_242 h8_114
private theorem h7_115 : branch 8 [true, true, false, false, true, true, true] = 0 := by
  exact join_counts 7 [true, true, false, false, true, true, true] [true, true, false, false, true, true, true, true] [true, true, false, false, true, true, true, false] 0 0 rfl rfl h8_243 h8_115
private theorem h7_116 : branch 8 [false, false, true, false, true, true, true] = 3 := by
  exact join_counts 7 [false, false, true, false, true, true, true] [false, false, true, false, true, true, true, true] [false, false, true, false, true, true, true, false] 2 1 rfl rfl h8_244 h8_116
private theorem h7_117 : branch 8 [true, false, true, false, true, true, true] = 0 := by
  exact join_counts 7 [true, false, true, false, true, true, true] [true, false, true, false, true, true, true, true] [true, false, true, false, true, true, true, false] 0 0 rfl rfl h8_245 h8_117
private theorem h7_118 : branch 8 [false, true, true, false, true, true, true] = 0 := by
  exact join_counts 7 [false, true, true, false, true, true, true] [false, true, true, false, true, true, true, true] [false, true, true, false, true, true, true, false] 0 0 rfl rfl h8_246 h8_118
private theorem h7_119 : branch 8 [true, true, true, false, true, true, true] = 1 := by
  exact join_counts 7 [true, true, true, false, true, true, true] [true, true, true, false, true, true, true, true] [true, true, true, false, true, true, true, false] 0 1 rfl rfl h8_247 h8_119
private theorem h7_120 : branch 8 [false, false, false, true, true, true, true] = 0 := by
  exact join_counts 7 [false, false, false, true, true, true, true] [false, false, false, true, true, true, true, true] [false, false, false, true, true, true, true, false] 0 0 rfl rfl h8_248 h8_120
private theorem h7_121 : branch 8 [true, false, false, true, true, true, true] = 1 := by
  exact join_counts 7 [true, false, false, true, true, true, true] [true, false, false, true, true, true, true, true] [true, false, false, true, true, true, true, false] 1 0 rfl rfl h8_249 h8_121
private theorem h7_122 : branch 8 [false, true, false, true, true, true, true] = 1 := by
  exact join_counts 7 [false, true, false, true, true, true, true] [false, true, false, true, true, true, true, true] [false, true, false, true, true, true, true, false] 0 1 rfl rfl h8_250 h8_122
private theorem h7_123 : branch 8 [true, true, false, true, true, true, true] = 0 := by
  exact join_counts 7 [true, true, false, true, true, true, true] [true, true, false, true, true, true, true, true] [true, true, false, true, true, true, true, false] 0 0 rfl rfl h8_251 h8_123
private theorem h7_124 : branch 8 [false, false, true, true, true, true, true] = 0 := by
  exact join_counts 7 [false, false, true, true, true, true, true] [false, false, true, true, true, true, true, true] [false, false, true, true, true, true, true, false] 0 0 rfl rfl h8_252 h8_124
private theorem h7_125 : branch 8 [true, false, true, true, true, true, true] = 1 := by
  exact join_counts 7 [true, false, true, true, true, true, true] [true, false, true, true, true, true, true, true] [true, false, true, true, true, true, true, false] 0 1 rfl rfl h8_253 h8_125
private theorem h7_126 : branch 8 [false, true, true, true, true, true, true] = 1 := by
  exact join_counts 7 [false, true, true, true, true, true, true] [false, true, true, true, true, true, true, true] [false, true, true, true, true, true, true, false] 0 1 rfl rfl h8_254 h8_126
private theorem h7_127 : branch 8 [true, true, true, true, true, true, true] = 0 := by
  exact join_counts 7 [true, true, true, true, true, true, true] [true, true, true, true, true, true, true, true] [true, true, true, true, true, true, true, false] 0 0 rfl rfl h8_255 h8_127
private theorem h6_0 : branch 9 [false, false, false, false, false, false] = 0 := by
  exact join_counts 8 [false, false, false, false, false, false] [false, false, false, false, false, false, true] [false, false, false, false, false, false, false] 0 0 rfl rfl h7_64 h7_0
private theorem h6_1 : branch 9 [true, false, false, false, false, false] = 2 := by
  exact join_counts 8 [true, false, false, false, false, false] [true, false, false, false, false, false, true] [true, false, false, false, false, false, false] 2 0 rfl rfl h7_65 h7_1
private theorem h6_2 : branch 9 [false, true, false, false, false, false] = 2 := by
  exact join_counts 8 [false, true, false, false, false, false] [false, true, false, false, false, false, true] [false, true, false, false, false, false, false] 2 0 rfl rfl h7_66 h7_2
private theorem h6_3 : branch 9 [true, true, false, false, false, false] = 4 := by
  exact join_counts 8 [true, true, false, false, false, false] [true, true, false, false, false, false, true] [true, true, false, false, false, false, false] 2 2 rfl rfl h7_67 h7_3
private theorem h6_4 : branch 9 [false, false, true, false, false, false] = 2 := by
  exact join_counts 8 [false, false, true, false, false, false] [false, false, true, false, false, false, true] [false, false, true, false, false, false, false] 1 1 rfl rfl h7_68 h7_4
private theorem h6_5 : branch 9 [true, false, true, false, false, false] = 4 := by
  exact join_counts 8 [true, false, true, false, false, false] [true, false, true, false, false, false, true] [true, false, true, false, false, false, false] 2 2 rfl rfl h7_69 h7_5
private theorem h6_6 : branch 9 [false, true, true, false, false, false] = 4 := by
  exact join_counts 8 [false, true, true, false, false, false] [false, true, true, false, false, false, true] [false, true, true, false, false, false, false] 2 2 rfl rfl h7_70 h7_6
private theorem h6_7 : branch 9 [true, true, true, false, false, false] = 6 := by
  exact join_counts 8 [true, true, true, false, false, false] [true, true, true, false, false, false, true] [true, true, true, false, false, false, false] 3 3 rfl rfl h7_71 h7_7
private theorem h6_8 : branch 9 [false, false, false, true, false, false] = 2 := by
  exact join_counts 8 [false, false, false, true, false, false] [false, false, false, true, false, false, true] [false, false, false, true, false, false, false] 2 0 rfl rfl h7_72 h7_8
private theorem h6_9 : branch 9 [true, false, false, true, false, false] = 4 := by
  exact join_counts 8 [true, false, false, true, false, false] [true, false, false, true, false, false, true] [true, false, false, true, false, false, false] 2 2 rfl rfl h7_73 h7_9
private theorem h6_10 : branch 9 [false, true, false, true, false, false] = 4 := by
  exact join_counts 8 [false, true, false, true, false, false] [false, true, false, true, false, false, true] [false, true, false, true, false, false, false] 2 2 rfl rfl h7_74 h7_10
private theorem h6_11 : branch 9 [true, true, false, true, false, false] = 0 := by
  exact join_counts 8 [true, true, false, true, false, false] [true, true, false, true, false, false, true] [true, true, false, true, false, false, false] 0 0 rfl rfl h7_75 h7_11
private theorem h6_12 : branch 9 [false, false, true, true, false, false] = 4 := by
  exact join_counts 8 [false, false, true, true, false, false] [false, false, true, true, false, false, true] [false, false, true, true, false, false, false] 2 2 rfl rfl h7_76 h7_12
private theorem h6_13 : branch 9 [true, false, true, true, false, false] = 4 := by
  exact join_counts 8 [true, false, true, true, false, false] [true, false, true, true, false, false, true] [true, false, true, true, false, false, false] 2 2 rfl rfl h7_77 h7_13
private theorem h6_14 : branch 9 [false, true, true, true, false, false] = 4 := by
  exact join_counts 8 [false, true, true, true, false, false] [false, true, true, true, false, false, true] [false, true, true, true, false, false, false] 2 2 rfl rfl h7_78 h7_14
private theorem h6_15 : branch 9 [true, true, true, true, false, false] = 2 := by
  exact join_counts 8 [true, true, true, true, false, false] [true, true, true, true, false, false, true] [true, true, true, true, false, false, false] 0 2 rfl rfl h7_79 h7_15
private theorem h6_16 : branch 9 [false, false, false, false, true, false] = 2 := by
  exact join_counts 8 [false, false, false, false, true, false] [false, false, false, false, true, false, true] [false, false, false, false, true, false, false] 1 1 rfl rfl h7_80 h7_16
private theorem h6_17 : branch 9 [true, false, false, false, true, false] = 4 := by
  exact join_counts 8 [true, false, false, false, true, false] [true, false, false, false, true, false, true] [true, false, false, false, true, false, false] 2 2 rfl rfl h7_81 h7_17
private theorem h6_18 : branch 9 [false, true, false, false, true, false] = 4 := by
  exact join_counts 8 [false, true, false, false, true, false] [false, true, false, false, true, false, true] [false, true, false, false, true, false, false] 2 2 rfl rfl h7_82 h7_18
private theorem h6_19 : branch 9 [true, true, false, false, true, false] = 4 := by
  exact join_counts 8 [true, true, false, false, true, false] [true, true, false, false, true, false, true] [true, true, false, false, true, false, false] 2 2 rfl rfl h7_83 h7_19
private theorem h6_20 : branch 9 [false, false, true, false, true, false] = 4 := by
  exact join_counts 8 [false, false, true, false, true, false] [false, false, true, false, true, false, true] [false, false, true, false, true, false, false] 2 2 rfl rfl h7_84 h7_20
private theorem h6_21 : branch 9 [true, false, true, false, true, false] = 0 := by
  exact join_counts 8 [true, false, true, false, true, false] [true, false, true, false, true, false, true] [true, false, true, false, true, false, false] 0 0 rfl rfl h7_85 h7_21
private theorem h6_22 : branch 9 [false, true, true, false, true, false] = 4 := by
  exact join_counts 8 [false, true, true, false, true, false] [false, true, true, false, true, false, true] [false, true, true, false, true, false, false] 2 2 rfl rfl h7_86 h7_22
private theorem h6_23 : branch 9 [true, true, true, false, true, false] = 2 := by
  exact join_counts 8 [true, true, true, false, true, false] [true, true, true, false, true, false, true] [true, true, true, false, true, false, false] 1 1 rfl rfl h7_87 h7_23
private theorem h6_24 : branch 9 [false, false, false, true, true, false] = 4 := by
  exact join_counts 8 [false, false, false, true, true, false] [false, false, false, true, true, false, true] [false, false, false, true, true, false, false] 2 2 rfl rfl h7_88 h7_24
private theorem h6_25 : branch 9 [true, false, false, true, true, false] = 6 := by
  exact join_counts 8 [true, false, false, true, true, false] [true, false, false, true, true, false, true] [true, false, false, true, true, false, false] 3 3 rfl rfl h7_89 h7_25
private theorem h6_26 : branch 9 [false, true, false, true, true, false] = 4 := by
  exact join_counts 8 [false, true, false, true, true, false] [false, true, false, true, true, false, true] [false, true, false, true, true, false, false] 2 2 rfl rfl h7_90 h7_26
private theorem h6_27 : branch 9 [true, true, false, true, true, false] = 2 := by
  exact join_counts 8 [true, true, false, true, true, false] [true, true, false, true, true, false, true] [true, true, false, true, true, false, false] 0 2 rfl rfl h7_91 h7_27
private theorem h6_28 : branch 9 [false, false, true, true, true, false] = 4 := by
  exact join_counts 8 [false, false, true, true, true, false] [false, false, true, true, true, false, true] [false, false, true, true, true, false, false] 2 2 rfl rfl h7_92 h7_28
private theorem h6_29 : branch 9 [true, false, true, true, true, false] = 2 := by
  exact join_counts 8 [true, false, true, true, true, false] [true, false, true, true, true, false, true] [true, false, true, true, true, false, false] 1 1 rfl rfl h7_93 h7_29
private theorem h6_30 : branch 9 [false, true, true, true, true, false] = 0 := by
  exact join_counts 8 [false, true, true, true, true, false] [false, true, true, true, true, false, true] [false, true, true, true, true, false, false] 0 0 rfl rfl h7_94 h7_30
private theorem h6_31 : branch 9 [true, true, true, true, true, false] = 2 := by
  exact join_counts 8 [true, true, true, true, true, false] [true, true, true, true, true, false, true] [true, true, true, true, true, false, false] 0 2 rfl rfl h7_95 h7_31
private theorem h6_32 : branch 9 [false, false, false, false, false, true] = 2 := by
  exact join_counts 8 [false, false, false, false, false, true] [false, false, false, false, false, true, true] [false, false, false, false, false, true, false] 1 1 rfl rfl h7_96 h7_32
private theorem h6_33 : branch 9 [true, false, false, false, false, true] = 4 := by
  exact join_counts 8 [true, false, false, false, false, true] [true, false, false, false, false, true, true] [true, false, false, false, false, true, false] 2 2 rfl rfl h7_97 h7_33
private theorem h6_34 : branch 9 [false, true, false, false, false, true] = 4 := by
  exact join_counts 8 [false, true, false, false, false, true] [false, true, false, false, false, true, true] [false, true, false, false, false, true, false] 2 2 rfl rfl h7_98 h7_34
private theorem h6_35 : branch 9 [true, true, false, false, false, true] = 4 := by
  exact join_counts 8 [true, true, false, false, false, true] [true, true, false, false, false, true, true] [true, true, false, false, false, true, false] 2 2 rfl rfl h7_99 h7_35
private theorem h6_36 : branch 9 [false, false, true, false, false, true] = 4 := by
  exact join_counts 8 [false, false, true, false, false, true] [false, false, true, false, false, true, true] [false, false, true, false, false, true, false] 2 2 rfl rfl h7_100 h7_36
private theorem h6_37 : branch 9 [true, false, true, false, false, true] = 4 := by
  exact join_counts 8 [true, false, true, false, false, true] [true, false, true, false, false, true, true] [true, false, true, false, false, true, false] 2 2 rfl rfl h7_101 h7_37
private theorem h6_38 : branch 9 [false, true, true, false, false, true] = 0 := by
  exact join_counts 8 [false, true, true, false, false, true] [false, true, true, false, false, true, true] [false, true, true, false, false, true, false] 0 0 rfl rfl h7_102 h7_38
private theorem h6_39 : branch 9 [true, true, true, false, false, true] = 2 := by
  exact join_counts 8 [true, true, true, false, false, true] [true, true, true, false, false, true, true] [true, true, true, false, false, true, false] 1 1 rfl rfl h7_103 h7_39
private theorem h6_40 : branch 9 [false, false, false, true, false, true] = 4 := by
  exact join_counts 8 [false, false, false, true, false, true] [false, false, false, true, false, true, true] [false, false, false, true, false, true, false] 2 2 rfl rfl h7_104 h7_40
private theorem h6_41 : branch 9 [true, false, false, true, false, true] = 4 := by
  exact join_counts 8 [true, false, false, true, false, true] [true, false, false, true, false, true, true] [true, false, false, true, false, true, false] 2 2 rfl rfl h7_105 h7_41
private theorem h6_42 : branch 9 [false, true, false, true, false, true] = 6 := by
  exact join_counts 8 [false, true, false, true, false, true] [false, true, false, true, false, true, true] [false, true, false, true, false, true, false] 3 3 rfl rfl h7_106 h7_42
private theorem h6_43 : branch 9 [true, true, false, true, false, true] = 2 := by
  exact join_counts 8 [true, true, false, true, false, true] [true, true, false, true, false, true, true] [true, true, false, true, false, true, false] 0 2 rfl rfl h7_107 h7_43
private theorem h6_44 : branch 9 [false, false, true, true, false, true] = 4 := by
  exact join_counts 8 [false, false, true, true, false, true] [false, false, true, true, false, true, true] [false, false, true, true, false, true, false] 2 2 rfl rfl h7_108 h7_44
private theorem h6_45 : branch 9 [true, false, true, true, false, true] = 0 := by
  exact join_counts 8 [true, false, true, true, false, true] [true, false, true, true, false, true, true] [true, false, true, true, false, true, false] 0 0 rfl rfl h7_109 h7_45
private theorem h6_46 : branch 9 [false, true, true, true, false, true] = 2 := by
  exact join_counts 8 [false, true, true, true, false, true] [false, true, true, true, false, true, true] [false, true, true, true, false, true, false] 1 1 rfl rfl h7_110 h7_46
private theorem h6_47 : branch 9 [true, true, true, true, false, true] = 2 := by
  exact join_counts 8 [true, true, true, true, false, true] [true, true, true, true, false, true, true] [true, true, true, true, false, true, false] 0 2 rfl rfl h7_111 h7_47
private theorem h6_48 : branch 9 [false, false, false, false, true, true] = 4 := by
  exact join_counts 8 [false, false, false, false, true, true] [false, false, false, false, true, true, true] [false, false, false, false, true, true, false] 2 2 rfl rfl h7_112 h7_48
private theorem h6_49 : branch 9 [true, false, false, false, true, true] = 4 := by
  exact join_counts 8 [true, false, false, false, true, true] [true, false, false, false, true, true, true] [true, false, false, false, true, true, false] 2 2 rfl rfl h7_113 h7_49
private theorem h6_50 : branch 9 [false, true, false, false, true, true] = 4 := by
  exact join_counts 8 [false, true, false, false, true, true] [false, true, false, false, true, true, true] [false, true, false, false, true, true, false] 2 2 rfl rfl h7_114 h7_50
private theorem h6_51 : branch 9 [true, true, false, false, true, true] = 0 := by
  exact join_counts 8 [true, true, false, false, true, true] [true, true, false, false, true, true, true] [true, true, false, false, true, true, false] 0 0 rfl rfl h7_115 h7_51
private theorem h6_52 : branch 9 [false, false, true, false, true, true] = 6 := by
  exact join_counts 8 [false, false, true, false, true, true] [false, false, true, false, true, true, true] [false, false, true, false, true, true, false] 3 3 rfl rfl h7_116 h7_52
private theorem h6_53 : branch 9 [true, false, true, false, true, true] = 2 := by
  exact join_counts 8 [true, false, true, false, true, true] [true, false, true, false, true, true, true] [true, false, true, false, true, true, false] 0 2 rfl rfl h7_117 h7_53
private theorem h6_54 : branch 9 [false, true, true, false, true, true] = 2 := by
  exact join_counts 8 [false, true, true, false, true, true] [false, true, true, false, true, true, true] [false, true, true, false, true, true, false] 0 2 rfl rfl h7_118 h7_54
private theorem h6_55 : branch 9 [true, true, true, false, true, true] = 2 := by
  exact join_counts 8 [true, true, true, false, true, true] [true, true, true, false, true, true, true] [true, true, true, false, true, true, false] 1 1 rfl rfl h7_119 h7_55
private theorem h6_56 : branch 9 [false, false, false, true, true, true] = 0 := by
  exact join_counts 8 [false, false, false, true, true, true] [false, false, false, true, true, true, true] [false, false, false, true, true, true, false] 0 0 rfl rfl h7_120 h7_56
private theorem h6_57 : branch 9 [true, false, false, true, true, true] = 2 := by
  exact join_counts 8 [true, false, false, true, true, true] [true, false, false, true, true, true, true] [true, false, false, true, true, true, false] 1 1 rfl rfl h7_121 h7_57
private theorem h6_58 : branch 9 [false, true, false, true, true, true] = 2 := by
  exact join_counts 8 [false, true, false, true, true, true] [false, true, false, true, true, true, true] [false, true, false, true, true, true, false] 1 1 rfl rfl h7_122 h7_58
private theorem h6_59 : branch 9 [true, true, false, true, true, true] = 2 := by
  exact join_counts 8 [true, true, false, true, true, true] [true, true, false, true, true, true, true] [true, true, false, true, true, true, false] 0 2 rfl rfl h7_123 h7_59
private theorem h6_60 : branch 9 [false, false, true, true, true, true] = 2 := by
  exact join_counts 8 [false, false, true, true, true, true] [false, false, true, true, true, true, true] [false, false, true, true, true, true, false] 0 2 rfl rfl h7_124 h7_60
private theorem h6_61 : branch 9 [true, false, true, true, true, true] = 2 := by
  exact join_counts 8 [true, false, true, true, true, true] [true, false, true, true, true, true, true] [true, false, true, true, true, true, false] 1 1 rfl rfl h7_125 h7_61
private theorem h6_62 : branch 9 [false, true, true, true, true, true] = 2 := by
  exact join_counts 8 [false, true, true, true, true, true] [false, true, true, true, true, true, true] [false, true, true, true, true, true, false] 1 1 rfl rfl h7_126 h7_62
private theorem h6_63 : branch 9 [true, true, true, true, true, true] = 0 := by
  exact join_counts 8 [true, true, true, true, true, true] [true, true, true, true, true, true, true] [true, true, true, true, true, true, false] 0 0 rfl rfl h7_127 h7_63
private theorem h5_0 : branch 10 [false, false, false, false, false] = 2 := by
  exact join_counts 9 [false, false, false, false, false] [false, false, false, false, false, true] [false, false, false, false, false, false] 2 0 rfl rfl h6_32 h6_0
private theorem h5_1 : branch 10 [true, false, false, false, false] = 6 := by
  exact join_counts 9 [true, false, false, false, false] [true, false, false, false, false, true] [true, false, false, false, false, false] 4 2 rfl rfl h6_33 h6_1
private theorem h5_2 : branch 10 [false, true, false, false, false] = 6 := by
  exact join_counts 9 [false, true, false, false, false] [false, true, false, false, false, true] [false, true, false, false, false, false] 4 2 rfl rfl h6_34 h6_2
private theorem h5_3 : branch 10 [true, true, false, false, false] = 8 := by
  exact join_counts 9 [true, true, false, false, false] [true, true, false, false, false, true] [true, true, false, false, false, false] 4 4 rfl rfl h6_35 h6_3
private theorem h5_4 : branch 10 [false, false, true, false, false] = 6 := by
  exact join_counts 9 [false, false, true, false, false] [false, false, true, false, false, true] [false, false, true, false, false, false] 4 2 rfl rfl h6_36 h6_4
private theorem h5_5 : branch 10 [true, false, true, false, false] = 8 := by
  exact join_counts 9 [true, false, true, false, false] [true, false, true, false, false, true] [true, false, true, false, false, false] 4 4 rfl rfl h6_37 h6_5
private theorem h5_6 : branch 10 [false, true, true, false, false] = 4 := by
  exact join_counts 9 [false, true, true, false, false] [false, true, true, false, false, true] [false, true, true, false, false, false] 0 4 rfl rfl h6_38 h6_6
private theorem h5_7 : branch 10 [true, true, true, false, false] = 8 := by
  exact join_counts 9 [true, true, true, false, false] [true, true, true, false, false, true] [true, true, true, false, false, false] 2 6 rfl rfl h6_39 h6_7
private theorem h5_8 : branch 10 [false, false, false, true, false] = 6 := by
  exact join_counts 9 [false, false, false, true, false] [false, false, false, true, false, true] [false, false, false, true, false, false] 4 2 rfl rfl h6_40 h6_8
private theorem h5_9 : branch 10 [true, false, false, true, false] = 8 := by
  exact join_counts 9 [true, false, false, true, false] [true, false, false, true, false, true] [true, false, false, true, false, false] 4 4 rfl rfl h6_41 h6_9
private theorem h5_10 : branch 10 [false, true, false, true, false] = 10 := by
  exact join_counts 9 [false, true, false, true, false] [false, true, false, true, false, true] [false, true, false, true, false, false] 6 4 rfl rfl h6_42 h6_10
private theorem h5_11 : branch 10 [true, true, false, true, false] = 2 := by
  exact join_counts 9 [true, true, false, true, false] [true, true, false, true, false, true] [true, true, false, true, false, false] 2 0 rfl rfl h6_43 h6_11
private theorem h5_12 : branch 10 [false, false, true, true, false] = 8 := by
  exact join_counts 9 [false, false, true, true, false] [false, false, true, true, false, true] [false, false, true, true, false, false] 4 4 rfl rfl h6_44 h6_12
private theorem h5_13 : branch 10 [true, false, true, true, false] = 4 := by
  exact join_counts 9 [true, false, true, true, false] [true, false, true, true, false, true] [true, false, true, true, false, false] 0 4 rfl rfl h6_45 h6_13
private theorem h5_14 : branch 10 [false, true, true, true, false] = 6 := by
  exact join_counts 9 [false, true, true, true, false] [false, true, true, true, false, true] [false, true, true, true, false, false] 2 4 rfl rfl h6_46 h6_14
private theorem h5_15 : branch 10 [true, true, true, true, false] = 4 := by
  exact join_counts 9 [true, true, true, true, false] [true, true, true, true, false, true] [true, true, true, true, false, false] 2 2 rfl rfl h6_47 h6_15
private theorem h5_16 : branch 10 [false, false, false, false, true] = 6 := by
  exact join_counts 9 [false, false, false, false, true] [false, false, false, false, true, true] [false, false, false, false, true, false] 4 2 rfl rfl h6_48 h6_16
private theorem h5_17 : branch 10 [true, false, false, false, true] = 8 := by
  exact join_counts 9 [true, false, false, false, true] [true, false, false, false, true, true] [true, false, false, false, true, false] 4 4 rfl rfl h6_49 h6_17
private theorem h5_18 : branch 10 [false, true, false, false, true] = 8 := by
  exact join_counts 9 [false, true, false, false, true] [false, true, false, false, true, true] [false, true, false, false, true, false] 4 4 rfl rfl h6_50 h6_18
private theorem h5_19 : branch 10 [true, true, false, false, true] = 4 := by
  exact join_counts 9 [true, true, false, false, true] [true, true, false, false, true, true] [true, true, false, false, true, false] 0 4 rfl rfl h6_51 h6_19
private theorem h5_20 : branch 10 [false, false, true, false, true] = 10 := by
  exact join_counts 9 [false, false, true, false, true] [false, false, true, false, true, true] [false, false, true, false, true, false] 6 4 rfl rfl h6_52 h6_20
private theorem h5_21 : branch 10 [true, false, true, false, true] = 2 := by
  exact join_counts 9 [true, false, true, false, true] [true, false, true, false, true, true] [true, false, true, false, true, false] 2 0 rfl rfl h6_53 h6_21
private theorem h5_22 : branch 10 [false, true, true, false, true] = 6 := by
  exact join_counts 9 [false, true, true, false, true] [false, true, true, false, true, true] [false, true, true, false, true, false] 2 4 rfl rfl h6_54 h6_22
private theorem h5_23 : branch 10 [true, true, true, false, true] = 4 := by
  exact join_counts 9 [true, true, true, false, true] [true, true, true, false, true, true] [true, true, true, false, true, false] 2 2 rfl rfl h6_55 h6_23
private theorem h5_24 : branch 10 [false, false, false, true, true] = 4 := by
  exact join_counts 9 [false, false, false, true, true] [false, false, false, true, true, true] [false, false, false, true, true, false] 0 4 rfl rfl h6_56 h6_24
private theorem h5_25 : branch 10 [true, false, false, true, true] = 8 := by
  exact join_counts 9 [true, false, false, true, true] [true, false, false, true, true, true] [true, false, false, true, true, false] 2 6 rfl rfl h6_57 h6_25
private theorem h5_26 : branch 10 [false, true, false, true, true] = 6 := by
  exact join_counts 9 [false, true, false, true, true] [false, true, false, true, true, true] [false, true, false, true, true, false] 2 4 rfl rfl h6_58 h6_26
private theorem h5_27 : branch 10 [true, true, false, true, true] = 4 := by
  exact join_counts 9 [true, true, false, true, true] [true, true, false, true, true, true] [true, true, false, true, true, false] 2 2 rfl rfl h6_59 h6_27
private theorem h5_28 : branch 10 [false, false, true, true, true] = 6 := by
  exact join_counts 9 [false, false, true, true, true] [false, false, true, true, true, true] [false, false, true, true, true, false] 2 4 rfl rfl h6_60 h6_28
private theorem h5_29 : branch 10 [true, false, true, true, true] = 4 := by
  exact join_counts 9 [true, false, true, true, true] [true, false, true, true, true, true] [true, false, true, true, true, false] 2 2 rfl rfl h6_61 h6_29
private theorem h5_30 : branch 10 [false, true, true, true, true] = 2 := by
  exact join_counts 9 [false, true, true, true, true] [false, true, true, true, true, true] [false, true, true, true, true, false] 2 0 rfl rfl h6_62 h6_30
private theorem h5_31 : branch 10 [true, true, true, true, true] = 2 := by
  exact join_counts 9 [true, true, true, true, true] [true, true, true, true, true, true] [true, true, true, true, true, false] 0 2 rfl rfl h6_63 h6_31
private theorem h4_0 : branch 11 [false, false, false, false] = 8 := by
  exact join_counts 10 [false, false, false, false] [false, false, false, false, true] [false, false, false, false, false] 6 2 rfl rfl h5_16 h5_0
private theorem h4_1 : branch 11 [true, false, false, false] = 14 := by
  exact join_counts 10 [true, false, false, false] [true, false, false, false, true] [true, false, false, false, false] 8 6 rfl rfl h5_17 h5_1
private theorem h4_2 : branch 11 [false, true, false, false] = 14 := by
  exact join_counts 10 [false, true, false, false] [false, true, false, false, true] [false, true, false, false, false] 8 6 rfl rfl h5_18 h5_2
private theorem h4_3 : branch 11 [true, true, false, false] = 12 := by
  exact join_counts 10 [true, true, false, false] [true, true, false, false, true] [true, true, false, false, false] 4 8 rfl rfl h5_19 h5_3
private theorem h4_4 : branch 11 [false, false, true, false] = 16 := by
  exact join_counts 10 [false, false, true, false] [false, false, true, false, true] [false, false, true, false, false] 10 6 rfl rfl h5_20 h5_4
private theorem h4_5 : branch 11 [true, false, true, false] = 10 := by
  exact join_counts 10 [true, false, true, false] [true, false, true, false, true] [true, false, true, false, false] 2 8 rfl rfl h5_21 h5_5
private theorem h4_6 : branch 11 [false, true, true, false] = 10 := by
  exact join_counts 10 [false, true, true, false] [false, true, true, false, true] [false, true, true, false, false] 6 4 rfl rfl h5_22 h5_6
private theorem h4_7 : branch 11 [true, true, true, false] = 12 := by
  exact join_counts 10 [true, true, true, false] [true, true, true, false, true] [true, true, true, false, false] 4 8 rfl rfl h5_23 h5_7
private theorem h4_8 : branch 11 [false, false, false, true] = 10 := by
  exact join_counts 10 [false, false, false, true] [false, false, false, true, true] [false, false, false, true, false] 4 6 rfl rfl h5_24 h5_8
private theorem h4_9 : branch 11 [true, false, false, true] = 16 := by
  exact join_counts 10 [true, false, false, true] [true, false, false, true, true] [true, false, false, true, false] 8 8 rfl rfl h5_25 h5_9
private theorem h4_10 : branch 11 [false, true, false, true] = 16 := by
  exact join_counts 10 [false, true, false, true] [false, true, false, true, true] [false, true, false, true, false] 6 10 rfl rfl h5_26 h5_10
private theorem h4_11 : branch 11 [true, true, false, true] = 6 := by
  exact join_counts 10 [true, true, false, true] [true, true, false, true, true] [true, true, false, true, false] 4 2 rfl rfl h5_27 h5_11
private theorem h4_12 : branch 11 [false, false, true, true] = 14 := by
  exact join_counts 10 [false, false, true, true] [false, false, true, true, true] [false, false, true, true, false] 6 8 rfl rfl h5_28 h5_12
private theorem h4_13 : branch 11 [true, false, true, true] = 8 := by
  exact join_counts 10 [true, false, true, true] [true, false, true, true, true] [true, false, true, true, false] 4 4 rfl rfl h5_29 h5_13
private theorem h4_14 : branch 11 [false, true, true, true] = 8 := by
  exact join_counts 10 [false, true, true, true] [false, true, true, true, true] [false, true, true, true, false] 2 6 rfl rfl h5_30 h5_14
private theorem h4_15 : branch 11 [true, true, true, true] = 6 := by
  exact join_counts 10 [true, true, true, true] [true, true, true, true, true] [true, true, true, true, false] 2 4 rfl rfl h5_31 h5_15
private theorem h3_0 : branch 12 [false, false, false] = 18 := by
  exact join_counts 11 [false, false, false] [false, false, false, true] [false, false, false, false] 10 8 rfl rfl h4_8 h4_0
private theorem h3_1 : branch 12 [true, false, false] = 30 := by
  exact join_counts 11 [true, false, false] [true, false, false, true] [true, false, false, false] 16 14 rfl rfl h4_9 h4_1
private theorem h3_2 : branch 12 [false, true, false] = 30 := by
  exact join_counts 11 [false, true, false] [false, true, false, true] [false, true, false, false] 16 14 rfl rfl h4_10 h4_2
private theorem h3_3 : branch 12 [true, true, false] = 18 := by
  exact join_counts 11 [true, true, false] [true, true, false, true] [true, true, false, false] 6 12 rfl rfl h4_11 h4_3
private theorem h3_4 : branch 12 [false, false, true] = 30 := by
  exact join_counts 11 [false, false, true] [false, false, true, true] [false, false, true, false] 14 16 rfl rfl h4_12 h4_4
private theorem h3_5 : branch 12 [true, false, true] = 18 := by
  exact join_counts 11 [true, false, true] [true, false, true, true] [true, false, true, false] 8 10 rfl rfl h4_13 h4_5
private theorem h3_6 : branch 12 [false, true, true] = 18 := by
  exact join_counts 11 [false, true, true] [false, true, true, true] [false, true, true, false] 8 10 rfl rfl h4_14 h4_6
private theorem h3_7 : branch 12 [true, true, true] = 18 := by
  exact join_counts 11 [true, true, true] [true, true, true, true] [true, true, true, false] 6 12 rfl rfl h4_15 h4_7
private theorem h2_0 : branch 13 [false, false] = 48 := by
  exact join_counts 12 [false, false] [false, false, true] [false, false, false] 30 18 rfl rfl h3_4 h3_0
private theorem h2_1 : branch 13 [true, false] = 48 := by
  exact join_counts 12 [true, false] [true, false, true] [true, false, false] 18 30 rfl rfl h3_5 h3_1
private theorem h2_2 : branch 13 [false, true] = 48 := by
  exact join_counts 12 [false, true] [false, true, true] [false, true, false] 18 30 rfl rfl h3_6 h3_2
private theorem h2_3 : branch 13 [true, true] = 36 := by
  exact join_counts 12 [true, true] [true, true, true] [true, true, false] 18 18 rfl rfl h3_7 h3_3
private theorem h1_0 : branch 14 [false] = 96 := by
  exact join_counts 13 [false] [false, true] [false, false] 48 48 rfl rfl h2_2 h2_0
private theorem h1_1 : branch 14 [true] = 84 := by
  exact join_counts 13 [true] [true, true] [true, false] 36 48 rfl rfl h2_3 h2_1
private theorem h0_0 : branch 15 [] = 180 := by
  exact join_counts 14 [] [true] [false] 84 96 rfl rfl h1_1 h1_0
end PEqualNP.Outside.L_meta_119403_aux

open PEqualNP.Outside.L_meta_119403_aux in
theorem PEqualNP.Outside.L_meta_119403 : (Finset.univ.filter (fun x : Fin 15 → Bool =>
    (List.ofFn x).count true = 7 ∧
    ¬ (∃ S : Finset (Fin 6), S.card = 4 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ∧
    ∀ a : Fin 6, (Finset.univ.filter (fun b : Fin 6 => b ≠ a ∧ (List.ofFn x).getD (max (a : ℕ) (b : ℕ) * (max (a : ℕ) (b : ℕ) - 1) / 2 + min (a : ℕ) (b : ℕ)) false = true)).card ≤ 1 ∨ 3 ≤ (Finset.univ.filter (fun b : Fin 6 => b ≠ a ∧ (List.ofFn x).getD (max (a : ℕ) (b : ℕ) * (max (a : ℕ) (b : ℕ) - 1) / 2 + min (a : ℕ) (b : ℕ)) false = true)).card)).card = 180 := by
  rw [card_sum]
  apply Eq.trans (Finset.sum_congr rfl (fun x _ => (match_weight (List.ofFn x)).trans ((eq_fast (List.ofFn x)).trans (eq_packed (List.ofFn x)))))
  have root := h0_0
  unfold branch at root
  exact (cube_eq 15 packedWeight).symm.trans root
