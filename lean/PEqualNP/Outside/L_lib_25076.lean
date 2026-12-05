import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25076

open Finset

lemma card_swap {s : ℕ} (Q : Fin s → Fin s → Prop) [DecidableRel Q] :
    (univ.filter fun p : Fin s × Fin s => Q p.1 p.2).card =
    (univ.filter fun p : Fin s × Fin s => Q p.2 p.1).card := by
  refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
  · intro p hp; simpa using hp
  · intro p _ q _ h; simpa using h
  · intro q hq; exact ⟨q.swap, by simpa using hq, by simp⟩

lemma lower {s : ℕ} (Adj : Fin s → Fin s → Prop) [DecidableRel Adj]
    (hsym : ∀ x y, Adj x y → Adj y x) (c : Fin s → Fin 3) (hc : ∀ x y, Adj x y → c x ≠ c y)
    (huniq : ∀ c' : Fin s → Fin 3, (∀ x y, Adj x y → c' x ≠ c' y) →
      ∃ π : Equiv.Perm (Fin 3), ∀ v, c' v = π (c v))
    (a b : Fin 3) (hab : a ≠ b) (hne : ∃ v, c v = a) :
    2 * (univ.filter fun v : Fin s => c v = a ∨ c v = b).card ≤
      (univ.filter fun p : Fin s × Fin s =>
        Adj p.1 p.2 ∧ (c p.1 = a ∨ c p.1 = b) ∧ (c p.2 = a ∨ c p.2 = b)).card + 2 := by
  classical
  let S := {v : Fin s // c v = a ∨ c v = b}
  let H : SimpleGraph S :=
    { Adj := fun x y => Adj x.1 y.1
      symm := ⟨fun x y h => hsym _ _ h⟩
      loopless := ⟨fun x h => hc _ _ h rfl⟩ }
  have hconn : H.Connected := by
    obtain ⟨v0, hv0⟩ := hne
    haveI : Nonempty S := ⟨⟨v0, Or.inl hv0⟩⟩
    refine ⟨?_⟩
    intro u w
    by_contra hnr
    let c' : Fin s → Fin 3 := fun v =>
      if h : c v = a ∨ c v = b then
        (if H.Reachable u ⟨v, h⟩ then Equiv.swap a b (c v) else c v)
      else c v
    have hc' : ∀ x y, Adj x y → c' x ≠ c' y := by
      intro x y hxy
      have hne := hc x y hxy
      by_cases hx : c x = a ∨ c x = b
      · by_cases hy : c y = a ∨ c y = b
        · have hR : H.Reachable u ⟨x, hx⟩ ↔ H.Reachable u ⟨y, hy⟩ := by
            have hadj : H.Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
            exact ⟨fun r => r.trans hadj.reachable, fun r => r.trans hadj.symm.reachable⟩
          simp only [c', dif_pos hx, dif_pos hy]
          by_cases hr : H.Reachable u ⟨x, hx⟩
          · rw [if_pos hr, if_pos (hR.mp hr)]
            exact fun h => hne ((Equiv.swap a b).injective h)
          · rw [if_neg hr, if_neg (fun h => hr (hR.mpr h))]
            exact hne
        · simp only [c', dif_pos hx, dif_neg hy]
          push_neg at hy
          split_ifs
          · intro h; rw [← h] at hy
            rcases hx with hx | hx <;> rw [hx] at hy <;> simp [Equiv.swap_apply_left,
              Equiv.swap_apply_right] at hy
          · intro h; rw [← h] at hy; rcases hx with hx | hx
            · exact hy.1 hx
            · exact hy.2 hx
      · by_cases hy : c y = a ∨ c y = b
        · simp only [c', dif_neg hx, dif_pos hy]
          push_neg at hx
          split_ifs
          · intro h; rw [h] at hx
            rcases hy with hy | hy <;> rw [hy] at hx <;> simp [Equiv.swap_apply_left,
              Equiv.swap_apply_right] at hx
          · intro h; rw [h] at hx; rcases hy with hy | hy
            · exact hx.1 hy
            · exact hx.2 hy
        · simp only [c', dif_neg hx, dif_neg hy]
          exact hne
    obtain ⟨π, hπ⟩ := huniq c' hc'
    have hu := hπ u.1
    have hw := hπ w.1
    simp only [c', dif_pos u.2, dif_pos w.2] at hu hw
    rw [if_pos (SimpleGraph.Reachable.refl u)] at hu
    rw [if_neg hnr] at hw

    have hu2 := u.2
    have hw2 := w.2
    rcases hu2 with hu2 | hu2 <;> rcases hw2 with hw2 | hw2 <;>
      rw [hu2] at hu <;> rw [hw2] at hw <;>
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at hu
    · exact hab (by rw [← hu] at hw; exact hw)
    · exact hab (π.injective (hw.symm.trans hu).symm |>.symm ▸ rfl) |>.elim
    · exact hab (π.injective (hu.symm.trans hw)).symm |>.elim
    · exact hab (by rw [← hu] at hw; exact hw.symm)
  have h1 := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] at h1
  have h2 := SimpleGraph.dart_card_eq_twice_card_edges H
  have hS : Fintype.card S = (univ.filter fun v : Fin s => c v = a ∨ c v = b).card :=
    Fintype.card_subtype _
  have hD : Fintype.card H.Dart ≤ (univ.filter fun p : Fin s × Fin s =>
        Adj p.1 p.2 ∧ (c p.1 = a ∨ c p.1 = b) ∧ (c p.2 = a ∨ c p.2 = b)).card := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun d => (d.fst.1, d.snd.1)) ?_ ?_
    · intro d _
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
      exact ⟨d.adj, d.fst.2, d.snd.2⟩
    · intro d _ e _ h
      simp only [Prod.mk.injEq] at h
      exact SimpleGraph.Dart.ext _ _ (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
  omega

lemma ind_sum {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (univ.filter P).card = ∑ x, if P x then 1 else 0 := by
  rw [Finset.card_filter]

lemma ptP (A : Prop) [Decidable A] (i j a b : Fin 3) (h : A → i ≠ j) :
    ((if A ∧ (i = a ∨ i = b) ∧ (j = a ∨ j = b) then 1 else 0) +
      (if A ∧ i = a ∧ j = a then 1 else 0) : ℕ) =
    (if A ∧ i = a ∧ j = b then 1 else 0) + (if A ∧ i = b ∧ j = a then 1 else 0) := by
  by_cases hA : A
  · have h' := h hA
    simp only [hA, true_and]
    clear h hA
    revert h'; revert i j a b; decide
  · simp [hA]

lemma ptS (i a b : Fin 3) (hab : a ≠ b) :
    ((if i = a ∨ i = b then 1 else 0) : ℕ) = (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
  revert hab; revert i a b; decide

lemma pt3 (i : Fin 3) :
    ((if i = 0 then 1 else 0) + (if i = 1 then 1 else 0) + (if i = 2 then 1 else 0) : ℕ) = 1 := by
  revert i; decide

lemma ptD (A : Prop) [Decidable A] (i j : Fin 3) (h : A → i ≠ j) :
    ((if A then 1 else 0) : ℕ) =
    (if A ∧ i = 0 ∧ j = 1 then 1 else 0) + (if A ∧ i = 1 ∧ j = 0 then 1 else 0) +
    (if A ∧ i = 0 ∧ j = 2 then 1 else 0) + (if A ∧ i = 2 ∧ j = 0 then 1 else 0) +
    (if A ∧ i = 1 ∧ j = 2 then 1 else 0) + (if A ∧ i = 2 ∧ j = 1 then 1 else 0) := by
  by_cases hA : A
  · have h' := h hA
    simp only [hA, true_and, ite_true]
    clear h hA
    revert h'; revert i j; decide
  · simp [hA]

lemma pairs (a b : Fin 3) (hab : a ≠ b) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨
      (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by
  revert hab; revert a b; decide

end PEqualNP.Outside.L_lib_25076

open Finset in
theorem PEqualNP.Outside.L_lib_25076 : (
  ∀ (s : ℕ) (Adj : Fin s → Fin s → Prop) [DecidableRel Adj],
    (∀ x y, Adj x y → Adj y x) →
    ∀ c : Fin s → Fin 3, (∀ x y, Adj x y → c x ≠ c y) →
    (∀ c' : Fin s → Fin 3, (∀ x y, Adj x y → c' x ≠ c' y) →
      ∃ π : Equiv.Perm (Fin 3), ∀ v, c' v = π (c v)) →
    (∀ k : Fin 3, ∃ v, c v = k) →
    2 * s = (Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2 ∧ Adj p.1 p.2).card + 3 →
    ∀ a b : Fin 3, a ≠ b →
    (Finset.univ.filter fun p : Fin s × Fin s => Adj p.1 p.2 ∧ c p.1 = a ∧ c p.2 = b).card + 1 =
    (Finset.univ.filter fun v : Fin s => c v = a ∨ c v = b).card
  ) := by
  intro s Adj _ hsym c hc huniq hsurj hcount a b hab
  obtain ⟨E, hE⟩ : ∃ E : Fin 3 → Fin 3 → ℕ, ∀ a b, E a b =
      (univ.filter fun p : Fin s × Fin s => Adj p.1 p.2 ∧ c p.1 = a ∧ c p.2 = b).card :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : Fin 3 → ℕ, ∀ a, n a = (univ.filter fun v : Fin s => c v = a).card :=
    ⟨_, fun _ => rfl⟩
  have hswap : ∀ a b, E a b = E b a := by
    intro a b
    have hsw := L_lib_25076.card_swap (fun x y => Adj x y ∧ c x = a ∧ c y = b)
    rw [hE, hE, hsw]
    congr 1
    apply Finset.filter_congr
    intro p _
    exact ⟨fun h => ⟨hsym _ _ h.1, h.2.2, h.2.1⟩, fun h => ⟨hsym _ _ h.1, h.2.2, h.2.1⟩⟩
  have hP : ∀ a b, (univ.filter fun p : Fin s × Fin s =>
        Adj p.1 p.2 ∧ (c p.1 = a ∨ c p.1 = b) ∧ (c p.2 = a ∨ c p.2 = b)).card + E a a =
        E a b + E b a := by
    intro a b
    rw [hE, hE, hE, L_lib_25076.ind_sum, L_lib_25076.ind_sum, L_lib_25076.ind_sum,
      L_lib_25076.ind_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun p _ => L_lib_25076.ptP _ _ _ a b (hc _ _))
  have hEaa : ∀ a, E a a = 0 := by
    intro a
    rw [hE, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ h
    exact hc _ _ h.1 (h.2.1.trans h.2.2.symm)
  have hS : ∀ a b, a ≠ b → (univ.filter fun v : Fin s => c v = a ∨ c v = b).card = n a + n b := by
    intro a b hab
    rw [hn, hn, L_lib_25076.ind_sum, L_lib_25076.ind_sum, L_lib_25076.ind_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => L_lib_25076.ptS _ a b hab)
  have hsum : n 0 + n 1 + n 2 = s := by
    rw [hn, hn, hn, L_lib_25076.ind_sum, L_lib_25076.ind_sum, L_lib_25076.ind_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    trans ∑ _v : Fin s, (1 : ℕ)
    · exact Finset.sum_congr rfl (fun v _ => L_lib_25076.pt3 _)
    · simp
  have hD : (univ.filter fun p : Fin s × Fin s => Adj p.1 p.2).card =
      E 0 1 + E 1 0 + E 0 2 + E 2 0 + E 1 2 + E 2 1 := by
    rw [hE, hE, hE, hE, hE, hE]
    simp only [L_lib_25076.ind_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun p _ => L_lib_25076.ptD _ _ _ (hc _ _))
  have he : (univ.filter fun p : Fin s × Fin s => Adj p.1 p.2).card =
      2 * (Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2 ∧ Adj p.1 p.2).card := by
    have h1 : (univ.filter fun p : Fin s × Fin s => Adj p.1 p.2).card =
        (Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2 ∧ Adj p.1 p.2).card +
        (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1 ∧ Adj p.2 p.1).card := by
      simp only [L_lib_25076.ind_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hA : Adj p.1 p.2
      · have hne : p.1 ≠ p.2 := fun h => hc _ _ hA (by rw [h])
        have hA' := hsym _ _ hA
        rcases lt_or_gt_of_ne hne with h | h
        · simp [hA, h, not_lt_of_gt h]
        · simp [hA, hA', h, not_lt_of_gt h]
      · have hA' : ¬ Adj p.2 p.1 := fun h => hA (hsym _ _ h)
        simp [hA, hA']
    rw [h1, ← L_lib_25076.card_swap (fun x y => x < y ∧ Adj x y)]
    ring
  have hlow : ∀ a b, a ≠ b → 2 * (univ.filter fun v : Fin s => c v = a ∨ c v = b).card ≤
      E a b + E b a + 2 := by
    intro a b hab
    have := L_lib_25076.lower Adj hsym c hc huniq a b hab (hsurj a)
    have := hP a b
    rw [hEaa] at this
    omega
  have h01 := hlow 0 1 (by decide)
  have h02 := hlow 0 2 (by decide)
  have h12 := hlow 1 2 (by decide)
  have hS01 := hS 0 1 (by decide)
  have hS02 := hS 0 2 (by decide)
  have hS12 := hS 1 2 (by decide)
  have hS10 := hS 1 0 (by decide)
  have hS20 := hS 2 0 (by decide)
  have hS21 := hS 2 1 (by decide)
  have e10 := hswap 1 0
  have e20 := hswap 2 0
  have e21 := hswap 2 1
  rw [← hE]
  have hcases : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨
      (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by
    exact L_lib_25076.pairs a b hab
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    omega
