import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27642

open Finset BigOperators

def bit (p : Bool) : ZMod 2 := if p then 1 else 0

def neB (a b : Fin 3) : ZMod 2 := if a = b then 0 else 1

def T (c : Fin 13 → Fin 3) : ZMod 2 :=
  ∑ i : Fin 13, neB (c i) (c (i + 2))

theorem sum_shift (k : Fin 13) (f : Fin 13 → ZMod 2) :
    ∑ i : Fin 13, f (i + k) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight k) f

theorem sum13 : ∑ _i : Fin 13, (1 : ZMod 2) = 1 := by
  decide

theorem add_self_zero (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

def miss (a b : Fin 3) : Fin 3 :=
  if a = b then a + 1 else -a - b

def px (c : Fin 3) : ZMod 2 := if c = 0 ∨ c = 2 then 1 else 0

def qx (c : Fin 3) : ZMod 2 := if c = 0 then 0 else 1

def prev (i : Fin 13) : Fin 13 := i + 12

def canon (c : Fin 13 → Fin 3) : Fin 13 → Fin 3 :=
  fun i => miss (c (prev i)) (c (i + 1))

def IsExt (c e : Fin 13 → Fin 3) : Prop :=
  ∀ i, e i ≠ c (prev i) ∧ e i ≠ c (i + 1)

theorem step_id : ∀ a b d : Fin 3,
    neB (miss a b) (miss b d) =
      neB a b + bit (b = a + 1) + bit (d = b + 1) := by
  decide

theorem ne_omega : ∀ a b : Fin 3,
    neB a b = px a * qx b + px b * qx a := by
  decide

theorem force_expand : ∀ a b α : Fin 3,
    bit (decide (a ≠ b) && decide (miss a b = α)) =
      (1 + px α) * (1 + qx α) + (1 + px α) * (qx a + qx b) +
        (1 + qx α) * (px a + px b) + (px a + px b) * (qx a + qx b) := by
  decide

theorem alpha_zero : ∀ α : Fin 3, (1 + px α) * (1 + qx α) = 0 := by
  decide

theorem eq_step : ∀ a b d : Fin 3, a ≠ b → b ≠ d →
    bit (a = d) = bit (b = a + 1) + bit (d = b + 1) := by
  decide

theorem bit_not : ∀ a b : Fin 3, neB a b = 1 + bit (a = b) := by
  decide

theorem bit_comm : ∀ a b : Fin 3, neB a b = neB b a := by
  decide

theorem canon_avoids : ∀ a b : Fin 3, miss a b ≠ a ∧ miss a b ≠ b := by
  decide

theorem unique_miss : ∀ a b x : Fin 3, a ≠ b → x ≠ a → x ≠ b → x = miss a b := by
  decide

theorem ineq_flips : ∀ a x x' y : Fin 3, x ≠ a → x' ≠ a → x ≠ x' → y ≠ a →
    neB x y + neB x' y = 1 := by
  decide

theorem one_one : ∀ i : Fin 13, (i + 1) + 1 = i + 2 := by decide
theorem one_two : ∀ i : Fin 13, (i + 1) + 2 = i + 3 := by decide
theorem prev_two : ∀ i : Fin 13, prev i + 2 = i + 1 := by decide
theorem two_prev : ∀ i : Fin 13, prev (i + 2) = i + 1 := by decide
theorem two_one : ∀ i : Fin 13, (i + 2) + 1 = i + 3 := by decide
theorem two_eleven : ∀ i : Fin 13, (i + 2) + 11 = i := by decide
theorem eleven_one : ∀ i : Fin 13, (i + 11) + 1 = prev i := by decide
theorem prev_shift : ∀ i : Fin 13, prev i = (i + 1) + 11 := by decide
theorem idx_inv : ∀ i t : Fin 13, i + 2 = t ↔ i = t + 11 := by decide
theorem idx_ne : ∀ t : Fin 13, t + 2 ≠ t ∧ t + 11 ≠ t ∧ t ≠ t + 11 := by decide

theorem mul_two (x : ZMod 2) : x * 2 = 0 := by
  fin_cases x <;> decide

theorem prod4 (p1 p2 q1 q2 : ZMod 2) :
    (p1 + p2) * (q1 + q2) = p1 * q1 + p1 * q2 + p2 * q1 + p2 * q2 := by
  ring

theorem sum_ite_one (t : Fin 13) :
    ∑ i : Fin 13, (if i = t then (1 : ZMod 2) else 0) = 1 := by
  rw [Finset.sum_ite_eq' Finset.univ t (fun _ => (1 : ZMod 2))]
  simp

theorem T_cycle (c : Fin 13 → Fin 3) (h : ∀ i, c i ≠ c (i + 1)) : T c = 1 := by
  have hstep : ∀ i, bit (c i = c (i + 2)) =
      bit (c (i + 1) = c i + 1) + bit (c (i + 2) = c (i + 1) + 1) := by
    intro i
    have h2 := h (i + 1)
    rw [one_one i] at h2
    exact eq_step (c i) (c (i + 1)) (c (i + 2)) (h i) h2
  have hsum : ∑ i, bit (c i = c (i + 2)) = 0 := by
    simp_rw [hstep, Finset.sum_add_distrib]
    have hrot : ∑ i, bit (c (i + 2) = c (i + 1) + 1) =
        ∑ i, bit (c (i + 1) = c i + 1) := by
      have hs := sum_shift (1 : Fin 13) (fun i => bit (c (i + 1) = c i + 1))
      have hfun : ∀ i, bit (c ((i + 1) + 1) = c (i + 1) + 1) =
          bit (c (i + 2) = c (i + 1) + 1) := by
        intro i
        rw [one_one i]
      simp_rw [← hfun]
      exact hs
    rw [hrot, add_self_zero]
  calc
    T c = ∑ i, (1 + bit (c i = c (i + 2))) := by
      unfold T
      refine Finset.sum_congr rfl ?_
      intro i _
      exact bit_not (c i) (c (i + 2))
    _ = (∑ _i : Fin 13, (1 : ZMod 2)) + ∑ i, bit (c i = c (i + 2)) := by
      rw [Finset.sum_add_distrib]
    _ = 1 := by rw [sum13, hsum]; ring

theorem T_canon (c : Fin 13 → Fin 3) : T (canon c) = T c := by
  have hpt : ∀ i, neB (canon c i) (canon c (i + 2)) =
      neB (c (prev i)) (c (i + 1)) + bit (c (i + 1) = c (prev i) + 1) +
        bit (c (i + 3) = c (i + 1) + 1) := by
    intro i
    have h := step_id (c (prev i)) (c (i + 1)) (c (i + 3))
    simpa [canon, two_prev, two_one] using h
  have h1 : ∑ i, neB (c (prev i)) (c (i + 1)) = T c := by
    have hfun : ∀ i, neB (c (prev i)) (c (i + 1)) = neB (c (prev i)) (c (prev i + 2)) := by
      intro i
      rw [prev_two i]
    simp_rw [hfun]
    simpa [T, prev] using sum_shift (12 : Fin 13) (fun j => neB (c j) (c (j + 2)))
  have hbump : ∑ i, bit (c (i + 1) = c (prev i) + 1) =
      ∑ i, bit (c (i + 3) = c (i + 1) + 1) := by
    let f : Fin 13 → ZMod 2 := fun j => bit (c (j + 2) = c j + 1)
    have hL : ∑ i, bit (c (i + 1) = c (prev i) + 1) = ∑ i, f (prev i) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [← prev_two i]
    have hR : ∑ i, bit (c (i + 3) = c (i + 1) + 1) = ∑ i, f (i + 1) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [← one_two i]
    rw [hL, hR]
    unfold prev
    rw [sum_shift (12 : Fin 13) f]
    exact (sum_shift (1 : Fin 13) f).symm
  calc
    T (canon c) = ∑ i, (neB (c (prev i)) (c (i + 1)) +
        (bit (c (i + 1) = c (prev i) + 1) + bit (c (i + 3) = c (i + 1) + 1))) := by
      unfold T
      refine Finset.sum_congr rfl ?_
      intro i _
      simpa [add_assoc] using hpt i
    _ = T c := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, hbump, add_self_zero]
      ring

theorem sum_pair (f : Fin 13 → ZMod 2) : ∑ i, (f (prev i) + f (i + 1)) = 0 := by
  rw [Finset.sum_add_distrib]
  unfold prev
  rw [sum_shift 12 f, sum_shift 1 f, add_self_zero]

theorem forces_sum (c : Fin 13 → Fin 3) (α : Fin 3) :
    ∑ i, bit (decide (c (prev i) ≠ c (i + 1)) && decide (miss (c (prev i)) (c (i + 1)) = α)) =
      T c := by
  have hpt : ∀ i,
      bit (decide (c (prev i) ≠ c (i + 1)) && decide (miss (c (prev i)) (c (i + 1)) = α)) =
        (1 + px α) * (1 + qx α) + (1 + px α) * (qx (c (prev i)) + qx (c (i + 1))) +
          (1 + qx α) * (px (c (prev i)) + px (c (i + 1))) +
          (px (c (prev i)) + px (c (i + 1))) * (qx (c (prev i)) + qx (c (i + 1))) :=
    fun i => force_expand (c (prev i)) (c (i + 1)) α
  simp_rw [hpt, Finset.sum_add_distrib]
  have h0 : ∑ _i : Fin 13, (1 + px α) * (1 + qx α) = 0 := by
    simp [alpha_zero α]
  have h1 : ∑ i, (1 + px α) * (qx (c (prev i)) + qx (c (i + 1))) = 0 := by
    rw [← Finset.mul_sum, sum_pair (fun i => qx (c i)), mul_zero]
  have h2 : ∑ i, (1 + qx α) * (px (c (prev i)) + px (c (i + 1))) = 0 := by
    rw [← Finset.mul_sum, sum_pair (fun i => px (c i)), mul_zero]
  have hprod : ∀ i,
      (px (c (prev i)) + px (c (i + 1))) * (qx (c (prev i)) + qx (c (i + 1))) =
        px (c (prev i)) * qx (c (prev i)) + px (c (prev i)) * qx (c (i + 1)) +
          px (c (i + 1)) * qx (c (prev i)) + px (c (i + 1)) * qx (c (i + 1)) :=
    fun i => prod4 _ _ _ _
  simp_rw [hprod, Finset.sum_add_distrib]
  have hsame : ∑ i, px (c (prev i)) * qx (c (prev i)) = ∑ i, px (c i) * qx (c i) := by
    simpa [prev] using sum_shift (12 : Fin 13) (fun i => px (c i) * qx (c i))
  have hsame2 : ∑ i, px (c (i + 1)) * qx (c (i + 1)) = ∑ i, px (c i) * qx (c i) :=
    sum_shift 1 (fun i => px (c i) * qx (c i))
  have hcross1 : ∑ i, px (c (prev i)) * qx (c (i + 1)) = ∑ i, px (c i) * qx (c (i + 2)) := by
    have hfun : ∀ i, px (c (prev i)) * qx (c (i + 1)) = px (c (prev i)) * qx (c (prev i + 2)) := by
      intro i
      rw [prev_two i]
    simp_rw [hfun]
    simpa [prev] using sum_shift 12 (fun i => px (c i) * qx (c (i + 2)))
  have hcross2 : ∑ i, px (c (i + 1)) * qx (c (prev i)) = ∑ i, px (c i) * qx (c (i + 11)) := by
    have hfun : ∀ i, px (c (i + 1)) * qx (c (prev i)) = px (c (i + 1)) * qx (c ((i + 1) + 11)) := by
      intro i
      rw [prev_shift i]
    simp_rw [hfun]
    exact sum_shift 1 (fun i => px (c i) * qx (c (i + 11)))
  have hT : T c = ∑ i, px (c i) * qx (c (i + 2)) + ∑ i, px (c i) * qx (c (i + 11)) := by
    have homega : ∀ i, neB (c i) (c (i + 2)) =
        px (c i) * qx (c (i + 2)) + px (c (i + 2)) * qx (c i) :=
      fun i => ne_omega (c i) (c (i + 2))
    unfold T
    simp_rw [homega, Finset.sum_add_distrib]
    have hsec : ∑ i, px (c (i + 2)) * qx (c i) = ∑ i, px (c i) * qx (c (i + 11)) := by
      have hfun : ∀ i, px (c (i + 2)) * qx (c i) = px (c (i + 2)) * qx (c ((i + 2) + 11)) := by
        intro i
        rw [two_eleven i]
      simp_rw [hfun]
      exact sum_shift 2 (fun i => px (c i) * qx (c (i + 11)))
    rw [hsec]
  rw [h0, h1, h2, hsame, hsame2, hcross1, hcross2, hT]
  ring_nf
  rw [mul_two]
  simp

def forces (c : Fin 13 → Fin 3) (α : Fin 3) (i : Fin 13) : Bool :=
  decide (c (prev i) ≠ c (i + 1)) && decide (miss (c (prev i)) (c (i + 1)) = α)

theorem exists_bit (f : Fin 13 → Bool) (h : ∑ i, bit (f i) = 1) : ∃ i, f i = true := by
  by_contra hno
  have hf : ∀ i, bit (f i) = 0 := by
    intro i
    cases hf : f i with
    | false => simp [bit]
    | true => exact False.elim (hno ⟨i, hf⟩)
  simp [hf, Finset.sum_const_zero] at h

theorem of_forces (c : Fin 13 → Fin 3) (α : Fin 3) (i : Fin 13) (h : forces c α i = true) :
    c (prev i) ≠ c (i + 1) ∧ miss (c (prev i)) (c (i + 1)) = α := by
  simp [forces, Bool.and_eq_true] at h
  exact h

theorem ext_unique (c e : Fin 13 → Fin 3) (he : IsExt c e) (i : Fin 13)
    (h : c (prev i) ≠ c (i + 1)) : e i = miss (c (prev i)) (c (i + 1)) :=
  unique_miss _ _ _ h (he i).1 (he i).2

theorem canon_isExt (c : Fin 13 → Fin 3) : IsExt c (canon c) := by
  intro i
  simpa [canon] using canon_avoids (c (prev i)) (c (i + 1))

theorem T_flip (e e' : Fin 13 → Fin 3) (t : Fin 13) (a : Fin 3)
    (h : ∀ i, i ≠ t → e i = e' i) (hd : e t ≠ e' t)
    (ht : e t ≠ a) (ht' : e' t ≠ a) (h2 : e (t + 2) ≠ a) (hm : e (t + 11) ≠ a) :
    T e = T e' := by
  have hterm : ∀ i, neB (e i) (e (i + 2)) + neB (e' i) (e' (i + 2)) =
      (if i = t then (1 : ZMod 2) else 0) + (if i = t + 11 then 1 else 0) := by
    intro i
    by_cases hit : i = t
    · rw [hit]
      have he2 : e' (t + 2) = e (t + 2) := (h (t + 2) (idx_ne t).1).symm
      rw [he2, ite_eq_left rfl, ite_eq_right (idx_ne t).2.2]
      exact ineq_flips a (e t) (e' t) (e (t + 2)) ht ht' hd h2
    · by_cases him : i = t + 11
      · rw [him]
        have hne : t + 11 ≠ t := (idx_ne t).2.1
        have heL : e' (t + 11) = e (t + 11) := (h (t + 11) hne).symm
        have hr : (t + 11) + 2 = t := (idx_inv (t + 11) t).mpr rfl
        rw [heL, hr, ite_eq_right hne, ite_eq_left rfl, bit_comm (e (t + 11)) (e t),
          bit_comm (e (t + 11)) (e' t)]
        exact ineq_flips a (e t) (e' t) (e (t + 11)) ht ht' hd hm
      · have hi2 : i + 2 ≠ t := fun heq => him ((idx_inv i t).mp heq)
        rw [(h i hit).symm, (h (i + 2) hi2).symm, ite_eq_right hit, ite_eq_right him]
        exact add_self_zero _
  have hsum : T e + T e' = 0 := by
    unfold T
    rw [← Finset.sum_add_distrib]
    have hcong :
        (∑ i, (neB (e i) (e (i + 2)) + neB (e' i) (e' (i + 2)))) =
        ∑ i, ((if i = t then (1 : ZMod 2) else 0) + (if i = t + 11 then 1 else 0)) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      exact hterm i
    rw [hcong, Finset.sum_add_distrib, sum_ite_one t, sum_ite_one (t + 11), add_self_zero]
  calc
    T e = T e + 0 := by ring
    _ = T e + (T e' + T e') := by rw [← add_self_zero (T e')]
    _ = (T e + T e') + T e' := by ring
    _ = 0 + T e' := by rw [hsum]
    _ = T e' := by ring

def blend (e can : Fin 13 → Fin 3) (j : Nat) (i : Fin 13) : Fin 3 :=
  if i.1 < j then can i else e i

theorem T_congr (e e' : Fin 13 → Fin 3) (h : ∀ i, e i = e' i) : T e = T e' := by
  unfold T
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [h i, h (i + 2)]

theorem blend_ind (c e : Fin 13 → Fin 3) (he : IsExt c e) :
    ∀ j, j ≤ 13 → T (blend e (canon c) j) = T e := by
  intro j hj
  induction j with
  | zero =>
    apply T_congr
    intro i
    unfold blend
    rw [ite_eq_right (Nat.not_lt_zero _)]
  | succ j ih =>
    have hj0 : j ≤ 13 := Nat.le_trans (Nat.le_succ _) hj
    have ihj := ih hj0
    have hlt : j < 13 := Nat.lt_of_succ_le hj
    let t : Fin 13 := ⟨j, hlt⟩
    let e0 : Fin 13 → Fin 3 := blend e (canon c) j
    let e1 : Fin 13 → Fin 3 := blend e (canon c) (j + 1)
    have hoff : ∀ i, i ≠ t → e0 i = e1 i := by
      intro i hi
      unfold e0 e1 blend
      by_cases h1 : i.1 < j
      · rw [ite_eq_left h1, ite_eq_left (Nat.lt_succ_of_lt h1)]
      · have hval : i.1 ≠ j := fun hv => hi (Fin.ext hv)
        have h2 : ¬ i.1 < j + 1 := by omega
        rw [ite_eq_right h1, ite_eq_right h2]
    have ht0 : e0 t = e t := by
      unfold e0 blend
      rw [ite_eq_right (Nat.lt_irrefl j)]
    have ht1 : e1 t = canon c t := by
      unfold e1 blend
      rw [ite_eq_left (Nat.lt_succ_self j)]
    by_cases hsame : e0 t = e1 t
    · have hall : ∀ i, e0 i = e1 i := by
        intro i
        by_cases hi : i = t
        · rw [hi, hsame]
        · exact hoff i hi
      rw [← ihj]
      exact (T_congr e0 e1 hall).symm
    · have hfree : c (prev t) = c (t + 1) := by
        rcases eq_or_ne (c (prev t)) (c (t + 1)) with heq | hne
        · exact heq
        · exact False.elim (hsame (by
            rw [ht0, ht1, ext_unique c e he t hne,
              ext_unique c (canon c) (canon_isExt c) t hne]))
      let a : Fin 3 := c (t + 1)
      have htA : e0 t ≠ a := by
        rw [ht0]
        simpa [a] using (he t).2
      have htB : e1 t ≠ a := by
        rw [ht1]
        simpa [canon, a] using (canon_isExt c t).2
      have hplus : e0 (t + 2) ≠ a := by
        by_cases hk : (t + 2).1 < j
        · have hv : e0 (t + 2) = canon c (t + 2) := by
            unfold e0 blend
            rw [ite_eq_left hk]
          have hmem := (canon_isExt c (t + 2)).1
          rw [two_prev t] at hmem
          simpa [hv, a] using hmem
        · have hv : e0 (t + 2) = e (t + 2) := by
            unfold e0 blend
            rw [ite_eq_right hk]
          have hmem := (he (t + 2)).1
          rw [two_prev t] at hmem
          simpa [hv, a] using hmem
      have hminus : e0 (t + 11) ≠ a := by
        by_cases hk : (t + 11).1 < j
        · have hv : e0 (t + 11) = canon c (t + 11) := by
            unfold e0 blend
            rw [ite_eq_left hk]
          have hmem := (canon_isExt c (t + 11)).2
          rw [eleven_one t] at hmem
          simpa [hv, hfree, a] using hmem
        · have hv : e0 (t + 11) = e (t + 11) := by
            unfold e0 blend
            rw [ite_eq_right hk]
          have hmem := (he (t + 11)).2
          rw [eleven_one t] at hmem
          simpa [hv, hfree, a] using hmem
      have hflip := T_flip e0 e1 t a hoff hsame htA htB hplus hminus
      rw [← ihj]
      exact hflip.symm

theorem blendDone (e can : Fin 13 → Fin 3) : blend e can 13 = can := by
  funext i
  unfold blend
  rw [ite_eq_left i.isLt]

theorem ext_T (c e : Fin 13 → Fin 3) (he : IsExt c e) : T e = T c := by
  have hbl := blend_ind c e he 13 (le_refl _)
  rw [blendDone e (canon c)] at hbl
  rw [T_canon c] at hbl
  exact hbl.symm

def L0v : List Nat := [26, 17, 12, 16, 33, 46, 32, 7, 50, 8, 0, 25, 19]
def L1v : List Nat := [51, 36, 41, 18, 23, 49, 6, 28, 29, 3, 1, 22, 34]
def L2v : List Nat := [2, 43, 42, 52, 9, 5, 20, 31, 47, 45, 44, 11, 39]
def L3v : List Nat := [21, 53, 15, 27, 35, 10, 38, 48, 4, 14, 37, 30, 40]

theorem L0v_len : L0v.length = 13 := by decide
theorem L1v_len : L1v.length = 13 := by decide
theorem L2v_len : L2v.length = 13 := by decide
theorem L3v_len : L3v.length = 13 := by decide

theorem L0_lt (i : Fin 13) : i.1 < L0v.length := by rw [L0v_len]; exact i.isLt
theorem L1_lt (i : Fin 13) : i.1 < L1v.length := by rw [L1v_len]; exact i.isLt
theorem L2_lt (i : Fin 13) : i.1 < L2v.length := by rw [L2v_len]; exact i.isLt
theorem L3_lt (i : Fin 13) : i.1 < L3v.length := by rw [L3v_len]; exact i.isLt

def L0 (i : Fin 13) : Nat := L0v[i.1]'(L0_lt i)
def L1 (i : Fin 13) : Nat := L1v[i.1]'(L1_lt i)
def L2 (i : Fin 13) : Nat := L2v[i.1]'(L2_lt i)
def L3 (i : Fin 13) : Nat := L3v[i.1]'(L3_lt i)

def Elist : List (Nat × Nat) := [(0, 3), (0, 8), (0, 22), (0, 25), (1, 8), (1, 11), (1, 25), (1, 45), (2, 34), (2, 36), (2, 40), (2, 53), (3, 44), (3, 47), (3, 50), (4, 13), (4, 31), (4, 45), (5, 6), (5, 23), (5, 35), (5, 38), (6, 7), (6, 31), (6, 46), (7, 29), (7, 32), (7, 50), (8, 29), (8, 50), (9, 10), (9, 18), (9, 27), (9, 49), (10, 13), (10, 20), (11, 34), (11, 37), (11, 40), (12, 16), (12, 17), (12, 18), (12, 36), (13, 14), (13, 15), (13, 21), (13, 27), (13, 30), (13, 35), (13, 37), (13, 38), (13, 40), (13, 48), (13, 53), (14, 24), (14, 44), (14, 47), (15, 43), (15, 52), (16, 23), (16, 33), (16, 41), (17, 26), (17, 41), (17, 51), (18, 33), (18, 42), (19, 22), (19, 24), (19, 25), (19, 26), (19, 51), (20, 28), (20, 48), (20, 49), (21, 39), (21, 43), (22, 39), (22, 44), (23, 46), (23, 52), (24, 31), (25, 34), (26, 34), (26, 36), (27, 42), (28, 32), (28, 47), (28, 50), (29, 31), (29, 45), (30, 39), (30, 44), (31, 38), (32, 46), (32, 49), (33, 46), (33, 49), (35, 52), (36, 42), (37, 45), (39, 51), (41, 43), (41, 52), (42, 53), (43, 51), (47, 48)]

def ord (a b : Nat) : Nat × Nat := if a ≤ b then (a, b) else (b, a)

theorem cyc_mem : ∀ i : Fin 13, ord (L0 i) (L0 (i + 1)) ∈ Elist := by decide
theorem up01_mem : ∀ i : Fin 13,
    ord (L1 i) (L0 (prev i)) ∈ Elist ∧ ord (L1 i) (L0 (i + 1)) ∈ Elist := by decide
theorem up12_mem : ∀ i : Fin 13,
    ord (L2 i) (L1 (prev i)) ∈ Elist ∧ ord (L2 i) (L1 (i + 1)) ∈ Elist := by decide
theorem up23_mem : ∀ i : Fin 13,
    ord (L3 i) (L2 (prev i)) ∈ Elist ∧ ord (L3 i) (L2 (i + 1)) ∈ Elist := by decide
theorem apex_mem : ∀ i : Fin 13, ord 13 (L3 i) ∈ Elist := by decide

theorem ord_ne {col : Nat → Fin 3} {a b : Nat}
    (h : ∀ p ∈ Elist, col p.1 ≠ col p.2) (hm : ord a b ∈ Elist) : col a ≠ col b := by
  have hne := h _ hm
  by_cases hab : a ≤ b
  · simpa [ord, hab] using hne
  · exact (by simpa [ord, hab] using hne : col b ≠ col a).symm

theorem fin3_all : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by
  decide

end PEqualNP.Outside.L_lib_27642

open PEqualNP.Outside.L_lib_27642 in
theorem PEqualNP.Outside.L_lib_27642 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 3), (0, 8), (0, 22), (0, 25), (1, 8), (1, 11), (1, 25), (1, 45), (2, 34), (2, 36), (2, 40), (2, 53), (3, 44), (3, 47), (3, 50), (4, 13), (4, 31), (4, 45), (5, 6), (5, 23), (5, 35), (5, 38), (6, 7), (6, 31), (6, 46), (7, 29), (7, 32), (7, 50), (8, 29), (8, 50), (9, 10), (9, 18), (9, 27), (9, 49), (10, 13), (10, 20), (11, 34), (11, 37), (11, 40), (12, 16), (12, 17), (12, 18), (12, 36), (13, 14), (13, 15), (13, 21), (13, 27), (13, 30), (13, 35), (13, 37), (13, 38), (13, 40), (13, 48), (13, 53), (14, 24), (14, 44), (14, 47), (15, 43), (15, 52), (16, 23), (16, 33), (16, 41), (17, 26), (17, 41), (17, 51), (18, 33), (18, 42), (19, 22), (19, 24), (19, 25), (19, 26), (19, 51), (20, 28), (20, 48), (20, 49), (21, 39), (21, 43), (22, 39), (22, 44), (23, 46), (23, 52), (24, 31), (25, 34), (26, 34), (26, 36), (27, 42), (28, 32), (28, 47), (28, 50), (29, 31), (29, 45), (30, 39), (30, 44), (31, 38), (32, 46), (32, 49), (33, 46), (33, 49), (35, 52), (36, 42), (37, 45), (39, 51), (41, 43), (41, 52), (42, 53), (43, 51), (47, 48)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE hex
  obtain ⟨col, hcol⟩ := hex
  have hlist : ∀ p ∈ Elist, col p.1 ≠ col p.2 := by
    intro p hp
    apply hcol
    rw [hE]
    exact hp
  let c0 : Fin 13 → Fin 3 := fun i => col (L0 i)
  let c1 : Fin 13 → Fin 3 := fun i => col (L1 i)
  let c2 : Fin 13 → Fin 3 := fun i => col (L2 i)
  let c3 : Fin 13 → Fin 3 := fun i => col (L3 i)
  have hcyc : ∀ i, c0 i ≠ c0 (i + 1) := by
    intro i
    simpa [c0] using ord_ne hlist (cyc_mem i)
  have he01 : IsExt c0 c1 := by
    intro i
    exact ⟨by simpa [c0, c1] using ord_ne hlist (up01_mem i).1,
      by simpa [c0, c1] using ord_ne hlist (up01_mem i).2⟩
  have he12 : IsExt c1 c2 := by
    intro i
    exact ⟨by simpa [c1, c2] using ord_ne hlist (up12_mem i).1,
      by simpa [c1, c2] using ord_ne hlist (up12_mem i).2⟩
  have he23 : IsExt c2 c3 := by
    intro i
    exact ⟨by simpa [c2, c3] using ord_ne hlist (up23_mem i).1,
      by simpa [c2, c3] using ord_ne hlist (up23_mem i).2⟩
  have hT0 : T c0 = 1 := T_cycle c0 hcyc
  have hT1 : T c1 = 1 := by rw [ext_T c0 c1 he01, hT0]
  have hT2 : T c2 = 1 := by rw [ext_T c1 c2 he12, hT1]
  have hhit : ∀ α : Fin 3, ∃ i, c3 i = α := by
    intro α
    have hsum : ∑ i, bit (forces c2 α i) = 1 :=
      (forces_sum c2 α).trans hT2
    obtain ⟨i, hi⟩ := exists_bit (forces c2 α) hsum
    have hprop := of_forces c2 α i hi
    refine ⟨i, ?_⟩
    rw [ext_unique c2 c3 he23 i hprop.1]
    exact hprop.2
  have hapex : ∀ i, col 13 ≠ c3 i := by
    intro i
    simpa [c3] using ord_ne hlist (apex_mem i)
  have hmiss : ∀ α : Fin 3, col 13 ≠ α := by
    intro α
    obtain ⟨i, hi⟩ := hhit α
    rw [← hi]
    exact hapex i
  rcases fin3_all (col 13) with h | h | h
  · exact (hmiss 0) h
  · exact (hmiss 1) h
  · exact (hmiss 2) h
