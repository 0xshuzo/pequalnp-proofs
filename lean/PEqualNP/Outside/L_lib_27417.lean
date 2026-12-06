import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27417_aux

def hasEdge (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  E.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))

theorem hasEdge_sound (E : List (ℕ × ℕ)) (col : ℕ → Fin 3)
    (hcol : ∀ e ∈ E, col e.1 ≠ col e.2) (u v : ℕ) (he : hasEdge E u v = true) :
    col u ≠ col v := by
  simp only [hasEdge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
  rcases he with ⟨e, heE, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · intro h; exact hcol e heE (by rw [h1, h2, h])
  · intro h; exact hcol e heE (by rw [h1, h2, h])

def edgesData : List (ℕ × ℕ) := [(0, 20), (0, 21), (0, 29), (0, 32), (1, 4), (1, 7), (1, 9), (1, 13), (1, 21), (1, 23), (1, 26), (1, 27), (1, 28), (1, 32), (1, 33), (2, 11), (2, 12), (2, 15), (3, 4), (3, 5), (3, 8), (3, 27), (4, 18), (5, 7), (5, 16), (5, 23), (6, 13), (6, 20), (6, 24), (6, 32), (7, 8), (8, 18), (8, 28), (9, 20), (9, 24), (10, 11), (10, 12), (10, 22), (11, 14), (11, 30), (12, 31), (13, 18), (14, 17), (14, 19), (14, 22), (15, 21), (15, 31), (15, 34), (16, 26), (16, 27), (16, 30), (17, 19), (17, 25), (17, 30), (18, 24), (19, 25), (19, 34), (20, 33), (22, 31), (22, 34), (23, 30), (24, 28), (25, 30), (25, 34), (26, 29), (29, 30), (29, 33)]

def perm01 (a b x : Fin 3) : Fin 3 :=
  if x == a then 0 else if x == b then 1 else 2

theorem perm01_ne (a b : Fin 3) (hab : a ≠ b) (x y : Fin 3) (h : x ≠ y) :
    perm01 a b x ≠ perm01 a b y := by
  revert a b hab x y h; decide

theorem perm01_left (a b : Fin 3) : perm01 a b a = 0 := by
  revert a b; decide

theorem perm01_right (a b : Fin 3) (h : a ≠ b) : perm01 a b b = 1 := by
  revert a b h; decide

theorem fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  revert c; decide

theorem fin3_forced (c c1 c2 c3 : Fin 3) (h1 : c ≠ c1) (h2 : c ≠ c2)
    (hd : c1 ≠ c2) (hc1 : c3 ≠ c1) (hc2 : c3 ≠ c2) : c = c3 := by
  have hv1 : c.val ≠ c1.val := fun h => h1 (Fin.ext h)
  have hv2 : c.val ≠ c2.val := fun h => h2 (Fin.ext h)
  have hvd : c1.val ≠ c2.val := fun h => hd (Fin.ext h)
  have hvc1 : c3.val ≠ c1.val := fun h => hc1 (Fin.ext h)
  have hvc2 : c3.val ≠ c2.val := fun h => hc2 (Fin.ext h)
  exact Fin.ext (by have := c.isLt; have := c1.isLt; have := c2.isLt; have := c3.isLt; omega)

inductive ColTree where
  | contra : ℕ → ℕ → ColTree
  | force : ℕ → Fin 3 → ℕ → ℕ → ColTree → ColTree
  | branch : ℕ → ColTree → ColTree → ColTree → ColTree

def lookupC : List (ℕ × Fin 3) → ℕ → Option (Fin 3)
  | [], _ => none
  | (k, c) :: rest, v => if v == k then some c else lookupC rest v

theorem lookupC_sound (col : ℕ → Fin 3) :
    ∀ (assgn : List (ℕ × Fin 3)) (v : ℕ) (c : Fin 3),
      (∀ p ∈ assgn, col p.1 = p.2) → lookupC assgn v = some c → col v = c
  | [], _, _, _, h => by simp [lookupC] at h
  | (k, val) :: rest, v, c, hA, h => by
    simp only [lookupC] at h
    split_ifs at h with hvk
    · have hvk' : v = k := beq_iff_eq.mp hvk
      have hc : val = c := Option.some.inj h
      rw [hvk', ← hc]
      exact hA (k, val) List.mem_cons_self
    · exact lookupC_sound col rest v c (fun p hp => hA p (List.mem_cons_of_mem _ hp)) h

def checkColTree (E : List (ℕ × ℕ)) : ColTree → List (ℕ × Fin 3) → Bool
  | .contra u v, assgn =>
      hasEdge E u v &&
      match lookupC assgn u, lookupC assgn v with
      | some c1, some c2 => c1 == c2
      | _, _ => false
  | .force v c w1 w2 t, assgn =>
      hasEdge E v w1 && hasEdge E v w2 &&
      match lookupC assgn w1, lookupC assgn w2 with
      | some c1, some c2 => (c1 != c2) && (c != c1) && (c != c2) && checkColTree E t ((v, c) :: assgn)
      | _, _ => false
  | .branch v t0 t1 t2, assgn =>
      checkColTree E t0 ((v, 0) :: assgn) &&
      checkColTree E t1 ((v, 1) :: assgn) &&
      checkColTree E t2 ((v, 2) :: assgn)

theorem checkColTree_sound (E : List (ℕ × ℕ)) (col : ℕ → Fin 3) (hcol : ∀ e ∈ E, col e.1 ≠ col e.2) :
    ∀ (t : ColTree) (assgn : List (ℕ × Fin 3)),
      (∀ p ∈ assgn, col p.1 = p.2) → checkColTree E t assgn = true → False
  | .contra u v, assgn, hA, h => by
    simp only [checkColTree, Bool.and_eq_true] at h
    have hed := hasEdge_sound E col hcol u v h.1
    have h2 := h.2
    cases hu : lookupC assgn u with
    | none => rw [hu] at h2; exact False.elim (Bool.false_ne_true h2)
    | some c1 =>
      rw [hu] at h2
      cases hv : lookupC assgn v with
      | none => rw [hv] at h2; exact False.elim (Bool.false_ne_true h2)
      | some c2 =>
        rw [hv] at h2
        have hc1 := lookupC_sound col assgn u c1 hA hu
        have hc2 := lookupC_sound col assgn v c2 hA hv
        have heq : c1 = c2 := beq_iff_eq.mp h2
        exact hed (hc1.trans (heq.trans hc2.symm))
  | .force v c w1 w2 t, assgn, hA, h => by
    simp only [checkColTree, Bool.and_eq_true] at h
    have hw1 := hasEdge_sound E col hcol v w1 h.1.1
    have hw2 := hasEdge_sound E col hcol v w2 h.1.2
    have h2 := h.2
    cases hlu1 : lookupC assgn w1 with
    | none => rw [hlu1] at h2; exact False.elim (Bool.false_ne_true h2)
    | some c1 =>
      rw [hlu1] at h2
      cases hlu2 : lookupC assgn w2 with
      | none => rw [hlu2] at h2; exact False.elim (Bool.false_ne_true h2)
      | some c2 =>
        rw [hlu2] at h2
        simp only [Bool.and_eq_true, bne_iff_ne] at h2
        have hcw1 := lookupC_sound col assgn w1 c1 hA hlu1
        have hcw2 := lookupC_sound col assgn w2 c2 hA hlu2
        rw [hcw1] at hw1
        rw [hcw2] at hw2
        have hvc : col v = c := fin3_forced (col v) c1 c2 c hw1 hw2 h2.1.1.1 h2.1.1.2 h2.1.2
        have hA' : ∀ p ∈ ((v, c) :: assgn), col p.1 = p.2 := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hvc
          · exact hA p hp'
        exact checkColTree_sound E col hcol t ((v, c) :: assgn) hA' h2.2
  | .branch v t0 t1 t2, assgn, hA, h => by
    simp only [checkColTree, Bool.and_eq_true] at h
    rcases fin3_cases (col v) with hv0 | hv1 | hv2
    · have hA' : ∀ p ∈ ((v, 0) :: assgn), col p.1 = p.2 := by
        intro p hp; rcases List.mem_cons.mp hp with rfl | hp'; exact hv0; exact hA p hp'
      exact checkColTree_sound E col hcol t0 ((v, 0) :: assgn) hA' h.1.1
    · have hA' : ∀ p ∈ ((v, 1) :: assgn), col p.1 = p.2 := by
        intro p hp; rcases List.mem_cons.mp hp with rfl | hp'; exact hv1; exact hA p hp'
      exact checkColTree_sound E col hcol t1 ((v, 1) :: assgn) hA' h.1.2
    · have hA' : ∀ p ∈ ((v, 2) :: assgn), col p.1 = p.2 := by
        intro p hp; rcases List.mem_cons.mp hp with rfl | hp'; exact hv2; exact hA p hp'
      exact checkColTree_sound E col hcol t2 ((v, 2) :: assgn) hA' h.2

theorem no_col_of_tree (E : List (ℕ × ℕ)) (a b : ℕ) (t : ColTree)
    (hab : hasEdge E a b = true) (href : checkColTree E t [(a, 0), (b, 1)] = true) :
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro ⟨col, hcol⟩
  have hne : col a ≠ col b := hasEdge_sound E col hcol a b hab
  let col' : ℕ → Fin 3 := fun v => perm01 (col a) (col b) (col v)
  have hcol' : ∀ e ∈ E, col' e.1 ≠ col' e.2 :=
    fun e he => perm01_ne (col a) (col b) hne (col e.1) (col e.2) (hcol e he)
  have hA : ∀ p ∈ ([(a, 0), (b, 1)] : List (ℕ × Fin 3)), col' p.1 = p.2 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact perm01_left (col a) (col b)
    · rcases List.mem_cons.mp hp' with rfl | hp''
      · exact perm01_right (col a) (col b) hne
      · nomatch hp''
  exact checkColTree_sound E col' hcol' t [(a, 0), (b, 1)] hA href

def refTree : ColTree := .force 14 2 19 17 (.force 25 2 17 19 (.force 30 1 17 25 (.force 11 0 14 30 (.force 34 0 25 19 (.force 22 1 34 14 (.force 10 2 11 22 (.branch 15 (.contra 15 34) (.force 2 2 11 15 (.branch 16 (.branch 5 (.contra 5 16) (.branch 3 (.branch 8 (.contra 8 3) (.branch 18 (.branch 24 (.contra 24 18) (.branch 6 (.branch 20 (.contra 20 6) (.branch 0 (.force 21 2 0 15 (.force 29 2 0 30 (.force 26 1 16 29 (.force 1 0 21 26 (.branch 33 (.contra 33 1) (.contra 33 20) (.contra 33 29)))))) (.contra 0 20) (.force 21 0 0 15 (.force 29 0 0 30 (.force 32 1 0 6 (.force 1 2 32 21 (.branch 33 (.contra 33 29) (.contra 33 20) (.contra 33 1))))))) (.force 9 0 24 20 (.branch 1 (.contra 1 9) (.force 4 2 1 18 (.force 13 2 1 18 (.force 26 2 16 1 (.force 27 2 16 1 (.force 29 0 26 30 (.branch 33 (.contra 33 29) (.contra 33 1) (.contra 33 20))))))) (.force 4 1 1 18 (.force 7 0 8 1 (.force 13 1 1 18 (.force 21 0 1 15 (.force 0 1 20 21 (.branch 32 (.contra 32 6) (.contra 32 0) (.contra 32 1)))))))))) (.contra 6 24) (.force 13 1 18 6 (.branch 1 (.force 7 2 8 1 (.force 9 2 24 1 (.force 21 2 1 15 (.force 23 2 1 5 (.force 28 2 8 1 (.force 32 1 1 6 (.force 0 0 32 21 (.force 20 1 0 9 (.force 29 2 0 30 (.branch 33 (.contra 33 1) (.contra 33 20) (.contra 33 29))))))))))) (.contra 1 13) (.force 4 1 1 18 (.force 7 0 8 1 (.force 9 0 24 1 (.force 20 1 9 6 (.force 21 0 1 15 (.force 0 2 20 21 (.force 23 0 1 5 (.force 26 1 16 1 (.force 27 1 16 1 (.force 28 0 8 1 (.force 29 0 0 26 (.branch 33 (.contra 33 29) (.contra 33 20) (.contra 33 1)))))))))))))))) (.force 28 0 8 24 (.branch 1 (.contra 1 28) (.force 4 2 1 18 (.force 9 0 24 1 (.force 13 2 1 18 (.force 26 2 16 1 (.force 27 2 16 1 (.force 29 0 26 30 (.force 33 2 1 29 (.force 20 1 9 33 (.force 0 2 29 20 (.force 6 0 24 20 (.branch 32 (.contra 32 6) (.contra 32 1) (.contra 32 0)))))))))))) (.force 4 1 1 18 (.force 7 0 8 1 (.force 13 1 1 18 (.force 6 0 24 13 (.force 21 0 1 15 (.force 23 0 1 5 (.force 26 1 16 1 (.force 27 1 16 1 (.force 32 1 1 6 (.force 0 2 32 21 (.force 20 1 0 6 (.force 9 0 24 20 (.force 29 0 0 26 (.branch 33 (.contra 33 29) (.contra 33 20) (.contra 33 1)))))))))))))))))) (.contra 18 8) (.force 4 1 18 3 (.branch 1 (.force 7 2 8 1 (.force 13 1 1 18 (.force 21 2 1 15 (.force 23 2 1 5 (.force 28 2 8 1 (.branch 0 (.force 29 2 0 30 (.force 26 1 16 29 (.force 33 1 1 29 (.force 20 2 0 33 (.force 6 0 20 13 (.force 9 1 1 20 (.branch 24 (.contra 24 6) (.contra 24 9) (.contra 24 18)))))))) (.force 32 2 0 1 (.force 6 0 32 13 (.force 20 2 0 6 (.force 9 1 1 20 (.branch 24 (.contra 24 6) (.contra 24 9) (.contra 24 18)))))) (.contra 0 21))))))) (.contra 1 4) (.force 7 0 8 1 (.force 21 0 1 15 (.force 23 0 1 5 (.force 26 1 16 1 (.force 27 1 16 1 (.force 28 0 8 1 (.force 24 1 18 28 (.force 9 0 24 1 (.branch 0 (.contra 0 21) (.force 20 2 0 9 (.force 6 0 24 20 (.branch 32 (.contra 32 6) (.contra 32 0) (.contra 32 1)))) (.force 20 1 0 9 (.force 29 0 0 26 (.branch 33 (.contra 33 29) (.contra 33 20) (.contra 33 1)))))))))))))))) (.force 7 0 8 5 (.branch 1 (.contra 1 7) (.force 4 2 1 3 (.force 26 2 16 1 (.force 27 2 16 1 (.force 28 0 8 1 (.force 29 0 26 30 (.force 33 2 1 29 (.branch 0 (.contra 0 29) (.force 20 0 0 33 (.force 9 2 1 20 (.force 24 1 9 28 (.force 6 2 24 20 (.force 13 0 1 6 (.branch 18 (.contra 18 13) (.contra 18 24) (.contra 18 8))))))) (.force 21 0 0 1 (.force 32 0 0 1 (.branch 6 (.contra 6 32) (.force 20 0 0 6 (.force 9 2 1 20 (.branch 24 (.contra 24 28) (.contra 24 6) (.contra 24 9)))) (.force 13 0 1 6 (.force 18 1 8 13 (.branch 24 (.contra 24 28) (.contra 24 18) (.contra 24 6)))))))))))))) (.force 4 1 1 3 (.force 18 0 8 4 (.force 13 1 1 18 (.force 21 0 1 15 (.force 23 0 1 5 (.force 26 1 16 1 (.force 27 1 16 1 (.branch 0 (.contra 0 21) (.force 32 0 0 1 (.force 6 2 32 13 (.force 20 0 0 6 (.force 9 1 1 20 (.branch 24 (.contra 24 18) (.contra 24 9) (.contra 24 6)))))) (.force 29 0 0 26 (.force 33 1 1 29 (.force 20 0 0 33 (.force 6 2 20 13 (.force 9 1 1 20 (.branch 24 (.contra 24 18) (.contra 24 9) (.contra 24 6)))))))))))))))))) (.contra 3 5) (.force 27 1 16 3 (.branch 1 (.force 4 1 1 3 (.force 7 2 1 5 (.force 21 2 1 15 (.force 23 2 1 5 (.branch 0 (.force 29 2 0 30 (.force 26 1 16 29 (.force 33 1 1 29 (.force 20 2 0 33 (.force 9 1 1 20 (.branch 6 (.force 24 2 9 6 (.force 18 0 24 4 (.force 8 1 18 3 (.branch 28 (.contra 28 1) (.contra 28 8) (.contra 28 24))))) (.force 13 2 1 6 (.force 18 0 4 13 (.force 8 1 18 3 (.force 24 2 9 18 (.branch 28 (.contra 28 1) (.contra 28 8) (.contra 28 24)))))) (.contra 6 20))))))) (.force 32 2 0 1 (.branch 6 (.force 20 2 0 6 (.force 9 1 1 20 (.force 24 2 9 6 (.force 18 0 24 4 (.force 8 1 18 3 (.branch 28 (.contra 28 1) (.contra 28 8) (.contra 28 24))))))) (.force 13 2 1 6 (.force 18 0 4 13 (.force 8 1 18 3 (.force 24 2 18 6 (.branch 28 (.contra 28 1) (.contra 28 8) (.contra 28 24)))))) (.contra 6 32))) (.contra 0 21)))))) (.contra 1 27) (.force 7 0 1 5 (.force 8 1 3 7 (.force 21 0 1 15 (.force 23 0 1 5 (.force 26 1 16 1 (.force 28 0 8 1 (.branch 0 (.contra 0 21) (.force 32 0 0 1 (.branch 6 (.contra 6 32) (.force 13 0 1 6 (.force 18 2 8 13 (.branch 24 (.contra 24 28) (.contra 24 6) (.contra 24 18)))) (.force 20 0 0 6 (.force 9 1 1 20 (.branch 24 (.contra 24 28) (.contra 24 9) (.contra 24 6)))))) (.force 29 0 0 26 (.force 33 1 1 29 (.force 20 0 0 33 (.force 9 1 1 20 (.force 24 2 9 28 (.force 6 1 24 20 (.force 13 0 1 6 (.branch 18 (.contra 18 13) (.contra 18 8) (.contra 18 24))))))))))))))))))) (.force 23 0 5 30 (.branch 1 (.contra 1 23) (.force 7 0 1 5 (.force 26 2 16 1 (.force 27 2 16 1 (.force 29 0 26 30 (.force 33 2 1 29 (.branch 0 (.contra 0 29) (.force 20 0 0 33 (.force 9 2 1 20 (.branch 3 (.force 4 2 1 3 (.branch 6 (.contra 6 20) (.force 24 0 9 6 (.force 18 1 24 4 (.force 8 2 18 3 (.branch 28 (.contra 28 24) (.contra 28 1) (.contra 28 8))))) (.force 13 0 1 6 (.force 18 1 4 13 (.force 8 2 18 3 (.force 24 0 9 18 (.branch 28 (.contra 28 24) (.contra 28 1) (.contra 28 8)))))))) (.force 8 2 3 7 (.force 28 0 8 1 (.force 24 1 9 28 (.force 6 2 24 20 (.force 13 0 1 6 (.branch 18 (.contra 18 13) (.contra 18 24) (.contra 18 8))))))) (.contra 3 27)))) (.force 21 0 0 1 (.force 32 0 0 1 (.branch 3 (.force 4 2 1 3 (.branch 6 (.contra 6 32) (.force 20 0 0 6 (.force 9 2 1 20 (.force 24 0 9 6 (.force 18 1 24 4 (.force 8 2 18 3 (.branch 28 (.contra 28 24) (.contra 28 1) (.contra 28 8))))))) (.force 13 0 1 6 (.force 18 1 4 13 (.force 8 2 18 3 (.force 24 0 18 6 (.branch 28 (.contra 28 24) (.contra 28 1) (.contra 28 8)))))))) (.force 8 2 3 7 (.force 28 0 8 1 (.branch 6 (.contra 6 32) (.force 20 0 0 6 (.force 9 2 1 20 (.branch 24 (.contra 24 28) (.contra 24 6) (.contra 24 9)))) (.force 13 0 1 6 (.force 18 1 8 13 (.branch 24 (.contra 24 28) (.contra 24 18) (.contra 24 6))))))) (.contra 3 27)))))))))) (.force 21 0 1 15 (.force 26 1 16 1 (.force 27 1 16 1 (.force 3 0 27 5 (.force 4 1 1 3 (.branch 0 (.contra 0 21) (.force 32 0 0 1 (.branch 6 (.contra 6 32) (.force 13 0 1 6 (.force 18 2 4 13 (.force 8 1 18 3 (.force 7 0 8 1 (.force 24 0 18 6 (.branch 28 (.contra 28 24) (.contra 28 8) (.contra 28 1))))))) (.force 20 0 0 6 (.force 9 1 1 20 (.force 24 0 9 6 (.force 18 2 24 4 (.force 8 1 18 3 (.branch 28 (.contra 28 24) (.contra 28 8) (.contra 28 1))))))))) (.force 29 0 0 26 (.force 33 1 1 29 (.force 20 0 0 33 (.force 9 1 1 20 (.branch 6 (.contra 6 20) (.force 13 0 1 6 (.force 18 2 4 13 (.force 8 1 18 3 (.force 7 0 8 1 (.force 24 0 9 18 (.branch 28 (.contra 28 24) (.contra 28 8) (.contra 28 1))))))) (.force 24 0 9 6 (.force 18 2 24 4 (.force 8 1 18 3 (.branch 28 (.contra 28 24) (.contra 28 8) (.contra 28 1))))))))))))))))))) (.contra 16 30) (.branch 5 (.force 23 2 5 30 (.branch 1 (.force 21 2 1 15 (.force 26 1 16 1 (.force 27 1 16 1 (.force 3 2 27 5 (.force 4 1 1 3 (.branch 0 (.force 29 2 0 26 (.force 33 1 1 29 (.force 20 2 0 33 (.force 9 1 1 20 (.branch 6 (.force 24 2 9 6 (.force 18 0 24 4 (.force 8 1 18 3 (.branch 28 (.contra 28 1) (.contra 28 8) (.contra 28 24))))) (.force 13 2 1 6 (.force 18 0 4 13 (.force 8 1 18 3 (.force 7 2 8 1 (.force 24 2 9 18 (.branch 28 (.contra 28 1) (.contra 28 8) (.contra 28 24))))))) (.contra 6 20)))))) (.force 32 2 0 1 (.branch 6 (.force 20 2 0 6 (.force 9 1 1 20 (.force 24 2 9 6 (.force 18 0 24 4 (.force 8 1 18 3 (.branch 28 (.contra 28 1) (.contra 28 8) (.contra 28 24))))))) (.force 13 2 1 6 (.force 18 0 4 13 (.force 8 1 18 3 (.force 7 2 8 1 (.force 24 2 18 6 (.branch 28 (.contra 28 1) (.contra 28 8) (.contra 28 24))))))) (.contra 6 32))) (.contra 0 21))))))) (.force 7 2 1 5 (.force 26 0 16 1 (.force 27 0 16 1 (.force 29 2 26 30 (.force 33 0 1 29 (.branch 0 (.force 21 2 0 1 (.force 32 2 0 1 (.branch 3 (.contra 3 27) (.force 8 0 3 7 (.force 28 2 8 1 (.branch 6 (.force 13 2 1 6 (.force 18 1 8 13 (.branch 24 (.contra 24 6) (.contra 24 18) (.contra 24 28)))) (.force 20 2 0 6 (.force 9 0 1 20 (.branch 24 (.contra 24 9) (.contra 24 6) (.contra 24 28)))) (.contra 6 32)))) (.force 4 0 1 3 (.branch 6 (.force 13 2 1 6 (.force 18 1 4 13 (.force 8 0 18 3 (.force 24 2 18 6 (.branch 28 (.contra 28 8) (.contra 28 1) (.contra 28 24)))))) (.force 20 2 0 6 (.force 9 0 1 20 (.force 24 2 9 6 (.force 18 1 24 4 (.force 8 0 18 3 (.branch 28 (.contra 28 8) (.contra 28 1) (.contra 28 24))))))) (.contra 6 32)))))) (.force 20 2 0 33 (.force 9 0 1 20 (.branch 3 (.contra 3 27) (.force 8 0 3 7 (.force 28 2 8 1 (.force 24 1 9 28 (.force 6 0 24 20 (.force 13 2 1 6 (.branch 18 (.contra 18 8) (.contra 18 24) (.contra 18 13))))))) (.force 4 0 1 3 (.branch 6 (.force 13 2 1 6 (.force 18 1 4 13 (.force 8 0 18 3 (.force 24 2 9 18 (.branch 28 (.contra 28 8) (.contra 28 1) (.contra 28 24)))))) (.force 24 2 9 6 (.force 18 1 24 4 (.force 8 0 18 3 (.branch 28 (.contra 28 8) (.contra 28 1) (.contra 28 24))))) (.contra 6 20)))))) (.contra 0 29))))))) (.contra 1 23))) (.branch 3 (.force 27 1 16 3 (.branch 1 (.force 7 2 1 5 (.force 8 1 3 7 (.force 21 2 1 15 (.force 23 2 1 5 (.force 26 1 16 1 (.force 28 2 8 1 (.branch 0 (.force 29 2 0 26 (.force 33 1 1 29 (.force 20 2 0 33 (.force 9 1 1 20 (.force 24 0 9 28 (.force 6 1 24 20 (.force 13 2 1 6 (.branch 18 (.contra 18 24) (.contra 18 8) (.contra 18 13))))))))) (.force 32 2 0 1 (.branch 6 (.force 20 2 0 6 (.force 9 1 1 20 (.branch 24 (.contra 24 6) (.contra 24 9) (.contra 24 28)))) (.force 13 2 1 6 (.force 18 0 8 13 (.branch 24 (.contra 24 18) (.contra 24 6) (.contra 24 28)))) (.contra 6 32))) (.contra 0 21)))))))) (.contra 1 27) (.force 4 1 1 3 (.force 7 0 1 5 (.force 21 0 1 15 (.force 23 0 1 5 (.branch 0 (.contra 0 21) (.force 32 0 0 1 (.branch 6 (.contra 6 32) (.force 13 0 1 6 (.force 18 2 4 13 (.force 8 1 18 3 (.force 24 0 18 6 (.branch 28 (.contra 28 24) (.contra 28 8) (.contra 28 1)))))) (.force 20 0 0 6 (.force 9 1 1 20 (.force 24 0 9 6 (.force 18 2 24 4 (.force 8 1 18 3 (.branch 28 (.contra 28 24) (.contra 28 8) (.contra 28 1))))))))) (.force 29 0 0 30 (.force 26 1 16 29 (.force 33 1 1 29 (.force 20 0 0 33 (.force 9 1 1 20 (.branch 6 (.contra 6 20) (.force 13 0 1 6 (.force 18 2 4 13 (.force 8 1 18 3 (.force 24 0 9 18 (.branch 28 (.contra 28 24) (.contra 28 8) (.contra 28 1)))))) (.force 24 0 9 6 (.force 18 2 24 4 (.force 8 1 18 3 (.branch 28 (.contra 28 24) (.contra 28 8) (.contra 28 1)))))))))))))))))) (.contra 3 5) (.branch 8 (.force 7 2 8 5 (.branch 1 (.force 4 1 1 3 (.force 18 2 8 4 (.force 13 1 1 18 (.force 21 2 1 15 (.force 23 2 1 5 (.force 26 1 16 1 (.force 27 1 16 1 (.branch 0 (.force 29 2 0 26 (.force 33 1 1 29 (.force 20 2 0 33 (.force 6 0 20 13 (.force 9 1 1 20 (.branch 24 (.contra 24 6) (.contra 24 9) (.contra 24 18))))))) (.force 32 2 0 1 (.force 6 0 32 13 (.force 20 2 0 6 (.force 9 1 1 20 (.branch 24 (.contra 24 6) (.contra 24 9) (.contra 24 18)))))) (.contra 0 21))))))))) (.force 4 0 1 3 (.force 26 0 16 1 (.force 27 0 16 1 (.force 28 2 8 1 (.force 29 2 26 30 (.force 33 0 1 29 (.branch 0 (.force 21 2 0 1 (.force 32 2 0 1 (.branch 6 (.force 13 2 1 6 (.force 18 1 8 13 (.branch 24 (.contra 24 6) (.contra 24 18) (.contra 24 28)))) (.force 20 2 0 6 (.force 9 0 1 20 (.branch 24 (.contra 24 9) (.contra 24 6) (.contra 24 28)))) (.contra 6 32)))) (.force 20 2 0 33 (.force 9 0 1 20 (.force 24 1 9 28 (.force 6 0 24 20 (.force 13 2 1 6 (.branch 18 (.contra 18 8) (.contra 18 24) (.contra 18 13))))))) (.contra 0 29)))))))) (.contra 1 7))) (.branch 18 (.force 4 1 18 3 (.branch 1 (.force 7 2 8 1 (.force 21 2 1 15 (.force 23 2 1 5 (.force 26 1 16 1 (.force 27 1 16 1 (.force 28 2 8 1 (.force 24 1 18 28 (.force 9 2 24 1 (.branch 0 (.force 20 1 0 9 (.force 29 2 0 26 (.branch 33 (.contra 33 1) (.contra 33 20) (.contra 33 29)))) (.force 20 0 0 9 (.force 6 2 24 20 (.branch 32 (.contra 32 1) (.contra 32 0) (.contra 32 6)))) (.contra 0 21)))))))))) (.contra 1 4) (.force 7 0 8 1 (.force 13 1 1 18 (.force 21 0 1 15 (.force 23 0 1 5 (.force 28 0 8 1 (.branch 0 (.contra 0 21) (.force 32 0 0 1 (.force 6 2 32 13 (.force 20 0 0 6 (.force 9 1 1 20 (.branch 24 (.contra 24 18) (.contra 24 9) (.contra 24 6)))))) (.force 29 0 0 30 (.force 26 1 16 29 (.force 33 1 1 29 (.force 20 0 0 33 (.force 6 2 20 13 (.force 9 1 1 20 (.branch 24 (.contra 24 18) (.contra 24 9) (.contra 24 6)))))))))))))))) (.contra 18 8) (.branch 24 (.force 28 2 8 24 (.branch 1 (.force 4 1 1 18 (.force 7 2 8 1 (.force 13 1 1 18 (.force 6 2 24 13 (.force 21 2 1 15 (.force 23 2 1 5 (.force 26 1 16 1 (.force 27 1 16 1 (.force 32 1 1 6 (.force 0 0 32 21 (.force 20 1 0 6 (.force 9 2 24 20 (.force 29 2 0 26 (.branch 33 (.contra 33 1) (.contra 33 20) (.contra 33 29))))))))))))))) (.force 4 0 1 18 (.force 9 2 24 1 (.force 13 0 1 18 (.force 26 0 16 1 (.force 27 0 16 1 (.force 29 2 26 30 (.force 33 0 1 29 (.force 20 1 9 33 (.force 0 0 29 20 (.force 6 2 24 20 (.branch 32 (.contra 32 0) (.contra 32 1) (.contra 32 6)))))))))))) (.contra 1 28))) (.branch 6 (.force 13 1 18 6 (.branch 1 (.force 4 1 1 18 (.force 7 2 8 1 (.force 9 2 24 1 (.force 20 1 9 6 (.force 21 2 1 15 (.force 0 0 20 21 (.force 23 2 1 5 (.force 26 1 16 1 (.force 27 1 16 1 (.force 28 2 8 1 (.force 29 2 0 26 (.branch 33 (.contra 33 1) (.contra 33 20) (.contra 33 29))))))))))))) (.contra 1 13) (.force 7 0 8 1 (.force 9 0 24 1 (.force 21 0 1 15 (.force 23 0 1 5 (.force 28 0 8 1 (.force 32 1 1 6 (.force 0 2 32 21 (.force 20 1 0 9 (.force 29 0 0 30 (.branch 33 (.contra 33 29) (.contra 33 20) (.contra 33 1))))))))))))) (.contra 6 24) (.branch 20 (.force 9 2 24 20 (.branch 1 (.force 4 1 1 18 (.force 7 2 8 1 (.force 13 1 1 18 (.force 21 2 1 15 (.force 0 1 20 21 (.branch 32 (.contra 32 1) (.contra 32 0) (.contra 32 6))))))) (.force 4 0 1 18 (.force 13 0 1 18 (.force 26 0 16 1 (.force 27 0 16 1 (.force 29 2 26 30 (.branch 33 (.contra 33 20) (.contra 33 1) (.contra 33 29))))))) (.contra 1 9))) (.branch 0 (.force 21 2 0 15 (.force 29 2 0 30 (.force 32 1 0 6 (.force 1 0 32 21 (.branch 33 (.contra 33 1) (.contra 33 20) (.contra 33 29)))))) (.contra 0 20) (.force 21 0 0 15 (.force 29 0 0 30 (.force 26 1 16 29 (.force 1 2 21 26 (.branch 33 (.contra 33 29) (.contra 33 20) (.contra 33 1))))))) (.contra 20 6))) (.contra 24 18))) (.contra 8 3))) (.contra 5 16)))) (.force 2 1 11 15 (.force 12 0 2 10 (.branch 31 (.contra 31 12) (.contra 31 22) (.contra 31 15)))))))))))

theorem h_ab : hasEdge edgesData 17 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem h_ref : checkColTree edgesData refTree [(17, 0), (19, 1)] = true := by decide +kernel

end PEqualNP.Outside.L_lib_27417_aux

theorem PEqualNP.Outside.L_lib_27417 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 20), (0, 21), (0, 29), (0, 32), (1, 4), (1, 7), (1, 9), (1, 13), (1, 21), (1, 23), (1, 26), (1, 27), (1, 28), (1, 32), (1, 33), (2, 11), (2, 12), (2, 15), (3, 4), (3, 5), (3, 8), (3, 27), (4, 18), (5, 7), (5, 16), (5, 23), (6, 13), (6, 20), (6, 24), (6, 32), (7, 8), (8, 18), (8, 28), (9, 20), (9, 24), (10, 11), (10, 12), (10, 22), (11, 14), (11, 30), (12, 31), (13, 18), (14, 17), (14, 19), (14, 22), (15, 21), (15, 31), (15, 34), (16, 26), (16, 27), (16, 30), (17, 19), (17, 25), (17, 30), (18, 24), (19, 25), (19, 34), (20, 33), (22, 31), (22, 34), (23, 30), (24, 28), (25, 30), (25, 34), (26, 29), (29, 30), (29, 33)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  exact PEqualNP.Outside.L_lib_27417_aux.no_col_of_tree _ 17 19 _ PEqualNP.Outside.L_lib_27417_aux.h_ab PEqualNP.Outside.L_lib_27417_aux.h_ref
