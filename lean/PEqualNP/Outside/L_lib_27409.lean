import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27409_aux

def hasEdge (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  E.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))

theorem hasEdge_sound (E : List (ℕ × ℕ)) (col : ℕ → Fin 3)
    (hcol : ∀ e ∈ E, col e.1 ≠ col e.2) (u v : ℕ) (he : hasEdge E u v = true) :
    col u ≠ col v := by
  simp only [hasEdge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
  rcases he with ⟨e, heE, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · intro h; exact hcol e heE (by rw [h1, h2, h])
  · intro h; exact hcol e heE (by rw [h1, h2, h])

def edgesData : List (ℕ × ℕ) := [(0, 2), (0, 14), (0, 17), (0, 22), (1, 18), (1, 20), (1, 23), (1, 32), (2, 4), (2, 5), (2, 11), (2, 26), (2, 27), (3, 5), (3, 19), (3, 28), (3, 30), (4, 13), (4, 20), (4, 33), (5, 6), (5, 20), (5, 22), (5, 25), (6, 26), (6, 29), (6, 30), (7, 12), (7, 14), (7, 17), (7, 31), (8, 14), (8, 21), (8, 31), (9, 16), (9, 17), (9, 31), (10, 15), (10, 19), (10, 30), (11, 31), (12, 18), (13, 22), (13, 23), (13, 27), (14, 20), (14, 27), (15, 23), (15, 24), (15, 28), (15, 29), (16, 20), (16, 32), (16, 33), (17, 25), (17, 33), (18, 21), (18, 31), (19, 26), (19, 29), (21, 23), (21, 27), (22, 33), (24, 26), (24, 30), (26, 28), (31, 32)]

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

def refTree : ColTree := .branch 20 (.branch 14 (.contra 14 20) (.force 0 2 2 14 (.force 22 0 0 5 (.force 27 2 2 14 (.force 13 1 27 22 (.force 4 2 2 13 (.force 33 1 4 22 (.force 16 2 20 33 (.force 17 0 0 33 (.force 7 2 17 14 (.force 9 1 16 17 (.force 25 2 17 5 (.force 31 0 7 9 (.force 8 2 14 31 (.force 32 1 16 31 (.force 1 2 32 20 (.force 18 1 1 31 (.force 12 0 18 7 (.force 21 0 8 18 (.branch 23 (.contra 23 21) (.contra 23 13) (.contra 23 1)))))))))))))))))))) (.force 0 1 2 14 (.force 27 1 2 14 (.branch 17 (.force 7 1 17 14 (.force 25 2 17 5 (.branch 31 (.force 8 1 14 31 (.branch 26 (.contra 26 2) (.branch 1 (.contra 1 20) (.force 18 2 1 31 (.force 12 0 18 7 (.force 21 0 8 18 (.force 23 2 1 21 (.force 13 0 27 23 (.force 22 2 0 13 (.force 32 2 1 31 (.force 16 1 32 20 (.branch 33 (.contra 33 17) (.contra 33 16) (.contra 33 22)))))))))) (.force 18 1 1 31 (.force 32 1 1 31 (.force 16 2 32 20 (.force 9 1 16 17 (.force 33 1 16 17 (.force 4 2 33 2 (.force 13 0 27 4 (.force 22 2 0 13 (.force 23 1 1 13 (.branch 15 (.force 24 2 26 15 (.force 28 2 26 15 (.force 3 0 28 5 (.force 19 2 26 3 (.force 10 1 19 15 (.branch 30 (.contra 30 3) (.contra 30 10) (.contra 30 24))))))) (.contra 15 23) (.force 24 0 26 15 (.force 28 0 26 15 (.force 3 2 28 5 (.force 19 0 26 3 (.force 10 1 19 15 (.branch 30 (.contra 30 24) (.contra 30 10) (.contra 30 3)))))))))))))))))) (.force 6 0 26 5 (.branch 1 (.contra 1 20) (.force 18 2 1 31 (.force 12 0 18 7 (.force 21 0 8 18 (.force 23 2 1 21 (.force 13 0 27 23 (.force 22 2 0 13 (.force 32 2 1 31 (.force 16 1 32 20 (.branch 33 (.contra 33 17) (.contra 33 16) (.contra 33 22)))))))))) (.force 18 1 1 31 (.force 32 1 1 31 (.force 16 2 32 20 (.force 9 1 16 17 (.force 33 1 16 17 (.force 4 2 33 2 (.force 13 0 27 4 (.force 22 2 0 13 (.force 23 1 1 13 (.branch 15 (.force 24 1 26 15 (.force 28 1 26 15 (.force 30 2 24 6 (.force 3 0 28 30 (.force 10 1 30 15 (.branch 19 (.contra 19 3) (.contra 19 10) (.contra 19 26))))))) (.contra 15 23) (.force 29 1 6 15 (.force 19 0 26 29 (.force 3 2 19 5 (.force 10 1 19 15 (.branch 30 (.contra 30 6) (.contra 30 10) (.contra 30 3)))))))))))))))))))) (.contra 31 7) (.force 9 1 17 31 (.force 11 1 2 31 (.force 16 2 9 20 (.force 33 1 16 17 (.force 4 2 33 2 (.force 13 0 27 4 (.force 22 2 0 13 (.branch 26 (.contra 26 2) (.branch 1 (.contra 1 20) (.force 18 0 1 31 (.force 12 2 18 7 (.force 21 2 18 27 (.branch 23 (.contra 23 13) (.contra 23 1) (.contra 23 21))))) (.force 23 1 1 13 (.branch 15 (.force 24 2 26 15 (.force 28 2 26 15 (.force 3 0 28 5 (.force 19 2 26 3 (.force 10 1 19 15 (.branch 30 (.contra 30 3) (.contra 30 10) (.contra 30 24))))))) (.contra 15 23) (.force 24 0 26 15 (.force 28 0 26 15 (.force 3 2 28 5 (.force 19 0 26 3 (.force 10 1 19 15 (.branch 30 (.contra 30 24) (.contra 30 10) (.contra 30 3)))))))))) (.force 6 0 26 5 (.branch 1 (.contra 1 20) (.force 18 0 1 31 (.force 12 2 18 7 (.force 21 2 18 27 (.branch 23 (.contra 23 13) (.contra 23 1) (.contra 23 21))))) (.force 23 1 1 13 (.branch 15 (.force 24 1 26 15 (.force 28 1 26 15 (.force 30 2 24 6 (.force 3 0 28 30 (.force 10 1 30 15 (.branch 19 (.contra 19 3) (.contra 19 10) (.contra 19 26))))))) (.contra 15 23) (.force 29 1 6 15 (.force 19 0 26 29 (.force 3 2 19 5 (.force 10 1 19 15 (.branch 30 (.contra 30 6) (.contra 30 10) (.contra 30 3))))))))))))))))))))) (.contra 17 0) (.force 25 0 17 5 (.branch 26 (.contra 26 2) (.branch 1 (.contra 1 20) (.branch 3 (.force 19 2 26 3 (.force 28 2 26 3 (.branch 15 (.force 10 1 19 15 (.force 23 2 1 15 (.force 13 0 27 23 (.force 21 0 27 23 (.force 8 1 21 14 (.force 18 2 1 21 (.force 22 2 0 13 (.force 24 2 26 15 (.branch 30 (.contra 30 3) (.contra 30 10) (.contra 30 24)))))))))) (.force 10 0 19 15 (.force 29 0 19 15 (.force 6 2 26 29 (.force 30 1 10 6 (.branch 4 (.contra 4 2) (.force 33 0 17 4 (.force 22 2 0 33 (.force 13 0 27 22 (.force 23 2 1 13 (.force 21 0 27 23 (.force 8 1 21 14 (.force 18 2 1 21 (.force 31 0 8 18 (.force 7 1 17 31 (.force 9 1 17 31 (.force 12 0 18 7 (.force 16 2 9 20 (.branch 32 (.contra 32 31) (.contra 32 1) (.contra 32 16)))))))))))))) (.force 13 0 27 4 (.force 22 2 0 13 (.force 23 2 1 13 (.force 21 0 27 23 (.force 8 1 21 14 (.force 18 2 1 21 (.force 31 0 8 18 (.force 7 1 17 31 (.force 9 1 17 31 (.force 12 0 18 7 (.force 16 2 9 20 (.branch 32 (.contra 32 31) (.contra 32 1) (.contra 32 16)))))))))))))))))) (.contra 15 28)))) (.contra 3 5) (.force 19 0 26 3 (.force 28 0 26 3 (.branch 15 (.contra 15 28) (.force 10 2 19 15 (.force 29 2 19 15 (.force 6 0 26 29 (.force 30 1 10 6 (.branch 4 (.contra 4 2) (.force 33 0 17 4 (.force 22 2 0 33 (.force 13 0 27 22 (.force 23 2 1 13 (.force 21 0 27 23 (.force 8 1 21 14 (.force 18 2 1 21 (.force 31 0 8 18 (.force 7 1 17 31 (.force 9 1 17 31 (.force 12 0 18 7 (.force 16 2 9 20 (.branch 32 (.contra 32 31) (.contra 32 1) (.contra 32 16)))))))))))))) (.force 13 0 27 4 (.force 22 2 0 13 (.force 23 2 1 13 (.force 21 0 27 23 (.force 8 1 21 14 (.force 18 2 1 21 (.force 31 0 8 18 (.force 7 1 17 31 (.force 9 1 17 31 (.force 12 0 18 7 (.force 16 2 9 20 (.branch 32 (.contra 32 31) (.contra 32 1) (.contra 32 16)))))))))))))))))) (.force 10 1 19 15 (.force 23 0 1 15 (.force 13 2 27 23 (.force 4 1 2 13 (.force 21 2 27 23 (.force 18 0 1 21 (.force 22 0 0 13 (.branch 33 (.contra 33 22) (.contra 33 4) (.contra 33 17))))))))))))) (.branch 3 (.force 19 2 26 3 (.force 28 2 26 3 (.branch 15 (.force 10 1 19 15 (.force 23 1 1 15 (.force 24 2 26 15 (.branch 30 (.contra 30 3) (.contra 30 10) (.contra 30 24))))) (.force 10 0 19 15 (.force 23 0 1 15 (.force 13 2 27 23 (.force 4 1 2 13 (.force 21 2 27 23 (.force 22 0 0 13 (.branch 33 (.contra 33 22) (.contra 33 4) (.contra 33 17)))))))) (.contra 15 28)))) (.contra 3 5) (.force 19 0 26 3 (.force 28 0 26 3 (.branch 15 (.contra 15 28) (.force 10 2 19 15 (.force 23 0 1 15 (.force 13 2 27 23 (.force 4 1 2 13 (.force 21 2 27 23 (.force 22 0 0 13 (.branch 33 (.contra 33 22) (.contra 33 4) (.contra 33 17)))))))) (.force 10 1 19 15 (.force 24 0 26 15 (.branch 30 (.contra 30 24) (.contra 30 10) (.contra 30 3))))))))) (.force 6 0 26 5 (.branch 1 (.contra 1 20) (.branch 3 (.force 19 1 26 3 (.force 28 1 26 3 (.force 29 2 19 6 (.force 15 0 28 29 (.force 10 2 19 15 (.force 23 2 1 15 (.force 13 0 27 23 (.force 21 0 27 23 (.force 8 1 21 14 (.force 18 2 1 21 (.force 22 2 0 13 (.force 24 1 26 15 (.branch 30 (.contra 30 3) (.contra 30 24) (.contra 30 10)))))))))))))) (.contra 3 5) (.force 30 1 3 6 (.force 24 0 26 30 (.branch 15 (.contra 15 24) (.force 28 0 26 15 (.force 29 2 6 15 (.branch 4 (.contra 4 2) (.force 33 0 17 4 (.force 22 2 0 33 (.force 13 0 27 22 (.force 23 2 1 13 (.force 21 0 27 23 (.force 8 1 21 14 (.force 18 2 1 21 (.force 31 0 8 18 (.force 7 1 17 31 (.force 9 1 17 31 (.force 12 0 18 7 (.force 16 2 9 20 (.branch 32 (.contra 32 31) (.contra 32 1) (.contra 32 16)))))))))))))) (.force 13 0 27 4 (.force 22 2 0 13 (.force 23 2 1 13 (.force 21 0 27 23 (.force 8 1 21 14 (.force 18 2 1 21 (.force 31 0 8 18 (.force 7 1 17 31 (.force 9 1 17 31 (.force 12 0 18 7 (.force 16 2 9 20 (.branch 32 (.contra 32 31) (.contra 32 1) (.contra 32 16)))))))))))))))) (.force 10 0 30 15 (.force 19 1 26 10 (.branch 29 (.contra 29 6) (.contra 29 19) (.contra 29 15)))))))) (.branch 3 (.force 19 1 26 3 (.force 28 1 26 3 (.force 29 2 19 6 (.force 15 0 28 29 (.force 10 2 19 15 (.force 23 1 1 15 (.force 24 1 26 15 (.branch 30 (.contra 30 3) (.contra 30 24) (.contra 30 10))))))))) (.contra 3 5) (.force 30 1 3 6 (.force 24 0 26 30 (.branch 15 (.contra 15 24) (.force 23 0 1 15 (.force 13 2 27 23 (.force 4 1 2 13 (.force 21 2 27 23 (.force 22 0 0 13 (.branch 33 (.contra 33 22) (.contra 33 4) (.contra 33 17))))))) (.force 10 0 30 15 (.force 19 1 26 10 (.branch 29 (.contra 29 6) (.contra 29 19) (.contra 29 15)))))))))))))))) (.contra 20 5) (.force 4 1 2 20 (.branch 14 (.branch 26 (.contra 26 2) (.branch 0 (.contra 0 2) (.branch 17 (.force 25 2 17 5 (.force 33 2 17 4 (.force 22 0 0 33 (.force 13 2 4 22 (.force 27 1 2 13 (.branch 1 (.force 23 1 1 13 (.branch 15 (.force 24 2 26 15 (.force 28 2 26 15 (.force 3 0 28 5 (.force 19 2 26 3 (.force 10 1 19 15 (.branch 30 (.contra 30 3) (.contra 30 10) (.contra 30 24))))))) (.contra 15 23) (.force 24 0 26 15 (.force 28 0 26 15 (.force 3 2 28 5 (.force 19 0 26 3 (.force 10 1 19 15 (.branch 30 (.contra 30 24) (.contra 30 10) (.contra 30 3))))))))) (.force 23 0 1 13 (.force 21 2 27 23 (.force 8 1 21 14 (.force 18 0 1 21 (.force 31 2 8 18 (.force 7 1 17 31 (.force 9 1 17 31 (.force 11 1 2 31 (.force 12 2 18 7 (.force 16 0 9 20 (.branch 32 (.contra 32 16) (.contra 32 1) (.contra 32 31)))))))))))) (.contra 1 20))))))) (.contra 17 0) (.force 7 1 17 14 (.force 25 0 17 5 (.force 33 0 17 4 (.force 16 1 20 33 (.force 9 0 16 17 (.force 22 2 0 33 (.force 13 0 4 22 (.force 31 2 7 9 (.force 8 1 14 31 (.force 11 1 2 31 (.force 32 0 16 31 (.force 1 1 32 20 (.force 18 0 1 31 (.force 12 2 18 7 (.force 21 2 8 18 (.branch 23 (.contra 23 13) (.contra 23 1) (.contra 23 21)))))))))))))))))) (.force 22 0 0 5 (.force 13 2 4 22 (.force 27 1 2 13 (.force 33 2 4 22 (.branch 17 (.force 25 2 17 5 (.branch 1 (.force 23 1 1 13 (.branch 15 (.force 24 2 26 15 (.force 28 2 26 15 (.force 3 0 28 5 (.force 19 2 26 3 (.force 10 1 19 15 (.branch 30 (.contra 30 3) (.contra 30 10) (.contra 30 24))))))) (.contra 15 23) (.force 24 0 26 15 (.force 28 0 26 15 (.force 3 2 28 5 (.force 19 0 26 3 (.force 10 1 19 15 (.branch 30 (.contra 30 24) (.contra 30 10) (.contra 30 3))))))))) (.force 23 0 1 13 (.force 21 2 27 23 (.force 8 1 21 14 (.force 18 0 1 21 (.force 31 2 8 18 (.force 7 1 17 31 (.force 9 1 17 31 (.force 11 1 2 31 (.force 12 2 18 7 (.force 16 0 9 20 (.branch 32 (.contra 32 16) (.contra 32 1) (.contra 32 31)))))))))))) (.contra 1 20))) (.force 7 2 17 14 (.branch 31 (.force 9 2 17 31 (.branch 1 (.force 23 1 1 13 (.branch 15 (.force 24 2 26 15 (.force 28 2 26 15 (.force 3 0 28 5 (.force 19 2 26 3 (.force 10 1 19 15 (.branch 30 (.contra 30 3) (.contra 30 10) (.contra 30 24))))))) (.contra 15 23) (.force 24 0 26 15 (.force 28 0 26 15 (.force 3 2 28 5 (.force 19 0 26 3 (.force 10 1 19 15 (.branch 30 (.contra 30 24) (.contra 30 10) (.contra 30 3))))))))) (.force 18 2 1 31 (.force 21 0 18 27 (.branch 23 (.contra 23 21) (.contra 23 1) (.contra 23 13)))) (.contra 1 20))) (.force 8 2 14 31 (.force 11 2 2 31 (.force 21 0 8 27 (.force 18 2 21 31 (.force 23 1 21 13 (.force 1 0 18 23 (.force 32 2 1 31 (.branch 15 (.force 24 2 26 15 (.force 28 2 26 15 (.force 3 0 28 5 (.force 19 2 26 3 (.force 10 1 19 15 (.branch 30 (.contra 30 3) (.contra 30 10) (.contra 30 24))))))) (.contra 15 23) (.force 24 0 26 15 (.force 28 0 26 15 (.force 3 2 28 5 (.force 19 0 26 3 (.force 10 1 19 15 (.branch 30 (.contra 30 24) (.contra 30 10) (.contra 30 3))))))))))))))) (.contra 31 7))) (.contra 17 0))))))) (.force 6 0 26 5 (.branch 0 (.contra 0 2) (.branch 17 (.force 25 2 17 5 (.force 33 2 17 4 (.force 22 0 0 33 (.force 13 2 4 22 (.force 27 1 2 13 (.branch 1 (.force 23 1 1 13 (.branch 15 (.force 24 1 26 15 (.force 28 1 26 15 (.force 30 2 24 6 (.force 3 0 28 30 (.force 10 1 30 15 (.branch 19 (.contra 19 3) (.contra 19 10) (.contra 19 26))))))) (.contra 15 23) (.force 29 1 6 15 (.force 19 0 26 29 (.force 3 2 19 5 (.force 10 1 19 15 (.branch 30 (.contra 30 6) (.contra 30 10) (.contra 30 3)))))))) (.force 23 0 1 13 (.force 21 2 27 23 (.force 8 1 21 14 (.force 18 0 1 21 (.force 31 2 8 18 (.force 7 1 17 31 (.force 9 1 17 31 (.force 11 1 2 31 (.force 12 2 18 7 (.force 16 0 9 20 (.branch 32 (.contra 32 16) (.contra 32 1) (.contra 32 31)))))))))))) (.contra 1 20))))))) (.contra 17 0) (.force 7 1 17 14 (.force 25 0 17 5 (.force 33 0 17 4 (.force 16 1 20 33 (.force 9 0 16 17 (.force 22 2 0 33 (.force 13 0 4 22 (.force 31 2 7 9 (.force 8 1 14 31 (.force 11 1 2 31 (.force 32 0 16 31 (.force 1 1 32 20 (.force 18 0 1 31 (.force 12 2 18 7 (.force 21 2 8 18 (.branch 23 (.contra 23 13) (.contra 23 1) (.contra 23 21)))))))))))))))))) (.force 22 0 0 5 (.force 13 2 4 22 (.force 27 1 2 13 (.force 33 2 4 22 (.branch 17 (.force 25 2 17 5 (.branch 1 (.force 23 1 1 13 (.branch 15 (.force 24 1 26 15 (.force 28 1 26 15 (.force 30 2 24 6 (.force 3 0 28 30 (.force 10 1 30 15 (.branch 19 (.contra 19 3) (.contra 19 10) (.contra 19 26))))))) (.contra 15 23) (.force 29 1 6 15 (.force 19 0 26 29 (.force 3 2 19 5 (.force 10 1 19 15 (.branch 30 (.contra 30 6) (.contra 30 10) (.contra 30 3)))))))) (.force 23 0 1 13 (.force 21 2 27 23 (.force 8 1 21 14 (.force 18 0 1 21 (.force 31 2 8 18 (.force 7 1 17 31 (.force 9 1 17 31 (.force 11 1 2 31 (.force 12 2 18 7 (.force 16 0 9 20 (.branch 32 (.contra 32 16) (.contra 32 1) (.contra 32 31)))))))))))) (.contra 1 20))) (.force 7 2 17 14 (.branch 31 (.force 9 2 17 31 (.branch 1 (.force 23 1 1 13 (.branch 15 (.force 24 1 26 15 (.force 28 1 26 15 (.force 30 2 24 6 (.force 3 0 28 30 (.force 10 1 30 15 (.branch 19 (.contra 19 3) (.contra 19 10) (.contra 19 26))))))) (.contra 15 23) (.force 29 1 6 15 (.force 19 0 26 29 (.force 3 2 19 5 (.force 10 1 19 15 (.branch 30 (.contra 30 6) (.contra 30 10) (.contra 30 3)))))))) (.force 18 2 1 31 (.force 21 0 18 27 (.branch 23 (.contra 23 21) (.contra 23 1) (.contra 23 13)))) (.contra 1 20))) (.force 8 2 14 31 (.force 11 2 2 31 (.force 21 0 8 27 (.force 18 2 21 31 (.force 23 1 21 13 (.force 1 0 18 23 (.force 32 2 1 31 (.branch 15 (.force 24 1 26 15 (.force 28 1 26 15 (.force 30 2 24 6 (.force 3 0 28 30 (.force 10 1 30 15 (.branch 19 (.contra 19 3) (.contra 19 10) (.contra 19 26))))))) (.contra 15 23) (.force 29 1 6 15 (.force 19 0 26 29 (.force 3 2 19 5 (.force 10 1 19 15 (.branch 30 (.contra 30 6) (.contra 30 10) (.contra 30 3)))))))))))))) (.contra 31 7))) (.contra 17 0))))))))) (.force 0 2 2 14 (.force 22 0 0 5 (.force 13 2 4 22 (.branch 27 (.contra 27 2) (.contra 27 14) (.contra 27 13))))) (.contra 14 20)))

theorem h_ab : hasEdge edgesData 2 5 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem h_ref : checkColTree edgesData refTree [(2, 0), (5, 1)] = true := by decide +kernel

end PEqualNP.Outside.L_lib_27409_aux

theorem PEqualNP.Outside.L_lib_27409 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 2), (0, 14), (0, 17), (0, 22), (1, 18), (1, 20), (1, 23), (1, 32), (2, 4), (2, 5), (2, 11), (2, 26), (2, 27), (3, 5), (3, 19), (3, 28), (3, 30), (4, 13), (4, 20), (4, 33), (5, 6), (5, 20), (5, 22), (5, 25), (6, 26), (6, 29), (6, 30), (7, 12), (7, 14), (7, 17), (7, 31), (8, 14), (8, 21), (8, 31), (9, 16), (9, 17), (9, 31), (10, 15), (10, 19), (10, 30), (11, 31), (12, 18), (13, 22), (13, 23), (13, 27), (14, 20), (14, 27), (15, 23), (15, 24), (15, 28), (15, 29), (16, 20), (16, 32), (16, 33), (17, 25), (17, 33), (18, 21), (18, 31), (19, 26), (19, 29), (21, 23), (21, 27), (22, 33), (24, 26), (24, 30), (26, 28), (31, 32)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  exact PEqualNP.Outside.L_lib_27409_aux.no_col_of_tree _ 2 5 _ PEqualNP.Outside.L_lib_27409_aux.h_ab PEqualNP.Outside.L_lib_27409_aux.h_ref
