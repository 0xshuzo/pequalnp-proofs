import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27225_aux

def hasEdge (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  E.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))

theorem hasEdge_sound (E : List (ℕ × ℕ)) (col : ℕ → Fin 3)
    (hcol : ∀ e ∈ E, col e.1 ≠ col e.2) (u v : ℕ) (he : hasEdge E u v = true) :
    col u ≠ col v := by
  simp only [hasEdge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
  rcases he with ⟨e, heE, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · intro h; exact hcol e heE (by rw [h1, h2, h])
  · intro h; exact hcol e heE (by rw [h1, h2, h])

def edgesData : List (ℕ × ℕ) := [(0, 5), (0, 6), (0, 11), (0, 15), (1, 2), (1, 5), (1, 6), (1, 16), (2, 10), (2, 20), (3, 7), (3, 9), (3, 16), (3, 21), (4, 11), (4, 12), (4, 13), (4, 15), (5, 17), (5, 21), (6, 20), (7, 8), (7, 10), (7, 14), (7, 18), (8, 12), (8, 13), (8, 19), (9, 11), (9, 12), (9, 17), (9, 18), (10, 16), (10, 19), (11, 21), (12, 14), (13, 20), (14, 17), (14, 21), (15, 20), (16, 17), (18, 21), (19, 20)]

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

def refTree : ColTree := .branch 9 (.contra 9 3) (.branch 21 (.contra 21 3) (.branch 5 (.force 17 2 9 5 (.force 14 0 17 21 (.force 12 2 9 14 (.force 8 0 12 7 (.force 16 1 3 17 (.force 1 2 16 5 (.branch 0 (.contra 0 5) (.force 6 0 0 1 (.branch 20 (.contra 20 6) (.force 2 0 1 20 (.force 10 2 16 2 (.branch 19 (.contra 19 8) (.contra 19 20) (.contra 19 10)))) (.force 13 1 8 20 (.force 4 0 12 13 (.branch 15 (.contra 15 4) (.contra 15 0) (.contra 15 20)))))) (.force 11 0 0 9 (.force 4 1 11 12 (.force 13 2 8 4 (.force 15 0 0 4 (.force 20 1 13 15 (.force 2 0 1 20 (.force 6 0 0 20 (.force 10 2 16 2 (.branch 19 (.contra 19 8) (.contra 19 20) (.contra 19 10))))))))))))))))) (.contra 5 21) (.force 17 0 9 5 (.force 14 2 17 21 (.force 12 0 9 14 (.force 8 2 12 7 (.branch 0 (.force 11 2 0 9 (.force 4 1 11 12 (.force 13 0 8 4 (.force 15 2 0 4 (.force 20 1 13 15 (.force 6 2 0 20 (.force 19 0 8 20 (.force 10 2 19 7 (.force 2 0 10 20 (.force 1 1 2 5 (.branch 16 (.contra 16 3) (.contra 16 1) (.contra 16 10)))))))))))) (.branch 1 (.force 6 2 0 1 (.branch 20 (.force 13 1 8 20 (.force 4 2 12 13 (.branch 15 (.contra 15 20) (.contra 15 0) (.contra 15 4)))) (.force 2 2 1 20 (.force 10 0 2 7 (.branch 19 (.contra 19 10) (.contra 19 20) (.contra 19 8)))) (.contra 20 6))) (.force 16 2 1 3 (.force 10 0 16 7 (.force 2 2 1 10 (.force 19 1 8 10 (.force 20 0 2 19 (.force 6 2 0 20 (.force 13 1 8 20 (.force 4 2 12 13 (.branch 15 (.contra 15 20) (.contra 15 0) (.contra 15 4)))))))))) (.contra 1 5)) (.contra 0 5))))))) (.force 11 0 9 21 (.force 14 0 21 7 (.force 12 2 9 14 (.force 4 1 11 12 (.force 8 0 12 7 (.force 13 2 8 4 (.force 17 2 9 14 (.force 16 1 3 17 (.force 18 0 9 21 (.branch 20 (.force 15 2 4 20 (.force 0 1 11 15 (.force 5 0 0 21 (.force 1 2 16 5 (.branch 6 (.contra 6 20) (.contra 6 0) (.contra 6 1)))))) (.force 19 2 8 20 (.force 10 0 16 19 (.force 2 2 10 20 (.force 1 0 16 2 (.force 5 1 1 21 (.force 0 2 11 5 (.branch 6 (.contra 6 1) (.contra 6 20) (.contra 6 0)))))))) (.contra 20 13)))))))))))) (.force 18 0 9 7 (.branch 21 (.contra 21 3) (.force 11 0 9 21 (.branch 0 (.contra 0 11) (.branch 4 (.contra 4 11) (.force 12 0 9 4 (.force 8 2 12 7 (.force 13 0 8 4 (.force 14 2 12 21 (.branch 20 (.contra 20 13) (.force 19 0 8 20 (.force 10 2 19 7 (.force 2 0 10 20 (.force 16 1 10 3 (.force 1 2 16 2 (.force 5 0 0 1 (.branch 17 (.contra 17 5) (.contra 17 16) (.contra 17 9)))))))) (.force 6 0 0 20 (.force 15 0 0 20 (.branch 1 (.contra 1 6) (.force 2 0 1 20 (.force 10 2 2 7 (.branch 16 (.contra 16 3) (.contra 16 1) (.contra 16 10)))) (.force 5 0 0 1 (.force 16 1 1 3 (.branch 17 (.contra 17 5) (.contra 17 16) (.contra 17 9)))))))))))) (.force 15 0 0 4 (.branch 20 (.contra 20 15) (.force 13 0 4 20 (.force 8 2 13 7 (.force 19 0 8 20 (.force 10 2 19 7 (.force 2 0 10 20 (.force 16 1 10 3 (.force 1 2 16 2 (.force 5 0 0 1 (.branch 17 (.contra 17 5) (.contra 17 16) (.contra 17 9)))))))))) (.force 6 0 0 20 (.branch 1 (.contra 1 6) (.force 2 0 1 20 (.force 10 2 2 7 (.branch 16 (.contra 16 3) (.contra 16 1) (.contra 16 10)))) (.force 5 0 0 1 (.force 16 1 1 3 (.branch 17 (.contra 17 5) (.contra 17 16) (.contra 17 9))))))))) (.force 5 0 0 21 (.force 17 1 9 5 (.force 16 2 3 17 (.force 1 1 16 5 (.force 6 0 0 1 (.force 10 0 16 7 (.force 2 2 1 10 (.force 20 1 2 6 (.force 15 0 0 20 (.force 19 2 10 20 (.force 8 0 19 7 (.force 12 1 8 9 (.force 4 2 11 12 (.branch 13 (.contra 13 8) (.contra 13 20) (.contra 13 4))))))))))))))))) (.force 14 0 21 7 (.force 12 1 9 14 (.force 17 1 9 14 (.force 5 0 21 17 (.force 16 2 3 17 (.force 1 1 16 5 (.force 10 0 16 7 (.force 2 2 1 10 (.branch 20 (.force 6 2 1 20 (.force 0 1 5 6 (.force 11 0 0 9 (.force 4 2 11 12 (.branch 15 (.contra 15 20) (.contra 15 0) (.contra 15 4)))))) (.force 19 2 10 20 (.force 8 0 19 12 (.force 13 2 8 20 (.force 4 0 12 13 (.force 11 1 9 4 (.force 0 2 11 5 (.branch 15 (.contra 15 4) (.contra 15 20) (.contra 15 0)))))))) (.contra 20 2))))))))))))

theorem h_ab : hasEdge edgesData 3 7 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem h_ref : checkColTree edgesData refTree [(3, 0), (7, 1)] = true := by decide +kernel

end PEqualNP.Outside.L_lib_27225_aux

theorem PEqualNP.Outside.L_lib_27225 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 5), (0, 6), (0, 11), (0, 15), (1, 2), (1, 5), (1, 6), (1, 16), (2, 10), (2, 20), (3, 7), (3, 9), (3, 16), (3, 21), (4, 11), (4, 12), (4, 13), (4, 15), (5, 17), (5, 21), (6, 20), (7, 8), (7, 10), (7, 14), (7, 18), (8, 12), (8, 13), (8, 19), (9, 11), (9, 12), (9, 17), (9, 18), (10, 16), (10, 19), (11, 21), (12, 14), (13, 20), (14, 17), (14, 21), (15, 20), (16, 17), (18, 21), (19, 20)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  exact PEqualNP.Outside.L_lib_27225_aux.no_col_of_tree _ 3 7 _ PEqualNP.Outside.L_lib_27225_aux.h_ab PEqualNP.Outside.L_lib_27225_aux.h_ref
