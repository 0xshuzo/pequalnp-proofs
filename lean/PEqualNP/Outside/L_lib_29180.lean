import Mathlib.Data.Finset.Card

namespace PEqualNP.Outside.L_lib_29180

def baseN : List (List ℕ) :=
  [[7, 8], [2, 3], [3, 9], [4, 5], [5, 10], [6, 11], [0, 12], [1, 2, 8], [1, 2], [3, 4], [5, 6], [0, 6], [0, 1]]

def walk (pref cyc : List ℕ) (i : ℕ) : ℕ :=
  if i < pref.length then pref.getD i 0
  else cyc.getD ((i - pref.length) % cyc.length) 0

def listMemB (xs : List ℕ) (x : ℕ) : Bool :=
  match xs with
  | [] => false
  | y :: ys => Nat.beq y x || listMemB ys x

def pairMemB (xs : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  match xs with
  | [] => false
  | p :: ps => (Nat.beq p.1 u && Nat.beq p.2 v) || pairMemB ps u v

def hasArc (extra : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  listMemB (baseN.getD u []) v || pairMemB extra u v

def checkPairs (arc : ℕ → ℕ → Bool) : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => arc a b && checkPairs arc (b :: rest)

def checkLasso (arc : ℕ → ℕ → Bool) (start : ℕ) (pref cyc : List ℕ) : Bool :=
  match cyc with
  | [] => false
  | c0 :: _ =>
    let seq := pref ++ cyc
    Nat.beq (seq.getD 0 0) start &&
    checkPairs arc seq &&
    arc (cyc.getD (cyc.length - 1) 0) c0

def disjointB (xs ys : List ℕ) : Bool :=
  match xs with
  | [] => true
  | x :: rest => !listMemB ys x && disjointB rest ys

def findBranch (bs : List (ℕ × ℕ)) (w : ℕ) : Option ℕ :=
  match bs with
  | [] => none
  | p :: rest => if Nat.beq p.1 w then some p.2 else findBranch rest w

def allBelow (n : ℕ) (f : ℕ → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => f k && allBelow k f

def checkNode
    (tbl : List (Sum (List ℕ × List ℕ × List ℕ × List ℕ) (ℕ × List (ℕ × ℕ)))) :
    ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _ => false
  | fuel + 1, idx, extra =>
    match tbl.getD idx (Sum.inl ([], [], [], [])) with
    | Sum.inl (p1, c1, p2, c2) =>
      checkLasso (hasArc extra) 10 p1 c1 &&
      checkLasso (hasArc extra) 12 p2 c2 &&
      disjointB (p1 ++ c1) (p2 ++ c2)
    | Sum.inr (v, bs) =>
      Nat.blt v 13 &&
      Nat.ble (baseN.getD v []).length 2 &&
      allBelow 13 (fun w =>
        Nat.beq w v ||
        listMemB (baseN.getD v []) w ||
        match findBranch bs w with
        | none => false
        | some child => checkNode tbl fuel child ((v, w) :: extra))

lemma listMemB_eq_true (xs : List ℕ) (x : ℕ) : listMemB xs x = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [listMemB]
  | cons y ys ih =>
    simp only [listMemB, Bool.or_eq_true, Nat.beq_eq, List.mem_cons, ih]
    constructor
    · intro h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
    · intro h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr h

lemma pairMemB_spec (xs : List (ℕ × ℕ)) (u v : ℕ) :
    pairMemB xs u v = true → (u, v) ∈ xs := by
  induction xs with
  | nil => simp [pairMemB]
  | cons p ps ih =>
    intro h
    simp only [pairMemB, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · rcases p with ⟨a, b⟩
      simp only at h1 h2
      subst h1
      subst h2
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

lemma allBelow_spec (n : ℕ) (f : ℕ → Bool) :
    allBelow n f = true → ∀ w, w < n → f w = true := by
  induction n with
  | zero => intro _ w hw; omega
  | succ k ih =>
    intro h w hw
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases hwk : w = k
    · subst hwk; exact h.1
    · exact ih h.2 w (by omega)

lemma disjointB_spec (xs ys : List ℕ) :
    disjointB xs ys = true → ∀ x ∈ xs, ∀ y ∈ ys, x ≠ y := by
  induction xs with
  | nil => intro _ x hx; cases hx
  | cons a rest ih =>
    intro h x hx y hy hxy
    simp only [disjointB, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · subst hxy
      have hmem : listMemB ys x = true := (listMemB_eq_true ys x).mpr hy
      rw [h.1] at hmem
      cases hmem
    · exact ih h.2 x hx' y hy hxy

lemma getD_mem (xs : List ℕ) (i : ℕ) (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.getD_cons_succ]
      exact List.mem_cons_of_mem _ (ih i' (by simp at hi; omega))

lemma getD_append_left (xs ys : List ℕ) (i : ℕ) (hi : i < xs.length) :
    (xs ++ ys).getD i 0 = xs.getD i 0 := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.cons_append, List.getD_cons_succ]
      exact ih i' (by simp at hi; omega)

lemma getD_append_right (xs ys : List ℕ) (i : ℕ) (hi : xs.length ≤ i) :
    (xs ++ ys).getD i 0 = ys.getD (i - xs.length) 0 := by
  induction xs generalizing i with
  | nil => simp
  | cons a rest ih =>
    cases i with
    | zero => simp at hi
    | succ i' =>
      simp only [List.cons_append, List.getD_cons_succ, List.length_cons, Nat.succ_sub_succ_eq_sub]
      exact ih i' (by simp at hi; omega)

lemma checkPairs_getD (arc : ℕ → ℕ → Bool) (seq : List ℕ) :
    checkPairs arc seq = true →
    ∀ k, k + 1 < seq.length → arc (seq.getD k 0) (seq.getD (k + 1) 0) = true := by
  induction seq with
  | nil => intro _ k hk; simp at hk
  | cons a rest ih =>
    cases rest with
    | nil => intro _ k hk; simp at hk
    | cons b tail =>
      intro h k hk
      simp only [checkPairs, Bool.and_eq_true] at h
      cases k with
      | zero => simpa using h.1
      | succ k' =>
        simp only [List.getD_cons_succ]
        exact ih h.2 k' (by simp only [List.length_cons] at hk ⊢; omega)

lemma mod_succ_of_lt (a L : ℕ) (hr : a % L + 1 < L) :
    (a + 1) % L = a % L + 1 := by
  have h1 : a = L * (a / L) + a % L := (Nat.div_add_mod a L).symm
  have h2 : a + 1 = (a % L + 1) + L * (a / L) := by omega
  rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

lemma mod_succ_of_eq (a L : ℕ) (hr : a % L + 1 = L) :
    (a + 1) % L = 0 := by
  have h1 : a = L * (a / L) + a % L := (Nat.div_add_mod a L).symm
  have h2 : a + 1 = L * (a / L + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  rw [h2, Nat.mul_mod_right]

lemma lasso_sound (arc : ℕ → ℕ → Bool) (start : ℕ) (pref cyc : List ℕ)
    (hc : checkLasso arc start pref cyc = true) :
    walk pref cyc 0 = start ∧
    (∀ i, arc (walk pref cyc i) (walk pref cyc (i + 1)) = true) ∧
    (∀ i, walk pref cyc i ∈ pref ++ cyc) := by
  cases cyc with
  | nil => simp [checkLasso] at hc
  | cons c0 crest =>
    simp only [checkLasso, Bool.and_eq_true, Nat.beq_eq] at hc
    rcases hc with ⟨⟨hstart, hpairs⟩, hwrap⟩
    have hclen : 0 < (c0 :: crest).length := by simp
    refine ⟨?_, ?_, ?_⟩
    · unfold walk
      split_ifs with h0
      · rw [← getD_append_left pref (c0 :: crest) 0 h0]
        exact hstart
      · have hplen : pref.length = 0 := by omega
        have hp : pref = [] := List.eq_nil_of_length_eq_zero hplen
        subst hp
        simpa using hstart
    · intro i
      by_cases h1 : i + 1 < pref.length
      · have h0 : i < pref.length := by omega
        simp only [walk, h0, h1, ↓reduceIte]
        rw [← getD_append_left pref (c0 :: crest) i h0,
            ← getD_append_left pref (c0 :: crest) (i + 1) h1]
        exact checkPairs_getD arc (pref ++ (c0 :: crest)) hpairs i (by simp; omega)
      · by_cases h2 : i < pref.length
        · have heq : i + 1 = pref.length := by omega
          simp only [walk, h2, h1, ↓reduceIte]
          have hsub : (i + 1 - pref.length) % (c0 :: crest).length = 0 := by
            rw [heq, Nat.sub_self, Nat.zero_mod]
          rw [hsub]
          have hl : pref.getD i 0 = (pref ++ (c0 :: crest)).getD i 0 :=
            (getD_append_left pref (c0 :: crest) i h2).symm
          have hr : (c0 :: crest).getD 0 0 = (pref ++ (c0 :: crest)).getD (i + 1) 0 := by
            rw [getD_append_right pref (c0 :: crest) (i + 1) (by omega), heq, Nat.sub_self]
          rw [hl, hr]
          exact checkPairs_getD arc (pref ++ (c0 :: crest)) hpairs i (by simp; omega)
        · simp only [walk, h2, h1, ↓reduceIte]
          have hle : pref.length ≤ i := by omega
          have hsub : i + 1 - pref.length = (i - pref.length) + 1 := by omega
          rw [hsub]
          have hrmod : (i - pref.length) % (c0 :: crest).length < (c0 :: crest).length :=
            Nat.mod_lt _ hclen
          by_cases hrlt : (i - pref.length) % (c0 :: crest).length + 1 < (c0 :: crest).length
          · rw [mod_succ_of_lt (i - pref.length) (c0 :: crest).length hrlt]
            set r := (i - pref.length) % (c0 :: crest).length
            have hl : (c0 :: crest).getD r 0 =
                (pref ++ (c0 :: crest)).getD (pref.length + r) 0 := by
              rw [getD_append_right pref (c0 :: crest) (pref.length + r) (by omega),
                  Nat.add_sub_cancel_left]
            have hr : (c0 :: crest).getD (r + 1) 0 =
                (pref ++ (c0 :: crest)).getD (pref.length + r + 1) 0 := by
              rw [getD_append_right pref (c0 :: crest) (pref.length + r + 1) (by omega)]
              have hsub2 : pref.length + r + 1 - pref.length = r + 1 := by omega
              rw [hsub2]
            rw [hl, hr]
            exact checkPairs_getD arc (pref ++ (c0 :: crest)) hpairs (pref.length + r) (by simp only [List.length_append]; omega)
          · have hreq : (i - pref.length) % (c0 :: crest).length + 1 = (c0 :: crest).length := by omega
            rw [mod_succ_of_eq (i - pref.length) (c0 :: crest).length hreq]
            have hrm : (i - pref.length) % (c0 :: crest).length = (c0 :: crest).length - 1 := by omega
            rw [hrm]
            simpa using hwrap
    · intro i
      unfold walk
      split_ifs with hi
      · exact List.mem_append_left _ (getD_mem pref i hi)
      · exact List.mem_append_right _ (getD_mem (c0 :: crest) _ (Nat.mod_lt _ hclen))

lemma getD_of_ge {α : Type} (xs : List α) (d : α) (i : ℕ) (hi : xs.length ≤ i) :
    xs.getD i d = d := by
  induction xs generalizing i with
  | nil => rfl
  | cons a rest ih =>
    cases i with
    | zero => simp at hi
    | succ i' =>
      simp only [List.getD_cons_succ]
      exact ih i' (by simp only [List.length_cons] at hi; omega)

lemma hasArc_sound (M : List (List ℕ)) (extra : List (ℕ × ℕ))
    (hM : ∀ v : ℕ, v < 13 →
      (∀ w ∈ baseN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card)
    (hextra : ∀ e ∈ extra, e.2 ∈ M.getD e.1 [])
    (u v : ℕ) (h : hasArc extra u v = true) : v ∈ M.getD u [] := by
  simp only [hasArc, Bool.or_eq_true] at h
  rcases h with hb | he
  · have hmem : v ∈ baseN.getD u [] := (listMemB_eq_true (baseN.getD u []) v).mp hb
    have hu : u < 13 := by
      by_contra hge
      have hnil : baseN.getD u [] = [] :=
        getD_of_ge baseN [] u (by simp [baseN]; omega)
      rw [hnil] at hmem
      cases hmem
    exact (hM u hu).1 v hmem
  · exact hextra (u, v) (pairMemB_spec extra u v he)

lemma exists_extra_arc (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 13 →
      (∀ w ∈ baseN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card)
    (v : ℕ) (hv : v < 13) (hlen2 : (baseN.getD v []).length ≤ 2) :
    ∃ w, w < 13 ∧ w ≠ v ∧ listMemB (baseN.getD v []) w = false ∧ w ∈ M.getD v [] := by
  by_contra hnone
  have hsub : (M.getD v []).toFinset ⊆ (baseN.getD v []).toFinset := by
    intro w hw
    have hwM : w ∈ M.getD v [] := List.mem_toFinset.mp hw
    have hbound := (hM v hv).2.1 w hwM
    have ht : listMemB (baseN.getD v []) w = true := by
      cases hlb : listMemB (baseN.getD v []) w
      · exact (hnone ⟨w, hbound.1, hbound.2, hlb, hwM⟩).elim
      · rfl
    exact List.mem_toFinset.mpr ((listMemB_eq_true (baseN.getD v []) w).mp ht)
  have hcard1 : 3 ≤ (M.getD v []).toFinset.card := (hM v hv).2.2
  have hcard2 : (M.getD v []).toFinset.card ≤ (baseN.getD v []).toFinset.card :=
    Finset.card_le_card hsub
  have hcard3 : (baseN.getD v []).toFinset.card ≤ (baseN.getD v []).length :=
    List.toFinset_card_le _
  omega

lemma checkNode_sound
    (tbl : List (Sum (List ℕ × List ℕ × List ℕ × List ℕ) (ℕ × List (ℕ × ℕ))))
    (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 13 →
      (∀ w ∈ baseN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card)
    (fuel : ℕ) :
    ∀ idx extra,
      (∀ e ∈ extra, e.2 ∈ M.getD e.1 []) →
      checkNode tbl fuel idx extra = true →
      ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 12 ∧
        (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  induction fuel with
  | zero =>
    intro idx extra _ h
    simp [checkNode] at h
  | succ f ih =>
    intro idx extra hextra h
    unfold checkNode at h
    cases hget : tbl.getD idx (Sum.inl ([], [], [], [])) with
    | inl leaf =>
      rcases leaf with ⟨p1, c1, p2, c2⟩
      rw [hget] at h
      simp only [Bool.and_eq_true] at h
      rcases h with ⟨⟨h1, h2⟩, hdisj⟩
      have hs1 := lasso_sound (hasArc extra) 10 p1 c1 h1
      have hs2 := lasso_sound (hasArc extra) 12 p2 c2 h2
      refine ⟨walk p1 c1, walk p2 c2, hs1.1, hs2.1, ?_, ?_⟩
      · intro i
        exact ⟨hasArc_sound M extra hM hextra _ _ (hs1.2.1 i),
               hasArc_sound M extra hM hextra _ _ (hs2.2.1 i)⟩
      · intro i j
        exact disjointB_spec (p1 ++ c1) (p2 ++ c2) hdisj _ (hs1.2.2 i) _ (hs2.2.2 j)
    | inr node =>
      rcases node with ⟨v, bs⟩
      rw [hget] at h
      simp only [Bool.and_eq_true] at h
      rcases h with ⟨⟨hvlt, hlen2⟩, hall⟩
      have hv : v < 13 := Nat.le_of_ble_eq_true hvlt
      have hl : (baseN.getD v []).length ≤ 2 := Nat.le_of_ble_eq_true hlen2
      obtain ⟨w, hwlt, hwne, hwnot, hwM⟩ := exists_extra_arc M hM v hv hl
      have hwspec := allBelow_spec 13 _ hall w hwlt
      have hbeq : Nat.beq w v = false := by
        cases hb : Nat.beq w v
        · rfl
        · exact (hwne (Nat.beq_eq.mp hb)).elim
      rw [hbeq, hwnot] at hwspec
      simp only [Bool.false_or] at hwspec
      cases hfb : findBranch bs w with
      | none =>
        rw [hfb] at hwspec
        cases hwspec
      | some child =>
        rw [hfb] at hwspec
        apply ih child ((v, w) :: extra) _ hwspec
        intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact hwM
        · exact hextra e he'

def cert : List (Sum (List ℕ × List ℕ × List ℕ × List ℕ) (ℕ × List (ℕ × ℕ))) :=
  [
  Sum.inr (4, [(0, 207), (1, 169), (2, 160), (3, 124), (6, 53), (7, 45), (8, 37), (9, 27), (11, 9), (12, 1)]),
  Sum.inr (6, [(1, 8), (2, 216), (3, 7), (4, 214), (5, 6), (7, 5), (8, 4), (9, 210), (10, 3), (11, 2)]),
  Sum.inl ([10, 5], [6, 11], [], [12, 0, 7, 1, 2, 3, 4]),
  Sum.inl ([], [10, 5, 6], [], [12, 0, 7, 1, 2, 3, 4]),
  Sum.inl ([10], [5, 6, 8, 1, 3], [], [12, 0, 7, 2, 9, 4]),
  Sum.inl ([10], [5, 6, 7, 1, 3], [], [12, 0, 8, 2, 9, 4]),
  Sum.inl ([10], [5, 6], [], [12, 0, 7, 1, 2, 3, 4]),
  Sum.inl ([10], [5, 6, 3], [], [12, 0, 7, 1, 2, 9, 4]),
  Sum.inl ([10], [5, 6, 1, 3], [], [12, 0, 7, 2, 9, 4]),
  Sum.inr (6, [(1, 26), (2, 216), (3, 25), (4, 214), (5, 24), (7, 23), (8, 22), (9, 210), (10, 21), (11, 10)]),
  Sum.inr (5, [(0, 20), (1, 19), (2, 18), (3, 17), (4, 16), (7, 15), (8, 14), (9, 13), (10, 12), (12, 11)]),
  Sum.inl ([], [10, 6, 0, 7, 2, 9, 4], [], [12, 1, 3, 5]),
  Sum.inl ([], [10, 5], [12], [0, 7, 1, 2, 3, 4, 11]),
  Sum.inl ([10], [6, 11], [12, 0, 7, 1, 2], [3, 4, 5, 9]),
  Sum.inl ([10], [5, 8, 1, 3], [12], [0, 7, 2, 9, 4, 11]),
  Sum.inl ([10], [5, 7, 1, 3], [12], [0, 8, 2, 9, 4, 11]),
  Sum.inl ([10], [6, 11], [12, 0, 7, 1, 2, 3], [4, 5]),
  Sum.inl ([10], [5, 3], [12], [0, 7, 1, 2, 9, 4, 11]),
  Sum.inl ([10], [6, 11], [12, 0, 7, 1], [2, 3, 4, 5]),
  Sum.inl ([10], [5, 1, 3], [12], [0, 7, 2, 9, 4, 11]),
  Sum.inl ([10], [6, 11], [12], [0, 7, 1, 2, 3, 4, 5]),
  Sum.inl ([], [10, 5, 6], [12], [0, 7, 1, 2, 3, 4, 11]),
  Sum.inl ([10], [5, 6, 8, 1, 3], [12], [0, 7, 2, 9, 4, 11]),
  Sum.inl ([10], [5, 6, 7, 1, 3], [12], [0, 8, 2, 9, 4, 11]),
  Sum.inl ([10], [5, 6], [12], [0, 7, 1, 2, 3, 4, 11]),
  Sum.inl ([10], [5, 6, 3], [12], [0, 7, 1, 2, 9, 4, 11]),
  Sum.inl ([10], [5, 6, 1, 3], [12], [0, 7, 2, 9, 4, 11]),
  Sum.inr (6, [(1, 36), (2, 35), (3, 34), (4, 214), (5, 33), (7, 32), (8, 31), (9, 30), (10, 29), (11, 28)]),
  Sum.inl ([10, 5], [6, 11], [12, 0, 7, 1, 2], [3, 4, 9]),
  Sum.inl ([], [10, 5, 6], [12, 0, 7, 1, 2], [3, 4, 9]),
  Sum.inl ([10, 6], [9, 4], [12], [0, 7, 1, 2, 3, 5, 11]),
  Sum.inl ([10], [5, 6, 8, 1, 3], [12, 0, 7, 2], [9, 4]),
  Sum.inl ([10], [5, 6, 7, 1, 3], [12, 0, 8, 2], [9, 4]),
  Sum.inl ([10], [5, 6], [12, 0, 7, 1, 2], [3, 4, 9]),
  Sum.inl ([10], [5, 6, 3], [12, 0, 7, 1, 2], [9, 4]),
  Sum.inl ([10, 6, 2], [9, 4], [12], [0, 7, 1, 3, 5, 11]),
  Sum.inl ([10], [5, 6, 1, 3], [12, 0, 7, 2], [9, 4]),
  Sum.inr (6, [(1, 44), (2, 216), (3, 43), (4, 214), (5, 42), (7, 41), (8, 40), (9, 210), (10, 39), (11, 38)]),
  Sum.inl ([10, 5], [6, 11], [12, 0, 7], [1, 2, 3, 4, 8]),
  Sum.inl ([], [10, 5, 6], [12, 0, 7], [1, 2, 3, 4, 8]),
  Sum.inl ([10, 6], [8, 2, 9, 4], [12], [0, 7, 1, 3, 5, 11]),
  Sum.inl ([10], [5, 6, 7, 1, 3], [12, 0], [8, 2, 9, 4]),
  Sum.inl ([10], [5, 6], [12, 0, 7], [1, 2, 3, 4, 8]),
  Sum.inl ([10], [5, 6, 3], [12, 0, 7], [1, 2, 9, 4, 8]),
  Sum.inl ([10], [5, 6, 1, 3], [12, 0, 7], [2, 9, 4, 8]),
  Sum.inr (6, [(1, 52), (2, 216), (3, 51), (4, 214), (5, 50), (7, 49), (8, 48), (9, 210), (10, 47), (11, 46)]),
  Sum.inl ([10, 5], [6, 11], [12, 0], [7, 1, 2, 3, 4]),
  Sum.inl ([], [10, 5, 6], [12, 0], [7, 1, 2, 3, 4]),
  Sum.inl ([10], [5, 6, 8, 1, 3], [12, 0], [7, 2, 9, 4]),
  Sum.inl ([10, 6], [7, 2, 9, 4], [12], [0, 8, 1, 3, 5, 11]),
  Sum.inl ([10], [5, 6], [12, 0], [7, 1, 2, 3, 4]),
  Sum.inl ([10], [5, 6, 3], [12, 0], [7, 1, 2, 9, 4]),
  Sum.inl ([10], [5, 6, 1, 3], [12, 0], [7, 2, 9, 4]),
  Sum.inr (9, [(0, 123), (1, 98), (2, 97), (5, 96), (6, 65), (7, 64), (8, 63), (10, 62), (11, 61), (12, 54)]),
  Sum.inr (6, [(1, 177), (2, 106), (3, 129), (4, 60), (5, 59), (7, 58), (8, 57), (9, 101), (10, 56), (11, 55)]),
  Sum.inl ([10, 5], [6, 11], [], [12, 0, 7, 1, 2, 9]),
  Sum.inl ([], [10, 5, 6], [], [12, 0, 7, 1, 2, 9]),
  Sum.inl ([10], [5, 6, 8, 1, 3], [], [12, 0, 7, 2, 9]),
  Sum.inl ([10], [5, 6, 7, 1, 3], [], [12, 0, 8, 2, 9]),
  Sum.inl ([10], [5, 6], [], [12, 0, 7, 1, 2, 9]),
  Sum.inl ([10], [5, 6, 4], [], [12, 0, 7, 1, 2, 9]),
  Sum.inl ([10, 5], [11, 0, 7, 2, 9], [], [12, 1, 3, 4, 6]),
  Sum.inl ([], [10, 5, 11, 0, 7, 2, 9], [], [12, 1, 3, 4, 6]),
  Sum.inl ([10, 5, 11, 0, 7], [2, 9, 8], [], [12, 1, 3, 4, 6]),
  Sum.inl ([10, 5, 11, 0], [7, 2, 9], [], [12, 1, 3, 4, 6]),
  Sum.inr (11, [(1, 95), (2, 84), (3, 83), (4, 82), (5, 81), (7, 80), (8, 79), (9, 68), (10, 67), (12, 66)]),
  Sum.inl ([10], [6, 0, 7, 2, 9], [], [12, 1, 3, 4, 5, 11]),
  Sum.inl ([], [10, 5, 11], [12], [0, 7, 1, 2, 3, 4, 6]),
  Sum.inr (2, [(0, 78), (1, 77), (4, 76), (5, 75), (6, 74), (7, 73), (8, 72), (10, 71), (11, 70), (12, 69)]),
  Sum.inl ([10], [5, 11, 9, 3], [], [12, 0, 7, 1, 2]),
  Sum.inl ([10, 5], [11, 0, 7, 2], [], [12, 1, 3, 4, 6]),
  Sum.inl ([], [10, 5, 11, 0, 7, 2], [], [12, 1, 3, 4, 6]),
  Sum.inl ([10, 5, 11, 0, 7], [2, 8], [], [12, 1, 3, 4, 6]),
  Sum.inl ([10, 5, 11, 0], [7, 2], [], [12, 1, 3, 4, 6]),
  Sum.inl ([10], [5, 11, 9, 3], [12], [0, 7, 1, 2, 6]),
  Sum.inl ([10], [5, 11, 0, 7, 2], [], [12, 1, 3, 4, 6]),
  Sum.inl ([10], [5, 11, 9, 3], [12], [0, 7, 1, 2, 4, 6]),
  Sum.inl ([10], [5, 11, 9, 3], [12, 0, 7], [1, 2]),
  Sum.inl ([10, 5, 11], [0, 7, 2], [], [12, 1, 3, 4, 6]),
  Sum.inl ([10], [5, 11, 8, 1, 3], [12], [0, 7, 2, 9, 4, 6]),
  Sum.inl ([10], [5, 11, 7, 1, 3], [12], [0, 8, 2, 9, 4, 6]),
  Sum.inl ([10], [5, 11], [12], [0, 7, 1, 2, 3, 4, 6]),
  Sum.inl ([10], [5, 11, 4], [12], [0, 7, 1, 2, 9, 6]),
  Sum.inl ([10], [5, 11, 3], [12], [0, 7, 1, 2, 9, 4, 6]),
  Sum.inr (8, [(0, 94), (3, 93), (4, 92), (5, 91), (6, 90), (7, 89), (9, 88), (10, 87), (11, 86), (12, 85)]),
  Sum.inl ([10], [5, 11, 2, 3], [], [12, 0, 7, 8]),
  Sum.inl ([10, 5], [11, 0, 7, 8], [], [12, 1, 2, 3, 4, 6]),
  Sum.inl ([], [10, 5, 11, 0, 7, 8], [], [12, 1, 2, 3, 4, 6]),
  Sum.inl ([10], [5, 11, 2, 3], [12], [0, 7, 8, 9, 4, 6]),
  Sum.inl ([10, 5, 11, 0], [7, 8], [], [12, 1, 2, 3, 4, 6]),
  Sum.inl ([10], [5, 11, 2, 3], [12], [0, 7, 8, 6]),
  Sum.inl ([10], [5, 11, 0, 7, 8], [], [12, 1, 2, 3, 4, 6]),
  Sum.inl ([10], [5, 11, 0, 7, 8, 4], [], [12, 1, 2, 9, 6]),
  Sum.inl ([10], [5, 11, 0, 7, 8, 3], [], [12, 1, 2, 9, 4, 6]),
  Sum.inl ([10, 5, 11], [0, 7, 8], [], [12, 1, 2, 3, 4, 6]),
  Sum.inl ([10], [5, 11, 1, 3], [12], [0, 7, 2, 9, 4, 6]),
  Sum.inl ([10], [5, 11, 0, 7, 2, 9], [], [12, 1, 3, 4, 6]),
  Sum.inl ([10, 5, 11, 0, 7], [2, 9], [], [12, 1, 3, 4, 6]),
  Sum.inr (6, [(1, 107), (2, 106), (3, 137), (4, 105), (5, 104), (7, 103), (8, 102), (9, 101), (10, 100), (11, 99)]),
  Sum.inl ([10, 5], [6, 11], [12, 0, 7], [1, 2, 9]),
  Sum.inl ([], [10, 5, 6], [12, 0, 7], [1, 2, 9]),
  Sum.inl ([10], [6, 9, 4], [12], [0, 7, 1, 2, 3, 5, 11]),
  Sum.inl ([10], [6, 8, 2, 9, 4], [12], [0, 7, 1, 3, 5, 11]),
  Sum.inl ([10], [6, 7, 2, 9, 4], [12], [0, 8, 1, 3, 5, 11]),
  Sum.inl ([10], [5, 6], [12, 0, 7], [1, 2, 9]),
  Sum.inl ([10], [5, 6, 4], [12, 0, 7], [1, 2, 9]),
  Sum.inl ([10], [6, 2, 9, 4], [12], [0, 7, 1, 3, 5, 11]),
  Sum.inr (8, [(0, 122), (3, 204), (4, 203), (5, 121), (6, 120), (7, 119), (9, 110), (10, 109), (11, 108), (12, 186)]),
  Sum.inl ([10, 5, 6], [0, 7, 8, 11], [12], [1, 2, 9]),
  Sum.inl ([], [10, 5, 6, 0, 7, 8], [12], [1, 2, 9]),
  Sum.inr (2, [(0, 118), (1, 198), (4, 117), (5, 116), (6, 115), (7, 114), (8, 113), (10, 112), (11, 111), (12, 190)]),
  Sum.inl ([10], [5, 6, 1, 3], [12], [0, 7, 2, 11]),
  Sum.inl ([], [10, 5, 11, 0, 7, 2], [12], [1, 3, 4, 6]),
  Sum.inl ([10], [5, 6, 1, 3], [12, 0, 7], [2, 8]),
  Sum.inl ([10], [5, 6, 0, 8, 9, 3], [12], [1, 2, 7]),
  Sum.inl ([10], [5, 11, 0, 7, 8, 9, 3], [12], [1, 2, 6]),
  Sum.inl ([10], [5, 11, 0, 7, 2], [12], [1, 3, 4, 6]),
  Sum.inl ([10], [5, 11, 0, 7, 8, 9, 3], [12], [1, 2, 4, 6]),
  Sum.inl ([10], [5, 6, 1, 3], [12], [0, 7, 2]),
  Sum.inl ([10, 5, 6, 0], [7, 8], [12], [1, 2, 9]),
  Sum.inl ([10, 5], [6, 0, 7, 8], [12], [1, 2, 9]),
  Sum.inl ([10], [5, 6, 0, 7, 8], [12], [1, 2, 9]),
  Sum.inl ([10, 5, 6], [0, 7, 8], [12], [1, 2, 9]),
  Sum.inl ([10, 5, 11], [0, 7, 2, 9], [], [12, 1, 3, 4, 6]),
  Sum.inr (6, [(1, 139), (2, 216), (3, 128), (4, 214), (5, 127), (7, 173), (8, 172), (9, 210), (10, 126), (11, 125)]),
  Sum.inl ([10, 5], [6, 11], [12, 0, 7, 1, 2], [3, 4]),
  Sum.inl ([], [10, 5, 6], [12, 0, 7, 1, 2], [3, 4]),
  Sum.inl ([10], [5, 6], [12, 0, 7, 1, 2], [3, 4]),
  Sum.inr (9, [(0, 138), (1, 137), (2, 136), (5, 135), (6, 134), (7, 133), (8, 132), (10, 131), (11, 130), (12, 129)]),
  Sum.inl ([10], [5, 6, 3], [], [12, 0, 7, 1, 2, 9]),
  Sum.inl ([10, 5, 6], [0, 7, 2, 9, 11], [12, 1], [3, 4]),
  Sum.inl ([], [10, 5, 6, 0, 7, 2, 9], [12, 1], [3, 4]),
  Sum.inl ([10, 5, 6, 0, 7], [2, 9, 8], [12, 1], [3, 4]),
  Sum.inl ([10, 5, 6, 0], [7, 2, 9], [12, 1], [3, 4]),
  Sum.inl ([10, 5], [6, 0, 7, 2, 9], [12, 1], [3, 4]),
  Sum.inl ([10], [5, 6, 0, 7, 2, 9], [12, 1], [3, 4]),
  Sum.inl ([10, 5, 6, 0, 7], [2, 9], [12, 1], [3, 4]),
  Sum.inl ([10], [5, 6, 3], [12, 0, 7], [1, 2, 9]),
  Sum.inl ([10, 5, 6], [0, 7, 2, 9], [12, 1], [3, 4]),
  Sum.inr (1, [(0, 149), (4, 148), (5, 147), (6, 146), (7, 145), (8, 144), (9, 143), (10, 142), (11, 141), (12, 140)]),
  Sum.inl ([10], [5, 6, 0, 7, 2, 3], [], [12, 1]),
  Sum.inl ([10, 5], [6, 1, 11], [12, 0, 7, 2], [3, 4]),
  Sum.inl ([], [10, 5, 6, 1], [12, 0, 7, 2], [3, 4]),
  Sum.inl ([], [10, 6, 1, 9, 4], [12], [0, 7, 2, 3, 5, 11]),
  Sum.inl ([10], [5, 6, 0, 7, 2, 3], [12], [1, 8]),
  Sum.inl ([10], [5, 6, 0, 8, 2, 3], [12], [1, 7]),
  Sum.inl ([10, 5], [6, 1], [12, 0, 7, 2], [3, 4]),
  Sum.inl ([10], [5, 6, 1], [12, 0, 7, 2], [3, 4]),
  Sum.inl ([], [10, 6, 1, 4], [12], [0, 7, 2, 3, 5, 11]),
  Sum.inr (11, [(1, 159), (2, 158), (3, 157), (4, 156), (5, 155), (7, 154), (8, 153), (9, 152), (10, 151), (12, 150)]),
  Sum.inl ([], [10, 6, 0, 7, 2, 9, 4], [], [12, 1, 3, 5, 11]),
  Sum.inl ([], [10, 5, 11], [12], [0, 7, 1]),
  Sum.inl ([10], [5, 11, 9, 3], [12], [0, 7, 1]),
  Sum.inl ([10], [5, 11, 8, 2, 3], [12], [0, 7, 1]),
  Sum.inl ([10], [5, 11, 7, 2, 3], [12], [0, 8, 1]),
  Sum.inl ([10], [5, 11], [12], [0, 7, 1]),
  Sum.inl ([10], [5, 11, 4], [12], [0, 7, 1]),
  Sum.inl ([10], [5, 11, 3], [12], [0, 7, 1]),
  Sum.inl ([10], [5, 11, 2, 3], [12], [0, 7, 1]),
  Sum.inl ([], [10, 6, 0, 7, 2, 9, 4], [12], [1, 3, 5, 11]),
  Sum.inr (6, [(1, 168), (2, 167), (3, 166), (4, 214), (5, 165), (7, 164), (8, 163), (9, 210), (10, 162), (11, 161)]),
  Sum.inl ([10, 5], [6, 11], [12, 0, 7, 1], [2, 3, 4]),
  Sum.inl ([], [10, 5, 6], [12, 0, 7, 1], [2, 3, 4]),
  Sum.inl ([10], [5, 6, 8, 1, 3], [12, 0, 7], [2, 9, 4]),
  Sum.inl ([10], [5, 6, 7, 1, 3], [12, 0, 8], [2, 9, 4]),
  Sum.inl ([10], [5, 6], [12, 0, 7, 1], [2, 3, 4]),
  Sum.inl ([10], [5, 6, 3], [12, 0, 7, 1], [2, 9, 4]),
  Sum.inl ([10, 6], [2, 9, 4], [12], [0, 7, 1, 3, 5, 11]),
  Sum.inl ([10], [5, 6, 1, 3], [12, 0, 7], [2, 9, 4]),
  Sum.inr (6, [(1, 176), (2, 216), (3, 175), (4, 214), (5, 174), (7, 173), (8, 172), (9, 210), (10, 171), (11, 170)]),
  Sum.inl ([10, 5], [6, 11], [12, 0, 7], [1, 2, 3, 4]),
  Sum.inl ([], [10, 5, 6], [12, 0, 7], [1, 2, 3, 4]),
  Sum.inl ([], [10, 6, 8, 2, 9, 4], [12], [0, 7, 1, 3, 5, 11]),
  Sum.inl ([], [10, 6, 7, 2, 9, 4], [12], [0, 8, 1, 3, 5, 11]),
  Sum.inl ([10], [5, 6], [12, 0, 7], [1, 2, 3, 4]),
  Sum.inl ([10], [5, 6, 3], [12, 0, 7], [1, 2, 9, 4]),
  Sum.inr (9, [(0, 206), (1, 185), (2, 184), (5, 183), (6, 182), (7, 181), (8, 180), (10, 179), (11, 178), (12, 177)]),
  Sum.inl ([10], [5, 6, 1, 3], [], [12, 0, 7, 2, 9]),
  Sum.inl ([10, 5, 6], [0, 7, 2, 9, 11], [12], [1, 3, 4]),
  Sum.inl ([], [10, 5, 6, 0, 7, 2, 9], [12], [1, 3, 4]),
  Sum.inl ([10, 5, 6, 0, 7], [2, 9, 8], [12], [1, 3, 4]),
  Sum.inl ([10, 5, 6, 0], [7, 2, 9], [12], [1, 3, 4]),
  Sum.inl ([10, 5], [6, 0, 7, 2, 9], [12], [1, 3, 4]),
  Sum.inl ([10], [5, 6, 0, 7, 2, 9], [12], [1, 3, 4]),
  Sum.inl ([10, 5, 6, 0, 7], [2, 9], [12], [1, 3, 4]),
  Sum.inr (8, [(0, 205), (3, 204), (4, 203), (5, 202), (6, 201), (7, 200), (9, 189), (10, 188), (11, 187), (12, 186)]),
  Sum.inl ([10], [5, 6, 1, 2, 3], [], [12, 0, 7, 8]),
  Sum.inl ([10, 5, 6], [0, 7, 8, 11], [12], [1, 2, 3, 4]),
  Sum.inl ([], [10, 5, 6, 0, 7, 8], [12], [1, 2, 3, 4]),
  Sum.inr (2, [(0, 199), (1, 198), (4, 197), (5, 196), (6, 195), (7, 194), (8, 193), (10, 192), (11, 191), (12, 190)]),
  Sum.inl ([10], [5, 6, 0, 7, 8, 9, 3], [], [12, 1, 2]),
  Sum.inl ([10, 5, 6], [0, 7, 2, 11], [12], [1, 3, 4]),
  Sum.inl ([], [10, 5, 6, 0, 7, 2], [12], [1, 3, 4]),
  Sum.inl ([10, 5, 6, 0, 7], [2, 8], [12], [1, 3, 4]),
  Sum.inl ([10, 5, 6, 0], [7, 2], [12], [1, 3, 4]),
  Sum.inl ([10, 5], [6, 0, 7, 2], [12], [1, 3, 4]),
  Sum.inl ([10], [5, 6, 0, 7, 2], [12], [1, 3, 4]),
  Sum.inl ([10], [5, 6, 0, 7, 8, 9, 3], [12], [1, 2, 4]),
  Sum.inl ([10], [5, 6, 0, 7, 8, 9, 3], [12], [1, 2]),
  Sum.inl ([10, 5, 6], [0, 7, 2], [12], [1, 3, 4]),
  Sum.inl ([10, 5, 6, 0], [7, 8], [12], [1, 2, 3, 4]),
  Sum.inl ([10, 5], [6, 0, 7, 8], [12], [1, 2, 3, 4]),
  Sum.inl ([10], [5, 6, 0, 7, 8], [12], [1, 2, 3, 4]),
  Sum.inl ([10], [5, 6, 0, 7, 8, 4], [12], [1, 2, 9]),
  Sum.inl ([10], [5, 6, 0, 7, 8, 3], [12], [1, 2, 9]),
  Sum.inl ([10, 5, 6], [0, 7, 8], [12], [1, 2, 3, 4]),
  Sum.inl ([10, 5, 6], [0, 7, 2, 9], [12], [1, 3, 4]),
  Sum.inr (6, [(1, 217), (2, 216), (3, 215), (4, 214), (5, 213), (7, 212), (8, 211), (9, 210), (10, 209), (11, 208)]),
  Sum.inl ([10, 5], [6, 11], [12], [0, 7, 1, 2, 3, 4]),
  Sum.inl ([], [10, 5, 6], [12], [0, 7, 1, 2, 3, 4]),
  Sum.inl ([], [10, 6, 9, 4], [12], [0, 7, 1, 2, 3, 5, 11]),
  Sum.inl ([10], [5, 6, 8, 1, 3], [12], [0, 7, 2, 9, 4]),
  Sum.inl ([10], [5, 6, 7, 1, 3], [12], [0, 8, 2, 9, 4]),
  Sum.inl ([10], [5, 6], [12], [0, 7, 1, 2, 3, 4]),
  Sum.inl ([], [10, 6, 4], [12], [0, 7, 1, 2, 3, 5, 11]),
  Sum.inl ([10], [5, 6, 3], [12], [0, 7, 1, 2, 9, 4]),
  Sum.inl ([], [10, 6, 2, 9, 4], [12], [0, 7, 1, 3, 5, 11]),
  Sum.inl ([10], [5, 6, 1, 3], [12], [0, 7, 2, 9, 4])
  ]

lemma cert_ok : checkNode cert 6 0 [] = true := by
  rfl

end PEqualNP.Outside.L_lib_29180

theorem PEqualNP.Outside.L_lib_29180 : (let N : List (List ℕ) := [[7, 8], [2, 3], [3, 9], [4, 5], [5, 10], [6, 11], [0, 12], [1, 2, 8], [1, 2], [3, 4], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29180.checkNode_sound
    PEqualNP.Outside.L_lib_29180.cert M hM 6 0 [] (by intro e he; cases he)
    PEqualNP.Outside.L_lib_29180.cert_ok
