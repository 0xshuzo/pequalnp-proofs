import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28514_aux

private def RingList (k m : ℕ) : List (List ℕ) :=
  (List.range (k * m)).map (fun v =>
    ((v / m) * m + (v % m + 1) % m) ::
      ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
       (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))

private def ClsRaw (N : List (List ℕ)) (s t : ℕ) : List (List (ℕ × Bool)) :=
  [[(s, true)], [(t, false)]] ++
  (List.range N.length).map (fun w => (w, false) :: (N.getD w []).map (fun y => (y, true))) ++
  (List.range N.length).map (fun w => (w, true) :: (N.getD w []).map (fun y => (y, false)))

private theorem ClsRaw_map_toFinset (N : List (List ℕ)) (s t : ℕ) :
    (ClsRaw N s t).map List.toFinset =
    ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
    (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
    (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool))) := by
  simp only [ClsRaw, List.map_append, List.map_cons, List.map_nil, List.map_map,
    List.toFinset_cons, List.toFinset_nil]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro w _
    ext ⟨a, b⟩
    simp only [Function.comp_apply, List.mem_toFinset, List.mem_cons, List.mem_map,
      Finset.mem_insert, Finset.mem_image]
  · apply List.map_congr_left
    intro w _
    ext ⟨a, b⟩
    simp only [Function.comp_apply, List.mem_toFinset, List.mem_cons, List.mem_map,
      Finset.mem_insert, Finset.mem_image]

private inductive CTree where
  | empty : CTree
  | leaf : List (ℕ × Bool) → CTree
  | node : CTree → CTree → CTree

private def CTree.get : ℕ → CTree → ℕ → Option (List (ℕ × Bool))
  | 0, CTree.leaf c, _ => some c
  | d + 1, CTree.node l r, idx =>
      if idx % 2 = 0 then CTree.get d l (idx / 2) else CTree.get d r (idx / 2)
  | _, _, _ => none

private def CTree.set : ℕ → CTree → ℕ → List (ℕ × Bool) → CTree
  | 0, _, _, c => CTree.leaf c
  | d + 1, CTree.node l r, idx, c =>
      if idx % 2 = 0 then CTree.node (CTree.set d l (idx / 2) c) r
      else CTree.node l (CTree.set d r (idx / 2) c)
  | d + 1, _, idx, c =>
      if idx % 2 = 0 then CTree.node (CTree.set d CTree.empty (idx / 2) c) CTree.empty
      else CTree.node CTree.empty (CTree.set d CTree.empty (idx / 2) c)

private theorem CTree.get_empty (d idx : ℕ) : CTree.get d CTree.empty idx = none := by
  cases d <;> rfl

private theorem CTree.get_set_eq (d : ℕ) (t : CTree) (idx : ℕ) (c : List (ℕ × Bool)) :
    CTree.get d (CTree.set d t idx c) idx = some c := by
  induction d generalizing t idx with
  | zero => rfl
  | succ d ih =>
    cases t with
    | node l r =>
      unfold CTree.set
      by_cases h : idx % 2 = 0
      · simp only [h, ↓reduceIte, CTree.get, ih]
      · simp only [h, ↓reduceIte, CTree.get, ih]
    | empty =>
      unfold CTree.set
      by_cases h : idx % 2 = 0
      · simp only [h, ↓reduceIte, CTree.get, ih]
      · simp only [h, ↓reduceIte, CTree.get, ih]
    | leaf _ =>
      unfold CTree.set
      by_cases h : idx % 2 = 0
      · simp only [h, ↓reduceIte, CTree.get, ih]
      · simp only [h, ↓reduceIte, CTree.get, ih]

private theorem mod_pow_succ (a d : ℕ) : a % 2 ^ (d + 1) = a % 2 + 2 * (a / 2 % 2 ^ d) := by
  have h1 := Nat.div_add_mod a (2 ^ (d + 1))
  have h2 := Nat.div_add_mod (a / 2) (2 ^ d)
  have h3 := Nat.div_add_mod a 2
  have h4 : a / 2 / 2 ^ d = a / 2 ^ (d + 1) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
  have h5 : 2 ^ (d + 1) = 2 * 2 ^ d := Nat.pow_succ'
  have h6 : 2 ^ (d + 1) * (a / 2 ^ (d + 1)) = 2 * (2 ^ d * (a / 2 / 2 ^ d)) := by
    rw [h4, h5, Nat.mul_assoc]
  omega

private theorem CTree.get_set_ne (d : ℕ) (t : CTree) (idx j : ℕ) (c : List (ℕ × Bool))
    (hmod : idx % 2 ^ d ≠ j % 2 ^ d) :
    CTree.get d (CTree.set d t idx c) j = CTree.get d t j := by
  induction d generalizing t idx j with
  | zero =>
    simp only [Nat.pow_zero, Nat.mod_one] at hmod
    exact absurd rfl hmod
  | succ d ih =>
    have hsplit : ∀ a b : ℕ, a % 2 ^ (d + 1) ≠ b % 2 ^ (d + 1) → a % 2 = b % 2 → a / 2 % 2 ^ d ≠ b / 2 % 2 ^ d := by
      intro a b hne heq hdiv
      have ha := mod_pow_succ a d
      have hb := mod_pow_succ b d
      omega
    cases t with
    | node l r =>
      unfold CTree.set
      by_cases hi : idx % 2 = 0 <;> by_cases hj : j % 2 = 0
      · simp only [hi, hj, ↓reduceIte, CTree.get]
        exact ih l (idx / 2) (j / 2) (hsplit idx j hmod (by omega))
      · simp only [hi, hj, ↓reduceIte, CTree.get]
      · simp only [hi, hj, ↓reduceIte, CTree.get]
      · simp only [hi, hj, ↓reduceIte, CTree.get]
        exact ih r (idx / 2) (j / 2) (hsplit idx j hmod (by omega))
    | empty =>
      unfold CTree.set
      by_cases hi : idx % 2 = 0 <;> by_cases hj : j % 2 = 0
      · simp only [hi, hj, ↓reduceIte, CTree.get, ih CTree.empty _ _ (hsplit idx j hmod (by omega)), CTree.get_empty]
      · simp only [hi, hj, ↓reduceIte, CTree.get, CTree.get_empty]
      · simp only [hi, hj, ↓reduceIte, CTree.get, CTree.get_empty]
      · simp only [hi, hj, ↓reduceIte, CTree.get, ih CTree.empty _ _ (hsplit idx j hmod (by omega)), CTree.get_empty]
    | leaf _ =>
      unfold CTree.set
      by_cases hi : idx % 2 = 0 <;> by_cases hj : j % 2 = 0
      · simp only [hi, hj, ↓reduceIte, CTree.get, ih CTree.empty _ _ (hsplit idx j hmod (by omega)), CTree.get_empty]
      · simp only [hi, hj, ↓reduceIte, CTree.get, CTree.get_empty]
      · simp only [hi, hj, ↓reduceIte, CTree.get, CTree.get_empty]
      · simp only [hi, hj, ↓reduceIte, CTree.get, ih CTree.empty _ _ (hsplit idx j hmod (by omega)), CTree.get_empty]

private def CTreeValid (d : ℕ) (R : Finset (ℕ × Bool) → Prop) (t : CTree) : Prop :=
  ∀ idx c, CTree.get d t idx = some c → R c.toFinset

private theorem CTreeValid_empty (d : ℕ) (R : Finset (ℕ × Bool) → Prop) :
    CTreeValid d R CTree.empty := by
  intro idx c h
  rw [CTree.get_empty] at h
  cases h

private theorem CTreeValid_set (d : ℕ) (R : Finset (ℕ × Bool) → Prop) (t : CTree)
    (ht : CTreeValid d R t) (idx : ℕ) (c : List (ℕ × Bool)) (hc : R c.toFinset) :
    CTreeValid d R (CTree.set d t idx c) := by
  intro j c' hj
  by_cases h : idx % 2 ^ d = j % 2 ^ d
  · have heq : CTree.get d (CTree.set d t idx c) j = CTree.get d (CTree.set d t idx c) idx := by
      have hmod_get : ∀ d t a b, a % 2 ^ d = b % 2 ^ d → CTree.get d t a = CTree.get d t b := by
        intro d'
        induction d' with
        | zero => intro t' a b _; cases t' <;> rfl
        | succ d' ih =>
          intro t' a b hab
          have ha := mod_pow_succ a d'
          have hb := mod_pow_succ b d'
          have h2 : a % 2 = b % 2 := by omega
          have hd : a / 2 % 2 ^ d' = b / 2 % 2 ^ d' := by omega
          cases t' with
          | node l r =>
            unfold CTree.get
            by_cases ha0 : a % 2 = 0
            · have hb0 : b % 2 = 0 := by omega
              simp only [ha0, hb0, ↓reduceIte]
              exact ih l _ _ hd
            · have hb0 : ¬ b % 2 = 0 := by omega
              simp only [ha0, hb0, ↓reduceIte]
              exact ih r _ _ hd
          | empty => rfl
          | leaf _ => rfl
      exact hmod_get d _ j idx h.symm
    rw [heq, CTree.get_set_eq] at hj
    cases hj
    exact hc
  · rw [CTree.get_set_ne d t idx j c h] at hj
    exact ht j c' hj

private def loadInit (d : ℕ) : List (List (ℕ × Bool)) → ℕ → CTree → CTree
  | [], _, t => t
  | c :: cs, idx, t => loadInit d cs (idx + 1) (CTree.set d t idx c)

private theorem loadInit_valid (d : ℕ) (R : Finset (ℕ × Bool) → Prop)
    (cs : List (List (ℕ × Bool))) (idx : ℕ) (t : CTree)
    (ht : CTreeValid d R t) (hcs : ∀ c ∈ cs, R c.toFinset) :
    CTreeValid d R (loadInit d cs idx t) := by
  induction cs generalizing idx t with
  | nil => exact ht
  | cons c rest ih =>
    apply ih (idx + 1) (CTree.set d t idx c)
    · exact CTreeValid_set d R t ht idx c (hcs c (by simp))
    · intro c' hc'; exact hcs c' (by simp [hc'])

private structure ResStep where
  i1 : ℕ
  i2 : ℕ
  x  : ℕ
  res : List (ℕ × Bool)

private def isNonTaut (cl : List (ℕ × Bool)) : Bool :=
  cl.all (fun p => if p.2 then !cl.contains (p.1, false) else true)

private def checkRes (c1 c2 res : List (ℕ × Bool)) (x w : ℕ) : Bool :=
  c1.contains (x, true) &&
  c2.contains (x, false) &&
  (res.length ≤ w) &&
  isNonTaut res &&
  c1.all (fun p => p == (x, true) || res.contains p) &&
  c2.all (fun p => p == (x, false) || res.contains p) &&
  res.all (fun p => (p != (x, true) && c1.contains p) || (p != (x, false) && c2.contains p))

private theorem checkRes_sound (R : Finset (ℕ × Bool) → Prop) (w : ℕ)
    (hRes : ∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
      R (C1.erase (x, true) ∪ C2.erase (x, false)))
    (c1 c2 res : List (ℕ × Bool)) (x : ℕ)
    (h1 : R c1.toFinset) (h2 : R c2.toFinset)
    (hchk : checkRes c1 c2 res x w = true) :
    R res.toFinset := by
  simp only [checkRes, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hmem1, hmem2⟩, hlen⟩, hnt⟩, hsub1⟩, hsub2⟩, hsubr⟩
  have heq : res.toFinset = c1.toFinset.erase (x, true) ∪ c2.toFinset.erase (x, false) := by
    ext p
    simp only [List.mem_toFinset, Finset.mem_union, Finset.mem_erase]
    constructor
    · intro hp
      have h := List.all_eq_true.mp hsubr p hp
      simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
      exact h
    · rintro (⟨hne, hp⟩ | ⟨hne, hp⟩)
      · have h := List.all_eq_true.mp hsub1 p hp
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        rcases h with rfl | hres
        · exact absurd rfl hne
        · exact hres
      · have h := List.all_eq_true.mp hsub2 p hp
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        rcases h with rfl | hres
        · exact absurd rfl hne
        · exact hres
  rw [heq]
  apply hRes c1.toFinset c2.toFinset x h1 h2
  · exact List.mem_toFinset.mpr hmem1
  · exact List.mem_toFinset.mpr hmem2
  · rw [← heq]
    rintro ⟨y, hyt, hyf⟩
    rw [List.mem_toFinset] at hyt hyf
    have h := List.all_eq_true.mp hnt (y, true) hyt
    simp only [↓reduceIte, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact h hyf
  · rw [← heq]
    exact le_trans (List.toFinset_card_le res) hlen

private def runSteps (d w : ℕ) : CTree → ℕ → List ResStep → Bool
  | _, _, [] => false
  | t, _, [st] =>
      match CTree.get d t st.i1, CTree.get d t st.i2 with
      | some c1, some c2 => checkRes c1 c2 st.res st.x w && st.res.isEmpty
      | _, _ => false
  | t, nextId, st :: rest =>
      match CTree.get d t st.i1, CTree.get d t st.i2 with
      | some c1, some c2 =>
          if checkRes c1 c2 st.res st.x w then
            runSteps d w (CTree.set d t nextId st.res) (nextId + 1) rest
          else false
      | _, _ => false

private theorem runSteps_sound (d w : ℕ) (R : Finset (ℕ × Bool) → Prop)
    (hRes : ∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
      R (C1.erase (x, true) ∪ C2.erase (x, false)))
    (steps : List ResStep) (t : CTree) (nextId : ℕ)
    (ht : CTreeValid d R t)
    (hrun : runSteps d w t nextId steps = true) :
    R ∅ := by
  induction steps generalizing t nextId with
  | nil => cases hrun
  | cons st rest ih =>
    cases rest with
    | nil =>
      unfold runSteps at hrun
      cases hg1 : CTree.get d t st.i1 with
      | none => rw [hg1] at hrun; cases hrun
      | some c1 =>
        cases hg2 : CTree.get d t st.i2 with
        | none => rw [hg1, hg2] at hrun; cases hrun
        | some c2 =>
          rw [hg1, hg2] at hrun
          simp only [Bool.and_eq_true] at hrun
          have hR := checkRes_sound R w hRes c1 c2 st.res st.x (ht _ _ hg1) (ht _ _ hg2) hrun.1
          have hemp : st.res = [] := List.isEmpty_iff.mp hrun.2
          rw [hemp] at hR
          simpa using hR
    | cons st2 rest2 =>
      unfold runSteps at hrun
      cases hg1 : CTree.get d t st.i1 with
      | none => rw [hg1] at hrun; cases hrun
      | some c1 =>
        cases hg2 : CTree.get d t st.i2 with
        | none => rw [hg1, hg2] at hrun; cases hrun
        | some c2 =>
          rw [hg1, hg2] at hrun
          dsimp only at hrun
          split at hrun
          · rename_i hchk
            have hR := checkRes_sound R w hRes c1 c2 st.res st.x (ht _ _ hg1) (ht _ _ hg2) hchk
            exact ih (CTree.set d t nextId st.res) (nextId + 1) (CTreeValid_set d R t ht nextId st.res hR) hrun
          · cases hrun

private def certSteps : List ResStep := [
  ⟨0, 2, 0, [(1, true), (12, true)]⟩,
  ⟨146, 14, 12, [(1, true), (13, true), (24, true)]⟩,
  ⟨7, 1, 6, [(5, false)]⟩,
  ⟨6, 148, 5, [(4, false), (16, true)]⟩,
  ⟨5, 149, 4, [(3, false), (16, true)]⟩,
  ⟨150, 89, 16, [(3, false), (15, true)]⟩,
  ⟨4, 151, 3, [(2, false), (14, true), (15, true)]⟩,
  ⟨152, 16, 14, [(2, false), (15, true), (26, true)]⟩,
  ⟨17, 5, 3, [(4, true), (15, false), (16, true)]⟩,
  ⟨154, 149, 4, [(15, false), (16, true)]⟩,
  ⟨19, 148, 5, [(17, false), (18, true)]⟩,
  ⟨20, 32, 30, [(18, false), (19, true), (31, true), (42, true)]⟩,
  ⟨157, 44, 42, [(18, false), (19, true), (31, true), (43, true), (54, true)]⟩,
  ⟨36, 48, 46, [(34, false), (35, true), (47, true), (58, true)]⟩,
  ⟨159, 60, 58, [(34, false), (35, true), (47, true), (59, true), (70, true)]⟩,
  ⟨151, 88, 15, [(3, false), (14, true), (26, false)]⟩,
  ⟨4, 161, 3, [(2, false), (14, true), (26, false)]⟩,
  ⟨27, 162, 26, [(2, false), (13, true), (14, true), (25, false)]⟩,
  ⟨75, 87, 1, [(2, false), (13, true), (14, false)]⟩,
  ⟨163, 164, 14, [(2, false), (13, true), (25, false)]⟩,
  ⟨3, 165, 2, [(1, false), (13, true), (25, false)]⟩,
  ⟨146, 166, 1, [(12, true), (13, true), (25, false)]⟩,
  ⟨167, 86, 13, [(12, true), (24, false), (25, false)]⟩,
  ⟨26, 168, 25, [(12, true), (24, false), (36, true)]⟩,
  ⟨0, 85, 0, [(11, true)]⟩,
  ⟨170, 97, 11, [(12, false), (23, true)]⟩,
  ⟨169, 171, 12, [(23, true), (24, false), (36, true)]⟩,
  ⟨37, 172, 24, [(23, true), (35, false), (36, true)]⟩,
  ⟨173, 121, 36, [(23, true), (35, false), (47, true)]⟩,
  ⟨160, 174, 35, [(23, true), (34, false), (47, true), (59, true), (70, true)]⟩,
  ⟨49, 37, 35, [(23, true), (24, true), (36, true), (47, false)]⟩,
  ⟨176, 172, 24, [(23, true), (36, true), (47, false)]⟩,
  ⟨50, 62, 60, [(48, false), (49, true), (61, true)]⟩,
  ⟨38, 178, 48, [(36, false), (37, true), (49, true), (61, true)]⟩,
  ⟨18, 30, 28, [(16, false), (17, true), (29, true), (40, true)]⟩,
  ⟨55, 43, 41, [(29, true), (42, true), (53, false), (54, true)]⟩,
  ⟨21, 9, 7, [(8, true), (19, false), (20, true)]⟩,
  ⟨170, 84, 11, [(10, true), (22, false)]⟩,
  ⟨183, 83, 10, [(9, true), (22, false)]⟩,
  ⟨23, 184, 22, [(9, true), (21, false)]⟩,
  ⟨185, 82, 9, [(8, true), (20, false), (21, false)]⟩,
  ⟨22, 186, 21, [(8, true), (20, false), (32, true)]⟩,
  ⟨187, 105, 32, [(8, true), (19, false), (20, false), (31, true)]⟩,
  ⟨182, 188, 20, [(8, true), (19, false), (31, true)]⟩,
  ⟨189, 81, 8, [(7, true), (19, false), (31, true)]⟩,
  ⟨80, 1, 6, [(7, false), (18, false)]⟩,
  ⟨190, 191, 7, [(18, false), (19, false), (31, true)]⟩,
  ⟨20, 192, 19, [(18, false), (30, true), (31, true)]⟩,
  ⟨193, 104, 31, [(18, false), (30, true), (42, false)]⟩,
  ⟨156, 194, 18, [(17, false), (30, true), (42, false)]⟩,
  ⟨195, 103, 30, [(17, false), (29, true), (42, false)]⟩,
  ⟨181, 196, 42, [(17, false), (29, true), (53, false), (54, true)]⟩,
  ⟨56, 68, 66, [(54, false), (55, true), (67, true)]⟩,
  ⟨22, 185, 21, [(9, true), (20, false), (32, true)]⟩,
  ⟨199, 34, 32, [(9, true), (20, false), (33, true), (44, true)]⟩,
  ⟨35, 185, 21, [(9, true), (33, false), (34, true)]⟩,
  ⟨174, 96, 23, [(22, true), (34, false), (35, false), (47, true)]⟩,
  ⟨36, 202, 35, [(22, true), (34, false), (46, true), (47, true)]⟩,
  ⟨203, 120, 47, [(22, true), (34, false), (46, true), (58, false)]⟩,
  ⟨204, 184, 22, [(9, true), (34, false), (46, true), (58, false)]⟩,
  ⟨201, 205, 34, [(9, true), (33, false), (46, true), (58, false)]⟩,
  ⟨206, 119, 46, [(9, true), (33, false), (45, true), (58, false)]⟩,
  ⟨59, 207, 58, [(9, true), (33, false), (45, true), (57, false)]⟩,
  ⟨58, 208, 57, [(9, true), (33, false), (45, true), (56, false), (68, true)]⟩,
  ⟨209, 118, 45, [(9, true), (33, false), (44, true), (56, false), (68, true)]⟩,
  ⟨200, 210, 33, [(9, true), (20, false), (44, true), (56, false), (68, true)]⟩,
  ⟨211, 82, 9, [(8, true), (20, false), (44, true), (56, false), (68, true)]⟩,
  ⟨212, 81, 8, [(7, true), (20, false), (44, true), (56, false), (68, true)]⟩,
  ⟨21, 213, 20, [(7, true), (19, false), (44, true), (56, false), (68, true)]⟩,
  ⟨182, 187, 20, [(8, true), (19, false), (32, true)]⟩,
  ⟨215, 81, 8, [(7, true), (19, false), (32, true)]⟩,
  ⟨105, 117, 31, [(19, false), (32, false), (43, true), (44, false)]⟩,
  ⟨216, 217, 32, [(7, true), (19, false), (43, true), (44, false)]⟩,
  ⟨214, 218, 44, [(7, true), (19, false), (43, true), (56, false), (68, true)]⟩,
  ⟨57, 219, 56, [(7, true), (19, false), (43, true), (55, false), (68, true)]⟩,
  ⟨220, 141, 68, [(7, true), (19, false), (43, true), (55, false), (67, true)]⟩,
  ⟨198, 221, 55, [(7, true), (19, false), (43, true), (54, false), (67, true)]⟩,
  ⟨222, 191, 7, [(18, false), (19, false), (43, true), (54, false), (67, true)]⟩,
  ⟨69, 57, 55, [(43, true), (56, true), (67, false), (68, true)]⟩,
  ⟨224, 219, 56, [(7, true), (19, false), (43, true), (67, false), (68, true)]⟩,
  ⟨159, 174, 35, [(23, true), (34, false), (47, true), (58, true)]⟩,
  ⟨39, 27, 25, [(13, true), (26, true), (37, false), (38, true)]⟩,
  ⟨162, 164, 14, [(2, false), (13, true), (26, false)]⟩,
  ⟨3, 228, 2, [(1, false), (13, true), (26, false)]⟩,
  ⟨227, 229, 26, [(1, false), (13, true), (37, false), (38, true)]⟩,
  ⟨43, 196, 42, [(17, false), (29, true), (41, false)]⟩,
  ⟨42, 231, 41, [(17, false), (29, true), (40, false), (52, true)]⟩,
  ⟨232, 102, 29, [(17, false), (28, true), (40, false), (52, true)]⟩,
  ⟨18, 233, 17, [(16, false), (28, true), (40, false), (52, true)]⟩,
  ⟨150, 234, 16, [(3, false), (28, true), (40, false), (52, true)]⟩,
  ⟨151, 101, 15, [(3, false), (27, true), (28, false)]⟩,
  ⟨235, 236, 28, [(3, false), (27, true), (40, false), (52, true)]⟩,
  ⟨41, 237, 40, [(3, false), (27, true), (39, false), (52, true)]⟩,
  ⟨238, 125, 52, [(3, false), (27, true), (39, false), (51, true)]⟩,
  ⟨239, 124, 51, [(3, false), (27, true), (39, false), (50, true), (62, false)]⟩,
  ⟨40, 240, 39, [(3, false), (27, true), (38, false), (50, true), (62, false)]⟩,
  ⟨100, 161, 26, [(3, false), (14, true), (27, false), (38, false)]⟩,
  ⟨241, 242, 27, [(3, false), (14, true), (38, false), (50, true), (62, false)]⟩,
  ⟨4, 243, 3, [(2, false), (14, true), (38, false), (50, true), (62, false)]⟩,
  ⟨3, 244, 2, [(1, false), (14, true), (38, false), (50, true), (62, false)]⟩,
  ⟨245, 87, 14, [(1, false), (13, true), (38, false), (50, true), (62, false)]⟩,
  ⟨230, 246, 38, [(1, false), (13, true), (37, false), (50, true), (62, false)]⟩,
  ⟨247, 123, 50, [(1, false), (13, true), (37, false), (49, true), (62, false)]⟩,
  ⟨63, 248, 62, [(1, false), (13, true), (37, false), (49, true), (61, false)]⟩,
  ⟨134, 122, 60, [(48, true), (49, false), (61, false)]⟩,
  ⟨249, 250, 49, [(1, false), (13, true), (37, false), (48, true), (61, false)]⟩,
  ⟨38, 251, 37, [(1, false), (13, true), (36, false), (48, true), (61, false)]⟩,
  ⟨146, 252, 1, [(12, true), (13, true), (36, false), (48, true), (61, false)]⟩,
  ⟨15, 3, 1, [(2, true), (13, false), (14, true)]⟩,
  ⟨254, 244, 2, [(13, false), (14, true), (38, false), (50, true), (62, false)]⟩,
  ⟨155, 234, 16, [(15, false), (28, true), (40, false), (52, true)]⟩,
  ⟨256, 101, 28, [(15, false), (27, true), (40, false), (52, true)]⟩,
  ⟨41, 257, 40, [(15, false), (27, true), (39, false), (52, true)]⟩,
  ⟨258, 125, 52, [(15, false), (27, true), (39, false), (51, true)]⟩,
  ⟨16, 259, 15, [(14, false), (26, true), (27, true), (39, false), (51, true)]⟩,
  ⟨260, 100, 27, [(14, false), (26, true), (38, false), (39, false), (51, true)]⟩,
  ⟨40, 261, 39, [(14, false), (26, true), (38, false), (50, true), (51, true)]⟩,
  ⟨262, 124, 51, [(14, false), (26, true), (38, false), (50, true), (62, false)]⟩,
  ⟨255, 263, 14, [(13, false), (26, true), (38, false), (50, true), (62, false)]⟩,
  ⟨264, 99, 26, [(13, false), (25, true), (38, false), (50, true), (62, false)]⟩,
  ⟨39, 265, 38, [(13, false), (25, true), (37, false), (50, true), (62, false)]⟩,
  ⟨266, 123, 50, [(13, false), (25, true), (37, false), (49, true), (62, false)]⟩,
  ⟨63, 267, 62, [(13, false), (25, true), (37, false), (49, true), (61, false)]⟩,
  ⟨268, 250, 49, [(13, false), (25, true), (37, false), (48, true), (61, false)]⟩,
  ⟨38, 269, 37, [(13, false), (25, true), (36, false), (48, true), (61, false)]⟩,
  ⟨98, 86, 24, [(12, true), (13, false), (25, false), (36, false)]⟩,
  ⟨270, 271, 25, [(12, true), (13, false), (36, false), (48, true), (61, false)]⟩,
  ⟨253, 272, 13, [(12, true), (36, false), (48, true), (61, false)]⟩,
  ⟨62, 273, 61, [(12, true), (36, false), (48, true), (60, false)]⟩,
  ⟨274, 171, 12, [(23, true), (36, false), (48, true), (60, false)]⟩,
  ⟨177, 275, 36, [(23, true), (47, false), (48, true), (60, false)]⟩,
  ⟨276, 133, 48, [(23, true), (47, false), (59, true), (60, false)]⟩,
  ⟨73, 277, 60, [(23, true), (47, false), (59, true), (71, false)]⟩,
  ⟨72, 278, 71, [(23, true), (47, false), (59, true), (70, false)]⟩,
  ⟨279, 132, 59, [(23, true), (47, false), (58, true), (70, false)]⟩,
  ⟨226, 280, 47, [(23, true), (34, false), (58, true), (70, false)]⟩,
  ⟨281, 96, 23, [(22, true), (34, false), (58, true), (70, false)]⟩,
  ⟨282, 184, 22, [(9, true), (34, false), (58, true), (70, false)]⟩,
  ⟨201, 283, 34, [(9, true), (33, false), (58, true), (70, false)]⟩,
  ⟨119, 131, 45, [(33, false), (46, false), (57, true), (58, false)]⟩,
  ⟨206, 285, 46, [(9, true), (33, false), (57, true), (58, false)]⟩,
  ⟨284, 286, 58, [(9, true), (33, false), (57, true), (70, false)]⟩,
  ⟨71, 287, 70, [(9, true), (33, false), (57, true), (69, false)]⟩,
  ⟨70, 288, 69, [(9, true), (33, false), (57, true), (68, false)]⟩,
  ⟨130, 118, 56, [(44, true), (45, false), (57, false), (68, false)]⟩,
  ⟨208, 290, 45, [(9, true), (33, false), (44, true), (57, false), (68, false)]⟩,
  ⟨289, 291, 57, [(9, true), (33, false), (44, true), (68, false)]⟩,
  ⟨200, 292, 33, [(9, true), (20, false), (44, true), (68, false)]⟩,
  ⟨293, 82, 9, [(8, true), (20, false), (44, true), (68, false)]⟩,
  ⟨294, 81, 8, [(7, true), (20, false), (44, true), (68, false)]⟩,
  ⟨21, 295, 20, [(7, true), (19, false), (44, true), (68, false)]⟩,
  ⟨296, 218, 44, [(7, true), (19, false), (43, true), (68, false)]⟩,
  ⟨225, 297, 68, [(7, true), (19, false), (43, true), (67, false)]⟩,
  ⟨298, 191, 7, [(18, false), (19, false), (43, true), (67, false)]⟩,
  ⟨223, 299, 67, [(18, false), (19, false), (43, true), (54, false)]⟩,
  ⟨20, 300, 19, [(18, false), (30, true), (43, true), (54, false)]⟩,
  ⟨116, 104, 42, [(30, true), (31, false), (43, false), (54, false)]⟩,
  ⟨193, 302, 31, [(18, false), (30, true), (43, false), (54, false)]⟩,
  ⟨301, 303, 43, [(18, false), (30, true), (54, false)]⟩,
  ⟨156, 304, 18, [(17, false), (30, true), (54, false)]⟩,
  ⟨305, 103, 30, [(17, false), (29, true), (54, false)]⟩,
  ⟨197, 306, 54, [(17, false), (29, true), (53, false)]⟩,
  ⟨180, 307, 17, [(16, false), (29, true), (40, true), (53, false)]⟩,
  ⟨31, 156, 17, [(18, true), (29, false), (30, true)]⟩,
  ⟨309, 304, 18, [(29, false), (30, true), (54, false)]⟩,
  ⟨83, 95, 9, [(10, false), (21, true), (22, false)]⟩,
  ⟨183, 311, 10, [(21, true), (22, false)]⟩,
  ⟨204, 312, 22, [(21, true), (34, false), (46, true), (58, false)]⟩,
  ⟨35, 313, 34, [(21, true), (33, false), (46, true), (58, false)]⟩,
  ⟨314, 119, 46, [(21, true), (33, false), (45, true), (58, false)]⟩,
  ⟨59, 315, 58, [(21, true), (33, false), (45, true), (57, false)]⟩,
  ⟨34, 316, 33, [(21, true), (32, false), (44, true), (45, true), (57, false)]⟩,
  ⟨317, 94, 21, [(20, true), (32, false), (44, true), (45, true), (57, false)]⟩,
  ⟨318, 118, 45, [(20, true), (32, false), (44, true), (56, false), (57, false)]⟩,
  ⟨58, 319, 57, [(20, true), (32, false), (44, true), (56, false), (68, true)]⟩,
  ⟨81, 93, 7, [(8, false), (19, true), (20, false)]⟩,
  ⟨212, 321, 8, [(19, true), (20, false), (44, true), (56, false), (68, true)]⟩,
  ⟨320, 322, 20, [(19, true), (32, false), (44, true), (56, false), (68, true)]⟩,
  ⟨33, 323, 32, [(19, true), (31, false), (44, true), (56, false), (68, true)]⟩,
  ⟨324, 117, 44, [(19, true), (31, false), (43, true), (56, false), (68, true)]⟩,
  ⟨57, 325, 56, [(19, true), (31, false), (43, true), (55, false), (68, true)]⟩,
  ⟨326, 141, 68, [(19, true), (31, false), (43, true), (55, false), (67, true)]⟩,
  ⟨198, 327, 55, [(19, true), (31, false), (43, true), (54, false), (67, true)]⟩,
  ⟨224, 325, 56, [(19, true), (31, false), (43, true), (67, false), (68, true)]⟩,
  ⟨282, 312, 22, [(21, true), (34, false), (58, true), (70, false)]⟩,
  ⟨35, 330, 34, [(21, true), (33, false), (58, true), (70, false)]⟩,
  ⟨314, 285, 46, [(21, true), (33, false), (57, true), (58, false)]⟩,
  ⟨331, 332, 58, [(21, true), (33, false), (57, true), (70, false)]⟩,
  ⟨71, 333, 70, [(21, true), (33, false), (57, true), (69, false)]⟩,
  ⟨70, 334, 69, [(21, true), (33, false), (57, true), (68, false)]⟩,
  ⟨316, 290, 45, [(21, true), (33, false), (44, true), (57, false), (68, false)]⟩,
  ⟨335, 336, 57, [(21, true), (33, false), (44, true), (68, false)]⟩,
  ⟨34, 337, 33, [(21, true), (32, false), (44, true), (68, false)]⟩,
  ⟨338, 94, 21, [(20, true), (32, false), (44, true), (68, false)]⟩,
  ⟨33, 339, 32, [(19, true), (20, true), (31, false), (44, true), (68, false)]⟩,
  ⟨294, 321, 8, [(19, true), (20, false), (44, true), (68, false)]⟩,
  ⟨340, 341, 20, [(19, true), (31, false), (44, true), (68, false)]⟩,
  ⟨342, 117, 44, [(19, true), (31, false), (43, true), (68, false)]⟩,
  ⟨329, 343, 68, [(19, true), (31, false), (43, true), (67, false)]⟩,
  ⟨328, 344, 67, [(19, true), (31, false), (43, true), (54, false)]⟩,
  ⟨32, 345, 31, [(19, true), (30, false), (42, true), (43, true), (54, false)]⟩,
  ⟨92, 191, 18, [(7, false), (19, false), (30, false)]⟩,
  ⟨222, 347, 7, [(19, false), (30, false), (43, true), (54, false), (67, true)]⟩,
  ⟨298, 347, 7, [(19, false), (30, false), (43, true), (67, false)]⟩,
  ⟨348, 349, 67, [(19, false), (30, false), (43, true), (54, false)]⟩,
  ⟨346, 350, 19, [(30, false), (42, true), (43, true), (54, false)]⟩,
  ⟨351, 116, 43, [(30, false), (42, true), (54, false)]⟩,
  ⟨310, 352, 30, [(29, false), (42, true), (54, false)]⟩,
  ⟨353, 115, 42, [(29, false), (41, true), (54, false)]⟩,
  ⟨55, 354, 54, [(29, false), (41, true), (53, false)]⟩,
  ⟨355, 114, 41, [(29, false), (40, true), (52, false), (53, false)]⟩,
  ⟨308, 356, 29, [(16, false), (40, true), (52, false), (53, false)]⟩,
  ⟨54, 357, 53, [(16, false), (40, true), (52, false), (64, true)]⟩,
  ⟨150, 358, 16, [(3, false), (40, true), (52, false), (64, true)]⟩,
  ⟨53, 359, 52, [(3, false), (39, true), (40, true), (51, false), (64, true)]⟩,
  ⟨42, 54, 52, [(40, false), (41, true), (53, true), (64, true)]⟩,
  ⟨231, 102, 29, [(17, false), (28, true), (40, false), (41, false)]⟩,
  ⟨361, 362, 41, [(17, false), (28, true), (40, false), (53, true), (64, true)]⟩,
  ⟨307, 102, 29, [(17, false), (28, true), (40, false), (53, false)]⟩,
  ⟨363, 364, 53, [(17, false), (28, true), (40, false), (64, true)]⟩,
  ⟨18, 365, 17, [(16, false), (28, true), (40, false), (64, true)]⟩,
  ⟨150, 366, 16, [(3, false), (28, true), (40, false), (64, true)]⟩,
  ⟨236, 113, 27, [(3, false), (28, false), (39, true), (40, false)]⟩,
  ⟨367, 368, 28, [(3, false), (39, true), (40, false), (64, true)]⟩,
  ⟨360, 369, 40, [(3, false), (39, true), (51, false), (64, true)]⟩,
  ⟨370, 137, 64, [(3, false), (39, true), (51, false), (63, true)]⟩,
  ⟨371, 136, 63, [(3, false), (39, true), (51, false), (62, true)]⟩,
  ⟨52, 372, 51, [(3, false), (39, true), (50, false), (62, true)]⟩,
  ⟨367, 236, 28, [(3, false), (27, true), (40, false), (64, true)]⟩,
  ⟨41, 374, 40, [(3, false), (27, true), (39, false), (64, true)]⟩,
  ⟨125, 137, 51, [(39, false), (52, false), (63, true), (64, false)]⟩,
  ⟨238, 376, 52, [(3, false), (27, true), (39, false), (63, true), (64, false)]⟩,
  ⟨375, 377, 64, [(3, false), (27, true), (39, false), (63, true)]⟩,
  ⟨378, 136, 63, [(3, false), (27, true), (39, false), (62, true)]⟩,
  ⟨112, 242, 38, [(3, false), (14, true), (27, false), (39, false), (50, false)]⟩,
  ⟨379, 380, 27, [(3, false), (14, true), (39, false), (50, false), (62, true)]⟩,
  ⟨373, 381, 39, [(3, false), (14, true), (50, false), (62, true)]⟩,
  ⟨4, 382, 3, [(2, false), (14, true), (50, false), (62, true)]⟩,
  ⟨3, 383, 2, [(1, false), (14, true), (50, false), (62, true)]⟩,
  ⟨155, 358, 16, [(15, false), (40, true), (52, false), (64, true)]⟩,
  ⟨53, 385, 52, [(15, false), (39, true), (40, true), (51, false), (64, true)]⟩,
  ⟨155, 366, 16, [(15, false), (28, true), (40, false), (64, true)]⟩,
  ⟨101, 113, 27, [(15, false), (28, false), (39, true), (40, false)]⟩,
  ⟨387, 388, 28, [(15, false), (39, true), (40, false), (64, true)]⟩,
  ⟨386, 389, 40, [(15, false), (39, true), (51, false), (64, true)]⟩,
  ⟨390, 137, 64, [(15, false), (39, true), (51, false), (63, true)]⟩,
  ⟨391, 136, 63, [(15, false), (39, true), (51, false), (62, true)]⟩,
  ⟨52, 392, 51, [(15, false), (39, true), (50, false), (62, true)]⟩,
  ⟨387, 101, 28, [(15, false), (27, true), (40, false), (64, true)]⟩,
  ⟨41, 394, 40, [(15, false), (27, true), (39, false), (64, true)]⟩,
  ⟨258, 376, 52, [(15, false), (27, true), (39, false), (63, true), (64, false)]⟩,
  ⟨395, 396, 64, [(15, false), (27, true), (39, false), (63, true)]⟩,
  ⟨397, 136, 63, [(15, false), (27, true), (39, false), (62, true)]⟩,
  ⟨112, 100, 38, [(26, true), (27, false), (39, false), (50, false)]⟩,
  ⟨398, 399, 27, [(15, false), (26, true), (39, false), (50, false), (62, true)]⟩,
  ⟨393, 400, 39, [(15, false), (26, true), (50, false), (62, true)]⟩,
  ⟨16, 401, 15, [(14, false), (26, true), (50, false), (62, true)]⟩,
  ⟨384, 402, 14, [(1, false), (26, true), (50, false), (62, true)]⟩,
  ⟨29, 155, 15, [(16, true), (27, false), (28, true)]⟩,
  ⟨18, 307, 17, [(16, false), (28, true), (29, true), (53, false)]⟩,
  ⟨114, 102, 40, [(28, true), (29, false), (41, false), (52, false)]⟩,
  ⟨355, 406, 41, [(28, true), (29, false), (52, false), (53, false)]⟩,
  ⟨405, 407, 29, [(16, false), (28, true), (52, false), (53, false)]⟩,
  ⟨54, 408, 53, [(16, false), (28, true), (52, false), (64, true)]⟩,
  ⟨404, 409, 16, [(27, false), (28, true), (52, false), (64, true)]⟩,
  ⟨54, 355, 53, [(29, false), (41, true), (52, false), (64, true)]⟩,
  ⟨411, 114, 41, [(29, false), (40, true), (52, false), (64, true)]⟩,
  ⟨30, 412, 29, [(28, false), (40, true), (52, false), (64, true)]⟩,
  ⟨413, 113, 40, [(27, false), (28, false), (39, true), (52, false), (64, true)]⟩,
  ⟨410, 414, 28, [(27, false), (39, true), (52, false), (64, true)]⟩,
  ⟨53, 415, 52, [(27, false), (39, true), (51, false), (64, true)]⟩,
  ⟨416, 137, 64, [(27, false), (39, true), (51, false), (63, true)]⟩,
  ⟨417, 136, 63, [(27, false), (39, true), (51, false), (62, true)]⟩,
  ⟨52, 418, 51, [(27, false), (39, true), (50, false), (62, true)]⟩,
  ⟨419, 112, 39, [(27, false), (38, true), (50, false), (62, true)]⟩,
  ⟨28, 420, 27, [(26, false), (38, true), (50, false), (62, true)]⟩,
  ⟨403, 421, 26, [(1, false), (38, true), (50, false), (62, true)]⟩,
  ⟨51, 422, 50, [(1, false), (37, true), (38, true), (49, false), (62, true)]⟩,
  ⟨40, 52, 50, [(38, false), (39, true), (51, true), (62, true)]⟩,
  ⟨424, 239, 39, [(3, false), (27, true), (38, false), (51, true), (62, true)]⟩,
  ⟨53, 41, 39, [(27, true), (40, true), (51, false), (52, true)]⟩,
  ⟨426, 359, 52, [(3, false), (27, true), (40, true), (51, false), (64, true)]⟩,
  ⟨427, 374, 40, [(3, false), (27, true), (51, false), (64, true)]⟩,
  ⟨428, 137, 64, [(3, false), (27, true), (51, false), (63, true)]⟩,
  ⟨429, 136, 63, [(3, false), (27, true), (51, false), (62, true)]⟩,
  ⟨425, 430, 51, [(3, false), (27, true), (38, false), (62, true)]⟩,
  ⟨431, 242, 27, [(3, false), (14, true), (38, false), (62, true)]⟩,
  ⟨4, 432, 3, [(2, false), (14, true), (38, false), (62, true)]⟩,
  ⟨3, 433, 2, [(1, false), (14, true), (38, false), (62, true)]⟩,
  ⟨424, 259, 39, [(15, false), (27, true), (38, false), (51, true), (62, true)]⟩,
  ⟨426, 385, 52, [(15, false), (27, true), (40, true), (51, false), (64, true)]⟩,
  ⟨436, 394, 40, [(15, false), (27, true), (51, false), (64, true)]⟩,
  ⟨437, 137, 64, [(15, false), (27, true), (51, false), (63, true)]⟩,
  ⟨438, 136, 63, [(15, false), (27, true), (51, false), (62, true)]⟩,
  ⟨435, 439, 51, [(15, false), (27, true), (38, false), (62, true)]⟩,
  ⟨440, 100, 27, [(15, false), (26, true), (38, false), (62, true)]⟩,
  ⟨16, 441, 15, [(14, false), (26, true), (38, false), (62, true)]⟩,
  ⟨87, 99, 13, [(1, false), (14, false), (25, true), (26, false)]⟩,
  ⟨443, 111, 25, [(1, false), (14, false), (26, false), (37, true), (38, false)]⟩,
  ⟨442, 444, 26, [(1, false), (14, false), (37, true), (38, false), (62, true)]⟩,
  ⟨434, 445, 14, [(1, false), (37, true), (38, false), (62, true)]⟩,
  ⟨423, 446, 38, [(1, false), (37, true), (49, false), (62, true)]⟩,
  ⟨447, 135, 62, [(1, false), (37, true), (49, false), (61, true)]⟩,
  ⟨146, 448, 1, [(12, true), (37, true), (49, false), (61, true)]⟩,
  ⟨179, 449, 49, [(12, true), (36, false), (37, true), (61, true)]⟩,
  ⟨136, 124, 62, [(50, true), (51, false), (63, false)]⟩,
  ⟨239, 451, 51, [(3, false), (27, true), (39, false), (50, true), (63, false)]⟩,
  ⟨378, 452, 63, [(3, false), (27, true), (39, false), (50, true)]⟩,
  ⟨40, 453, 39, [(3, false), (27, true), (38, false), (50, true)]⟩,
  ⟨454, 242, 27, [(3, false), (14, true), (38, false), (50, true)]⟩,
  ⟨4, 455, 3, [(2, false), (14, true), (38, false), (50, true)]⟩,
  ⟨3, 456, 2, [(1, false), (14, true), (38, false), (50, true)]⟩,
  ⟨457, 87, 14, [(1, false), (13, true), (38, false), (50, true)]⟩,
  ⟨230, 458, 38, [(1, false), (13, true), (37, false), (50, true)]⟩,
  ⟨384, 87, 14, [(1, false), (13, true), (50, false), (62, true)]⟩,
  ⟨123, 135, 49, [(37, false), (50, false), (61, true), (62, false)]⟩,
  ⟨460, 461, 62, [(1, false), (13, true), (37, false), (50, false), (61, true)]⟩,
  ⟨459, 462, 50, [(1, false), (13, true), (37, false), (61, true)]⟩,
  ⟨146, 463, 1, [(12, true), (13, true), (37, false), (61, true)]⟩,
  ⟨254, 456, 2, [(13, false), (14, true), (38, false), (50, true)]⟩,
  ⟨259, 451, 51, [(15, false), (27, true), (39, false), (50, true), (63, false)]⟩,
  ⟨397, 466, 63, [(15, false), (27, true), (39, false), (50, true)]⟩,
  ⟨40, 467, 39, [(15, false), (27, true), (38, false), (50, true)]⟩,
  ⟨468, 100, 27, [(15, false), (26, true), (38, false), (50, true)]⟩,
  ⟨16, 469, 15, [(14, false), (26, true), (38, false), (50, true)]⟩,
  ⟨470, 99, 26, [(13, false), (14, false), (25, true), (38, false), (50, true)]⟩,
  ⟨465, 471, 14, [(13, false), (25, true), (38, false), (50, true)]⟩,
  ⟨39, 472, 38, [(13, false), (25, true), (37, false), (50, true)]⟩,
  ⟨254, 383, 2, [(13, false), (14, true), (50, false), (62, true)]⟩,
  ⟨402, 99, 26, [(13, false), (14, false), (25, true), (50, false), (62, true)]⟩,
  ⟨474, 475, 14, [(13, false), (25, true), (50, false), (62, true)]⟩,
  ⟨476, 461, 62, [(13, false), (25, true), (37, false), (50, false), (61, true)]⟩,
  ⟨473, 477, 50, [(13, false), (25, true), (37, false), (61, true)]⟩,
  ⟨478, 271, 25, [(12, true), (13, false), (36, false), (37, false), (61, true)]⟩,
  ⟨464, 479, 13, [(12, true), (36, false), (37, false), (61, true)]⟩,
  ⟨450, 480, 37, [(12, true), (36, false), (61, true)]⟩,
  ⟨481, 134, 61, [(12, true), (36, false), (60, true)]⟩,
  ⟨482, 171, 12, [(23, true), (36, false), (60, true)]⟩,
  ⟨177, 483, 36, [(23, true), (47, false), (60, true)]⟩,
  ⟨484, 277, 60, [(23, true), (47, false), (59, true)]⟩,
  ⟨175, 485, 47, [(23, true), (34, false), (59, true), (70, true)]⟩,
  ⟨61, 176, 47, [(23, true), (24, true), (36, true), (48, true), (59, false)]⟩,
  ⟨487, 172, 24, [(23, true), (36, true), (48, true), (59, false)]⟩,
  ⟨488, 483, 36, [(23, true), (48, true), (59, false), (60, true)]⟩,
  ⟨178, 449, 49, [(12, true), (37, true), (48, false), (61, true)]⟩,
  ⟨110, 271, 36, [(12, true), (13, false), (25, false), (37, false), (48, false)]⟩,
  ⟨478, 491, 25, [(12, true), (13, false), (37, false), (48, false), (61, true)]⟩,
  ⟨464, 492, 13, [(12, true), (37, false), (48, false), (61, true)]⟩,
  ⟨490, 493, 37, [(12, true), (48, false), (61, true)]⟩,
  ⟨494, 134, 61, [(12, true), (48, false), (60, true)]⟩,
  ⟨495, 171, 12, [(23, true), (48, false), (60, true)]⟩,
  ⟨489, 496, 48, [(23, true), (59, false), (60, true)]⟩,
  ⟨497, 145, 60, [(23, true), (59, false), (71, true)]⟩,
  ⟨498, 144, 71, [(23, true), (59, false), (70, true)]⟩,
  ⟨486, 499, 59, [(23, true), (34, false), (70, true)]⟩,
  ⟨500, 96, 23, [(22, true), (34, false), (70, true)]⟩,
  ⟨501, 312, 22, [(21, true), (34, false), (70, true)]⟩,
  ⟨35, 502, 34, [(21, true), (33, false), (70, true)]⟩,
  ⟨285, 143, 57, [(33, false), (46, false), (58, false), (69, true), (70, false)]⟩,
  ⟨314, 504, 46, [(21, true), (33, false), (58, false), (69, true), (70, false)]⟩,
  ⟨331, 505, 58, [(21, true), (33, false), (69, true), (70, false)]⟩,
  ⟨503, 506, 70, [(21, true), (33, false), (69, true)]⟩,
  ⟨142, 130, 68, [(56, true), (57, false), (69, false)]⟩,
  ⟨508, 118, 56, [(44, true), (45, false), (57, false), (69, false)]⟩,
  ⟨316, 509, 45, [(21, true), (33, false), (44, true), (57, false), (69, false)]⟩,
  ⟨334, 510, 57, [(21, true), (33, false), (44, true), (69, false)]⟩,
  ⟨507, 511, 69, [(21, true), (33, false), (44, true)]⟩,
  ⟨34, 512, 33, [(21, true), (32, false), (44, true)]⟩,
  ⟨513, 94, 21, [(20, true), (32, false), (44, true)]⟩,
  ⟨33, 514, 32, [(19, true), (20, true), (31, false), (44, true)]⟩,
  ⟨501, 184, 22, [(9, true), (34, false), (70, true)]⟩,
  ⟨201, 516, 34, [(9, true), (33, false), (70, true)]⟩,
  ⟨206, 504, 46, [(9, true), (33, false), (58, false), (69, true), (70, false)]⟩,
  ⟨284, 518, 58, [(9, true), (33, false), (69, true), (70, false)]⟩,
  ⟨517, 519, 70, [(9, true), (33, false), (69, true)]⟩,
  ⟨208, 509, 45, [(9, true), (33, false), (44, true), (57, false), (69, false)]⟩,
  ⟨288, 521, 57, [(9, true), (33, false), (44, true), (69, false)]⟩,
  ⟨520, 522, 69, [(9, true), (33, false), (44, true)]⟩,
  ⟨200, 523, 33, [(9, true), (20, false), (44, true)]⟩,
  ⟨524, 82, 9, [(8, true), (20, false), (44, true)]⟩,
  ⟨525, 321, 8, [(19, true), (20, false), (44, true)]⟩,
  ⟨515, 526, 20, [(19, true), (31, false), (44, true)]⟩,
  ⟨527, 117, 44, [(19, true), (31, false), (43, true)]⟩,
  ⟨158, 528, 31, [(18, false), (19, true), (43, true), (54, true)]⟩,
  ⟨45, 33, 31, [(19, true), (32, true), (43, false), (44, true)]⟩,
  ⟨530, 514, 32, [(19, true), (20, true), (43, false), (44, true)]⟩,
  ⟨459, 123, 50, [(1, false), (13, true), (37, false), (49, true)]⟩,
  ⟨147, 532, 1, [(13, true), (24, true), (37, false), (49, true)]⟩,
  ⟨473, 123, 50, [(13, false), (25, true), (37, false), (49, true)]⟩,
  ⟨534, 98, 25, [(13, false), (24, true), (36, false), (37, false), (49, true)]⟩,
  ⟨533, 535, 13, [(24, true), (36, false), (37, false), (49, true)]⟩,
  ⟨38, 536, 37, [(24, true), (36, false), (48, true), (49, true)]⟩,
  ⟨51, 227, 37, [(13, true), (26, true), (38, true), (49, false), (50, true)]⟩,
  ⟨538, 229, 26, [(1, false), (13, true), (38, true), (49, false), (50, true)]⟩,
  ⟨539, 458, 38, [(1, false), (13, true), (49, false), (50, true)]⟩,
  ⟨460, 135, 62, [(1, false), (13, true), (49, false), (50, false), (61, true)]⟩,
  ⟨540, 541, 50, [(1, false), (13, true), (49, false), (61, true)]⟩,
  ⟨147, 542, 1, [(13, true), (24, true), (49, false), (61, true)]⟩,
  ⟨474, 402, 14, [(13, false), (26, true), (50, false), (62, true)]⟩,
  ⟨544, 421, 26, [(13, false), (38, true), (50, false), (62, true)]⟩,
  ⟨51, 545, 50, [(13, false), (37, true), (38, true), (49, false), (62, true)]⟩,
  ⟨254, 433, 2, [(13, false), (14, true), (38, false), (62, true)]⟩,
  ⟨99, 111, 25, [(13, false), (26, false), (37, true), (38, false)]⟩,
  ⟨442, 548, 26, [(13, false), (14, false), (37, true), (38, false), (62, true)]⟩,
  ⟨547, 549, 14, [(13, false), (37, true), (38, false), (62, true)]⟩,
  ⟨546, 550, 38, [(13, false), (37, true), (49, false), (62, true)]⟩,
  ⟨551, 135, 62, [(13, false), (37, true), (49, false), (61, true)]⟩,
  ⟨543, 552, 13, [(24, true), (37, true), (49, false), (61, true)]⟩,
  ⟨179, 553, 49, [(24, true), (36, false), (37, true), (61, true)]⟩,
  ⟨147, 463, 1, [(13, true), (24, true), (37, false), (61, true)]⟩,
  ⟨478, 98, 25, [(13, false), (24, true), (36, false), (37, false), (61, true)]⟩,
  ⟨555, 556, 13, [(24, true), (36, false), (37, false), (61, true)]⟩,
  ⟨554, 557, 37, [(24, true), (36, false), (61, true)]⟩,
  ⟨558, 250, 61, [(24, true), (36, false), (48, true), (49, false)]⟩,
  ⟨537, 559, 49, [(24, true), (36, false), (48, true)]⟩,
  ⟨26, 38, 36, [(24, false), (25, true), (37, true), (48, true)]⟩,
  ⟨561, 178, 48, [(24, false), (25, true), (37, true), (49, true), (61, true)]⟩,
  ⟨562, 168, 25, [(12, true), (24, false), (37, true), (49, true), (61, true)]⟩,
  ⟨563, 449, 49, [(12, true), (24, false), (37, true), (61, true)]⟩,
  ⟨464, 86, 13, [(12, true), (24, false), (37, false), (61, true)]⟩,
  ⟨564, 565, 37, [(12, true), (24, false), (61, true)]⟩,
  ⟨169, 273, 36, [(12, true), (24, false), (48, true), (61, false)]⟩,
  ⟨566, 567, 61, [(12, true), (24, false), (48, true)]⟩,
  ⟨171, 109, 23, [(12, false), (24, false), (35, true)]⟩,
  ⟨568, 569, 12, [(24, false), (35, true), (48, true)]⟩,
  ⟨560, 570, 24, [(35, true), (36, false), (48, true)]⟩,
  ⟨49, 571, 36, [(35, true), (47, false), (48, true)]⟩,
  ⟨572, 133, 48, [(35, true), (47, false), (59, true)]⟩,
  ⟨61, 49, 47, [(35, true), (36, true), (48, true), (59, false)]⟩,
  ⟨558, 134, 61, [(24, true), (36, false), (60, true)]⟩,
  ⟨566, 134, 61, [(12, true), (24, false), (60, true)]⟩,
  ⟨576, 569, 12, [(24, false), (35, true), (60, true)]⟩,
  ⟨575, 577, 24, [(35, true), (36, false), (60, true)]⟩,
  ⟨574, 578, 36, [(35, true), (48, true), (59, false), (60, true)]⟩,
  ⟨178, 553, 49, [(24, true), (37, true), (48, false), (61, true)]⟩,
  ⟨110, 98, 36, [(24, true), (25, false), (37, false), (48, false)]⟩,
  ⟨478, 581, 25, [(13, false), (24, true), (37, false), (48, false), (61, true)]⟩,
  ⟨555, 582, 13, [(24, true), (37, false), (48, false), (61, true)]⟩,
  ⟨580, 583, 37, [(24, true), (48, false), (61, true)]⟩,
  ⟨584, 134, 61, [(24, true), (48, false), (60, true)]⟩,
  ⟨585, 577, 24, [(35, true), (48, false), (60, true)]⟩,
  ⟨579, 586, 48, [(35, true), (59, false), (60, true)]⟩,
  ⟨587, 145, 60, [(35, true), (59, false), (71, true)]⟩,
  ⟨144, 132, 70, [(58, true), (59, false), (71, false)]⟩,
  ⟨588, 589, 71, [(35, true), (58, true), (59, false)]⟩,
  ⟨573, 590, 59, [(35, true), (47, false), (58, true)]⟩,
  ⟨48, 591, 47, [(35, true), (46, false), (58, true)]⟩,
  ⟨592, 108, 35, [(34, true), (46, false), (58, true)]⟩,
  ⟨133, 145, 59, [(47, false), (48, false), (60, false), (71, true)]⟩,
  ⟨276, 594, 48, [(23, true), (47, false), (60, false), (71, true)]⟩,
  ⟨484, 595, 60, [(23, true), (47, false), (71, true)]⟩,
  ⟨278, 589, 59, [(23, true), (47, false), (58, true), (71, false)]⟩,
  ⟨596, 597, 71, [(23, true), (47, false), (58, true)]⟩,
  ⟨226, 598, 47, [(23, true), (34, false), (58, true)]⟩,
  ⟨599, 96, 23, [(22, true), (34, false), (58, true)]⟩,
  ⟨312, 107, 21, [(22, false), (33, true), (34, false)]⟩,
  ⟨600, 601, 22, [(33, true), (34, false), (58, true)]⟩,
  ⟨593, 602, 34, [(33, true), (46, false), (58, true)]⟩,
  ⟨47, 603, 46, [(33, true), (45, false), (58, true)]⟩,
  ⟨604, 131, 58, [(33, true), (45, false), (57, true)]⟩,
  ⟨46, 605, 45, [(33, true), (44, false), (56, true), (57, true)]⟩,
  ⟨59, 47, 45, [(33, true), (46, true), (57, false), (58, true)]⟩,
  ⟨147, 26, 24, [(1, true), (13, true), (25, true), (36, true)]⟩,
  ⟨608, 542, 1, [(13, true), (25, true), (36, true), (49, false), (61, true)]⟩,
  ⟨51, 39, 37, [(25, true), (38, true), (49, false), (50, true)]⟩,
  ⟨610, 472, 38, [(13, false), (25, true), (49, false), (50, true)]⟩,
  ⟨476, 135, 62, [(13, false), (25, true), (49, false), (50, false), (61, true)]⟩,
  ⟨611, 612, 50, [(13, false), (25, true), (49, false), (61, true)]⟩,
  ⟨609, 613, 13, [(25, true), (36, true), (49, false), (61, true)]⟩,
  ⟨27, 254, 13, [(2, true), (14, true), (25, false), (26, true)]⟩,
  ⟨615, 383, 2, [(14, true), (25, false), (26, true), (50, false), (62, true)]⟩,
  ⟨616, 402, 14, [(25, false), (26, true), (50, false), (62, true)]⟩,
  ⟨421, 111, 38, [(25, false), (26, false), (37, true), (50, false), (62, true)]⟩,
  ⟨617, 618, 26, [(25, false), (37, true), (50, false), (62, true)]⟩,
  ⟨51, 619, 50, [(25, false), (37, true), (49, false), (62, true)]⟩,
  ⟨620, 135, 62, [(25, false), (37, true), (49, false), (61, true)]⟩,
  ⟨621, 110, 37, [(25, false), (36, true), (48, false), (49, false), (61, true)]⟩,
  ⟨614, 622, 25, [(36, true), (48, false), (49, false), (61, true)]⟩,
  ⟨178, 623, 49, [(36, true), (48, false), (61, true)]⟩,
  ⟨624, 134, 61, [(36, true), (48, false), (60, true)]⟩,
  ⟨569, 121, 35, [(12, false), (24, false), (36, false), (47, true)]⟩,
  ⟨576, 626, 12, [(24, false), (36, false), (47, true), (60, true)]⟩,
  ⟨575, 627, 24, [(36, false), (47, true), (60, true)]⟩,
  ⟨625, 628, 36, [(47, true), (48, false), (60, true)]⟩,
  ⟨61, 629, 48, [(47, true), (59, false), (60, true)]⟩,
  ⟨630, 145, 60, [(47, true), (59, false), (71, true)]⟩,
  ⟨631, 144, 71, [(47, true), (59, false), (70, true)]⟩,
  ⟨60, 632, 59, [(47, true), (58, false), (70, true)]⟩,
  ⟨633, 120, 47, [(46, true), (58, false), (70, true)]⟩,
  ⟨607, 634, 58, [(33, true), (46, true), (57, false), (70, true)]⟩,
  ⟨48, 60, 58, [(46, false), (47, true), (59, true), (70, true)]⟩,
  ⟨588, 144, 71, [(35, true), (59, false), (70, true)]⟩,
  ⟨636, 637, 59, [(35, true), (46, false), (47, true), (70, true)]⟩,
  ⟨573, 637, 59, [(35, true), (47, false), (70, true)]⟩,
  ⟨638, 639, 47, [(35, true), (46, false), (70, true)]⟩,
  ⟨640, 108, 35, [(34, true), (46, false), (70, true)]⟩,
  ⟨501, 601, 22, [(33, true), (34, false), (70, true)]⟩,
  ⟨641, 642, 34, [(33, true), (46, false), (70, true)]⟩,
  ⟨635, 643, 46, [(33, true), (57, false), (70, true)]⟩,
  ⟨644, 143, 70, [(33, true), (57, false), (69, true)]⟩,
  ⟨645, 508, 69, [(33, true), (56, true), (57, false)]⟩,
  ⟨606, 646, 57, [(33, true), (44, false), (56, true)]⟩,
  ⟨334, 508, 57, [(21, true), (33, false), (56, true), (69, false)]⟩,
  ⟨507, 648, 69, [(21, true), (33, false), (56, true)]⟩,
  ⟨106, 94, 32, [(20, true), (21, false), (33, false), (44, false)]⟩,
  ⟨649, 650, 21, [(20, true), (33, false), (44, false), (56, true)]⟩,
  ⟨647, 651, 33, [(20, true), (44, false), (56, true)]⟩,
  ⟨531, 652, 44, [(19, true), (20, true), (43, false), (56, true)]⟩,
  ⟨200, 46, 44, [(9, true), (20, false), (33, true), (45, true), (56, true)]⟩,
  ⟨576, 171, 12, [(23, true), (24, false), (60, true)]⟩,
  ⟨37, 655, 24, [(23, true), (35, false), (60, true)]⟩,
  ⟨173, 275, 36, [(23, true), (35, false), (48, true), (60, false)]⟩,
  ⟨121, 133, 47, [(35, false), (36, false), (48, false), (59, true)]⟩,
  ⟨658, 145, 59, [(35, false), (36, false), (48, false), (60, false), (71, true)]⟩,
  ⟨173, 659, 36, [(23, true), (35, false), (48, false), (60, false), (71, true)]⟩,
  ⟨657, 660, 48, [(23, true), (35, false), (60, false), (71, true)]⟩,
  ⟨656, 661, 60, [(23, true), (35, false), (71, true)]⟩,
  ⟨173, 658, 36, [(23, true), (35, false), (48, false), (59, true)]⟩,
  ⟨657, 663, 48, [(23, true), (35, false), (59, true), (60, false)]⟩,
  ⟨73, 664, 60, [(23, true), (35, false), (59, true), (71, false)]⟩,
  ⟨589, 120, 58, [(46, true), (47, false), (59, false), (71, false)]⟩,
  ⟨174, 666, 47, [(23, true), (35, false), (46, true), (59, false), (71, false)]⟩,
  ⟨665, 667, 59, [(23, true), (35, false), (46, true), (71, false)]⟩,
  ⟨662, 668, 71, [(23, true), (35, false), (46, true)]⟩,
  ⟨36, 669, 35, [(23, true), (34, false), (46, true)]⟩,
  ⟨670, 96, 23, [(22, true), (34, false), (46, true)]⟩,
  ⟨671, 184, 22, [(9, true), (34, false), (46, true)]⟩,
  ⟨201, 672, 34, [(9, true), (33, false), (46, true)]⟩,
  ⟨673, 119, 46, [(9, true), (33, false), (45, true)]⟩,
  ⟨654, 674, 33, [(9, true), (20, false), (45, true), (56, true)]⟩,
  ⟨47, 201, 33, [(9, true), (34, true), (45, false), (46, true)]⟩,
  ⟨676, 672, 34, [(9, true), (45, false), (46, true)]⟩,
  ⟨600, 184, 22, [(9, true), (34, false), (58, true)]⟩,
  ⟨593, 678, 34, [(9, true), (46, false), (58, true)]⟩,
  ⟨677, 679, 46, [(9, true), (45, false), (58, true)]⟩,
  ⟨680, 131, 58, [(9, true), (45, false), (57, true)]⟩,
  ⟨675, 681, 45, [(9, true), (20, false), (56, true), (57, true)]⟩,
  ⟨59, 676, 45, [(9, true), (34, true), (46, true), (57, false), (58, true)]⟩,
  ⟨683, 672, 34, [(9, true), (46, true), (57, false), (58, true)]⟩,
  ⟨684, 634, 58, [(9, true), (46, true), (57, false), (70, true)]⟩,
  ⟨641, 516, 34, [(9, true), (46, false), (70, true)]⟩,
  ⟨685, 686, 46, [(9, true), (57, false), (70, true)]⟩,
  ⟨687, 143, 70, [(9, true), (57, false), (69, true)]⟩,
  ⟨688, 508, 69, [(9, true), (56, true), (57, false)]⟩,
  ⟨682, 689, 57, [(9, true), (20, false), (56, true)]⟩,
  ⟨690, 82, 9, [(8, true), (20, false), (56, true)]⟩,
  ⟨691, 321, 8, [(19, true), (20, false), (56, true)]⟩,
  ⟨653, 692, 20, [(19, true), (43, false), (56, true)]⟩,
  ⟨693, 129, 56, [(19, true), (43, false), (55, true)]⟩,
  ⟨529, 694, 43, [(18, false), (19, true), (54, true), (55, true)]⟩,
  ⟨182, 691, 20, [(8, true), (19, false), (56, true)]⟩,
  ⟨58, 70, 68, [(56, false), (57, true), (69, true)]⟩,
  ⟨697, 208, 57, [(9, true), (33, false), (45, true), (56, false), (69, true)]⟩,
  ⟨71, 59, 57, [(45, true), (58, true), (69, false), (70, true)]⟩,
  ⟨699, 207, 58, [(9, true), (33, false), (45, true), (69, false), (70, true)]⟩,
  ⟨72, 665, 71, [(23, true), (35, false), (59, true), (70, false)]⟩,
  ⟨132, 120, 58, [(46, true), (47, false), (59, false), (70, false)]⟩,
  ⟨174, 702, 47, [(23, true), (35, false), (46, true), (59, false), (70, false)]⟩,
  ⟨701, 703, 59, [(23, true), (35, false), (46, true), (70, false)]⟩,
  ⟨36, 704, 35, [(23, true), (34, false), (46, true), (70, false)]⟩,
  ⟨705, 96, 23, [(22, true), (34, false), (46, true), (70, false)]⟩,
  ⟨706, 184, 22, [(9, true), (34, false), (46, true), (70, false)]⟩,
  ⟨201, 707, 34, [(9, true), (33, false), (46, true), (70, false)]⟩,
  ⟨708, 119, 46, [(9, true), (33, false), (45, true), (70, false)]⟩,
  ⟨700, 709, 70, [(9, true), (33, false), (45, true), (69, false)]⟩,
  ⟨698, 710, 69, [(9, true), (33, false), (45, true), (56, false)]⟩,
  ⟨711, 118, 45, [(9, true), (33, false), (44, true), (56, false)]⟩,
  ⟨200, 712, 33, [(9, true), (20, false), (44, true), (56, false)]⟩,
  ⟨713, 82, 9, [(8, true), (20, false), (44, true), (56, false)]⟩,
  ⟨182, 714, 20, [(8, true), (19, false), (44, true), (56, false)]⟩,
  ⟨217, 129, 43, [(19, false), (32, false), (44, false), (55, true), (56, false)]⟩,
  ⟨215, 716, 32, [(8, true), (19, false), (44, false), (55, true), (56, false)]⟩,
  ⟨715, 717, 44, [(8, true), (19, false), (55, true), (56, false)]⟩,
  ⟨696, 718, 56, [(8, true), (19, false), (55, true)]⟩,
  ⟨719, 81, 8, [(7, true), (19, false), (55, true)]⟩,
  ⟨720, 191, 7, [(18, false), (19, false), (55, true)]⟩,
  ⟨695, 721, 19, [(18, false), (54, true), (55, true)]⟩,
  ⟨57, 530, 43, [(19, true), (32, true), (44, true), (55, false), (56, true)]⟩,
  ⟨723, 216, 19, [(7, true), (32, true), (44, true), (55, false), (56, true)]⟩,
  ⟨724, 514, 32, [(7, true), (20, true), (44, true), (55, false), (56, true)]⟩,
  ⟨60, 637, 59, [(35, true), (58, false), (70, true)]⟩,
  ⟨120, 108, 46, [(34, true), (35, false), (47, false), (58, false)]⟩,
  ⟨726, 727, 35, [(34, true), (47, false), (58, false), (70, true)]⟩,
  ⟨633, 728, 47, [(34, true), (58, false), (70, true)]⟩,
  ⟨601, 119, 33, [(22, false), (34, false), (45, true), (46, false)]⟩,
  ⟨501, 730, 22, [(34, false), (45, true), (46, false), (70, true)]⟩,
  ⟨634, 731, 46, [(34, false), (45, true), (58, false), (70, true)]⟩,
  ⟨729, 732, 34, [(45, true), (58, false), (70, true)]⟩,
  ⟨59, 733, 58, [(45, true), (57, false), (70, true)]⟩,
  ⟨734, 143, 70, [(45, true), (57, false), (69, true)]⟩,
  ⟨735, 142, 69, [(45, true), (57, false), (68, true)]⟩,
  ⟨58, 736, 57, [(45, true), (56, false), (68, true)]⟩,
  ⟨737, 118, 45, [(44, true), (56, false), (68, true)]⟩,
  ⟨725, 738, 56, [(7, true), (20, true), (44, true), (55, false), (68, true)]⟩,
  ⟨46, 58, 56, [(44, false), (45, true), (57, true), (68, true)]⟩,
  ⟨740, 605, 45, [(33, true), (44, false), (57, true), (68, true)]⟩,
  ⟨645, 142, 69, [(33, true), (57, false), (68, true)]⟩,
  ⟨741, 742, 57, [(33, true), (44, false), (68, true)]⟩,
  ⟨507, 142, 69, [(21, true), (33, false), (68, true)]⟩,
  ⟨744, 650, 21, [(20, true), (33, false), (44, false), (68, true)]⟩,
  ⟨743, 745, 33, [(20, true), (44, false), (68, true)]⟩,
  ⟨739, 746, 44, [(7, true), (20, true), (55, false), (68, true)]⟩,
  ⟨524, 740, 44, [(9, true), (20, false), (45, true), (57, true), (68, true)]⟩,
  ⟨748, 681, 45, [(9, true), (20, false), (57, true), (68, true)]⟩,
  ⟨688, 142, 69, [(9, true), (57, false), (68, true)]⟩,
  ⟨749, 750, 57, [(9, true), (20, false), (68, true)]⟩,
  ⟨751, 82, 9, [(8, true), (20, false), (68, true)]⟩,
  ⟨752, 81, 8, [(7, true), (20, false), (68, true)]⟩,
  ⟨747, 753, 20, [(7, true), (55, false), (68, true)]⟩,
  ⟨754, 141, 68, [(7, true), (55, false), (67, true)]⟩,
  ⟨755, 191, 7, [(18, false), (55, false), (67, true)]⟩,
  ⟨140, 128, 66, [(54, true), (55, false), (67, false)]⟩,
  ⟨756, 757, 67, [(18, false), (54, true), (55, false)]⟩,
  ⟨722, 758, 55, [(18, false), (54, true)]⟩,
  ⟨156, 759, 18, [(17, false), (54, true)]⟩,
  ⟨157, 345, 31, [(18, false), (19, true), (42, true), (43, true), (54, false)]⟩,
  ⟨761, 300, 19, [(18, false), (42, true), (43, true), (54, false)]⟩,
  ⟨762, 116, 43, [(18, false), (42, true), (54, false)]⟩,
  ⟨156, 763, 18, [(17, false), (42, true), (54, false)]⟩,
  ⟨103, 115, 29, [(17, false), (30, false), (41, true), (42, false)]⟩,
  ⟨765, 127, 41, [(17, false), (30, false), (42, false), (53, true), (54, false)]⟩,
  ⟨195, 766, 30, [(17, false), (42, false), (53, true), (54, false)]⟩,
  ⟨764, 767, 42, [(17, false), (53, true), (54, false)]⟩,
  ⟨760, 768, 54, [(17, false), (53, true)]⟩,
  ⟨43, 309, 29, [(18, true), (30, true), (41, false), (42, true)]⟩,
  ⟨55, 770, 41, [(18, true), (30, true), (42, true), (53, false), (54, true)]⟩,
  ⟨32, 44, 42, [(30, false), (31, true), (43, true), (54, true)]⟩,
  ⟨772, 198, 54, [(30, false), (31, true), (43, true), (55, true), (67, true)]⟩,
  ⟨193, 773, 30, [(18, false), (31, true), (43, true), (55, true), (67, true)]⟩,
  ⟨774, 528, 31, [(18, false), (19, true), (43, true), (55, true), (67, true)]⟩,
  ⟨723, 514, 32, [(19, true), (20, true), (44, true), (55, false), (56, true)]⟩,
  ⟨776, 738, 56, [(19, true), (20, true), (44, true), (55, false), (68, true)]⟩,
  ⟨777, 746, 44, [(19, true), (20, true), (55, false), (68, true)]⟩,
  ⟨752, 321, 8, [(19, true), (20, false), (68, true)]⟩,
  ⟨778, 779, 20, [(19, true), (55, false), (68, true)]⟩,
  ⟨780, 141, 68, [(19, true), (55, false), (67, true)]⟩,
  ⟨775, 781, 55, [(18, false), (19, true), (43, true), (67, true)]⟩,
  ⟨58, 742, 57, [(33, true), (56, false), (68, true)]⟩,
  ⟨118, 106, 44, [(32, true), (33, false), (45, false), (56, false)]⟩,
  ⟨737, 784, 45, [(32, true), (33, false), (56, false), (68, true)]⟩,
  ⟨783, 785, 33, [(32, true), (56, false), (68, true)]⟩,
  ⟨34, 46, 44, [(32, false), (33, true), (45, true), (56, true)]⟩,
  ⟨787, 58, 56, [(32, false), (33, true), (45, true), (57, true), (68, true)]⟩,
  ⟨671, 312, 22, [(21, true), (34, false), (46, true)]⟩,
  ⟨35, 789, 34, [(21, true), (33, false), (46, true)]⟩,
  ⟨790, 119, 46, [(21, true), (33, false), (45, true)]⟩,
  ⟨788, 791, 33, [(21, true), (32, false), (45, true), (57, true), (68, true)]⟩,
  ⟨47, 35, 33, [(21, true), (34, true), (45, false), (46, true)]⟩,
  ⟨793, 789, 34, [(21, true), (45, false), (46, true)]⟩,
  ⟨600, 312, 22, [(21, true), (34, false), (58, true)]⟩,
  ⟨593, 795, 34, [(21, true), (46, false), (58, true)]⟩,
  ⟨794, 796, 46, [(21, true), (45, false), (58, true)]⟩,
  ⟨797, 131, 58, [(21, true), (45, false), (57, true)]⟩,
  ⟨792, 798, 45, [(21, true), (32, false), (57, true), (68, true)]⟩,
  ⟨59, 793, 45, [(21, true), (34, true), (46, true), (57, false), (58, true)]⟩,
  ⟨800, 789, 34, [(21, true), (46, true), (57, false), (58, true)]⟩,
  ⟨801, 634, 58, [(21, true), (46, true), (57, false), (70, true)]⟩,
  ⟨641, 502, 34, [(21, true), (46, false), (70, true)]⟩,
  ⟨802, 803, 46, [(21, true), (57, false), (70, true)]⟩,
  ⟨804, 143, 70, [(21, true), (57, false), (69, true)]⟩,
  ⟨805, 142, 69, [(21, true), (57, false), (68, true)]⟩,
  ⟨799, 806, 57, [(21, true), (32, false), (68, true)]⟩,
  ⟨807, 94, 21, [(20, true), (32, false), (68, true)]⟩,
  ⟨808, 779, 20, [(19, true), (32, false), (68, true)]⟩,
  ⟨786, 809, 32, [(19, true), (56, false), (68, true)]⟩,
  ⟨129, 141, 55, [(43, false), (56, false), (67, true), (68, false)]⟩,
  ⟨810, 811, 68, [(19, true), (43, false), (56, false), (67, true)]⟩,
  ⟨693, 812, 56, [(19, true), (43, false), (67, true)]⟩,
  ⟨782, 813, 43, [(18, false), (19, true), (67, true)]⟩,
  ⟨94, 186, 20, [(8, true), (21, false), (32, false)]⟩,
  ⟨106, 815, 32, [(8, true), (21, false), (33, false), (44, false)]⟩,
  ⟨118, 816, 44, [(8, true), (21, false), (33, false), (45, false), (56, false)]⟩,
  ⟨744, 817, 21, [(8, true), (33, false), (45, false), (56, false), (68, true)]⟩,
  ⟨737, 818, 45, [(8, true), (33, false), (56, false), (68, true)]⟩,
  ⟨783, 819, 33, [(8, true), (56, false), (68, true)]⟩,
  ⟨188, 117, 31, [(8, true), (19, false), (20, false), (43, true), (44, false)]⟩,
  ⟨182, 821, 20, [(8, true), (19, false), (43, true), (44, false)]⟩,
  ⟨715, 822, 44, [(8, true), (19, false), (43, true), (56, false)]⟩,
  ⟨823, 811, 43, [(8, true), (19, false), (56, false), (67, true), (68, false)]⟩,
  ⟨820, 824, 68, [(8, true), (19, false), (56, false), (67, true)]⟩,
  ⟨696, 825, 56, [(8, true), (19, false), (67, true)]⟩,
  ⟨826, 81, 8, [(7, true), (19, false), (67, true)]⟩,
  ⟨827, 191, 7, [(18, false), (19, false), (67, true)]⟩,
  ⟨814, 828, 19, [(18, false), (67, true)]⟩,
  ⟨829, 140, 67, [(18, false), (66, true)]⟩,
  ⟨771, 830, 18, [(30, true), (42, true), (53, false), (54, true), (66, true)]⟩,
  ⟨773, 528, 31, [(19, true), (30, false), (43, true), (55, true), (67, true)]⟩,
  ⟨832, 781, 55, [(19, true), (30, false), (43, true), (67, true)]⟩,
  ⟨833, 813, 43, [(19, true), (30, false), (67, true)]⟩,
  ⟨827, 347, 7, [(19, false), (30, false), (67, true)]⟩,
  ⟨834, 835, 19, [(30, false), (67, true)]⟩,
  ⟨836, 140, 67, [(30, false), (66, true)]⟩,
  ⟨831, 837, 30, [(42, true), (53, false), (54, true), (66, true)]⟩,
  ⟨44, 198, 54, [(42, false), (43, true), (55, true), (67, true)]⟩,
  ⟨57, 45, 43, [(31, true), (44, true), (55, false), (56, true)]⟩,
  ⟨840, 738, 56, [(31, true), (44, true), (55, false), (68, true)]⟩,
  ⟨743, 106, 33, [(32, true), (44, false), (68, true)]⟩,
  ⟨841, 842, 44, [(31, true), (32, true), (55, false), (68, true)]⟩,
  ⟨321, 105, 19, [(8, false), (20, false), (31, true), (32, false)]⟩,
  ⟨752, 844, 8, [(20, false), (31, true), (32, false), (68, true)]⟩,
  ⟨808, 845, 20, [(31, true), (32, false), (68, true)]⟩,
  ⟨843, 846, 32, [(31, true), (55, false), (68, true)]⟩,
  ⟨847, 141, 68, [(31, true), (55, false), (67, true)]⟩,
  ⟨839, 848, 55, [(31, true), (42, false), (43, true), (67, true)]⟩,
  ⟨647, 106, 33, [(32, true), (44, false), (56, true)]⟩,
  ⟨45, 850, 44, [(31, true), (32, true), (43, false), (56, true)]⟩,
  ⟨787, 791, 33, [(21, true), (32, false), (45, true), (56, true)]⟩,
  ⟨852, 798, 45, [(21, true), (32, false), (56, true), (57, true)]⟩,
  ⟨805, 508, 69, [(21, true), (56, true), (57, false)]⟩,
  ⟨853, 854, 57, [(21, true), (32, false), (56, true)]⟩,
  ⟨855, 94, 21, [(20, true), (32, false), (56, true)]⟩,
  ⟨691, 844, 8, [(20, false), (31, true), (32, false), (56, true)]⟩,
  ⟨856, 857, 20, [(31, true), (32, false), (56, true)]⟩,
  ⟨851, 858, 32, [(31, true), (43, false), (56, true)]⟩,
  ⟨786, 846, 32, [(31, true), (56, false), (68, true)]⟩,
  ⟨860, 811, 68, [(31, true), (43, false), (56, false), (67, true)]⟩,
  ⟨859, 861, 56, [(31, true), (43, false), (67, true)]⟩,
  ⟨849, 862, 43, [(31, true), (42, false), (67, true)]⟩,
  ⟨33, 856, 32, [(19, true), (20, true), (31, false), (56, true)]⟩,
  ⟨864, 692, 20, [(19, true), (31, false), (56, true)]⟩,
  ⟨697, 316, 57, [(21, true), (33, false), (45, true), (56, false), (69, true)]⟩,
  ⟨699, 315, 58, [(21, true), (33, false), (45, true), (69, false), (70, true)]⟩,
  ⟨706, 312, 22, [(21, true), (34, false), (46, true), (70, false)]⟩,
  ⟨35, 868, 34, [(21, true), (33, false), (46, true), (70, false)]⟩,
  ⟨869, 119, 46, [(21, true), (33, false), (45, true), (70, false)]⟩,
  ⟨867, 870, 70, [(21, true), (33, false), (45, true), (69, false)]⟩,
  ⟨866, 871, 69, [(21, true), (33, false), (45, true), (56, false)]⟩,
  ⟨872, 118, 45, [(21, true), (33, false), (44, true), (56, false)]⟩,
  ⟨34, 873, 33, [(21, true), (32, false), (44, true), (56, false)]⟩,
  ⟨874, 94, 21, [(20, true), (32, false), (44, true), (56, false)]⟩,
  ⟨33, 875, 32, [(19, true), (20, true), (31, false), (44, true), (56, false)]⟩,
  ⟨714, 321, 8, [(19, true), (20, false), (44, true), (56, false)]⟩,
  ⟨876, 877, 20, [(19, true), (31, false), (44, true), (56, false)]⟩,
  ⟨117, 129, 43, [(31, false), (44, false), (55, true), (56, false)]⟩,
  ⟨879, 141, 55, [(31, false), (44, false), (56, false), (67, true), (68, false)]⟩,
  ⟨878, 880, 44, [(19, true), (31, false), (56, false), (67, true), (68, false)]⟩,
  ⟨810, 881, 68, [(19, true), (31, false), (56, false), (67, true)]⟩,
  ⟨865, 882, 56, [(19, true), (31, false), (67, true)]⟩,
  ⟨104, 347, 30, [(7, false), (19, false), (31, false), (42, false)]⟩,
  ⟨827, 884, 7, [(19, false), (31, false), (42, false), (67, true)]⟩,
  ⟨883, 885, 19, [(31, false), (42, false), (67, true)]⟩,
  ⟨863, 886, 31, [(42, false), (67, true)]⟩,
  ⟨887, 140, 67, [(42, false), (66, true)]⟩,
  ⟨838, 888, 42, [(53, false), (54, true), (66, true)]⟩,
  ⟨57, 738, 56, [(43, true), (44, true), (55, false), (68, true)]⟩,
  ⟨844, 117, 31, [(8, false), (20, false), (32, false), (43, true), (44, false)]⟩,
  ⟨752, 891, 8, [(20, false), (32, false), (43, true), (44, false), (68, true)]⟩,
  ⟨808, 892, 20, [(32, false), (43, true), (44, false), (68, true)]⟩,
  ⟨842, 893, 32, [(43, true), (44, false), (68, true)]⟩,
  ⟨890, 894, 44, [(43, true), (55, false), (68, true)]⟩,
  ⟨895, 141, 68, [(43, true), (55, false), (67, true)]⟩,
  ⟨198, 896, 55, [(43, true), (54, false), (67, true)]⟩,
  ⟨116, 884, 42, [(7, false), (19, false), (31, false), (43, false), (54, false)]⟩,
  ⟨827, 898, 7, [(19, false), (31, false), (43, false), (54, false), (67, true)]⟩,
  ⟨883, 899, 19, [(31, false), (43, false), (54, false), (67, true)]⟩,
  ⟨862, 900, 31, [(43, false), (54, false), (67, true)]⟩,
  ⟨897, 901, 43, [(54, false), (67, true)]⟩,
  ⟨902, 140, 67, [(54, false), (66, true)]⟩,
  ⟨889, 903, 54, [(53, false), (66, true)]⟩,
  ⟨904, 139, 66, [(53, false), (65, true)]⟩,
  ⟨195, 765, 30, [(17, false), (41, true), (42, false)]⟩,
  ⟨764, 906, 42, [(17, false), (41, true), (54, false)]⟩,
  ⟨55, 907, 54, [(17, false), (41, true), (53, false)]⟩,
  ⟨138, 126, 64, [(52, true), (53, false), (65, false)]⟩,
  ⟨909, 406, 52, [(28, true), (29, false), (41, false), (53, false), (65, false)]⟩,
  ⟨231, 910, 29, [(17, false), (28, true), (41, false), (53, false), (65, false)]⟩,
  ⟨908, 911, 41, [(17, false), (28, true), (53, false), (65, false)]⟩,
  ⟨905, 912, 65, [(17, false), (28, true), (53, false)]⟩,
  ⟨769, 913, 53, [(17, false), (28, true)]⟩,
  ⟨18, 914, 17, [(16, false), (28, true)]⟩,
  ⟨155, 915, 16, [(15, false), (28, true)]⟩,
  ⟨309, 759, 18, [(29, false), (30, true), (54, true)]⟩,
  ⟨772, 528, 31, [(19, true), (30, false), (43, true), (54, true)]⟩,
  ⟨918, 694, 43, [(19, true), (30, false), (54, true), (55, true)]⟩,
  ⟨720, 347, 7, [(19, false), (30, false), (55, true)]⟩,
  ⟨919, 920, 19, [(30, false), (54, true), (55, true)]⟩,
  ⟨755, 347, 7, [(19, false), (30, false), (55, false), (67, true)]⟩,
  ⟨781, 922, 19, [(30, false), (55, false), (67, true)]⟩,
  ⟨923, 757, 67, [(30, false), (54, true), (55, false)]⟩,
  ⟨921, 924, 55, [(30, false), (54, true)]⟩,
  ⟨917, 925, 30, [(29, false), (54, true)]⟩,
  ⟨115, 127, 41, [(29, false), (42, false), (53, true), (54, false)]⟩,
  ⟨353, 927, 42, [(29, false), (53, true), (54, false)]⟩,
  ⟨926, 928, 54, [(29, false), (53, true)]⟩,
  ⟨909, 114, 52, [(40, true), (41, false), (53, false), (65, false)]⟩,
  ⟨355, 930, 41, [(29, false), (40, true), (53, false), (65, false)]⟩,
  ⟨905, 931, 65, [(29, false), (40, true), (53, false)]⟩,
  ⟨929, 932, 53, [(29, false), (40, true)]⟩,
  ⟨30, 933, 29, [(28, false), (40, true)]⟩,
  ⟨916, 934, 28, [(15, false), (40, true)]⟩,
  ⟨770, 759, 18, [(30, true), (41, false), (42, true), (54, true)]⟩,
  ⟨936, 925, 30, [(41, false), (42, true), (54, true)]⟩,
  ⟨859, 129, 56, [(31, true), (43, false), (55, true)]⟩,
  ⟨44, 938, 43, [(31, true), (42, false), (54, true), (55, true)]⟩,
  ⟨878, 879, 44, [(19, true), (31, false), (55, true), (56, false)]⟩,
  ⟨865, 940, 56, [(19, true), (31, false), (55, true)]⟩,
  ⟨720, 884, 7, [(19, false), (31, false), (42, false), (55, true)]⟩,
  ⟨941, 942, 19, [(31, false), (42, false), (55, true)]⟩,
  ⟨939, 943, 31, [(42, false), (54, true), (55, true)]⟩,
  ⟨887, 757, 67, [(42, false), (54, true), (55, false)]⟩,
  ⟨944, 945, 55, [(42, false), (54, true)]⟩,
  ⟨937, 946, 42, [(41, false), (54, true)]⟩,
  ⟨947, 127, 54, [(41, false), (53, true)]⟩,
  ⟨905, 909, 65, [(52, true), (53, false)]⟩,
  ⟨948, 949, 53, [(41, false), (52, true)]⟩,
  ⟨42, 950, 41, [(40, false), (52, true)]⟩,
  ⟨935, 951, 40, [(15, false), (52, true)]⟩,
  ⟨388, 125, 39, [(15, false), (28, false), (40, false), (51, true), (52, false)]⟩,
  ⟨916, 953, 28, [(15, false), (40, false), (51, true), (52, false)]⟩,
  ⟨935, 954, 40, [(15, false), (51, true), (52, false)]⟩,
  ⟨952, 955, 52, [(15, false), (51, true)]⟩,
  ⟨41, 404, 27, [(16, true), (28, true), (39, false), (40, true)]⟩,
  ⟨53, 957, 39, [(16, true), (28, true), (40, true), (51, false), (52, true)]⟩,
  ⟨54, 66, 64, [(52, false), (53, true), (65, true)]⟩,
  ⟨959, 905, 53, [(52, false), (65, true)]⟩,
  ⟨960, 138, 65, [(52, false), (64, true)]⟩,
  ⟨958, 961, 52, [(16, true), (28, true), (40, true), (51, false), (64, true)]⟩,
  ⟨962, 915, 16, [(28, true), (40, true), (51, false), (64, true)]⟩,
  ⟨963, 934, 28, [(40, true), (51, false), (64, true)]⟩,
  ⟨905, 138, 65, [(53, false), (64, true)]⟩,
  ⟨361, 965, 53, [(40, false), (41, true), (64, true)]⟩,
  ⟨948, 965, 53, [(41, false), (64, true)]⟩,
  ⟨966, 967, 41, [(40, false), (64, true)]⟩,
  ⟨964, 968, 40, [(51, false), (64, true)]⟩,
  ⟨969, 137, 64, [(51, false), (63, true)]⟩,
  ⟨916, 388, 28, [(15, false), (39, true), (40, false)]⟩,
  ⟨935, 971, 40, [(15, false), (39, true)]⟩,
  ⟨916, 101, 28, [(15, false), (27, true)]⟩,
  ⟨451, 399, 50, [(26, true), (27, false), (39, false), (51, false), (63, false)]⟩,
  ⟨973, 974, 27, [(15, false), (26, true), (39, false), (51, false), (63, false)]⟩,
  ⟨972, 975, 39, [(15, false), (26, true), (51, false), (63, false)]⟩,
  ⟨970, 976, 63, [(15, false), (26, true), (51, false)]⟩,
  ⟨956, 977, 51, [(15, false), (26, true)]⟩,
  ⟨153, 978, 15, [(2, false), (26, true)]⟩,
  ⟨979, 228, 26, [(2, false), (13, true)]⟩,
  ⟨3, 980, 2, [(1, false), (13, true)]⟩,
  ⟨147, 981, 1, [(13, true), (24, true)]⟩,
  ⟨16, 978, 15, [(14, false), (26, true)]⟩,
  ⟨254, 983, 14, [(2, true), (13, false), (26, true)]⟩,
  ⟨984, 979, 2, [(13, false), (26, true)]⟩,
  ⟨404, 915, 16, [(27, false), (28, true)]⟩,
  ⟨986, 934, 28, [(27, false), (40, true)]⟩,
  ⟨987, 951, 40, [(27, false), (52, true)]⟩,
  ⟨113, 125, 39, [(27, false), (40, false), (51, true), (52, false)]⟩,
  ⟨987, 989, 40, [(27, false), (51, true), (52, false)]⟩,
  ⟨988, 990, 52, [(27, false), (51, true)]⟩,
  ⟨987, 113, 40, [(27, false), (39, true)]⟩,
  ⟨451, 112, 50, [(38, true), (39, false), (51, false), (63, false)]⟩,
  ⟨992, 993, 39, [(27, false), (38, true), (51, false), (63, false)]⟩,
  ⟨970, 994, 63, [(27, false), (38, true), (51, false)]⟩,
  ⟨991, 995, 51, [(27, false), (38, true)]⟩,
  ⟨28, 996, 27, [(26, false), (38, true)]⟩,
  ⟨997, 548, 38, [(13, false), (26, false), (37, true)]⟩,
  ⟨985, 998, 26, [(13, false), (37, true)]⟩,
  ⟨985, 99, 26, [(13, false), (25, true)]⟩,
  ⟨39, 615, 25, [(2, true), (14, true), (26, true), (37, false), (38, true)]⟩,
  ⟨957, 915, 16, [(28, true), (39, false), (40, true)]⟩,
  ⟨1002, 934, 28, [(39, false), (40, true)]⟩,
  ⟨1003, 951, 40, [(39, false), (52, true)]⟩,
  ⟨1004, 125, 52, [(39, false), (51, true)]⟩,
  ⟨40, 1005, 39, [(38, false), (50, true), (51, true)]⟩,
  ⟨970, 451, 63, [(50, true), (51, false)]⟩,
  ⟨1006, 1007, 51, [(38, false), (50, true)]⟩,
  ⟨1001, 1008, 38, [(2, true), (14, true), (26, true), (37, false), (50, true)]⟩,
  ⟨28, 40, 38, [(26, false), (27, true), (39, true), (50, true)]⟩,
  ⟨1010, 992, 27, [(26, false), (39, true), (50, true)]⟩,
  ⟨1011, 1005, 39, [(26, false), (50, true), (51, true)]⟩,
  ⟨1012, 1007, 51, [(26, false), (50, true)]⟩,
  ⟨1009, 1013, 26, [(2, true), (14, true), (37, false), (50, true)]⟩,
  ⟨16, 28, 26, [(14, false), (15, true), (27, true), (38, true)]⟩,
  ⟨1015, 40, 38, [(14, false), (15, true), (27, true), (39, true), (50, true)]⟩,
  ⟨1016, 973, 15, [(14, false), (27, true), (39, true), (50, true)]⟩,
  ⟨1017, 992, 27, [(14, false), (39, true), (50, true)]⟩,
  ⟨1018, 1005, 39, [(14, false), (50, true), (51, true)]⟩,
  ⟨1019, 1007, 51, [(14, false), (50, true)]⟩,
  ⟨1014, 1020, 14, [(2, true), (37, false), (50, true)]⟩,
  ⟨153, 28, 26, [(2, false), (15, true), (27, true), (38, true)]⟩,
  ⟨1022, 40, 38, [(2, false), (15, true), (27, true), (39, true), (50, true)]⟩,
  ⟨1023, 973, 15, [(2, false), (27, true), (39, true), (50, true)]⟩,
  ⟨1024, 992, 27, [(2, false), (39, true), (50, true)]⟩,
  ⟨1025, 1005, 39, [(2, false), (50, true), (51, true)]⟩,
  ⟨1026, 1007, 51, [(2, false), (50, true)]⟩,
  ⟨1021, 1027, 2, [(37, false), (50, true)]⟩,
  ⟨970, 136, 63, [(51, false), (62, true)]⟩,
  ⟨52, 1029, 51, [(50, false), (62, true)]⟩,
  ⟨1030, 461, 62, [(37, false), (50, false), (61, true)]⟩,
  ⟨1028, 1031, 50, [(37, false), (61, true)]⟩,
  ⟨1028, 123, 50, [(37, false), (49, true)]⟩,
  ⟨250, 581, 48, [(24, true), (25, false), (37, false), (49, false), (61, false)]⟩,
  ⟨1033, 1034, 49, [(24, true), (25, false), (37, false), (61, false)]⟩,
  ⟨1032, 1035, 61, [(24, true), (25, false), (37, false)]⟩,
  ⟨1000, 1036, 25, [(13, false), (24, true), (37, false)]⟩,
  ⟨999, 1037, 37, [(13, false), (24, true)]⟩,
  ⟨982, 1038, 13, [(24, true)]⟩,
  ⟨146, 981, 1, [(12, true), (13, true)]⟩,
  ⟨1034, 168, 24, [(12, true), (25, false), (37, false), (49, false), (61, false)]⟩,
  ⟨1033, 1041, 49, [(12, true), (25, false), (37, false), (61, false)]⟩,
  ⟨1032, 1042, 61, [(12, true), (25, false), (37, false)]⟩,
  ⟨1000, 1043, 25, [(12, true), (13, false), (37, false)]⟩,
  ⟨999, 1044, 37, [(12, true), (13, false)]⟩,
  ⟨1040, 1045, 13, [(12, true)]⟩,
  ⟨1046, 569, 12, [(24, false), (35, true)]⟩,
  ⟨1039, 1047, 24, [(35, true)]⟩,
  ⟨608, 981, 1, [(13, true), (25, true), (36, true)]⟩,
  ⟨1049, 1000, 13, [(25, true), (36, true)]⟩,
  ⟨615, 983, 14, [(2, true), (25, false), (26, true)]⟩,
  ⟨1051, 979, 2, [(25, false), (26, true)]⟩,
  ⟨997, 111, 38, [(25, false), (26, false), (37, true)]⟩,
  ⟨1052, 1053, 26, [(25, false), (37, true)]⟩,
  ⟨1050, 1054, 25, [(36, true), (37, true)]⟩,
  ⟨250, 110, 48, [(36, true), (37, false), (49, false), (61, false)]⟩,
  ⟨1033, 1056, 49, [(36, true), (37, false), (61, false)]⟩,
  ⟨1032, 1057, 61, [(36, true), (37, false)]⟩,
  ⟨1055, 1058, 37, [(36, true)]⟩,
  ⟨608, 38, 36, [(1, true), (13, true), (25, true), (37, true), (48, true)]⟩,
  ⟨1060, 981, 1, [(13, true), (25, true), (37, true), (48, true)]⟩,
  ⟨1061, 1000, 13, [(25, true), (37, true), (48, true)]⟩,
  ⟨1062, 1054, 25, [(37, true), (48, true)]⟩,
  ⟨1033, 250, 49, [(37, false), (48, true), (61, false)]⟩,
  ⟨1032, 1064, 61, [(37, false), (48, true)]⟩,
  ⟨1063, 1065, 37, [(48, true)]⟩,
  ⟨538, 1008, 38, [(13, true), (26, true), (49, false), (50, true)]⟩,
  ⟨1067, 1013, 26, [(13, true), (49, false), (50, true)]⟩,
  ⟨254, 1020, 14, [(2, true), (13, false), (50, true)]⟩,
  ⟨1069, 1027, 2, [(13, false), (50, true)]⟩,
  ⟨1068, 1070, 13, [(49, false), (50, true)]⟩,
  ⟨1030, 135, 62, [(49, false), (50, false), (61, true)]⟩,
  ⟨1071, 1072, 50, [(49, false), (61, true)]⟩,
  ⟨178, 1073, 49, [(48, false), (61, true)]⟩,
  ⟨1066, 1074, 48, [(61, true)]⟩,
  ⟨1075, 134, 61, [(60, true)]⟩,
  ⟨1066, 659, 48, [(35, false), (36, false), (60, false), (71, true)]⟩,
  ⟨1076, 1077, 60, [(35, false), (36, false), (71, true)]⟩,
  ⟨1059, 1078, 36, [(35, false), (71, true)]⟩,
  ⟨1048, 1079, 35, [(71, true)]⟩,
  ⟨626, 133, 47, [(12, false), (24, false), (36, false), (48, false), (59, true)]⟩,
  ⟨1066, 1081, 48, [(12, false), (24, false), (36, false), (59, true)]⟩,
  ⟨1059, 1082, 36, [(12, false), (24, false), (59, true)]⟩,
  ⟨1046, 1083, 12, [(24, false), (59, true)]⟩,
  ⟨1039, 1084, 24, [(59, true)]⟩,
  ⟨1085, 589, 59, [(58, true), (71, false)]⟩,
  ⟨1080, 1086, 71, [(58, true)]⟩,
  ⟨1059, 626, 36, [(12, false), (24, false), (47, true)]⟩,
  ⟨1046, 1088, 12, [(24, false), (47, true)]⟩,
  ⟨1039, 1089, 24, [(47, true)]⟩,
  ⟨1046, 171, 12, [(23, true)]⟩,
  ⟨108, 96, 34, [(22, true), (23, false), (35, false), (46, false)]⟩,
  ⟨120, 1092, 46, [(22, true), (23, false), (35, false), (47, false), (58, false)]⟩,
  ⟨1091, 1093, 23, [(22, true), (35, false), (47, false), (58, false)]⟩,
  ⟨1048, 1094, 35, [(22, true), (47, false), (58, false)]⟩,
  ⟨1090, 1095, 47, [(22, true), (58, false)]⟩,
  ⟨1087, 1096, 58, [(22, true)]⟩,
  ⟨589, 727, 58, [(34, true), (35, false), (47, false), (59, false), (71, false)]⟩,
  ⟨1048, 1098, 35, [(34, true), (47, false), (59, false), (71, false)]⟩,
  ⟨1090, 1099, 47, [(34, true), (59, false), (71, false)]⟩,
  ⟨1085, 1100, 59, [(34, true), (71, false)]⟩,
  ⟨1080, 1101, 71, [(34, true)]⟩,
  ⟨1102, 601, 34, [(22, false), (33, true)]⟩,
  ⟨1097, 1103, 22, [(33, true)]⟩,
  ⟨1090, 666, 47, [(46, true), (59, false), (71, false)]⟩,
  ⟨1085, 1105, 59, [(46, true), (71, false)]⟩,
  ⟨1080, 1106, 71, [(46, true)]⟩,
  ⟨1080, 144, 71, [(70, true)]⟩,
  ⟨1108, 504, 70, [(33, false), (46, false), (58, false), (69, true)]⟩,
  ⟨1087, 1109, 58, [(33, false), (46, false), (69, true)]⟩,
  ⟨1107, 1110, 46, [(33, false), (69, true)]⟩,
  ⟨1104, 1111, 33, [(69, true)]⟩,
  ⟨730, 131, 45, [(22, false), (34, false), (46, false), (57, true), (58, false)]⟩,
  ⟨1087, 1113, 58, [(22, false), (34, false), (46, false), (57, true)]⟩,
  ⟨1107, 1114, 46, [(22, false), (34, false), (57, true)]⟩,
  ⟨1102, 1115, 34, [(22, false), (57, true)]⟩,
  ⟨1097, 1116, 22, [(57, true)]⟩,
  ⟨1117, 508, 57, [(56, true), (69, false)]⟩,
  ⟨1112, 1118, 69, [(56, true)]⟩,
  ⟨1107, 730, 46, [(22, false), (34, false), (45, true)]⟩,
  ⟨1102, 1120, 34, [(22, false), (45, true)]⟩,
  ⟨1097, 1121, 22, [(45, true)]⟩,
  ⟨1097, 312, 22, [(21, true)]⟩,
  ⟨1123, 817, 21, [(8, true), (33, false), (45, false), (56, false)]⟩,
  ⟨1104, 1124, 33, [(8, true), (45, false), (56, false)]⟩,
  ⟨1122, 1125, 45, [(8, true), (56, false)]⟩,
  ⟨1119, 1126, 56, [(8, true)]⟩,
  ⟨118, 650, 44, [(20, true), (21, false), (33, false), (45, false), (56, false)]⟩,
  ⟨1123, 1128, 21, [(20, true), (33, false), (45, false), (56, false)]⟩,
  ⟨1104, 1129, 33, [(20, true), (45, false), (56, false)]⟩,
  ⟨1122, 1130, 45, [(20, true), (56, false)]⟩,
  ⟨1119, 1131, 56, [(20, true)]⟩,
  ⟨1132, 321, 20, [(8, false), (19, true)]⟩,
  ⟨1127, 1133, 8, [(19, true)]⟩,
  ⟨508, 784, 56, [(32, true), (33, false), (45, false), (57, false), (69, false)]⟩,
  ⟨1104, 1135, 33, [(32, true), (45, false), (57, false), (69, false)]⟩,
  ⟨1122, 1136, 45, [(32, true), (57, false), (69, false)]⟩,
  ⟨1117, 1137, 57, [(32, true), (69, false)]⟩,
  ⟨1112, 1138, 69, [(32, true)]⟩,
  ⟨1122, 509, 45, [(44, true), (57, false), (69, false)]⟩,
  ⟨1117, 1140, 57, [(44, true), (69, false)]⟩,
  ⟨1112, 1141, 69, [(44, true)]⟩,
  ⟨1119, 716, 56, [(19, false), (32, false), (44, false), (55, true)]⟩,
  ⟨1142, 1143, 44, [(19, false), (32, false), (55, true)]⟩,
  ⟨1139, 1144, 32, [(19, false), (55, true)]⟩,
  ⟨1134, 1145, 19, [(55, true)]⟩,
  ⟨1142, 891, 44, [(8, false), (20, false), (32, false), (43, true)]⟩,
  ⟨1139, 1147, 32, [(8, false), (20, false), (43, true)]⟩,
  ⟨1132, 1148, 20, [(8, false), (43, true)]⟩,
  ⟨1127, 1149, 8, [(43, true)]⟩,
  ⟨1139, 844, 32, [(8, false), (20, false), (31, true)]⟩,
  ⟨1132, 1151, 20, [(8, false), (31, true)]⟩,
  ⟨1127, 1152, 8, [(31, true)]⟩,
  ⟨63, 610, 49, [(25, true), (38, true), (50, true), (61, false), (62, true)]⟩,
  ⟨1154, 1030, 50, [(25, true), (38, true), (61, false), (62, true)]⟩,
  ⟨424, 1005, 39, [(38, false), (51, true), (62, true)]⟩,
  ⟨1156, 1029, 51, [(38, false), (62, true)]⟩,
  ⟨1155, 1157, 38, [(25, true), (61, false), (62, true)]⟩,
  ⟨1010, 52, 50, [(26, false), (27, true), (39, true), (51, true), (62, true)]⟩,
  ⟨1159, 992, 27, [(26, false), (39, true), (51, true), (62, true)]⟩,
  ⟨1160, 1005, 39, [(26, false), (51, true), (62, true)]⟩,
  ⟨1161, 1029, 51, [(26, false), (62, true)]⟩,
  ⟨615, 1162, 26, [(2, true), (14, true), (25, false), (62, true)]⟩,
  ⟨1019, 1029, 51, [(14, false), (50, true), (62, true)]⟩,
  ⟨1164, 1030, 50, [(14, false), (62, true)]⟩,
  ⟨1163, 1165, 14, [(2, true), (25, false), (62, true)]⟩,
  ⟨1026, 1029, 51, [(2, false), (50, true), (62, true)]⟩,
  ⟨1167, 1030, 50, [(2, false), (62, true)]⟩,
  ⟨1166, 1168, 2, [(25, false), (62, true)]⟩,
  ⟨1158, 1169, 25, [(61, false), (62, true)]⟩,
  ⟨1075, 1170, 61, [(62, true)]⟩,
  ⟨1171, 64, 62, [(63, true)]⟩,
  ⟨65, 426, 51, [(27, true), (40, true), (52, true), (63, false), (64, true)]⟩,
  ⟨1173, 961, 52, [(27, true), (40, true), (63, false), (64, true)]⟩,
  ⟨1174, 986, 27, [(28, true), (40, true), (63, false), (64, true)]⟩,
  ⟨1175, 934, 28, [(40, true), (63, false), (64, true)]⟩,
  ⟨1176, 968, 40, [(63, false), (64, true)]⟩,
  ⟨1172, 1177, 63, [(64, true)]⟩,
  ⟨1178, 66, 64, [(65, true)]⟩,
  ⟨67, 181, 53, [(29, true), (42, true), (54, true), (65, false), (66, true)]⟩,
  ⟨309, 830, 18, [(29, false), (30, true), (66, true)]⟩,
  ⟨1181, 837, 30, [(29, false), (66, true)]⟩,
  ⟨1180, 1182, 29, [(42, true), (54, true), (65, false), (66, true)]⟩,
  ⟨1183, 888, 42, [(54, true), (65, false), (66, true)]⟩,
  ⟨1184, 903, 54, [(65, false), (66, true)]⟩,
  ⟨1179, 1185, 65, [(66, true)]⟩,
  ⟨128, 302, 54, [(30, true), (31, false), (43, false), (55, false), (66, false)]⟩,
  ⟨1186, 1187, 66, [(30, true), (31, false), (43, false), (55, false)]⟩,
  ⟨1153, 1188, 31, [(30, true), (43, false), (55, false)]⟩,
  ⟨1150, 1189, 43, [(30, true), (55, false)]⟩,
  ⟨1146, 1190, 55, [(30, true)]⟩,
  ⟨1127, 81, 8, [(7, true)]⟩,
  ⟨1192, 347, 7, [(19, false), (30, false)]⟩,
  ⟨1134, 1193, 19, [(30, false)]⟩,
  ⟨1191, 1194, 30, []⟩
]

private theorem cert_ok :
    runSteps 11 5 (loadInit 11 (ClsRaw (RingList 6 12) 0 6) 0 CTree.empty)
      (ClsRaw (RingList 6 12) 0 6).length certSteps = true := by
  decide +kernel

private theorem prove_empty (R : Finset (ℕ × Bool) → Prop)
    (hF : ∀ D ∈ (([{(0, true)}, {(6, false)}] : List (Finset (ℕ × Bool))) ++
      (List.range (RingList 6 12).length).map (fun v => (insert (v, false) (((RingList 6 12).getD v []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
      (List.range (RingList 6 12).length).map (fun v => (insert (v, true) (((RingList 6 12).getD v []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))), R D)
    (hRes : ∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ 5 →
      R (C1.erase (x, true) ∪ C2.erase (x, false))) :
    R ∅ := by
  have hinit : ∀ c ∈ ClsRaw (RingList 6 12) 0 6, R c.toFinset := by
    intro c hc
    apply hF
    rw [← ClsRaw_map_toFinset]
    exact List.mem_map_of_mem hc
  have htree := loadInit_valid 11 R (ClsRaw (RingList 6 12) 0 6) 0 CTree.empty
    (CTreeValid_empty 11 R) hinit
  exact runSteps_sound 11 5 R hRes certSteps _ _ htree cert_ok

end PEqualNP.Outside.L_lib_28514_aux

theorem PEqualNP.Outside.L_lib_28514 : (
  ¬ (let Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := fun F w C =>
    ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
      (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
        (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
          (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
        (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
        R (C1.erase (x, true) ∪ C2.erase (x, false))) →
      R C
  let Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
    ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
    (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
    (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))
  let Ring : ℕ → ℕ → List (List ℕ) := fun k m =>
    (List.range (k * m)).map (fun v =>
      ((v / m) * m + (v % m + 1) % m) ::
        ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
         (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))
  ¬ Der (Cls (Ring 6 12) 0 6) 5 ∅)
  ) := by
  intro hnot
  apply hnot
  intro R hF hRes
  exact PEqualNP.Outside.L_lib_28514_aux.prove_empty R hF hRes
