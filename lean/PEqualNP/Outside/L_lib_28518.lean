import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28518_aux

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

private def certSteps_0 : List ResStep :=
[
  ⟨0, 2, 0, [(1, true), (14, true)]⟩,
  ⟨170, 1, 1, [(14, true)]⟩,
  ⟨171, 16, 14, [(15, true), (28, true)]⟩,
  ⟨17, 1, 1, [(15, false), (16, true)]⟩,
  ⟨23, 9, 7, [(8, true), (21, false), (22, true)]⟩,
  ⟨24, 38, 36, [(22, false), (23, true), (37, true), (50, true)]⟩,
  ⟨175, 52, 50, [(22, false), (23, true), (37, true), (51, true), (64, true)]⟩,
  ⟨25, 11, 9, [(10, true), (23, false), (24, true)]⟩,
  ⟨0, 99, 0, [(13, true)]⟩,
  ⟨178, 98, 13, [(12, true), (26, false)]⟩,
  ⟨179, 97, 12, [(11, true), (26, false)]⟩,
  ⟨27, 180, 26, [(11, true), (25, false)]⟩,
  ⟨181, 96, 11, [(10, true), (24, false), (25, false)]⟩,
  ⟨26, 182, 25, [(10, true), (24, false), (38, true)]⟩,
  ⟨183, 123, 38, [(10, true), (23, false), (24, false), (37, true)]⟩,
  ⟨177, 184, 24, [(10, true), (23, false), (37, true)]⟩,
  ⟨185, 95, 10, [(9, true), (23, false), (37, true)]⟩,
  ⟨176, 186, 23, [(9, true), (22, false), (37, true), (51, true), (64, true)]⟩,
  ⟨39, 25, 23, [(9, true), (24, true), (37, false), (38, true)]⟩,
  ⟨183, 95, 10, [(9, true), (24, false), (38, true)]⟩,
  ⟨188, 189, 24, [(9, true), (37, false), (38, true)]⟩,
  ⟨178, 113, 13, [(14, false), (27, true)]⟩,
  ⟨171, 191, 14, [(27, true)]⟩,
  ⟨192, 112, 27, [(26, true), (40, false)]⟩,
  ⟨41, 193, 40, [(25, true), (26, true), (39, false)]⟩,
  ⟨97, 111, 11, [(12, false), (25, true), (26, false)]⟩,
  ⟨179, 195, 12, [(25, true), (26, false)]⟩,
  ⟨194, 196, 26, [(25, true), (39, false)]⟩,
  ⟨40, 197, 39, [(25, true), (38, false), (52, true)]⟩,
  ⟨110, 182, 24, [(10, true), (25, false), (38, false)]⟩,
  ⟨198, 199, 25, [(10, true), (38, false), (52, true)]⟩,
  ⟨200, 95, 10, [(9, true), (38, false), (52, true)]⟩,
  ⟨201, 137, 52, [(9, true), (37, false), (38, false), (51, true)]⟩,
  ⟨190, 202, 38, [(9, true), (37, false), (51, true)]⟩,
  ⟨187, 203, 37, [(9, true), (22, false), (51, true), (64, true)]⟩,
  ⟨53, 188, 37, [(9, true), (24, true), (38, true), (51, false), (52, true)]⟩,
  ⟨197, 110, 25, [(24, true), (38, false), (39, false)]⟩,
  ⟨40, 206, 39, [(24, true), (38, false), (52, true)]⟩,
  ⟨205, 207, 38, [(9, true), (24, true), (51, false), (52, true)]⟩,
  ⟨19, 5, 3, [(4, true), (17, false), (18, true)]⟩,
  ⟨24, 186, 23, [(9, true), (22, false), (36, true), (37, true)]⟩,
  ⟨210, 94, 9, [(8, true), (22, false), (36, true), (37, true)]⟩,
  ⟨211, 122, 37, [(8, true), (22, false), (36, true), (50, false)]⟩,
  ⟨174, 212, 22, [(8, true), (21, false), (36, true), (50, false)]⟩,
  ⟨213, 121, 36, [(8, true), (21, false), (35, true), (50, false)]⟩,
  ⟨214, 93, 8, [(7, true), (21, false), (35, true), (50, false)]⟩,
  ⟨51, 215, 50, [(7, true), (21, false), (35, true), (49, false)]⟩,
  ⟨216, 120, 35, [(7, true), (21, false), (34, true), (48, false), (49, false)]⟩,
  ⟨22, 217, 21, [(7, true), (20, false), (34, true), (48, false), (49, false)]⟩,
  ⟨218, 92, 7, [(6, true), (20, false), (34, true), (48, false), (49, false)]⟩,
  ⟨50, 219, 49, [(6, true), (20, false), (34, true), (48, false), (62, true)]⟩,
  ⟨220, 91, 6, [(5, true), (20, false), (34, true), (48, false), (62, true)]⟩,
  ⟨21, 221, 20, [(5, true), (19, false), (34, true), (48, false), (62, true)]⟩,
  ⟨222, 119, 34, [(5, true), (19, false), (33, true), (48, false), (62, true)]⟩,
  ⟨49, 223, 48, [(5, true), (19, false), (33, true), (47, false), (62, true)]⟩,
  ⟨224, 147, 62, [(5, true), (19, false), (33, true), (47, false), (61, true)]⟩,
  ⟨63, 49, 47, [(33, true), (48, true), (61, false), (62, true)]⟩,
  ⟨226, 223, 48, [(5, true), (19, false), (33, true), (61, false), (62, true)]⟩,
  ⟨65, 51, 49, [(35, true), (50, true), (63, false), (64, true)]⟩,
  ⟨186, 94, 9, [(8, true), (22, false), (23, false), (37, true)]⟩,
  ⟨175, 229, 23, [(8, true), (22, false), (37, true), (50, true)]⟩,
  ⟨203, 94, 9, [(8, true), (22, false), (37, false), (51, true)]⟩,
  ⟨231, 136, 51, [(8, true), (22, false), (37, false), (50, true), (64, false)]⟩,
  ⟨230, 232, 37, [(8, true), (22, false), (50, true), (64, false)]⟩,
  ⟨174, 233, 22, [(8, true), (21, false), (50, true), (64, false)]⟩,
  ⟨234, 93, 8, [(7, true), (21, false), (50, true), (64, false)]⟩,
  ⟨228, 235, 64, [(7, true), (21, false), (35, true), (50, true), (63, false)]⟩,
  ⟨236, 215, 50, [(7, true), (21, false), (35, true), (63, false)]⟩,
  ⟨22, 237, 21, [(7, true), (20, false), (34, true), (35, true), (63, false)]⟩,
  ⟨37, 23, 21, [(7, true), (22, true), (35, false), (36, true)]⟩,
  ⟨197, 182, 25, [(10, true), (24, false), (39, false)]⟩,
  ⟨40, 240, 39, [(10, true), (24, false), (38, false), (52, true)]⟩,
  ⟨95, 109, 9, [(10, false), (23, true), (24, false)]⟩,
  ⟨241, 242, 10, [(23, true), (24, false), (38, false), (52, true)]⟩,
  ⟨207, 243, 24, [(23, true), (38, false), (52, true)]⟩,
  ⟨39, 244, 38, [(23, true), (37, false), (52, true)]⟩,
  ⟨245, 137, 52, [(23, true), (37, false), (51, true)]⟩,
  ⟨246, 108, 23, [(22, true), (36, false), (37, false), (51, true)]⟩,
  ⟨38, 247, 37, [(22, true), (36, false), (50, true), (51, true)]⟩,
  ⟨248, 136, 51, [(22, true), (36, false), (50, true), (64, false)]⟩,
  ⟨239, 249, 36, [(7, true), (22, true), (35, false), (50, true), (64, false)]⟩,
  ⟨233, 93, 8, [(7, true), (22, false), (50, true), (64, false)]⟩,
  ⟨250, 251, 22, [(7, true), (35, false), (50, true), (64, false)]⟩,
  ⟨252, 135, 50, [(7, true), (35, false), (49, true), (64, false)]⟩,
  ⟨65, 253, 64, [(7, true), (35, false), (49, true), (63, false)]⟩,
  ⟨134, 120, 48, [(34, true), (35, false), (49, false), (62, false)]⟩,
  ⟨254, 255, 49, [(7, true), (34, true), (35, false), (62, false), (63, false)]⟩,
  ⟨238, 256, 35, [(7, true), (20, false), (34, true), (62, false), (63, false)]⟩,
  ⟨64, 257, 63, [(7, true), (20, false), (34, true), (62, false), (76, true)]⟩,
  ⟨258, 92, 7, [(6, true), (20, false), (34, true), (62, false), (76, true)]⟩,
  ⟨259, 91, 6, [(5, true), (20, false), (34, true), (62, false), (76, true)]⟩,
  ⟨21, 260, 20, [(5, true), (19, false), (34, true), (62, false), (76, true)]⟩,
  ⟨261, 119, 34, [(5, true), (19, false), (33, true), (62, false), (76, true)]⟩,
  ⟨227, 262, 62, [(5, true), (19, false), (33, true), (61, false), (76, true)]⟩,
  ⟨263, 161, 76, [(5, true), (19, false), (33, true), (61, false), (75, true)]⟩,
  ⟨160, 146, 74, [(60, true), (61, false), (75, false)]⟩,
  ⟨264, 265, 75, [(5, true), (19, false), (33, true), (60, true), (61, false)]⟩,
  ⟨225, 266, 61, [(5, true), (19, false), (33, true), (47, false), (60, true)]⟩,
  ⟨48, 267, 47, [(5, true), (19, false), (33, true), (46, false), (60, true)]⟩,
  ⟨268, 118, 33, [(5, true), (19, false), (32, true), (46, false), (60, true)]⟩,
  ⟨20, 269, 19, [(5, true), (18, false), (32, true), (46, false), (60, true)]⟩,
  ⟨270, 90, 5, [(4, true), (18, false), (32, true), (46, false), (60, true)]⟩,
  ⟨209, 271, 18, [(4, true), (17, false), (32, true), (46, false), (60, true)]⟩,
  ⟨272, 117, 32, [(4, true), (17, false), (31, true), (46, false), (60, true)]⟩,
  ⟨47, 273, 46, [(4, true), (17, false), (31, true), (45, false), (60, true)]⟩,
  ⟨274, 89, 4, [(3, true), (17, false), (31, true), (45, false), (60, true)]⟩,
  ⟨275, 145, 60, [(3, true), (17, false), (31, true), (45, false), (59, true)]⟩,
  ⟨87, 1, 1, [(2, false)]⟩,
  ⟨88, 277, 2, [(3, false), (16, false)]⟩,
  ⟨276, 278, 3, [(16, false), (17, false), (31, true), (45, false), (59, true)]⟩,
  ⟨18, 279, 17, [(16, false), (30, true), (31, true), (45, false), (59, true)]⟩,
  ⟨280, 116, 31, [(16, false), (30, true), (44, false), (45, false), (59, true)]⟩,
  ⟨46, 281, 45, [(16, false), (30, true), (44, false), (58, true), (59, true)]⟩,
  ⟨62, 76, 74, [(60, false), (61, true), (75, true)]⟩,
  ⟨283, 264, 61, [(5, true), (19, false), (33, true), (60, false), (75, true)]⟩,
  ⟨284, 160, 75, [(5, true), (19, false), (33, true), (60, false), (74, true)]⟩,
  ⟨35, 21, 19, [(5, true), (20, true), (33, false), (34, true)]⟩,
  ⟨286, 260, 20, [(5, true), (33, false), (34, true), (62, false), (76, true)]⟩,
  ⟨37, 249, 36, [(21, true), (22, true), (35, false), (50, true), (64, false)]⟩,
  ⟨93, 107, 7, [(8, false), (21, true), (22, false)]⟩,
  ⟨233, 289, 8, [(21, true), (22, false), (50, true), (64, false)]⟩,
  ⟨288, 290, 22, [(21, true), (35, false), (50, true), (64, false)]⟩,
  ⟨291, 135, 50, [(21, true), (35, false), (49, true), (64, false)]⟩,
  ⟨65, 292, 64, [(21, true), (35, false), (49, true), (63, false)]⟩,
  ⟨64, 293, 63, [(21, true), (35, false), (49, true), (62, false), (76, true)]⟩,
  ⟨294, 134, 49, [(21, true), (35, false), (48, true), (62, false), (76, true)]⟩,
  ⟨36, 295, 35, [(21, true), (34, false), (48, true), (62, false), (76, true)]⟩,
  ⟨296, 106, 21, [(20, true), (34, false), (48, true), (62, false), (76, true)]⟩,
  ⟨22, 36, 34, [(20, false), (21, true), (35, true), (48, true)]⟩,
  ⟨298, 237, 21, [(7, true), (20, false), (35, true), (48, true), (63, false)]⟩,
  ⟨254, 134, 49, [(7, true), (35, false), (48, true), (62, false), (63, false)]⟩,
  ⟨299, 300, 35, [(7, true), (20, false), (48, true), (62, false), (63, false)]⟩,
  ⟨64, 301, 63, [(7, true), (20, false), (48, true), (62, false), (76, true)]⟩,
  ⟨302, 92, 7, [(6, true), (20, false), (48, true), (62, false), (76, true)]⟩,
  ⟨303, 91, 6, [(5, true), (20, false), (48, true), (62, false), (76, true)]⟩,
  ⟨297, 304, 20, [(5, true), (34, false), (48, true), (62, false), (76, true)]⟩,
  ⟨287, 305, 34, [(5, true), (33, false), (48, true), (62, false), (76, true)]⟩,
  ⟨306, 133, 48, [(5, true), (33, false), (47, true), (62, false), (76, true)]⟩,
  ⟨63, 307, 62, [(5, true), (33, false), (47, true), (61, false), (76, true)]⟩,
  ⟨308, 161, 76, [(5, true), (33, false), (47, true), (61, false), (75, true)]⟩,
  ⟨283, 309, 61, [(5, true), (33, false), (47, true), (60, false), (75, true)]⟩,
  ⟨132, 118, 46, [(32, true), (33, false), (47, false), (60, false)]⟩,
  ⟨310, 311, 47, [(5, true), (32, true), (33, false), (60, false), (75, true)]⟩,
  ⟨312, 160, 75, [(5, true), (32, true), (33, false), (60, false), (74, true)]⟩,
  ⟨285, 313, 33, [(5, true), (19, false), (32, true), (60, false), (74, true)]⟩,
  ⟨20, 314, 19, [(5, true), (18, false), (32, true), (60, false), (74, true)]⟩,
  ⟨315, 90, 5, [(4, true), (18, false), (32, true), (60, false), (74, true)]⟩,
  ⟨316, 89, 4, [(3, true), (18, false), (32, true), (60, false), (74, true)]⟩,
  ⟨19, 317, 18, [(3, true), (17, false), (32, true), (60, false), (74, true)]⟩,
  ⟨318, 117, 32, [(3, true), (17, false), (31, true), (60, false), (74, true)]⟩,
  ⟨33, 19, 17, [(3, true), (18, true), (31, false), (32, true)]⟩,
  ⟨320, 317, 18, [(3, true), (31, false), (32, true), (60, false), (74, true)]⟩,
  ⟨91, 105, 5, [(6, false), (19, true), (20, false)]⟩,
  ⟨303, 322, 6, [(19, true), (20, false), (48, true), (62, false), (76, true)]⟩,
  ⟨297, 323, 20, [(19, true), (34, false), (48, true), (62, false), (76, true)]⟩,
  ⟨35, 324, 34, [(19, true), (33, false), (48, true), (62, false), (76, true)]⟩,
  ⟨325, 133, 48, [(19, true), (33, false), (47, true), (62, false), (76, true)]⟩,
  ⟨63, 326, 62, [(19, true), (33, false), (47, true), (61, false), (76, true)]⟩,
  ⟨327, 161, 76, [(19, true), (33, false), (47, true), (61, false), (75, true)]⟩,
  ⟨283, 328, 61, [(19, true), (33, false), (47, true), (60, false), (75, true)]⟩,
  ⟨329, 132, 47, [(19, true), (33, false), (46, true), (60, false), (75, true)]⟩,
  ⟨330, 160, 75, [(19, true), (33, false), (46, true), (60, false), (74, true)]⟩,
  ⟨34, 331, 33, [(19, true), (32, false), (46, true), (60, false), (74, true)]⟩,
  ⟨332, 104, 19, [(18, true), (32, false), (46, true), (60, false), (74, true)]⟩,
  ⟨20, 34, 32, [(18, false), (19, true), (33, true), (46, true)]⟩,
  ⟨334, 330, 33, [(18, false), (19, true), (46, true), (60, false), (75, true)]⟩,
  ⟨262, 307, 33, [(5, true), (19, false), (47, true), (62, false), (76, true)]⟩,
  ⟨63, 336, 62, [(5, true), (19, false), (47, true), (61, false), (76, true)]⟩,
  ⟨337, 161, 76, [(5, true), (19, false), (47, true), (61, false), (75, true)]⟩,
  ⟨283, 338, 61, [(5, true), (19, false), (47, true), (60, false), (75, true)]⟩,
  ⟨339, 132, 47, [(5, true), (19, false), (46, true), (60, false), (75, true)]⟩,
  ⟨335, 340, 19, [(5, true), (18, false), (46, true), (60, false), (75, true)]⟩,
  ⟨341, 90, 5, [(4, true), (18, false), (46, true), (60, false), (75, true)]⟩,
  ⟨342, 160, 75, [(4, true), (18, false), (46, true), (60, false), (74, true)]⟩,
  ⟨333, 343, 18, [(4, true), (32, false), (46, true), (60, false), (74, true)]⟩,
  ⟨344, 89, 4, [(3, true), (32, false), (46, true), (60, false), (74, true)]⟩,
  ⟨321, 345, 32, [(3, true), (31, false), (46, true), (60, false), (74, true)]⟩,
  ⟨346, 131, 46, [(3, true), (31, false), (45, true), (60, false), (74, true)]⟩,
  ⟨319, 347, 31, [(3, true), (17, false), (45, true), (60, false), (74, true)]⟩,
  ⟨61, 348, 60, [(3, true), (17, false), (45, true), (59, false), (74, true)]⟩,
  ⟨48, 283, 60, [(46, false), (47, true), (61, true), (75, true)]⟩,
  ⟨350, 338, 61, [(5, true), (19, false), (46, false), (47, true), (75, true)]⟩,
  ⟨225, 264, 61, [(5, true), (19, false), (33, true), (47, false), (75, true)]⟩,
  ⟨351, 352, 47, [(5, true), (19, false), (33, true), (46, false), (75, true)]⟩,
  ⟨353, 118, 33, [(5, true), (19, false), (32, true), (46, false), (75, true)]⟩,
  ⟨20, 354, 19, [(5, true), (18, false), (32, true), (46, false), (75, true)]⟩,
  ⟨355, 90, 5, [(4, true), (18, false), (32, true), (46, false), (75, true)]⟩,
  ⟨356, 160, 75, [(4, true), (18, false), (32, true), (46, false), (74, true)]⟩,
  ⟨357, 89, 4, [(3, true), (18, false), (32, true), (46, false), (74, true)]⟩,
  ⟨19, 358, 18, [(3, true), (17, false), (32, true), (46, false), (74, true)]⟩,
  ⟨359, 117, 32, [(3, true), (17, false), (31, true), (46, false), (74, true)]⟩,
  ⟨47, 360, 46, [(3, true), (17, false), (31, true), (45, false), (74, true)]⟩,
  ⟨349, 361, 45, [(3, true), (17, false), (31, true), (59, false), (74, true)]⟩,
  ⟨362, 159, 74, [(3, true), (17, false), (31, true), (59, false), (73, true)]⟩,
  ⟨363, 278, 3, [(16, false), (17, false), (31, true), (59, false), (73, true)]⟩,
  ⟨158, 144, 72, [(58, true), (59, false), (73, false)]⟩,
  ⟨364, 365, 73, [(16, false), (17, false), (31, true), (58, true), (59, false)]⟩,
  ⟨18, 366, 17, [(16, false), (30, true), (31, true), (58, true), (59, false)]⟩,
  ⟨367, 116, 31, [(16, false), (30, true), (44, false), (58, true), (59, false)]⟩,
  ⟨282, 368, 59, [(16, false), (30, true), (44, false), (58, true)]⟩
]

private def certSteps_1 : List ResStep :=
[
  ⟨173, 369, 16, [(15, false), (30, true), (44, false), (58, true)]⟩,
  ⟨370, 115, 30, [(15, false), (29, true), (44, false), (58, true)]⟩,
  ⟨45, 371, 44, [(15, false), (29, true), (43, false), (58, true)]⟩,
  ⟨372, 143, 58, [(15, false), (29, true), (43, false), (57, true)]⟩,
  ⟨172, 373, 15, [(28, true), (29, true), (43, false), (57, true)]⟩,
  ⟨59, 45, 43, [(29, true), (44, true), (57, false), (58, true)]⟩,
  ⟨18, 32, 30, [(16, false), (17, true), (31, true), (44, true)]⟩,
  ⟨60, 74, 72, [(58, false), (59, true), (73, true)]⟩,
  ⟨89, 103, 3, [(4, false), (17, true), (18, false)]⟩,
  ⟨343, 378, 4, [(17, true), (18, false), (46, true), (60, false), (74, true)]⟩,
  ⟨333, 379, 18, [(17, true), (32, false), (46, true), (60, false), (74, true)]⟩,
  ⟨33, 380, 32, [(17, true), (31, false), (46, true), (60, false), (74, true)]⟩,
  ⟨381, 131, 46, [(17, true), (31, false), (45, true), (60, false), (74, true)]⟩,
  ⟨61, 382, 60, [(17, true), (31, false), (45, true), (59, false), (74, true)]⟩,
  ⟨383, 159, 74, [(17, true), (31, false), (45, true), (59, false), (73, true)]⟩,
  ⟨377, 384, 59, [(17, true), (31, false), (45, true), (58, false), (73, true)]⟩,
  ⟨385, 130, 45, [(17, true), (31, false), (44, true), (58, false), (73, true)]⟩,
  ⟨376, 386, 31, [(16, false), (17, true), (44, true), (58, false), (73, true)]⟩,
  ⟨349, 159, 74, [(3, true), (17, false), (45, true), (59, false), (73, true)]⟩,
  ⟨377, 388, 59, [(3, true), (17, false), (45, true), (58, false), (73, true)]⟩,
  ⟨389, 278, 3, [(16, false), (17, false), (45, true), (58, false), (73, true)]⟩,
  ⟨390, 130, 45, [(16, false), (17, false), (44, true), (58, false), (73, true)]⟩,
  ⟨387, 391, 17, [(16, false), (44, true), (58, false), (73, true)]⟩,
  ⟨392, 158, 73, [(16, false), (44, true), (58, false), (72, true)]⟩,
  ⟨173, 393, 16, [(15, false), (44, true), (58, false), (72, true)]⟩,
  ⟨375, 394, 58, [(15, false), (29, true), (44, true), (57, false), (72, true)]⟩,
  ⟨46, 377, 58, [(44, false), (45, true), (59, true), (73, true)]⟩,
  ⟨396, 388, 59, [(3, true), (17, false), (44, false), (45, true), (73, true)]⟩,
  ⟨397, 278, 3, [(16, false), (17, false), (44, false), (45, true), (73, true)]⟩,
  ⟨18, 398, 17, [(16, false), (30, true), (44, false), (45, true), (73, true)]⟩,
  ⟨399, 281, 45, [(16, false), (30, true), (44, false), (59, true), (73, true)]⟩,
  ⟨18, 364, 17, [(16, false), (30, true), (31, true), (59, false), (73, true)]⟩,
  ⟨401, 116, 31, [(16, false), (30, true), (44, false), (59, false), (73, true)]⟩,
  ⟨400, 402, 59, [(16, false), (30, true), (44, false), (73, true)]⟩,
  ⟨403, 158, 73, [(16, false), (30, true), (44, false), (72, true)]⟩,
  ⟨173, 404, 16, [(15, false), (30, true), (44, false), (72, true)]⟩,
  ⟨405, 115, 30, [(15, false), (29, true), (44, false), (72, true)]⟩,
  ⟨395, 406, 44, [(15, false), (29, true), (57, false), (72, true)]⟩,
  ⟨407, 157, 72, [(15, false), (29, true), (57, false), (71, true)]⟩,
  ⟨172, 408, 15, [(28, true), (29, true), (57, false), (71, true)]⟩,
  ⟨156, 142, 70, [(56, true), (57, false), (71, false)]⟩,
  ⟨409, 410, 71, [(28, true), (29, true), (56, true), (57, false)]⟩,
  ⟨374, 411, 57, [(28, true), (29, true), (43, false), (56, true)]⟩,
  ⟨44, 412, 43, [(28, true), (29, true), (42, false), (56, true)]⟩,
  ⟨413, 114, 29, [(28, true), (42, false), (56, true)]⟩,
  ⟨192, 127, 27, [(28, false), (41, true)]⟩,
  ⟨414, 415, 28, [(41, true), (42, false), (56, true)]⟩,
  ⟨57, 416, 42, [(41, true), (55, false), (56, true)]⟩,
  ⟨417, 155, 56, [(41, true), (55, false), (69, true)]⟩,
  ⟨71, 57, 55, [(41, true), (42, true), (56, true), (69, false)]⟩,
  ⟨58, 72, 70, [(56, false), (57, true), (71, true)]⟩,
  ⟨172, 30, 28, [(15, true), (29, true), (42, true)]⟩,
  ⟨31, 173, 15, [(16, true), (29, false), (30, true)]⟩,
  ⟨32, 386, 31, [(17, true), (30, false), (44, true), (58, false), (73, true)]⟩,
  ⟨102, 278, 16, [(3, false), (17, false), (30, false)]⟩,
  ⟨389, 424, 3, [(17, false), (30, false), (45, true), (58, false), (73, true)]⟩,
  ⟨425, 130, 45, [(17, false), (30, false), (44, true), (58, false), (73, true)]⟩,
  ⟨423, 426, 17, [(30, false), (44, true), (58, false), (73, true)]⟩,
  ⟨427, 158, 73, [(30, false), (44, true), (58, false), (72, true)]⟩,
  ⟨422, 428, 30, [(16, true), (29, false), (44, true), (58, false), (72, true)]⟩,
  ⟨429, 393, 16, [(29, false), (44, true), (58, false), (72, true)]⟩,
  ⟨430, 129, 44, [(29, false), (43, true), (58, false), (72, true)]⟩,
  ⟨59, 431, 58, [(29, false), (43, true), (57, false), (72, true)]⟩,
  ⟨432, 157, 72, [(29, false), (43, true), (57, false), (71, true)]⟩,
  ⟨421, 433, 29, [(15, true), (42, true), (43, true), (57, false), (71, true)]⟩,
  ⟨377, 363, 59, [(3, true), (17, false), (31, true), (58, false), (73, true)]⟩,
  ⟨435, 278, 3, [(16, false), (17, false), (31, true), (58, false), (73, true)]⟩,
  ⟨61, 347, 60, [(3, true), (31, false), (45, true), (59, false), (74, true)]⟩,
  ⟨437, 159, 74, [(3, true), (31, false), (45, true), (59, false), (73, true)]⟩,
  ⟨377, 438, 59, [(3, true), (31, false), (45, true), (58, false), (73, true)]⟩,
  ⟨439, 278, 3, [(16, false), (31, false), (45, true), (58, false), (73, true)]⟩,
  ⟨130, 116, 44, [(30, true), (31, false), (45, false), (58, false)]⟩,
  ⟨440, 441, 45, [(16, false), (30, true), (31, false), (58, false), (73, true)]⟩,
  ⟨436, 442, 31, [(16, false), (17, false), (30, true), (58, false), (73, true)]⟩,
  ⟨18, 443, 17, [(16, false), (30, true), (58, false), (73, true)]⟩,
  ⟨444, 158, 73, [(16, false), (30, true), (58, false), (72, true)]⟩,
  ⟨173, 445, 16, [(15, false), (30, true), (58, false), (72, true)]⟩,
  ⟨115, 129, 29, [(15, false), (30, false), (43, true), (44, false)]⟩,
  ⟨428, 447, 44, [(15, false), (30, false), (43, true), (58, false), (72, true)]⟩,
  ⟨446, 448, 30, [(15, false), (43, true), (58, false), (72, true)]⟩,
  ⟨59, 449, 58, [(15, false), (43, true), (57, false), (72, true)]⟩,
  ⟨450, 157, 72, [(15, false), (43, true), (57, false), (71, true)]⟩,
  ⟨434, 451, 15, [(42, true), (43, true), (57, false), (71, true)]⟩,
  ⟨420, 452, 57, [(42, true), (43, true), (56, false), (71, true)]⟩,
  ⟨453, 128, 43, [(42, true), (56, false), (71, true)]⟩,
  ⟨454, 156, 71, [(42, true), (56, false), (70, true)]⟩,
  ⟨419, 455, 56, [(41, true), (42, true), (69, false), (70, true)]⟩,
  ⟨44, 420, 56, [(42, false), (43, true), (57, true), (71, true)]⟩,
  ⟨172, 451, 15, [(28, true), (43, true), (57, false), (71, true)]⟩,
  ⟨457, 458, 57, [(28, true), (42, false), (43, true), (71, true)]⟩,
  ⟨446, 115, 30, [(15, false), (29, true), (58, false), (72, true)]⟩,
  ⟨143, 157, 57, [(43, false), (58, false), (71, true), (72, false)]⟩,
  ⟨460, 461, 72, [(15, false), (29, true), (43, false), (58, false), (71, true)]⟩,
  ⟨372, 462, 58, [(15, false), (29, true), (43, false), (71, true)]⟩,
  ⟨172, 463, 15, [(28, true), (29, true), (43, false), (71, true)]⟩,
  ⟨459, 464, 43, [(28, true), (29, true), (42, false), (71, true)]⟩,
  ⟨465, 114, 29, [(28, true), (42, false), (71, true)]⟩,
  ⟨466, 156, 71, [(28, true), (42, false), (70, true)]⟩,
  ⟨467, 415, 28, [(41, true), (42, false), (70, true)]⟩,
  ⟨456, 468, 42, [(41, true), (69, false), (70, true)]⟩,
  ⟨469, 169, 70, [(41, true), (69, false), (83, true)]⟩,
  ⟨168, 154, 82, [(68, true), (69, false), (83, false)]⟩,
  ⟨470, 471, 83, [(41, true), (68, true), (69, false)]⟩,
  ⟨418, 472, 69, [(41, true), (55, false), (68, true)]⟩,
  ⟨56, 473, 55, [(41, true), (54, false), (68, true)]⟩,
  ⟨474, 126, 41, [(40, true), (54, false), (68, true)]⟩,
  ⟨193, 196, 26, [(25, true), (40, false)]⟩,
  ⟨476, 125, 25, [(39, true), (40, false)]⟩,
  ⟨475, 477, 40, [(39, true), (54, false), (68, true)]⟩,
  ⟨55, 478, 54, [(39, true), (53, false), (68, true)]⟩,
  ⟨479, 153, 68, [(39, true), (53, false), (67, true)]⟩,
  ⟨54, 480, 53, [(39, true), (52, false), (66, true), (67, true)]⟩,
  ⟨69, 55, 53, [(39, true), (54, true), (67, false), (68, true)]⟩,
  ⟨70, 84, 82, [(68, false), (69, true), (83, true)]⟩,
  ⟨420, 409, 57, [(28, true), (29, true), (56, false), (71, true)]⟩,
  ⟨420, 433, 57, [(29, false), (43, true), (56, false), (71, true)]⟩,
  ⟨128, 114, 42, [(28, true), (29, false), (43, false), (56, false)]⟩,
  ⟨485, 486, 43, [(28, true), (29, false), (56, false), (71, true)]⟩,
  ⟨484, 487, 29, [(28, true), (56, false), (71, true)]⟩,
  ⟨488, 156, 71, [(28, true), (56, false), (70, true)]⟩,
  ⟨485, 156, 71, [(29, false), (43, true), (56, false), (70, true)]⟩,
  ⟨490, 128, 43, [(29, false), (42, true), (56, false), (70, true)]⟩,
  ⟨30, 491, 29, [(28, false), (42, true), (56, false), (70, true)]⟩,
  ⟨415, 141, 41, [(28, false), (42, false), (55, true)]⟩,
  ⟨492, 493, 42, [(28, false), (55, true), (56, false), (70, true)]⟩,
  ⟨489, 494, 28, [(55, true), (56, false), (70, true)]⟩,
  ⟨71, 495, 56, [(55, true), (69, false), (70, true)]⟩,
  ⟨496, 169, 70, [(55, true), (69, false), (83, true)]⟩,
  ⟨483, 497, 69, [(55, true), (68, false), (83, true)]⟩,
  ⟨498, 140, 55, [(54, true), (68, false), (83, true)]⟩,
  ⟨499, 168, 83, [(54, true), (68, false), (82, true)]⟩,
  ⟨482, 500, 68, [(39, true), (54, true), (67, false), (82, true)]⟩,
  ⟨56, 483, 68, [(54, false), (55, true), (69, true), (83, true)]⟩,
  ⟨502, 497, 69, [(54, false), (55, true), (83, true)]⟩,
  ⟨503, 168, 83, [(54, false), (55, true), (82, true)]⟩,
  ⟨470, 168, 83, [(41, true), (69, false), (82, true)]⟩,
  ⟨418, 505, 69, [(41, true), (55, false), (82, true)]⟩,
  ⟨504, 506, 55, [(41, true), (54, false), (82, true)]⟩,
  ⟨507, 126, 41, [(40, true), (54, false), (82, true)]⟩,
  ⟨508, 477, 40, [(39, true), (54, false), (82, true)]⟩,
  ⟨501, 509, 54, [(39, true), (67, false), (82, true)]⟩,
  ⟨510, 167, 82, [(39, true), (67, false), (81, true)]⟩,
  ⟨166, 152, 80, [(66, true), (67, false), (81, false)]⟩,
  ⟨511, 512, 81, [(39, true), (66, true), (67, false)]⟩,
  ⟨481, 513, 67, [(39, true), (52, false), (66, true)]⟩,
  ⟨124, 206, 38, [(24, true), (39, false), (52, false)]⟩,
  ⟨514, 515, 39, [(24, true), (52, false), (66, true)]⟩,
  ⟨208, 516, 52, [(9, true), (24, true), (51, false), (66, true)]⟩,
  ⟨26, 181, 25, [(11, true), (24, false), (38, true)]⟩,
  ⟨194, 180, 26, [(11, true), (25, true), (39, false)]⟩,
  ⟨519, 181, 25, [(11, true), (39, false)]⟩,
  ⟨40, 520, 39, [(11, true), (38, false), (52, true)]⟩,
  ⟨521, 54, 52, [(11, true), (38, false), (53, true), (66, true)]⟩,
  ⟨518, 522, 38, [(11, true), (24, false), (53, true), (66, true)]⟩,
  ⟨55, 520, 39, [(11, true), (53, false), (54, true)]⟩,
  ⟨193, 180, 26, [(11, true), (40, false)]⟩,
  ⟨475, 525, 40, [(11, true), (54, false), (68, true)]⟩,
  ⟨524, 526, 54, [(11, true), (53, false), (68, true)]⟩,
  ⟨527, 153, 68, [(11, true), (53, false), (67, true)]⟩,
  ⟨523, 528, 53, [(11, true), (24, false), (66, true), (67, true)]⟩,
  ⟨69, 524, 53, [(11, true), (54, true), (67, false), (68, true)]⟩,
  ⟨530, 500, 68, [(11, true), (54, true), (67, false), (82, true)]⟩,
  ⟨508, 525, 40, [(11, true), (54, false), (82, true)]⟩,
  ⟨531, 532, 54, [(11, true), (67, false), (82, true)]⟩,
  ⟨533, 167, 82, [(11, true), (67, false), (81, true)]⟩,
  ⟨534, 512, 81, [(11, true), (66, true), (67, false)]⟩,
  ⟨529, 535, 67, [(11, true), (24, false), (66, true)]⟩,
  ⟨536, 96, 11, [(10, true), (24, false), (66, true)]⟩,
  ⟨537, 95, 10, [(9, true), (24, false), (66, true)]⟩,
  ⟨517, 538, 24, [(9, true), (51, false), (66, true)]⟩,
  ⟨539, 151, 66, [(9, true), (51, false), (65, true)]⟩,
  ⟨204, 540, 51, [(9, true), (22, false), (64, true), (65, true)]⟩,
  ⟨53, 39, 37, [(23, true), (38, true), (51, false), (52, true)]⟩,
  ⟨67, 542, 51, [(23, true), (38, true), (52, true), (65, false), (66, true)]⟩,
  ⟨177, 183, 24, [(10, true), (23, false), (38, true)]⟩,
  ⟨544, 95, 10, [(9, true), (23, false), (38, true)]⟩,
  ⟨543, 545, 23, [(9, true), (38, true), (52, true), (65, false), (66, true)]⟩,
  ⟨546, 201, 38, [(9, true), (52, true), (65, false), (66, true)]⟩,
  ⟨483, 470, 69, [(41, true), (68, false), (83, true)]⟩,
  ⟨455, 141, 42, [(41, false), (55, true), (56, false), (70, true)]⟩,
  ⟨71, 549, 56, [(41, false), (55, true), (69, false), (70, true)]⟩,
  ⟨550, 169, 70, [(41, false), (55, true), (69, false), (83, true)]⟩,
  ⟨483, 551, 69, [(41, false), (55, true), (68, false), (83, true)]⟩,
  ⟨140, 126, 54, [(40, true), (41, false), (55, false), (68, false)]⟩,
  ⟨552, 553, 55, [(40, true), (41, false), (68, false), (83, true)]⟩,
  ⟨548, 554, 41, [(40, true), (68, false), (83, true)]⟩,
  ⟨555, 168, 83, [(40, true), (68, false), (82, true)]⟩,
  ⟨551, 168, 83, [(41, false), (55, true), (69, false), (82, true)]⟩,
  ⟨70, 557, 69, [(41, false), (55, true), (68, false), (82, true)]⟩,
  ⟨558, 140, 55, [(41, false), (54, true), (68, false), (82, true)]⟩,
  ⟨42, 559, 41, [(40, false), (54, true), (68, false), (82, true)]⟩,
  ⟨477, 139, 39, [(40, false), (53, true), (54, false)]⟩,
  ⟨560, 561, 54, [(40, false), (53, true), (68, false), (82, true)]⟩,
  ⟨556, 562, 40, [(53, true), (68, false), (82, true)]⟩,
  ⟨69, 563, 68, [(53, true), (67, false), (82, true)]⟩,
  ⟨564, 167, 82, [(53, true), (67, false), (81, true)]⟩,
  ⟨565, 166, 81, [(53, true), (67, false), (80, true)]⟩,
  ⟨68, 566, 67, [(53, true), (66, false), (80, true)]⟩,
  ⟨567, 138, 53, [(52, true), (66, false), (80, true)]⟩,
  ⟨547, 568, 66, [(9, true), (52, true), (65, false), (80, true)]⟩
]

private def certSteps_2 : List ResStep :=
[
  ⟨54, 68, 66, [(52, false), (53, true), (67, true), (80, true)]⟩,
  ⟨570, 480, 53, [(39, true), (52, false), (67, true), (80, true)]⟩,
  ⟨511, 166, 81, [(39, true), (67, false), (80, true)]⟩,
  ⟨571, 572, 67, [(39, true), (52, false), (80, true)]⟩,
  ⟨573, 515, 39, [(24, true), (52, false), (80, true)]⟩,
  ⟨569, 574, 52, [(9, true), (24, true), (65, false), (80, true)]⟩,
  ⟨522, 68, 66, [(11, true), (38, false), (53, true), (67, true), (80, true)]⟩,
  ⟨518, 576, 38, [(11, true), (24, false), (53, true), (67, true), (80, true)]⟩,
  ⟨577, 528, 53, [(11, true), (24, false), (67, true), (80, true)]⟩,
  ⟨534, 166, 81, [(11, true), (67, false), (80, true)]⟩,
  ⟨578, 579, 67, [(11, true), (24, false), (80, true)]⟩,
  ⟨580, 96, 11, [(10, true), (24, false), (80, true)]⟩,
  ⟨581, 95, 10, [(9, true), (24, false), (80, true)]⟩,
  ⟨575, 582, 24, [(9, true), (65, false), (80, true)]⟩,
  ⟨583, 165, 80, [(9, true), (65, false), (79, true)]⟩,
  ⟨164, 150, 78, [(64, true), (65, false), (79, false)]⟩,
  ⟨584, 585, 79, [(9, true), (64, true), (65, false)]⟩,
  ⟨541, 586, 65, [(9, true), (22, false), (64, true)]⟩,
  ⟨587, 94, 9, [(8, true), (22, false), (64, true)]⟩,
  ⟨174, 588, 22, [(8, true), (21, false), (64, true)]⟩,
  ⟨175, 186, 23, [(9, true), (22, false), (37, true), (50, true)]⟩,
  ⟨590, 203, 37, [(9, true), (22, false), (50, true), (51, true)]⟩,
  ⟨52, 66, 64, [(50, false), (51, true), (65, true), (78, true)]⟩,
  ⟨591, 592, 50, [(9, true), (22, false), (51, true), (65, true), (78, true)]⟩,
  ⟨593, 540, 51, [(9, true), (22, false), (65, true), (78, true)]⟩,
  ⟨584, 164, 79, [(9, true), (65, false), (78, true)]⟩,
  ⟨594, 595, 65, [(9, true), (22, false), (78, true)]⟩,
  ⟨596, 94, 9, [(8, true), (22, false), (78, true)]⟩,
  ⟨174, 597, 22, [(8, true), (21, false), (78, true)]⟩,
  ⟨136, 122, 50, [(36, true), (37, false), (51, false), (64, false)]⟩,
  ⟨231, 599, 51, [(8, true), (22, false), (36, true), (37, false), (64, false)]⟩,
  ⟨211, 600, 37, [(8, true), (22, false), (36, true), (64, false)]⟩,
  ⟨174, 601, 22, [(8, true), (21, false), (36, true), (64, false)]⟩,
  ⟨602, 121, 36, [(8, true), (21, false), (35, true), (64, false)]⟩,
  ⟨37, 174, 21, [(8, true), (22, true), (35, false), (36, true)]⟩,
  ⟨604, 233, 22, [(8, true), (35, false), (36, true), (50, true), (64, false)]⟩,
  ⟨38, 246, 37, [(23, true), (36, false), (50, true), (51, true)]⟩,
  ⟨241, 137, 52, [(10, true), (24, false), (37, false), (38, false), (51, true)]⟩,
  ⟨177, 607, 24, [(10, true), (23, false), (37, false), (38, false), (51, true)]⟩,
  ⟨544, 608, 38, [(10, true), (23, false), (37, false), (51, true)]⟩,
  ⟨185, 609, 37, [(10, true), (23, false), (51, true)]⟩,
  ⟨610, 95, 10, [(9, true), (23, false), (51, true)]⟩,
  ⟨108, 94, 22, [(8, true), (9, false), (23, false), (36, false)]⟩,
  ⟨611, 612, 9, [(8, true), (23, false), (36, false), (51, true)]⟩,
  ⟨606, 613, 23, [(8, true), (36, false), (50, true), (51, true)]⟩,
  ⟨614, 136, 51, [(8, true), (36, false), (50, true), (64, false)]⟩,
  ⟨605, 615, 36, [(8, true), (35, false), (50, true), (64, false)]⟩,
  ⟨135, 149, 49, [(35, false), (50, false), (63, true), (64, false)]⟩,
  ⟨617, 163, 63, [(35, false), (50, false), (64, false), (77, true), (78, false)]⟩,
  ⟨616, 618, 50, [(8, true), (35, false), (64, false), (77, true), (78, false)]⟩,
  ⟨603, 619, 35, [(8, true), (21, false), (64, false), (77, true), (78, false)]⟩,
  ⟨598, 620, 78, [(8, true), (21, false), (64, false), (77, true)]⟩,
  ⟨589, 621, 64, [(8, true), (21, false), (77, true)]⟩,
  ⟨622, 93, 8, [(7, true), (21, false), (77, true)]⟩,
  ⟨121, 135, 35, [(21, false), (36, false), (49, true), (50, false)]⟩,
  ⟨624, 149, 49, [(21, false), (36, false), (50, false), (63, true), (64, false)]⟩,
  ⟨615, 625, 50, [(8, true), (21, false), (36, false), (63, true), (64, false)]⟩,
  ⟨602, 626, 36, [(8, true), (21, false), (63, true), (64, false)]⟩,
  ⟨589, 627, 64, [(8, true), (21, false), (63, true)]⟩,
  ⟨628, 93, 8, [(7, true), (21, false), (63, true)]⟩,
  ⟨162, 148, 76, [(62, true), (63, false), (77, false)]⟩,
  ⟨630, 255, 62, [(34, true), (35, false), (49, false), (63, false), (77, false)]⟩,
  ⟨254, 631, 49, [(7, true), (34, true), (35, false), (63, false), (77, false)]⟩,
  ⟨237, 632, 35, [(7, true), (21, false), (34, true), (63, false), (77, false)]⟩,
  ⟨629, 633, 63, [(7, true), (21, false), (34, true), (77, false)]⟩,
  ⟨623, 634, 77, [(7, true), (21, false), (34, true)]⟩,
  ⟨22, 635, 21, [(7, true), (20, false), (34, true)]⟩,
  ⟨636, 92, 7, [(6, true), (20, false), (34, true)]⟩,
  ⟨637, 91, 6, [(5, true), (20, false), (34, true)]⟩,
  ⟨21, 638, 20, [(5, true), (19, false), (34, true)]⟩,
  ⟨38, 52, 50, [(36, false), (37, true), (51, true), (64, true)]⟩,
  ⟨640, 246, 37, [(23, true), (36, false), (51, true), (64, true)]⟩,
  ⟨542, 207, 38, [(23, true), (24, true), (51, false), (52, true)]⟩,
  ⟨642, 516, 52, [(23, true), (24, true), (51, false), (66, true)]⟩,
  ⟨537, 242, 10, [(23, true), (24, false), (66, true)]⟩,
  ⟨643, 644, 24, [(23, true), (51, false), (66, true)]⟩,
  ⟨645, 151, 66, [(23, true), (51, false), (65, true)]⟩,
  ⟨641, 646, 51, [(23, true), (36, false), (64, true), (65, true)]⟩,
  ⟨543, 207, 38, [(23, true), (24, true), (52, true), (65, false), (66, true)]⟩,
  ⟨648, 568, 66, [(23, true), (24, true), (52, true), (65, false), (80, true)]⟩,
  ⟨649, 574, 52, [(23, true), (24, true), (65, false), (80, true)]⟩,
  ⟨581, 242, 10, [(23, true), (24, false), (80, true)]⟩,
  ⟨650, 651, 24, [(23, true), (65, false), (80, true)]⟩,
  ⟨652, 165, 80, [(23, true), (65, false), (79, true)]⟩,
  ⟨653, 585, 79, [(23, true), (64, true), (65, false)]⟩,
  ⟨647, 654, 65, [(23, true), (36, false), (64, true)]⟩,
  ⟨655, 108, 23, [(22, true), (36, false), (64, true)]⟩,
  ⟨37, 656, 36, [(21, true), (22, true), (35, false), (64, true)]⟩,
  ⟨588, 289, 8, [(21, true), (22, false), (64, true)]⟩,
  ⟨657, 658, 22, [(21, true), (35, false), (64, true)]⟩,
  ⟨291, 617, 50, [(21, true), (35, false), (63, true), (64, false)]⟩,
  ⟨659, 660, 64, [(21, true), (35, false), (63, true)]⟩,
  ⟨51, 37, 35, [(21, true), (36, true), (49, false), (50, true)]⟩,
  ⟨65, 662, 49, [(21, true), (36, true), (50, true), (63, false), (64, true)]⟩,
  ⟨663, 656, 36, [(21, true), (22, true), (50, true), (63, false), (64, true)]⟩,
  ⟨514, 124, 39, [(38, true), (52, false), (66, true)]⟩,
  ⟨53, 665, 52, [(37, true), (38, true), (51, false), (66, true)]⟩,
  ⟨198, 54, 52, [(25, true), (38, false), (53, true), (66, true)]⟩,
  ⟨55, 197, 39, [(25, true), (53, false), (54, true)]⟩,
  ⟨475, 476, 40, [(25, true), (54, false), (68, true)]⟩,
  ⟨668, 669, 54, [(25, true), (53, false), (68, true)]⟩,
  ⟨670, 153, 68, [(25, true), (53, false), (67, true)]⟩,
  ⟨667, 671, 53, [(25, true), (38, false), (66, true), (67, true)]⟩,
  ⟨69, 668, 53, [(25, true), (54, true), (67, false), (68, true)]⟩,
  ⟨673, 500, 68, [(25, true), (54, true), (67, false), (82, true)]⟩,
  ⟨508, 476, 40, [(25, true), (54, false), (82, true)]⟩,
  ⟨674, 675, 54, [(25, true), (67, false), (82, true)]⟩,
  ⟨676, 167, 82, [(25, true), (67, false), (81, true)]⟩,
  ⟨677, 512, 81, [(25, true), (66, true), (67, false)]⟩,
  ⟨672, 678, 67, [(25, true), (38, false), (66, true)]⟩,
  ⟨679, 110, 25, [(24, true), (38, false), (66, true)]⟩,
  ⟨242, 123, 23, [(10, false), (24, false), (37, true), (38, false)]⟩,
  ⟨537, 681, 10, [(24, false), (37, true), (38, false), (66, true)]⟩,
  ⟨680, 682, 24, [(37, true), (38, false), (66, true)]⟩,
  ⟨666, 683, 38, [(37, true), (51, false), (66, true)]⟩,
  ⟨684, 151, 66, [(37, true), (51, false), (65, true)]⟩,
  ⟨592, 685, 51, [(37, true), (50, false), (65, true), (78, true)]⟩,
  ⟨67, 53, 51, [(37, true), (52, true), (65, false), (66, true)]⟩,
  ⟨687, 568, 66, [(37, true), (52, true), (65, false), (80, true)]⟩,
  ⟨573, 124, 39, [(38, true), (52, false), (80, true)]⟩,
  ⟨688, 689, 52, [(37, true), (38, true), (65, false), (80, true)]⟩,
  ⟨667, 68, 66, [(25, true), (38, false), (53, true), (67, true), (80, true)]⟩,
  ⟨691, 671, 53, [(25, true), (38, false), (67, true), (80, true)]⟩,
  ⟨677, 166, 81, [(25, true), (67, false), (80, true)]⟩,
  ⟨692, 693, 67, [(25, true), (38, false), (80, true)]⟩,
  ⟨694, 110, 25, [(24, true), (38, false), (80, true)]⟩,
  ⟨581, 681, 10, [(24, false), (37, true), (38, false), (80, true)]⟩,
  ⟨695, 696, 24, [(37, true), (38, false), (80, true)]⟩,
  ⟨690, 697, 38, [(37, true), (65, false), (80, true)]⟩,
  ⟨698, 165, 80, [(37, true), (65, false), (79, true)]⟩,
  ⟨699, 164, 79, [(37, true), (65, false), (78, true)]⟩,
  ⟨686, 700, 65, [(37, true), (50, false), (78, true)]⟩,
  ⟨39, 680, 38, [(23, true), (24, true), (37, false), (66, true)]⟩,
  ⟨702, 644, 24, [(23, true), (37, false), (66, true)]⟩,
  ⟨137, 151, 51, [(37, false), (52, false), (65, true), (66, false)]⟩,
  ⟨245, 704, 52, [(23, true), (37, false), (65, true), (66, false)]⟩,
  ⟨703, 705, 66, [(23, true), (37, false), (65, true)]⟩,
  ⟨653, 164, 79, [(23, true), (65, false), (78, true)]⟩,
  ⟨706, 707, 65, [(23, true), (37, false), (78, true)]⟩,
  ⟨122, 108, 36, [(22, true), (23, false), (37, false), (50, false)]⟩,
  ⟨708, 709, 23, [(22, true), (37, false), (50, false), (78, true)]⟩,
  ⟨701, 710, 37, [(22, true), (50, false), (78, true)]⟩,
  ⟨664, 711, 50, [(21, true), (22, true), (63, false), (64, true), (78, true)]⟩,
  ⟨67, 568, 66, [(51, true), (52, true), (65, false), (80, true)]⟩,
  ⟨681, 137, 37, [(10, false), (24, false), (38, false), (51, true), (52, false)]⟩,
  ⟨581, 714, 10, [(24, false), (38, false), (51, true), (52, false), (80, true)]⟩,
  ⟨695, 715, 24, [(38, false), (51, true), (52, false), (80, true)]⟩,
  ⟨689, 716, 38, [(51, true), (52, false), (80, true)]⟩,
  ⟨713, 717, 52, [(51, true), (65, false), (80, true)]⟩,
  ⟨718, 165, 80, [(51, true), (65, false), (79, true)]⟩,
  ⟨719, 164, 79, [(51, true), (65, false), (78, true)]⟩,
  ⟨66, 720, 65, [(51, true), (64, false), (78, true)]⟩,
  ⟨685, 700, 65, [(37, true), (51, false), (78, true)]⟩,
  ⟨136, 709, 50, [(22, true), (23, false), (37, false), (51, false), (64, false)]⟩,
  ⟨708, 723, 23, [(22, true), (37, false), (51, false), (64, false), (78, true)]⟩,
  ⟨722, 724, 37, [(22, true), (51, false), (64, false), (78, true)]⟩,
  ⟨721, 725, 51, [(22, true), (64, false), (78, true)]⟩,
  ⟨712, 726, 64, [(21, true), (22, true), (63, false), (78, true)]⟩,
  ⟨597, 289, 8, [(21, true), (22, false), (78, true)]⟩,
  ⟨727, 728, 22, [(21, true), (63, false), (78, true)]⟩,
  ⟨729, 163, 78, [(21, true), (63, false), (77, true)]⟩,
  ⟨630, 134, 62, [(48, true), (49, false), (63, false), (77, false)]⟩,
  ⟨293, 731, 49, [(21, true), (35, false), (48, true), (63, false), (77, false)]⟩,
  ⟨730, 732, 77, [(21, true), (35, false), (48, true), (63, false)]⟩,
  ⟨661, 733, 63, [(21, true), (35, false), (48, true)]⟩,
  ⟨36, 734, 35, [(21, true), (34, false), (48, true)]⟩,
  ⟨735, 106, 21, [(20, true), (34, false), (48, true)]⟩,
  ⟨36, 50, 48, [(34, false), (35, true), (49, true), (62, true)]⟩,
  ⟨659, 292, 64, [(21, true), (35, false), (49, true)]⟩,
  ⟨737, 738, 35, [(21, true), (34, false), (49, true), (62, true)]⟩,
  ⟨662, 656, 36, [(21, true), (22, true), (49, false), (50, true), (64, true)]⟩,
  ⟨52, 685, 51, [(37, true), (50, false), (64, true), (65, true)]⟩,
  ⟨699, 585, 79, [(37, true), (64, true), (65, false)]⟩,
  ⟨741, 742, 65, [(37, true), (50, false), (64, true)]⟩,
  ⟨706, 654, 65, [(23, true), (37, false), (64, true)]⟩,
  ⟨744, 709, 23, [(22, true), (37, false), (50, false), (64, true)]⟩,
  ⟨743, 745, 37, [(22, true), (50, false), (64, true)]⟩,
  ⟨740, 746, 50, [(21, true), (22, true), (49, false), (64, true)]⟩,
  ⟨747, 658, 22, [(21, true), (49, false), (64, true)]⟩,
  ⟨748, 149, 64, [(21, true), (49, false), (63, true)]⟩,
  ⟨739, 749, 49, [(21, true), (34, false), (62, true), (63, true)]⟩,
  ⟨730, 630, 77, [(21, true), (62, true), (63, false)]⟩,
  ⟨750, 751, 63, [(21, true), (34, false), (62, true)]⟩,
  ⟨752, 106, 21, [(20, true), (34, false), (62, true)]⟩,
  ⟨421, 44, 42, [(15, true), (29, true), (43, true), (56, true)]⟩,
  ⟨754, 420, 56, [(15, true), (29, true), (43, true), (57, true), (71, true)]⟩,
  ⟨755, 173, 15, [(16, true), (29, true), (43, true), (57, true), (71, true)]⟩,
  ⟨756, 73, 71, [(16, true), (29, true), (43, true), (57, true), (72, true)]⟩,
  ⟨757, 59, 57, [(16, true), (29, true), (43, true), (58, true), (72, true)]⟩,
  ⟨758, 45, 43, [(16, true), (29, true), (44, true), (58, true), (72, true)]⟩,
  ⟨759, 422, 29, [(16, true), (30, true), (44, true), (58, true), (72, true)]⟩,
  ⟨760, 18, 16, [(17, true), (30, true), (44, true), (58, true), (72, true)]⟩,
  ⟨761, 74, 72, [(17, true), (30, true), (44, true), (58, true), (73, true)]⟩,
  ⟨762, 377, 58, [(17, true), (30, true), (44, true), (59, true), (73, true)]⟩,
  ⟨763, 396, 44, [(17, true), (30, true), (45, true), (59, true), (73, true)]⟩,
  ⟨32, 46, 44, [(30, false), (31, true), (45, true), (58, true)]⟩,
  ⟨765, 377, 58, [(30, false), (31, true), (45, true), (59, true), (73, true)]⟩,
  ⟨764, 766, 30, [(17, true), (31, true), (45, true), (59, true), (73, true)]⟩,
  ⟨767, 33, 31, [(17, true), (32, true), (45, true), (59, true), (73, true)]⟩,
  ⟨760, 278, 16, [(3, false), (30, true), (44, true), (58, true), (72, true)]⟩
]

private def certSteps_3 : List ResStep :=
[
  ⟨769, 74, 72, [(3, false), (30, true), (44, true), (58, true), (73, true)]⟩,
  ⟨770, 377, 58, [(3, false), (30, true), (44, true), (59, true), (73, true)]⟩,
  ⟨771, 396, 44, [(3, false), (30, true), (45, true), (59, true), (73, true)]⟩,
  ⟨772, 424, 30, [(3, false), (17, false), (45, true), (59, true), (73, true)]⟩,
  ⟨19, 773, 3, [(17, false), (18, true), (45, true), (59, true), (73, true)]⟩,
  ⟨768, 774, 17, [(18, true), (32, true), (45, true), (59, true), (73, true)]⟩,
  ⟨775, 75, 73, [(18, true), (32, true), (45, true), (59, true), (74, true)]⟩,
  ⟨776, 61, 59, [(18, true), (32, true), (45, true), (60, true), (74, true)]⟩,
  ⟨47, 320, 31, [(3, true), (18, true), (32, true), (45, false), (46, true)]⟩,
  ⟨47, 33, 31, [(17, true), (32, true), (45, false), (46, true)]⟩,
  ⟨770, 130, 58, [(3, false), (30, true), (44, true), (45, false), (73, true)]⟩,
  ⟨780, 116, 44, [(3, false), (30, true), (31, false), (45, false), (73, true)]⟩,
  ⟨781, 424, 30, [(3, false), (17, false), (31, false), (45, false), (73, true)]⟩,
  ⟨47, 782, 31, [(3, false), (17, false), (45, false), (46, true), (73, true)]⟩,
  ⟨773, 783, 45, [(3, false), (17, false), (46, true), (59, true), (73, true)]⟩,
  ⟨784, 75, 73, [(3, false), (17, false), (46, true), (59, true), (74, true)]⟩,
  ⟨769, 144, 72, [(3, false), (30, true), (44, true), (58, true), (59, false)]⟩,
  ⟨786, 130, 58, [(3, false), (30, true), (44, true), (45, false), (59, false)]⟩,
  ⟨787, 116, 44, [(3, false), (30, true), (31, false), (45, false), (59, false)]⟩,
  ⟨788, 424, 30, [(3, false), (17, false), (31, false), (45, false), (59, false)]⟩,
  ⟨47, 789, 31, [(3, false), (17, false), (45, false), (46, true), (59, false)]⟩,
  ⟨785, 790, 59, [(3, false), (17, false), (45, false), (46, true), (74, true)]⟩,
  ⟨779, 791, 17, [(3, false), (32, true), (45, false), (46, true), (74, true)]⟩,
  ⟨778, 792, 3, [(18, true), (32, true), (45, false), (46, true), (74, true)]⟩,
  ⟨777, 793, 45, [(18, true), (32, true), (46, true), (60, true), (74, true)]⟩,
  ⟨794, 104, 32, [(18, true), (19, false), (46, true), (60, true), (74, true)]⟩,
  ⟨772, 766, 30, [(3, false), (31, true), (45, true), (59, true), (73, true)]⟩,
  ⟨796, 47, 45, [(3, false), (31, true), (46, true), (59, true), (73, true)]⟩,
  ⟨771, 116, 44, [(3, false), (30, true), (31, false), (59, true), (73, true)]⟩,
  ⟨798, 424, 30, [(3, false), (17, false), (31, false), (59, true), (73, true)]⟩,
  ⟨103, 799, 17, [(3, false), (18, false), (31, false), (59, true), (73, true)]⟩,
  ⟨797, 800, 31, [(3, false), (18, false), (46, true), (59, true), (73, true)]⟩,
  ⟨801, 75, 73, [(3, false), (18, false), (46, true), (59, true), (74, true)]⟩,
  ⟨89, 802, 3, [(4, false), (18, false), (46, true), (59, true), (74, true)]⟩,
  ⟨61, 790, 45, [(3, false), (17, false), (46, true), (59, false), (60, true)]⟩,
  ⟨89, 804, 3, [(4, false), (17, false), (46, true), (59, false), (60, true)]⟩,
  ⟨378, 805, 17, [(4, false), (18, false), (46, true), (59, false), (60, true)]⟩,
  ⟨803, 806, 59, [(4, false), (18, false), (46, true), (60, true), (74, true)]⟩,
  ⟨90, 807, 4, [(5, false), (18, false), (46, true), (60, true), (74, true)]⟩,
  ⟨795, 808, 18, [(5, false), (19, false), (46, true), (60, true), (74, true)]⟩,
  ⟨809, 146, 74, [(5, false), (19, false), (46, true), (60, true), (61, false)]⟩,
  ⟨810, 132, 60, [(5, false), (19, false), (46, true), (47, false), (61, false)]⟩,
  ⟨104, 90, 18, [(4, true), (5, false), (19, false), (32, false)]⟩,
  ⟨117, 799, 31, [(3, false), (17, false), (32, false), (59, true), (73, true)]⟩,
  ⟨813, 75, 73, [(3, false), (17, false), (32, false), (59, true), (74, true)]⟩,
  ⟨117, 789, 31, [(3, false), (17, false), (32, false), (45, false), (59, false)]⟩,
  ⟨61, 815, 45, [(3, false), (17, false), (32, false), (59, false), (60, true)]⟩,
  ⟨814, 816, 59, [(3, false), (17, false), (32, false), (60, true), (74, true)]⟩,
  ⟨103, 817, 17, [(3, false), (18, false), (32, false), (60, true), (74, true)]⟩,
  ⟨89, 818, 3, [(4, false), (18, false), (32, false), (60, true), (74, true)]⟩,
  ⟨819, 146, 74, [(4, false), (18, false), (32, false), (60, true), (61, false)]⟩,
  ⟨117, 131, 31, [(17, false), (32, false), (45, true), (46, false)]⟩,
  ⟨821, 145, 45, [(17, false), (32, false), (46, false), (59, true), (60, false)]⟩,
  ⟨821, 815, 45, [(3, false), (17, false), (32, false), (46, false), (59, false)]⟩,
  ⟨822, 823, 59, [(3, false), (17, false), (32, false), (46, false), (60, false)]⟩,
  ⟨103, 824, 17, [(3, false), (18, false), (32, false), (46, false), (60, false)]⟩,
  ⟨89, 825, 3, [(4, false), (18, false), (32, false), (46, false), (60, false)]⟩,
  ⟨820, 826, 60, [(4, false), (18, false), (32, false), (46, false), (61, false)]⟩,
  ⟨104, 827, 18, [(4, false), (19, false), (32, false), (46, false), (61, false)]⟩,
  ⟨812, 828, 4, [(5, false), (19, false), (32, false), (46, false), (61, false)]⟩,
  ⟨118, 829, 32, [(5, false), (19, false), (33, false), (46, false), (61, false)]⟩,
  ⟨811, 830, 46, [(5, false), (19, false), (33, false), (47, false), (61, false)]⟩,
  ⟨147, 831, 61, [(5, false), (19, false), (33, false), (47, false), (62, false)]⟩,
  ⟨133, 832, 47, [(5, false), (19, false), (33, false), (48, false), (62, false)]⟩,
  ⟨21, 833, 5, [(19, false), (20, true), (33, false), (48, false), (62, false)]⟩,
  ⟨119, 834, 33, [(19, false), (20, true), (34, false), (48, false), (62, false)]⟩,
  ⟨753, 835, 62, [(19, false), (20, true), (34, false), (48, false)]⟩,
  ⟨736, 836, 48, [(19, false), (20, true), (34, false)]⟩,
  ⟨589, 603, 64, [(8, true), (21, false), (35, true)]⟩,
  ⟨838, 93, 8, [(7, true), (21, false), (35, true)]⟩,
  ⟨298, 839, 21, [(7, true), (20, false), (35, true), (48, true)]⟩,
  ⟨239, 656, 36, [(7, true), (22, true), (35, false), (64, true)]⟩,
  ⟨588, 93, 8, [(7, true), (22, false), (64, true)]⟩,
  ⟨841, 842, 22, [(7, true), (35, false), (64, true)]⟩,
  ⟨721, 136, 51, [(50, true), (64, false), (78, true)]⟩,
  ⟨701, 122, 37, [(36, true), (50, false), (78, true)]⟩,
  ⟨640, 66, 64, [(36, false), (37, true), (51, true), (65, true), (78, true)]⟩,
  ⟨846, 246, 37, [(23, true), (36, false), (51, true), (65, true), (78, true)]⟩,
  ⟨847, 646, 51, [(23, true), (36, false), (65, true), (78, true)]⟩,
  ⟨848, 707, 65, [(23, true), (36, false), (78, true)]⟩,
  ⟨849, 108, 23, [(22, true), (36, false), (78, true)]⟩,
  ⟨597, 93, 8, [(7, true), (22, false), (78, true)]⟩,
  ⟨850, 851, 22, [(7, true), (36, false), (78, true)]⟩,
  ⟨845, 852, 36, [(7, true), (50, false), (78, true)]⟩,
  ⟨844, 853, 50, [(7, true), (64, false), (78, true)]⟩,
  ⟨252, 618, 50, [(7, true), (35, false), (64, false), (77, true), (78, false)]⟩,
  ⟨854, 855, 78, [(7, true), (35, false), (64, false), (77, true)]⟩,
  ⟨843, 856, 64, [(7, true), (35, false), (77, true)]⟩,
  ⟨252, 617, 50, [(7, true), (35, false), (63, true), (64, false)]⟩,
  ⟨843, 858, 64, [(7, true), (35, false), (63, true)]⟩,
  ⟨254, 731, 49, [(7, true), (35, false), (48, true), (63, false), (77, false)]⟩,
  ⟨859, 860, 63, [(7, true), (35, false), (48, true), (77, false)]⟩,
  ⟨857, 861, 77, [(7, true), (35, false), (48, true)]⟩,
  ⟨840, 862, 35, [(7, true), (20, false), (48, true)]⟩,
  ⟨863, 92, 7, [(6, true), (20, false), (48, true)]⟩,
  ⟨864, 91, 6, [(5, true), (20, false), (48, true)]⟩,
  ⟨119, 133, 33, [(19, false), (34, false), (47, true), (48, false)]⟩,
  ⟨865, 866, 48, [(5, true), (19, false), (20, false), (34, false), (47, true)]⟩,
  ⟨837, 867, 20, [(5, true), (19, false), (34, false), (47, true)]⟩,
  ⟨639, 868, 34, [(5, true), (19, false), (47, true)]⟩,
  ⟨639, 119, 34, [(5, true), (19, false), (33, true)]⟩,
  ⟨49, 286, 33, [(5, true), (20, true), (34, true), (47, false), (48, true)]⟩,
  ⟨871, 753, 34, [(5, true), (20, true), (47, false), (48, true), (62, true)]⟩,
  ⟨743, 122, 37, [(36, true), (50, false), (64, true)]⟩,
  ⟨51, 873, 50, [(35, true), (36, true), (49, false), (64, true)]⟩,
  ⟨289, 121, 21, [(8, false), (22, false), (35, true), (36, false)]⟩,
  ⟨588, 875, 8, [(22, false), (35, true), (36, false), (64, true)]⟩,
  ⟨656, 876, 22, [(35, true), (36, false), (64, true)]⟩,
  ⟨874, 877, 36, [(35, true), (49, false), (64, true)]⟩,
  ⟨878, 149, 64, [(35, true), (49, false), (63, true)]⟩,
  ⟨50, 879, 49, [(35, true), (48, false), (62, true), (63, true)]⟩,
  ⟨228, 845, 50, [(35, true), (36, true), (63, false), (64, true), (78, true)]⟩,
  ⟨722, 599, 37, [(36, true), (51, false), (64, false), (78, true)]⟩,
  ⟨721, 882, 51, [(36, true), (64, false), (78, true)]⟩,
  ⟨881, 883, 64, [(35, true), (36, true), (63, false), (78, true)]⟩,
  ⟨597, 875, 8, [(22, false), (35, true), (36, false), (78, true)]⟩,
  ⟨850, 885, 22, [(35, true), (36, false), (78, true)]⟩,
  ⟨884, 886, 36, [(35, true), (63, false), (78, true)]⟩,
  ⟨887, 163, 78, [(35, true), (63, false), (77, true)]⟩,
  ⟨888, 630, 77, [(35, true), (62, true), (63, false)]⟩,
  ⟨880, 889, 63, [(35, true), (48, false), (62, true)]⟩,
  ⟨661, 751, 63, [(21, true), (35, false), (62, true)]⟩,
  ⟨120, 106, 34, [(20, true), (21, false), (35, false), (48, false)]⟩,
  ⟨891, 892, 21, [(20, true), (35, false), (48, false), (62, true)]⟩,
  ⟨890, 893, 35, [(20, true), (48, false), (62, true)]⟩,
  ⟨872, 894, 48, [(5, true), (20, true), (47, false), (62, true)]⟩,
  ⟨298, 50, 48, [(20, false), (21, true), (35, true), (49, true), (62, true)]⟩,
  ⟨896, 738, 35, [(20, false), (21, true), (49, true), (62, true)]⟩,
  ⟨897, 749, 49, [(20, false), (21, true), (62, true), (63, true)]⟩,
  ⟨898, 751, 63, [(20, false), (21, true), (62, true)]⟩,
  ⟨629, 630, 63, [(7, true), (21, false), (62, true), (77, false)]⟩,
  ⟨623, 900, 77, [(7, true), (21, false), (62, true)]⟩,
  ⟨901, 92, 7, [(6, true), (20, false), (21, false), (62, true)]⟩,
  ⟨899, 902, 21, [(6, true), (20, false), (62, true)]⟩,
  ⟨903, 91, 6, [(5, true), (20, false), (62, true)]⟩,
  ⟨895, 904, 20, [(5, true), (47, false), (62, true)]⟩,
  ⟨905, 147, 62, [(5, true), (47, false), (61, true)]⟩,
  ⟨794, 34, 32, [(18, true), (33, true), (46, true), (60, true), (74, true)]⟩,
  ⟨907, 334, 18, [(19, true), (33, true), (46, true), (60, true), (74, true)]⟩,
  ⟨908, 76, 74, [(19, true), (33, true), (46, true), (60, true), (75, true)]⟩,
  ⟨909, 283, 60, [(19, true), (33, true), (46, true), (61, true), (75, true)]⟩,
  ⟨910, 350, 46, [(19, true), (33, true), (47, true), (61, true), (75, true)]⟩,
  ⟨911, 49, 47, [(19, true), (33, true), (48, true), (61, true), (75, true)]⟩,
  ⟨912, 35, 33, [(19, true), (34, true), (48, true), (61, true), (75, true)]⟩,
  ⟨809, 76, 74, [(5, false), (19, false), (46, true), (60, true), (75, true)]⟩,
  ⟨914, 283, 60, [(5, false), (19, false), (46, true), (61, true), (75, true)]⟩,
  ⟨915, 350, 46, [(5, false), (19, false), (47, true), (61, true), (75, true)]⟩,
  ⟨914, 132, 60, [(5, false), (19, false), (46, true), (47, false), (75, true)]⟩,
  ⟨814, 823, 59, [(3, false), (17, false), (32, false), (46, false), (74, true)]⟩,
  ⟨103, 918, 17, [(3, false), (18, false), (32, false), (46, false), (74, true)]⟩,
  ⟨89, 919, 3, [(4, false), (18, false), (32, false), (46, false), (74, true)]⟩,
  ⟨90, 920, 4, [(5, false), (18, false), (32, false), (46, false), (74, true)]⟩,
  ⟨921, 76, 74, [(5, false), (18, false), (32, false), (46, false), (75, true)]⟩,
  ⟨104, 922, 18, [(5, false), (19, false), (32, false), (46, false), (75, true)]⟩,
  ⟨118, 923, 32, [(5, false), (19, false), (33, false), (46, false), (75, true)]⟩,
  ⟨917, 924, 46, [(5, false), (19, false), (33, false), (47, false), (75, true)]⟩,
  ⟨49, 925, 33, [(5, false), (19, false), (47, false), (48, true), (75, true)]⟩,
  ⟨916, 926, 47, [(5, false), (19, false), (48, true), (61, true), (75, true)]⟩,
  ⟨21, 927, 5, [(19, false), (20, true), (48, true), (61, true), (75, true)]⟩,
  ⟨913, 928, 19, [(20, true), (34, true), (48, true), (61, true), (75, true)]⟩,
  ⟨929, 77, 75, [(20, true), (34, true), (48, true), (61, true), (76, true)]⟩,
  ⟨35, 831, 19, [(5, false), (33, false), (34, true), (47, false), (61, false)]⟩,
  ⟨63, 931, 47, [(5, false), (33, false), (34, true), (61, false), (62, true)]⟩,
  ⟨286, 932, 5, [(20, true), (33, false), (34, true), (61, false), (62, true)]⟩,
  ⟨226, 933, 33, [(20, true), (34, true), (48, true), (61, false), (62, true)]⟩,
  ⟨930, 934, 61, [(20, true), (34, true), (48, true), (62, true), (76, true)]⟩,
  ⟨64, 78, 76, [(62, false), (63, true), (77, true)]⟩,
  ⟨65, 844, 64, [(49, true), (50, true), (63, false), (78, true)]⟩,
  ⟨875, 135, 35, [(8, false), (22, false), (36, false), (49, true), (50, false)]⟩,
  ⟨597, 938, 8, [(22, false), (36, false), (49, true), (50, false), (78, true)]⟩,
  ⟨850, 939, 22, [(36, false), (49, true), (50, false), (78, true)]⟩,
  ⟨845, 940, 36, [(49, true), (50, false), (78, true)]⟩,
  ⟨937, 941, 50, [(49, true), (63, false), (78, true)]⟩,
  ⟨942, 163, 78, [(49, true), (63, false), (77, true)]⟩,
  ⟨936, 943, 63, [(49, true), (62, false), (77, true)]⟩,
  ⟨944, 134, 49, [(48, true), (62, false), (77, true)]⟩,
  ⟨50, 936, 62, [(48, false), (49, true), (63, true), (77, true)]⟩,
  ⟨946, 888, 63, [(35, true), (48, false), (49, true), (77, true)]⟩,
  ⟨845, 886, 36, [(35, true), (50, false), (78, true)]⟩,
  ⟨844, 948, 50, [(35, true), (64, false), (78, true)]⟩,
  ⟨149, 163, 63, [(49, false), (64, false), (77, true), (78, false)]⟩,
  ⟨949, 950, 78, [(35, true), (49, false), (64, false), (77, true)]⟩,
  ⟨878, 951, 64, [(35, true), (49, false), (77, true)]⟩,
  ⟨947, 952, 49, [(35, true), (48, false), (77, true)]⟩,
  ⟨953, 120, 35, [(34, true), (48, false), (77, true)]⟩,
  ⟨737, 936, 62, [(34, false), (35, true), (49, true), (63, true), (77, true)]⟩,
  ⟨955, 730, 63, [(21, true), (34, false), (35, true), (49, true), (77, true)]⟩,
  ⟨956, 738, 35, [(21, true), (34, false), (49, true), (77, true)]⟩,
  ⟨850, 728, 22, [(21, true), (36, false), (78, true)]⟩,
  ⟨845, 958, 36, [(21, true), (50, false), (78, true)]⟩,
  ⟨844, 959, 50, [(21, true), (64, false), (78, true)]⟩,
  ⟨960, 950, 78, [(21, true), (49, false), (64, false), (77, true)]⟩,
  ⟨748, 961, 64, [(21, true), (49, false), (77, true)]⟩,
  ⟨957, 962, 49, [(21, true), (34, false), (77, true)]⟩,
  ⟨106, 92, 20, [(6, true), (7, false), (21, false), (34, false)]⟩,
  ⟨623, 964, 7, [(6, true), (21, false), (34, false), (77, true)]⟩,
  ⟨963, 965, 21, [(6, true), (34, false), (77, true)]⟩,
  ⟨963, 106, 21, [(20, true), (34, false), (77, true)]⟩,
  ⟨322, 119, 19, [(6, false), (20, false), (33, true), (34, false)]⟩,
  ⟨91, 833, 5, [(6, false), (19, false), (33, false), (48, false), (62, false)]⟩
]

private def certSteps_4 : List ResStep :=
[
  ⟨322, 969, 19, [(6, false), (20, false), (33, false), (48, false), (62, false)]⟩,
  ⟨968, 970, 33, [(6, false), (20, false), (34, false), (48, false), (62, false)]⟩,
  ⟨967, 971, 20, [(6, false), (34, false), (48, false), (62, false), (77, true)]⟩,
  ⟨966, 972, 6, [(34, false), (48, false), (62, false), (77, true)]⟩,
  ⟨954, 973, 34, [(48, false), (62, false), (77, true)]⟩,
  ⟨945, 974, 48, [(62, false), (77, true)]⟩,
  ⟨975, 162, 77, [(62, false), (76, true)]⟩,
  ⟨935, 976, 62, [(20, true), (34, true), (48, true), (76, true)]⟩,
  ⟨737, 64, 62, [(34, false), (35, true), (49, true), (63, true), (76, true)]⟩,
  ⟨978, 738, 35, [(21, true), (34, false), (49, true), (63, true), (76, true)]⟩,
  ⟨979, 749, 49, [(21, true), (34, false), (63, true), (76, true)]⟩,
  ⟨730, 162, 77, [(21, true), (63, false), (76, true)]⟩,
  ⟨980, 981, 63, [(21, true), (34, false), (76, true)]⟩,
  ⟨982, 106, 21, [(20, true), (34, false), (76, true)]⟩,
  ⟨977, 983, 34, [(20, true), (48, true), (76, true)]⟩,
  ⟨50, 64, 62, [(48, false), (49, true), (63, true), (76, true)]⟩,
  ⟨985, 879, 49, [(35, true), (48, false), (63, true), (76, true)]⟩,
  ⟨888, 162, 77, [(35, true), (63, false), (76, true)]⟩,
  ⟨986, 987, 63, [(35, true), (48, false), (76, true)]⟩,
  ⟨988, 120, 35, [(34, true), (48, false), (76, true)]⟩,
  ⟨623, 162, 77, [(7, true), (21, false), (76, true)]⟩,
  ⟨990, 964, 7, [(6, true), (21, false), (34, false), (76, true)]⟩,
  ⟨982, 991, 21, [(6, true), (34, false), (76, true)]⟩,
  ⟨119, 925, 33, [(5, false), (19, false), (34, false), (47, false), (75, true)]⟩,
  ⟨916, 993, 47, [(5, false), (19, false), (34, false), (61, true), (75, true)]⟩,
  ⟨994, 77, 75, [(5, false), (19, false), (34, false), (61, true), (76, true)]⟩,
  ⟨91, 995, 5, [(6, false), (19, false), (34, false), (61, true), (76, true)]⟩,
  ⟨322, 996, 19, [(6, false), (20, false), (34, false), (61, true), (76, true)]⟩,
  ⟨105, 831, 19, [(5, false), (20, false), (33, false), (47, false), (61, false)]⟩,
  ⟨63, 998, 47, [(5, false), (20, false), (33, false), (61, false), (62, true)]⟩,
  ⟨91, 999, 5, [(6, false), (20, false), (33, false), (61, false), (62, true)]⟩,
  ⟨968, 1000, 33, [(6, false), (20, false), (34, false), (61, false), (62, true)]⟩,
  ⟨997, 1001, 61, [(6, false), (20, false), (34, false), (62, true), (76, true)]⟩,
  ⟨1002, 976, 62, [(6, false), (20, false), (34, false), (76, true)]⟩,
  ⟨983, 1003, 20, [(6, false), (34, false), (76, true)]⟩,
  ⟨992, 1004, 6, [(34, false), (76, true)]⟩,
  ⟨989, 1005, 34, [(48, false), (76, true)]⟩,
  ⟨984, 1006, 48, [(20, true), (76, true)]⟩,
  ⟨990, 92, 7, [(6, true), (20, false), (21, false), (76, true)]⟩,
  ⟨899, 1008, 21, [(6, true), (20, false), (62, true), (76, true)]⟩,
  ⟨1009, 976, 62, [(6, true), (20, false), (76, true)]⟩,
  ⟨1007, 1010, 20, [(6, true), (76, true)]⟩,
  ⟨91, 927, 5, [(6, false), (19, false), (48, true), (61, true), (75, true)]⟩,
  ⟨913, 1012, 19, [(6, false), (34, true), (48, true), (61, true), (75, true)]⟩,
  ⟨1013, 77, 75, [(6, false), (34, true), (48, true), (61, true), (76, true)]⟩,
  ⟨91, 932, 5, [(6, false), (33, false), (34, true), (61, false), (62, true)]⟩,
  ⟨226, 1015, 33, [(6, false), (34, true), (48, true), (61, false), (62, true)]⟩,
  ⟨1014, 1016, 61, [(6, false), (34, true), (48, true), (62, true), (76, true)]⟩,
  ⟨1017, 976, 62, [(6, false), (34, true), (48, true), (76, true)]⟩,
  ⟨1018, 1005, 34, [(6, false), (48, true), (76, true)]⟩,
  ⟨1019, 1006, 48, [(6, false), (76, true)]⟩,
  ⟨1011, 1020, 6, [(76, true)]⟩,
  ⟨1021, 161, 76, [(61, false), (75, true)]⟩,
  ⟨265, 311, 60, [(32, true), (33, false), (47, false), (61, false), (75, false)]⟩,
  ⟨1022, 1023, 75, [(32, true), (33, false), (47, false), (61, false)]⟩,
  ⟨906, 1024, 61, [(5, true), (32, true), (33, false), (47, false)]⟩,
  ⟨870, 1025, 33, [(5, true), (19, false), (32, true), (47, false)]⟩,
  ⟨869, 1026, 47, [(5, true), (19, false), (32, true)]⟩,
  ⟨20, 1027, 19, [(5, true), (18, false), (32, true)]⟩,
  ⟨1028, 90, 5, [(4, true), (18, false), (32, true)]⟩,
  ⟨1029, 89, 4, [(3, true), (18, false), (32, true)]⟩,
  ⟨19, 1030, 18, [(3, true), (17, false), (32, true)]⟩,
  ⟨1031, 117, 32, [(3, true), (17, false), (31, true)]⟩,
  ⟨1032, 278, 3, [(16, false), (17, false), (31, true)]⟩,
  ⟨18, 1033, 17, [(16, false), (30, true), (31, true)]⟩,
  ⟨35, 736, 34, [(19, true), (20, true), (33, false), (48, true)]⟩,
  ⟨864, 322, 6, [(19, true), (20, false), (48, true)]⟩,
  ⟨1035, 1036, 20, [(19, true), (33, false), (48, true)]⟩,
  ⟨1037, 133, 48, [(19, true), (33, false), (47, true)]⟩,
  ⟨34, 1038, 33, [(19, true), (32, false), (46, true), (47, true)]⟩,
  ⟨49, 35, 33, [(19, true), (34, true), (47, false), (48, true)]⟩,
  ⟨890, 120, 35, [(34, true), (48, false), (62, true)]⟩,
  ⟨1040, 1041, 48, [(19, true), (34, true), (47, false), (62, true)]⟩,
  ⟨901, 964, 7, [(6, true), (21, false), (34, false), (62, true)]⟩,
  ⟨752, 1043, 21, [(6, true), (34, false), (62, true)]⟩,
  ⟨753, 322, 20, [(6, false), (19, true), (34, false), (62, true)]⟩,
  ⟨1044, 1045, 6, [(19, true), (34, false), (62, true)]⟩,
  ⟨1042, 1046, 34, [(19, true), (47, false), (62, true)]⟩,
  ⟨1047, 147, 62, [(19, true), (47, false), (61, true)]⟩,
  ⟨265, 132, 60, [(46, true), (47, false), (61, false), (75, false)]⟩,
  ⟨1022, 1049, 75, [(46, true), (47, false), (61, false)]⟩,
  ⟨1048, 1050, 61, [(19, true), (46, true), (47, false)]⟩,
  ⟨1039, 1051, 47, [(19, true), (32, false), (46, true)]⟩,
  ⟨1052, 104, 19, [(18, true), (32, false), (46, true)]⟩,
  ⟨320, 1053, 32, [(3, true), (18, true), (31, false), (46, true)]⟩,
  ⟨334, 1038, 33, [(18, false), (19, true), (46, true), (47, true)]⟩,
  ⟨1055, 1051, 47, [(18, false), (19, true), (46, true)]⟩,
  ⟨906, 1050, 61, [(5, true), (46, true), (47, false)]⟩,
  ⟨869, 1057, 47, [(5, true), (19, false), (46, true)]⟩,
  ⟨1058, 90, 5, [(4, true), (18, false), (19, false), (46, true)]⟩,
  ⟨1056, 1059, 19, [(4, true), (18, false), (46, true)]⟩,
  ⟨1060, 89, 4, [(3, true), (18, false), (46, true)]⟩,
  ⟨1054, 1061, 18, [(3, true), (31, false), (46, true)]⟩,
  ⟨1062, 131, 46, [(3, true), (31, false), (45, true)]⟩,
  ⟨1063, 278, 3, [(16, false), (31, false), (45, true)]⟩,
  ⟨34, 48, 46, [(32, false), (33, true), (47, true), (60, true)]⟩,
  ⟨1065, 1038, 33, [(19, true), (32, false), (47, true), (60, true)]⟩,
  ⟨1022, 265, 75, [(60, true), (61, false)]⟩,
  ⟨1048, 1067, 61, [(19, true), (47, false), (60, true)]⟩,
  ⟨1066, 1068, 47, [(19, true), (32, false), (60, true)]⟩,
  ⟨1069, 104, 19, [(18, true), (32, false), (60, true)]⟩,
  ⟨778, 1070, 32, [(3, true), (18, true), (45, false), (46, true), (60, true)]⟩,
  ⟨49, 1041, 48, [(33, true), (34, true), (47, false), (62, true)]⟩,
  ⟨753, 968, 20, [(6, false), (33, true), (34, false), (62, true)]⟩,
  ⟨1044, 1073, 6, [(33, true), (34, false), (62, true)]⟩,
  ⟨1072, 1074, 34, [(33, true), (47, false), (62, true)]⟩,
  ⟨1075, 147, 62, [(33, true), (47, false), (61, true)]⟩,
  ⟨1076, 1067, 61, [(33, true), (47, false), (60, true)]⟩,
  ⟨48, 1077, 47, [(33, true), (46, false), (60, true)]⟩,
  ⟨1038, 1068, 47, [(19, true), (33, false), (60, true)]⟩,
  ⟨118, 104, 32, [(18, true), (19, false), (33, false), (46, false)]⟩,
  ⟨1079, 1080, 19, [(18, true), (33, false), (46, false), (60, true)]⟩,
  ⟨1078, 1081, 33, [(18, true), (46, false), (60, true)]⟩,
  ⟨1071, 1082, 46, [(3, true), (18, true), (45, false), (60, true)]⟩,
  ⟨334, 48, 46, [(18, false), (19, true), (33, true), (47, true), (60, true)]⟩,
  ⟨1084, 1038, 33, [(18, false), (19, true), (47, true), (60, true)]⟩,
  ⟨1085, 1068, 47, [(18, false), (19, true), (60, true)]⟩,
  ⟨906, 1067, 61, [(5, true), (47, false), (60, true)]⟩,
  ⟨869, 1087, 47, [(5, true), (19, false), (60, true)]⟩,
  ⟨1088, 90, 5, [(4, true), (18, false), (19, false), (60, true)]⟩,
  ⟨1086, 1089, 19, [(4, true), (18, false), (60, true)]⟩,
  ⟨1090, 89, 4, [(3, true), (18, false), (60, true)]⟩,
  ⟨1083, 1091, 18, [(3, true), (45, false), (60, true)]⟩,
  ⟨1092, 145, 60, [(3, true), (45, false), (59, true)]⟩,
  ⟨1093, 278, 3, [(16, false), (45, false), (59, true)]⟩,
  ⟨929, 161, 61, [(20, true), (34, true), (48, true), (75, true), (76, false)]⟩,
  ⟨1007, 1095, 76, [(20, true), (34, true), (48, true), (75, true)]⟩,
  ⟨1096, 736, 34, [(20, true), (48, true), (75, true)]⟩,
  ⟨907, 808, 18, [(5, false), (33, true), (46, true), (60, true), (74, true)]⟩,
  ⟨1098, 76, 74, [(5, false), (33, true), (46, true), (60, true), (75, true)]⟩,
  ⟨1099, 283, 60, [(5, false), (33, true), (46, true), (61, true), (75, true)]⟩,
  ⟨1100, 350, 46, [(5, false), (33, true), (47, true), (61, true), (75, true)]⟩,
  ⟨1101, 49, 47, [(5, false), (33, true), (48, true), (61, true), (75, true)]⟩,
  ⟨915, 924, 46, [(5, false), (19, false), (33, false), (61, true), (75, true)]⟩,
  ⟨105, 1103, 19, [(5, false), (20, false), (33, false), (61, true), (75, true)]⟩,
  ⟨1102, 1104, 33, [(5, false), (20, false), (48, true), (61, true), (75, true)]⟩,
  ⟨91, 1105, 5, [(6, false), (20, false), (48, true), (61, true), (75, true)]⟩,
  ⟨1106, 161, 61, [(6, false), (20, false), (48, true), (75, true), (76, false)]⟩,
  ⟨1020, 1107, 76, [(6, false), (20, false), (48, true), (75, true)]⟩,
  ⟨864, 1108, 6, [(20, false), (48, true), (75, true)]⟩,
  ⟨1097, 1109, 20, [(48, true), (75, true)]⟩,
  ⟨911, 147, 47, [(19, true), (33, true), (61, true), (62, false), (75, true)]⟩,
  ⟨133, 147, 47, [(33, false), (48, false), (61, true), (62, false)]⟩,
  ⟨1111, 1112, 33, [(19, true), (48, false), (61, true), (62, false), (75, true)]⟩,
  ⟨916, 147, 47, [(5, false), (19, false), (61, true), (62, false), (75, true)]⟩,
  ⟨21, 1114, 5, [(19, false), (20, true), (61, true), (62, false), (75, true)]⟩,
  ⟨1113, 1115, 19, [(20, true), (48, false), (61, true), (62, false), (75, true)]⟩,
  ⟨1116, 161, 61, [(20, true), (48, false), (62, false), (75, true), (76, false)]⟩,
  ⟨976, 1117, 76, [(20, true), (48, false), (62, false), (75, true)]⟩,
  ⟨894, 1118, 62, [(20, true), (48, false), (75, true)]⟩,
  ⟨1110, 1119, 48, [(20, true), (75, true)]⟩,
  ⟨105, 925, 19, [(5, false), (20, false), (33, false), (47, false), (75, true)]⟩,
  ⟨133, 1121, 47, [(5, false), (20, false), (33, false), (48, false), (75, true)]⟩,
  ⟨91, 1122, 5, [(6, false), (20, false), (33, false), (48, false), (75, true)]⟩,
  ⟨968, 1123, 33, [(6, false), (20, false), (34, false), (48, false), (75, true)]⟩,
  ⟨753, 1124, 20, [(6, false), (34, false), (48, false), (62, true), (75, true)]⟩,
  ⟨1044, 1125, 6, [(34, false), (48, false), (62, true), (75, true)]⟩,
  ⟨1041, 1126, 34, [(48, false), (62, true), (75, true)]⟩,
  ⟨1110, 1127, 48, [(62, true), (75, true)]⟩,
  ⟨866, 147, 47, [(19, false), (34, false), (48, false), (61, true), (62, false)]⟩,
  ⟨1113, 1129, 19, [(34, false), (48, false), (61, true), (62, false), (75, true)]⟩,
  ⟨1130, 161, 61, [(34, false), (48, false), (62, false), (75, true), (76, false)]⟩,
  ⟨976, 1131, 76, [(34, false), (48, false), (62, false), (75, true)]⟩,
  ⟨1044, 1132, 62, [(6, true), (34, false), (48, false), (75, true)]⟩,
  ⟨637, 1133, 34, [(6, true), (20, false), (48, false), (75, true)]⟩,
  ⟨864, 1134, 48, [(6, true), (20, false), (75, true)]⟩,
  ⟨1101, 147, 47, [(5, false), (33, true), (61, true), (62, false), (75, true)]⟩,
  ⟨1136, 1104, 33, [(5, false), (20, false), (61, true), (62, false), (75, true)]⟩,
  ⟨91, 1137, 5, [(6, false), (20, false), (61, true), (62, false), (75, true)]⟩,
  ⟨1138, 161, 61, [(6, false), (20, false), (62, false), (75, true), (76, false)]⟩,
  ⟨976, 1139, 76, [(6, false), (20, false), (62, false), (75, true)]⟩,
  ⟨1135, 1140, 6, [(20, false), (62, false), (75, true)]⟩,
  ⟨1128, 1141, 62, [(20, false), (75, true)]⟩,
  ⟨1120, 1142, 20, [(75, true)]⟩,
  ⟨1143, 160, 75, [(74, true)]⟩,
  ⟨1144, 159, 74, [(59, false), (73, true)]⟩,
  ⟨365, 441, 58, [(30, true), (31, false), (45, false), (59, false), (73, false)]⟩,
  ⟨1145, 1146, 73, [(30, true), (31, false), (45, false), (59, false)]⟩,
  ⟨1094, 1147, 59, [(16, false), (30, true), (31, false), (45, false)]⟩,
  ⟨1064, 1148, 45, [(16, false), (30, true), (31, false)]⟩,
  ⟨1034, 1149, 31, [(16, false), (30, true)]⟩,
  ⟨173, 1150, 16, [(15, false), (30, true)]⟩,
  ⟨1151, 115, 30, [(15, false), (29, true)]⟩,
  ⟨172, 1152, 15, [(28, true), (29, true)]⟩,
  ⟨1058, 812, 5, [(4, true), (19, false), (32, false), (46, true)]⟩,
  ⟨1052, 1154, 19, [(4, true), (32, false), (46, true)]⟩,
  ⟨1053, 378, 18, [(4, false), (17, true), (32, false), (46, true)]⟩,
  ⟨1155, 1156, 4, [(17, true), (32, false), (46, true)]⟩,
  ⟨33, 1157, 32, [(17, true), (31, false), (46, true)]⟩,
  ⟨1158, 131, 46, [(17, true), (31, false), (45, true)]⟩,
  ⟨32, 1159, 31, [(17, true), (30, false), (44, true), (45, true)]⟩,
  ⟨1078, 118, 33, [(32, true), (46, false), (60, true)]⟩,
  ⟨779, 1161, 46, [(17, true), (32, true), (45, false), (60, true)]⟩,
  ⟨1088, 812, 5, [(4, true), (19, false), (32, false), (60, true)]⟩,
  ⟨1069, 1163, 19, [(4, true), (32, false), (60, true)]⟩,
  ⟨1070, 378, 18, [(4, false), (17, true), (32, false), (60, true)]⟩,
  ⟨1164, 1165, 4, [(17, true), (32, false), (60, true)]⟩,
  ⟨1162, 1166, 32, [(17, true), (45, false), (60, true)]⟩,
  ⟨1167, 145, 60, [(17, true), (45, false), (59, true)]⟩,
  ⟨365, 130, 58, [(44, true), (45, false), (59, false), (73, false)]⟩
]

private def certSteps_5 : List ResStep :=
[
  ⟨1145, 1169, 73, [(44, true), (45, false), (59, false)]⟩,
  ⟨1168, 1170, 59, [(17, true), (44, true), (45, false)]⟩,
  ⟨1160, 1171, 45, [(17, true), (30, false), (44, true)]⟩,
  ⟨1093, 1170, 59, [(3, true), (44, true), (45, false)]⟩,
  ⟨1063, 1173, 45, [(3, true), (31, false), (44, true)]⟩,
  ⟨1032, 1174, 31, [(3, true), (17, false), (44, true)]⟩,
  ⟨1175, 424, 3, [(17, false), (30, false), (44, true)]⟩,
  ⟨1172, 1176, 17, [(30, false), (44, true)]⟩,
  ⟨422, 1177, 30, [(16, true), (29, false), (44, true)]⟩,
  ⟨376, 1159, 31, [(16, false), (17, true), (44, true), (45, true)]⟩,
  ⟨1179, 1171, 45, [(16, false), (17, true), (44, true)]⟩,
  ⟨1175, 278, 3, [(16, false), (17, false), (44, true)]⟩,
  ⟨1180, 1181, 17, [(16, false), (44, true)]⟩,
  ⟨1178, 1182, 16, [(29, false), (44, true)]⟩,
  ⟨765, 1159, 31, [(17, true), (30, false), (45, true), (58, true)]⟩,
  ⟨1145, 365, 73, [(58, true), (59, false)]⟩,
  ⟨1168, 1185, 59, [(17, true), (45, false), (58, true)]⟩,
  ⟨1184, 1186, 45, [(17, true), (30, false), (58, true)]⟩,
  ⟨1093, 1185, 59, [(3, true), (45, false), (58, true)]⟩,
  ⟨1063, 1188, 45, [(3, true), (31, false), (58, true)]⟩,
  ⟨1032, 1189, 31, [(3, true), (17, false), (58, true)]⟩,
  ⟨1190, 424, 3, [(17, false), (30, false), (58, true)]⟩,
  ⟨1187, 1191, 17, [(30, false), (58, true)]⟩,
  ⟨422, 1192, 30, [(16, true), (29, false), (58, true)]⟩,
  ⟨376, 46, 44, [(16, false), (17, true), (31, true), (45, true), (58, true)]⟩,
  ⟨1194, 1159, 31, [(16, false), (17, true), (45, true), (58, true)]⟩,
  ⟨1195, 1186, 45, [(16, false), (17, true), (58, true)]⟩,
  ⟨1190, 278, 3, [(16, false), (17, false), (58, true)]⟩,
  ⟨1196, 1197, 17, [(16, false), (58, true)]⟩,
  ⟨1193, 1198, 16, [(29, false), (58, true)]⟩,
  ⟨129, 143, 43, [(29, false), (44, false), (57, true), (58, false)]⟩,
  ⟨1199, 1200, 58, [(29, false), (44, false), (57, true)]⟩,
  ⟨1183, 1201, 44, [(29, false), (57, true)]⟩,
  ⟨1183, 129, 44, [(29, false), (43, true)]⟩,
  ⟨775, 159, 59, [(18, true), (32, true), (45, true), (73, true), (74, false)]⟩,
  ⟨19, 783, 3, [(17, false), (18, true), (45, false), (46, true), (73, true)]⟩,
  ⟨779, 1205, 17, [(18, true), (32, true), (45, false), (46, true), (73, true)]⟩,
  ⟨1204, 1206, 45, [(18, true), (32, true), (46, true), (73, true), (74, false)]⟩,
  ⟨1144, 1207, 74, [(18, true), (32, true), (46, true), (73, true)]⟩,
  ⟨1208, 1053, 32, [(18, true), (46, true), (73, true)]⟩,
  ⟨283, 1022, 61, [(60, false), (75, true)]⟩,
  ⟨1210, 160, 75, [(60, false), (74, true)]⟩,
  ⟨767, 131, 31, [(17, true), (45, true), (46, false), (59, true), (73, true)]⟩,
  ⟨1212, 774, 17, [(18, true), (45, true), (46, false), (59, true), (73, true)]⟩,
  ⟨1213, 145, 45, [(18, true), (46, false), (59, true), (60, false), (73, true)]⟩,
  ⟨1214, 159, 59, [(18, true), (46, false), (60, false), (73, true), (74, false)]⟩,
  ⟨1211, 1215, 74, [(18, true), (46, false), (60, false), (73, true)]⟩,
  ⟨1082, 1216, 60, [(18, true), (46, false), (73, true)]⟩,
  ⟨1209, 1217, 46, [(18, true), (73, true)]⟩,
  ⟨773, 159, 59, [(3, false), (17, false), (45, true), (73, true), (74, false)]⟩,
  ⟨1219, 783, 45, [(3, false), (17, false), (46, true), (73, true), (74, false)]⟩,
  ⟨103, 1220, 17, [(3, false), (18, false), (46, true), (73, true), (74, false)]⟩,
  ⟨89, 1221, 3, [(4, false), (18, false), (46, true), (73, true), (74, false)]⟩,
  ⟨1144, 1222, 74, [(4, false), (18, false), (46, true), (73, true)]⟩,
  ⟨1060, 1223, 4, [(18, false), (46, true), (73, true)]⟩,
  ⟨1209, 1224, 18, [(46, true), (73, true)]⟩,
  ⟨89, 773, 3, [(4, false), (17, false), (45, true), (59, true), (73, true)]⟩,
  ⟨768, 1226, 17, [(4, false), (32, true), (45, true), (59, true), (73, true)]⟩,
  ⟨1227, 145, 45, [(4, false), (32, true), (59, true), (60, false), (73, true)]⟩,
  ⟨1228, 159, 59, [(4, false), (32, true), (60, false), (73, true), (74, false)]⟩,
  ⟨1211, 1229, 74, [(4, false), (32, true), (60, false), (73, true)]⟩,
  ⟨1161, 1230, 60, [(4, false), (32, true), (46, false), (73, true)]⟩,
  ⟨1029, 1231, 4, [(18, false), (32, true), (46, false), (73, true)]⟩,
  ⟨1225, 1232, 46, [(18, false), (32, true), (73, true)]⟩,
  ⟨1218, 1233, 18, [(32, true), (73, true)]⟩,
  ⟨773, 61, 59, [(3, false), (17, false), (45, true), (60, true), (73, true)]⟩,
  ⟨117, 782, 31, [(3, false), (17, false), (32, false), (45, false), (73, true)]⟩,
  ⟨1235, 1236, 45, [(3, false), (17, false), (32, false), (60, true), (73, true)]⟩,
  ⟨103, 1237, 17, [(3, false), (18, false), (32, false), (60, true), (73, true)]⟩,
  ⟨89, 1238, 3, [(4, false), (18, false), (32, false), (60, true), (73, true)]⟩,
  ⟨1070, 1239, 18, [(4, false), (32, false), (60, true), (73, true)]⟩,
  ⟨1164, 1240, 4, [(32, false), (60, true), (73, true)]⟩,
  ⟨1212, 821, 17, [(32, false), (45, true), (46, false), (59, true), (73, true)]⟩,
  ⟨1242, 159, 59, [(32, false), (45, true), (46, false), (73, true), (74, false)]⟩,
  ⟨145, 159, 59, [(45, false), (60, false), (73, true), (74, false)]⟩,
  ⟨1243, 1244, 45, [(32, false), (46, false), (60, false), (73, true), (74, false)]⟩,
  ⟨1211, 1245, 74, [(32, false), (46, false), (60, false), (73, true)]⟩,
  ⟨1241, 1246, 60, [(32, false), (46, false), (73, true)]⟩,
  ⟨1225, 1247, 46, [(32, false), (73, true)]⟩,
  ⟨1234, 1248, 32, [(73, true)]⟩,
  ⟨1249, 158, 73, [(72, true)]⟩,
  ⟨1250, 157, 72, [(57, false), (71, true)]⟩,
  ⟨410, 486, 56, [(28, true), (29, false), (43, false), (57, false), (71, false)]⟩,
  ⟨1251, 1252, 71, [(28, true), (29, false), (43, false), (57, false)]⟩,
  ⟨1203, 1253, 43, [(28, true), (29, false), (57, false)]⟩,
  ⟨1202, 1254, 57, [(28, true), (29, false)]⟩,
  ⟨1153, 1255, 29, [(28, true)]⟩,
  ⟨30, 44, 42, [(28, false), (29, true), (43, true), (56, true)]⟩,
  ⟨1257, 1203, 29, [(28, false), (43, true), (56, true)]⟩,
  ⟨45, 422, 29, [(16, true), (30, true), (43, false), (44, true)]⟩,
  ⟨1259, 1192, 30, [(16, true), (43, false), (44, true), (58, true)]⟩,
  ⟨1260, 1198, 16, [(43, false), (44, true), (58, true)]⟩,
  ⟨47, 1161, 46, [(31, true), (32, true), (45, false), (60, true)]⟩,
  ⟨378, 117, 17, [(4, false), (18, false), (31, true), (32, false)]⟩,
  ⟨1070, 1263, 18, [(4, false), (31, true), (32, false), (60, true)]⟩,
  ⟨1164, 1264, 4, [(31, true), (32, false), (60, true)]⟩,
  ⟨1262, 1265, 32, [(31, true), (45, false), (60, true)]⟩,
  ⟨1266, 145, 60, [(31, true), (45, false), (59, true)]⟩,
  ⟨1267, 1185, 59, [(31, true), (45, false), (58, true)]⟩,
  ⟨46, 1268, 45, [(31, true), (44, false), (58, true)]⟩,
  ⟨116, 424, 30, [(3, false), (17, false), (31, false), (44, false)]⟩,
  ⟨1159, 1270, 17, [(3, false), (31, false), (44, false), (45, true)]⟩,
  ⟨1063, 1271, 3, [(31, false), (44, false), (45, true)]⟩,
  ⟨1168, 1270, 17, [(3, false), (31, false), (44, false), (45, false), (59, true)]⟩,
  ⟨1267, 1273, 31, [(3, false), (44, false), (45, false), (59, true)]⟩,
  ⟨1093, 1274, 3, [(44, false), (45, false), (59, true)]⟩,
  ⟨1275, 1185, 59, [(44, false), (45, false), (58, true)]⟩,
  ⟨1272, 1276, 45, [(31, false), (44, false), (58, true)]⟩,
  ⟨1269, 1277, 31, [(44, false), (58, true)]⟩,
  ⟨1261, 1278, 44, [(43, false), (58, true)]⟩,
  ⟨1279, 143, 58, [(43, false), (57, true)]⟩,
  ⟨1251, 410, 71, [(56, true), (57, false)]⟩,
  ⟨1280, 1281, 57, [(43, false), (56, true)]⟩,
  ⟨1258, 1282, 43, [(28, false), (56, true)]⟩,
  ⟨410, 128, 56, [(42, true), (43, false), (57, false), (71, false)]⟩,
  ⟨1251, 1284, 71, [(42, true), (43, false), (57, false)]⟩,
  ⟨1203, 1285, 43, [(29, false), (42, true), (57, false)]⟩,
  ⟨1202, 1286, 57, [(29, false), (42, true)]⟩,
  ⟨30, 1287, 29, [(28, false), (42, true)]⟩,
  ⟨493, 155, 55, [(28, false), (42, false), (56, false), (69, true)]⟩,
  ⟨1288, 1289, 42, [(28, false), (56, false), (69, true)]⟩,
  ⟨1283, 1290, 56, [(28, false), (69, true)]⟩,
  ⟨1256, 1291, 28, [(69, true)]⟩,
  ⟨1288, 493, 42, [(28, false), (55, true)]⟩,
  ⟨1256, 1293, 28, [(55, true)]⟩,
  ⟨1256, 415, 28, [(41, true)]⟩,
  ⟨756, 59, 57, [(16, true), (29, true), (43, true), (58, true), (71, true)]⟩,
  ⟨1296, 45, 43, [(16, true), (29, true), (44, true), (58, true), (71, true)]⟩,
  ⟨1297, 422, 29, [(16, true), (30, true), (44, true), (58, true), (71, true)]⟩,
  ⟨1298, 1192, 30, [(16, true), (44, true), (58, true), (71, true)]⟩,
  ⟨1299, 1198, 16, [(44, true), (58, true), (71, true)]⟩,
  ⟨1300, 1278, 44, [(58, true), (71, true)]⟩,
  ⟨1145, 158, 73, [(59, false), (72, true)]⟩,
  ⟨60, 1302, 59, [(58, false), (72, true)]⟩,
  ⟨756, 157, 57, [(16, true), (29, true), (43, true), (71, true), (72, false)]⟩,
  ⟨1304, 461, 43, [(16, true), (29, true), (58, false), (71, true), (72, false)]⟩,
  ⟨1305, 422, 29, [(16, true), (30, true), (58, false), (71, true), (72, false)]⟩,
  ⟨1303, 1306, 72, [(16, true), (30, true), (58, false), (71, true)]⟩,
  ⟨1301, 1307, 58, [(16, true), (30, true), (71, true)]⟩,
  ⟨1308, 1150, 16, [(30, true), (71, true)]⟩,
  ⟨755, 115, 15, [(29, true), (30, false), (43, true), (57, true), (71, true)]⟩,
  ⟨1310, 157, 57, [(29, true), (30, false), (43, true), (71, true), (72, false)]⟩,
  ⟨1311, 461, 43, [(29, true), (30, false), (58, false), (71, true), (72, false)]⟩,
  ⟨1200, 157, 57, [(29, false), (44, false), (58, false), (71, true), (72, false)]⟩,
  ⟨1312, 1313, 29, [(30, false), (44, false), (58, false), (71, true), (72, false)]⟩,
  ⟨1303, 1314, 72, [(30, false), (44, false), (58, false), (71, true)]⟩,
  ⟨1192, 1315, 58, [(30, false), (44, false), (71, true)]⟩,
  ⟨1177, 1316, 44, [(30, false), (71, true)]⟩,
  ⟨1309, 1317, 30, [(71, true)]⟩,
  ⟨1318, 156, 71, [(70, true)]⟩,
  ⟨1319, 169, 70, [(69, false), (83, true)]⟩,
  ⟨471, 553, 68, [(40, true), (41, false), (55, false), (69, false), (83, false)]⟩,
  ⟨1320, 1321, 83, [(40, true), (41, false), (55, false), (69, false)]⟩,
  ⟨1295, 1322, 41, [(40, true), (55, false), (69, false)]⟩,
  ⟨1294, 1323, 55, [(40, true), (69, false)]⟩,
  ⟨1292, 1324, 69, [(40, true)]⟩,
  ⟨471, 140, 68, [(54, true), (55, false), (69, false), (83, false)]⟩,
  ⟨1320, 1326, 83, [(54, true), (55, false), (69, false)]⟩,
  ⟨1294, 1327, 55, [(54, true), (69, false)]⟩,
  ⟨1292, 1328, 69, [(54, true)]⟩,
  ⟨1320, 471, 83, [(68, true), (69, false)]⟩,
  ⟨1292, 1330, 69, [(68, true)]⟩,
  ⟨1320, 168, 83, [(69, false), (82, true)]⟩,
  ⟨1292, 1332, 69, [(82, true)]⟩,
  ⟨561, 153, 53, [(40, false), (54, false), (67, true), (68, false)]⟩,
  ⟨1334, 167, 67, [(40, false), (54, false), (68, false), (81, true), (82, false)]⟩,
  ⟨1333, 1335, 82, [(40, false), (54, false), (68, false), (81, true)]⟩,
  ⟨1331, 1336, 68, [(40, false), (54, false), (81, true)]⟩,
  ⟨1329, 1337, 54, [(40, false), (81, true)]⟩,
  ⟨1325, 1338, 40, [(81, true)]⟩,
  ⟨1331, 1334, 68, [(40, false), (54, false), (67, true)]⟩,
  ⟨1329, 1340, 54, [(40, false), (67, true)]⟩,
  ⟨1325, 1341, 40, [(67, true)]⟩,
  ⟨1329, 561, 54, [(40, false), (53, true)]⟩,
  ⟨1325, 1343, 40, [(53, true)]⟩,
  ⟨1325, 477, 40, [(39, true)]⟩,
  ⟨138, 515, 52, [(24, true), (39, false), (53, false), (66, false)]⟩,
  ⟨512, 1346, 66, [(24, true), (39, false), (53, false), (67, false), (81, false)]⟩,
  ⟨1345, 1347, 39, [(24, true), (53, false), (67, false), (81, false)]⟩,
  ⟨1344, 1348, 53, [(24, true), (67, false), (81, false)]⟩,
  ⟨1342, 1349, 67, [(24, true), (81, false)]⟩,
  ⟨1339, 1350, 81, [(24, true)]⟩,
  ⟨138, 124, 52, [(38, true), (39, false), (53, false), (66, false)]⟩,
  ⟨512, 1352, 66, [(38, true), (39, false), (53, false), (67, false), (81, false)]⟩,
  ⟨1345, 1353, 39, [(38, true), (53, false), (67, false), (81, false)]⟩,
  ⟨1344, 1354, 53, [(38, true), (67, false), (81, false)]⟩,
  ⟨1342, 1355, 67, [(38, true), (81, false)]⟩,
  ⟨1339, 1356, 81, [(38, true)]⟩,
  ⟨985, 749, 49, [(21, true), (48, false), (63, true), (76, true)]⟩,
  ⟨1358, 981, 63, [(21, true), (48, false), (76, true)]⟩,
  ⟨935, 1359, 48, [(20, true), (21, true), (34, true), (62, true), (76, true)]⟩,
  ⟨1360, 982, 34, [(20, true), (21, true), (62, true), (76, true)]⟩,
  ⟨1361, 899, 20, [(21, true), (62, true), (76, true)]⟩,
  ⟨1362, 976, 62, [(21, true), (76, true)]⟩,
  ⟨1363, 78, 76, [(21, true), (77, true)]⟩,
  ⟨79, 228, 63, [(35, true), (50, true), (64, true), (77, false), (78, true)]⟩,
  ⟨1365, 711, 50, [(22, true), (35, true), (64, true), (77, false), (78, true)]⟩,
  ⟨1366, 726, 64, [(22, true), (35, true), (77, false), (78, true)]⟩,
  ⟨1367, 728, 22, [(21, true), (35, true), (77, false), (78, true)]⟩,
  ⟨37, 850, 36, [(21, true), (22, true), (35, false), (78, true)]⟩
]

private def certSteps_6 : List ResStep :=
[
  ⟨1369, 728, 22, [(21, true), (35, false), (78, true)]⟩,
  ⟨1368, 1370, 35, [(21, true), (77, false), (78, true)]⟩,
  ⟨1364, 1371, 77, [(21, true), (78, true)]⟩,
  ⟨1372, 598, 21, [(8, true), (78, true)]⟩,
  ⟨10, 24, 22, [(8, false), (9, true), (23, true), (36, true)]⟩,
  ⟨1374, 38, 36, [(8, false), (9, true), (23, true), (37, true), (50, true)]⟩,
  ⟨1375, 186, 23, [(8, false), (9, true), (37, true), (50, true)]⟩,
  ⟨1376, 203, 37, [(8, false), (9, true), (50, true), (51, true)]⟩,
  ⟨1377, 592, 50, [(8, false), (9, true), (51, true), (65, true), (78, true)]⟩,
  ⟨1378, 540, 51, [(8, false), (9, true), (65, true), (78, true)]⟩,
  ⟨1379, 595, 65, [(8, false), (9, true), (78, true)]⟩,
  ⟨1373, 1380, 8, [(9, true), (78, true)]⟩,
  ⟨1381, 80, 78, [(9, true), (79, true)]⟩,
  ⟨81, 687, 65, [(37, true), (52, true), (66, true), (79, false), (80, true)]⟩,
  ⟨1383, 245, 37, [(23, true), (52, true), (66, true), (79, false), (80, true)]⟩,
  ⟨545, 201, 38, [(9, true), (23, false), (52, true)]⟩,
  ⟨1384, 1385, 23, [(9, true), (52, true), (66, true), (79, false), (80, true)]⟩,
  ⟨1386, 568, 66, [(9, true), (52, true), (79, false), (80, true)]⟩,
  ⟨1387, 574, 52, [(9, true), (24, true), (79, false), (80, true)]⟩,
  ⟨1388, 582, 24, [(9, true), (79, false), (80, true)]⟩,
  ⟨1382, 1389, 79, [(9, true), (80, true)]⟩,
  ⟨1390, 11, 9, [(10, true), (80, true)]⟩,
  ⟨152, 1346, 66, [(24, true), (39, false), (53, false), (67, false), (80, false)]⟩,
  ⟨1392, 240, 24, [(10, true), (39, false), (53, false), (67, false), (80, false)]⟩,
  ⟨1391, 1393, 80, [(10, true), (39, false), (53, false), (67, false)]⟩,
  ⟨1345, 1394, 39, [(10, true), (53, false), (67, false)]⟩,
  ⟨1344, 1395, 53, [(10, true), (67, false)]⟩,
  ⟨1342, 1396, 67, [(10, true)]⟩,
  ⟨1397, 681, 10, [(24, false), (37, true), (38, false)]⟩,
  ⟨1357, 1398, 38, [(24, false), (37, true)]⟩,
  ⟨1351, 1399, 24, [(37, true)]⟩,
  ⟨512, 138, 66, [(52, true), (53, false), (67, false), (81, false)]⟩,
  ⟨1344, 1401, 53, [(52, true), (67, false), (81, false)]⟩,
  ⟨1342, 1402, 67, [(52, true), (81, false)]⟩,
  ⟨1339, 1403, 81, [(52, true)]⟩,
  ⟨1342, 512, 67, [(66, true), (81, false)]⟩,
  ⟨1339, 1405, 81, [(66, true)]⟩,
  ⟨1339, 166, 81, [(80, true)]⟩,
  ⟨704, 165, 65, [(37, false), (52, false), (66, false), (79, true), (80, false)]⟩,
  ⟨1407, 1408, 80, [(37, false), (52, false), (66, false), (79, true)]⟩,
  ⟨1406, 1409, 66, [(37, false), (52, false), (79, true)]⟩,
  ⟨1404, 1410, 52, [(37, false), (79, true)]⟩,
  ⟨1400, 1411, 37, [(79, true)]⟩,
  ⟨1397, 242, 10, [(23, true), (24, false)]⟩,
  ⟨1351, 1413, 24, [(23, true)]⟩,
  ⟨123, 137, 37, [(23, false), (38, false), (51, true), (52, false)]⟩,
  ⟨1415, 151, 51, [(23, false), (38, false), (52, false), (65, true), (66, false)]⟩,
  ⟨1406, 1416, 66, [(23, false), (38, false), (52, false), (65, true)]⟩,
  ⟨1404, 1417, 52, [(23, false), (38, false), (65, true)]⟩,
  ⟨1357, 1418, 38, [(23, false), (65, true)]⟩,
  ⟨1414, 1419, 23, [(65, true)]⟩,
  ⟨1397, 714, 10, [(24, false), (38, false), (51, true), (52, false)]⟩,
  ⟨1404, 1421, 52, [(24, false), (38, false), (51, true)]⟩,
  ⟨1357, 1422, 38, [(24, false), (51, true)]⟩,
  ⟨1351, 1423, 24, [(51, true)]⟩,
  ⟨585, 136, 64, [(50, true), (51, false), (65, false), (79, false)]⟩,
  ⟨1424, 1425, 51, [(50, true), (65, false), (79, false)]⟩,
  ⟨1420, 1426, 65, [(50, true), (79, false)]⟩,
  ⟨1412, 1427, 79, [(50, true)]⟩,
  ⟨1397, 95, 10, [(9, true)]⟩,
  ⟨122, 612, 36, [(8, true), (9, false), (23, false), (37, false), (50, false)]⟩,
  ⟨1429, 1430, 9, [(8, true), (23, false), (37, false), (50, false)]⟩,
  ⟨1414, 1431, 23, [(8, true), (37, false), (50, false)]⟩,
  ⟨1400, 1432, 37, [(8, true), (50, false)]⟩,
  ⟨1428, 1433, 50, [(8, true)]⟩,
  ⟨1420, 585, 65, [(64, true), (79, false)]⟩,
  ⟨1412, 1435, 79, [(64, true)]⟩,
  ⟨1414, 723, 23, [(22, true), (37, false), (51, false), (64, false)]⟩,
  ⟨1400, 1437, 37, [(22, true), (51, false), (64, false)]⟩,
  ⟨1424, 1438, 51, [(22, true), (64, false)]⟩,
  ⟨1436, 1439, 64, [(22, true)]⟩,
  ⟨1440, 289, 22, [(8, false), (21, true)]⟩,
  ⟨1434, 1441, 8, [(21, true)]⟩,
  ⟨585, 599, 64, [(36, true), (37, false), (51, false), (65, false), (79, false)]⟩,
  ⟨1400, 1443, 37, [(36, true), (51, false), (65, false), (79, false)]⟩,
  ⟨1424, 1444, 51, [(36, true), (65, false), (79, false)]⟩,
  ⟨1420, 1445, 65, [(36, true), (79, false)]⟩,
  ⟨1412, 1446, 79, [(36, true)]⟩,
  ⟨1436, 625, 64, [(21, false), (36, false), (50, false), (63, true)]⟩,
  ⟨1428, 1448, 50, [(21, false), (36, false), (63, true)]⟩,
  ⟨1447, 1449, 36, [(21, false), (63, true)]⟩,
  ⟨1442, 1450, 21, [(63, true)]⟩,
  ⟨1428, 938, 50, [(8, false), (22, false), (36, false), (49, true)]⟩,
  ⟨1447, 1452, 36, [(8, false), (22, false), (49, true)]⟩,
  ⟨1440, 1453, 22, [(8, false), (49, true)]⟩,
  ⟨1434, 1454, 8, [(49, true)]⟩,
  ⟨148, 134, 62, [(48, true), (49, false), (63, false), (76, false)]⟩,
  ⟨1021, 1456, 76, [(48, true), (49, false), (63, false)]⟩,
  ⟨1455, 1457, 49, [(48, true), (63, false)]⟩,
  ⟨1451, 1458, 63, [(48, true)]⟩,
  ⟨1447, 875, 36, [(8, false), (22, false), (35, true)]⟩,
  ⟨1440, 1460, 22, [(8, false), (35, true)]⟩,
  ⟨1434, 1461, 8, [(35, true)]⟩,
  ⟨1434, 93, 8, [(7, true)]⟩,
  ⟨120, 964, 34, [(6, true), (7, false), (21, false), (35, false), (48, false)]⟩,
  ⟨1463, 1464, 7, [(6, true), (21, false), (35, false), (48, false)]⟩,
  ⟨1442, 1465, 21, [(6, true), (35, false), (48, false)]⟩,
  ⟨1462, 1466, 35, [(6, true), (48, false)]⟩,
  ⟨1459, 1467, 48, [(6, true)]⟩,
  ⟨1021, 148, 76, [(62, true), (63, false)]⟩,
  ⟨134, 892, 48, [(20, true), (21, false), (35, false), (49, false), (62, false)]⟩,
  ⟨1469, 1470, 62, [(20, true), (21, false), (35, false), (49, false), (63, false)]⟩,
  ⟨1442, 1471, 21, [(20, true), (35, false), (49, false), (63, false)]⟩,
  ⟨1462, 1472, 35, [(20, true), (49, false), (63, false)]⟩,
  ⟨1455, 1473, 49, [(20, true), (63, false)]⟩,
  ⟨1451, 1474, 63, [(20, true)]⟩,
  ⟨148, 255, 62, [(34, true), (35, false), (49, false), (63, false), (76, false)]⟩,
  ⟨1021, 1476, 76, [(34, true), (35, false), (49, false), (63, false)]⟩,
  ⟨1462, 1477, 35, [(34, true), (49, false), (63, false)]⟩,
  ⟨1455, 1478, 49, [(34, true), (63, false)]⟩,
  ⟨1451, 1479, 63, [(34, true)]⟩,
  ⟨1469, 971, 62, [(6, false), (20, false), (34, false), (48, false), (63, false)]⟩,
  ⟨1457, 1481, 48, [(6, false), (20, false), (34, false), (49, false), (63, false)]⟩,
  ⟨1455, 1482, 49, [(6, false), (20, false), (34, false), (63, false)]⟩,
  ⟨1451, 1483, 63, [(6, false), (20, false), (34, false)]⟩,
  ⟨1480, 1484, 34, [(6, false), (20, false)]⟩,
  ⟨1475, 1485, 20, [(6, false)]⟩,
  ⟨1468, 1486, 6, []⟩
]

private def certSteps : List ResStep :=
  certSteps_0 ++ certSteps_1 ++ certSteps_2 ++ certSteps_3 ++ certSteps_4 ++ certSteps_5 ++ certSteps_6

set_option maxHeartbeats 2000000 in
private theorem cert_ok :
    runSteps 11 5 (loadInit 11 (ClsRaw (RingList 6 14) 0 1) 0 CTree.empty)
      (ClsRaw (RingList 6 14) 0 1).length certSteps = true := by
  decide +kernel

private theorem prove_empty (R : Finset (ℕ × Bool) → Prop)
    (hF : ∀ D ∈ (([{(0, true)}, {(1, false)}] : List (Finset (ℕ × Bool))) ++
      (List.range (RingList 6 14).length).map (fun v => (insert (v, false) (((RingList 6 14).getD v []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
      (List.range (RingList 6 14).length).map (fun v => (insert (v, true) (((RingList 6 14).getD v []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))), R D)
    (hRes : ∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ 5 →
      R (C1.erase (x, true) ∪ C2.erase (x, false))) :
    R ∅ := by
  have hinit : ∀ c ∈ ClsRaw (RingList 6 14) 0 1, R c.toFinset := by
    intro c hc
    apply hF
    rw [← ClsRaw_map_toFinset]
    exact List.mem_map_of_mem hc
  have htree := loadInit_valid 11 R (ClsRaw (RingList 6 14) 0 1) 0 CTree.empty
    (CTreeValid_empty 11 R) hinit
  exact runSteps_sound 11 5 R hRes certSteps _ _ htree cert_ok

end PEqualNP.Outside.L_lib_28518_aux

theorem PEqualNP.Outside.L_lib_28518 : (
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
¬ Der (Cls (Ring 6 14) 0 1) 5 ∅)
) := by
  intro hnot
  apply hnot
  intro R hF hRes
  exact PEqualNP.Outside.L_lib_28518_aux.prove_empty R hF hRes
