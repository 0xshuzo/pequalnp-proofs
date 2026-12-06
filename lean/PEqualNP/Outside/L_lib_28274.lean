import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28274

def LitTrue (p q : ℕ → ℕ) (n k : ℕ) : Prop :=
  if k < n then ∃ i, p i = k else ∃ j, q j = k - n

def Sat (p q : ℕ → ℕ) (n pos neg : ℕ) : Prop :=
  (∃ k, pos.testBit k = true ∧ LitTrue p q n k) ∨
  (∃ k, neg.testBit k = true ∧ ¬ LitTrue p q n k)

def SatAssign (p q : ℕ → ℕ) (n T F : ℕ) : Prop :=
  (∀ k, T.testBit k = true → LitTrue p q n k) ∧
  (∀ k, F.testBit k = true → ¬ LitTrue p q n k)

def isSingleton (m : ℕ) : Bool :=
  m == (1 <<< m.log2)

private theorem testBit_eq_of_isSingleton {m k : ℕ} (hm : isSingleton m = true)
    (hk : m.testBit k = true) : k = m.log2 := by
  simp only [isSingleton, beq_iff_eq, Nat.shiftLeft_eq, one_mul] at hm
  rw [hm, Nat.testBit_two_pow] at hk
  simpa [eq_comm] using hk

def rupHints (db : List (ℕ × ℕ)) (T F : ℕ) : List ℕ → Bool
  | [] => false
  | h :: hs =>
    if h < db.length then
      let c := db.getD h (0, 0)
      let rp := c.1 ^^^ (c.1 &&& F)
      let rn := c.2 ^^^ (c.2 &&& T)
      if rp == 0 && rn == 0 then true
      else if rn == 0 && isSingleton rp then rupHints db (T ||| rp) F hs
      else if rp == 0 && isSingleton rn then rupHints db T (F ||| rn) hs
      else false
    else false

private theorem testBit_diff {a b k : ℕ} :
    (a ^^^ (a &&& b)).testBit k = (a.testBit k && !(b.testBit k)) := by
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit k <;> cases b.testBit k <;> rfl

private theorem diff_zero_elim {a b k : ℕ} (hzero : (a ^^^ (a &&& b)) = 0)
    (ha : a.testBit k = true) : b.testBit k = true := by
  have ht : (a ^^^ (a &&& b)).testBit k = false := by rw [hzero]; simp
  rw [testBit_diff, ha] at ht
  simpa using ht

theorem rupHints_sound (p q : ℕ → ℕ) (n : ℕ) (db : List (ℕ × ℕ))
    (hdb : ∀ c ∈ db, Sat p q n c.1 c.2) :
    ∀ hs T F, rupHints db T F hs = true → SatAssign p q n T F → False := by
  intro hs
  induction hs with
  | nil => intro T F h _; simp [rupHints] at h
  | cons h hs ih =>
    intro T F hr ⟨hT, hF⟩
    dsimp only [rupHints] at hr
    split at hr
    · rename_i hlt
      set c := db.getD h (0, 0)
      have hsat : Sat p q n c.1 c.2 := by
        dsimp only [c]
        rw [List.getD_eq_getElem _ _ hlt]
        exact hdb _ (List.getElem_mem hlt)
      set rp := c.1 ^^^ (c.1 &&& F)
      set rn := c.2 ^^^ (c.2 &&& T)
      split at hr
      · rename_i hzero
        simp only [Bool.and_eq_true, beq_iff_eq] at hzero
        rcases hsat with ⟨k, hk1, hk2⟩ | ⟨k, hk1, hk2⟩
        · exact hF k (diff_zero_elim hzero.1 hk1) hk2
        · exact hk2 (hT k (diff_zero_elim hzero.2 hk1))
      · split at hr
        · rename_i hs1
          simp only [Bool.and_eq_true, beq_iff_eq] at hs1
          apply ih (T ||| rp) F hr
          refine ⟨fun k hk => ?_, hF⟩
          rw [Nat.testBit_or, Bool.or_eq_true] at hk
          rcases hk with hk | hk
          · exact hT k hk
          · have hkeq := testBit_eq_of_isSingleton hs1.2 hk
            rcases hsat with ⟨k', hk'1, hk'2⟩ | ⟨k', hk'1, hk'2⟩
            · have hk'F : F.testBit k' = false := by
                by_contra htf
                have htf' : F.testBit k' = true := by cases F.testBit k' <;> simp_all
                exact hF k' htf' hk'2
              have hrp : rp.testBit k' = true := by
                simp only [rp, testBit_diff, hk'1, hk'F, Bool.not_false, Bool.and_true]
              have hk'eq := testBit_eq_of_isSingleton hs1.2 hrp
              rw [hkeq, ← hk'eq]
              exact hk'2
            · exact False.elim (hk'2 (hT k' (diff_zero_elim hs1.1 hk'1)))
        · split at hr
          · rename_i hs2
            simp only [Bool.and_eq_true, beq_iff_eq] at hs2
            apply ih T (F ||| rn) hr
            refine ⟨hT, fun k hk => ?_⟩
            rw [Nat.testBit_or, Bool.or_eq_true] at hk
            rcases hk with hk | hk
            · exact hF k hk
            · have hkeq := testBit_eq_of_isSingleton hs2.2 hk
              rcases hsat with ⟨k', hk'1, hk'2⟩ | ⟨k', hk'1, hk'2⟩
              · exact False.elim (hF k' (diff_zero_elim hs2.1 hk'1) hk'2)
              · have hk'T : T.testBit k' = false := by
                  by_contra htt
                  have htt' : T.testBit k' = true := by cases T.testBit k' <;> simp_all
                  exact False.elim (hk'2 (hT k' htt'))
                have hrn : rn.testBit k' = true := by
                  simp only [rn, testBit_diff, hk'1, hk'T, Bool.not_false, Bool.and_true]
                have hk'eq := testBit_eq_of_isSingleton hs2.2 hrn
                rw [hkeq, ← hk'eq]
                exact hk'2
          · simp at hr
    · simp at hr

def checkSteps (db : List (ℕ × ℕ)) : List ((ℕ × ℕ) × List ℕ) → Bool
  | [] => true
  | ((p, n), hs) :: rest =>
    rupHints db n p hs && checkSteps (db ++ [(p, n)]) rest

theorem checkSteps_sound (p q : ℕ → ℕ) (n : ℕ) :
    ∀ steps db, (∀ c ∈ db, Sat p q n c.1 c.2) → checkSteps db steps = true →
      ∀ s ∈ steps, Sat p q n s.1.1 s.1.2 := by
  intro steps
  induction steps with
  | nil => intro db _ _ s hs; simp at hs
  | cons st rest ih =>
    intro db hdb hc s hs
    simp only [checkSteps, Bool.and_eq_true] at hc
    have hsat : Sat p q n st.1.1 st.1.2 := by
      by_contra hnot
      apply rupHints_sound p q n db hdb st.2 st.1.2 st.1.1 hc.1
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · by_contra hlit
        exact hnot (Or.inr ⟨k, hk, hlit⟩)
      · intro hlit
        exact hnot (Or.inl ⟨k, hk, hlit⟩)
    rcases List.mem_cons.1 hs with rfl | hs'
    · exact hsat
    · apply ih (db ++ [st.1]) _ hc.2 s hs'
      intro c hc'
      rcases List.mem_append.1 hc' with hc1 | hc2
      · exact hdb c hc1
      · simp only [List.mem_singleton] at hc2
        rw [hc2]
        exact hsat

def maskOf (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: ys => (if y < n then 1 <<< y else 0) ||| maskOf n ys

def maskOfShift (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: ys => (if y < n then 1 <<< (n + y) else 0) ||| maskOfShift n ys

private theorem maskOf_testBit {n y : ℕ} {L : List ℕ} (hy : y ∈ L) (hlt : y < n) :
    (maskOf n L).testBit y = true := by
  induction L with
  | nil => simp at hy
  | cons a ys ih =>
    rcases List.mem_cons.1 hy with rfl | hy'
    · simp [maskOf, hlt, Nat.testBit_or, Nat.shiftLeft_eq]
    · simp [maskOf, Nat.testBit_or, ih hy']

private theorem maskOfShift_testBit {n y : ℕ} {L : List ℕ} (hy : y ∈ L) (hlt : y < n) :
    (maskOfShift n L).testBit (n + y) = true := by
  induction L with
  | nil => simp at hy
  | cons a ys ih =>
    rcases List.mem_cons.1 hy with rfl | hy'
    · simp [maskOfShift, hlt, Nat.testBit_or, Nat.shiftLeft_eq]
    · simp [maskOfShift, Nat.testBit_or, ih hy']

def initClauses (N : List (List ℕ)) (u v : ℕ) : List (ℕ × ℕ) :=
  let n := N.length
  [(1 <<< u, 0), (1 <<< (n + v), 0)] ++
  ((List.range n).flatMap fun x =>
    [ (0, (1 <<< x) ||| (1 <<< (n + x))),
      (maskOf n (N.getD x []), 1 <<< x),
      (maskOfShift n (N.getD x []), 1 <<< (n + x)) ])

private theorem walk_lt (N : List (List ℕ)) (w : ℕ → ℕ) (hw : ∀ j, w (j + 1) ∈ N.getD (w j) [])
    (j : ℕ) : w j < N.length := by
  by_contra h
  have hmem := hw j
  rw [List.getD_eq_default _ _ (by omega)] at hmem
  simp at hmem

theorem initClauses_sound (N : List (List ℕ)) (u v : ℕ) (p q : ℕ → ℕ)
    (hp : p 0 = u) (hq : q 0 = v)
    (hs : ∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) []))
    (hd : ∀ i j : ℕ, p i ≠ q j) :
    ∀ c ∈ initClauses N u v, Sat p q N.length c.1 c.2 := by
  intro c hc
  have hpu : u < N.length := by rw [← hp]; exact walk_lt N p (fun i => (hs i).1) 0
  simp only [initClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range] at hc
  rcases hc with (rfl | rfl) | ⟨x, hx, hc⟩
  · refine Or.inl ⟨u, ?_, ?_⟩
    · simp [Nat.shiftLeft_eq]
    · simp [LitTrue, hpu]; exact ⟨0, hp⟩
  · refine Or.inl ⟨N.length + v, ?_, ?_⟩
    · simp [Nat.shiftLeft_eq]
    · simp [LitTrue, show ¬ (N.length + v < N.length) by omega]; exact ⟨0, hq⟩
  · rcases hc with rfl | rfl | rfl
    · by_cases hex : ∃ i, p i = x
      · refine Or.inr ⟨N.length + x, ?_, ?_⟩
        · simp [Nat.testBit_or, Nat.shiftLeft_eq]
        · simp only [LitTrue, show ¬ (N.length + x < N.length) by omega, ↓reduceIte,
            Nat.add_sub_cancel_left]
          intro ⟨j, hj⟩
          obtain ⟨i, hi⟩ := hex
          exact hd i j (hi.trans hj.symm)
      · refine Or.inr ⟨x, ?_, ?_⟩
        · simp [Nat.testBit_or, Nat.shiftLeft_eq]
        · simp [LitTrue, show x < N.length from hx, hex]
    · by_cases hex : ∃ i, p i = x
      · obtain ⟨i, hi⟩ := hex
        have hmem : p (i + 1) ∈ N.getD x [] := by rw [← hi]; exact (hs i).1
        have hlt : p (i + 1) < N.length := walk_lt N p (fun k => (hs k).1) (i + 1)
        refine Or.inl ⟨p (i + 1), maskOf_testBit hmem hlt, ?_⟩
        simp [LitTrue, hlt]
      · refine Or.inr ⟨x, ?_, ?_⟩
        · simp [Nat.shiftLeft_eq]
        · simp [LitTrue, show x < N.length from hx, hex]
    · by_cases hex : ∃ j, q j = x
      · obtain ⟨j, hj⟩ := hex
        have hmem : q (j + 1) ∈ N.getD x [] := by rw [← hj]; exact (hs j).2
        have hlt : q (j + 1) < N.length := walk_lt N q (fun k => (hs k).2) (j + 1)
        refine Or.inl ⟨N.length + q (j + 1), maskOfShift_testBit hmem hlt, ?_⟩
        simp [LitTrue, show ¬ (N.length + q (j + 1) < N.length) by omega]
      · refine Or.inr ⟨N.length + x, ?_, ?_⟩
        · simp [Nat.shiftLeft_eq]
        · simp [LitTrue, show ¬ (N.length + x < N.length) by omega, hex]

def hasEmpty (steps : List ((ℕ × ℕ) × List ℕ)) : Bool :=
  steps.any (fun s => s.1.1 == 0 && s.1.2 == 0)

theorem lrat_sound (N : List (List ℕ)) (u v : ℕ) (steps : List ((ℕ × ℕ) × List ℕ))
    (hc : checkSteps (initClauses N u v) steps = true)
    (he : hasEmpty steps = true) :
    ¬ (∃ p q : ℕ → ℕ, p 0 = u ∧ q 0 = v ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  rintro ⟨p, q, hp, hq, hs, hd⟩
  have hsteps := checkSteps_sound p q N.length steps (initClauses N u v)
    (initClauses_sound N u v p q hp hq hs hd) hc
  simp only [hasEmpty, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨s, hs_mem, hs1, hs2⟩ := he
  have h00 := hsteps s hs_mem
  rw [hs1, hs2] at h00
  rcases h00 with ⟨k, hk, _⟩ | ⟨k, hk, _⟩ <;> simp at hk

def NN : List (List ℕ) := [[1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 2, 10, 11, 12, 13, 14, 15, 16], [0, 1, 17, 18, 19, 20, 21, 22, 23], [1, 2, 4, 5, 6, 7, 8, 9], [1, 2, 5, 6, 7, 8, 9], [1, 2, 6, 7, 8, 9], [1, 2, 7, 8, 9], [1, 2, 8, 9], [1, 2, 9], [1, 2], [0, 2, 11, 12, 13, 14, 15, 16], [0, 2, 12, 13, 14, 15, 16], [0, 2, 13, 14, 15, 16], [0, 2, 14, 15, 16], [0, 2, 15, 16], [0, 2, 16], [0, 2], [0, 1, 18, 19, 20, 21, 22, 23], [0, 1, 19, 20, 21, 22, 23], [0, 1, 20, 21, 22, 23], [0, 1, 21, 22, 23], [0, 1, 22, 23], [0, 1, 23], [0, 1]]

def certSteps : List ((ℕ × ℕ) × List ℕ) := [((0, 1073741824), [0, 20]), ((902, 0), [0, 21]), ((0, 524288), [1, 59]), ((263882840997888, 0), [1, 61]), ((130948, 140737488355328), [75, 5, 6, 73, 2]), ((16121856, 1108101562372), [76, 8, 52, 31, 2, 5, 9]), ((130052, 140737488355330), [5, 6, 73, 2]), ((7797760, 141845589917696), [50, 71, 29, 79, 80, 27, 78, 24]), ((130820, 140737488355456), [80, 24]), ((7798528, 141836999983232), [76, 74, 81, 50, 71, 23, 82, 8, 52, 2, 9, 5, 28, 19, 16, 13, 4]), ((8606056448, 1099511627780), [76, 74, 8, 52, 2, 9, 5, 28, 25, 19, 16, 13, 4]), ((7798272, 141836999983104), [50, 71, 81, 84, 80, 27, 83, 78]), ((7797760, 141836999983104), [50, 71, 81, 84, 80, 85, 30]), ((7796736, 141836999983616), [86, 50, 71, 29, 84, 30, 33, 5, 2, 73]), ((774, 0), [75, 24]), ((518, 0), [27, 88]), ((129540, 140737488356352), [33, 2, 73, 5, 89]), ((16121856, 1099511627780), [79, 84]), ((7795200, 141836999983104), [71, 91, 50, 89, 5, 73, 2, 36, 86, 90]), ((7794688, 141836999983104), [71, 91, 50, 92, 87, 30, 36, 5, 2, 73]), ((6, 0), [89, 30]), ((7782400, 141836999983104), [71, 91, 94, 5, 73, 2, 50, 42, 93, 39]), ((7766016, 141836999983104), [71, 91, 94, 5, 73, 2, 50, 95, 45]), ((7733248, 141836999983104), [71, 50, 91, 94, 5, 73, 2, 96, 48]), ((4, 140737488355328), [94, 5, 73, 2, 51, 48, 45, 42, 39, 36, 80, 33]), ((33554432, 140737488355328), [74, 98, 8, 73, 31, 28, 25, 19, 16, 13, 4]), ((7733248, 140737488355328), [76, 99, 5, 98, 8, 71, 97, 9, 2, 49, 46, 43, 40, 37, 34, 7]), ((16777216, 140737488355328), [99, 98, 8, 52, 49, 46, 43, 40, 37, 34, 7]), ((7340032, 140737488355328), [76, 101, 2, 99, 5, 71, 57, 100, 54]), ((6291456, 140737488355328), [101, 2, 99, 5, 71, 102, 63]), ((4194304, 140737488355328), [101, 2, 99, 5, 71, 103, 66]), ((0, 140737488355328), [71, 99, 5, 101, 2, 104, 69]), ((15990787, 4), [76, 9, 54]), ((8388611, 0), [76, 69, 94, 66, 63, 57, 106]), ((3, 0), [72, 107]), ((105553166598144, 0), [105, 77, 64]), ((70368794509312, 0), [105, 67, 109]), ((50331648, 0), [105, 70, 110]), ((100663296, 0), [74, 111, 31, 28, 25, 19, 16, 13, 4]), ((129029, 2), [6, 33]), ((1, 0), [108, 5, 112, 8, 51, 48, 45, 42, 39, 36, 113]), ((0, 16777216), [114, 2]), ((33554432, 0), [115, 111]), ((0, 2), [116, 5]), ((4, 0), [117, 94]), ((0, 67108864), [118, 8]), ((0, 1099511627776), [119, 115, 52]), ((0, 549755813888), [119, 115, 120, 49]), ((0, 274877906944), [121, 115, 119, 120, 46]), ((0, 137438953472), [122, 115, 119, 121, 120, 43]), ((0, 68719476736), [123, 115, 119, 122, 121, 120, 40]), ((0, 34359738368), [124, 115, 119, 123, 122, 121, 120, 37]), ((0, 17179869184), [125, 115, 119, 124, 123, 122, 121, 120, 34]), ((0, 0), [126, 125, 115, 119, 116, 124, 123, 122, 121, 120, 7])]

theorem certOk : checkSteps (initClauses NN 6 19) certSteps = true ∧
    hasEmpty certSteps = true := by decide +kernel

end PEqualNP.Outside.L_lib_28274

theorem PEqualNP.Outside.L_lib_28274 : (
  let N : List (List ℕ) := [[1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 2, 10, 11, 12, 13, 14, 15, 16], [0, 1, 17, 18, 19, 20, 21, 22, 23], [1, 2, 4, 5, 6, 7, 8, 9], [1, 2, 5, 6, 7, 8, 9], [1, 2, 6, 7, 8, 9], [1, 2, 7, 8, 9], [1, 2, 8, 9], [1, 2, 9], [1, 2], [0, 2, 11, 12, 13, 14, 15, 16], [0, 2, 12, 13, 14, 15, 16], [0, 2, 13, 14, 15, 16], [0, 2, 14, 15, 16], [0, 2, 15, 16], [0, 2, 16], [0, 2], [0, 1, 18, 19, 20, 21, 22, 23], [0, 1, 19, 20, 21, 22, 23], [0, 1, 20, 21, 22, 23], [0, 1, 21, 22, 23], [0, 1, 22, 23], [0, 1, 23], [0, 1]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 19 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))) := by
  exact PEqualNP.Outside.L_lib_28274.lrat_sound _ 6 19 PEqualNP.Outside.L_lib_28274.certSteps PEqualNP.Outside.L_lib_28274.certOk.1 PEqualNP.Outside.L_lib_28274.certOk.2
