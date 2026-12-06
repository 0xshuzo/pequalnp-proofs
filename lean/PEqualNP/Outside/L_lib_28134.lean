import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28134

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

def NN : List (List ℕ) := [[1, 9, 16], [3, 9], [1, 3, 4, 6, 7], [4, 10, 11], [5, 11], [6, 12, 13], [7, 13], [8, 14, 15], [0, 15], [10, 16, 17], [11, 17], [12, 18, 19], [13, 19], [14, 20, 21], [15, 21], [0, 22], [2, 17], [2, 18], [2, 19], [2, 20], [2, 21], [2, 22], [0, 2]]

def certSteps : List ((ℕ × ℕ) × List ℕ) := [((0, 8388608), [0, 2]), ((66050, 0), [0, 3]), ((0, 4), [1, 8]), ((1828716544, 0), [1, 10]), ((274877906944, 2147483648), [71, 28]), ((35184372088832, 274877906944), [71, 49]), ((131072, 65536), [73, 51]), ((262144, 131072), [73, 54]), ((524288, 262144), [73, 57]), ((1048576, 524288), [73, 60]), ((2097152, 1048576), [73, 63]), ((4194304, 2097152), [73, 66]), ((532480, 0), [79, 78, 77, 39, 36, 33, 30, 72, 6, 5, 11, 12, 14, 15, 18, 20, 21, 74, 23]), ((2099200, 0), [81, 80, 83, 41, 42, 45, 47, 75, 44, 25, 22, 79, 78, 77, 33, 30, 72, 6, 5, 11, 12, 74, 14]), ((2097664, 0), [84, 35, 81, 80, 83, 41, 42, 45, 47, 75, 44, 25, 22, 79, 36, 38, 19, 16, 78, 77, 72, 6, 5, 11, 74]), ((2097152, 0), [81, 80, 79, 78, 77, 83, 41, 42, 44, 45, 47, 75, 25, 22, 84, 35, 36, 38, 19, 16, 85, 29, 30, 32, 13, 7, 74]), ((0, 17592186044416), [86, 65]), ((4194304, 0), [86, 82]), ((0, 35184372088832), [88, 68]), ((0, 274877906944), [89, 76]), ((0, 2147483648), [90, 75]), ((0, 137438953472), [90, 87, 46]), ((0, 1073741824), [90, 92, 91, 25]), ((26440957952, 0), [93, 13, 74, 5, 7, 72, 29]), ((67174400, 16777216), [5, 7, 72, 29]), ((537395200, 268437504), [79, 83, 36, 41, 38, 19]), ((536870912, 268437504), [92, 87, 96, 59, 80, 62, 43, 40, 19]), ((9126871040, 2048), [35, 94, 16, 97]), ((0, 68719476736), [87, 92, 41, 43, 83, 62, 80]), ((0, 536870912), [99, 93, 22]), ((131072, 2048), [93, 100, 77, 35, 98, 97, 32, 16, 30, 72, 6, 5, 11, 74]), ((131072, 0), [93, 100, 77, 101, 33, 30, 72, 6, 5, 11, 12, 74, 14]), ((0, 1099511627776), [102, 53]), ((262144, 0), [102, 78]), ((0, 2199023255552), [104, 56]), ((524288, 0), [104, 79]), ((0, 4398046511104), [106, 59]), ((1048576, 0), [106, 80]), ((0, 34359738368), [107, 99, 40]), ((0, 8796093022208), [108, 62]), ((0, 17179869184), [109, 105, 107, 37]), ((0, 268435456), [109, 100, 99, 19]), ((0, 8589934592), [111, 103, 34]), ((0, 134217728), [112, 111, 16]), ((0, 67108864), [114, 113, 111, 13]), ((65536, 0), [114, 100, 111, 113, 94]), ((16777216, 0), [115, 100, 114, 93, 74]), ((0, 549755813888), [116, 50]), ((0, 2), [117, 5]), ((4294967296, 0), [117, 115, 7]), ((0, 0), [120, 118, 113, 103, 31])]

theorem certOk : checkSteps (initClauses NN 0 2) certSteps = true ∧
    hasEmpty certSteps = true := by decide +kernel

end PEqualNP.Outside.L_lib_28134

theorem PEqualNP.Outside.L_lib_28134 : (
  let N : List (List ℕ) := [[1, 9, 16], [3, 9], [1, 3, 4, 6, 7], [4, 10, 11], [5, 11], [6, 12, 13], [7, 13], [8, 14, 15], [0, 15], [10, 16, 17], [11, 17], [12, 18, 19], [13, 19], [14, 20, 21], [15, 21], [0, 22], [2, 17], [2, 18], [2, 19], [2, 20], [2, 21], [2, 22], [0, 2]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))) := by
  exact PEqualNP.Outside.L_lib_28134.lrat_sound _ 0 2 PEqualNP.Outside.L_lib_28134.certSteps PEqualNP.Outside.L_lib_28134.certOk.1 PEqualNP.Outside.L_lib_28134.certOk.2
