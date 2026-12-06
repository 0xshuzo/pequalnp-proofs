import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28209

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

def NN : List (List ℕ) := [[1, 7, 12, 17], [2, 7, 8], [4, 8, 9], [1, 2, 4, 5, 6], [5, 9, 10], [6, 10, 11], [0, 11], [8, 12, 13], [9, 13, 14], [10, 14, 15], [11, 15, 16], [0, 16], [13, 17, 18], [14, 18, 19], [15, 19, 20], [16, 20, 21], [0, 21], [3, 18], [3, 19], [3, 20], [3, 21], [0, 1, 3, 17, 19]]

def certSteps : List ((ℕ × ℕ) × List ℕ) := [((0, 4194304), [0, 2]), ((135298, 0), [0, 3]), ((0, 8), [1, 11]), ((494927872, 0), [1, 13]), ((8589934592, 268435456), [68, 22]), ((274877906944, 8589934592), [68, 37]), ((8796093022208, 274877906944), [68, 52]), ((262144, 131072), [70, 54]), ((524288, 262144), [70, 57]), ((1048576, 524288), [70, 60]), ((2097152, 1048576), [70, 63]), ((260096, 0), [33, 30, 27, 24, 69, 5, 6, 8, 9, 14, 15, 17, 18, 71, 20]), ((268628992, 0), [30, 27, 24, 69, 5, 6, 8, 9, 14, 15, 71, 17]), ((469905664, 0), [24, 69, 5, 6, 71, 8]), ((469921792, 0), [81, 26, 27, 29, 10, 71, 5, 7, 69, 23]), ((258048, 0), [79, 35, 72, 80, 32, 19, 82, 14, 16, 29, 27, 24, 9, 69, 6]), ((2162688, 0), [78, 77, 76, 75, 48, 45, 42, 39, 83]), ((4297080832, 0), [78, 77, 76, 75, 42, 39, 84, 50, 73, 72, 19, 82, 14, 16, 29, 27, 24, 9, 69, 6]), ((2113536, 0), [84, 50, 73, 72, 78, 77, 76, 75, 42, 39, 85, 32, 34, 80, 47]), ((2105344, 0), [84, 50, 73, 78, 77, 86, 45, 47, 34, 72, 19, 44, 31, 16, 76, 75, 39, 81, 26, 10, 71, 5, 7, 69, 23]), ((2097152, 0), [78, 77, 76, 75, 84, 50, 73, 72, 86, 44, 45, 47, 34, 31, 19, 16, 87, 41, 28, 10, 71, 5, 7, 23, 25, 69, 38]), ((0, 8796093022208), [88, 65]), ((0, 274877906944), [89, 74]), ((0, 8589934592), [90, 73]), ((0, 268435456), [91, 72]), ((1828716544, 0), [92, 71, 7]), ((0, 137438969856), [90, 89, 47, 49, 62, 77, 45]), ((0, 2147500032), [91, 90, 44, 94, 34, 31]), ((262144, 2147491840), [89, 91, 90, 95, 42, 59, 77, 62, 49, 46, 34, 31]), ((54962159616, 0), [25, 10, 93]), ((262144, 68719484928), [90, 89, 44, 42, 59, 77, 62, 49, 46]), ((262144, 137438961664), [90, 89, 49, 94, 62, 42, 77]), ((17180131328, 8192), [90, 91, 92, 41, 96, 98, 28, 99, 34, 19, 16, 97]), ((17179869184, 8192), [89, 90, 91, 92, 41, 100, 76, 59, 77, 62, 49, 46, 34, 19, 31, 16, 28, 97]), ((131072, 532480), [89, 90, 91, 92, 101, 38, 41, 59, 77, 62, 49, 46, 34, 19, 31, 16, 28, 10, 71, 93, 5, 23, 69]), ((131072, 8192), [90, 91, 92, 101, 38, 41, 102, 76, 96, 98, 99, 28, 34, 19, 16, 10, 71, 93, 5, 23, 69]), ((0, 8192), [41, 101, 103, 53, 75, 40, 56]), ((0, 262144), [89, 90, 91, 92, 56, 76, 59, 77, 62, 49, 46, 34, 43, 19, 31, 16, 28, 10, 97, 71, 93, 38, 40, 5, 23, 53, 69]), ((0, 131072), [105, 75]), ((0, 4096), [105, 104, 106, 39]), ((6576668672, 0), [107, 106, 92, 104, 16, 81, 26, 10, 71, 93, 5, 23, 69]), ((4429185024, 0), [107, 106, 104, 92, 108, 29, 95, 27, 82, 24, 14, 69, 9, 6]), ((4294967296, 0), [91, 92, 19, 109]), ((0, 1024), [110, 32]), ((137438953472, 0), [110, 90, 91, 34]), ((0, 32768), [112, 47]), ((4398046511104, 0), [112, 89, 90, 49]), ((0, 16384), [112, 94]), ((65536, 0), [113, 106, 115, 104, 107, 83]), ((0, 0), [113, 115, 92, 104, 111, 107, 106, 80])]

theorem certOk : checkSteps (initClauses NN 0 3) certSteps = true ∧
    hasEmpty certSteps = true := by decide +kernel

end PEqualNP.Outside.L_lib_28209

theorem PEqualNP.Outside.L_lib_28209 : (
  let N : List (List ℕ) := [[1, 7, 12, 17], [2, 7, 8], [4, 8, 9], [1, 2, 4, 5, 6], [5, 9, 10], [6, 10, 11], [0, 11], [8, 12, 13], [9, 13, 14], [10, 14, 15], [11, 15, 16], [0, 16], [13, 17, 18], [14, 18, 19], [15, 19, 20], [16, 20, 21], [0, 21], [3, 18], [3, 19], [3, 20], [3, 21], [0, 1, 3, 17, 19]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))) := by
  exact PEqualNP.Outside.L_lib_28209.lrat_sound _ 0 3 PEqualNP.Outside.L_lib_28209.certSteps PEqualNP.Outside.L_lib_28209.certOk.1 PEqualNP.Outside.L_lib_28209.certOk.2
