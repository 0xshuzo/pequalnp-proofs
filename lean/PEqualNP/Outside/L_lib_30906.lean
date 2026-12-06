import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30906_aux

inductive Op where
  | l (c : Nat) : Op
  | e (v : Nat) : Op
  | c (col v : Nat) : Op
  | s (v m : Nat) : Op

def maskOf (n : Nat) : List Nat → Nat
  | [] => 0
  | w :: ws => (if w < n then 2 ^ w else 0) ||| maskOf n ws

theorem maskOf_bit {n w : Nat} {L : List Nat} (hw : w ∈ L) (hlt : w < n) :
    (maskOf n L).testBit w = true := by
  induction L with
  | nil => cases hw
  | cons a ws ih =>
    rcases List.mem_cons.mp hw with rfl | h
    · simp only [maskOf, hlt, ↓reduceIte, Nat.testBit_or, Nat.testBit_two_pow,
        decide_true, Bool.true_or]
    · simp only [maskOf, Nat.testBit_or, ih h, Bool.or_true]

theorem bit_of_maskOf {n w : Nat} {L : List Nat} (h : (maskOf n L).testBit w = true) :
    w < n ∧ w ∈ L := by
  induction L with
  | nil => simp only [maskOf, Nat.zero_testBit, Bool.false_eq_true] at h
  | cons a ws ih =>
    simp only [maskOf, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · rename_i ha
        simp only [Nat.testBit_two_pow, decide_eq_true_eq] at h
        subst h
        exact ⟨ha, List.mem_cons_self⟩
      · simp only [Nat.zero_testBit, Bool.false_eq_true] at h
    · obtain ⟨hlt, hmem⟩ := ih h
      exact ⟨hlt, List.mem_cons_of_mem a hmem⟩

theorem exists_bit_of_ne_zero {x : Nat} (hx : x ≠ 0) : ∃ w, x.testBit w = true := by
  by_contra h
  apply hx
  apply Nat.eq_of_testBit_eq
  intro w
  simp only [Nat.zero_testBit]
  cases hb : x.testBit w
  · rfl
  · exact (h ⟨w, hb⟩).elim

theorem sub_allMask_bit {n col w : Nat} (hle : col ≤ 2 ^ n - 1) :
    (2 ^ n - 1 - col).testBit w = (decide (w < n) && !(col.testBit w)) := by
  have hlt : col < 2 ^ n := by
    have : 0 < 2 ^ n := Nat.two_pow_pos n
    omega
  rw [Nat.sub_sub, Nat.add_comm 1 col, Nat.testBit_two_pow_sub_succ hlt]

theorem div_pow2_mod2 {x w : Nat} : ((x / 2 ^ w) % 2 == 1) = x.testBit w := by
  rw [Nat.testBit_eq_decide_div_mod_eq]; rfl

theorem div_pow2_ne {x s t : Nat} (h : (x / 2 ^ s) % 2 ≠ (x / 2 ^ t) % 2) :
    x.testBit s ≠ x.testBit t := by
  intro he
  rw [← div_pow2_mod2, ← div_pow2_mod2] at he
  have hs : (x / 2 ^ s) % 2 < 2 := Nat.mod_lt _ (by decide)
  have ht : (x / 2 ^ t) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases h1 : ((x / 2 ^ s) % 2 == 1)
  · rw [h1] at he
    have h2 : (x / 2 ^ t) % 2 ≠ 1 := beq_eq_false_iff_ne.mp he.symm
    have h1' : (x / 2 ^ s) % 2 ≠ 1 := beq_eq_false_iff_ne.mp h1
    omega
  · rw [h1] at he
    have h2 : (x / 2 ^ t) % 2 = 1 := beq_iff_eq.mp he.symm
    have h1' : (x / 2 ^ s) % 2 = 1 := beq_iff_eq.mp h1
    omega

def nMasks (n : Nat) (N : List (List Nat)) : List Nat :=
  (List.range n).map fun v => maskOf n (N.getD v [])

def closedAll (c1 c0 skip : Nat) : Nat → Nat → List Nat → List Nat → Bool
  | _, _, [], _ => true
  | _, _, _, [] => false
  | i, cs, nm :: nms, dm :: dms =>
    let ok :=
      if i == skip then true
      else
        let sm := if cs % 2 == 1 then c1 else c0
        (nm &&& sm != 0) || (dm &&& sm == dm)
    ok && closedAll c1 c0 skip (i + 1) (cs / 2) nms dms

theorem closedAll_get {c1 c0 skip : Nat} :
    ∀ (k : Nat) (nms dms : List Nat),
      nms.length = dms.length →
      closedAll c1 c0 skip k (c1 / 2 ^ k) nms dms = true →
      ∀ i, i < nms.length → k + i ≠ skip →
        let sm := if c1.testBit (k + i) then c1 else c0
        (nms.getD i 0 &&& sm ≠ 0) ∨ (dms.getD i 0 &&& sm = dms.getD i 0) := by
  intro k nms
  induction nms generalizing k with
  | nil => intro dms _ _ i hi; exact (Nat.not_lt_zero i hi).elim
  | cons nm nms ih =>
    intro dms hlen hc i hi hne
    cases dms with
    | nil => cases hlen
    | cons dm dms =>
      simp only [closedAll, Bool.and_eq_true] at hc
      cases i with
      | zero =>
        simp only [Nat.add_zero] at hne ⊢
        have h1 := hc.1
        rw [div_pow2_mod2] at h1
        simp only [beq_iff_eq, hne, ↓reduceIte, Bool.or_eq_true, bne_iff_ne] at h1
        exact h1
      | succ j =>
        have hlen' : nms.length = dms.length := Nat.succ.inj hlen
        have hne' : k + 1 + j ≠ skip := by omega
        have hdiv : c1 / 2 ^ k / 2 = c1 / 2 ^ (k + 1) := by
          rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
        have hc2 := hc.2
        rw [hdiv] at hc2
        have hrec := ih (k + 1) dms hlen' hc2 j (Nat.lt_of_succ_lt_succ hi) hne'
        have hadd : k + 1 + j = k + (j + 1) := by omega
        rw [hadd] at hrec
        exact hrec

def execStep (n allMask ps pt : Nat) (nms : List Nat) (op : Op) :
    List (List Nat) → Option (List (List Nat))
  | [] => none
  | D :: st =>
    match op with
    | .l col =>
      if col ≤ allMask && ((col / ps) % 2 != (col / pt) % 2) &&
          closedAll col (allMask - col) n 0 col nms D then some st else none
    | .e v =>
      if v < n && D.getD v 1 == 0 then some st else none
    | .c col v =>
      if v < n && col ≤ allMask && ((col / ps) % 2 != (col / pt) % 2) &&
          closedAll col (allMask - col) v 0 col nms D then
        let dm := if (col / 2 ^ v) % 2 == 1 then allMask - col else col
        some (D.set v (D.getD v 0 &&& dm) :: st)
      else none
    | .s v m =>
      if v < n && m ≤ allMask then
        some (D.set v (D.getD v 0 &&& m) :: D.set v (D.getD v 0 &&& (allMask - m)) :: st)
      else none

def execChunk (n allMask ps pt : Nat) (nms : List Nat) :
    List Op → List (List Nat) → Option (List (List Nat))
  | [], st => some st
  | op :: ops, st =>
    match execStep n allMask ps pt nms op st with
    | none => none
    | some st' => execChunk n allMask ps pt nms ops st'

def execChunks (n allMask ps pt : Nat) (nms : List Nat) :
    List (List Op) → List (List Nat) → Bool
  | [], st => st.isEmpty
  | ch :: rest, st =>
    match execChunk n allMask ps pt nms ch st with
    | none => false
    | some st' => execChunks n allMask ps pt nms rest st'

def initDom (n allMask : Nat) (N : List (List Nat)) : List Nat :=
  (List.range n).map fun v =>
    let row := N.getD v []
    if row.length < 3 then
      let excl := 2 ^ v ||| maskOf n row
      allMask - (allMask &&& excl)
    else
      maskOf n row

def Apart (M : List (List Nat)) (s t : Nat) : Prop :=
  ∃ p q : Nat → Nat, p 0 = s ∧ q 0 = t ∧
    (∀ i : Nat, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : Nat, p i ≠ q j)

theorem partition_apart {n s t : Nat} {M : List (List Nat)} {c : Nat}
    (hs : s < n) (ht : t < n) (hd : c.testBit s ≠ c.testBit t)
    (hstep : ∀ v, v < n → ∃ w ∈ M.getD v [], w < n ∧ c.testBit w = c.testBit v) :
    Apart M s t := by
  classical
  let step (v : Fin n) : Fin n := ⟨(hstep v v.isLt).choose, (hstep v v.isLt).choose_spec.2.1⟩
  let walk (a : Fin n) (i : Nat) : Fin n := Nat.rec a (fun _ v => step v) i
  have hcol (a : Fin n) (i : Nat) : c.testBit (walk a i).val = c.testBit a.val := by
    induction i with
    | zero => rfl
    | succ i ih => exact ((hstep _ (walk a i).isLt).choose_spec.2.2).trans ih
  refine ⟨fun i => (walk ⟨s, hs⟩ i).val, fun i => (walk ⟨t, ht⟩ i).val, rfl, rfl, ?_, ?_⟩
  · intro i
    exact ⟨(hstep _ (walk ⟨s, hs⟩ i).isLt).choose_spec.1,
           (hstep _ (walk ⟨t, ht⟩ i).isLt).choose_spec.1⟩
  · intro i j he
    exact hd ((hcol ⟨s, hs⟩ i).symm.trans ((congrArg c.testBit he).trans (hcol ⟨t, ht⟩ j)))

def Fits (n : Nat) (f : Nat → Nat) (D : List Nat) : Prop :=
  D.length = n ∧ ∀ v, v < n → (D.getD v 0).testBit (f v) = true

theorem getD_set_eq {D : List Nat} {v u m : Nat} (hv : v < D.length) :
    (D.set v m).getD u 0 = if u = v then m else D.getD u 0 := by
  by_cases hu : u < D.length
  · have hu' : u < (D.set v m).length := by rw [List.length_set]; exact hu
    rw [List.getD_eq_getElem _ _ hu', List.getD_eq_getElem _ _ hu, List.getElem_set]
    by_cases he : u = v
    · subst he; simp only [↓reduceIte]
    · simp only [he, Ne.symm he, ↓reduceIte]
  · have hu' : ¬ (u < (D.set v m).length) := by rw [List.length_set]; exact hu
    have hne : u ≠ v := by omega
    rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hu'),
        List.getD_eq_default _ _ (Nat.le_of_not_lt hu)]
    simp only [hne, ↓reduceIte]

theorem sm_bit {n col i w : Nat} (hle : col ≤ 2 ^ n - 1) (hw : w < n) :
    let sm := if col.testBit i then col else 2 ^ n - 1 - col
    sm.testBit w = true → col.testBit w = col.testBit i := by
  intro sm h
  dsimp only [sm] at h
  cases hi : col.testBit i
  · simp only [hi, Bool.false_eq_true, ↓reduceIte, sub_allMask_bit hle, hw,
      decide_true, Bool.true_and, Bool.not_eq_true'] at h
    exact h
  · simp only [hi, ↓reduceIte] at h
    exact h

theorem step_sound {n s t : Nat} {N M : List (List Nat)} {f : Nat → Nat}
    (hs : s < n) (ht : t < n)
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hf : ∀ v, v < n → f v < n ∧ f v ∈ M.getD v [])
    (hna : ¬ Apart M s t) (op : Op) (st st' : List (List Nat))
    (hex : execStep n (2 ^ n - 1) (2 ^ s) (2 ^ t) (nMasks n N) op st = some st')
    (hinv : ∃ D ∈ st, Fits n f D) : ∃ D ∈ st', Fits n f D := by
  cases st with
  | nil => cases hex
  | cons D rest =>
    have hnm_len : (nMasks n N).length = n := by simp only [nMasks, List.length_map, List.length_range]
    have hnm_get : ∀ i, i < n → (nMasks n N).getD i 0 = maskOf n (N.getD i []) := by
      intro i hi
      have hi' : i < (nMasks n N).length := by rw [hnm_len]; exact hi
      rw [List.getD_eq_getElem _ _ hi']
      simp only [nMasks, List.getElem_map, List.getElem_range]
    cases op with
    | l col =>
      simp only [execStep] at hex
      split at hex
      · rename_i hok
        injection hex with hst
        subst hst
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hok
        rcases hinv with ⟨D', hmem, hfit⟩
        rcases List.mem_cons.mp hmem with hDeq | hrest
        · rw [hDeq] at hfit
          exfalso
          apply hna
          apply partition_apart hs ht (div_pow2_ne hok.1.2)
          intro v hv
          have hc0 : closedAll col (2 ^ n - 1 - col) n 0 (col / 2 ^ 0) (nMasks n N) D = true := by
            rw [Nat.pow_zero, Nat.div_one]; exact hok.2
          have hcl := closedAll_get 0 (nMasks n N) D (by rw [hnm_len, hfit.1]) hc0 v
            (by rw [hnm_len]; exact hv) (by omega)
          simp only [Nat.zero_add] at hcl
          rcases hcl with hnz | heq
          · obtain ⟨w, hw⟩ := exists_bit_of_ne_zero hnz
            rw [Nat.testBit_and, Bool.and_eq_true, hnm_get v hv] at hw
            obtain ⟨hlt, hwm⟩ := bit_of_maskOf hw.1
            exact ⟨w, hN v hv w hwm, hlt, sm_bit hok.1.1 hlt hw.2⟩
          · have hfv := hfit.2 v hv
            rw [← heq, Nat.testBit_and, Bool.and_eq_true] at hfv
            exact ⟨f v, (hf v hv).2, (hf v hv).1, sm_bit hok.1.1 (hf v hv).1 hfv.2⟩
        · exact ⟨D', hrest, hfit⟩
      · cases hex
    | e v =>
      simp only [execStep] at hex
      split at hex
      · rename_i hok
        injection hex with hst
        subst hst
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
        rcases hinv with ⟨D', hmem, hfit⟩
        rcases List.mem_cons.mp hmem with hDeq | hrest
        · rw [hDeq] at hfit
          exfalso
          have hfv := hfit.2 v hok.1
          have hltD : v < D.length := by rw [hfit.1]; exact hok.1
          have h0 : D.getD v 0 = 0 := by
            rw [List.getD_eq_getElem _ _ hltD]
            have h1 := hok.2
            rw [List.getD_eq_getElem _ _ hltD] at h1
            exact h1
          rw [h0, Nat.zero_testBit] at hfv
          cases hfv
        · exact ⟨D', hrest, hfit⟩
      · cases hex
    | c col v =>
      simp only [execStep] at hex
      split at hex
      · rename_i hok
        injection hex with hst
        subst hst
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hok
        rcases hinv with ⟨D', hmem, hfit⟩
        rcases List.mem_cons.mp hmem with hDeq | hrest
        · rw [hDeq] at hfit
          have hneq : col.testBit (f v) ≠ col.testBit v := by
            intro heq_v
            apply hna
            apply partition_apart hs ht (div_pow2_ne hok.1.2)
            intro u hu
            by_cases huv : u = v
            · subst huv
              exact ⟨f u, (hf u hu).2, (hf u hu).1, heq_v⟩
            · have hc0 : closedAll col (2 ^ n - 1 - col) v 0 (col / 2 ^ 0) (nMasks n N) D = true := by
                rw [Nat.pow_zero, Nat.div_one]; exact hok.2
              have hcl := closedAll_get 0 (nMasks n N) D (by rw [hnm_len, hfit.1]) hc0 u
                (by rw [hnm_len]; exact hu) (by omega)
              simp only [Nat.zero_add] at hcl
              rcases hcl with hnz | heq
              · obtain ⟨w, hw⟩ := exists_bit_of_ne_zero hnz
                rw [Nat.testBit_and, Bool.and_eq_true, hnm_get u hu] at hw
                obtain ⟨hlt, hwm⟩ := bit_of_maskOf hw.1
                exact ⟨w, hN u hu w hwm, hlt, sm_bit hok.1.1.2 hlt hw.2⟩
              · have hfu := hfit.2 u hu
                rw [← heq, Nat.testBit_and, Bool.and_eq_true] at hfu
                exact ⟨f u, (hf u hu).2, (hf u hu).1, sm_bit hok.1.1.2 (hf u hu).1 hfu.2⟩
          have hltD : v < D.length := by rw [hfit.1]; exact hok.1.1.1
          set dm := if (col / 2 ^ v) % 2 == 1 then 2 ^ n - 1 - col else col
          refine ⟨D.set v (D.getD v 0 &&& dm), List.mem_cons_self, ?_, ?_⟩
          · rw [List.length_set]; exact hfit.1
          · intro u hu
            rw [getD_set_eq hltD]
            by_cases huv : u = v
            · subst huv
              simp only [↓reduceIte, Nat.testBit_and, hfit.2 u hu, Bool.true_and]
              have hdm : dm = if col.testBit u then 2 ^ n - 1 - col else col := by
                simp only [dm, div_pow2_mod2]
              rw [hdm]
              cases hcu : col.testBit u
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases hcf : col.testBit (f u)
                · exact (hneq (hcf.trans hcu.symm)).elim
                · rfl
              · simp only [↓reduceIte, sub_allMask_bit hok.1.1.2, (hf u hu).1,
                  decide_true, Bool.true_and]
                cases hcf : col.testBit (f u)
                · rfl
                · exact (hneq (hcf.trans hcu.symm)).elim
            · simp only [huv, ↓reduceIte]
              exact hfit.2 u hu
        · exact ⟨D', List.mem_cons_of_mem _ hrest, hfit⟩
      · cases hex
    | s v m =>
      simp only [execStep] at hex
      split at hex
      · rename_i hok
        injection hex with hst
        subst hst
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        rcases hinv with ⟨D', hmem, hfit⟩
        rcases List.mem_cons.mp hmem with hDeq | hrest
        · rw [hDeq] at hfit
          have hltD : v < D.length := by rw [hfit.1]; exact hok.1
          cases hm1 : m.testBit (f v)
          · refine ⟨D.set v (D.getD v 0 &&& (2 ^ n - 1 - m)), List.mem_cons_of_mem _ List.mem_cons_self, ?_, ?_⟩
            · rw [List.length_set]; exact hfit.1
            · intro u hu
              rw [getD_set_eq hltD]
              by_cases huv : u = v
              · subst huv
                simp only [↓reduceIte, Nat.testBit_and, hfit.2 u hu, Bool.true_and,
                  sub_allMask_bit hok.2, (hf u hu).1, decide_true, hm1, Bool.not_false]
              · simp only [huv, ↓reduceIte]; exact hfit.2 u hu
          · refine ⟨D.set v (D.getD v 0 &&& m), List.mem_cons_self, ?_, ?_⟩
            · rw [List.length_set]; exact hfit.1
            · intro u hu
              rw [getD_set_eq hltD]
              by_cases huv : u = v
              · subst huv
                simp only [↓reduceIte, Nat.testBit_and, hfit.2 u hu, Bool.true_and, hm1]
              · simp only [huv, ↓reduceIte]; exact hfit.2 u hu
        · exact ⟨D', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest), hfit⟩
      · cases hex

theorem chunk_sound {n s t : Nat} {N M : List (List Nat)} {f : Nat → Nat}
    (hs : s < n) (ht : t < n)
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hf : ∀ v, v < n → f v < n ∧ f v ∈ M.getD v [])
    (hna : ¬ Apart M s t) :
    ∀ (ops : List Op) (st st' : List (List Nat)),
      execChunk n (2 ^ n - 1) (2 ^ s) (2 ^ t) (nMasks n N) ops st = some st' →
      (∃ D ∈ st, Fits n f D) → ∃ D ∈ st', Fits n f D := by
  intro ops
  induction ops with
  | nil =>
    intro st st' hex hinv
    injection hex with hst
    subst hst
    exact hinv
  | cons op rest ih =>
    intro st st' hex hinv
    simp only [execChunk] at hex
    cases h1 : execStep n (2 ^ n - 1) (2 ^ s) (2 ^ t) (nMasks n N) op st with
    | none => rw [h1] at hex; cases hex
    | some st1 =>
      rw [h1] at hex
      exact ih st1 st' hex (step_sound hs ht hN hf hna op st st1 h1 hinv)

theorem chunks_sound {n s t : Nat} {N M : List (List Nat)} {f : Nat → Nat}
    (hs : s < n) (ht : t < n)
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hf : ∀ v, v < n → f v < n ∧ f v ∈ M.getD v []) :
    ∀ (chs : List (List Op)) (st : List (List Nat)),
      execChunks n (2 ^ n - 1) (2 ^ s) (2 ^ t) (nMasks n N) chs st = true →
      (∃ D ∈ st, Fits n f D) → Apart M s t := by
  intro chs
  induction chs with
  | nil =>
    intro st hex hinv
    simp only [execChunks, List.isEmpty_iff] at hex
    subst hex
    rcases hinv with ⟨D, hmem, _⟩
    cases hmem
  | cons ch rest ih =>
    intro st hex hinv
    by_contra hna
    simp only [execChunks] at hex
    cases h1 : execChunk n (2 ^ n - 1) (2 ^ s) (2 ^ t) (nMasks n N) ch st with
    | none => rw [h1] at hex; cases hex
    | some st1 =>
      rw [h1] at hex
      exact hna (ih st1 hex (chunk_sound hs ht hN hf hna ch st st1 h1 hinv))

theorem pick_init {n : Nat} {N M : List (List Nat)}
    (hM : ∀ v : Nat, v < n → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (v : Nat) (hv : v < n) :
    ∃ w, w < n ∧ w ∈ M.getD v [] ∧ ((initDom n (2 ^ n - 1) N).getD v 0).testBit w = true := by
  have hlen : (initDom n (2 ^ n - 1) N).length = n := by simp only [initDom, List.length_map, List.length_range]
  have hget : (initDom n (2 ^ n - 1) N).getD v 0 =
      let row := N.getD v []
      if row.length < 3 then
        let excl := 2 ^ v ||| maskOf n row
        (2 ^ n - 1) - ((2 ^ n - 1) &&& excl)
      else maskOf n row := by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hv)]
    simp only [initDom, List.getElem_map, List.getElem_range]
  rw [hget]
  dsimp only
  split
  · rename_i hlt3
    have hex : ∃ w ∈ M.getD v [], w ∉ N.getD v [] := by
      by_contra hno
      have hsub : (M.getD v []).toFinset ⊆ (N.getD v []).toFinset := by
        intro x hx
        rw [List.mem_toFinset] at hx ⊢
        by_contra hnx
        exact hno ⟨x, hx, hnx⟩
      have h1 := Finset.card_le_card hsub
      have h2 := List.toFinset_card_le (N.getD v [])
      have h3 := (hM v hv).2.2
      omega
    obtain ⟨w, hwM, hwN⟩ := hex
    obtain ⟨hwlt, hwne⟩ := (hM v hv).2.1 w hwM
    refine ⟨w, hwlt, hwM, ?_⟩
    have hle : ((2 ^ n - 1) &&& (2 ^ v ||| maskOf n (N.getD v []))) ≤ 2 ^ n - 1 :=
      Nat.and_le_left
    have hbv : (2 ^ v).testBit w = false := by
      simp only [Nat.testBit_two_pow, decide_eq_false_iff_not, Ne.symm hwne, not_false_eq_true]
    have hbn : (maskOf n (N.getD v [])).testBit w = false := by
      cases hb : (maskOf n (N.getD v [])).testBit w
      · rfl
      · exact (hwN (bit_of_maskOf hb).2).elim
    rw [sub_allMask_bit hle]
    simp only [hwlt, decide_true, Bool.true_and, Nat.testBit_and, Nat.testBit_or, hbv, hbn,
      Bool.or_false, Bool.and_false, Bool.not_false]
  · rename_i hge3
    cases hrow : N.getD v [] with
    | nil =>
      rw [hrow] at hge3
      exact (hge3 (by decide : ([] : List Nat).length < 3)).elim
    | cons w rest =>
      have hwN : w ∈ N.getD v [] := by rw [hrow]; exact List.mem_cons_self
      have hwM : w ∈ M.getD v [] := (hM v hv).1 w hwN
      have hwlt : w < n := ((hM v hv).2.1 w hwM).1
      exact ⟨w, hwlt, hwM, maskOf_bit List.mem_cons_self hwlt⟩

theorem main {n s t allMask ps pt : Nat} {N : List (List Nat)}
    {nms d0 : List Nat} (chs : List (List Op))
    (hs : s < n) (ht : t < n)
    (hall : allMask = 2 ^ n - 1) (hps : ps = 2 ^ s) (hpt : pt = 2 ^ t)
    (hnms : nms = nMasks n N) (hd0 : d0 = initDom n allMask N)
    (hok : execChunks n allMask ps pt nms chs [d0] = true)
    (M : List (List Nat))
    (hM : ∀ v : Nat, v < n → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    Apart M s t := by
  subst hall hps hpt hnms hd0
  classical
  let f (v : Nat) : Nat := if hv : v < n then (pick_init hM v hv).choose else 0
  have hf : ∀ v, v < n → f v < n ∧ f v ∈ M.getD v [] := fun v hv => by
    have hs' := (pick_init hM v hv).choose_spec
    simp only [f, hv, ↓reduceDIte]
    exact ⟨hs'.1, hs'.2.1⟩
  have hfit : Fits n f (initDom n (2 ^ n - 1) N) := by
    refine ⟨by simp only [initDom, List.length_map, List.length_range], fun v hv => ?_⟩
    have hs' := (pick_init hM v hv).choose_spec
    simp only [f, hv, ↓reduceDIte]
    exact hs'.2.2
  exact chunks_sound hs ht (fun v hv => (hM v hv).1) hf chs [initDom n (2 ^ n - 1) N] hok
    ⟨initDom n (2 ^ n - 1) N, List.mem_cons_self, hfit⟩

def base : List (List Nat) := [[3, 8], [3, 10], [0, 4], [2, 21], [0, 5], [3, 6], [0, 7], [0, 3], [3, 9], [1, 2], [2, 11], [3, 12], [2, 13], [3, 14], [2, 15], [3, 16], [2, 17], [3, 18], [2, 19], [3, 20], [2, 3], [0, 2]]
def nmsLit : List Nat := [264, 1032, 17, 2097156, 33, 72, 129, 9, 520, 6, 2052, 4104, 8196, 16392, 32772, 65544, 131076, 262152, 524292, 1048584, 12, 5]
def d0Lit : List Nat := [4194038, 4193269, 4194282, 2097139, 4194254, 4194199, 4194110, 4194166, 4193527, 4193785, 4191227, 4188151, 4182011, 4169719, 4145147, 4095991, 3997691, 3801079, 3407867, 2621431, 3145715, 2097146]

def cert : List (List Op) := [
  [.c 2097141 21, .c 2097109 21, .c 2097093 21, .c 2097013 21, .c 2096917 21, .c 2098173 20, .c 253 20, .c 2098113 9, .c 4192521 7, .c 4188425 7, .c 4186377 7, .c 4176137 7, .c 4163849 7, .c 4126985 7, .c 4077833 7, .c 3930377 7, .c 3733769 7, .c 3143945 7, .c 2357513 7, .c 4192265 7, .c 4192745 4, .c 4188649 4, .c 4186601 4, .c 4176361 4, .c 4164073 4, .c 4127209 4, .c 4078057 4, .c 3930601 4, .c 3733993 4, .c 3144169 4, .c 2357737 4, .c 4192489 4, .c 4194293 3, .c 4191221 3, .c 4194261 3, .c 4194245 3, .c 4194165 3, .c 4194069 3, .c 4192761 2, .c 4188665 2, .c 4186617 2, .c 4176377 2, .c 4164089 2, .c 4127225 2, .c 4078073 2, .c 3930617 2, .c 3734009 2, .c 3144185 2, .c 2357753 2, .c 4192505 2, .c 125 20, .c 61 20, .c 29 20, .c 13 20, .c 2095881 9, .c 2096913 9, .c 2096105 4, .c 2095977 4, .c 2095913 4, .c 4194273 4, .e 4]
]

theorem certOk : execChunks 22 4194303 1 2 nmsLit cert [d0Lit] = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_30906_aux

theorem PEqualNP.Outside.L_lib_30906 : (let N : List (List ℕ) := [[3, 8], [3, 10], [0, 4], [2, 21], [0, 5], [3, 6], [0, 7], [0, 3], [3, 9], [1, 2], [2, 11], [3, 12], [2, 13], [3, 14], [2, 15], [3, 16], [2, 17], [3, 18], [2, 19], [3, 20], [2, 3], [0, 2]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_30906_aux.main PEqualNP.Outside.L_lib_30906_aux.cert (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) PEqualNP.Outside.L_lib_30906_aux.certOk M hM
