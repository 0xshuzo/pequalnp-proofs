import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_19063
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def isAONB : GateOp → Bool
  | GateOp.and => true
  | GateOp.or => true
  | GateOp.not => true
  | _ => false

def fanInTwoB (C : Circuit) : Bool :=
  C.gates.all fun g => isAONB g.op && decide (g.inputs.length ≤ 2)

theorem fanInTwoB_sound {C : Circuit} (h : fanInTwoB C = true) : FanInTwo C := by
  intro g hg
  have := List.all_eq_true.mp h g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  refine ⟨?_, this.2⟩
  have h1 := this.1
  cases hop : g.op <;> rw [hop] at h1 <;> simp_all [isAONB]

theorem tableIndex_succ {n : ℕ} (x : Fin (n + 1) → Bool) :
    tableIndex x = tableIndex (fun i : Fin n => x i.castSucc)
      + (if x (Fin.last n) = true then 2 ^ n else 0) := by
  unfold tableIndex
  rw [Fin.sum_univ_castSucc]
  rfl

theorem tableIndex_lt : ∀ {n : ℕ} (x : Fin n → Bool), tableIndex x < 2 ^ n := by
  intro n
  induction n with
  | zero => intro x; simp [tableIndex]
  | succ n ih =>
    intro x
    rw [tableIndex_succ, pow_succ]
    have := ih (fun i : Fin n => x i.castSucc)
    split <;> omega

theorem testBit_tableIndex : ∀ {n : ℕ} (x : Fin n → Bool) (i : Fin n),
    Nat.testBit (tableIndex x) i = x i := by
  intro n
  induction n with
  | zero => intro x i; exact i.elim0
  | succ n ih =>
    intro x i
    have hlt := tableIndex_lt (fun i : Fin n => x i.castSucc)
    rw [tableIndex_succ]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.val_last]
      by_cases h : x (Fin.last n) = true
      · simp only [h, ↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        rfl
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_zero, Nat.testBit_lt_two_pow hlt]
    · have hj : (j.castSucc : ℕ) = (j : ℕ) := rfl
      rw [hj]
      by_cases h : x (Fin.last n) = true
      · simp only [h, ↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_gt j.isLt]
        exact ih _ j
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_zero]
        exact ih _ j

def mask (n : ℕ) : ℕ := 2 ^ (2 ^ n) - 1

theorem testBit_mask {n k : ℕ} (hk : k < 2 ^ n) : (mask n).testBit k = true := by
  simp [mask, Nat.testBit_two_pow_sub_one, hk]

def icol (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 ^ (2 ^ m) * (if m = i then mask m else icol i m) + icol i m

theorem mask_lt (m : ℕ) : mask m < 2 ^ (2 ^ m) := by
  unfold mask; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos

theorem icol_lt (i : ℕ) : ∀ m, icol i m < 2 ^ (2 ^ m) := by
  intro m
  induction m with
  | zero => simp [icol]
  | succ m ih =>
    have hp : 2 ^ (2 ^ (m + 1)) = 2 ^ (2 ^ m) * 2 ^ (2 ^ m) := by
      rw [pow_succ, pow_mul, sq]
    have hu : (if m = i then mask m else icol i m) < 2 ^ (2 ^ m) := by
      split
      · exact mask_lt m
      · exact ih
    rw [hp, icol]
    calc 2 ^ 2 ^ m * (if m = i then mask m else icol i m) + icol i m
        < 2 ^ 2 ^ m * (if m = i then mask m else icol i m) + 2 ^ 2 ^ m := by omega
      _ = 2 ^ 2 ^ m * ((if m = i then mask m else icol i m) + 1) := by ring
      _ ≤ 2 ^ 2 ^ m * 2 ^ 2 ^ m := Nat.mul_le_mul_left _ hu

theorem testBit_icol (i : ℕ) : ∀ m r, r < 2 ^ m → (icol i m).testBit r = r.testBit i := by
  intro m
  induction m with
  | zero =>
    intro r hr
    have : r = 0 := by simpa using hr
    subst this; simp [icol]
  | succ m ih =>
    intro r hr
    rw [icol, Nat.testBit_two_pow_mul_add _ (icol_lt i m)]
    split
    · next h => exact ih r h
    · next h =>
      obtain ⟨r', rfl⟩ : ∃ r', r = 2 ^ m + r' := ⟨r - 2 ^ m, by omega⟩
      have hr' : r' < 2 ^ m := by rw [pow_succ] at hr; omega
      rw [Nat.add_sub_cancel_left]
      split
      · next hmi =>
        subst hmi
        rw [testBit_mask hr', Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hr']
        rfl
      · next hmi =>
        rw [ih _ hr']
        rcases Nat.lt_or_gt_of_ne hmi with hlt | hgt
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hr' (Nat.pow_le_pow_right (by norm_num) hlt.le)),
            Nat.testBit_lt_two_pow]
          calc 2 ^ m + r' < 2 ^ m + 2 ^ m := by omega
            _ = 2 ^ (m + 1) := by ring
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hlt
        · rw [Nat.testBit_two_pow_add_gt hgt]

def inCol (n i : ℕ) : ℕ := icol i n

theorem testBit_inCol {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (inCol n i).testBit (tableIndex x) = x i := by
  rw [inCol, testBit_icol i n _ (tableIndex_lt x)]
  exact testBit_tableIndex x i

def gateCol (n : ℕ) (g : Gate) (cs : List ℕ) : ℕ :=
  match g.op with
  | GateOp.and => (g.inputs.map fun a => cs.getD a 0).foldr (· &&& ·) (mask n)
  | GateOp.or => (g.inputs.map fun a => cs.getD a 0).foldr (· ||| ·) 0
  | GateOp.not => mask n ^^^ (g.inputs.map fun a => cs.getD a 0).headD 0
  | _ => 0

def wireCols (n : ℕ) (C : Circuit) : List ℕ :=
  C.gates.foldl (fun cs g => cs ++ [gateCol n g cs])
    (List.ofFn fun i : Fin n => inCol n i)

def aonB (C : Circuit) : Bool :=
  C.gates.all fun g => isAONB g.op

def Agree (k : ℕ) (cs : List ℕ) (w : List Bool) : Prop :=
  cs.length = w.length ∧ ∀ j, (cs.getD j 0).testBit k = w.getD j false

theorem agree_snoc {k : ℕ} {cs : List ℕ} {w : List Bool} {c : ℕ} {v : Bool}
    (h : Agree k cs w) (hv : c.testBit k = v) : Agree k (cs ++ [c]) (w ++ [v]) := by
  refine ⟨by simp [h.1], fun j => ?_⟩
  rcases lt_trichotomy j cs.length with hj | hj | hj
  · rw [List.getD_append _ _ _ _ hj, List.getD_append _ _ _ _ (h.1 ▸ hj)]
    exact h.2 j
  · subst hj
    rw [List.getD_append_right _ _ _ _ le_rfl, List.getD_append_right _ _ _ _ h.1.symm.le]
    simp [h.1, hv]
  · have hl := h.1
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp

theorem testBit_foldr_and {k : ℕ} {n : ℕ} (hk : k < 2 ^ n) (l : List ℕ) :
    (l.foldr (· &&& ·) (mask n)).testBit k = (l.map fun c => c.testBit k).all id := by
  induction l with
  | nil => simp [testBit_mask hk]
  | cons c l ih => simp [ih]

theorem testBit_foldr_or {k : ℕ} (l : List ℕ) :
    (l.foldr (· ||| ·) 0).testBit k = (l.map fun c => c.testBit k).any id := by
  induction l with
  | nil => simp
  | cons c l ih => simp [ih]

theorem gateCol_spec {n k : ℕ} (hk : k < 2 ^ n) {cs : List ℕ} {w : List Bool}
    (h : Agree k cs w) (g : Gate) (hg : isAONB g.op = true) :
    (gateCol n g cs).testBit k = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  have hmap : ((g.inputs.map fun a => cs.getD a 0).map fun c => c.testBit k)
      = g.inputs.map fun i => w.getD i false := by
    rw [List.map_map]; exact List.map_congr_left (fun a _ => h.2 a)
  cases hop : g.op with
  | and => simp only [gateCol, hop, GateOp.eval]; rw [testBit_foldr_and hk, hmap]
  | or => simp only [gateCol, hop, GateOp.eval]; rw [testBit_foldr_or, hmap]
  | not =>
    simp only [gateCol, hop, GateOp.eval]
    rw [Nat.testBit_xor, testBit_mask hk, ← hmap]
    cases g.inputs <;> simp
  | mod m => rw [hop] at hg; simp [isAONB] at hg
  | maj => rw [hop] at hg; simp [isAONB] at hg

theorem agree_foldl {n k : ℕ} (hk : k < 2 ^ n) :
    ∀ (gs : List Gate) (cs : List ℕ) (w : List Bool), (∀ g ∈ gs, isAONB g.op = true) →
      Agree k cs w →
      Agree k (gs.foldl (fun cs g => cs ++ [gateCol n g cs]) cs)
        (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w) := by
  intro gs
  induction gs with
  | nil => intro cs w _ h; exact h
  | cons g gs ih =>
    intro cs w hg h
    exact ih _ _ (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg'))
      (agree_snoc h (gateCol_spec hk h g (hg g List.mem_cons_self)))

theorem agree_inputs {n : ℕ} (x : Fin n → Bool) :
    Agree (tableIndex x) (List.ofFn fun i : Fin n => inCol n i) (List.ofFn x) := by
  refine ⟨by simp, fun j => ?_⟩
  by_cases hj : j < n
  · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ (by simpa using hj)]
    simp only [List.getElem_ofFn]
    exact testBit_inCol x ⟨j, hj⟩
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp

def thr : ℕ → ℕ → ℕ
  | 0, j => if j = 0 then 1 else 0
  | m + 1, j => 2 ^ (2 ^ m) * thr m (j - 1) + thr m j

theorem thr_lt : ∀ (m j : ℕ), thr m j < 2 ^ (2 ^ m) := by
  intro m
  induction m with
  | zero => intro j; simp only [thr]; split <;> simp
  | succ m ih =>
    intro j
    have h1 := ih (j - 1)
    have h2 := ih j
    have hp : 2 ^ (2 ^ (m + 1)) = 2 ^ (2 ^ m) * 2 ^ (2 ^ m) := by
      rw [pow_succ, pow_mul, sq]
    rw [hp, thr]
    calc 2 ^ 2 ^ m * thr m (j - 1) + thr m j
        < 2 ^ 2 ^ m * thr m (j - 1) + 2 ^ 2 ^ m := by omega
      _ = 2 ^ 2 ^ m * (thr m (j - 1) + 1) := by ring
      _ ≤ 2 ^ 2 ^ m * 2 ^ 2 ^ m := Nat.mul_le_mul_left _ h1

def pc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, r => pc m r + (if r.testBit m then 1 else 0)

theorem pc_congr : ∀ (m a b : ℕ), (∀ i, i < m → a.testBit i = b.testBit i) → pc m a = pc m b := by
  intro m
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    intro a b h
    simp only [pc]
    rw [ih a b (fun i hi => h i (by omega)), h m (by omega)]

theorem testBit_thr : ∀ (m j r : ℕ), r < 2 ^ m → (thr m j).testBit r = decide (j ≤ pc m r) := by
  intro m
  induction m with
  | zero =>
    intro j r hr
    have : r = 0 := by simpa using hr
    subst this
    by_cases hj : j = 0 <;> simp [thr, pc, hj]
  | succ m ih =>
    intro j r hr
    rw [thr, Nat.testBit_two_pow_mul_add _ (thr_lt m j)]
    split
    · next h =>
      have hp : pc (m + 1) r = pc m r := by
        show pc m r + (if r.testBit m then 1 else 0) = pc m r
        rw [Nat.testBit_lt_two_pow h]
        simp
      rw [ih j r h, hp]
    · next h =>
      obtain ⟨r', rfl⟩ : ∃ r', r = 2 ^ m + r' := ⟨r - 2 ^ m, by omega⟩
      have hr' : r' < 2 ^ m := by rw [pow_succ] at hr; omega
      rw [Nat.add_sub_cancel_left, ih (j - 1) r' hr']
      have hc : pc m (2 ^ m + r') = pc m r' :=
        pc_congr m _ _ (fun i hi => Nat.testBit_two_pow_add_gt hi r')
      have hp : pc (m + 1) (2 ^ m + r') = pc m r' + 1 := by
        show pc m (2 ^ m + r') + (if (2 ^ m + r').testBit m then 1 else 0) = pc m r' + 1
        rw [hc, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hr']
        simp
      rw [hp]
      by_cases hj : j ≤ pc m r' + 1
      · have : j - 1 ≤ pc m r' := by omega
        simp [hj, this]
      · have : ¬ j - 1 ≤ pc m r' := by omega
        simp [hj, this]

theorem count_eq_pc : ∀ (n : ℕ) (x : Fin n → Bool),
    (List.ofFn x).count true = pc n (tableIndex x) := by
  intro n
  induction n with
  | zero => intro x; simp [pc]
  | succ n ih =>
    intro x
    have h1 := ih (fun i : Fin n => x i.castSucc)
    have hc : pc n (tableIndex x) = pc n (tableIndex (fun i : Fin n => x i.castSucc)) :=
      pc_congr n _ _ (fun i hi => by
        have e1 := testBit_tableIndex x ⟨i, by omega⟩
        have e2 := testBit_tableIndex (fun i : Fin n => x i.castSucc) ⟨i, hi⟩
        rw [e1, e2]; rfl)
    have hl : (tableIndex x).testBit n = x (Fin.last n) := testBit_tableIndex x (Fin.last n)
    simp only [pc]
    rw [hc, ← h1, hl, List.ofFn_succ']
    cases x (Fin.last n) <;> simp [List.count_append]

def colThr (n k : ℕ) (C : Circuit) : Bool :=
  aonB C && ((wireCols n C).getD C.output 0 == thr n k)

theorem colThr_sound {n k : ℕ} {C : Circuit} (h : colThr n k C = true) :
    ∀ x : Fin n → Bool, C.eval (List.ofFn x) = decide (k ≤ (List.ofFn x).count true) := by
  intro x
  simp only [colThr, Bool.and_eq_true, beq_iff_eq] at h
  have hg : ∀ g ∈ C.gates, isAONB g.op = true := fun g hg => List.all_eq_true.mp h.1 g hg
  have hA := agree_foldl (tableIndex_lt x) C.gates _ _ hg (agree_inputs x)
  have := hA.2 C.output
  rw [show C.gates.foldl _ (List.ofFn fun i : Fin n => inCol n i) = wireCols n C
    from rfl, h.2, testBit_thr n k _ (tableIndex_lt x), ← count_eq_pc] at this
  exact this.symm

theorem hasCircuitSize_of_colThr {n k s : ℕ} (C : Circuit)
    (h : (fanInTwoB C && decide (C.size ≤ s) && colThr n k C) = true) :
    HasCircuitSize n (fun x : Fin n → Bool => decide (k ≤ (List.ofFn x).count true)) s := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨C, fanInTwoB_sound h.1.1, h.1.2, colThr_sound h.2⟩

def wit : Circuit := ⟨[⟨.and, [0, 13]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [2, 15]⟩, ⟨.or, [2, 15]⟩, ⟨.and, [3, 14]⟩, ⟨.or, [3, 14]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [16, 26]⟩, ⟨.or, [16, 26]⟩, ⟨.and, [18, 28]⟩, ⟨.or, [18, 28]⟩, ⟨.and, [20, 30]⟩, ⟨.or, [20, 30]⟩, ⟨.and, [22, 24]⟩, ⟨.or, [22, 24]⟩, ⟨.and, [27, 17]⟩, ⟨.or, [27, 17]⟩, ⟨.and, [25, 23]⟩, ⟨.or, [25, 23]⟩, ⟨.and, [31, 21]⟩, ⟨.or, [31, 21]⟩, ⟨.and, [29, 19]⟩, ⟨.or, [29, 19]⟩, ⟨.and, [32, 34]⟩, ⟨.or, [32, 34]⟩, ⟨.and, [36, 38]⟩, ⟨.or, [36, 38]⟩, ⟨.and, [39, 33]⟩, ⟨.or, [39, 33]⟩, ⟨.and, [40, 42]⟩, ⟨.or, [40, 42]⟩, ⟨.and, [35, 37]⟩, ⟨.or, [35, 37]⟩, ⟨.and, [44, 46]⟩, ⟨.or, [44, 46]⟩, ⟨.and, [47, 41]⟩, ⟨.or, [47, 41]⟩, ⟨.and, [43, 45]⟩, ⟨.or, [43, 45]⟩, ⟨.or, [48, 50]⟩, ⟨.and, [49, 51]⟩, ⟨.or, [49, 51]⟩, ⟨.and, [52, 58]⟩, ⟨.or, [52, 58]⟩, ⟨.and, [53, 59]⟩, ⟨.or, [53, 59]⟩, ⟨.and, [54, 56]⟩, ⟨.or, [54, 56]⟩, ⟨.and, [55, 57]⟩, ⟨.or, [55, 57]⟩, ⟨.and, [60, 62]⟩, ⟨.or, [60, 62]⟩, ⟨.and, [61, 63]⟩, ⟨.or, [65, 64]⟩, ⟨.and, [66, 75]⟩, ⟨.or, [66, 75]⟩, ⟨.or, [67, 71]⟩, ⟨.and, [69, 72]⟩, ⟨.or, [69, 72]⟩, ⟨.and, [73, 68]⟩, ⟨.or, [73, 68]⟩, ⟨.and, [74, 70]⟩, ⟨.and, [77, 76]⟩, ⟨.or, [78, 81]⟩, ⟨.or, [82, 84]⟩, ⟨.and, [83, 85]⟩, ⟨.or, [83, 85]⟩, ⟨.and, [86, 87]⟩, ⟨.or, [79, 88]⟩, ⟨.and, [92, 80]⟩, ⟨.or, [93, 89]⟩, ⟨.and, [90, 94]⟩, ⟨.or, [90, 94]⟩, ⟨.or, [96, 95]⟩, ⟨.and, [97, 91]⟩, ⟨.and, [98, 99]⟩], 100⟩

end PEqualNP.Outside.L_meta_19063

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_19063 : PEqualNP.MetaComplexity.HasCircuitSize 16 (fun x : Fin 16 → Bool => decide (8 ≤ (List.ofFn x).count true)) 90 :=
  PEqualNP.Outside.L_meta_19063.hasCircuitSize_of_colThr PEqualNP.Outside.L_meta_19063.wit (by decide +kernel)
