import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_130729_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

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

/-- Is the operation AND, OR or NOT? -/
def isAONB : GateOp → Bool
  | GateOp.and => true
  | GateOp.or => true
  | GateOp.not => true
  | _ => false

/-- Is the operation AND or OR? -/
def isAOB : GateOp → Bool
  | GateOp.and => true
  | GateOp.or => true
  | _ => false


/-- `Monotone2` as a Boolean. -/
def monotone2B (C : Circuit) : Bool :=
  C.gates.all fun g => isAOB g.op && decide (g.inputs.length ≤ 2)

theorem monotone2B_sound {C : Circuit} (h : monotone2B C = true) : Monotone2 C := by
  intro g hg
  have := List.all_eq_true.mp h g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  refine ⟨?_, this.2⟩
  have h1 := this.1
  cases hop : g.op <;> rw [hop] at h1 <;> simp_all [isAOB]

/-- The all-ones column on `n` inputs. -/
def mask (n : ℕ) : ℕ := 2 ^ (2 ^ n) - 1

theorem testBit_mask {n k : ℕ} (hk : k < 2 ^ n) : (mask n).testBit k = true := by
  simp [mask, Nat.testBit_two_pow_sub_one, hk]

/-- The column of input bit `i` over the inputs below `2 ^ m`, in closed form: digit `r` is bit
`i` of `r`. Each step doubles the range with one multiplication and one addition. -/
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

/-- The column of input bit `i` on `n` inputs. -/
def inCol (n i : ℕ) : ℕ := icol i n

theorem testBit_inCol {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (inCol n i).testBit (tableIndex x) = x i := by
  rw [inCol, testBit_icol i n _ (tableIndex_lt x)]
  exact testBit_tableIndex x i

/-- The column of a gate, from the columns of the wires before it (a missing wire is `0`). -/
def gateCol (n : ℕ) (g : Gate) (cs : List ℕ) : ℕ :=
  match g.op with
  | GateOp.and => (g.inputs.map fun a => cs.getD a 0).foldr (· &&& ·) (mask n)
  | GateOp.or => (g.inputs.map fun a => cs.getD a 0).foldr (· ||| ·) 0
  | GateOp.not => mask n ^^^ (g.inputs.map fun a => cs.getD a 0).headD 0
  | _ => 0

/-- The columns of all wires of `C` on `n` inputs. -/
def wireCols (n : ℕ) (C : Circuit) : List ℕ :=
  C.gates.foldl (fun cs g => cs ++ [gateCol n g cs])
    (List.ofFn fun i : Fin n => inCol n i)

/-- Every gate is AND, OR or NOT. -/
def aonB (C : Circuit) : Bool :=
  C.gates.all fun g => isAONB g.op

/-- Columns `cs` and wire values `w` agree at digit `k`. -/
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

theorem wire_of_expr {n : ℕ} {C : Circuit} {f : (Fin n → Bool) → Bool} (o E : ℕ) (hg : aonB C = true)
    (h : ((wireCols n C).getD o 0 == E) = true)
    (hE : ∀ x : Fin n → Bool, E.testBit (tableIndex x) = f x) :
    ∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD o false = f x := by
  intro x
  have hg' : ∀ g ∈ C.gates, isAONB g.op = true := fun g hg2 => List.all_eq_true.mp hg g hg2
  have hA := agree_foldl (tableIndex_lt x) C.gates _ _ hg' (agree_inputs x)
  have := hA.2 o
  rw [show C.gates.foldl _ (List.ofFn fun i : Fin n => inCol n i) = wireCols n C from rfl,
    beq_iff_eq.mp h, hE] at this
  exact this.symm


def witness : Circuit :=
  ⟨[⟨.and, [6, 10]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [16, 17]⟩, ⟨.and, [7, 11]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [5, 14]⟩, ⟨.and, [22, 23]⟩, ⟨.and, [21, 24]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [26, 27]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [29, 30]⟩, ⟨.or, [28, 31]⟩, ⟨.and, [25, 32]⟩, ⟨.or, [18, 33]⟩, ⟨.or, [15, 34]⟩, ⟨.or, [25, 32]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [37, 38]⟩, ⟨.and, [36, 39]⟩, ⟨.and, [35, 40]⟩, ⟨.and, [29, 30]⟩, ⟨.or, [16, 17]⟩, ⟨.and, [37, 38]⟩, ⟨.and, [43, 44]⟩, ⟨.or, [21, 24]⟩, ⟨.and, [45, 46]⟩, ⟨.or, [42, 47]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [9, 49]⟩, ⟨.or, [48, 50]⟩, ⟨.or, [45, 46]⟩, ⟨.or, [26, 27]⟩, ⟨.and, [52, 53]⟩, ⟨.and, [51, 54]⟩, ⟨.and, [41, 55]⟩, ⟨.and, [48, 50]⟩, ⟨.and, [15, 34]⟩, ⟨.and, [19, 20]⟩, ⟨.and, [28, 31]⟩, ⟨.or, [43, 44]⟩, ⟨.and, [60, 61]⟩, ⟨.or, [59, 62]⟩, ⟨.or, [22, 23]⟩, ⟨.or, [60, 61]⟩, ⟨.and, [64, 65]⟩, ⟨.and, [63, 66]⟩, ⟨.or, [58, 67]⟩, ⟨.or, [57, 68]⟩, ⟨.or, [41, 55]⟩, ⟨.and, [69, 70]⟩, ⟨.or, [56, 71]⟩, ⟨.or, [35, 40]⟩, ⟨.or, [63, 66]⟩, ⟨.and, [73, 74]⟩, ⟨.or, [51, 54]⟩, ⟨.or, [9, 49]⟩, ⟨.and, [76, 77]⟩, ⟨.and, [75, 78]⟩, ⟨.or, [69, 70]⟩, ⟨.and, [79, 80]⟩, ⟨.or, [72, 81]⟩, ⟨.and, [8, 12]⟩, ⟨.and, [9, 13]⟩, ⟨.and, [83, 84]⟩, ⟨.and, [5, 85]⟩, ⟨.and, [3, 84]⟩, ⟨.and, [0, 19]⟩, ⟨.and, [1, 83]⟩, ⟨.or, [88, 89]⟩, ⟨.or, [87, 90]⟩, ⟨.and, [15, 91]⟩, ⟨.and, [2, 83]⟩, ⟨.and, [4, 84]⟩, ⟨.or, [93, 94]⟩, ⟨.and, [19, 95]⟩, ⟨.or, [92, 96]⟩, ⟨.or, [86, 97]⟩, ⟨.and, [14, 98]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [4, 100]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [7, 102]⟩, ⟨.and, [11, 17]⟩, ⟨.or, [103, 104]⟩, ⟨.and, [101, 105]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [3, 107]⟩, ⟨.and, [6, 102]⟩, ⟨.and, [10, 17]⟩, ⟨.or, [109, 110]⟩, ⟨.and, [108, 111]⟩, ⟨.and, [1, 30]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [8, 114]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [12, 116]⟩, ⟨.or, [115, 117]⟩, ⟨.and, [113, 118]⟩, ⟨.and, [0, 29]⟩, ⟨.and, [9, 114]⟩, ⟨.and, [13, 116]⟩, ⟨.or, [121, 122]⟩, ⟨.and, [120, 123]⟩, ⟨.or, [119, 124]⟩, ⟨.or, [112, 125]⟩, ⟨.or, [106, 126]⟩, ⟨.or, [99, 127]⟩, ⟨.and, [42, 107]⟩, ⟨.or, [128, 129]⟩, ⟨.or, [79, 80]⟩, ⟨.and, [130, 131]⟩, ⟨.or, [82, 132]⟩], 133⟩

def tbl : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffffffffffff 64) 0xffffffffffffffff) 128) (Nat.lor (Nat.shiftLeft 0xffffffffffffffff 64) 0xfffffffffffffffe)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffffffffffff 64) 0xfffffffffffffffe) 128) (Nat.lor (Nat.shiftLeft 0xfffffffffffffffe 64) 0xfffffffefffefee8))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffffffffffff 64) 0xfffffffffffffffe) 128) (Nat.lor (Nat.shiftLeft 0xfffffffffffffffe 64) 0xfffffffefffefee8)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffffffe 64) 0xfffffffefffefee8) 128) (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffffffffffff 64) 0xfffffffffffffffe) 128) (Nat.lor (Nat.shiftLeft 0xfffffffffffffffe 64) 0xfffffffffffefee8)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffffffe 64) 0xfffffffefffffee8) 128) (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffffffe 64) 0xfffffffefffefef8) 128) (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfef8e880e8808000))))) 2048) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffffffffffff 64) 0xfffffffffffffffe) 128) (Nat.lor (Nat.shiftLeft 0xfffffffffffffffe 64) 0xfffffffffffefee8)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffffffe 64) 0xfffffffefffefee8) 128) (Nat.lor (Nat.shiftLeft 0xfffffffefffeffe8 64) 0xfffefee8fee8e880))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffffffe 64) 0xfffffffefffefee8) 128) (Nat.lor (Nat.shiftLeft 0xfffffffefffefeec 64) 0xfffefee8fee8e880)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8ec80e8808000)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffffffe 64) 0xfffffffffffefee8) 128) (Nat.lor (Nat.shiftLeft 0xfffffffffffefee8 64) 0xfffffffefee8e880)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000)))))) 4096) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffffffffffff 64) 0xfffffffffffffffe) 128) (Nat.lor (Nat.shiftLeft 0xfffffffffffffffe 64) 0xfffffffefffefee8)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffffffe 64) 0xfffffffefffffee8) 128) (Nat.lor (Nat.shiftLeft 0xfffffffefffeffe8 64) 0xfffefee8fee8e880))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffffffe 64) 0xfffffffefffefee8) 128) (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefeea 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880ea808000)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffffffe 64) 0xfffffffefffffee8) 128) (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffffee8 64) 0xfffffee8fffee880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000))))) 2048) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffffffe 64) 0xfffffffefffefee8) 128) (Nat.lor (Nat.shiftLeft 0xfffffffefffeffe8 64) 0xfffefee8fee8e880)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffeffe8 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffeffe8ffe8fe80 64) 0xfee8e880e8808000))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000) 128) (Nat.lor (Nat.shiftLeft 0xe880800080000000 64) 0x8000000000000000))))))) 8192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffffffffffff 64) 0xfffffffffffffffe) 128) (Nat.lor (Nat.shiftLeft 0xfffffffffffffffe 64) 0xfffffffefffefee8)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffffffe 64) 0xfffffffefffefee8) 128) (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffffffe 64) 0xfffffffefffefef8) 128) (Nat.lor (Nat.shiftLeft 0xfffffffefffefeec 64) 0xfffefee8fee8e880)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefeea 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808080)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffffffe 64) 0xfffffffefffefef8) 128) (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefef8 64) 0xfffefef8fef8f8e0) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000))))) 2048) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffffffe 64) 0xfffffffefffefee8) 128) (Nat.lor (Nat.shiftLeft 0xfffffffefffefeec 64) 0xfffefee8fee8e880)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefeec 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefeecfeececc8 64) 0xfee8e880e8808000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000) 128) (Nat.lor (Nat.shiftLeft 0xe880800080000000 64) 0x8000000000000000)))))) 4096) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffffffe 64) 0xfffffffefffefee8) 128) (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefeea 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefeea 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefeeafeeaeaa8 64) 0xfee8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000) 128) (Nat.lor (Nat.shiftLeft 0xe880800080000000 64) 0x8000000000000000))))) 2048) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000) 128) (Nat.lor (Nat.shiftLeft 0xe880800080000000 64) 0x8000000000000000)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfef8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8ec80e8808000 64) 0xe880800080000000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfee8e880ea808000 64) 0xe880800080000000) 128) (Nat.lor (Nat.shiftLeft 0xe880800080000000 64) 0x8000000000000000))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfee8e880e8808080 64) 0xe880800080000000) 128) (Nat.lor (Nat.shiftLeft 0xe880800080000000 64) 0x8000000000000000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe880800080000000 64) 0x8000000000000000) 128) (Nat.lor (Nat.shiftLeft 0x8000000000000000 64) 0x8000000000000000)))))))) 16384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffffffffffff 64) 0xfffffffffffffffe) 128) (Nat.lor (Nat.shiftLeft 0xfffffffffffffffe 64) 0xfffffffefffefee8)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffffffe 64) 0xfffffffefffefee8) 128) (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffffffe 64) 0xfffffffefffefee8) 128) (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfef8ec80ea808080)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffffffe 64) 0xfffffffefffefee8) 128) (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfef8e880e8808000))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfef8e880e8808000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfef8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfef8e880e8808000 64) 0xf8e0800080000000))))) 2048) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffffffe 64) 0xfffffffefffefee8) 128) (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8ec80e8808000))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8ec80e8808000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8ec80e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8ec80e8808000 64) 0xec80c80080000000)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000) 128) (Nat.lor (Nat.shiftLeft 0xe880800080000000 64) 0x8000000000000000)))))) 4096) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffffffe 64) 0xfffffffefffefee8) 128) (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880ea808000))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880ea808000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880ea808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8e880ea808000 64) 0xea808000a8000000)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000) 128) (Nat.lor (Nat.shiftLeft 0xe880800080000000 64) 0x8000000000000000))))) 2048) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000) 128) (Nat.lor (Nat.shiftLeft 0xe880800080000000 64) 0x8000000000000000)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfef8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8ec80e8808000 64) 0xe880800080000000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfee8e880ea808000 64) 0xe880800080000000) 128) (Nat.lor (Nat.shiftLeft 0xe880800080000000 64) 0x8000000000000000))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfee8e880e8808080 64) 0xe880800080000000) 128) (Nat.lor (Nat.shiftLeft 0xe880800080000000 64) 0x8000000000000000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe880800080000000 64) 0x8000000000000000) 128) (Nat.lor (Nat.shiftLeft 0x8000000000000000 64) 0x8000000000000000))))))) 8192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffffffe 64) 0xfffffffefffefee8) 128) (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808080))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808080)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808080) 128) (Nat.lor (Nat.shiftLeft 0xfee8e880e8808080 64) 0xe880808080808000)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000) 128) (Nat.lor (Nat.shiftLeft 0xe880800080000000 64) 0x8000000000000000))))) 2048) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000) 128) (Nat.lor (Nat.shiftLeft 0xe880800080000000 64) 0x8000000000000000)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfef8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8ec80e8808000 64) 0xe880800080000000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfee8e880ea808000 64) 0xe880800080000000) 128) (Nat.lor (Nat.shiftLeft 0xe880800080000000 64) 0x8000000000000000))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfee8e880e8808080 64) 0xe880800080000000) 128) (Nat.lor (Nat.shiftLeft 0xe880800080000000 64) 0x8000000000000000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe880800080000000 64) 0x8000000000000000) 128) (Nat.lor (Nat.shiftLeft 0x8000000000000000 64) 0x8000000000000000)))))) 4096) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffefffefee8 64) 0xfffefee8fee8e880) 128) (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfee8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfee8e880e8808000 64) 0xe880800080000000) 128) (Nat.lor (Nat.shiftLeft 0xe880800080000000 64) 0x8000000000000000)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfef8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8ec80e8808000 64) 0xe880800080000000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfee8e880ea808000 64) 0xe880800080000000) 128) (Nat.lor (Nat.shiftLeft 0xe880800080000000 64) 0x8000000000000000))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfee8e880e8808080 64) 0xe880800080000000) 128) (Nat.lor (Nat.shiftLeft 0xe880800080000000 64) 0x8000000000000000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe880800080000000 64) 0x8000000000000000) 128) (Nat.lor (Nat.shiftLeft 0x8000000000000000 64) 0x8000000000000000))))) 2048) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffefee8fee8e880 64) 0xfef8e880e8808000) 128) (Nat.lor (Nat.shiftLeft 0xfee8ec80e8808000 64) 0xe880800080000000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfee8e880ea808000 64) 0xe880800080000000) 128) (Nat.lor (Nat.shiftLeft 0xe880800080000000 64) 0x8000000000000000))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfee8e880e8808080 64) 0xe880800080000000) 128) (Nat.lor (Nat.shiftLeft 0xe880800080000000 64) 0x8000000000000000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe880800080000000 64) 0x8000000000000000) 128) (Nat.lor (Nat.shiftLeft 0x8000000000000000 64) 0x8000000000000000)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfef8ec80ea808080 64) 0xf8e0800080000000) 128) (Nat.lor (Nat.shiftLeft 0xec80c80080000000 64) 0x8000000000000000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xea808000a8000000 64) 0x8000000000000000) 128) (Nat.lor (Nat.shiftLeft 0x8000000000000000 64) 0x8000000000000000))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe880808080808000 64) 0x8000000000000000) 128) (Nat.lor (Nat.shiftLeft 0x8000000000000000 64) 0x8000000000000000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8000000000000000 64) 0x8000000000000000) 128) (Nat.lor (Nat.shiftLeft 0x8000000000000000 64) 0x0)))))))))

theorem witness_mono : Monotone2 witness := monotone2B_sound (by decide +kernel)

theorem witness_size : witness.size ≤ 123 := by decide +kernel

theorem witness_col : ((wireCols 15 witness).getD 133 0 == tbl) = true := by decide +kernel

theorem witness_eval (x : Fin 15 → Bool) :
    witness.eval (List.ofFn x) = tbl.testBit (tableIndex x) :=
  wire_of_expr (f := fun x => tbl.testBit (tableIndex x)) 133 tbl (by decide +kernel) witness_col
    (fun _ => rfl) x

end PEqualNP.Outside.L_meta_130729_aux

theorem PEqualNP.Outside.L_meta_130729 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 123 ∧
  ∀ x : Fin 15 → Bool, C.eval (List.ofFn x) = (PEqualNP.Outside.L_meta_130729_aux.tbl : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) :=
  ⟨PEqualNP.Outside.L_meta_130729_aux.witness, PEqualNP.Outside.L_meta_130729_aux.witness_mono, PEqualNP.Outside.L_meta_130729_aux.witness_size, PEqualNP.Outside.L_meta_130729_aux.witness_eval⟩
