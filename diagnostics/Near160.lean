import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_19144_aux.NearPanel

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def isAONB : GateOp → Bool
  | GateOp.and => true
  | GateOp.or => true
  | GateOp.not => true
  | _ => false

def mask (n : ℕ) : ℕ := 2 ^ (2 ^ n) - 1

theorem testBit_mask {n k : ℕ} (hk : k < 2 ^ n) : (mask n).testBit k = true := by
  simp [mask, Nat.testBit_two_pow_sub_one, hk]

def gateCol (n : ℕ) (g : Gate) (cs : List ℕ) : ℕ :=
  match g.op with
  | GateOp.and => (g.inputs.map fun a => cs.getD a 0).foldr (· &&& ·) (mask n)
  | GateOp.or => (g.inputs.map fun a => cs.getD a 0).foldr (· ||| ·) 0
  | GateOp.not => mask n ^^^ (g.inputs.map fun a => cs.getD a 0).headD 0
  | _ => 0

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

def lcol (m : ℕ) : ℕ → ℕ
  | 0 => 2 ^ m - 1
  | j + 1 => 2 ^ m * lcol m j

def rcol (m v : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 ^ v + 2 ^ m * rcol m v k

def tcol (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | r :: rs => r + 2 ^ m * tcol m rs

def inCols (n m : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin n => lcol m i) ++ List.ofFn (fun j : Fin m => rcol m j n)

def pcols (N : ℕ) (C : Circuit) (n m : ℕ) : List ℕ :=
  C.gates.foldl (fun cs g => cs ++ [gateCol N g cs]) (inCols n m)

theorem lt_two_pow_of_lt {a b c : ℕ} (h : a < 2 ^ b) (hbc : b ≤ c) : a < 2 ^ c :=
  lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hbc)

theorem bit_lcol {m v : ℕ} (hv : v < m) : ∀ (j u : ℕ), (lcol m j).testBit (u * m + v) = decide (u = j) := by
  intro j
  induction j with
  | zero =>
    intro u
    cases u with
    | zero => simp [lcol, hv]
    | succ u =>
      simp only [lcol, Nat.testBit_two_pow_sub_one]
      have : m ≤ (u + 1) * m := Nat.le_mul_of_pos_left m (Nat.succ_pos u)
      simp; omega
  | succ j ih =>
    intro u
    rw [lcol, Nat.testBit_two_pow_mul]
    cases u with
    | zero => simp; omega
    | succ u =>
      have e : (u + 1) * m + v - m = u * m + v := by rw [Nat.succ_mul]; omega
      have g : (u + 1) * m + v ≥ m := by rw [Nat.succ_mul]; omega
      simp only [ge_iff_le, g, decide_true, Bool.true_and, e, ih u]
      simp

theorem bit_rcol {m v v' : ℕ} (hv : v < m) (hv' : v' < m) :
    ∀ (n u : ℕ), (rcol m v n).testBit (u * m + v') = decide (u < n ∧ v' = v) := by
  intro n
  induction n with
  | zero => intro u; simp [rcol]
  | succ n ih =>
    intro u
    have hlt : 2 ^ v < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) hv
    rw [rcol, Nat.add_comm, Nat.two_pow_add_eq_or_of_lt hlt, Nat.testBit_or, Nat.testBit_two_pow_mul,
      Nat.testBit_two_pow]
    cases u with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add]
      rw [show decide (v' ≥ m) = false from decide_eq_false (by omega), Bool.false_and, Bool.false_or]
      by_cases h : v' = v
      · subst h; simp
      · simp only [Nat.succ_pos, true_and, h, decide_false]
        exact decide_eq_false (fun e => h e.symm)
    | succ u =>
      have e : (u + 1) * m + v' - m = u * m + v' := by rw [Nat.succ_mul]; omega
      have g : (u + 1) * m + v' ≥ m := by rw [Nat.succ_mul]; omega
      have ne : v ≠ (u + 1) * m + v' := by rw [Nat.succ_mul]; omega
      simp only [g, decide_true, Bool.true_and, e, ih u, ne, decide_false, Bool.or_false]
      simp

theorem bit_tcol {m v : ℕ} (hv : v < m) :
    ∀ (rows : List ℕ), (∀ r ∈ rows, r < 2 ^ m) → ∀ u : ℕ,
      (tcol m rows).testBit (u * m + v) = (rows.getD u 0).testBit v := by
  intro rows
  induction rows with
  | nil => intro _ u; simp [tcol]
  | cons r rs ih =>
    intro hr u
    have hr0 : r < 2 ^ m := hr r List.mem_cons_self
    rw [tcol, Nat.add_comm, Nat.two_pow_add_eq_or_of_lt hr0, Nat.testBit_or, Nat.testBit_two_pow_mul]
    cases u with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add]
      rw [show decide (v ≥ m) = false from decide_eq_false (by omega), Bool.false_and, Bool.false_or]
      simp
    | succ u =>
      have e : (u + 1) * m + v - m = u * m + v := by rw [Nat.succ_mul]; omega
      have g : (u + 1) * m + v ≥ m := by rw [Nat.succ_mul]; omega
      have hz : r.testBit ((u + 1) * m + v) = false :=
        Nat.testBit_lt_two_pow (lt_two_pow_of_lt hr0 (by rw [Nat.succ_mul]; omega))
      simp only [g, decide_true, Bool.true_and, e, ih (fun x hx => hr x (List.mem_cons_of_mem _ hx)) u, hz,
        Bool.or_false, List.getD_cons_succ]

theorem agree_oneEach {n m : ℕ} (u : Fin n) (v : Fin m) :
    Agree (u.val * m + v.val) (inCols n m) (oneEach u v) := by
  refine ⟨by simp [inCols, oneEach], fun j => ?_⟩
  by_cases hj : j < n
  · rw [inCols, oneEach, List.getD_append _ _ _ _ (by simpa using hj), List.getD_append _ _ _ _ (by simpa using hj)]
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ (by simpa using hj)]
    simp only [List.getElem_ofFn]
    rw [bit_lcol v.isLt j u.val]
    simp [Fin.ext_iff, eq_comm]
  · by_cases hj2 : j < n + m
    · have h1 : (List.ofFn (fun i : Fin n => lcol m i)).length ≤ j := by simp; omega
      have h2 : (List.ofFn (fun i : Fin n => decide (i = u))).length ≤ j := by simp; omega
      rw [inCols, oneEach, List.getD_append_right _ _ _ _ h1, List.getD_append_right _ _ _ _ h2]
      simp only [List.length_ofFn]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
      simp only [List.getElem_ofFn]
      rw [bit_rcol (by omega) v.isLt n u.val]
      simp only [u.isLt, true_and]
      simp [Fin.ext_iff]; omega
    · rw [List.getD_eq_default _ _ (by simp [inCols]; omega), List.getD_eq_default _ _ (by simp [oneEach]; omega)]
      simp

theorem represents_of_pcols {n m N : ℕ} (hN : n * m ≤ 2 ^ N) (C : Circuit) (rows : List ℕ)
    (hrows : ∀ r ∈ rows, r < 2 ^ m) (hg : aonB C = true)
    (h : ((pcols N C n m).getD C.output 0 == tcol m rows) = true) :
    Represents (fun (u : Fin n) (v : Fin m) => (rows.getD u.val 0).testBit v.val) C := by
  intro u v
  have hk : u.val * m + v.val < 2 ^ N := by
    have : u.val * m + v.val < (u.val + 1) * m := by rw [Nat.succ_mul]; omega
    have : (u.val + 1) * m ≤ n * m := Nat.mul_le_mul_right m u.isLt
    omega
  have hg' : ∀ g ∈ C.gates, isAONB g.op = true := fun g hg2 => List.all_eq_true.mp hg g hg2
  have hA := agree_foldl hk C.gates _ _ hg' (agree_oneEach u v)
  have := hA.2 C.output
  rw [show C.gates.foldl _ (inCols n m) = pcols N C n m from rfl, beq_iff_eq.mp h,
    bit_tcol v.isLt rows hrows u.val] at this
  exact this.symm

def tab : List ℕ := [4072437107, 1493772957, 3292776642, 492322874, 427393721, 2827494032, 1959853349, 267266, 1752803493, 3562696474, 1951792035, 609258522, 810590224, 1751222997, 278923061, 1549101326, 1790444708, 11539544, 4098338560, 11563857, 2827494032, 14276508, 1076106374, 1409646722, 1754378169, 1356724126, 1429242046, 683770104, 1791536796, 2793541248, 542149656, 284168272]

def asGate (t : Nat × Nat × Nat) : Gate :=
  ⟨if t.1 = 2 then .not else if t.1 = 1 then .or else .and,
    if t.1 = 2 then [t.2.1] else [t.2.1,t.2.2]⟩
def codes : List (Nat × Nat × Nat) := [
(1,4,50),(1,14,48),(1,62,65),(1,18,53),(1,16,58),(1,63,68),(1,49,69),(1,0,47),(1,39,71),(1,54,72),
(1,48,73),(1,1,74),(1,41,75),(1,20,33),(1,58,77),(1,5,78),(1,46,79),(1,76,80),(1,10,36),(1,23,82),
(1,63,83),(0,81,84),(1,61,85),(1,26,86),(1,37,59),(1,11,88),(1,89,55),(1,87,90),(1,35,82),(1,6,92),
(1,91,93),(1,24,79),(0,94,95),(1,52,96),(1,15,97),(1,28,98),(1,43,62),(1,31,100),(1,59,101),(1,12,34),
(1,102,103),(1,11,30),(1,17,40),(1,45,106),(1,105,107),(1,104,108),(0,99,109),(1,8,110),(1,70,111),(1,22,112),
(1,0,19),(1,42,114),(1,41,101),(1,116,107),(1,115,117),(1,113,118),(0,67,119),(1,13,120),(1,121,60),(1,19,122),
(1,66,123),(1,64,124),(1,15,41),(1,83,67),(1,126,127),(1,103,67),(1,93,111),(1,129,130),(1,9,38),(1,75,132),
(1,1,122),(1,54,134),(1,113,135),(1,36,136),(1,2,51),(1,137,138),(0,133,139),(1,47,140),(1,141,87),(1,3,4),
(1,143,43),(1,142,144),(1,52,44),(1,46,146),(1,108,147),(1,145,148),(0,131,149),(1,37,150),(1,62,151),(1,28,152),
(1,126,9),(1,39,154),(1,138,155),(1,45,156),(1,93,73),(1,157,158),(0,153,159),(0,104,137),(1,25,161),(1,160,162),
(1,7,163),(1,22,164),(1,115,44),(1,166,163),(0,165,167),(1,32,168),(1,128,169),(0,125,170),(1,105,122),(1,56,172),
(0,145,173),(1,3,157),(1,140,80),(0,175,176),(1,174,177),(1,171,178),(1,29,97),(1,35,180),(0,181,155),(1,24,55),
(1,42,183),(1,40,184),(1,34,185),(1,151,186),(1,134,187),(1,6,66),(0,188,189),(1,16,180),(1,153,191),(1,72,192),
(1,57,87),(1,184,194),(0,193,195),(1,33,64),(1,74,165),(0,197,198),(1,88,138),(1,180,200),(1,112,144),(0,201,202),
(1,21,169),(1,51,130),(1,76,147),(1,205,206),(1,186,207),(0,204,208),(1,203,209),(1,199,210),(1,196,211),(1,190,212),
(1,182,213),(1,179,214),(1,94,133),(0,27,216),(0,148,167),(1,183,218),(1,132,219),(0,118,220),(1,217,221),(1,215,222)]
def witness : Circuit := ⟨codes.map asGate, 223⟩
theorem fan : FanInTwo witness := by
  intro g hg
  obtain ⟨⟨o,a,b⟩,_,rfl⟩ := List.mem_map.mp (show g ∈ codes.map asGate from hg)
  by_cases hn : o = 2 <;> by_cases ho : o = 1 <;> simp [asGate, hn, ho]
theorem hrows : ∀ r ∈ tab, r < 2 ^ 32 := by decide +kernel

theorem hg : aonB witness = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem hcol : ((pcols 10 witness 32 32).getD witness.output 0 == tcol 32 tab) = true := by decide +kernel

theorem rep : Represents (fun (u : Fin 32) (v : Fin 32) => (tab.getD u.val 0).testBit v.val) witness :=
  represents_of_pcols (n := 32) (m := 32) (N := 10) (by norm_num) witness tab hrows hg hcol
def postedRows : List ℕ := [0xf2bc7573, 0x59092a9d, 0xc443c8c2, 0x1d58483a, 0x1b7982bb, 0xa8882290, 0x74d0fd25, 0x00041402, 0x6879a8a5, 0xd65a6f1a, 0x7455fba3, 0x24508c1a, 0x3050a010, 0x68658ad5, 0x10a00735, 0x5e55690e, 0x6ab804a4, 0x00b01458, 0xf447af40, 0x00b07351, 0xa88c2290, 0x40d9d7bc, 0x40241486, 0x54058082, 0x6891afb9, 0x50ddf79e, 0x553080be, 0x28c180f8, 0x6ac8ae9e, 0xa6860e80, 0x20508c18, 0x10f01050]

def omissions : List (Nat × Nat) := [(3,11), (4,1), (4,25), (9,25), (13,18), (15,25), (18,6), (20,18), (21,5), (21,30), (28,1), (29,18)]

theorem listSize : omissions.length = 12 ∧ omissions.Nodup := by decide +kernel

theorem positiveOmissions : ∀ z ∈ omissions, z.1 < 32 ∧ z.2 < 32 ∧
    (postedRows.getD z.1 0).testBit z.2 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem boardAgreement : ∀ u v : Fin 32, (tab.getD u.val 0).testBit v.val =
    ((postedRows.getD u.val 0).testBit v.val && !(omissions.contains (u.val, v.val))) := by
  decide +kernel

theorem twelveOmissions :
    ∃ C : Circuit, FanInTwo C ∧ C.size ≤ 160 ∧
      Represents (fun u v : Fin 32 => (postedRows.getD u.val 0).testBit v.val &&
          !(omissions.contains (u.val, v.val))) C := by
  refine ⟨witness, fan, by decide +kernel, ?_⟩
  have heq : (fun u v : Fin 32 => (tab.getD u.val 0).testBit v.val) =
      (fun u v : Fin 32 => (postedRows.getD u.val 0).testBit v.val &&
        !(omissions.contains (u.val, v.val))) := by
    funext u v
    exact boardAgreement u v
  rw [← heq]
  exact rep

end PEqualNP.Outside.L_meta_19144_aux.NearPanel
