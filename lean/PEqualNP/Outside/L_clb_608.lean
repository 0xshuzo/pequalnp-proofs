import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_608_aux

open PEqualNP.CircuitLowerBounds

def gAnd (a b : ℕ) : Gate := ⟨GateOp.and, [a, b]⟩
def gOr (a b : ℕ) : Gate := ⟨GateOp.or, [a, b]⟩
def gNot (a : ℕ) : Gate := ⟨GateOp.not, [a]⟩
def gFalse : Gate := ⟨GateOp.or, []⟩

def stepGate (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def runGates (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl stepGate w

theorem runGates_nil (w : List Bool) : runGates [] w = w := rfl

theorem runGates_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    runGates (g :: gs) w = runGates gs (stepGate w g) := rfl

theorem runGates_append (gs1 gs2 : List Gate) (w : List Bool) :
    runGates (gs1 ++ gs2) w = runGates gs2 (runGates gs1 w) :=
  List.foldl_append

theorem runGates_length (gs : List Gate) (w : List Bool) :
    (runGates gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [runGates]
  | cons g gs ih =>
    rw [runGates_cons, ih]
    simp [stepGate]
    omega

theorem getD_append_left {α : Type} (l1 l2 : List α) (i : ℕ) (d : α) (hi : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_append_self {α : Type} (l : List α) (a d : α) :
    (l ++ [a]).getD l.length d = a := by
  simp [List.getD_eq_getElem?_getD]

theorem runGates_getD_old (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (runGates gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [runGates_cons, ih (stepGate w g) (by simp [stepGate]; omega)]
    exact getD_append_left w _ i false hi

def isFanInTwoGate (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem isFanInTwo_gAnd (a b : ℕ) : isFanInTwoGate (gAnd a b) := by
  simp [isFanInTwoGate, gAnd]

theorem isFanInTwo_gOr (a b : ℕ) : isFanInTwoGate (gOr a b) := by
  simp [isFanInTwoGate, gOr]

theorem isFanInTwo_gNot (a : ℕ) : isFanInTwoGate (gNot a) := by
  simp [isFanInTwoGate, gNot]

theorem isFanInTwo_gFalse : isFanInTwoGate gFalse := by
  simp [isFanInTwoGate, gFalse]

def haGates (curLen a c : ℕ) : List Gate :=
  [gOr a c, gAnd a c, gNot (curLen + 1), gAnd curLen (curLen + 2)]

theorem haGates_fit (curLen a c : ℕ) : ∀ g ∈ haGates curLen a c, isFanInTwoGate g := by
  intro g hg
  simp only [haGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact isFanInTwo_gOr a c
  · exact isFanInTwo_gAnd a c
  · exact isFanInTwo_gNot (curLen + 1)
  · exact isFanInTwo_gAnd curLen (curLen + 2)

theorem haGates_eval (w : List Bool) (a c : ℕ) (ha : a < w.length) (hc : c < w.length) :
    (runGates (haGates w.length a c) w).length = w.length + 4 ∧
    (runGates (haGates w.length a c) w).getD (w.length + 1) false = (w.getD a false && w.getD c false) ∧
    (runGates (haGates w.length a c) w).getD (w.length + 3) false = xor (w.getD a false) (w.getD c false) := by
  set L := w.length
  set A := w.getD a false
  set C := w.getD c false
  set w1 := stepGate w (gOr a c)
  set w2 := stepGate w1 (gAnd a c)
  set w3 := stepGate w2 (gNot (L + 1))
  set w4 := stepGate w3 (gAnd L (L + 2))
  have hw' : runGates (haGates w.length a c) w = w4 := rfl
  have hl1 : w1.length = L + 1 := by simp [w1, stepGate, L]
  have hl2 : w2.length = L + 2 := by simp [w2, stepGate, hl1]
  have hl3 : w3.length = L + 3 := by simp [w3, stepGate, hl2]
  have hl4 : w4.length = L + 4 := by simp [w4, stepGate, hl3]
  have h1_val : w1.getD L false = (A || C) := by
    dsimp only [w1, stepGate, gOr, GateOp.eval]
    rw [getD_append_self]
    simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false, A, C]
  have ha1 : w1.getD a false = A := getD_append_left w _ a false ha
  have hc1 : w1.getD c false = C := getD_append_left w _ c false hc
  have h2_val : w2.getD (L + 1) false = (A && C) := by
    dsimp only [w2, stepGate, gAnd, GateOp.eval]
    rw [← hl1, getD_append_self]
    simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true, ha1, hc1]
  have h2_old1 : w2.getD L false = (A || C) := by
    rw [← h1_val]; exact getD_append_left w1 _ L false (by omega)
  have h3_val : w3.getD (L + 2) false = !(A && C) := by
    dsimp only [w3, stepGate, gNot, GateOp.eval]
    rw [← hl2, getD_append_self]
    simp only [List.map_cons, List.map_nil, List.headD_cons, h2_val]
  have h3_old1 : w3.getD L false = (A || C) := by
    rw [← h2_old1]; exact getD_append_left w2 _ L false (by omega)
  have h3_old2 : w3.getD (L + 1) false = (A && C) := by
    rw [← h2_val]; exact getD_append_left w2 _ (L + 1) false (by omega)
  have h4_val : w4.getD (L + 3) false = xor A C := by
    dsimp only [w4, stepGate, gAnd, GateOp.eval]
    rw [← hl3, getD_append_self]
    simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true,
      h3_old1, h3_val]
    cases A <;> cases C <;> rfl
  have h4_old2 : w4.getD (L + 1) false = (A && C) := by
    rw [← h3_old2]; exact getD_append_left w3 _ (L + 1) false (by omega)
  rw [hw']
  exact ⟨hl4, h4_old2, h4_val⟩

def valBits (w : List Bool) : List ℕ → ℕ
  | [] => 0
  | b :: bs => (if w.getD b false then 1 else 0) + 2 * valBits w bs

theorem valBits_lt (w : List Bool) (bs : List ℕ) : valBits w bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [valBits]
  | cons b bs ih =>
    simp only [valBits, List.length_cons, pow_succ']
    cases w.getD b false <;> simp <;> omega

theorem valBits_congr (w1 w2 : List Bool) (bs : List ℕ)
    (h : ∀ b ∈ bs, w1.getD b false = w2.getD b false) :
    valBits w1 bs = valBits w2 bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [valBits]
    rw [h b (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem valBits_testBit (w : List Bool) (bs : List ℕ) (i : ℕ) (hi : i < bs.length) :
    Nat.testBit (valBits w bs) i = w.getD (bs.getD i 0) false := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero =>
      simp only [valBits, List.getD_cons_zero]
      cases h : w.getD b false
      · simp [Nat.testBit_zero]
      · simp [Nat.testBit_zero]
    | succ j =>
      simp only [valBits, List.getD_cons_succ, List.length_cons] at hi ⊢
      have hj : j < bs.length := by omega
      cases h : w.getD b false
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        rw [Nat.testBit_succ, Nat.mul_div_right _ (by decide)]
        exact ih j hj
      · simp only [↓reduceIte]
        rw [Nat.testBit_succ]
        have hdiv : (1 + 2 * valBits w bs) / 2 = valBits w bs := by omega
        rw [hdiv]
        exact ih j hj

def incAcc (curLen : ℕ) : List ℕ → ℕ → List Gate × List ℕ × ℕ
  | [], c => ([], [], c)
  | a :: rest, c =>
    let gs0 := haGates curLen a c
    let res := incAcc (curLen + 4) rest (curLen + 1)
    (gs0 ++ res.1, (curLen + 3) :: res.2.1, res.2.2)

theorem incAcc_spec (acc : List ℕ) (w : List Bool) (c : ℕ)
    (hacc : ∀ b ∈ acc, b < w.length) (hc : c < w.length) :
    let res := incAcc w.length acc c
    let w' := runGates res.1 w
    res.1.length = 4 * acc.length ∧
    res.2.1.length = acc.length ∧
    (∀ g ∈ res.1, isFanInTwoGate g) ∧
    (∀ b ∈ res.2.1, b < w'.length) ∧
    res.2.2 < w'.length ∧
    valBits w' res.2.1 + (if w'.getD res.2.2 false then 2 ^ acc.length else 0) =
      valBits w acc + (if w.getD c false then 1 else 0) := by
  induction acc generalizing w c with
  | nil =>
    refine ⟨by simp [incAcc], by simp [incAcc], by simp [incAcc], by simp [incAcc], hc, ?_⟩
    simp [incAcc, runGates, valBits]
  | cons a rest ih =>
    have ha : a < w.length := hacc a (by simp)
    have hrest : ∀ b ∈ rest, b < w.length := fun b hb => hacc b (by simp [hb])
    set w1 := runGates (haGates w.length a c) w
    obtain ⟨hl1, hcar, hsum⟩ := haGates_eval w a c ha hc
    change w1.length = w.length + 4 at hl1
    change w1.getD (w.length + 1) false = (w.getD a false && w.getD c false) at hcar
    change w1.getD (w.length + 3) false = xor (w.getD a false) (w.getD c false) at hsum
    have hrest1 : ∀ b ∈ rest, b < w1.length := fun b hb => by have := hrest b hb; omega
    have hc1 : w.length + 1 < w1.length := by omega
    have hres := ih w1 (w.length + 1) hrest1 hc1
    dsimp only at hres
    rw [hl1] at hres
    set res := incAcc (w.length + 4) rest (w.length + 1)
    set w' := runGates res.1 w1
    change res.1.length = 4 * rest.length ∧ res.2.1.length = rest.length ∧
      (∀ g ∈ res.1, isFanInTwoGate g) ∧ (∀ b ∈ res.2.1, b < w'.length) ∧
      res.2.2 < w'.length ∧
      valBits w' res.2.1 + (if w'.getD res.2.2 false then 2 ^ rest.length else 0) =
        valBits w1 rest + (if w1.getD (w.length + 1) false then 1 else 0) at hres
    obtain ⟨hlen, hal, hfit, hbd, hcbd, hval⟩ := hres
    have hw'_eq : runGates (haGates w.length a c ++ res.1) w = w' := runGates_append _ _ _
    have hlen_w' : w'.length = w1.length + res.1.length := runGates_length _ _
    have hw'_sum : w'.getD (w.length + 3) false = xor (w.getD a false) (w.getD c false) := by
      rw [runGates_getD_old res.1 w1 (w.length + 3) (by omega), hsum]
    have hw1_rest : valBits w1 rest = valBits w rest := by
      apply valBits_congr
      intro b hb
      exact runGates_getD_old (haGates w.length a c) w b (hrest b hb)
    change (haGates w.length a c ++ res.1).length = 4 * (a :: rest).length ∧
      ((w.length + 3) :: res.2.1).length = (a :: rest).length ∧
      (∀ g ∈ haGates w.length a c ++ res.1, isFanInTwoGate g) ∧
      (∀ b ∈ (w.length + 3) :: res.2.1, b < (runGates (haGates w.length a c ++ res.1) w).length) ∧
      res.2.2 < (runGates (haGates w.length a c ++ res.1) w).length ∧
      valBits (runGates (haGates w.length a c ++ res.1) w) ((w.length + 3) :: res.2.1) +
        (if (runGates (haGates w.length a c ++ res.1) w).getD res.2.2 false then 2 ^ (a :: rest).length else 0) =
        valBits w (a :: rest) + (if w.getD c false then 1 else 0)
    rw [hw'_eq]
    refine ⟨by simp only [List.length_append, haGates, List.length_cons, List.length_nil, hlen]; omega,
      by simp [hal], ?_, ?_, hcbd, ?_⟩
    · intro g hg
      rw [List.mem_append] at hg
      rcases hg with h1 | h2
      · exact haGates_fit _ _ _ g h1
      · exact hfit g h2
    · intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · omega
      · exact hbd b hb
    · simp only [valBits, List.length_cons, pow_succ', hw'_sum]
      rw [hcar, hw1_rest] at hval
      have hbit : (if xor (w.getD a false) (w.getD c false) then 1 else 0) +
          2 * (if (w.getD a false && w.getD c false) then 1 else 0) =
          (if w.getD a false then 1 else 0) + (if w.getD c false then 1 else 0) := by
        cases w.getD a false <;> cases w.getD c false <;> rfl
      cases hco : w'.getD res.2.2 false
      · simp only [hco, Bool.false_eq_true, ↓reduceIte, add_zero] at hval ⊢; omega
      · simp only [hco, ↓reduceIte] at hval ⊢; omega

def buildPopAux (k curLen : ℕ) (acc : List ℕ) : ℕ → List Gate × List ℕ
  | 0 => ([], acc)
  | j + 1 =>
    let p := buildPopAux k curLen acc j
    let res := incAcc (curLen + p.1.length) p.2 j
    (p.1 ++ res.1, res.2.1)

theorem buildPopAux_spec (k n : ℕ) (w0 : List Bool) (acc0 : List ℕ)
    (hacc0_len : acc0.length = k)
    (hacc0_bd : ∀ b ∈ acc0, b < w0.length)
    (hacc0_val : valBits w0 acc0 = 0)
    (hn : n ≤ w0.length)
    (hbound : n < 2 ^ k) :
    ∀ m : ℕ, m ≤ n →
      let p := buildPopAux k w0.length acc0 m
      let w' := runGates p.1 w0
      p.1.length = 4 * m * k ∧
      p.2.length = k ∧
      (∀ g ∈ p.1, isFanInTwoGate g) ∧
      (∀ b ∈ p.2, b < w'.length) ∧
      valBits w' p.2 = (Finset.range m).sum (fun j => if w0.getD j false then 1 else 0) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨by simp [buildPopAux], by simp [buildPopAux, hacc0_len], by simp [buildPopAux],
      hacc0_bd, by simp [buildPopAux, runGates, hacc0_val]⟩
  | succ m ih =>
    intro hm
    obtain ⟨hlen, hal, hfit, hbd, hval⟩ := ih (by omega)
    set p := buildPopAux k w0.length acc0 m
    set wm := runGates p.1 w0
    have hwm_len : wm.length = w0.length + p.1.length := runGates_length _ _
    have hm_lt : m < wm.length := by omega
    have hinc := incAcc_spec p.2 wm m hbd hm_lt
    dsimp only at hinc
    rw [hwm_len] at hinc
    set res := incAcc (w0.length + p.1.length) p.2 m
    set w' := runGates res.1 wm
    change res.1.length = 4 * p.2.length ∧ res.2.1.length = p.2.length ∧
      (∀ g ∈ res.1, isFanInTwoGate g) ∧ (∀ b ∈ res.2.1, b < w'.length) ∧
      res.2.2 < w'.length ∧
      valBits w' res.2.1 + (if w'.getD res.2.2 false then 2 ^ p.2.length else 0) =
        valBits wm p.2 + (if wm.getD m false then 1 else 0) at hinc
    obtain ⟨hilen, hial, hifit, hibd, _, hival⟩ := hinc
    have hw'_eq : runGates (p.1 ++ res.1) w0 = w' := runGates_append _ _ _
    have hm_old : wm.getD m false = w0.getD m false :=
      runGates_getD_old p.1 w0 m (by omega)
    have hsum_le : (Finset.range m).sum (fun j => if w0.getD j false then 1 else 0) ≤ m := by
      calc (Finset.range m).sum (fun j => if w0.getD j false then 1 else 0)
          ≤ (Finset.range m).sum (fun _ => 1) := by
            apply Finset.sum_le_sum; intro j _; split_ifs <;> omega
        _ = m := by simp
    have hcar_false : w'.getD res.2.2 false = false := by
      by_contra hne
      have ht : w'.getD res.2.2 false = true := by cases h : w'.getD res.2.2 false <;> simp_all
      rw [ht, hal, hval, hm_old] at hival
      simp only [↓reduceIte] at hival
      have hbit_le : (if w0.getD m false then 1 else 0) ≤ 1 := by split_ifs <;> omega
      omega
    change (p.1 ++ res.1).length = 4 * (m + 1) * k ∧
      res.2.1.length = k ∧
      (∀ g ∈ p.1 ++ res.1, isFanInTwoGate g) ∧
      (∀ b ∈ res.2.1, b < (runGates (p.1 ++ res.1) w0).length) ∧
      valBits (runGates (p.1 ++ res.1) w0) res.2.1 =
        (Finset.range (m + 1)).sum (fun j => if w0.getD j false then 1 else 0)
    rw [hw'_eq]
    refine ⟨by simp only [List.length_append, hlen, hilen, hal]; ring, by rw [hial, hal], ?_, hibd, ?_⟩
    · intro g hg
      rw [List.mem_append] at hg
      rcases hg with h1 | h2
      · exact hfit g h1
      · exact hifit g h2
    · rw [hcar_false, hval, hm_old] at hival
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hival
      rw [hival, Finset.sum_range_succ]

theorem sum_range_eq_filter_card {n : ℕ} (x : Fin n → Bool) :
    (Finset.range n).sum (fun j => if (List.ofFn x).getD j false then 1 else 0) =
      (Finset.univ.filter (fun j : Fin n => x j = true)).card := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← Fin.sum_univ_eq_sum_range (fun j => if (List.ofFn x).getD j false then 1 else 0) n]
  apply Finset.sum_congr rfl
  intro j _
  have hget : (List.ofFn x).getD (j : ℕ) false = x j := by
    simp [List.getD_eq_getElem?_getD]
  rw [hget]

theorem main_proof (n w : ℕ) :
    ∃ (C : Circuit) (out : Fin w → ℕ),
      PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 * n * (Nat.log 2 n + 2) ∧
      ∀ (x : Fin n → Bool) (i : Fin w),
        (C.wires (List.ofFn x)).getD (out i) false =
          Nat.testBit ((Finset.univ.filter (fun j : Fin n => x j = true)).card) (i : ℕ) := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨⟨[], 0⟩, fun _ => 0, by simp [PEqualNP.MetaComplexity.FanInTwo], by simp [Circuit.size], ?_⟩
    intro x i
    simp [Circuit.wires]
  · set k := Nat.log 2 n + 1
    have hlt_pow : n < 2 ^ k := Nat.lt_pow_succ_log_self (by decide) n
    set acc0 := List.replicate k n
    set p := buildPopAux k (n + 1) acc0 n
    set C : Circuit := ⟨gFalse :: p.1, 0⟩
    have hdummy_val : valBits (List.replicate n false ++ [false]) acc0 = 0 := by
      have hgetn : (List.replicate n false ++ [false]).getD n false = false := by
        simpa [List.length_replicate] using getD_append_self (List.replicate n false) false false
      have : ∀ l : List ℕ, (∀ b ∈ l, b = n) → valBits (List.replicate n false ++ [false]) l = 0 := by
        intro l hl
        induction l with
        | nil => rfl
        | cons b bs ih =>
          simp only [valBits, ih (fun z hz => hl z (by simp [hz])), mul_zero, add_zero]
          rw [hl b (by simp), hgetn]; rfl
      exact this acc0 (fun b hb => by simp [acc0] at hb; exact hb)
    have hdummy_spec := buildPopAux_spec k n (List.replicate n false ++ [false]) acc0
      (by simp [acc0]) (fun b hb => by simp [acc0] at hb; rw [hb]; simp)
      hdummy_val (by simp) hlt_pow n (le_refl n)
    dsimp only at hdummy_spec
    have hlen0 : (List.replicate n false ++ [false]).length = n + 1 := by simp
    rw [hlen0] at hdummy_spec
    have hp_len1 : p.1.length = 4 * n * k := hdummy_spec.1
    have hp_fit : ∀ g ∈ p.1, isFanInTwoGate g := hdummy_spec.2.2.1
    refine ⟨C, fun i => if (i : ℕ) < k then p.2.getD (i : ℕ) n else n, ?_, ?_, ?_⟩
    · intro g hg
      simp only [C, List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact isFanInTwo_gFalse
      · exact hp_fit g hg
    · have hsz : C.size = 1 + 4 * n * k := by
        simp only [C, Circuit.size, List.length_cons, hp_len1]; omega
      rw [hsz]
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      dsimp only [k]
      nlinarith
    · intro x i
      set wx := List.ofFn x
      have hwx_len : wx.length = n := List.length_ofFn
      set w0 := stepGate wx gFalse
      have hw0_len : w0.length = n + 1 := by simp [w0, stepGate, hwx_len]
      have hw0_n : w0.getD n false = false := by
        dsimp only [w0, stepGate, gFalse, GateOp.eval]
        rw [← hwx_len, getD_append_self]
        rfl
      have hacc0_val : valBits w0 acc0 = 0 := by
        have : ∀ l : List ℕ, (∀ b ∈ l, b = n) → valBits w0 l = 0 := by
          intro l hl
          induction l with
          | nil => rfl
          | cons b bs ih =>
            simp only [valBits, ih (fun z hz => hl z (by simp [hz])), mul_zero, add_zero]
            rw [hl b (by simp), hw0_n]
            rfl
        exact this acc0 (fun b hb => by simp [acc0] at hb; exact hb)
      have hspec := buildPopAux_spec k n w0 acc0
        (by simp [acc0]) (fun b hb => by simp [acc0] at hb; rw [hb]; omega)
        hacc0_val (by omega) hlt_pow n (le_refl n)
      dsimp only at hspec
      rw [hw0_len] at hspec
      have hplen : p.2.length = k := hspec.2.1
      have hpval : valBits (runGates p.1 w0) p.2 =
          (Finset.range n).sum (fun j => if w0.getD j false then 1 else 0) := hspec.2.2.2.2
      have hwires : C.wires wx = runGates p.1 w0 := rfl
      have hsum_eq : (Finset.range n).sum (fun j => if w0.getD j false then 1 else 0) =
          (Finset.univ.filter (fun j : Fin n => x j = true)).card := by
        rw [← sum_range_eq_filter_card x]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        have hget : w0.getD j false = wx.getD j false :=
          getD_append_left wx _ j false (by omega)
        rw [hget]
      rw [hsum_eq] at hpval
      rw [hwires]
      by_cases hi : (i : ℕ) < k
      · simp only [hi, ↓reduceIte]
        have htb := valBits_testBit (runGates p.1 w0) p.2 (i : ℕ) (by omega)
        rw [hpval] at htb
        have hd_eq : p.2.getD (i : ℕ) n = p.2.getD (i : ℕ) 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : (i : ℕ) < p.2.length)]
        rw [hd_eq, htb]
      · simp only [hi, ↓reduceIte]
        have hfalse : (runGates p.1 w0).getD n false = false := by
          rw [runGates_getD_old p.1 w0 n (by omega), hw0_n]
        rw [hfalse]
        have hcard_lt : (Finset.univ.filter (fun j : Fin n => x j = true)).card < 2 ^ (i : ℕ) := by
          have hc : (Finset.univ.filter (fun j : Fin n => x j = true)).card ≤ n := by
            calc (Finset.univ.filter (fun j : Fin n => x j = true)).card
                ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
              _ = n := by simp
          have hpow : 2 ^ k ≤ 2 ^ (i : ℕ) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        exact (Nat.testBit_eq_false_of_lt hcard_lt).symm

end PEqualNP.Outside.L_clb_608_aux

theorem PEqualNP.Outside.L_clb_608 : ∀ n w : ℕ, ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (out : Fin w → ℕ),
  PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 * n * (Nat.log 2 n + 2) ∧
  ∀ (x : Fin n → Bool) (i : Fin w),
    (C.wires (List.ofFn x)).getD (out i) false =
      Nat.testBit ((Finset.univ.filter (fun j : Fin n => x j = true)).card) (i : ℕ) := by
  exact PEqualNP.Outside.L_clb_608_aux.main_proof
