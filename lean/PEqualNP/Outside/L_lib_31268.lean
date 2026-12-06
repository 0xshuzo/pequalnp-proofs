import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_31268_aux
def base : List (List ℕ) := [[1, 3], [2, 26], [0, 27], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [2, 17], [1, 18], [2, 19], [1, 20], [2, 21], [1, 22], [2, 23], [1, 24], [2, 25], [1, 2], [0, 2], [0, 28], [1, 29], [0, 30], [1, 31], [0, 32], [1, 33], [0, 34], [1, 35], [0, 1]]
def n : ℕ := 36
def s : ℕ := 12
def t : ℕ := 31

theorem completionFalse {b : Bool} (h : b ≠ true) : b = false := by
  cases b with
  | false => rfl
  | true => exact (h rfl).elim


abbrev Cnf := List (List ℕ)

def litval (a : ℕ → Bool) (l : ℕ) : Bool := a (l / 2) != (l % 2 == 1)

def negLit (l : ℕ) : ℕ := if l % 2 = 0 then l + 1 else l - 1

theorem negates (a : ℕ → Bool) (l : ℕ) : litval a (negLit l) = !(litval a l) := by
  unfold negLit litval
  have hp := Nat.mod_lt l (by decide : 0 < 2)
  by_cases h : l % 2 = 0
  · have hd : (l+1)/2 = l/2 := by omega
    have hm : (l+1)%2 = 1 := by omega
    rw [ite_eq_left h, hd, hm, h]
    cases a (l/2) <;> rfl
  · have hd : (l-1)/2 = l/2 := by omega
    have hm : (l-1)%2 = 0 := by omega
    have hm' : l%2 = 1 := by omega
    rw [ite_eq_right h, hd, hm, hm']
    cases a (l/2) <;> rfl

def Sat (a : ℕ → Bool) (C : List ℕ) : Prop := ∃ p∈C, litval a p = true

def falseKnown (a : ℕ → Bool) (m : ℕ) : Prop :=
  ∀ p : ℕ, m.testBit p = true → litval a p = false

def mark (m p : ℕ) : ℕ := m ||| (1 <<< p)

theorem mark_spec (m p q : ℕ) : (mark m p).testBit q = true ↔ m.testBit q = true ∨ q = p := by
  have hs : (1 : ℕ) <<< p = 2 ^ p := by simp [Nat.shiftLeft_eq]
  simp only [mark, hs, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  constructor <;> rintro (h | h)
  · exact Or.inl h
  · exact Or.inr h.symm
  · exact Or.inl h
  · exact Or.inr h.symm

theorem mark_known {a : ℕ → Bool} {m p : ℕ} (hm : falseKnown a m)
    (hp : litval a p = false) : falseKnown a (mark m p) := by
  intro q hq
  rcases (mark_spec m p q).mp hq with hh | rfl
  · exact hm q hh
  · exact hp

theorem start_false {a : ℕ → Bool} (C : List ℕ) (h : ¬ Sat a C) :
    falseKnown a (C.foldl mark 0) := by
  have start : falseKnown a 0 := by simp [falseKnown]
  suffices H : ∀ (L : List ℕ) (m : ℕ), falseKnown a m →
      (∀ p∈L, litval a p = false) → falseKnown a (L.foldl mark m) by
    apply H C 0 start
    intro p hp
    exact completionFalse (fun htrue => h ⟨p,hp,htrue⟩)
  intro L
  induction L with
  | nil => simp
  | cons p L ih =>
    intro m hm hL
    apply ih (mark m p) (mark_known hm (hL p (by simp)))
    exact fun u hu => hL u (List.mem_cons_of_mem _ hu)

abbrev Tape := ℕ → List ℕ

def clause (F : Tape) (i : ℕ) : List ℕ := F i

def steps (F : Tape) (cut : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => false
  | [(i,_)], m => decide (i < cut) && (clause F i).all (m.testBit)
  | (i,p) :: t, m =>
    decide (i < cut) && (clause F i).all (fun l => (l == p) || m.testBit l) &&
      steps F cut t (mark m (negLit p))

theorem steps_sound (F : Tape) (cut : ℕ) (a : ℕ → Bool)
    (hF : ∀ i < cut, Sat a (clause F i)) (hints : List (ℕ × ℕ)) (m : ℕ)
    (hm : falseKnown a m) (h : steps F cut hints m = true) : False := by
  induction hints generalizing m with
  | nil => simp [steps] at h
  | cons e rest ih =>
    rcases e with ⟨i,p⟩
    cases rest with
    | nil =>
      simp only [steps, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨l,hl,ht⟩ := hF i h.1
      have hf := hm _ (List.all_eq_true.mp h.2 l hl)
      exact Bool.false_ne_true (hf.symm.trans ht)
    | cons e t =>
      simp only [steps, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨l,hl,ht⟩ := hF i h.1.1
      have ch := List.all_eq_true.mp h.1.2 l hl
      simp only [Bool.or_eq_true, beq_iff_eq] at ch
      rcases ch with rfl | hf
      · have hn : litval a (negLit l) = false := by rw [negates, ht]; rfl
        exact ih _ (mark_known hm hn) h.2
      · exact Bool.false_ne_true ((hm _ hf).symm.trans ht)

theorem rup (F : Tape) (a : ℕ → Bool) (cut : ℕ) (hints : List (ℕ × ℕ))
    (hF : ∀ i < cut, Sat a (clause F i)) (h : steps F cut hints ((clause F cut).foldl mark 0) = true) :
    Sat a (clause F cut) := by
  classical
  by_contra hn
  exact steps_sound F cut a hF hints _ (start_false _ hn) h


abbrev Extends (M : List (List ℕ)) :=
  ∀ v : ℕ, v < n → (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
    (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card

abbrev Win (M : List (List ℕ)) :=
  ∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
    (∀ i : ℕ, (p (i+1) ∈ M.getD (p i) [] ∧ q (i+1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)

def options (v : ℕ) : List ℕ :=
  (List.range n).filter (fun w => decide (w ≠ v ∧ w ∉ base.getD v []))

def deficient (v : ℕ) : Bool := decide (v < n ∧ (base.getD v []).toFinset.card < 3)

def assignment (pick : ℕ → ℕ) (x : ℕ) : Bool := pick (x / n) == x % n

def arcLit (v w : ℕ) : ℕ := 2 * (n * v + w)

theorem evalPos (pick : ℕ → ℕ) {v w : ℕ} (hw : w < n) :
    litval (assignment pick) (arcLit v w) = (pick v == w) := by
  have a : (n * v + w) / n = v := by unfold n at *; omega
  have b : (n * v + w) % n = w := by unfold n at *; omega
  unfold litval arcLit assignment
  have c : 2 * (n * v + w) / 2 = n * v + w := by omega
  have d : 2 * (n * v + w) % 2 = 0 := by omega
  simp [a, b, c, d]

theorem evalNeg (pick : ℕ → ℕ) {v w : ℕ} (hw : w < n) :
    litval (assignment pick) (arcLit v w + 1) = !(pick v == w) := by
  have e : negLit (arcLit v w) = arcLit v w + 1 := by
    have h : arcLit v w % 2 = 0 := by unfold arcLit; omega
    simp [negLit, h]
  rw [← e, negates, evalPos pick hw]

theorem optionBound {v w : ℕ} (hw : w ∈ options v) : w < n :=
  List.mem_range.mp (List.mem_filter.mp hw).1

theorem existsExtra (M : List (List ℕ)) (hM : Extends M) {v : ℕ}
    (h : deficient v = true) : ∃ w ∈ options v, w ∈ M.getD v [] := by
  classical
  obtain ⟨hv, low⟩ : v < n ∧ (base.getD v []).toFinset.card < 3 := of_decide_eq_true h
  have legal := hM v hv
  by_contra missing
  have inc : (M.getD v []).toFinset ⊆ (base.getD v []).toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw ⊢
    by_contra noBase
    obtain ⟨lt, neq⟩ := legal.2.1 w hw
    have allowed : w ∈ options v := List.mem_filter.mpr
      ⟨List.mem_range.mpr lt, decide_eq_true ⟨neq, noBase⟩⟩
    exact missing ⟨w, allowed, hw⟩
  have big := legal.2.2
  have le := Finset.card_le_card inc
  omega

def SoundPick (M : List (List ℕ)) (pick : ℕ → ℕ) : Prop :=
  ∀ v, deficient v = true → pick v ∈ options v ∧ pick v ∈ M.getD v []

theorem chooseExtra (M : List (List ℕ)) (hM : Extends M) :
    ∃ pick : ℕ → ℕ, SoundPick M pick := by
  classical
  have all (v : ℕ) : ∃ w, deficient v = true → w ∈ options v ∧ w ∈ M.getD v [] := by
    by_cases h : deficient v = true
    · obtain ⟨w, hw, hm⟩ := existsExtra M hM h
      exact ⟨w, fun _ => ⟨hw,hm⟩⟩
    · exact ⟨0, fun e => (h e).elim⟩
  exact ⟨fun v => Classical.choose (all v), fun v => Classical.choose_spec (all v)⟩

theorem chain (M : List (List ℕ)) (P : List ℕ) (a : ℕ) (ha : a ∈ P)
    (next : ∀ v ∈ P, ∃ w ∈ P, w ∈ M.getD v []) :
    ∃ p : ℕ → ℕ, p 0 = a ∧ (∀ i, p i ∈ P) ∧ (∀ i, p (i+1) ∈ M.getD (p i) []) := by
  let f (x : {v : ℕ // v ∈ P}) : {v : ℕ // v ∈ P} :=
    ⟨Classical.choose (next x.val x.prop), (Classical.choose_spec (next x.val x.prop)).1⟩
  let p : ℕ → {v : ℕ // v ∈ P} := fun i => Nat.rec ⟨a,ha⟩ (fun _ x => f x) i
  refine ⟨fun i => (p i).val, rfl, fun i => (p i).prop, ?_⟩
  intro i
  exact (Classical.choose_spec (next (p i).val (p i).prop)).2

def baseHits (c v : ℕ) : Bool :=
  (base.getD v []).any (fun w => c.testBit w == c.testBit v)

def colorOK (c : ℕ) : Bool :=
  (c.testBit s && !c.testBit t) &&
    (List.range n).all (fun v => baseHits c v || deficient v)

def blocker (c : ℕ) : List ℕ :=
  (List.range n).flatMap (fun v => if baseHits c v then [] else
    ((options v).filter (fun w => c.testBit w != c.testBit v)).map (arcLit v))

theorem covering (M : List (List ℕ)) (hM : Extends M) (pick : ℕ → ℕ) (selected : SoundPick M pick)
    {c : ℕ} (ok : colorOK c = true) (outside : ¬ Sat (assignment pick) (blocker c)) : Win M := by
  classical
  obtain ⟨starts, all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hS, hT⟩ := Bool.and_eq_true_iff.mp starts
  have step (v : ℕ) (hv : v < n) :
      ∃ w, w < n ∧ c.testBit w = c.testBit v ∧ w ∈ M.getD v [] := by
    by_cases baseYes : baseHits c v = true
    · obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp baseYes
      have edge := (hM v hv).1 w hw
      exact ⟨w, ((hM v hv).2.1 w edge).1, beq_iff_eq.mp hc, edge⟩
    · have hb : baseHits c v = false := completionFalse baseYes
      have axes := List.all_eq_true.mp all v (List.mem_range.mpr hv)
      have hd : deficient v = true := by simpa only [hb, Bool.false_or] using axes
      obtain ⟨possible, edge⟩ := selected v hd
      have lt := optionBound possible
      refine ⟨pick v, lt, ?_, edge⟩
      by_contra different
      apply outside
      refine ⟨arcLit v (pick v), ?_, ?_⟩
      · unfold blocker
        apply List.mem_flatMap.mpr
        refine ⟨v, List.mem_range.mpr hv, ?_⟩
        simp only [hb, Bool.false_eq_true, ite_false]
        exact List.mem_map.mpr ⟨pick v,
          List.mem_filter.mpr ⟨possible, bne_iff_ne.mpr different⟩, rfl⟩
      · rw [evalPos pick lt]
        exact beq_iff_eq.mpr rfl
  let P := (List.range n).filter c.testBit
  let Q := (List.range n).filter (fun v => !c.testBit v)
  have sMem : s ∈ P := List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), hS⟩
  have tMem : t ∈ Q := List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), hT⟩
  obtain ⟨p, hP, pin, pe⟩ := chain M P s sMem (by
    intro v hv
    obtain ⟨hvn, color⟩ := List.mem_filter.mp hv
    obtain ⟨w, hw, eq, e⟩ := step v (List.mem_range.mp hvn)
    exact ⟨w, List.mem_filter.mpr ⟨List.mem_range.mpr hw, eq.trans color⟩, e⟩)
  obtain ⟨q, hQ, qin, qe⟩ := chain M Q t tMem (by
    intro v hv
    obtain ⟨hvn, color⟩ := List.mem_filter.mp hv
    obtain ⟨w, hw, eq, e⟩ := step v (List.mem_range.mp hvn)
    exact ⟨w, List.mem_filter.mpr ⟨List.mem_range.mpr hw, by rw [eq]; exact color⟩, e⟩)
  refine ⟨p,q,hP,hQ,fun i => ⟨pe i, qe i⟩, ?_⟩
  intro i j eq
  have h1 : c.testBit (p i) = true := (List.mem_filter.mp (pin i)).2
  have h2 : (!c.testBit (q j)) = true := (List.mem_filter.mp (qin j)).2
  rw [← eq, h1] at h2
  contradiction

abbrev Key := ℕ × ℕ × ℕ × ℕ

def keyEntry : Key → List ℕ
  | (0,v,_,_) => (options v).map (arcLit v)
  | (1,v,a,b) => [arcLit v a+1, arcLit v b+1]
  | (2,c,_,_) => blocker c
  | _ => []

def keyOK : Key → Bool
  | (0,v,_,_) => deficient v
  | (1,_,a,b) => decide (a < n ∧ b < n ∧ a ≠ b)
  | (2,c,_,_) => colorOK c
  | _ => false

theorem inputSound (M : List (List ℕ)) (hM : Extends M) (pick : ℕ → ℕ)
    (selected : SoundPick M pick) (noWin : ¬ Win M) (k : Key)
    (ok : keyOK k = true) : Sat (assignment pick) (keyEntry k) := by
  classical
  rcases k with ⟨tag,v,a,b⟩
  cases tag with
  | zero =>
    obtain ⟨p, _⟩ := selected v ok
    refine ⟨arcLit v (pick v), List.mem_map.mpr ⟨pick v,p,rfl⟩, ?_⟩
    rw [evalPos pick (optionBound p)]
    exact beq_iff_eq.mpr rfl
  | succ tag =>
    cases tag with
    | zero =>
      obtain ⟨ha,hb,diff⟩ : a < n ∧ b < n ∧ a ≠ b := of_decide_eq_true ok
      by_cases h : pick v = a
      · refine ⟨arcLit v b+1, by simp [keyEntry], ?_⟩
        rw [evalNeg pick hb, beq_eq_false_iff_ne.mpr (fun e => diff (h.symm.trans e))]
        rfl
      · refine ⟨arcLit v a+1, by simp [keyEntry], ?_⟩
        rw [evalNeg pick ha, beq_eq_false_iff_ne.mpr h]
        rfl
    | succ tag =>
      cases tag with
      | zero =>
        change Sat (assignment pick) (blocker v)
        by_contra hn
        exact noWin (covering M hM pick selected ok hn)
      | succ tag => simp [keyOK] at ok

def seedCheck (k : Key) (C : List ℕ) : Bool := keyOK k && decide (keyEntry k = C)

def replayCheck (F : Tape) (H : ℕ → List (ℕ × ℕ)) (j : ℕ) : Bool :=
  steps F j (H j) ((F j).foldl mark 0)

theorem replayChecked (M : List (List ℕ)) (hM : Extends M)
    (F : Tape) (K : ℕ → Key) (H : ℕ → List (ℕ × ℕ)) (initial root : ℕ)
    (inputs : ∀ j < initial, seedCheck (K j) (F j) = true)
    (derived : ∀ j, initial ≤ j → j ≤ root → replayCheck F H j = true)
    (last : F root = []) : Win M := by
  classical
  by_contra noWin
  obtain ⟨pick, selected⟩ := chooseExtra M hM
  have all (j : ℕ) (bound : j ≤ root) : Sat (assignment pick) (F j) := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases first : j < initial
      · obtain ⟨legal, same⟩ := Bool.and_eq_true_iff.mp (inputs j first)
        rw [← of_decide_eq_true same]
        exact inputSound M hM pick selected noWin _ legal
      · exact rup F (assignment pick) j (H j) (fun i hi => ih i hi (hi.le.trans bound))
          (derived j (Nat.le_of_not_lt first) bound)
  have h := all root le_rfl
  rw [last] at h
  simp [Sat] at h


def rowsAtPart0 : Array (List ℕ) := #[
  [5, 9],
  [5, 11],
  [5, 15],
  [5, 17],
  [5, 19],
  [5, 23],
  [5, 25],
  [5, 29],
  [5, 35],
  [5, 53],
  [5, 61],
  [5, 63],
  [5, 65],
  [5, 69],
  [5, 71],
  [9, 11],
  [9, 13],
  [9, 15],
  [9, 17],
  [9, 19]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [9, 21],
  [9, 23],
  [9, 25],
  [9, 27],
  [9, 29],
  [9, 31],
  [9, 33],
  [9, 35],
  [9, 37],
  [9, 39],
  [9, 43],
  [9, 45],
  [9, 47],
  [9, 49],
  [9, 53],
  [9, 55],
  [9, 57],
  [9, 59],
  [9, 61],
  [9, 63]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [9, 65],
  [9, 67],
  [9, 69],
  [9, 71],
  [11, 13],
  [11, 15],
  [11, 17],
  [11, 19],
  [11, 21],
  [11, 23],
  [11, 25],
  [11, 27],
  [11, 29],
  [11, 31],
  [11, 33],
  [11, 35],
  [11, 37],
  [11, 39],
  [11, 43],
  [11, 45]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [11, 47],
  [11, 49],
  [11, 53],
  [11, 55],
  [11, 57],
  [11, 59],
  [11, 61],
  [11, 63],
  [11, 65],
  [11, 67],
  [11, 69],
  [11, 71],
  [13, 53],
  [13, 61],
  [13, 63],
  [13, 65],
  [13, 69],
  [13, 71],
  [15, 45],
  [15, 49]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [15, 53],
  [15, 59],
  [15, 61],
  [15, 63],
  [15, 65],
  [15, 67],
  [15, 69],
  [15, 71],
  [17, 43],
  [17, 45],
  [17, 49],
  [17, 51],
  [17, 53],
  [17, 57],
  [17, 59],
  [17, 61],
  [17, 63],
  [17, 65],
  [17, 67],
  [17, 69]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [17, 71],
  [19, 45],
  [19, 49],
  [19, 53],
  [19, 59],
  [19, 61],
  [19, 63],
  [19, 65],
  [19, 67],
  [19, 69],
  [19, 71],
  [21, 53],
  [21, 61],
  [21, 63],
  [21, 65],
  [21, 69],
  [21, 71],
  [23, 39],
  [23, 45],
  [23, 49]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [23, 53],
  [23, 59],
  [23, 61],
  [23, 63],
  [23, 65],
  [23, 67],
  [23, 69],
  [23, 71],
  [25, 43],
  [25, 45],
  [25, 49],
  [25, 51],
  [25, 53],
  [25, 59],
  [25, 61],
  [25, 63],
  [25, 65],
  [25, 67],
  [25, 69],
  [25, 71]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [27, 53],
  [27, 61],
  [27, 63],
  [27, 65],
  [27, 69],
  [27, 71],
  [29, 43],
  [29, 45],
  [29, 49],
  [29, 51],
  [29, 53],
  [29, 59],
  [29, 61],
  [29, 63],
  [29, 65],
  [29, 67],
  [29, 69],
  [29, 71],
  [31, 39],
  [31, 53]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [31, 61],
  [31, 63],
  [31, 65],
  [31, 69],
  [31, 71],
  [33, 39],
  [33, 53],
  [33, 61],
  [33, 63],
  [33, 65],
  [33, 69],
  [33, 71],
  [35, 39],
  [35, 45],
  [35, 49],
  [35, 53],
  [35, 59],
  [35, 61],
  [35, 63],
  [35, 65]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [35, 67],
  [35, 69],
  [35, 71],
  [37, 53],
  [37, 61],
  [37, 63],
  [37, 65],
  [37, 69],
  [37, 71],
  [39, 53],
  [39, 57],
  [39, 61],
  [39, 63],
  [39, 65],
  [39, 69],
  [39, 71],
  [41, 53],
  [41, 59],
  [41, 61],
  [41, 63]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [41, 65],
  [41, 67],
  [41, 69],
  [41, 71],
  [43, 53],
  [43, 61],
  [43, 63],
  [43, 65],
  [43, 69],
  [43, 71],
  [45, 53],
  [45, 59],
  [45, 61],
  [45, 63],
  [45, 65],
  [45, 69],
  [45, 71],
  [47, 53],
  [47, 61],
  [47, 63]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [47, 65],
  [47, 69],
  [47, 71],
  [49, 53],
  [49, 61],
  [49, 63],
  [49, 65],
  [49, 69],
  [49, 71],
  [51, 53],
  [51, 59],
  [51, 61],
  [51, 63],
  [51, 65],
  [51, 67],
  [51, 69],
  [51, 71],
  [53, 55],
  [53, 57],
  [55, 61]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [55, 63],
  [55, 65],
  [55, 69],
  [55, 71],
  [57, 61],
  [57, 63],
  [57, 65],
  [57, 69],
  [57, 71],
  [73, 83],
  [73, 85],
  [73, 87],
  [73, 89],
  [73, 91],
  [73, 93],
  [73, 95],
  [73, 97],
  [73, 99],
  [73, 101],
  [73, 103]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [73, 105],
  [73, 107],
  [73, 109],
  [73, 111],
  [73, 113],
  [73, 115],
  [73, 117],
  [73, 119],
  [73, 121],
  [73, 123],
  [73, 127],
  [73, 129],
  [73, 131],
  [73, 133],
  [73, 135],
  [73, 137],
  [73, 139],
  [73, 141],
  [73, 143],
  [79, 83]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [79, 85],
  [79, 87],
  [79, 89],
  [79, 91],
  [79, 93],
  [79, 95],
  [79, 97],
  [79, 99],
  [79, 101],
  [79, 103],
  [79, 105],
  [79, 107],
  [79, 109],
  [79, 111],
  [79, 113],
  [79, 115],
  [79, 117],
  [79, 119],
  [79, 121],
  [79, 123]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [79, 127],
  [79, 129],
  [79, 131],
  [79, 133],
  [79, 135],
  [79, 137],
  [79, 139],
  [79, 141],
  [79, 143],
  [81, 85],
  [81, 87],
  [81, 89],
  [81, 91],
  [81, 93],
  [81, 95],
  [81, 97],
  [81, 99],
  [81, 101],
  [81, 103],
  [81, 105]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [81, 107],
  [81, 109],
  [81, 111],
  [81, 113],
  [81, 115],
  [81, 117],
  [81, 119],
  [81, 121],
  [81, 123],
  [81, 127],
  [81, 129],
  [81, 131],
  [81, 133],
  [81, 135],
  [81, 137],
  [81, 139],
  [81, 141],
  [81, 143],
  [83, 131],
  [83, 135]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [83, 139],
  [83, 141],
  [83, 143],
  [85, 131],
  [85, 135],
  [85, 139],
  [85, 141],
  [85, 143],
  [87, 131],
  [87, 135],
  [87, 139],
  [87, 141],
  [87, 143],
  [89, 131],
  [89, 135],
  [89, 139],
  [89, 141],
  [89, 143],
  [91, 131],
  [91, 135]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [91, 139],
  [91, 141],
  [91, 143],
  [93, 131],
  [93, 135],
  [93, 139],
  [93, 141],
  [93, 143],
  [95, 131],
  [95, 135],
  [95, 139],
  [95, 141],
  [95, 143],
  [97, 131],
  [97, 135],
  [97, 139],
  [97, 141],
  [97, 143],
  [99, 131],
  [99, 135]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [99, 139],
  [99, 141],
  [99, 143],
  [101, 131],
  [101, 135],
  [101, 139],
  [101, 141],
  [101, 143],
  [103, 131],
  [103, 135],
  [103, 139],
  [103, 141],
  [103, 143],
  [105, 131],
  [105, 135],
  [105, 139],
  [105, 141],
  [105, 143],
  [107, 131],
  [107, 135]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [107, 139],
  [107, 141],
  [107, 143],
  [109, 131],
  [109, 135],
  [109, 139],
  [109, 141],
  [109, 143],
  [111, 131],
  [111, 135],
  [111, 139],
  [111, 141],
  [111, 143],
  [113, 131],
  [113, 135],
  [113, 139],
  [113, 141],
  [113, 143],
  [115, 131],
  [115, 135]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [115, 139],
  [115, 141],
  [115, 143],
  [117, 131],
  [117, 135],
  [117, 139],
  [117, 141],
  [117, 143],
  [119, 131],
  [119, 135],
  [119, 139],
  [119, 141],
  [119, 143],
  [121, 131],
  [121, 135],
  [121, 139],
  [121, 141],
  [121, 143],
  [123, 131],
  [123, 135]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [123, 139],
  [123, 141],
  [123, 143],
  [127, 131],
  [127, 135],
  [127, 139],
  [127, 141],
  [127, 143],
  [147, 151],
  [147, 153],
  [147, 155],
  [147, 157],
  [147, 159],
  [147, 161],
  [147, 163],
  [147, 165],
  [147, 167],
  [147, 169],
  [147, 171],
  [147, 173]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [147, 175],
  [147, 177],
  [147, 179],
  [147, 181],
  [147, 183],
  [147, 185],
  [147, 187],
  [147, 189],
  [147, 191],
  [147, 193],
  [147, 195],
  [147, 201],
  [147, 203],
  [151, 157],
  [151, 165],
  [151, 193],
  [151, 195],
  [151, 197],
  [151, 201],
  [151, 203]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [151, 205],
  [151, 207],
  [151, 209],
  [151, 211],
  [151, 213],
  [151, 215],
  [153, 197],
  [153, 201],
  [153, 203],
  [153, 205],
  [153, 207],
  [153, 209],
  [153, 211],
  [153, 213],
  [153, 215],
  [155, 165],
  [155, 197],
  [155, 201],
  [155, 203],
  [155, 205]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [155, 207],
  [155, 209],
  [155, 211],
  [155, 213],
  [155, 215],
  [157, 187],
  [157, 189],
  [157, 191],
  [157, 197],
  [157, 201],
  [157, 203],
  [157, 205],
  [157, 207],
  [157, 209],
  [157, 211],
  [157, 213],
  [157, 215],
  [159, 187],
  [159, 189],
  [159, 197]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [159, 201],
  [159, 203],
  [159, 205],
  [159, 207],
  [159, 209],
  [159, 211],
  [159, 213],
  [159, 215],
  [161, 197],
  [161, 201],
  [161, 203],
  [161, 205],
  [161, 207],
  [161, 209],
  [161, 211],
  [161, 213],
  [161, 215],
  [163, 197],
  [163, 201],
  [163, 203]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [163, 205],
  [163, 207],
  [163, 209],
  [163, 211],
  [163, 213],
  [163, 215],
  [165, 187],
  [165, 189],
  [165, 191],
  [165, 197],
  [165, 201],
  [165, 203],
  [165, 205],
  [165, 207],
  [165, 209],
  [165, 211],
  [165, 213],
  [165, 215],
  [167, 197],
  [167, 201]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [167, 203],
  [167, 205],
  [167, 207],
  [167, 209],
  [167, 211],
  [167, 213],
  [167, 215],
  [169, 197],
  [169, 201],
  [169, 203],
  [169, 205],
  [169, 207],
  [169, 209],
  [169, 211],
  [169, 213],
  [169, 215],
  [171, 197],
  [171, 201],
  [171, 203],
  [171, 205]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [171, 207],
  [171, 209],
  [171, 211],
  [171, 213],
  [171, 215],
  [173, 197],
  [173, 201],
  [173, 203],
  [173, 205],
  [173, 207],
  [173, 209],
  [173, 211],
  [173, 213],
  [173, 215],
  [175, 197],
  [175, 201],
  [175, 203],
  [175, 205],
  [175, 207],
  [175, 209]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [175, 211],
  [175, 213],
  [175, 215],
  [177, 197],
  [177, 201],
  [177, 203],
  [177, 205],
  [177, 207],
  [177, 209],
  [177, 211],
  [177, 213],
  [177, 215],
  [179, 197],
  [179, 201],
  [179, 203],
  [179, 205],
  [179, 207],
  [179, 209],
  [179, 211],
  [179, 213]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [179, 215],
  [181, 197],
  [181, 201],
  [181, 203],
  [181, 205],
  [181, 207],
  [181, 209],
  [181, 211],
  [181, 213],
  [181, 215],
  [183, 197],
  [183, 201],
  [183, 203],
  [183, 205],
  [183, 207],
  [183, 209],
  [183, 211],
  [183, 213],
  [183, 215],
  [185, 197]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [185, 201],
  [185, 203],
  [185, 205],
  [185, 207],
  [185, 209],
  [185, 211],
  [185, 213],
  [185, 215],
  [187, 193],
  [187, 195],
  [187, 197],
  [187, 201],
  [187, 203],
  [187, 205],
  [187, 207],
  [187, 209],
  [187, 211],
  [187, 213],
  [187, 215],
  [189, 193]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [189, 195],
  [189, 197],
  [189, 201],
  [189, 203],
  [189, 205],
  [189, 207],
  [189, 209],
  [189, 211],
  [189, 213],
  [189, 215],
  [191, 193],
  [191, 197],
  [191, 201],
  [191, 203],
  [191, 205],
  [191, 207],
  [191, 209],
  [191, 211],
  [191, 213],
  [191, 215]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [193, 197],
  [193, 201],
  [193, 203],
  [193, 205],
  [193, 207],
  [193, 209],
  [193, 211],
  [193, 213],
  [193, 215],
  [195, 197],
  [195, 201],
  [195, 203],
  [195, 205],
  [195, 207],
  [195, 209],
  [195, 211],
  [195, 213],
  [195, 215],
  [201, 215],
  [203, 215]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [221, 269],
  [221, 277],
  [221, 279],
  [221, 281],
  [221, 283],
  [221, 285],
  [221, 287],
  [227, 229],
  [227, 231],
  [227, 233],
  [227, 235],
  [227, 237],
  [227, 239],
  [227, 241],
  [227, 243],
  [227, 245],
  [227, 247],
  [227, 249],
  [227, 251],
  [227, 253]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [227, 255],
  [227, 257],
  [227, 259],
  [227, 261],
  [227, 263],
  [227, 265],
  [227, 267],
  [227, 269],
  [227, 271],
  [227, 273],
  [227, 275],
  [227, 277],
  [227, 279],
  [227, 281],
  [227, 283],
  [227, 285],
  [227, 287],
  [229, 231],
  [229, 233],
  [229, 235]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [229, 237],
  [229, 239],
  [229, 241],
  [229, 243],
  [229, 245],
  [229, 247],
  [229, 249],
  [229, 251],
  [229, 253],
  [229, 255],
  [229, 257],
  [229, 259],
  [229, 267],
  [229, 269],
  [229, 271],
  [229, 273],
  [229, 275],
  [229, 277],
  [229, 279],
  [229, 281]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [229, 283],
  [229, 285],
  [229, 287],
  [231, 249],
  [231, 255],
  [231, 257],
  [231, 259],
  [231, 261],
  [231, 263],
  [231, 265],
  [231, 267],
  [231, 269],
  [231, 271],
  [231, 273],
  [231, 275],
  [231, 277],
  [231, 279],
  [231, 281],
  [231, 283],
  [231, 285]
]

def rowsAtPart39 : Array (List ℕ) := #[
  [231, 287],
  [233, 257],
  [233, 261],
  [233, 265],
  [233, 269],
  [233, 277],
  [233, 279],
  [233, 281],
  [233, 283],
  [233, 285],
  [233, 287],
  [235, 257],
  [235, 261],
  [235, 265],
  [235, 269],
  [235, 277],
  [235, 279],
  [235, 281],
  [235, 283],
  [235, 285]
]

def rowsAtPart40 : Array (List ℕ) := #[
  [235, 287],
  [237, 257],
  [237, 261],
  [237, 265],
  [237, 269],
  [237, 277],
  [237, 279],
  [237, 281],
  [237, 283],
  [237, 285],
  [237, 287],
  [239, 257],
  [239, 261],
  [239, 265],
  [239, 269],
  [239, 277],
  [239, 279],
  [239, 281],
  [239, 283],
  [239, 285]
]

def rowsAtPart41 : Array (List ℕ) := #[
  [239, 287],
  [241, 257],
  [241, 261],
  [241, 265],
  [241, 269],
  [241, 277],
  [241, 279],
  [241, 281],
  [241, 283],
  [241, 285],
  [241, 287],
  [243, 257],
  [243, 261],
  [243, 265],
  [243, 269],
  [243, 277],
  [243, 279],
  [243, 281],
  [243, 283],
  [243, 285]
]

def rowsAtPart42 : Array (List ℕ) := #[
  [243, 287],
  [245, 257],
  [245, 261],
  [245, 265],
  [245, 269],
  [245, 277],
  [245, 279],
  [245, 281],
  [245, 283],
  [245, 285],
  [245, 287],
  [247, 257],
  [247, 261],
  [247, 265],
  [247, 269],
  [247, 277],
  [247, 279],
  [247, 281],
  [247, 283],
  [247, 285]
]

def rowsAtPart43 : Array (List ℕ) := #[
  [247, 287],
  [249, 255],
  [249, 257],
  [249, 259],
  [249, 261],
  [249, 263],
  [249, 265],
  [249, 267],
  [249, 269],
  [249, 273],
  [249, 277],
  [249, 279],
  [249, 281],
  [249, 283],
  [249, 285],
  [249, 287],
  [251, 257],
  [251, 261],
  [251, 265],
  [251, 269]
]

def rowsAtPart44 : Array (List ℕ) := #[
  [251, 277],
  [251, 279],
  [251, 281],
  [251, 283],
  [251, 285],
  [251, 287],
  [253, 257],
  [253, 261],
  [253, 265],
  [253, 269],
  [253, 277],
  [253, 279],
  [253, 281],
  [253, 283],
  [253, 285],
  [253, 287],
  [255, 269],
  [255, 273],
  [255, 277],
  [255, 279]
]

def rowsAtPart45 : Array (List ℕ) := #[
  [255, 281],
  [255, 283],
  [255, 285],
  [255, 287],
  [257, 261],
  [257, 263],
  [257, 265],
  [257, 269],
  [257, 273],
  [257, 275],
  [257, 277],
  [257, 279],
  [257, 281],
  [259, 269],
  [259, 273],
  [259, 277],
  [259, 279],
  [259, 281],
  [259, 283],
  [259, 285]
]

def rowsAtPart46 : Array (List ℕ) := #[
  [259, 287],
  [261, 269],
  [261, 271],
  [261, 273],
  [261, 275],
  [261, 277],
  [261, 279],
  [261, 281],
  [263, 269],
  [263, 273],
  [263, 277],
  [263, 279],
  [263, 281],
  [263, 283],
  [263, 285],
  [263, 287],
  [265, 267],
  [265, 269],
  [265, 271],
  [265, 273]
]

def rowsAtPart47 : Array (List ℕ) := #[
  [265, 275],
  [265, 277],
  [265, 279],
  [265, 281],
  [267, 269],
  [267, 273],
  [267, 277],
  [267, 279],
  [267, 281],
  [267, 283],
  [267, 285],
  [267, 287],
  [269, 271],
  [269, 273],
  [269, 279],
  [269, 281],
  [269, 283],
  [271, 277],
  [271, 279],
  [271, 281]
]

def rowsAtPart48 : Array (List ℕ) := #[
  [271, 283],
  [271, 285],
  [271, 287],
  [273, 277],
  [273, 279],
  [273, 281],
  [273, 283],
  [273, 285],
  [273, 287],
  [289, 291],
  [289, 301],
  [289, 303],
  [289, 305],
  [289, 307],
  [289, 309],
  [289, 311],
  [289, 313],
  [289, 315],
  [289, 317],
  [289, 319]
]

def rowsAtPart49 : Array (List ℕ) := #[
  [289, 321],
  [289, 323],
  [289, 325],
  [289, 327],
  [289, 329],
  [289, 331],
  [289, 333],
  [289, 335],
  [289, 337],
  [289, 339],
  [289, 341],
  [289, 343],
  [289, 345],
  [291, 295],
  [291, 301],
  [291, 347],
  [291, 349],
  [291, 351],
  [291, 353],
  [291, 355]
]

def rowsAtPart50 : Array (List ℕ) := #[
  [291, 357],
  [291, 359],
  [295, 301],
  [295, 303],
  [295, 305],
  [295, 307],
  [295, 309],
  [295, 311],
  [295, 313],
  [295, 315],
  [295, 317],
  [295, 319],
  [295, 321],
  [295, 323],
  [295, 325],
  [295, 327],
  [295, 329],
  [295, 331],
  [295, 333],
  [295, 335]
]

def rowsAtPart51 : Array (List ℕ) := #[
  [295, 337],
  [295, 339],
  [295, 341],
  [295, 343],
  [295, 345],
  [301, 303],
  [301, 305],
  [301, 307],
  [301, 309],
  [301, 311],
  [301, 313],
  [301, 315],
  [301, 317],
  [301, 319],
  [301, 321],
  [301, 323],
  [301, 325],
  [301, 327],
  [301, 329],
  [301, 331]
]

def rowsAtPart52 : Array (List ℕ) := #[
  [301, 333],
  [301, 335],
  [301, 337],
  [301, 339],
  [301, 343],
  [301, 345],
  [301, 347],
  [301, 349],
  [301, 351],
  [301, 353],
  [301, 355],
  [301, 357],
  [301, 359],
  [303, 305],
  [303, 309],
  [303, 311],
  [303, 313],
  [303, 315],
  [303, 317],
  [303, 343]
]

def rowsAtPart53 : Array (List ℕ) := #[
  [303, 347],
  [303, 349],
  [303, 351],
  [303, 353],
  [303, 355],
  [305, 307],
  [305, 333],
  [305, 335],
  [305, 337],
  [305, 339],
  [305, 343],
  [305, 345],
  [305, 347],
  [305, 349],
  [305, 351],
  [305, 353],
  [305, 355],
  [305, 357],
  [305, 359],
  [307, 309]
]

def rowsAtPart54 : Array (List ℕ) := #[
  [307, 311],
  [307, 313],
  [307, 315],
  [307, 317],
  [307, 343],
  [307, 347],
  [307, 349],
  [307, 351],
  [307, 353],
  [307, 355],
  [309, 343],
  [309, 345],
  [309, 347],
  [309, 349],
  [309, 351],
  [309, 353],
  [309, 355],
  [311, 329],
  [311, 331],
  [311, 333]
]

def rowsAtPart55 : Array (List ℕ) := #[
  [311, 335],
  [311, 337],
  [311, 339],
  [311, 347],
  [311, 349],
  [311, 351],
  [311, 353],
  [311, 355],
  [311, 357],
  [311, 359],
  [313, 347],
  [313, 349],
  [313, 351],
  [313, 353],
  [313, 355],
  [315, 329],
  [315, 331],
  [315, 333],
  [315, 335],
  [315, 337]
]

def rowsAtPart56 : Array (List ℕ) := #[
  [315, 339],
  [315, 347],
  [315, 349],
  [315, 351],
  [315, 353],
  [315, 355],
  [315, 357],
  [315, 359],
  [317, 347],
  [317, 349],
  [317, 351],
  [317, 353],
  [317, 355],
  [319, 347],
  [319, 349],
  [319, 351],
  [319, 353],
  [319, 355],
  [321, 347],
  [321, 349]
]

def rowsAtPart57 : Array (List ℕ) := #[
  [321, 351],
  [321, 353],
  [321, 355],
  [323, 347],
  [323, 349],
  [323, 351],
  [323, 353],
  [323, 355],
  [325, 347],
  [325, 349],
  [325, 351],
  [325, 353],
  [325, 355],
  [327, 347],
  [327, 349],
  [327, 351],
  [327, 353],
  [327, 355],
  [329, 343],
  [329, 345]
]

def rowsAtPart58 : Array (List ℕ) := #[
  [329, 347],
  [329, 349],
  [329, 351],
  [329, 353],
  [329, 355],
  [331, 343],
  [331, 345],
  [331, 347],
  [331, 349],
  [331, 351],
  [331, 353],
  [331, 355],
  [333, 343],
  [333, 345],
  [333, 347],
  [333, 349],
  [333, 351],
  [333, 353],
  [333, 355],
  [335, 343]
]

def rowsAtPart59 : Array (List ℕ) := #[
  [335, 345],
  [335, 347],
  [335, 349],
  [335, 351],
  [335, 353],
  [335, 355],
  [337, 343],
  [337, 345],
  [337, 347],
  [337, 349],
  [337, 351],
  [337, 353],
  [337, 355],
  [339, 343],
  [339, 345],
  [339, 347],
  [339, 349],
  [339, 351],
  [339, 353],
  [339, 355]
]

def rowsAtPart60 : Array (List ℕ) := #[
  [341, 347],
  [341, 349],
  [341, 351],
  [341, 353],
  [341, 355],
  [343, 347],
  [343, 349],
  [343, 351],
  [343, 353],
  [343, 355],
  [343, 357],
  [343, 359],
  [345, 347],
  [345, 349],
  [345, 351],
  [345, 353],
  [345, 355],
  [345, 357],
  [345, 359],
  [365, 369]
]

def rowsAtPart61 : Array (List ℕ) := #[
  [365, 413],
  [365, 419],
  [365, 421],
  [365, 423],
  [365, 425],
  [365, 427],
  [365, 429],
  [365, 431],
  [369, 375],
  [369, 377],
  [369, 379],
  [369, 381],
  [369, 383],
  [369, 385],
  [369, 387],
  [369, 389],
  [369, 391],
  [369, 393],
  [369, 395],
  [369, 397]
]

def rowsAtPart62 : Array (List ℕ) := #[
  [369, 399],
  [369, 401],
  [369, 403],
  [369, 405],
  [369, 407],
  [369, 409],
  [369, 411],
  [369, 415],
  [369, 417],
  [375, 377],
  [375, 379],
  [375, 381],
  [375, 383],
  [375, 385],
  [375, 387],
  [375, 389],
  [375, 391],
  [375, 393],
  [375, 395],
  [375, 397]
]

def rowsAtPart63 : Array (List ℕ) := #[
  [375, 399],
  [375, 401],
  [375, 403],
  [375, 405],
  [375, 407],
  [375, 409],
  [375, 411],
  [375, 413],
  [375, 415],
  [375, 417],
  [375, 419],
  [375, 421],
  [375, 423],
  [375, 425],
  [375, 427],
  [375, 429],
  [375, 431],
  [377, 391],
  [377, 413],
  [377, 419]
]

def rowsAtPart64 : Array (List ℕ) := #[
  [377, 421],
  [377, 423],
  [377, 425],
  [377, 427],
  [377, 429],
  [377, 431],
  [379, 383],
  [379, 385],
  [379, 387],
  [379, 389],
  [379, 391],
  [379, 413],
  [379, 419],
  [379, 425],
  [379, 427],
  [379, 429],
  [381, 391],
  [381, 413],
  [381, 419],
  [381, 421]
]

def rowsAtPart65 : Array (List ℕ) := #[
  [381, 423],
  [381, 425],
  [381, 427],
  [381, 429],
  [381, 431],
  [383, 391],
  [383, 393],
  [383, 395],
  [383, 397],
  [383, 399],
  [383, 401],
  [383, 403],
  [383, 405],
  [383, 407],
  [383, 409],
  [383, 411],
  [383, 413],
  [383, 417],
  [383, 419],
  [383, 421]
]

def rowsAtPart66 : Array (List ℕ) := #[
  [383, 423],
  [383, 425],
  [383, 427],
  [383, 429],
  [383, 431],
  [385, 391],
  [385, 393],
  [385, 395],
  [385, 397],
  [385, 399],
  [385, 401],
  [385, 403],
  [385, 405],
  [385, 407],
  [385, 409],
  [385, 411],
  [385, 413],
  [385, 417],
  [385, 419],
  [385, 421]
]

def rowsAtPart67 : Array (List ℕ) := #[
  [385, 423],
  [385, 425],
  [385, 427],
  [385, 429],
  [385, 431],
  [387, 391],
  [387, 393],
  [387, 395],
  [387, 397],
  [387, 399],
  [387, 401],
  [387, 403],
  [387, 405],
  [387, 407],
  [387, 409],
  [387, 411],
  [387, 413],
  [387, 417],
  [387, 421],
  [387, 423]
]

def rowsAtPart68 : Array (List ℕ) := #[
  [387, 425],
  [387, 427],
  [387, 429],
  [389, 393],
  [389, 395],
  [389, 397],
  [389, 399],
  [389, 401],
  [389, 403],
  [389, 405],
  [389, 407],
  [389, 409],
  [389, 411],
  [389, 413],
  [389, 417],
  [389, 421],
  [389, 423],
  [389, 425],
  [389, 427],
  [389, 429]
]

def rowsAtPart69 : Array (List ℕ) := #[
  [391, 395],
  [391, 397],
  [391, 399],
  [391, 401],
  [391, 403],
  [391, 405],
  [391, 407],
  [391, 409],
  [391, 411],
  [391, 413],
  [391, 415],
  [391, 417],
  [393, 413],
  [395, 413],
  [397, 413],
  [399, 413],
  [401, 413],
  [403, 413],
  [405, 413],
  [407, 413]
]

def rowsAtPart70 : Array (List ℕ) := #[
  [409, 413],
  [411, 413],
  [413, 415],
  [413, 417],
  [415, 421],
  [415, 423],
  [415, 425],
  [415, 427],
  [415, 429],
  [417, 427],
  [417, 429],
  [425, 429],
  [433, 435],
  [433, 449],
  [433, 451],
  [433, 453],
  [433, 455],
  [433, 457],
  [433, 459],
  [433, 461]
]

def rowsAtPart71 : Array (List ℕ) := #[
  [433, 463],
  [433, 465],
  [433, 467],
  [433, 469],
  [433, 471],
  [433, 473],
  [433, 475],
  [433, 477],
  [433, 479],
  [433, 481],
  [433, 483],
  [433, 485],
  [433, 487],
  [433, 489],
  [433, 491],
  [433, 493],
  [433, 503],
  [435, 439],
  [435, 443],
  [435, 459]
]

def rowsAtPart72 : Array (List ℕ) := #[
  [435, 461],
  [435, 465],
  [435, 491],
  [435, 493],
  [435, 495],
  [435, 497],
  [435, 499],
  [435, 501],
  [439, 449],
  [439, 451],
  [439, 453],
  [439, 455],
  [439, 457],
  [439, 459],
  [439, 461],
  [439, 463],
  [439, 465],
  [439, 467],
  [439, 469],
  [439, 471]
]

def rowsAtPart73 : Array (List ℕ) := #[
  [439, 473],
  [439, 475],
  [439, 477],
  [439, 479],
  [439, 481],
  [439, 483],
  [439, 485],
  [439, 487],
  [439, 489],
  [439, 491],
  [439, 493],
  [443, 449],
  [443, 451],
  [443, 453],
  [443, 455],
  [443, 457],
  [443, 459],
  [443, 461],
  [443, 463],
  [443, 465]
]

def rowsAtPart74 : Array (List ℕ) := #[
  [443, 467],
  [443, 469],
  [443, 471],
  [443, 473],
  [443, 475],
  [443, 477],
  [443, 479],
  [443, 481],
  [443, 483],
  [443, 485],
  [443, 487],
  [443, 489],
  [443, 491],
  [443, 493],
  [449, 451],
  [449, 453],
  [449, 455],
  [449, 457],
  [449, 459],
  [449, 461]
]

def rowsAtPart75 : Array (List ℕ) := #[
  [449, 463],
  [449, 465],
  [449, 467],
  [449, 469],
  [449, 471],
  [449, 473],
  [449, 475],
  [449, 477],
  [449, 479],
  [449, 481],
  [449, 483],
  [449, 485],
  [449, 487],
  [449, 489],
  [449, 491],
  [449, 493],
  [449, 495],
  [449, 497],
  [449, 499],
  [449, 501]
]

def rowsAtPart76 : Array (List ℕ) := #[
  [449, 503],
  [451, 491],
  [451, 493],
  [451, 495],
  [451, 497],
  [451, 499],
  [451, 501],
  [453, 459],
  [453, 461],
  [453, 465],
  [453, 487],
  [453, 491],
  [453, 493],
  [453, 495],
  [453, 497],
  [453, 499],
  [453, 501],
  [453, 503],
  [455, 487],
  [455, 491]
]

def rowsAtPart77 : Array (List ℕ) := #[
  [455, 493],
  [455, 495],
  [455, 497],
  [455, 499],
  [455, 501],
  [455, 503],
  [457, 487],
  [457, 491],
  [457, 493],
  [457, 495],
  [457, 497],
  [457, 499],
  [457, 501],
  [457, 503],
  [459, 491],
  [459, 493],
  [459, 495],
  [459, 497],
  [459, 499],
  [459, 501]
]

def rowsAtPart78 : Array (List ℕ) := #[
  [461, 491],
  [461, 493],
  [461, 495],
  [461, 497],
  [461, 499],
  [461, 501],
  [463, 491],
  [463, 493],
  [463, 495],
  [463, 497],
  [463, 499],
  [463, 501],
  [465, 491],
  [465, 493],
  [465, 495],
  [465, 497],
  [465, 499],
  [465, 501],
  [467, 491],
  [467, 493]
]

def rowsAtPart79 : Array (List ℕ) := #[
  [467, 495],
  [467, 497],
  [467, 499],
  [467, 501],
  [469, 491],
  [469, 493],
  [469, 495],
  [469, 497],
  [469, 499],
  [469, 501],
  [471, 491],
  [471, 493],
  [471, 495],
  [471, 497],
  [471, 499],
  [471, 501],
  [473, 491],
  [473, 493],
  [473, 495],
  [473, 497]
]

def rowsAtPart80 : Array (List ℕ) := #[
  [473, 499],
  [473, 501],
  [475, 491],
  [475, 493],
  [475, 495],
  [475, 497],
  [475, 499],
  [475, 501],
  [477, 491],
  [477, 493],
  [477, 495],
  [477, 497],
  [477, 499],
  [477, 501],
  [479, 491],
  [479, 493],
  [479, 495],
  [479, 497],
  [479, 499],
  [479, 501]
]

def rowsAtPart81 : Array (List ℕ) := #[
  [481, 491],
  [481, 493],
  [481, 495],
  [481, 497],
  [481, 499],
  [481, 501],
  [483, 491],
  [483, 493],
  [483, 495],
  [483, 497],
  [483, 499],
  [483, 501],
  [485, 491],
  [485, 493],
  [485, 495],
  [485, 497],
  [485, 499],
  [485, 501],
  [487, 495],
  [487, 497]
]

def rowsAtPart82 : Array (List ℕ) := #[
  [487, 501],
  [489, 491],
  [489, 493],
  [489, 495],
  [489, 497],
  [489, 499],
  [489, 501],
  [491, 495],
  [491, 497],
  [491, 501],
  [493, 495],
  [493, 497],
  [493, 501],
  [509, 513],
  [509, 517],
  [509, 555],
  [509, 557],
  [509, 571],
  [509, 573],
  [509, 575]
]

def rowsAtPart83 : Array (List ℕ) := #[
  [513, 523],
  [513, 525],
  [513, 527],
  [513, 529],
  [513, 531],
  [513, 533],
  [513, 535],
  [513, 537],
  [513, 539],
  [513, 541],
  [513, 543],
  [513, 545],
  [513, 547],
  [513, 549],
  [513, 551],
  [513, 553],
  [513, 555],
  [513, 559],
  [513, 561],
  [517, 523]
]

def rowsAtPart84 : Array (List ℕ) := #[
  [517, 525],
  [517, 527],
  [517, 529],
  [517, 531],
  [517, 533],
  [517, 535],
  [517, 537],
  [517, 539],
  [517, 541],
  [517, 543],
  [517, 545],
  [517, 547],
  [517, 549],
  [517, 551],
  [517, 553],
  [517, 555],
  [517, 559],
  [517, 561],
  [517, 573],
  [523, 525]
]

def rowsAtPart85 : Array (List ℕ) := #[
  [523, 527],
  [523, 529],
  [523, 531],
  [523, 533],
  [523, 535],
  [523, 537],
  [523, 539],
  [523, 541],
  [523, 543],
  [523, 545],
  [523, 547],
  [523, 549],
  [523, 551],
  [523, 553],
  [523, 555],
  [523, 557],
  [523, 559],
  [523, 561],
  [523, 563],
  [523, 565]
]

def rowsAtPart86 : Array (List ℕ) := #[
  [523, 567],
  [523, 569],
  [523, 571],
  [523, 573],
  [523, 575],
  [525, 555],
  [525, 557],
  [525, 571],
  [525, 573],
  [525, 575],
  [527, 535],
  [527, 537],
  [527, 539],
  [527, 541],
  [527, 543],
  [527, 545],
  [527, 547],
  [527, 549],
  [527, 551],
  [527, 553]
]

def rowsAtPart87 : Array (List ℕ) := #[
  [527, 555],
  [527, 557],
  [527, 565],
  [527, 567],
  [527, 569],
  [527, 571],
  [527, 573],
  [527, 575],
  [529, 535],
  [529, 537],
  [529, 539],
  [529, 541],
  [529, 543],
  [529, 545],
  [529, 547],
  [529, 549],
  [529, 551],
  [529, 553],
  [529, 555],
  [529, 557]
]

def rowsAtPart88 : Array (List ℕ) := #[
  [529, 565],
  [529, 567],
  [529, 569],
  [529, 571],
  [529, 573],
  [529, 575],
  [531, 535],
  [531, 537],
  [531, 539],
  [531, 541],
  [531, 543],
  [531, 545],
  [531, 547],
  [531, 549],
  [531, 551],
  [531, 553],
  [531, 555],
  [531, 557],
  [531, 565],
  [531, 567]
]

def rowsAtPart89 : Array (List ℕ) := #[
  [531, 569],
  [531, 571],
  [531, 573],
  [531, 575],
  [533, 557],
  [533, 571],
  [533, 573],
  [533, 575],
  [535, 557],
  [535, 573],
  [535, 575],
  [537, 557],
  [537, 573],
  [537, 575],
  [539, 557],
  [539, 573],
  [539, 575],
  [541, 557],
  [541, 573],
  [541, 575]
]

def rowsAtPart90 : Array (List ℕ) := #[
  [543, 557],
  [543, 573],
  [543, 575],
  [545, 557],
  [545, 573],
  [545, 575],
  [547, 557],
  [547, 573],
  [547, 575],
  [549, 557],
  [549, 573],
  [549, 575],
  [551, 557],
  [551, 573],
  [551, 575],
  [553, 557],
  [553, 573],
  [553, 575],
  [555, 557],
  [555, 559]
]

def rowsAtPart91 : Array (List ℕ) := #[
  [555, 561],
  [555, 573],
  [555, 575],
  [557, 559],
  [557, 561],
  [559, 571],
  [559, 573],
  [559, 575],
  [561, 571],
  [561, 573],
  [561, 575],
  [577, 579],
  [577, 597],
  [577, 599],
  [577, 601],
  [577, 603],
  [577, 605],
  [577, 607],
  [577, 609],
  [577, 611]
]

def rowsAtPart92 : Array (List ℕ) := #[
  [577, 613],
  [577, 615],
  [577, 617],
  [577, 619],
  [577, 621],
  [577, 623],
  [577, 625],
  [577, 627],
  [577, 629],
  [577, 631],
  [577, 633],
  [577, 645],
  [577, 647],
  [579, 583],
  [579, 587],
  [579, 591],
  [583, 597],
  [583, 599],
  [583, 601],
  [583, 603]
]

def rowsAtPart93 : Array (List ℕ) := #[
  [583, 605],
  [583, 607],
  [583, 609],
  [583, 611],
  [583, 613],
  [583, 615],
  [583, 617],
  [583, 619],
  [583, 621],
  [583, 623],
  [583, 625],
  [583, 627],
  [583, 629],
  [583, 631],
  [583, 633],
  [583, 645],
  [583, 647],
  [587, 597],
  [587, 599],
  [587, 601]
]

def rowsAtPart94 : Array (List ℕ) := #[
  [587, 603],
  [587, 605],
  [587, 607],
  [587, 609],
  [587, 611],
  [587, 613],
  [587, 615],
  [587, 617],
  [587, 619],
  [587, 621],
  [587, 623],
  [587, 625],
  [587, 627],
  [587, 629],
  [587, 631],
  [587, 633],
  [587, 645],
  [587, 647],
  [591, 597],
  [591, 599]
]

def rowsAtPart95 : Array (List ℕ) := #[
  [591, 601],
  [591, 603],
  [591, 605],
  [591, 607],
  [591, 609],
  [591, 611],
  [591, 613],
  [591, 615],
  [591, 617],
  [591, 619],
  [591, 621],
  [591, 623],
  [591, 625],
  [591, 627],
  [591, 629],
  [591, 631],
  [591, 633],
  [591, 645],
  [591, 647],
  [597, 599]
]

def rowsAtPart96 : Array (List ℕ) := #[
  [597, 601],
  [597, 603],
  [597, 605],
  [597, 607],
  [597, 609],
  [597, 611],
  [597, 613],
  [597, 615],
  [597, 617],
  [597, 619],
  [597, 621],
  [597, 623],
  [597, 625],
  [597, 627],
  [597, 631],
  [597, 633],
  [597, 635],
  [597, 637],
  [597, 639],
  [597, 641]
]

def rowsAtPart97 : Array (List ℕ) := #[
  [597, 643],
  [597, 645],
  [597, 647],
  [599, 605],
  [599, 607],
  [599, 609],
  [599, 611],
  [599, 613],
  [599, 615],
  [599, 617],
  [599, 619],
  [599, 621],
  [599, 623],
  [599, 625],
  [599, 627],
  [599, 631],
  [599, 633],
  [599, 635],
  [599, 637],
  [599, 639]
]

def rowsAtPart98 : Array (List ℕ) := #[
  [599, 641],
  [599, 643],
  [601, 605],
  [601, 607],
  [601, 609],
  [601, 611],
  [601, 613],
  [601, 615],
  [601, 617],
  [601, 619],
  [601, 621],
  [601, 623],
  [601, 625],
  [601, 627],
  [601, 631],
  [601, 633],
  [601, 635],
  [601, 637],
  [601, 639],
  [601, 641]
]

def rowsAtPart99 : Array (List ℕ) := #[
  [601, 643],
  [653, 657],
  [653, 661],
  [653, 665],
  [653, 675],
  [653, 701],
  [657, 671],
  [657, 673],
  [657, 675],
  [657, 677],
  [657, 679],
  [657, 681],
  [657, 683],
  [657, 685],
  [657, 687],
  [657, 689],
  [657, 691],
  [657, 693],
  [657, 695],
  [657, 697]
]

def rowsAtPart100 : Array (List ℕ) := #[
  [657, 699],
  [657, 703],
  [657, 705],
  [657, 717],
  [657, 719],
  [661, 671],
  [661, 673],
  [661, 675],
  [661, 677],
  [661, 679],
  [661, 681],
  [661, 683],
  [661, 685],
  [661, 687],
  [661, 689],
  [661, 691],
  [661, 693],
  [661, 695],
  [661, 697],
  [661, 699]
]

def rowsAtPart101 : Array (List ℕ) := #[
  [661, 703],
  [661, 705],
  [661, 717],
  [661, 719],
  [665, 671],
  [665, 673],
  [665, 675],
  [665, 677],
  [665, 679],
  [665, 681],
  [665, 683],
  [665, 685],
  [665, 687],
  [665, 689],
  [665, 691],
  [665, 693],
  [665, 695],
  [665, 697],
  [665, 699],
  [665, 703]
]

def rowsAtPart102 : Array (List ℕ) := #[
  [665, 705],
  [665, 717],
  [665, 719],
  [671, 673],
  [671, 675],
  [671, 679],
  [671, 681],
  [671, 683],
  [671, 685],
  [671, 687],
  [671, 689],
  [671, 691],
  [671, 693],
  [671, 695],
  [671, 697],
  [671, 699],
  [671, 701],
  [671, 703],
  [671, 705],
  [671, 707]
]

def rowsAtPart103 : Array (List ℕ) := #[
  [671, 709],
  [671, 711],
  [671, 713],
  [673, 701],
  [673, 703],
  [673, 709],
  [673, 711],
  [673, 713],
  [673, 715],
  [673, 717],
  [673, 719],
  [675, 701],
  [675, 705],
  [675, 709],
  [675, 711],
  [675, 713],
  [675, 715],
  [675, 717],
  [675, 719],
  [677, 701]
]

def rowsAtPart104 : Array (List ℕ) := #[
  [679, 701],
  [681, 701],
  [683, 701],
  [685, 701],
  [687, 701],
  [689, 701],
  [691, 701],
  [693, 701],
  [695, 701],
  [697, 701],
  [699, 701],
  [701, 703],
  [701, 705],
  [701, 717],
  [701, 719],
  [703, 709],
  [703, 711],
  [703, 713],
  [703, 715],
  [703, 717]
]

def rowsAtPart105 : Array (List ℕ) := #[
  [703, 719],
  [705, 709],
  [705, 711],
  [705, 713],
  [705, 715],
  [705, 717],
  [705, 719],
  [721, 723],
  [721, 745],
  [721, 747],
  [721, 749],
  [721, 751],
  [721, 753],
  [721, 755],
  [721, 757],
  [721, 759],
  [721, 761],
  [721, 763],
  [721, 765],
  [721, 767]
]

def rowsAtPart106 : Array (List ℕ) := #[
  [721, 769],
  [721, 771],
  [721, 775],
  [721, 777],
  [723, 727],
  [723, 731],
  [723, 735],
  [723, 739],
  [723, 747],
  [723, 749],
  [723, 751],
  [723, 753],
  [723, 755],
  [723, 757],
  [723, 759],
  [723, 761],
  [723, 763],
  [723, 765],
  [723, 767],
  [723, 769]
]

def rowsAtPart107 : Array (List ℕ) := #[
  [723, 771],
  [723, 779],
  [723, 781],
  [723, 783],
  [723, 785],
  [723, 787],
  [723, 789],
  [723, 791],
  [727, 745],
  [727, 747],
  [727, 749],
  [727, 751],
  [727, 753],
  [727, 755],
  [727, 757],
  [727, 759],
  [727, 761],
  [727, 763],
  [727, 765],
  [727, 767]
]

def rowsAtPart108 : Array (List ℕ) := #[
  [727, 769],
  [727, 771],
  [727, 775],
  [727, 777],
  [731, 745],
  [731, 747],
  [731, 751],
  [731, 753],
  [731, 755],
  [731, 757],
  [731, 759],
  [731, 761],
  [731, 763],
  [731, 765],
  [731, 767],
  [731, 769],
  [731, 771],
  [731, 775],
  [731, 777],
  [735, 745]
]

def rowsAtPart109 : Array (List ℕ) := #[
  [735, 747],
  [735, 751],
  [735, 753],
  [735, 755],
  [735, 757],
  [735, 759],
  [735, 761],
  [735, 763],
  [735, 765],
  [735, 767],
  [735, 769],
  [735, 771],
  [735, 775],
  [735, 777],
  [739, 745],
  [739, 747],
  [739, 751],
  [739, 753],
  [739, 755],
  [739, 757]
]

def rowsAtPart110 : Array (List ℕ) := #[
  [739, 759],
  [739, 761],
  [739, 763],
  [739, 765],
  [739, 767],
  [739, 769],
  [739, 771],
  [739, 775],
  [739, 777],
  [745, 747],
  [745, 749],
  [745, 751],
  [745, 753],
  [745, 755],
  [745, 757],
  [745, 759],
  [745, 761],
  [745, 763],
  [745, 765],
  [745, 767]
]

def rowsAtPart111 : Array (List ℕ) := #[
  [745, 769],
  [745, 771],
  [745, 775],
  [745, 777],
  [745, 779],
  [745, 781],
  [745, 783],
  [745, 785],
  [745, 787],
  [745, 789],
  [745, 791],
  [747, 749],
  [747, 751],
  [747, 753],
  [747, 755],
  [747, 757],
  [747, 759],
  [747, 761],
  [747, 763],
  [747, 765]
]

def rowsAtPart112 : Array (List ℕ) := #[
  [747, 767],
  [747, 769],
  [747, 771],
  [747, 775],
  [747, 777],
  [747, 779],
  [747, 781],
  [747, 783],
  [747, 785],
  [747, 787],
  [747, 789],
  [747, 791],
  [749, 763],
  [749, 775],
  [749, 777],
  [749, 779],
  [749, 781],
  [749, 787],
  [749, 789],
  [749, 791]
]

def rowsAtPart113 : Array (List ℕ) := #[
  [751, 787],
  [751, 789],
  [751, 791],
  [753, 787],
  [753, 789],
  [753, 791],
  [755, 787],
  [755, 789],
  [755, 791],
  [757, 787],
  [757, 789],
  [757, 791],
  [759, 787],
  [759, 789],
  [759, 791],
  [761, 787],
  [761, 789],
  [761, 791],
  [763, 787],
  [763, 789]
]

def rowsAtPart114 : Array (List ℕ) := #[
  [763, 791],
  [765, 787],
  [765, 789],
  [765, 791],
  [767, 787],
  [767, 789],
  [767, 791],
  [769, 787],
  [769, 789],
  [769, 791],
  [771, 787],
  [771, 789],
  [771, 791],
  [773, 789],
  [773, 791],
  [775, 779],
  [775, 781],
  [775, 787],
  [775, 789],
  [775, 791]
]

def rowsAtPart115 : Array (List ℕ) := #[
  [777, 787],
  [777, 789],
  [777, 791],
  [793, 797],
  [793, 847],
  [793, 851],
  [797, 799],
  [797, 801],
  [797, 803],
  [797, 805],
  [797, 807],
  [797, 809],
  [797, 811],
  [797, 813],
  [797, 819],
  [797, 823],
  [797, 825],
  [797, 827],
  [797, 829],
  [797, 831]
]

def rowsAtPart116 : Array (List ℕ) := #[
  [797, 833],
  [797, 835],
  [797, 837],
  [797, 839],
  [797, 841],
  [797, 843],
  [797, 845],
  [797, 863],
  [799, 847],
  [799, 851],
  [801, 819],
  [801, 821],
  [801, 823],
  [801, 825],
  [801, 827],
  [801, 829],
  [801, 831],
  [801, 833],
  [801, 835],
  [801, 837]
]

def rowsAtPart117 : Array (List ℕ) := #[
  [801, 839],
  [801, 841],
  [801, 843],
  [801, 847],
  [801, 849],
  [801, 851],
  [801, 861],
  [803, 847],
  [803, 851],
  [805, 819],
  [805, 821],
  [805, 823],
  [805, 825],
  [805, 827],
  [805, 829],
  [805, 831],
  [805, 833],
  [805, 835],
  [805, 837],
  [805, 839]
]

def rowsAtPart118 : Array (List ℕ) := #[
  [805, 841],
  [805, 843],
  [805, 847],
  [805, 849],
  [805, 851],
  [805, 861],
  [807, 847],
  [807, 851],
  [809, 819],
  [809, 821],
  [809, 823],
  [809, 825],
  [809, 827],
  [809, 829],
  [809, 831],
  [809, 833],
  [809, 835],
  [809, 837],
  [809, 839],
  [809, 841]
]

def rowsAtPart119 : Array (List ℕ) := #[
  [809, 843],
  [809, 847],
  [809, 849],
  [809, 851],
  [809, 861],
  [811, 847],
  [811, 851],
  [813, 819],
  [813, 821],
  [813, 823],
  [813, 825],
  [813, 827],
  [813, 829],
  [813, 831],
  [813, 833],
  [813, 835],
  [813, 837],
  [813, 839],
  [813, 841],
  [813, 843]
]

def rowsAtPart120 : Array (List ℕ) := #[
  [813, 847],
  [813, 849],
  [813, 861],
  [819, 845],
  [819, 847],
  [819, 849],
  [819, 851],
  [819, 853],
  [819, 861],
  [819, 863],
  [821, 845],
  [821, 847],
  [821, 863],
  [823, 845],
  [823, 847],
  [823, 851],
  [823, 863],
  [825, 845],
  [825, 847],
  [825, 851]
]

def rowsAtPart121 : Array (List ℕ) := #[
  [825, 863],
  [827, 845],
  [827, 847],
  [827, 851],
  [827, 863],
  [829, 845],
  [829, 847],
  [829, 851],
  [829, 863],
  [831, 845],
  [831, 847],
  [831, 851],
  [831, 863],
  [833, 845],
  [833, 851],
  [833, 863],
  [835, 845],
  [835, 851],
  [835, 863],
  [837, 845]
]

def rowsAtPart122 : Array (List ℕ) := #[
  [837, 851],
  [837, 863],
  [839, 845],
  [839, 847],
  [839, 851],
  [839, 863],
  [841, 845],
  [841, 847],
  [841, 851],
  [841, 863],
  [843, 845],
  [843, 847],
  [843, 851],
  [843, 863],
  [845, 847],
  [845, 849],
  [845, 861],
  [847, 863],
  [849, 863],
  [861, 863]
]

def rowsAtPart123 : Array (List ℕ) := #[
  [1801, 1857],
  [1807, 1857],
  [1809, 1857],
  [1811, 1857],
  [1813, 1857],
  [1815, 1857],
  [1817, 1857],
  [1817, 1863],
  [1819, 1857],
  [1819, 1863],
  [1821, 1855],
  [1821, 1857],
  [1821, 1859],
  [1821, 1861],
  [1821, 1863],
  [1821, 1865],
  [1823, 1855],
  [1823, 1857],
  [1823, 1859],
  [1823, 1861]
]

def rowsAtPart124 : Array (List ℕ) := #[
  [1823, 1863],
  [1823, 1865],
  [1825, 1855],
  [1825, 1857],
  [1825, 1859],
  [1825, 1861],
  [1825, 1863],
  [1825, 1865],
  [1827, 1855],
  [1827, 1857],
  [1827, 1859],
  [1827, 1861],
  [1827, 1863],
  [1827, 1865],
  [1829, 1863],
  [1831, 1863],
  [1833, 1863],
  [1835, 1863],
  [1837, 1863],
  [1839, 1863]
]

def rowsAtPart125 : Array (List ℕ) := #[
  [1841, 1863],
  [1843, 1863],
  [1853, 1855],
  [1853, 1857],
  [1853, 1859],
  [1853, 1861],
  [1853, 1863],
  [1853, 1865],
  [1855, 1857],
  [1855, 1859],
  [1855, 1861],
  [1855, 1863],
  [1855, 1865],
  [1855, 1867],
  [1855, 1869],
  [1855, 1871],
  [1857, 1859],
  [1857, 1861],
  [1857, 1863],
  [1857, 1865]
]

def rowsAtPart126 : Array (List ℕ) := #[
  [1857, 1867],
  [1857, 1869],
  [1857, 1871],
  [1859, 1867],
  [1859, 1869],
  [1859, 1871],
  [1861, 1867],
  [1861, 1869],
  [1861, 1871],
  [1863, 1867],
  [1863, 1869],
  [1863, 1871],
  [1865, 1867],
  [1865, 1869],
  [1865, 1871],
  [1879, 1881],
  [1879, 1883],
  [1879, 1885],
  [1879, 1887],
  [1879, 1889]
]

def rowsAtPart127 : Array (List ℕ) := #[
  [1879, 1891],
  [1879, 1893],
  [1879, 1895],
  [1879, 1897],
  [1879, 1899],
  [1879, 1901],
  [1879, 1903],
  [1879, 1905],
  [1879, 1907],
  [1879, 1909],
  [1879, 1911],
  [1879, 1913],
  [1879, 1915],
  [1879, 1917],
  [1879, 1919],
  [1879, 1921],
  [1879, 1923],
  [1879, 1927],
  [1879, 1929],
  [1879, 1931]
]

def rowsAtPart128 : Array (List ℕ) := #[
  [1879, 1933],
  [1879, 1935],
  [1879, 1937],
  [1879, 1939],
  [1881, 1883],
  [1881, 1885],
  [1881, 1887],
  [1881, 1889],
  [1881, 1891],
  [1881, 1893],
  [1881, 1895],
  [1881, 1897],
  [1881, 1899],
  [1881, 1901],
  [1881, 1903],
  [1881, 1905],
  [1881, 1907],
  [1881, 1909],
  [1881, 1911],
  [1881, 1913]
]

def rowsAtPart129 : Array (List ℕ) := #[
  [1881, 1915],
  [1881, 1917],
  [1881, 1919],
  [1881, 1921],
  [1881, 1923],
  [1881, 1927],
  [1881, 1929],
  [1881, 1931],
  [1881, 1933],
  [1881, 1935],
  [1881, 1937],
  [1881, 1939],
  [1881, 1941],
  [1881, 1943],
  [1883, 1889],
  [1883, 1891],
  [1883, 1911],
  [1883, 1913],
  [1883, 1915],
  [1883, 1917]
]

def rowsAtPart130 : Array (List ℕ) := #[
  [1883, 1919],
  [1883, 1921],
  [1883, 1923],
  [1883, 1931],
  [1883, 1933],
  [1883, 1935],
  [1883, 1937],
  [1883, 1939],
  [1885, 1913],
  [1885, 1915],
  [1885, 1917],
  [1885, 1919],
  [1885, 1921],
  [1885, 1923],
  [1885, 1927],
  [1885, 1935],
  [1885, 1937],
  [1885, 1939],
  [1887, 1889],
  [1887, 1891]
]

def rowsAtPart131 : Array (List ℕ) := #[
  [1887, 1935],
  [1887, 1937],
  [1887, 1939],
  [1889, 1891],
  [1889, 1893],
  [1889, 1895],
  [1889, 1897],
  [1889, 1899],
  [1889, 1901],
  [1889, 1913],
  [1889, 1923],
  [1889, 1929],
  [1889, 1931],
  [1889, 1935],
  [1889, 1937],
  [1889, 1939],
  [1891, 1893],
  [1891, 1895],
  [1891, 1897],
  [1891, 1899]
]

def rowsAtPart132 : Array (List ℕ) := #[
  [1891, 1901],
  [1891, 1905],
  [1891, 1907],
  [1891, 1911],
  [1891, 1915],
  [1891, 1929],
  [1891, 1935],
  [1891, 1937],
  [1891, 1939],
  [1893, 1923],
  [1893, 1935],
  [1893, 1937],
  [1893, 1939],
  [1895, 1935],
  [1895, 1937],
  [1895, 1939],
  [1897, 1935],
  [1897, 1937],
  [1897, 1939],
  [1899, 1935]
]

def rowsAtPart133 : Array (List ℕ) := #[
  [1899, 1937],
  [1899, 1939],
  [1901, 1935],
  [1901, 1937],
  [1901, 1939],
  [1903, 1927],
  [1903, 1935],
  [1903, 1937],
  [1903, 1939],
  [1905, 1935],
  [1905, 1937],
  [1905, 1939],
  [1907, 1911],
  [1907, 1915],
  [1907, 1919],
  [1907, 1923],
  [1907, 1933],
  [1907, 1935],
  [1907, 1937],
  [1907, 1939]
]

def rowsAtPart134 : Array (List ℕ) := #[
  [1909, 1913],
  [1909, 1915],
  [1909, 1917],
  [1909, 1919],
  [1909, 1921],
  [1909, 1923],
  [1909, 1927],
  [1909, 1935],
  [1909, 1937],
  [1909, 1939],
  [1911, 1915],
  [1911, 1917],
  [1911, 1919],
  [1911, 1921],
  [1911, 1923],
  [1911, 1927],
  [1911, 1929],
  [1911, 1935],
  [1911, 1937],
  [1911, 1939]
]

def rowsAtPart135 : Array (List ℕ) := #[
  [1913, 1915],
  [1913, 1917],
  [1913, 1919],
  [1913, 1921],
  [1913, 1923],
  [1913, 1927],
  [1913, 1929],
  [1913, 1931],
  [1913, 1933],
  [1913, 1935],
  [1913, 1937],
  [1913, 1939],
  [1915, 1919],
  [1915, 1921],
  [1915, 1923],
  [1915, 1927],
  [1915, 1931],
  [1915, 1933],
  [1915, 1935],
  [1915, 1937]
]

def rowsAtPart136 : Array (List ℕ) := #[
  [1915, 1939],
  [1917, 1921],
  [1917, 1923],
  [1917, 1931],
  [1917, 1933],
  [1917, 1935],
  [1917, 1937],
  [1917, 1939],
  [1919, 1921],
  [1919, 1923],
  [1919, 1931],
  [1919, 1933],
  [1919, 1935],
  [1919, 1937],
  [1919, 1939],
  [1921, 1931],
  [1921, 1933],
  [1921, 1935],
  [1921, 1937],
  [1921, 1939]
]

def rowsAtPart137 : Array (List ℕ) := #[
  [1923, 1927],
  [1923, 1929],
  [1923, 1931],
  [1923, 1933],
  [1923, 1935],
  [1923, 1937],
  [1923, 1939],
  [1927, 1931],
  [1927, 1933],
  [1927, 1935],
  [1927, 1937],
  [1927, 1939],
  [1929, 1935],
  [1929, 1937],
  [1929, 1939],
  [1931, 1935],
  [1931, 1937],
  [1931, 1939],
  [1947, 1951],
  [1947, 1953]
]

def rowsAtPart138 : Array (List ℕ) := #[
  [1947, 1955],
  [1947, 1957],
  [1947, 1959],
  [1947, 1961],
  [1947, 1963],
  [1947, 1965],
  [1947, 1967],
  [1947, 1969],
  [1947, 1971],
  [1947, 1973],
  [1947, 1975],
  [1947, 1977],
  [1947, 1979],
  [1947, 1981],
  [1947, 1983],
  [1947, 1985],
  [1947, 1987],
  [1947, 1989],
  [1947, 1991],
  [1947, 1993]
]

def rowsAtPart139 : Array (List ℕ) := #[
  [1947, 1995],
  [1947, 2003],
  [1951, 1967],
  [1951, 1983],
  [1951, 1985],
  [1951, 1987],
  [1951, 1989],
  [1951, 1991],
  [1951, 1993],
  [1951, 1995],
  [1951, 1997],
  [1951, 2003],
  [1951, 2005],
  [1951, 2007],
  [1951, 2009],
  [1951, 2011],
  [1951, 2013],
  [1951, 2015],
  [1953, 1983],
  [1953, 1985]
]

def rowsAtPart140 : Array (List ℕ) := #[
  [1953, 1987],
  [1953, 1989],
  [1953, 1991],
  [1953, 1993],
  [1953, 1995],
  [1953, 1997],
  [1953, 2003],
  [1953, 2005],
  [1953, 2007],
  [1953, 2009],
  [1953, 2011],
  [1953, 2013],
  [1953, 2015],
  [1955, 1967],
  [1955, 1983],
  [1955, 1985],
  [1955, 1987],
  [1955, 1989],
  [1955, 1991],
  [1955, 1993]
]

def rowsAtPart141 : Array (List ℕ) := #[
  [1955, 1995],
  [1955, 1997],
  [1955, 2003],
  [1955, 2005],
  [1955, 2007],
  [1955, 2009],
  [1955, 2011],
  [1955, 2013],
  [1955, 2015],
  [1957, 1983],
  [1957, 1985],
  [1957, 1987],
  [1957, 1989],
  [1957, 1991],
  [1957, 1993],
  [1957, 1995],
  [1957, 1997],
  [1957, 2003],
  [1957, 2005],
  [1957, 2007]
]

def rowsAtPart142 : Array (List ℕ) := #[
  [1957, 2009],
  [1957, 2011],
  [1957, 2013],
  [1957, 2015],
  [1959, 1983],
  [1959, 1985],
  [1959, 1987],
  [1959, 1989],
  [1959, 1991],
  [1959, 1993],
  [1959, 1995],
  [1959, 1997],
  [1959, 2003],
  [1959, 2005],
  [1959, 2007],
  [1959, 2009],
  [1959, 2011],
  [1959, 2013],
  [1959, 2015],
  [1961, 1983]
]

def rowsAtPart143 : Array (List ℕ) := #[
  [1961, 1985],
  [1961, 1987],
  [1961, 1989],
  [1961, 1991],
  [1961, 1993],
  [1961, 1995],
  [1961, 1997],
  [1961, 2003],
  [1961, 2005],
  [1961, 2007],
  [1961, 2009],
  [1961, 2011],
  [1961, 2013],
  [1961, 2015],
  [1963, 1983],
  [1963, 1985],
  [1963, 1987],
  [1963, 1989],
  [1963, 1991],
  [1963, 1993]
]

def rowsAtPart144 : Array (List ℕ) := #[
  [1963, 1995],
  [1963, 1997],
  [1963, 2003],
  [1963, 2005],
  [1963, 2007],
  [1963, 2009],
  [1963, 2011],
  [1963, 2013],
  [1963, 2015],
  [1965, 1985],
  [1965, 1987],
  [1965, 1989],
  [1965, 1991],
  [1965, 1993],
  [1965, 1995],
  [1965, 1997],
  [1965, 2003],
  [1965, 2005],
  [1965, 2007],
  [1965, 2009]
]

def rowsAtPart145 : Array (List ℕ) := #[
  [1965, 2011],
  [1965, 2013],
  [1965, 2015],
  [1967, 1987],
  [1967, 1989],
  [1967, 1991],
  [1967, 1993],
  [1967, 1995],
  [1967, 1997],
  [1967, 2003],
  [1967, 2005],
  [1967, 2007],
  [1967, 2009],
  [1967, 2011],
  [1967, 2013],
  [1967, 2015],
  [1969, 1987],
  [1969, 1989],
  [1969, 1991],
  [1969, 1993]
]

def rowsAtPart146 : Array (List ℕ) := #[
  [1969, 1995],
  [1969, 1997],
  [1969, 2003],
  [1969, 2005],
  [1969, 2007],
  [1969, 2009],
  [1969, 2011],
  [1969, 2013],
  [1969, 2015],
  [1971, 1983],
  [1971, 1985],
  [1971, 1987],
  [1971, 1989],
  [1971, 1991],
  [1971, 1993],
  [1971, 1997],
  [1971, 2003],
  [1971, 2005],
  [1971, 2007],
  [1971, 2009]
]

def rowsAtPart147 : Array (List ℕ) := #[
  [1971, 2011],
  [1971, 2013],
  [1971, 2015],
  [1973, 1987],
  [1973, 1989],
  [1973, 1991],
  [1973, 1993],
  [1973, 1995],
  [1973, 1997],
  [1973, 2003],
  [1973, 2005],
  [1973, 2007],
  [1973, 2009],
  [1973, 2011],
  [1973, 2013],
  [1973, 2015],
  [1975, 1997],
  [1975, 2003],
  [1975, 2005],
  [1975, 2007]
]

def rowsAtPart148 : Array (List ℕ) := #[
  [1975, 2009],
  [1975, 2011],
  [1975, 2013],
  [1975, 2015],
  [1977, 1997],
  [1977, 2003],
  [1977, 2005],
  [1977, 2007],
  [1977, 2009],
  [1977, 2011],
  [1977, 2013],
  [1977, 2015],
  [1979, 1997],
  [1979, 2003],
  [1979, 2005],
  [1979, 2007],
  [1979, 2009],
  [1979, 2011],
  [1979, 2013],
  [1979, 2015]
]

def rowsAtPart149 : Array (List ℕ) := #[
  [1981, 1987],
  [1981, 1989],
  [1981, 1991],
  [1981, 1993],
  [1981, 1997],
  [1981, 2003],
  [1981, 2005],
  [1981, 2007],
  [1981, 2009],
  [1981, 2011],
  [1981, 2013],
  [1981, 2015],
  [1983, 1997],
  [1983, 2003],
  [1983, 2005],
  [1983, 2007],
  [1983, 2009],
  [1983, 2011],
  [1983, 2013],
  [1983, 2015]
]

def rowsAtPart150 : Array (List ℕ) := #[
  [1985, 1987],
  [1985, 1989],
  [1985, 1991],
  [1985, 1993],
  [1985, 1997],
  [1985, 2003],
  [1985, 2005],
  [1985, 2007],
  [1985, 2009],
  [1985, 2011],
  [1985, 2013],
  [1985, 2015],
  [1987, 1995],
  [1987, 1997],
  [1987, 2003],
  [1987, 2005],
  [1987, 2007],
  [1987, 2009],
  [1987, 2011],
  [1987, 2013]
]

def rowsAtPart151 : Array (List ℕ) := #[
  [1987, 2015],
  [1989, 1997],
  [1989, 2003],
  [1989, 2005],
  [1989, 2007],
  [1989, 2009],
  [1989, 2011],
  [1989, 2013],
  [1989, 2015],
  [1991, 1997],
  [1991, 2003],
  [1991, 2005],
  [1991, 2007],
  [1991, 2009],
  [1991, 2011],
  [1991, 2013],
  [1991, 2015],
  [1993, 1995],
  [1993, 1997],
  [1993, 2003]
]

def rowsAtPart152 : Array (List ℕ) := #[
  [1993, 2005],
  [1993, 2007],
  [1993, 2009],
  [1993, 2011],
  [1993, 2013],
  [1993, 2015],
  [1995, 1997],
  [1995, 2003],
  [1995, 2005],
  [1995, 2007],
  [1995, 2009],
  [1995, 2011],
  [1995, 2013],
  [1995, 2015],
  [1997, 2003],
  [2003, 2005],
  [2003, 2007],
  [2003, 2009],
  [2003, 2011],
  [2003, 2013]
]

def rowsAtPart153 : Array (List ℕ) := #[
  [2003, 2015],
  [2017, 2021],
  [2017, 2041],
  [2017, 2071],
  [2017, 2081],
  [2021, 2023],
  [2021, 2025],
  [2021, 2027],
  [2021, 2035],
  [2021, 2047],
  [2021, 2049],
  [2021, 2051],
  [2021, 2053],
  [2021, 2055],
  [2021, 2057],
  [2021, 2059],
  [2021, 2063],
  [2021, 2065],
  [2021, 2067],
  [2021, 2069]
]

def rowsAtPart154 : Array (List ℕ) := #[
  [2021, 2077],
  [2021, 2079],
  [2021, 2081],
  [2021, 2083],
  [2021, 2085],
  [2021, 2087],
  [2023, 2041],
  [2023, 2071],
  [2023, 2081],
  [2025, 2041],
  [2025, 2071],
  [2027, 2041],
  [2027, 2071],
  [2027, 2081],
  [2029, 2081],
  [2031, 2081],
  [2033, 2081],
  [2035, 2041],
  [2035, 2071],
  [2035, 2081]
]

def rowsAtPart155 : Array (List ℕ) := #[
  [2037, 2081],
  [2039, 2069],
  [2039, 2079],
  [2039, 2081],
  [2041, 2047],
  [2041, 2049],
  [2041, 2051],
  [2041, 2053],
  [2041, 2055],
  [2041, 2057],
  [2041, 2059],
  [2041, 2063],
  [2041, 2065],
  [2041, 2067],
  [2041, 2069],
  [2041, 2077],
  [2041, 2079],
  [2041, 2081],
  [2041, 2083],
  [2041, 2085]
]

def rowsAtPart156 : Array (List ℕ) := #[
  [2041, 2087],
  [2047, 2071],
  [2047, 2081],
  [2049, 2071],
  [2049, 2081],
  [2051, 2071],
  [2051, 2081],
  [2053, 2071],
  [2053, 2081],
  [2055, 2071],
  [2055, 2081],
  [2057, 2071],
  [2057, 2081],
  [2059, 2071],
  [2059, 2081],
  [2061, 2081],
  [2063, 2071],
  [2063, 2081],
  [2065, 2071],
  [2065, 2081]
]

def rowsAtPart157 : Array (List ℕ) := #[
  [2067, 2071],
  [2067, 2081],
  [2069, 2071],
  [2069, 2077],
  [2069, 2079],
  [2069, 2081],
  [2069, 2085],
  [2069, 2087],
  [2071, 2077],
  [2071, 2079],
  [2071, 2081],
  [2071, 2083],
  [2071, 2085],
  [2071, 2087],
  [2077, 2079],
  [2077, 2081],
  [2077, 2083],
  [2077, 2085],
  [2079, 2085],
  [2079, 2087]
]

def rowsAtPart158 : Array (List ℕ) := #[
  [2081, 2085],
  [2081, 2087],
  [2091, 2095],
  [2091, 2097],
  [2091, 2099],
  [2091, 2101],
  [2091, 2103],
  [2091, 2105],
  [2091, 2107],
  [2091, 2109],
  [2091, 2111],
  [2091, 2113],
  [2091, 2115],
  [2091, 2117],
  [2091, 2119],
  [2091, 2121],
  [2091, 2123],
  [2091, 2125],
  [2091, 2127],
  [2091, 2129]
]

def rowsAtPart159 : Array (List ℕ) := #[
  [2091, 2131],
  [2091, 2133],
  [2091, 2135],
  [2091, 2137],
  [2091, 2139],
  [2091, 2145],
  [2091, 2151],
  [2091, 2153],
  [2091, 2155],
  [2091, 2157],
  [2091, 2159],
  [2095, 2141],
  [2095, 2151],
  [2097, 2141],
  [2097, 2151],
  [2099, 2141],
  [2099, 2151],
  [2101, 2141],
  [2101, 2151],
  [2103, 2141]
]

def rowsAtPart160 : Array (List ℕ) := #[
  [2103, 2151],
  [2105, 2141],
  [2105, 2151],
  [2107, 2141],
  [2107, 2151],
  [2109, 2141],
  [2109, 2151],
  [2109, 2153],
  [2109, 2155],
  [2109, 2157],
  [2111, 2141],
  [2111, 2151],
  [2113, 2141],
  [2113, 2151],
  [2115, 2141],
  [2115, 2151],
  [2117, 2141],
  [2117, 2151],
  [2119, 2141],
  [2119, 2151]
]

def rowsAtPart161 : Array (List ℕ) := #[
  [2121, 2141],
  [2121, 2151],
  [2123, 2141],
  [2123, 2151],
  [2123, 2153],
  [2123, 2157],
  [2125, 2141],
  [2125, 2151],
  [2127, 2141],
  [2127, 2151],
  [2129, 2141],
  [2129, 2151],
  [2131, 2141],
  [2131, 2151],
  [2133, 2141],
  [2133, 2151],
  [2135, 2141],
  [2135, 2151],
  [2137, 2141],
  [2137, 2151]
]

def rowsAtPart162 : Array (List ℕ) := #[
  [2139, 2141],
  [2139, 2151],
  [2139, 2153],
  [2139, 2155],
  [2139, 2157],
  [2141, 2145],
  [2141, 2153],
  [2141, 2155],
  [2141, 2157],
  [2141, 2159],
  [2145, 2151],
  [2151, 2155],
  [2151, 2159],
  [2161, 2165],
  [2161, 2213],
  [2161, 2215],
  [2161, 2217],
  [2161, 2219],
  [2161, 2225],
  [2161, 2227]
]

def rowsAtPart163 : Array (List ℕ) := #[
  [2161, 2229],
  [2161, 2231],
  [2167, 2213],
  [2167, 2225],
  [2169, 2213],
  [2169, 2225],
  [2171, 2213],
  [2171, 2225],
  [2173, 2213],
  [2173, 2225],
  [2175, 2213],
  [2175, 2225],
  [2183, 2225],
  [2187, 2213],
  [2187, 2225],
  [2189, 2213],
  [2191, 2213],
  [2213, 2225],
  [2213, 2227],
  [2213, 2229]
]

def rowsAtPart164 : Array (List ℕ) := #[
  [2213, 2231],
  [2525, 2547],
  [2527, 2529],
  [2527, 2531],
  [2527, 2533],
  [2527, 2535],
  [2527, 2537],
  [2527, 2539],
  [2527, 2541],
  [2527, 2543],
  [2527, 2545],
  [2527, 2547],
  [2527, 2549],
  [2527, 2551],
  [2527, 2553],
  [2527, 2555],
  [2527, 2557],
  [2527, 2559],
  [2527, 2561],
  [2527, 2563]
]

def rowsAtPart165 : Array (List ℕ) := #[
  [2527, 2565],
  [2527, 2567],
  [2527, 2569],
  [2527, 2571],
  [2527, 2573],
  [2527, 2581],
  [2527, 2583],
  [2529, 2533],
  [2529, 2535],
  [2529, 2537],
  [2529, 2539],
  [2529, 2541],
  [2529, 2543],
  [2529, 2545],
  [2529, 2547],
  [2529, 2549],
  [2529, 2551],
  [2529, 2553],
  [2529, 2555],
  [2529, 2557]
]

def rowsAtPart166 : Array (List ℕ) := #[
  [2529, 2559],
  [2529, 2561],
  [2529, 2563],
  [2529, 2565],
  [2529, 2567],
  [2529, 2569],
  [2529, 2571],
  [2529, 2573],
  [2529, 2581],
  [2529, 2583],
  [2531, 2535],
  [2531, 2537],
  [2531, 2539],
  [2531, 2541],
  [2531, 2543],
  [2531, 2545],
  [2531, 2547],
  [2531, 2549],
  [2531, 2551],
  [2531, 2553]
]

def rowsAtPart167 : Array (List ℕ) := #[
  [2531, 2555],
  [2531, 2557],
  [2531, 2559],
  [2531, 2561],
  [2531, 2563],
  [2531, 2565],
  [2531, 2567],
  [2531, 2569],
  [2531, 2571],
  [2531, 2573],
  [2531, 2581],
  [2531, 2583],
  [2533, 2539],
  [2533, 2541],
  [2533, 2543],
  [2533, 2545],
  [2533, 2547],
  [2533, 2549],
  [2533, 2551],
  [2533, 2553]
]

def rowsAtPart168 : Array (List ℕ) := #[
  [2533, 2555],
  [2533, 2557],
  [2533, 2559],
  [2533, 2561],
  [2533, 2563],
  [2533, 2565],
  [2533, 2567],
  [2533, 2569],
  [2533, 2571],
  [2533, 2581],
  [2533, 2583],
  [2535, 2539],
  [2535, 2541],
  [2535, 2543],
  [2535, 2545],
  [2535, 2547],
  [2535, 2549],
  [2535, 2551],
  [2535, 2553],
  [2535, 2555]
]

def rowsAtPart169 : Array (List ℕ) := #[
  [2535, 2557],
  [2535, 2559],
  [2535, 2561],
  [2535, 2563],
  [2535, 2565],
  [2535, 2567],
  [2535, 2569],
  [2535, 2571],
  [2535, 2573],
  [2535, 2581],
  [2535, 2583],
  [2537, 2541],
  [2537, 2543],
  [2537, 2545],
  [2537, 2547],
  [2537, 2549],
  [2537, 2551],
  [2537, 2553],
  [2537, 2555],
  [2537, 2557]
]

def rowsAtPart170 : Array (List ℕ) := #[
  [2537, 2559],
  [2537, 2561],
  [2537, 2563],
  [2537, 2565],
  [2537, 2567],
  [2537, 2569],
  [2537, 2571],
  [2537, 2573],
  [2537, 2581],
  [2537, 2583],
  [2539, 2543],
  [2539, 2545],
  [2539, 2547],
  [2539, 2549],
  [2539, 2551],
  [2539, 2553],
  [2539, 2555],
  [2539, 2557],
  [2539, 2559],
  [2539, 2561]
]

def rowsAtPart171 : Array (List ℕ) := #[
  [2539, 2563],
  [2539, 2565],
  [2539, 2567],
  [2539, 2569],
  [2539, 2571],
  [2539, 2573],
  [2539, 2581],
  [2539, 2583],
  [2541, 2545],
  [2541, 2547],
  [2541, 2549],
  [2541, 2551],
  [2541, 2553],
  [2541, 2555],
  [2541, 2557],
  [2541, 2559],
  [2541, 2561],
  [2541, 2563],
  [2541, 2565],
  [2541, 2567]
]

def rowsAtPart172 : Array (List ℕ) := #[
  [2541, 2569],
  [2541, 2571],
  [2541, 2573],
  [2541, 2581],
  [2541, 2583],
  [2543, 2545],
  [2543, 2547],
  [2543, 2549],
  [2543, 2551],
  [2543, 2553],
  [2543, 2555],
  [2543, 2557],
  [2543, 2559],
  [2543, 2561],
  [2543, 2563],
  [2543, 2565],
  [2543, 2567],
  [2543, 2569],
  [2543, 2571],
  [2543, 2573]
]

def rowsAtPart173 : Array (List ℕ) := #[
  [2543, 2577],
  [2543, 2579],
  [2543, 2581],
  [2543, 2583],
  [2543, 2585],
  [2543, 2587],
  [2543, 2589],
  [2545, 2551],
  [2545, 2553],
  [2545, 2555],
  [2545, 2557],
  [2545, 2559],
  [2545, 2561],
  [2545, 2563],
  [2545, 2565],
  [2545, 2567],
  [2545, 2569],
  [2545, 2571],
  [2545, 2573],
  [2545, 2577]
]

def rowsAtPart174 : Array (List ℕ) := #[
  [2545, 2579],
  [2545, 2581],
  [2545, 2583],
  [2545, 2585],
  [2545, 2587],
  [2545, 2589],
  [2547, 2551],
  [2547, 2559],
  [2547, 2561],
  [2547, 2563],
  [2547, 2565],
  [2547, 2567],
  [2547, 2569],
  [2547, 2571],
  [2547, 2573],
  [2547, 2575],
  [2547, 2577],
  [2547, 2579],
  [2547, 2581],
  [2547, 2583]
]

def rowsAtPart175 : Array (List ℕ) := #[
  [2549, 2563],
  [2549, 2565],
  [2549, 2567],
  [2549, 2569],
  [2549, 2571],
  [2549, 2573],
  [2549, 2581],
  [2549, 2583],
  [2551, 2563],
  [2551, 2565],
  [2551, 2567],
  [2551, 2569],
  [2551, 2571],
  [2551, 2573],
  [2551, 2581],
  [2551, 2583],
  [2553, 2573],
  [2555, 2573],
  [2557, 2573],
  [2559, 2573]
]

def rowsAtPart176 : Array (List ℕ) := #[
  [2561, 2573],
  [2563, 2573],
  [2565, 2573],
  [2571, 2573],
  [2573, 2583],
  [434, 448, 450, 452, 454, 456, 458, 460, 462, 464, 466, 468, 470, 472, 474, 476, 478, 480, 482, 484, 486, 488, 500, 502],
  [508, 522, 524, 526, 528, 530, 532, 534, 536, 538, 540, 542, 544, 546, 548, 550, 552, 554, 556, 558, 560, 572, 574],
  [220, 226, 228, 230, 232, 234, 236, 238, 240, 242, 244, 246, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 270, 272, 284, 286],
  [652, 670, 672, 674, 676, 678, 680, 682, 684, 686, 688, 690, 692, 694, 696, 698, 700, 702, 704, 716, 718],
  [578, 596, 598, 600, 602, 604, 606, 608, 610, 612, 614, 616, 618, 620, 622, 624, 626, 628, 630, 632, 644, 646],
  [796, 818, 820, 822, 824, 826, 828, 830, 832, 834, 836, 838, 840, 842, 844, 846, 848, 860, 862],
  [1852, 1854, 1856, 1858, 1860, 1862, 1864, 1866, 1868, 1870],
  [1854, 1856, 1858, 1860, 1862, 1864],
  [1878, 1880, 1882, 1884, 1886, 1888, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1926, 1928, 1930],
  [2530, 2532, 2534, 2536, 2538, 2540, 2542, 2544, 2546, 2548, 2550, 2552, 2554, 2556, 2558, 2560, 2562, 2564, 2566, 2568, 2570, 2572],
  [2538, 2540, 2542, 2544, 2546, 2548, 2550, 2552, 2554, 2556, 2558, 2560, 2562, 2564, 2566, 2568, 2570, 2572],
  [2530, 2532, 2534, 2542, 2544, 2546, 2548, 2550, 2552, 2554, 2556, 2558, 2560, 2562, 2564, 2566, 2568, 2570, 2572],
  [150, 152, 154, 156, 158, 160, 162, 164, 166, 168, 170, 172, 174, 176, 178, 180, 182, 184, 186, 188, 190, 192, 194, 200, 202, 1852, 1860, 1862, 1864, 1866, 1868, 1870],
  [14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 52, 54, 56, 68, 70, 1880, 1882, 1884, 1912, 1914, 1916, 1918, 1920, 1922, 1930, 1932, 1934, 1936, 1938],
  [8, 10, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 52, 54, 56, 68, 70, 1884, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1930, 1932, 1934, 1936, 1938]
]

def rowsAtPart177 : Array (List ℕ) := #[
  [1878, 1880, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1930, 1932, 1934, 1936, 1938],
  [1878, 1880, 1882, 1884, 1908, 1910, 1912, 1914, 1916, 1920, 1922, 1930, 1932, 1934, 1936, 1938],
  [1878, 1880, 1912, 1914, 1916, 1918, 1920, 1922, 1926, 1934, 1936, 1938],
  [1878, 1880, 1882, 1884, 1908, 1910, 1912, 1914, 1916, 1930, 1932, 1934, 1936, 1938],
  [1878, 1880, 1882, 1884, 1908, 1910, 1912, 1920, 1922, 1930, 1932, 1934, 1936, 1938],
  [1878, 1880, 1882, 1884, 1908, 1916, 1918, 1920, 1922, 1930, 1932, 1934, 1936, 1938],
  [8, 10, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 1884, 1886, 1888, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1908, 1910, 1912],
  [4, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 54, 56],
  [226, 254, 256, 258, 260, 262, 264, 266, 268, 270, 272, 274, 276, 278, 280, 282, 284, 286, 1878, 1884, 1886, 1888, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1908],
  [226, 228, 230, 254, 256, 258, 260, 262, 264, 266, 268, 276, 278, 280, 282, 284, 286, 1878, 1888, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1908, 1926, 1928, 1930],
  [220, 226, 228, 230, 232, 234, 236, 238, 240, 242, 244, 246, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 270, 272],
  [146, 150, 186, 188, 190, 196, 200, 202, 204, 206, 208, 210, 212, 214],
  [226, 230, 232, 234, 236, 238, 240, 242, 244, 246, 248, 250, 252, 254, 256, 258, 266, 268, 270, 272, 274, 276, 1878, 1884, 1916, 1918, 1920, 1934, 1936, 1938, 1940, 1942],
  [8, 10, 52, 60, 62, 64, 68, 70, 1884, 1886, 1888, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1926, 1928, 1930, 1938],
  [226, 228, 230, 232, 234, 236, 238, 240, 242, 244, 246, 248, 250, 252, 254, 258, 260, 262, 264, 266, 268, 272, 274, 276, 1878, 1912, 1926, 1934, 1936, 1938, 1940, 1942],
  [226, 268, 276, 278, 280, 282, 284, 286, 1878, 1884, 1886, 1888, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1926, 1928, 1930],
  [220, 226, 228, 230, 232, 234, 236, 238, 240, 242, 244, 246, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 270, 272],
  [1854, 1860, 1862, 1864, 1866, 1868, 1870, 1950, 1952, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1968, 1970, 1972, 1974, 1976, 1978, 1980, 1982, 1984, 1986, 1988, 1990, 1992, 1994, 1996, 2002],
  [1946, 1950, 1954, 1986, 1988, 1990, 1992, 1994, 1996, 2002, 2004, 2006, 2008, 2010, 2012, 2014],
  [150, 152, 154, 156, 158, 160, 162, 164, 166, 168, 170, 172, 174, 176, 178, 180, 182, 184, 186, 188, 190, 192, 194, 1852, 1856, 1858, 1860, 1862, 1864, 1866, 1868, 1870]
]

def rowsAtPart178 : Array (List ℕ) := #[
  [146, 196, 200, 202, 204, 206, 208, 210, 212, 214],
  [84, 86, 88, 116, 118, 120, 126, 128, 130, 132, 134, 136, 138, 140, 142, 2526, 2528, 2530, 2538, 2540, 2542, 2544, 2546, 2548, 2550, 2552, 2554, 2556, 2558, 2560, 2562, 2570],
  [72, 78, 80, 130, 134, 138, 140, 142],
  [72, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 126],
  [2526, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2542, 2544, 2546, 2548, 2550, 2572],
  [2526, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2542, 2544, 2546, 2562, 2564, 2566, 2568, 2570, 2572],
  [1946, 1982, 1984, 1986, 1988, 1990, 1992, 1994, 1996, 2002, 2004, 2006, 2008, 2010, 2012, 2558, 2560, 2562, 2564, 2566, 2568, 2570, 2572, 2576, 2578, 2580, 2582, 2584, 2586, 2588],
  [1946, 1982, 1984, 1986, 1988, 1990, 1992, 1994, 1996, 2002, 2004, 2006, 2558, 2560, 2562, 2564, 2566, 2568, 2570, 2572, 2576, 2578, 2580, 2582],
  [230, 232, 234, 236, 238, 240, 242, 244, 246, 248, 250, 252, 254, 268, 270, 272, 288, 294, 300, 328, 330, 332, 334, 336, 338, 346, 348, 350, 352, 354, 356, 358, 1878, 1882, 1884, 1912, 1914, 1916, 1918, 1920, 1922, 1930, 1932, 1934, 1936, 1938, 1940, 1942],
  [290, 300, 302, 304, 306, 308, 310, 312, 314, 316, 318, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 340, 342, 344],
  [1946, 1950, 1952, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1994, 1996, 2002, 2004, 2006, 2008, 2010, 2012, 2014],
  [1946, 1950, 1952, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1996, 2002, 2004, 2006, 2008, 2010, 2012, 2014],
  [792, 798, 800, 802, 804, 806, 808, 810, 818, 820, 822, 824, 826, 828, 830, 844, 2526, 2528, 2530, 2532, 2534, 2536, 2538, 2544, 2546, 2548, 2550, 2552, 2554, 2556, 2558, 2572],
  [792, 798, 800, 802, 804, 806, 808, 810, 818, 820, 822, 838, 840, 842, 844, 2526, 2528, 2530, 2532, 2534, 2536, 2538, 2544, 2546, 2548, 2550, 2566, 2568, 2570, 2572],
  [1852, 1854, 1860, 1862, 1864, 1866, 1868, 1870, 1950, 1952, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1968, 1970, 1972, 1974, 1976, 1978, 1980, 1982, 1984, 1986, 1988, 1990, 1992, 1994, 2002],
  [230, 232, 234, 236, 238, 240, 242, 244, 246, 248, 250, 252, 254, 256, 258, 268, 288, 294, 300, 332, 334, 336, 338, 342, 344, 346, 348, 350, 352, 354, 356, 358, 1878, 1882, 1884, 1916, 1918, 1920, 1922, 1926, 1928, 1930, 1932, 1934, 1936, 1938, 1940, 1942],
  [262, 268, 276, 278, 280, 282, 284, 286, 288, 294, 300, 302, 304, 306, 308, 310, 312, 314, 316, 318, 320, 322, 324, 326, 328, 330, 332, 336, 338, 342, 344, 346, 1878, 1882, 1884, 1886, 1888, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1920, 1922, 1926, 1928, 1930],
  [230, 232, 234, 236, 238, 240, 242, 244, 246, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 284, 286, 288, 294, 300, 342, 344, 346, 348, 350, 352, 354, 1878, 1882, 1884, 1926, 1928, 1930, 1932, 1934, 1936, 1938],
  [1854, 1858, 1860, 1862, 1864, 1950, 1952, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1968, 1970, 1972, 1974, 1976, 1978, 1980, 1982, 1984, 1986, 1988, 1990, 1992, 1994, 1996, 2010, 2012, 2014, 2020, 2070, 2076, 2078, 2080],
  [2016, 2022, 2026, 2028, 2030, 2032, 2034, 2036, 2038, 2046, 2048, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2064, 2066, 2068, 2076, 2078, 2526, 2530, 2532, 2534, 2536, 2538, 2540, 2542, 2550, 2552, 2554, 2556, 2558, 2560, 2562, 2564, 2566, 2568, 2570, 2572, 2578, 2580, 2582]
]

def rowsAtPart179 : Array (List ℕ) := #[
  [228, 230, 238, 240, 242, 244, 246, 268, 288, 294, 304, 306, 308, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 342, 344, 346, 348, 350, 352, 354, 356, 358, 368, 374, 382, 384, 386, 388, 390, 412, 1878, 1882, 1888, 1890, 1892, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1926, 1928, 1930, 1932, 1934, 1936, 1938, 1940, 1942],
  [1852, 1854, 1856, 1862, 1864, 1866, 1868, 1870, 2164, 2212, 2214, 2216, 2224, 2226, 2228, 2230],
  [796, 818, 820, 822, 824, 826, 828, 830, 832, 834, 836, 838, 840, 842, 846, 848, 860],
  [2160, 2166, 2168, 2170, 2182, 2212, 2526, 2528, 2530, 2542, 2572, 2582],
  [1800, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 1820, 1822, 1824, 1852, 1854, 2524, 2526, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2542, 2544, 2572, 2574],
  [42, 56, 58, 60, 62, 64, 66, 68, 70, 72, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 116, 118, 120, 122, 126],
  [434, 448, 450, 452, 454, 456, 458, 460, 462, 464, 466, 468, 470, 472, 474, 476, 478, 480, 482, 484, 486, 488, 490, 492],
  [228, 234, 236, 238, 268, 276, 278, 280, 282, 284, 286, 288, 294, 302, 304, 312, 314, 316, 318, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 342, 344, 346, 368, 378, 380, 382, 412, 420, 422, 424, 426, 428, 430, 432, 438, 442, 448, 456, 458, 460, 462, 464, 466, 468, 470, 472, 474, 476, 478, 480, 482, 486, 488, 490, 1878, 1882, 1886, 1888, 1896, 1898, 1900, 1902, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1926, 1928, 1930],
  [364, 374, 376, 378, 380, 382, 384, 386, 388, 390, 392, 394, 396, 398, 400, 402, 404, 406, 408, 410, 414, 416],
  [228, 230, 242, 244, 246, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 270, 272, 274, 276, 278, 280, 282, 284, 286, 288, 294, 304, 306, 308, 310, 312, 368, 374, 386, 388, 390, 392, 394, 396, 398, 400, 402, 404, 406, 408, 410, 412, 414, 416, 418, 420, 422, 424, 426, 428, 430, 1878, 1882, 1888, 1890, 1892, 1894, 1896],
  [228, 230, 246, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 272, 276, 278, 280, 282, 284, 288, 294, 304, 306, 308, 310, 312, 314, 316, 342, 346, 358, 368, 374, 390, 392, 394, 396, 398, 400, 402, 404, 406, 408, 410, 412, 416, 420, 422, 424, 426, 428, 1878, 1882, 1888, 1890, 1892, 1894, 1896, 1898, 1900, 1926, 1930, 1942],
  [228, 234, 236, 238, 240, 242, 244, 246, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 272, 288, 294, 302, 304, 342, 346, 348, 350, 352, 354, 356, 358, 368, 378, 380, 382, 384, 386, 388, 390, 392, 394, 396, 398, 400, 402, 404, 406, 408, 410, 412, 416, 432, 438, 442, 448, 486, 490, 492, 494, 496, 498, 500, 502, 1878, 1882, 1886, 1888, 1926, 1930, 1932, 1934, 1936, 1938, 1940, 1942],
  [228, 230, 232, 234, 236, 238, 240, 242, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 270, 272, 288, 294, 316, 318, 320, 346, 348, 350, 352, 354, 356, 358, 368, 374, 376, 378, 380, 382, 384, 386, 394, 396, 398, 400, 402, 404, 406, 408, 410, 412, 414, 416, 1878, 1882, 1900, 1902, 1904, 1930, 1932, 1934, 1936, 1938, 1940, 1942],
  [2090, 2094, 2096, 2098, 2100, 2102, 2104, 2106, 2140, 2150, 2152, 2154, 2156, 2158],
  [2016, 2022, 2024, 2026, 2034, 2046, 2048, 2050, 2052, 2054, 2056, 2058, 2062, 2064, 2066, 2068, 2076, 2078, 2080, 2082, 2084, 2086],
  [228, 232, 234, 238, 240, 242, 268, 284, 286, 288, 294, 302, 308, 316, 318, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 342, 344, 346, 348, 350, 352, 354, 368, 376, 378, 382, 384, 386, 412, 428, 430, 432, 438, 442, 452, 460, 462, 464, 466, 468, 470, 472, 474, 476, 478, 480, 482, 486, 488, 490, 492, 494, 496, 498, 512, 516, 522, 526, 528, 530, 556, 572, 574, 1878, 1882, 1886, 1892, 1900, 1902, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1926, 1928, 1930, 1932, 1934, 1936, 1938],
  [228, 232, 238, 240, 242, 268, 284, 286, 288, 294, 302, 306, 308, 316, 318, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 342, 344, 346, 348, 350, 352, 354, 368, 376, 382, 384, 386, 412, 428, 430, 432, 438, 442, 450, 452, 460, 462, 464, 466, 468, 470, 472, 474, 476, 478, 480, 482, 486, 488, 490, 492, 494, 496, 498, 512, 516, 526, 528, 530, 556, 572, 574, 576, 582, 586, 590, 596, 604, 606, 608, 610, 612, 614, 616, 618, 620, 622, 624, 626, 630, 632, 634, 636, 638, 640, 642, 1878, 1882, 1886, 1890, 1892, 1900, 1902, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1926, 1928, 1930, 1932, 1934, 1936, 1938],
  [228, 232, 242, 244, 246, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 270, 272, 274, 276, 278, 280, 282, 284, 286, 288, 294, 302, 306, 308, 310, 312, 368, 376, 386, 388, 390, 392, 394, 396, 398, 400, 402, 404, 406, 408, 410, 412, 414, 416, 418, 420, 422, 424, 426, 428, 430, 432, 438, 442, 450, 452, 454, 456, 512, 516, 530, 532, 534, 536, 538, 540, 542, 544, 546, 548, 550, 552, 554, 556, 558, 560, 562, 564, 566, 568, 570, 572, 574, 576, 582, 586, 590, 596, 598, 600, 1878, 1882, 1886, 1890, 1892, 1894, 1896],
  [508, 522, 524, 526, 528, 558, 560, 1816, 1818, 1820, 1822, 1824, 1854, 1856],
  [228, 234, 242, 244, 246, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 270, 272, 274, 276, 278, 280, 282, 284, 286, 288, 294, 302, 304, 308, 310, 312, 368, 378, 386, 388, 390, 392, 394, 396, 398, 400, 402, 404, 406, 408, 410, 412, 414, 416, 418, 420, 422, 424, 426, 428, 430, 432, 438, 442, 448, 452, 454, 456, 1878, 1882, 1886, 1888, 1892, 1894, 1896]
]

def rowsAtPart180 : Array (List ℕ) := #[
  [228, 232, 234, 246, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 276, 278, 280, 282, 284, 286, 288, 294, 302, 308, 310, 312, 314, 316, 342, 344, 346, 368, 376, 378, 390, 392, 394, 396, 398, 400, 402, 404, 406, 408, 410, 412, 420, 422, 424, 426, 428, 430, 432, 438, 442, 452, 454, 456, 458, 460, 486, 488, 490, 512, 516, 522, 534, 536, 538, 540, 542, 544, 546, 548, 550, 552, 554, 556, 564, 566, 568, 570, 572, 574, 1878, 1882, 1886, 1892, 1894, 1896, 1898, 1900, 1926, 1928, 1930],
  [228, 232, 236, 238, 240, 242, 268, 270, 272, 288, 294, 302, 306, 316, 318, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 346, 348, 350, 352, 354, 356, 358, 368, 376, 380, 382, 384, 386, 412, 414, 416, 432, 438, 442, 450, 460, 462, 464, 466, 468, 470, 472, 474, 476, 478, 480, 482, 490, 492, 494, 496, 498, 500, 502, 512, 516, 524, 526, 528, 530, 556, 558, 560, 576, 582, 586, 590, 604, 606, 608, 610, 612, 614, 616, 618, 620, 622, 624, 626, 634, 636, 638, 640, 642, 644, 646, 656, 660, 664, 670, 672, 674, 700, 702, 704, 1878, 1882, 1886, 1890, 1900, 1902, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1930, 1932, 1934, 1936, 1938, 1940, 1942],
  [652, 670, 672, 700, 702, 704, 1820, 1822, 1824, 1852, 1854, 1856],
  [228, 232, 236, 238, 268, 276, 278, 280, 282, 284, 286, 288, 294, 302, 306, 312, 314, 316, 318, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 342, 344, 346, 368, 376, 380, 382, 412, 420, 422, 424, 426, 428, 430, 432, 438, 442, 450, 456, 458, 460, 462, 464, 466, 468, 470, 472, 474, 476, 478, 480, 482, 486, 488, 490, 512, 516, 524, 526, 556, 564, 566, 568, 570, 572, 574, 576, 582, 586, 590, 600, 602, 604, 606, 608, 610, 612, 614, 616, 618, 620, 622, 624, 626, 630, 632, 634, 656, 660, 664, 670, 700, 708, 710, 712, 714, 716, 718, 1878, 1882, 1886, 1890, 1896, 1898, 1900, 1902, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1926, 1928, 1930],
  [508, 522, 524, 526, 528, 530, 532, 534, 536, 538, 540, 542, 544, 546, 548, 550, 552, 554, 558, 560],
  [652, 670, 672, 674, 676, 678, 680, 682, 684, 686, 688, 690, 692, 694, 696, 698, 702, 704, 716, 718],
  [722, 744, 746, 748, 750, 752, 754, 756, 758, 760, 762, 772, 774, 776, 1822, 1824, 1826, 1828, 1830, 1832, 1834, 1836, 1838, 1840, 1842, 1852, 1854, 1856],
  [228, 232, 236, 246, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 270, 272, 274, 276, 278, 280, 288, 294, 302, 306, 310, 312, 314, 316, 354, 356, 358, 368, 376, 380, 390, 392, 394, 396, 398, 400, 402, 404, 406, 408, 410, 412, 414, 416, 418, 420, 422, 424, 432, 438, 442, 450, 454, 456, 458, 460, 498, 500, 502, 512, 516, 524, 534, 536, 538, 540, 542, 544, 546, 548, 550, 552, 554, 556, 558, 560, 562, 564, 566, 568, 576, 582, 586, 590, 598, 600, 602, 604, 642, 644, 646, 656, 660, 664, 678, 680, 682, 684, 686, 688, 690, 692, 694, 696, 698, 700, 702, 704, 706, 708, 710, 712, 720, 726, 730, 734, 738, 744, 746, 748, 786, 788, 790, 1878, 1882, 1886, 1890, 1894, 1896, 1898, 1900, 1938, 1940, 1942],
  [228, 232, 236, 240, 242, 268, 288, 294, 302, 306, 310, 316, 318, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 342, 344, 346, 348, 350, 352, 354, 356, 358, 368, 376, 380, 384, 386, 412, 432, 438, 442, 450, 454, 460, 462, 464, 466, 468, 470, 472, 474, 476, 478, 480, 482, 486, 488, 490, 492, 494, 496, 498, 500, 502, 512, 516, 524, 528, 530, 556, 576, 582, 586, 590, 598, 604, 606, 608, 610, 612, 614, 616, 618, 620, 622, 624, 626, 630, 632, 634, 636, 638, 640, 642, 644, 646, 656, 660, 664, 672, 674, 700, 720, 726, 730, 734, 738, 748, 750, 752, 754, 756, 758, 760, 762, 764, 766, 768, 770, 774, 776, 778, 780, 782, 784, 786, 788, 790, 800, 804, 808, 812, 818, 844, 1878, 1882, 1886, 1890, 1894, 1900, 1902, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1926, 1928, 1930, 1932, 1934, 1936, 1938, 1940, 1942],
  [796, 844, 846, 850, 852, 860, 862, 1824, 1852, 1854, 1858, 1860, 1868, 1870, 1950, 1952, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1970, 1972, 1974, 1976, 1978, 1980, 1982, 1984, 1986, 1988, 1990, 1992, 1994, 2006, 2008, 2010, 2020, 2040, 2068, 2070, 2076, 2084, 2086],
  [796, 844, 846, 850, 1824, 1852, 1854, 1858, 1950, 1952, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1970, 1972, 1974, 1976, 1978, 1980, 1982, 1984, 1986, 1988, 1990, 1992, 1994, 2004, 2006, 2008, 2010, 2012, 2014, 2020, 2040, 2068, 2070, 2094, 2096, 2098, 2100, 2102, 2104, 2106, 2108, 2110, 2114, 2116, 2118, 2120, 2122, 2124, 2126, 2128, 2130, 2132, 2134, 2136, 2138, 2144, 2150, 2152, 2154, 2156, 2158],
  [2090, 2094, 2096, 2098, 2100, 2102, 2104, 2106, 2108, 2110, 2140, 2150, 2526, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2542, 2572, 2580, 2582],
  [2090, 2140, 2150, 2572, 2580, 2582],
  [796, 846, 848, 1824, 1854, 1856],
  [722, 744, 746, 774, 776, 788, 790, 1822, 1824, 1826, 1854, 1856, 1868, 1870],
  [92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 126, 128, 130, 2090, 2094, 2096, 2098, 2100, 2102, 2104, 2106, 2150, 2152, 2154, 2156, 2158],
  [722, 744, 746, 748, 750, 752, 754, 756, 758, 760, 762, 764, 766, 768, 770, 774, 776],
  [722, 744, 774, 778, 780, 788, 790, 1822, 1824, 1854, 1858, 1860, 1868, 1870, 1950, 1952, 1954, 1956, 1958, 1960, 1962, 1964, 1970, 1972, 1974, 1976, 1978, 1980, 1982, 1984, 1986, 1988, 1990, 1992, 1994, 1996, 2006, 2008, 2010, 2020, 2038, 2040, 2070, 2076, 2084, 2086],
  [1852, 1854, 1858, 1862, 1864, 1866, 1868, 1950, 1952, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1968, 1970, 1972, 1974, 1976, 1978, 1980, 1982, 1984, 1986, 1988, 1990, 1992, 1994, 2004, 2014, 2020, 2068, 2070, 2078, 2080, 2082, 2084, 2094, 2096, 2098, 2100, 2102, 2104, 2106, 2108, 2110, 2112, 2114, 2116, 2118, 2120, 2122, 2124, 2126, 2128, 2130, 2132, 2134, 2136, 2138, 2144, 2158, 2164, 2212, 2214, 2218, 2224, 2226, 2228],
  [88, 90, 92, 94, 96, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 126, 128, 130, 132, 2160, 2166, 2168, 2170, 2172, 2174, 2186, 2188, 2190, 2224, 2226, 2228, 2230]
]

def rowsAtPart181 : Array (List ℕ) := #[
  [2160, 2212, 2224, 2572, 2582, 2584],
  [792, 798, 800, 802, 804, 806, 808, 810, 818, 822, 824, 826, 828, 830, 832, 834, 836, 838, 840, 842, 844, 2526, 2528, 2530, 2532, 2534, 2536, 2538, 2544, 2546, 2550, 2552, 2554, 2556, 2558, 2560, 2562, 2564, 2566, 2568, 2570, 2572],
  [2160, 2166, 2168, 2170, 2172, 2174, 2186, 2212, 2526, 2528, 2530, 2532, 2534, 2546, 2572, 2582],
  [203, 194, 154, 1852, 1856, 1858, 1860, 1862, 1864, 1866, 1868, 1870],
  [193],
  [1871],
  [215, 1858, 1856, 1860, 1862, 1864],
  [157],
  [147, 1856, 1858, 1860, 1862, 1864],
  [165, 212, 154, 194, 1852, 1860, 1862, 1864, 1866, 1868, 202, 214],
  [191],
  [159, 150, 214, 210, 186, 212, 188, 204, 200, 196, 202],
  [1853],
  [1867],
  [1869],
  [205, 158, 1858, 150, 1856, 1860, 1862, 1864],
  [195, 204, 214, 202, 212, 208, 146, 200],
  [207, 164, 202, 200, 158, 194, 150, 1860, 1862, 1864],
  [164, 210, 158, 202, 150, 1860, 1862, 1864, 146, 214, 212, 208, 204, 200],
  [165, 194, 212, 1860, 1862, 1864, 202, 214]
]

def rowsAtPart182 : Array (List ℕ) := #[
  [158, 212, 150, 1856, 1860, 1862, 1864, 202, 1858, 208, 200],
  [212, 150, 200, 202, 1856, 1860, 1862, 1864, 1858, 208],
  [150, 202, 1858, 1860, 1862, 1864, 200, 1856, 208],
  [202, 200, 1858, 1860, 1862, 1864, 1856, 208],
  [203, 1858, 1856, 1860, 1862, 1864],
  [200, 164, 194, 1860, 1862, 1864, 1858, 1856],
  [164, 194, 1858, 1856, 1860, 1862, 1864],
  [194, 1858, 1862, 1864, 1860, 1856],
  [195],
  [819, 1854, 1824, 1856],
  [2537, 2542, 2544, 2546, 2548, 2550, 2552, 2554, 2538, 2558, 2560, 2562, 2564, 2568, 2572],
  [121],
  [141],
  [87],
  [135],
  [109],
  [139],
  [131],
  [72, 78, 80],
  [2573, 2540, 88, 126, 116, 118, 136, 142, 128, 132, 2526, 2538, 84, 2542, 2544, 2546, 2548, 2550, 2552, 2554, 2556, 2558, 2560, 2562]
]

def rowsAtPart183 : Array (List ℕ) := #[
  [2528, 2530, 2540, 2534, 2542, 2536, 2526, 2544, 2546, 2548, 2550, 2538, 84, 88, 126, 116, 118, 136, 142, 128, 132, 2552, 2554, 2556, 2558, 2560, 2562],
  [2530, 2540, 2546, 2544, 2550, 2552, 2548, 2558, 2560, 2562, 2564, 2554, 2568, 2542, 2556, 2534, 2536, 2526, 2538, 84, 88, 126, 116, 118, 136, 142, 128, 132],
  [2540, 2534, 82, 84, 126, 142, 132, 136, 128, 2536, 2526, 2538, 2542, 2544, 2546, 2548, 2550, 2552, 2554, 2556, 2558, 2560, 2562, 2564, 80, 2568, 88, 116, 118],
  [2534, 2560, 2544, 2550, 2552, 2548, 2558, 2546, 2562, 2564, 2554, 2568, 2542, 2556, 82, 84, 126, 142, 132, 136, 128, 2536, 2526, 2538, 80, 88, 116, 118],
  [2561, 2542, 2538, 2536, 2526, 2544, 2546, 2548, 2550],
  [2528, 2534, 2540, 2530, 2542, 2536, 2526, 2538, 2544, 2546, 2548, 2550, 84, 88, 126, 116, 118, 136, 142, 128, 132, 2552, 2554, 2556, 2558],
  [2534, 2530, 2550, 2552, 2548, 2558, 2546, 2554, 2542, 2556, 82, 84, 126, 142, 132, 136, 128, 2536, 2526, 2538, 80, 88, 116, 118, 2540, 2544],
  [2535, 2542, 126, 116, 118, 136, 142, 128, 132, 2526, 2538, 88, 2544, 2546, 2548, 2550, 2552, 2554, 2556, 2558, 84, 82, 2536, 80],
  [2531, 2562, 2550, 2552, 2548, 2558, 2546, 2554, 2544, 2542, 2556, 82, 84, 126, 142, 132, 136, 128, 2536, 2526, 2538, 80, 88, 116, 118],
  [2562, 2542, 2550, 2552, 2548, 2558, 2546, 2554, 2544, 2556, 82, 84, 126, 142, 132, 136, 128, 2536, 2526, 2538, 80, 88, 116, 118],
  [2542, 2538, 2526, 2536, 2544, 2546, 2548, 2550, 84, 88, 126, 116, 118, 136, 142, 128, 132, 2552, 2554, 2556, 2558, 82, 80],
  [801, 824, 822, 818, 826, 828, 830, 840, 844, 820],
  [805, 836, 822, 824, 826, 828, 830, 840, 860, 838, 818, 832, 842, 820],
  [809, 836, 822, 824, 826, 828, 830, 840, 860, 838, 818, 832, 842, 820, 834],
  [1982, 1984, 1854, 1864, 1858, 1862, 1860, 1986, 1988, 1990, 1992, 1994, 1996, 2010, 2012, 2014, 2020, 2070, 2076, 2078, 2080, 2572, 2002, 2004, 2006, 2008, 2558, 2560, 2562, 2564, 2566, 2568, 2570, 2576, 2578, 2580, 2582, 2584, 2586, 2588],
  [1983, 1986, 1988, 1990, 1992, 1994, 1996, 2002, 2004, 2006, 2008, 2010, 2012, 2014],
  [1986, 1988, 1990, 1992, 1994, 1996, 2002, 2004, 2006, 2008, 2010, 2012, 2014, 1854, 1864, 1858, 1862, 1860, 2020, 2070, 2076, 2078, 2080, 2572, 2558, 2560, 2562, 2564, 2566, 2568, 2570, 2576, 2578, 2580, 2582, 2584, 2586, 2588],
  [1987, 1994, 1996, 2002, 2004, 2006, 2008, 2010, 2012, 2014],
  [1993, 1954, 1946, 1950, 1994, 1996, 2002, 2004, 2006, 2008, 2010, 2012, 2014],
  [1967, 1992, 1864, 1858, 1862, 1860, 1854, 1994, 1996, 2010, 2012, 2014, 2020, 2070, 2076, 2078, 2080, 2572, 2002, 2004, 2006, 2008, 2558, 2560, 2562, 2564, 2566, 2568, 2570, 2576, 2578, 2580, 2582, 2584, 2586, 2588]
]

def rowsAtPart184 : Array (List ℕ) := #[
  [1991, 1954, 1946, 1950, 1966, 1994, 1996, 2002, 2004, 2006, 2008, 2010, 2012, 2014],
  [1954, 1946, 1950, 1994, 1996, 2002, 2004, 2006, 2008, 2010, 2012, 2014, 1854, 1864, 1858, 1862, 1860, 2020, 2070, 2076, 2078, 2080, 2572, 2558, 2560, 2562, 2564, 2566, 2568, 2570, 2576, 2578, 2580, 2582, 2584, 2586, 2588],
  [1955, 1994, 1864, 1858, 1862, 1860, 1854, 1996, 2010, 2012, 2014, 2020, 2070, 2076, 2078, 2080, 2572, 2002, 2004, 2006, 2008, 2558, 2560, 2562, 2564, 2566, 2568, 2570, 2576, 2578, 2580, 2582, 2584, 2586, 2588],
  [1989, 1994, 1996, 2002, 2004, 2006, 2008, 2010, 2012, 2014, 1854, 1864, 1858, 1862, 1860, 2020, 2070, 2076, 2078, 2080, 2572, 2558, 2560, 2562, 2564, 2566, 2568, 2570, 2576, 2578, 2580, 2582, 2584, 2586, 2588],
  [1993, 1954, 1994, 1996, 2002, 2004, 2006, 2008, 2010, 2012, 2014],
  [1994, 1996, 2002, 2004, 2006, 2008, 2010, 2012, 2014, 1854, 1864, 1858, 1862, 1860, 2020, 2070, 2076, 2078, 2080, 2572, 2558, 2560, 2562, 2564, 2566, 2568, 2570, 2576, 2578, 2580, 2582, 2584, 2586, 2588],
  [1996, 2002, 2004, 2006, 2008, 2010, 2012, 2014, 1854, 1864, 1858, 1862, 1860, 2020, 2070, 2076, 2078, 2080, 2572, 2558, 2560, 2562, 2564, 2566, 2568, 2570, 2576, 2578, 2580, 2582, 2584, 2586, 2588],
  [2002, 2004, 1862, 1864, 1854, 1860, 2006, 2008, 2010, 2012, 2014, 1858, 2020, 2070, 2076, 2078, 2080, 2572, 2558, 2560, 2562, 2564, 2566, 2568, 2570, 2576, 2578, 2580, 2582, 2584, 2586, 2588],
  [2007, 2010, 1854, 1864, 1858, 1862, 1860, 2012, 2014, 2020, 2070, 2076, 2078, 2080],
  [2015, 1860, 1862, 1864, 1854],
  [2224, 2218, 1864, 1854, 1862, 2014, 1954, 1992, 1966, 1990, 1960, 1962, 1964, 1958, 1970, 1972, 1974, 1976, 1978, 1982, 1984, 1986, 1988, 1956, 1952, 1994, 1980, 1950, 2020, 1968, 2070, 2004, 2078, 2080, 2084, 2068, 2082, 2098, 2100, 2102, 2104, 2106, 2108, 2110, 2112, 2114, 2116, 2118, 2120, 2122, 2124, 2126, 2128, 2130, 2132, 2134, 2136, 2138, 2096, 2094, 2144, 2158, 2164, 2212, 2214, 1858, 2572, 2582, 2584],
  [2139, 2106, 2098, 2100, 2102, 2104, 2096, 2094, 2158],
  [2109, 2106, 2098, 2100, 2102, 2104, 2096, 2094, 2158],
  [2151, 2106, 1854, 1864, 2014, 1954, 1992, 1966, 1990, 1862, 1962, 1964, 1960, 1958, 1972, 1974, 1976, 1970, 1982, 1984, 1986, 1988, 1956, 1952, 1994, 1980, 1950, 1978, 2020, 2070, 1968, 2078, 2080, 2004, 2082, 2068, 2084, 2098, 2100, 2102, 2104, 2224, 2096, 2094, 2144, 2158, 2212, 1858, 2572, 2582, 2584],
  [2117, 2572, 2582, 2580],
  [2212, 2004, 2116, 1854, 2014, 1954, 1992, 1966, 1990, 1864, 1862, 1962, 1964, 1958, 1960, 1972, 1974, 1970, 1982, 1984, 1986, 1988, 1956, 1952, 1994, 1980, 1950, 1978, 1976, 2128, 2070, 2020, 1968, 2078, 2080, 2224, 2098, 2100, 2102, 2104, 2106, 2112, 2110, 2118, 2120, 2130, 2122, 2124, 2126, 2114, 2132, 2136, 2134, 2096, 2094, 2144, 2158, 1858, 2572, 2582, 2584],
  [2213, 96, 90, 88, 94, 110, 104, 112, 122, 126, 114, 116, 128, 106, 118, 92, 132],
  [851, 844, 2528, 2572, 2530, 2532, 2534, 2536, 2538, 2544, 2546, 2550, 2552, 2554, 2556, 2558, 2560, 2562, 2564, 2566, 2568, 2570, 2526],
  [103],
  [101]
]

def rowsAtPart185 : Array (List ℕ) := #[
  [1969, 2014, 1964, 1956, 1966, 1952, 1958, 1960, 1962, 1950, 1954],
  [2076, 2068, 852, 850, 860, 862, 1824, 844, 1858, 1860, 846, 1854, 1954, 1958, 1992, 1966, 1990, 1960, 1962, 1964, 1970, 1972, 1974, 1976, 1978, 1982, 1984, 1986, 1988, 1956, 1952, 1994, 1950, 1980, 2020, 2070, 796, 1864, 1862, 2078],
  [2141, 2154, 850, 1824, 844, 1858, 846, 1854, 1954, 1958, 1992, 1966, 1990, 1960, 1962, 1964, 1970, 1972, 1974, 1976, 1978, 1982, 1984, 1986, 1988, 1956, 1952, 1994, 1980, 1950, 2008, 2010, 2012, 2014, 2020, 2004, 2006, 2070, 2040, 2068, 2098, 2100, 2102, 2104, 2106, 2152, 2150, 2096, 2094, 796, 2156, 2158],
  [2583],
  [2572, 2140, 2150, 2090],
  [73, 80, 2552, 2548, 2558, 2546, 2554, 2530, 2556, 2540, 2542, 126, 142, 128, 2536, 2526, 2538, 2550, 116, 118, 2534, 2544],
  [80, 142, 2552, 2548, 2558, 2546, 2554, 2530, 2556, 2540, 2542, 126, 2550, 128, 2536, 2526, 2538, 116, 118, 2534, 2544],
  [142, 128, 2534, 2530, 2536, 2526, 2544, 2546, 2548, 2550, 2538, 2540, 2542, 126, 116, 118, 2560, 2552, 2554, 2556, 2558, 2562, 2528],
  [143],
  [2557, 2540, 2538, 2530, 2542, 2536, 2526, 2534, 2544, 2546, 2548, 2550],
  [2533, 2540, 2548, 2546, 2530, 80, 2542, 126, 2550, 128, 2536, 2526, 2538, 116, 118, 2534, 2544],
  [2553, 2540, 2538, 2530, 2542, 2536, 2526, 2534, 2544, 2546, 2548, 2550, 2532],
  [2573, 2540, 136, 126, 116, 118, 128, 132, 2526, 2538, 84, 2542, 2544, 2546, 2548, 2550, 88, 2556, 2552, 2560],
  [2540, 2542, 84, 2526, 2546, 2544, 2550, 2538, 2548, 126, 116, 118, 136, 128, 132, 2536, 88, 82, 80, 2534, 2530],
  [2542, 2548, 84, 2526, 2546, 2544, 2550, 2538, 88, 126, 116, 118, 136, 128, 132, 2536, 82, 80, 2534, 2530],
  [1825],
  [2041],
  [797, 844, 2528, 818, 2572, 2530, 2532, 2534, 2536, 2538, 2544, 2546, 2550, 2552, 2554, 2556, 2558, 2560, 2562, 2564, 2566, 2568, 2570, 2526],
  [2533, 2548, 2544, 2546, 2538, 2550, 2572],
  [2540, 2530, 2538, 2542, 2544, 2546, 2548, 2550, 2552, 2572, 2536, 2558, 2534, 2526]
]

def rowsAtPart186 : Array (List ℕ) := #[
  [2541, 2560, 2544, 2550, 2552, 2558, 2548, 2572, 2542, 2546],
  [2565, 2536, 2542, 2572, 2538, 2526, 2540, 2544, 2546, 2548, 2550],
  [2531, 2556, 2544, 2550, 2552, 2558, 2548, 2572, 2542, 2560, 2564, 2546],
  [2556, 2536, 2544, 2550, 2552, 2558, 2548, 2572, 2542, 2538, 2546, 2526],
  [2536, 2542, 2538, 2526, 2544, 2546, 2548, 2550, 2552, 2558, 2572],
  [2542, 2552, 2546, 2548, 2550, 2544, 2538, 2558, 2572, 2526],
  [845],
  [1957, 2020, 1864, 1858, 1862, 1860, 2076, 1854, 2070, 2078, 2572, 2080, 2558, 2560, 2562, 2564, 2566, 2568, 2570, 2576, 2578, 2580, 2584, 2586, 2588],
  [2013, 1864, 1862, 1860, 1854],
  [1971, 1994, 1954, 1950, 2076, 2010, 1854, 1864, 1858, 1862, 1860, 2020, 2070, 2078, 2080, 2572, 2558, 2560, 2562, 2564, 2566, 2568, 2570, 2576, 2578, 2580, 2584, 2586, 2588],
  [2005, 1984, 1862, 1860, 1854, 1956, 1954, 1958, 1966, 1960, 1962, 1964, 1970, 2002, 1990, 1982, 1864, 1986, 1988, 1992, 1952, 1994, 1950],
  [1985, 2002, 1954, 1950, 1994, 2076, 2010, 1854, 1864, 1858, 1862, 1860, 2020, 2070, 2078, 2080, 2572, 2558, 2560, 2562, 2564, 2566, 2568, 2570, 2576, 2578, 2580, 2584, 2586, 2588],
  [2004, 2002, 1994, 2572, 1984, 2558, 2560, 2562, 2564, 2566, 2568, 2570, 2576, 2578, 2580, 1864, 1862, 1854, 1860, 2010, 1858, 2020, 2070, 2076, 2078, 2080, 2584, 2586, 2588],
  [2002, 1994, 1860, 1854, 1956, 1954, 1958, 1966, 1960, 1962, 1964, 1864, 1952, 1862, 1950, 2572, 2558, 2560, 2562, 2564, 2566, 2568, 2570, 2576, 2578, 2580, 2010, 1858, 2020, 2070, 2076, 2078, 2080, 2584, 2586, 2588],
  [1994, 2080, 1854, 1864, 1858, 1954, 1956, 2010, 1966, 2076, 1960, 1962, 1964, 1958, 1862, 1952, 1950, 1860, 2020, 2070, 2078, 2572, 2558, 2560, 2562, 2564, 2566, 2568, 2570, 2576, 2578, 2580, 2584, 2586, 2588],
  [1995, 2004, 1964, 1956, 1966, 1952, 1958, 1960, 1962, 1950, 1954, 2010, 2012, 2014],
  [2008, 1996, 860, 850, 862, 1858, 1860, 846, 1854, 2020, 2076, 1956, 1966, 1958, 1960, 1962, 1964, 2068, 1952, 1950, 1954, 2070, 796, 1864, 1862, 2078, 2002, 2004, 2006, 852, 2010],
  [1996, 2006, 2002, 2004, 2572, 2558, 2560, 2562, 2564, 2566, 2568, 2570, 2576, 2578, 2580, 860, 850, 862, 1858, 1860, 846, 1854, 2020, 2076, 1956, 1966, 1958, 1960, 1962, 1964, 2068, 1952, 1950, 1954, 2070, 796, 1864, 1862, 2078, 852, 2010],
  [1997, 1994, 860, 850, 862, 1858, 1860, 846, 1854, 2020, 2076, 1956, 1966, 1958, 1960, 1962, 1964, 2068, 852, 1952, 1950, 1954, 2070, 796, 1864, 1862, 2078],
  [2005, 1960, 1860, 1854, 1956, 1954, 1958, 1966, 1862, 1962, 1964, 1864, 1952, 1950]
]

def rowsAtPart187 : Array (List ℕ) := #[
  [2068, 2002, 860, 850, 862, 1858, 1860, 846, 1854, 2020, 2076, 1956, 1966, 1958, 1960, 1962, 1964, 1994, 1992, 1984, 1986, 1952, 1950, 1954, 2070, 796, 1864, 1862, 2078, 2006, 2572, 2558, 2560, 2562, 2564, 2566, 2568, 2570, 2576, 2578, 2580, 852],
  [2002, 2006, 1862, 1860, 1854, 1956, 1954, 1958, 1966, 1960, 1962, 1964, 1994, 1984, 1986, 1992, 1952, 1950, 1858, 2076, 2020, 2070, 2078, 2572, 2558, 2560, 2562, 2564, 2566, 2568, 2570, 2576, 2578, 2580, 2584, 2586, 2588, 860, 850, 862, 846, 796, 1864, 852],
  [2003, 2020, 1864, 1858, 1954, 1956, 1994, 1966, 2076, 1960, 1962, 1964, 1958, 1862, 1952, 1950, 1860, 1854, 2070, 2078, 2572, 2558, 2560, 2562, 2564, 2566, 2568, 2570, 2576, 2578, 2580, 2584, 2586, 2588, 852, 860, 850, 862, 846, 1992, 1984, 1986, 796],
  [2020, 2070, 1862, 1860, 1854, 1956, 1954, 1958, 1966, 1960, 1962, 1964, 1994, 1984, 1986, 1992, 1952, 1950, 1858, 2076, 1864, 2078, 2572, 2558, 2560, 2562, 2564, 2566, 2568, 2570, 2576, 2578, 2580, 2584, 2586, 2588, 860, 850, 862, 846, 796, 852],
  [2021],
  [2009, 2002, 1862, 1860, 1854, 1956, 1954, 1958, 1966, 1960, 1962, 1964, 1994, 1864, 1984, 1986, 1992, 1952, 1950],
  [1973, 2002, 1964, 1956, 1966, 1952, 1958, 1960, 1962, 1950, 2010, 2004, 1954, 2008, 2012, 2014],
  [1975, 2006, 1964, 1956, 1966, 1952, 1958, 1960, 1962, 1950, 2010, 2004, 2002, 2008, 1954, 2012, 2014],
  [1947, 1974, 1862, 1860, 1854, 1956, 1954, 1958, 1966, 1960, 1962, 1964, 1994, 2002, 1972, 1990, 1970, 1864, 1982, 1984, 1986, 1988, 1992, 1952, 1950],
  [2006, 1970, 1862, 1860, 1854, 1956, 1954, 1958, 1966, 1960, 1962, 1964, 1994, 2002, 1990, 1864, 1982, 1984, 1986, 1988, 1992, 1952, 1950, 2010],
  [1970, 1982, 1862, 1860, 1854, 1956, 1954, 1958, 1966, 1960, 1962, 1964, 1994, 2002, 1990, 1864, 1984, 1986, 1988, 1992, 1952, 1950, 2010],
  [1971, 2002, 1954, 1956, 1966, 1964, 1952, 1960, 1962, 1950, 1958, 2010, 2004, 1994, 2008, 2012, 2014],
  [1997, 1974, 1862, 1860, 1854, 1956, 1954, 1958, 1966, 1960, 1962, 1964, 1994, 2002, 1972, 1970, 1864, 1984, 1986, 1992, 1952, 1950],
  [1990, 1988, 1986, 1992, 1994, 1996, 2002, 2010, 1862, 1860, 1854, 1956, 1954, 1958, 1966, 1960, 1962, 1964, 1864, 1984, 1952, 1950],
  [1991, 1996, 1950, 1966, 1994, 1954, 2002, 2004, 2008, 2010, 2012, 2014],
  [1996, 2002, 1964, 1956, 1966, 1952, 1958, 1960, 1962, 1950, 2010, 1954, 1986, 1992, 1994, 1862, 1860, 1854, 1864, 1984],
  [2002, 2010, 1860, 1854, 1956, 1954, 1958, 1966, 1960, 1962, 1964, 1994, 1864, 1984, 1986, 1992, 1952, 1950, 1862],
  [863],
  [2071],
  [2526, 2530, 2538, 2542, 2544, 2546, 2548, 2550, 2558, 2572]
]

def rowsAtPart188 : Array (List ℕ) := #[
  [2551, 1812, 1854, 1810, 1814, 1816, 1818, 1820, 1822, 1808, 1800, 1806],
  [2101, 2572, 2580],
  [73, 2213],
  [115],
  [81, 2213],
  [2213],
  [2547, 2170, 2182, 2166, 2168, 2160],
  [2526, 2530, 2172, 2174, 2186, 2168, 2160, 2166, 2528, 2170, 2572, 2182],
  [2531],
  [2550, 2558, 2546, 2542, 2548, 2544, 2572, 2526],
  [2551, 2532, 2544, 2526, 2546, 2572, 2528, 2542],
  [2532, 2548, 2544, 2526, 2546, 2572, 2528, 2542],
  [2548, 2544, 2546, 2572, 2526, 2528, 2542],
  [2544, 2526, 2542, 2546, 2572, 2528],
  [2225, 2528, 2526, 2572],
  [67, 44, 4, 20, 26, 30, 32, 36, 38, 42, 12, 46, 48, 54, 56],
  [44, 20, 4, 12, 26, 30, 32, 36, 38, 42, 46, 48, 54, 56, 60, 58, 64, 68, 70, 72, 80, 88, 90, 92, 94, 96, 104, 106, 110, 112, 116, 118, 122, 126],
  [20, 46, 30, 32, 54, 56, 68, 70, 1884, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1930, 1932, 1934, 1936, 1938, 4, 12, 36, 38, 42, 26, 48, 60, 58, 64, 72, 80, 88, 90, 92, 94, 96, 104, 106, 110, 112, 116, 118, 122, 126],
  [47, 64, 60, 68, 70, 1884, 1886, 1888, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1926, 1928, 1930, 1938],
  [65, 30, 26, 12, 32, 36, 38, 54, 56]
]

def rowsAtPart189 : Array (List ℕ) := #[
  [59, 4, 10, 20, 12, 26, 30, 32, 36, 38, 42, 46, 48, 54, 56],
  [4, 48, 10, 20, 26, 30, 32, 36, 38, 42, 46, 12, 54, 56, 68, 1884, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1930, 1932, 1934, 1936, 1938, 60, 72, 80, 88, 90, 92, 94, 96, 104, 106, 110, 112, 116, 118, 122, 126, 1886, 1888, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1926, 1928],
  [5, 10, 20, 26, 30, 32, 54, 56, 68, 1884, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1930, 1932, 1934, 1936, 1938],
  [10, 42, 20, 30, 32, 54, 56, 68, 1884, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1930, 1932, 1934, 1936, 1938, 36, 38, 26, 46, 12, 60, 72, 80, 88, 90, 92, 94, 96, 104, 106, 110, 112, 116, 118, 122, 126, 1886, 1888, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1926, 1928],
  [11, 20, 26, 30, 32, 36, 38, 54, 56, 68, 1880, 1882, 1884, 1912, 1914, 1916, 1918, 1920, 1922, 1930, 1932, 1934, 1936, 1938],
  [291, 350, 230, 238, 240, 242, 244, 246, 248, 250, 252, 254, 268, 270, 272, 288, 294, 234, 328, 330, 332, 334, 336, 338, 236, 1878, 232, 1882, 1884, 1912, 1914, 1916, 1918, 1920, 1922, 1930, 1932, 1934, 1936, 1938, 1940, 1942],
  [395, 412, 228, 242, 244, 246, 268, 288, 294, 304, 306, 308, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 238, 240, 346, 348, 350, 352, 354, 356, 358, 368, 374, 342, 344, 386, 390, 1878, 230, 1882, 1888, 1890, 1892, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1926, 1928, 1930, 1932, 1934, 1936, 1938, 1940, 1942],
  [249, 268, 278, 280, 282, 284, 286, 1878, 1884, 1886, 1888, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1926, 1928, 1930],
  [245, 268, 278, 280, 282, 284, 286, 1878, 1884, 1886, 1888, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1926, 1928, 1930],
  [239, 268, 278, 280, 282, 284, 286, 1878, 1884, 1886, 1888, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1926, 1928, 1930],
  [435, 448, 228, 268, 276, 278, 280, 282, 284, 286, 288, 294, 236, 304, 312, 314, 316, 318, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 238, 302, 346, 368, 342, 344, 380, 412, 420, 422, 424, 426, 428, 430, 382, 378, 1878, 456, 462, 466, 468, 470, 472, 474, 476, 478, 480, 482, 486, 488, 490, 234, 1882, 1886, 1888, 1896, 1898, 1900, 1902, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1926, 1928, 1930],
  [443, 434, 450, 454, 456, 462, 448, 466, 468, 470, 472, 474, 476, 478, 480, 482, 484, 486, 488, 500, 502],
  [433, 434, 450, 454, 456, 452, 462, 448, 466, 468, 470, 472, 474, 476, 478, 480, 482, 484, 486, 488, 500, 502],
  [443, 454, 450, 462, 466, 468, 470, 472, 474, 476, 478, 480, 482, 484, 486, 488, 500, 502],
  [452, 434, 450, 454, 456, 462, 448, 466, 468, 470, 472, 474, 476, 478, 480, 482, 484, 486, 488, 500, 502, 242, 244, 246, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 270, 272, 274, 276, 278, 280, 282, 284, 286, 392, 294, 302, 304, 308, 310, 312, 368, 378, 288, 396, 388, 386, 394, 234, 228, 400, 402, 404, 406, 408, 410, 412, 414, 416, 418, 420, 422, 424, 426, 428, 430, 390, 398, 1878, 1882, 1886, 1888, 1892, 1894, 1896],
  [448, 456, 240, 242, 244, 246, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 272, 382, 294, 302, 304, 342, 346, 348, 350, 352, 354, 356, 358, 368, 392, 380, 288, 396, 386, 388, 398, 384, 394, 234, 228, 378, 402, 404, 406, 408, 410, 412, 416, 390, 400, 236, 486, 490, 492, 498, 500, 502, 1878, 1882, 1886, 1888, 1926, 1930, 1932, 1934, 1936, 1938, 1940, 1942, 450, 454, 238, 462, 466, 468, 470, 472, 474, 476, 478, 480, 482, 484, 488, 270, 274, 276, 278, 280, 282, 284, 286, 308, 310, 312, 414, 418, 420, 422, 424, 426, 428, 430, 1892, 1894, 1896, 314, 316, 318, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 344, 1898, 1900, 1902, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1928],
  [555, 1854, 1856, 1816, 1818, 1820, 1822],
  [498, 492, 522, 242, 268, 284, 286, 288, 294, 234, 308, 530, 316, 240, 320, 324, 326, 322, 328, 330, 334, 336, 332, 238, 302, 346, 338, 350, 352, 354, 368, 342, 344, 386, 382, 384, 412, 428, 430, 378, 348, 462, 466, 468, 470, 472, 474, 476, 478, 480, 482, 486, 488, 490, 1878, 228, 516, 526, 528, 512, 556, 572, 574, 1882, 1886, 1892, 1900, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1926, 1928, 1930, 1932, 1934, 1936, 1938, 456, 244, 246, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 272, 304, 392, 396, 388, 398, 394, 402, 404, 406, 408, 410, 416, 390, 400, 500, 502, 1888, 450, 454, 484, 276, 278, 280, 282, 310, 312, 414, 418, 420, 422, 424, 426, 1894, 1896, 314, 1898],
  [499, 270, 454, 456, 462, 452, 466, 468, 470, 472, 474, 476, 478, 480, 482, 484, 486, 488, 500, 502, 242, 244, 246, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 450, 272, 274, 276, 278, 280, 282, 284, 286, 392, 294, 302, 304, 308, 310, 312, 368, 378, 288, 396, 388, 386, 394, 234, 228, 400, 402, 404, 406, 408, 410, 412, 414, 416, 418, 420, 422, 424, 426, 428, 430, 390, 398, 1878, 1882, 1886, 1888, 1892, 1894, 1896],
  [448, 270, 244, 246, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 242, 272, 274, 276, 278, 280, 282, 284, 286, 392, 294, 302, 304, 308, 310, 312, 368, 378, 288, 396, 388, 386, 394, 234, 228, 400, 402, 404, 406, 408, 410, 412, 414, 416, 418, 420, 422, 424, 426, 428, 430, 390, 398, 456, 454, 452, 1878, 1882, 1886, 1888, 1892, 1894, 1896, 450, 462, 466, 468, 470, 472, 474, 476, 478, 480, 482, 484, 486, 488, 500, 502]
]

def rowsAtPart190 : Array (List ℕ) := #[
  [349, 352, 308, 310, 312, 314, 320, 246, 324, 326, 328, 330, 332, 334, 336, 338, 250, 1878, 230, 322, 304, 248, 244, 240, 242, 238, 252, 254, 268, 270, 272, 288, 294, 234, 236, 346, 350, 316, 232, 1882, 1884, 1912, 1914, 1916, 1918, 1920, 1922, 1930, 1932, 1934, 1936, 1938, 1940, 1942],
  [352, 354, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 398, 276, 278, 280, 282, 284, 246, 294, 304, 272, 308, 310, 312, 314, 316, 342, 346, 368, 288, 396, 392, 394, 228, 400, 402, 404, 406, 408, 410, 412, 416, 420, 422, 424, 426, 428, 390, 1882, 1888, 1892, 1894, 1896, 1898, 1900, 1926, 1930, 522, 242, 286, 234, 530, 240, 498, 492, 326, 324, 320, 322, 330, 334, 336, 238, 302, 338, 350, 328, 332, 344, 386, 382, 1878, 430, 378, 462, 466, 468, 470, 472, 474, 476, 478, 480, 482, 486, 488, 490, 516, 526, 528, 512, 556, 572, 574, 1886, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1928, 1932, 1934, 1936, 1938, 456, 244, 388, 500, 502, 450, 454, 484, 414, 418],
  [353, 290, 304, 316, 308, 310, 312, 314, 302, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 342, 344],
  [332, 328, 308, 310, 312, 314, 320, 322, 324, 326, 304, 330, 334, 336, 338, 316, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 398, 276, 278, 280, 282, 284, 246, 294, 272, 342, 346, 368, 288, 396, 392, 394, 228, 400, 402, 404, 406, 408, 410, 412, 416, 420, 422, 424, 426, 428, 390, 1882, 1888, 1892, 1894, 1896, 1898, 1900, 1926, 1930, 522, 242, 286, 234, 530, 240, 498, 492, 238, 302, 350, 344, 386, 382, 1878, 430, 378, 462, 466, 468, 470, 472, 474, 476, 478, 480, 482, 486, 488, 490, 516, 526, 528, 512, 556, 572, 574, 1886, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1928, 1932, 1934, 1936, 1938, 456, 244, 388, 500, 502, 450, 454, 484, 414, 418],
  [333, 350, 342, 246, 250, 248, 244, 240, 242, 238, 252, 254, 256, 258, 260, 262, 264, 266, 268, 284, 286, 288, 294, 234, 236, 344, 346, 230, 1878, 232, 1882, 1884, 1926, 1928, 1930, 1932, 1934, 1936, 1938],
  [355, 300, 308, 310, 312, 314, 332, 304, 316],
  [349, 352, 310, 312, 314, 308, 246, 332, 250, 1878, 230, 304, 248, 244, 240, 242, 238, 252, 254, 268, 270, 272, 288, 294, 234, 236, 346, 350, 316, 232, 1882, 1884, 1912, 1914, 1916, 1918, 1920, 1922, 1930, 1932, 1934, 1936, 1938, 1940, 1942],
  [339, 352, 342, 246, 250, 248, 244, 240, 242, 238, 252, 254, 256, 258, 260, 262, 264, 266, 268, 284, 286, 288, 294, 234, 236, 344, 346, 230, 350, 1878, 348, 232, 1882, 1884, 1926, 1928, 1930, 1932, 1934, 1936, 1938],
  [300, 352, 342, 246, 250, 248, 244, 240, 242, 238, 252, 254, 256, 258, 260, 262, 264, 266, 268, 284, 286, 288, 294, 234, 236, 344, 346, 230, 350, 1878, 348, 232, 1882, 1884, 1926, 1928, 1930, 1932, 1934, 1936, 1938, 308, 310, 312, 314, 304, 316],
  [352, 350, 310, 312, 314, 304, 316, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 398, 276, 278, 280, 282, 284, 246, 294, 272, 342, 346, 368, 288, 396, 392, 394, 228, 400, 402, 404, 406, 408, 410, 412, 416, 420, 422, 424, 426, 428, 390, 1882, 1888, 1892, 1894, 1896, 1898, 1900, 1926, 1930, 522, 242, 286, 234, 530, 240, 498, 492, 238, 302, 308, 344, 386, 382, 1878, 430, 378, 462, 466, 468, 470, 472, 474, 476, 478, 480, 482, 486, 488, 490, 516, 526, 528, 512, 556, 572, 574, 1886, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1928, 1932, 1934, 1936, 1938, 456, 244, 388, 500, 502, 450, 454, 484, 414, 418],
  [350, 498, 316, 308, 310, 312, 314, 302, 342, 344, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 398, 276, 278, 280, 282, 284, 246, 294, 272, 346, 368, 288, 396, 392, 394, 228, 400, 402, 404, 406, 408, 410, 412, 416, 420, 422, 424, 426, 428, 390, 1882, 1888, 1892, 1894, 1896, 1898, 1900, 1926, 1930, 522, 242, 286, 234, 530, 240, 304, 492, 238, 386, 382, 1878, 430, 378, 462, 466, 468, 470, 472, 474, 476, 478, 480, 482, 486, 488, 490, 516, 526, 528, 512, 556, 572, 574, 1886, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1928, 1932, 1934, 1936, 1938, 456, 244, 388, 500, 502, 450, 454, 484, 414, 418],
  [351, 314, 304, 308, 310, 312, 316, 344, 342, 302],
  [1936, 1932, 246, 250, 248, 244, 240, 242, 238, 252, 254, 256, 258, 260, 262, 264, 266, 268, 284, 286, 288, 294, 234, 350, 344, 346, 352, 300, 1878, 1882, 1926, 1928, 1930, 342, 1934, 1938, 308, 310, 312, 314, 304, 316, 332, 272, 1912, 1914, 1916, 1918, 1920, 1922, 278, 280, 282, 276, 1886, 1888, 1892, 1894, 1896, 1898, 1900, 1904, 1906, 1908, 1910],
  [1937, 1906, 1882, 1886, 1888, 1892, 1894, 1896, 1898, 1900, 1904, 1878, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1926, 1928, 1930],
  [1935, 1884, 1882, 1886, 1888, 1878, 1892, 1894, 1896, 1898, 1900, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1926, 1928, 1930],
  [1902, 1890, 250, 248, 244, 242, 238, 252, 254, 256, 258, 260, 262, 264, 266, 268, 284, 286, 288, 294, 234, 344, 346, 350, 300, 1878, 1882, 1926, 1928, 1930, 342, 352, 308, 310, 312, 314, 304, 316, 332, 272, 1912, 1914, 1916, 1918, 1920, 1922, 278, 280, 282, 276, 1886, 1888, 1892, 1894, 1896, 1898, 1900, 1904, 1906, 1908, 1910, 1884, 246],
  [1903, 1934, 1908, 1912, 1914, 1916, 1918, 1920, 1922, 1930, 1910, 1936, 1878],
  [1880, 1884, 1914, 1916, 1918, 1920, 1922, 1926, 1912, 1882, 1886, 1888, 1878, 1892, 1894, 1896, 1898, 1900, 1904, 1906, 1908, 1910, 1928, 1930],
  [314, 350, 248, 244, 242, 238, 252, 254, 256, 258, 260, 262, 264, 266, 268, 284, 286, 288, 294, 234, 344, 346, 1878, 1882, 1926, 1928, 1930, 342, 250, 308, 310, 312, 304, 316, 332, 272, 1912, 1914, 1916, 1918, 1920, 1922, 278, 280, 282, 276, 1886, 1888, 1892, 1894, 1896, 1898, 1900, 1904, 1906, 1908, 1910, 1884, 246, 398, 392, 368, 396, 390, 388, 386, 394, 228, 400, 402, 404, 406, 408, 410, 412, 414, 416, 418, 420, 422, 424, 426, 428, 430, 498, 302, 522, 530, 492, 378, 462, 466, 468, 470, 472, 474, 476, 478, 480, 482, 486, 488, 490, 516, 526, 528, 512, 556, 572, 574, 456, 500, 502, 450, 454, 484],
  [350, 1884, 246, 250, 248, 244, 242, 238, 252, 254, 268, 272, 288, 294, 234, 332, 346, 1882, 1878, 1912, 1914, 1916, 1918, 1920, 1922, 1930, 256, 258, 260, 262, 264, 266, 284, 286, 344, 1926, 1928, 342, 308, 310, 312, 304, 316, 278, 280, 282, 276, 1886, 1888, 1892, 1894, 1896, 1898, 1900, 1904, 1906, 1908, 1910, 398, 392, 368, 396, 390, 388, 386, 394, 228, 400, 402, 404, 406, 408, 410, 412, 414, 416, 418, 420, 422, 424, 426, 428, 430, 498, 302, 522, 530, 492, 378, 462, 466, 468, 470, 472, 474, 476, 478, 480, 482, 486, 488, 490, 516, 526, 528, 512, 556, 572, 574, 456, 500, 502, 450, 454, 484]
]

def rowsAtPart191 : Array (List ℕ) := #[
  [351, 316, 308, 310, 312, 304, 344, 342, 302],
  [1938, 1884, 244, 242, 252, 254, 256, 258, 260, 262, 264, 266, 268, 284, 286, 288, 294, 234, 344, 346, 1878, 1882, 1926, 1928, 1930, 342, 250, 308, 310, 312, 304, 316, 314, 272, 1912, 1914, 1916, 1918, 1920, 1922, 278, 280, 282, 276, 1886, 1888, 1892, 1894, 1896, 1900, 1908, 1910, 248, 246, 398, 392, 368, 396, 390, 388, 386, 394, 228, 400, 402, 404, 406, 408, 410, 412, 414, 416, 418, 420, 422, 424, 426, 428, 430, 302, 522, 530, 378, 462, 466, 468, 470, 472, 474, 476, 478, 480, 482, 486, 488, 516, 526, 528, 512, 556, 572, 574, 456, 500, 502, 450, 454, 484, 452, 1934, 1936],
  [1884, 314, 1882, 1886, 1888, 1892, 1894, 1896, 1900, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1926, 1928, 1930, 244, 242, 252, 254, 256, 258, 260, 262, 264, 266, 268, 284, 286, 288, 294, 234, 344, 346, 342, 250, 308, 310, 312, 304, 316, 1878, 272, 278, 280, 282, 276, 248, 246, 398, 392, 368, 396, 390, 388, 386, 394, 228, 400, 402, 404, 406, 408, 410, 412, 414, 416, 418, 420, 422, 424, 426, 428, 430, 302, 522, 530, 378, 462, 466, 468, 470, 472, 474, 476, 478, 480, 482, 486, 488, 516, 526, 528, 512, 556, 572, 574, 456, 500, 502, 450, 454, 484, 452, 1934, 1936],
  [1885, 1936, 1914, 1916, 1918, 1920, 1922, 1926, 1912, 1878, 1934],
  [1938, 334, 342, 246, 250, 248, 244, 1878, 242, 348, 252, 254, 256, 258, 268, 288, 294, 234, 350, 332, 354, 336, 344, 346, 338, 300, 352, 356, 358, 1882, 1916, 1918, 1920, 1922, 1926, 1928, 1930, 1934, 1936, 280, 282, 284, 286, 278, 1886, 1888, 1892, 1894, 1896, 1900, 1908, 1910, 1912, 1914, 276],
  [1936, 1934, 1916, 1918, 1920, 1922, 1926, 1912, 1882, 1886, 1888, 1878, 1892, 1894, 1896, 1900, 1908, 1910, 1928, 1930, 342, 246, 250, 248, 244, 242, 252, 254, 256, 258, 268, 288, 294, 234, 344, 346, 1914, 280, 282, 284, 286, 278, 276, 260, 262, 264, 266, 308, 310, 312, 304, 316, 272, 398, 392, 368, 396, 390, 388, 386, 394, 228, 400, 402, 404, 406, 408, 410, 412, 414, 416, 418, 420, 422, 424, 426, 428, 430, 302, 522, 530, 378, 462, 466, 468, 470, 472, 474, 476, 478, 480, 482, 486, 488, 516, 526, 528, 512, 556, 572, 574, 456, 500, 502, 450, 454, 484, 452],
  [1937, 1910, 1886, 1888, 1892, 1894, 1896, 1900, 1878, 1908, 1882, 1912, 1914, 1916, 1918, 1920, 1922, 1926, 1928, 1930],
  [1910, 1908, 1886, 1888, 1878, 1892, 1894, 1896, 1900, 1882, 1912, 1914, 1916, 1918, 1920, 1922, 1926, 1928, 1930, 342, 246, 250, 248, 244, 242, 252, 254, 256, 258, 268, 288, 294, 234, 344, 346, 280, 282, 284, 286, 278, 276, 260, 262, 264, 266, 308, 310, 312, 304, 316, 272, 398, 392, 368, 396, 390, 388, 386, 394, 228, 400, 402, 404, 406, 408, 410, 412, 414, 416, 418, 420, 422, 424, 426, 428, 430, 302, 522, 530, 378, 462, 466, 468, 470, 472, 474, 476, 478, 480, 482, 486, 488, 516, 526, 528, 512, 556, 572, 574, 456, 500, 502, 450, 454, 484, 452],
  [1911, 1922, 1914, 1916, 1918, 1920, 1878, 1926, 1912],
  [1921, 1916, 1882, 1912, 1914, 1878, 1930],
  [1917],
  [1914, 1884, 1882, 1880, 1878, 1908, 1910, 1912, 1920, 1930, 1934, 1936, 1938],
  [1884, 1880, 1882, 1908, 1878, 1920, 1930, 1934, 1936, 1938, 1910, 1912],
  [1885],
  [526, 528, 250, 248, 244, 242, 252, 254, 268, 272, 288, 294, 234, 346, 1882, 1878, 1912, 1914, 1918, 1920, 1922, 1930, 256, 258, 260, 262, 264, 266, 284, 286, 344, 1926, 1928, 342, 308, 310, 312, 304, 316, 278, 280, 282, 276, 1886, 1888, 1892, 1894, 1896, 1898, 1900, 1904, 1906, 1908, 1910, 398, 392, 368, 396, 390, 388, 386, 394, 228, 400, 402, 404, 406, 408, 410, 412, 414, 416, 418, 420, 422, 424, 426, 428, 430, 238, 302, 522, 530, 332, 378, 462, 466, 468, 470, 472, 474, 476, 478, 480, 482, 486, 488, 516, 246, 512, 556, 572, 574, 456, 500, 502, 450, 454, 484],
  [315, 350, 238, 246, 250, 248, 244, 270, 242, 1878, 252, 254, 268, 272, 288, 294, 234, 332, 240, 236, 346, 230, 232, 1882, 1912, 1914, 1918, 1920, 1922, 1930, 1932, 1934, 1936, 1938, 1940, 1942],
  [353, 314, 316, 308, 310, 312, 304, 302, 332, 342, 344],
  [527, 574, 246, 248, 314, 452, 254, 250, 252, 260, 262, 264, 266, 268, 258, 278, 280, 282, 284, 286, 234, 294, 302, 308, 256, 312, 276, 310, 342, 344, 346, 368, 316, 392, 398, 288, 394, 460, 228, 400, 402, 404, 406, 408, 410, 412, 420, 422, 424, 426, 428, 430, 378, 390, 232, 522, 454, 442, 456, 376, 486, 488, 490, 438, 458, 516, 512, 556, 432, 572, 1878, 396, 1882, 1886, 1892, 1894, 1896, 1898, 1900, 1926, 1928, 1930],
  [536, 552, 554, 534, 538, 540, 542, 544, 546, 548, 550, 522, 556, 572, 574, 1878, 246, 248, 314, 452, 254, 250, 252, 260, 262, 264, 266, 268, 258, 278, 280, 282, 284, 286, 234, 294, 302, 308, 256, 312, 276, 310, 342, 344, 346, 368, 316, 392, 398, 288, 394, 460, 228, 400, 402, 404, 406, 408, 410, 412, 420, 422, 424, 426, 428, 430, 378, 390, 232, 454, 442, 456, 376, 486, 488, 490, 438, 458, 516, 512, 566, 564, 432, 568, 396, 1882, 1886, 1892, 1894, 1896, 1898, 1900, 1926, 1928, 1930],
  [537, 526, 248, 244, 242, 252, 254, 268, 272, 288, 294, 234, 346, 1882, 1878, 1912, 1914, 1918, 1920, 1922, 1930, 256, 258, 260, 262, 264, 266, 284, 286, 344, 1926, 1928, 342, 308, 310, 312, 304, 316, 278, 280, 282, 276, 1886, 1888, 1892, 1894, 1896, 1898, 1900, 1904, 1906, 1908, 1910, 398, 392, 368, 396, 390, 388, 386, 394, 228, 400, 402, 404, 406, 408, 410, 412, 414, 416, 418, 420, 422, 424, 426, 428, 430, 238, 302, 522, 250, 332, 378, 462, 466, 468, 470, 472, 474, 476, 478, 480, 482, 486, 488, 516, 246, 512, 556, 572, 574, 456, 500, 502, 450, 454, 484]
]

def rowsAtPart192 : Array (List ℕ) := #[
  [529, 536, 522, 556, 572, 574, 1878, 246, 248, 314, 452, 254, 250, 252, 260, 262, 264, 266, 268, 258, 278, 280, 282, 284, 286, 234, 294, 302, 308, 256, 312, 276, 310, 342, 344, 346, 368, 316, 392, 398, 288, 394, 460, 228, 400, 402, 404, 406, 408, 410, 412, 420, 422, 424, 426, 428, 430, 378, 390, 232, 454, 442, 456, 376, 486, 488, 490, 438, 458, 516, 512, 432, 396, 1882, 1886, 1892, 1894, 1896, 1898, 1900, 1926, 1928, 1930],
  [574, 556, 522, 572, 1878, 246, 248, 314, 452, 254, 250, 252, 260, 262, 264, 266, 268, 258, 278, 280, 282, 284, 286, 234, 294, 302, 308, 256, 312, 276, 310, 342, 344, 346, 368, 316, 392, 398, 288, 394, 460, 228, 400, 402, 404, 406, 408, 410, 412, 420, 422, 424, 426, 428, 430, 378, 390, 232, 454, 456, 376, 486, 488, 490, 438, 458, 516, 512, 432, 396, 1882, 1886, 1892, 1894, 1896, 1898, 1900, 1926, 1928, 1930, 244, 242, 272, 1912, 1914, 1918, 1920, 1922, 304, 1888, 1904, 1906, 1908, 1910, 388, 386, 414, 416, 418, 238, 332, 462, 466, 468, 470, 472, 474, 476, 478, 480, 482, 500, 502, 450, 484],
  [575],
  [1906, 1904, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 314, 276, 278, 280, 282, 284, 246, 294, 304, 272, 308, 310, 312, 416, 316, 342, 346, 374, 368, 288, 396, 398, 394, 228, 400, 402, 404, 406, 408, 410, 412, 392, 420, 422, 424, 426, 428, 390, 1882, 1888, 1892, 1894, 1896, 1898, 1900, 1926, 1930, 286, 1886, 1878, 1908, 1912, 1914, 1918, 1920, 1922, 1928, 244, 242, 234, 344, 352, 350, 238, 332],
  [1907, 1908, 1878, 1920, 1930, 1882, 1936, 1910, 1912],
  [1880, 1934, 1914, 1920, 1922, 1926, 1912, 1882, 1886, 1918, 1878, 1892, 1894, 1896, 1900, 1888, 1908, 1928, 1930, 1898],
  [416, 1934, 448, 238, 242, 244, 246, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 272, 294, 302, 304, 342, 346, 368, 392, 288, 396, 398, 394, 234, 228, 378, 402, 404, 406, 408, 410, 412, 390, 400, 442, 432, 486, 490, 492, 494, 496, 498, 500, 502, 1878, 1882, 1886, 1888, 1926, 1930, 438, 314, 276, 278, 280, 282, 284, 308, 310, 312, 316, 420, 422, 424, 426, 428, 1892, 1894, 1896, 1898, 1900, 286, 1908, 1912, 1914, 1918, 1920, 1922, 1928, 344, 332],
  [1934, 1908, 228, 390, 242, 246, 268, 288, 294, 304, 244, 308, 332, 238, 346, 368, 342, 344, 412, 1882, 1888, 1892, 1878, 1912, 1914, 1918, 1920, 1922, 1926, 1928, 1930, 448, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 272, 302, 392, 396, 398, 394, 234, 378, 402, 404, 406, 408, 410, 400, 442, 432, 486, 490, 492, 494, 496, 498, 500, 502, 1886, 438, 314, 276, 278, 280, 282, 284, 310, 312, 316, 420, 422, 424, 426, 428, 1894, 1896, 1898, 1900, 286],
  [1909, 1918, 1926, 1914, 1920, 1922, 1878, 1912],
  [1880, 1934, 1920, 1922, 1926, 1912, 1882, 1886, 1918, 1878, 1892, 1894, 1896, 1900, 1914, 1928, 1930, 1898, 1936],
  [304, 1934, 246, 250, 248, 252, 254, 256, 258, 260, 262, 264, 266, 268, 284, 286, 288, 294, 234, 344, 346, 1878, 232, 1882, 1926, 1928, 1930, 342, 1936, 228, 390, 308, 368, 412, 1892, 1912, 1914, 1918, 1920, 1922, 448, 302, 392, 396, 398, 394, 378, 402, 404, 406, 408, 410, 400, 442, 432, 486, 490, 492, 494, 496, 498, 500, 502, 1886, 438, 314, 276, 278, 280, 282, 310, 312, 316, 420, 422, 424, 426, 428, 1894, 1896, 1898, 1900],
  [1934, 1936, 342, 246, 250, 248, 252, 254, 256, 258, 260, 262, 264, 266, 268, 284, 286, 288, 294, 234, 344, 346, 232, 1882, 1926, 1928, 1930, 1878, 228, 390, 308, 368, 412, 1892, 1912, 1914, 1918, 1920, 1922, 448, 302, 392, 396, 398, 394, 378, 402, 404, 406, 408, 410, 400, 442, 432, 486, 490, 492, 494, 496, 498, 500, 502, 1886, 438, 314, 276, 278, 280, 282, 310, 312, 316, 420, 422, 424, 426, 428, 1894, 1896, 1898, 1900],
  [1919],
  [497],
  [495],
  [459, 438, 1934, 342, 246, 248, 254, 250, 252, 256, 258, 268, 266, 262, 288, 294, 234, 264, 346, 260, 1882, 1926, 1928, 1930, 1878, 228, 390, 344, 368, 412, 1892, 1912, 1914, 1920, 1922, 308, 284, 392, 396, 398, 394, 286, 402, 404, 406, 408, 410, 400, 232, 302, 486, 378, 490, 442, 448, 432, 500, 502, 1886, 1936, 314, 276, 278, 280, 282, 310, 312, 316, 420, 422, 424, 426, 428, 1894, 1896, 1898, 1900],
  [499, 458, 452, 454, 456, 448, 486, 488, 500, 502],
  [438, 432, 454, 456, 448, 486, 488, 500, 502, 1936, 1934, 342, 246, 248, 254, 250, 252, 256, 258, 268, 266, 262, 288, 294, 234, 264, 346, 260, 1882, 1926, 1928, 1930, 1878, 228, 390, 344, 368, 412, 1892, 1912, 1914, 1920, 1922, 308, 284, 392, 396, 398, 394, 286, 402, 404, 406, 408, 410, 400, 232, 302, 378, 490, 442, 452, 1886, 314, 276, 278, 280, 282, 310, 312, 316, 420, 422, 424, 426, 428, 1894, 1896, 1898, 1900],
  [439, 452, 454, 456, 448, 486, 488, 500, 502],
  [485, 452, 456, 448, 486, 488, 500, 502, 1936, 1934, 342, 246, 248, 254, 250, 252, 256, 258, 268, 266, 262, 288, 294, 234, 264, 346, 260, 1882, 1926, 1928, 1930, 1878, 228, 390, 344, 368, 412, 1892, 1912, 1914, 1920, 1922, 308, 284, 392, 396, 398, 394, 286, 402, 404, 406, 408, 410, 400, 232, 302, 378, 490, 454, 1886, 314, 276, 278, 280, 282, 310, 312, 316, 420, 422, 424, 426, 428, 1894, 1896, 1898, 1900]
]

def rowsAtPart193 : Array (List ℕ) := #[
  [433, 452, 456, 454, 448, 484, 486, 488, 500, 502],
  [452, 490, 456, 448, 486, 488, 500, 502, 1936, 1934, 342, 246, 248, 254, 250, 252, 256, 258, 268, 266, 262, 288, 294, 234, 264, 346, 260, 1882, 1926, 1928, 1930, 1878, 228, 390, 344, 368, 412, 1892, 1912, 1914, 1920, 1922, 308, 284, 392, 396, 398, 394, 286, 402, 404, 406, 408, 410, 400, 232, 302, 378, 454, 1886, 314, 276, 278, 280, 282, 310, 312, 316, 420, 422, 424, 426, 428, 1894, 1896, 1898, 1900],
  [490, 454, 1934, 342, 246, 248, 254, 250, 252, 256, 258, 268, 266, 262, 288, 294, 234, 264, 346, 260, 1882, 1926, 1928, 1930, 1878, 228, 390, 344, 368, 412, 1892, 1912, 1914, 1920, 1922, 308, 284, 392, 396, 398, 394, 286, 402, 404, 406, 408, 410, 400, 232, 302, 486, 378, 448, 500, 502, 1886, 314, 276, 278, 280, 282, 310, 312, 316, 420, 422, 424, 426, 428, 1894, 1896, 1898, 1900, 456, 488, 1936],
  [454, 488, 448, 486, 456, 500, 502, 1934, 342, 246, 248, 254, 250, 252, 256, 258, 268, 266, 262, 288, 294, 234, 264, 346, 260, 1882, 1926, 1928, 1930, 1878, 228, 390, 344, 368, 412, 1892, 1912, 1914, 1920, 1922, 308, 284, 392, 396, 398, 394, 286, 402, 404, 406, 408, 410, 400, 232, 302, 378, 1886, 314, 276, 278, 280, 282, 310, 312, 316, 420, 422, 424, 426, 428, 1894, 1896, 1898, 1900, 1936],
  [455, 314, 1934, 342, 246, 248, 254, 250, 252, 256, 258, 268, 266, 262, 288, 294, 234, 264, 346, 260, 1882, 1926, 1928, 1930, 1878, 228, 390, 344, 368, 412, 1892, 1912, 1914, 1920, 1922, 308, 284, 392, 396, 398, 394, 286, 402, 404, 406, 408, 410, 400, 232, 302, 486, 378, 448, 500, 502, 1886, 1936, 276, 278, 280, 282, 310, 312, 316, 420, 422, 424, 426, 428, 1894, 1896, 1898, 1900],
  [489, 438, 1934, 342, 246, 248, 254, 250, 252, 256, 258, 268, 266, 262, 288, 294, 234, 264, 346, 260, 1882, 1926, 1928, 1930, 1878, 228, 390, 344, 368, 412, 1892, 1912, 1914, 1920, 1922, 308, 284, 392, 396, 398, 394, 286, 402, 404, 406, 408, 410, 400, 232, 302, 486, 378, 432, 490, 448, 500, 502, 1886, 1936, 314, 276, 278, 280, 282, 310, 312, 316, 420, 422, 424, 426, 428, 1894, 1896, 1898, 1900],
  [438, 490, 1934, 342, 246, 248, 254, 250, 252, 256, 258, 268, 266, 262, 288, 294, 234, 264, 346, 260, 1882, 1926, 1928, 1930, 1878, 228, 390, 344, 368, 412, 1892, 1912, 1914, 1920, 1922, 308, 284, 392, 396, 398, 394, 286, 402, 404, 406, 408, 410, 400, 232, 302, 486, 378, 432, 1936, 448, 500, 502, 1886, 314, 276, 278, 280, 282, 310, 312, 316, 420, 422, 424, 426, 428, 1894, 1896, 1898, 1900],
  [439],
  [315, 270, 246, 250, 248, 244, 238, 242, 1878, 252, 254, 268, 272, 288, 294, 234, 240, 236, 346, 230, 232, 1882, 1912, 1914, 1920, 1922, 1930, 1932, 1934, 1936, 1938, 1940, 1942],
  [304, 332, 308, 310, 312, 314, 302, 316, 342, 344, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 276, 278, 280, 282, 284, 246, 294, 374, 272, 1906, 346, 1904, 368, 288, 396, 398, 394, 228, 400, 402, 404, 406, 408, 410, 412, 392, 420, 422, 424, 426, 428, 390, 1882, 1888, 1892, 1894, 1896, 1898, 1900, 1926, 1930, 286, 1886, 1878, 1912, 1914, 1920, 1922, 1928, 244, 242, 234, 416, 350, 238],
  [350, 302, 342, 246, 250, 248, 252, 254, 256, 258, 260, 262, 264, 266, 268, 284, 286, 288, 294, 234, 344, 346, 1882, 1926, 1928, 1930, 1934, 1936, 308, 310, 312, 1878, 316, 276, 278, 280, 282, 374, 368, 396, 398, 394, 228, 400, 402, 404, 406, 408, 410, 412, 392, 420, 422, 424, 426, 428, 390, 1892, 1894, 1896, 1898, 1900, 1886, 1912, 1914, 1920, 1922, 416],
  [303, 242, 342, 246, 250, 248, 244, 238, 1878, 230, 252, 254, 256, 258, 260, 262, 264, 266, 268, 284, 286, 288, 294, 234, 236, 344, 346, 240, 232, 1882, 1926, 1928, 1930, 1932, 1934, 1936, 1938],
  [427, 428, 392, 396, 398, 394, 390, 400, 402, 404, 406, 408, 410, 412],
  [425, 378, 392, 412, 396, 398, 394, 390, 400, 402, 404, 406, 408, 410, 374, 416, 428],
  [429, 392, 400, 396, 398, 394, 390, 402, 404, 406, 408, 410],
  [421, 416, 392, 378, 396, 398, 394, 390, 400, 402, 404, 406, 408, 410, 374, 412],
  [279, 228, 234, 248, 246, 250, 252, 254, 256, 258, 260, 262, 264, 266],
  [281, 228, 234, 248, 246, 250, 252, 254, 256, 258, 260, 262, 264, 266],
  [1923, 1920, 1878, 1882, 1930, 1908, 1936, 1934, 1912],
  [1909]
]

def rowsAtPart194 : Array (List ℕ) := #[
  [1929, 1934, 1882, 1920, 1922, 1930, 1878, 1936],
  [1938, 1880, 1878, 1920, 1930, 1882, 1936, 1934, 1912, 1926, 1922],
  [1880, 1934, 1912, 1926, 1882, 1920, 1878, 1922, 1930, 1936],
  [286, 284, 268, 230, 226, 254, 256, 258, 260, 262, 264, 266, 1890, 282, 280, 1878, 278, 228, 1886, 1888, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1910, 1912, 1914, 1920, 1922, 1926, 1928, 1930],
  [287, 268, 228, 230, 226, 254, 256, 258, 260, 262, 264, 266],
  [268, 278, 230, 226, 254, 256, 258, 260, 262, 264, 266, 1890, 282, 280, 1878, 228, 1886, 1888, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1910, 1912, 1914, 1920, 1922, 1926, 1928, 1930],
  [278, 280, 230, 1878, 282, 228, 1886, 1888, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1910, 1912, 1914, 1920, 1922, 1926, 1928, 1930, 226, 254, 256, 258, 260, 262, 264, 266],
  [279, 228, 254, 256, 258, 260, 262, 264, 266],
  [1891, 1930, 1920, 1878, 1912, 1926, 1922],
  [283, 252, 248, 226, 228, 234, 246, 250, 230, 254, 256, 258, 260, 262, 264, 266],
  [1934, 1936, 228, 230, 280, 282, 1886, 1892, 1896, 1894, 1900, 1898, 1912, 1914, 1920, 1922, 1926, 1928, 1930, 226, 254, 256, 258, 260, 262, 264, 266, 1878, 1882],
  [1936, 1882, 1878, 1892, 1894, 1896, 1898, 1900, 1886, 1912, 1914, 1920, 1922, 1926, 1928, 1930, 228, 230, 280, 282, 226, 254, 256, 258, 260, 262, 264, 266],
  [1882, 1898, 1892, 1894, 1896, 1886, 1900, 1878, 1912, 1914, 1920, 1922, 1926, 1928, 1930, 228, 230, 280, 282, 226, 254, 256, 258, 260, 262, 264, 266],
  [1883, 1914, 1926, 1920, 1878, 1922, 1912],
  [281, 248, 228, 254, 256, 258, 260, 262, 264, 266],
  [1934, 282, 228, 280, 230, 1878, 1912, 1914, 1920, 1922, 1926, 1930, 226, 254, 256, 258, 260, 262, 264, 266, 1936],
  [1935, 1906, 1878, 1912, 1914, 1920, 1922, 1926, 1930],
  [230, 1936, 226, 228, 254, 256, 258, 260, 262, 264, 266, 1878, 1912, 1914, 1920, 1922, 1926, 1930, 248],
  [1936, 1914, 260, 262, 264, 266, 256, 226, 286, 254, 1878, 228, 1912, 258, 1920, 1922, 1926, 1930, 248],
  [1915]
]

def rowsAtPart195 : Array (List ℕ) := #[
  [248, 226, 228, 254, 256, 258, 260, 262, 264, 266, 1878, 1912, 1920, 1922, 1926, 1930, 1936],
  [249, 278, 1878, 1886, 1888, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1912, 1920, 1922, 1926, 1928, 1930],
  [423, 416, 392, 378, 396, 398, 394, 390, 400, 402, 404, 406, 408, 410, 374, 412],
  [316, 310, 308, 312, 344, 342, 422, 254, 256, 258, 260, 262, 264, 266, 424, 288, 294, 346, 1882, 1926, 1930, 1934, 1936, 1878, 368, 396, 398, 394, 228, 400, 402, 404, 406, 408, 410, 412, 392, 420, 374, 390, 1912, 1920, 1922, 416],
  [317, 344, 342, 246, 250, 248, 244, 238, 242, 230, 252, 254, 256, 258, 260, 262, 264, 266, 268, 284, 286, 288, 294, 234, 236, 1878, 346, 240, 232, 1882, 1926, 1928, 1930, 1932, 1934, 1936, 1938],
  [348, 300, 314, 342, 246, 250, 248, 244, 240, 242, 238, 252, 254, 256, 258, 260, 262, 264, 266, 268, 284, 286, 288, 294, 234, 236, 344, 346, 230, 350, 1878, 352, 232, 1882, 1926, 1928, 1930, 1932, 1934, 1936, 1938],
  [349, 352, 230, 246, 332, 250, 1878, 248, 244, 240, 242, 238, 252, 254, 268, 270, 272, 288, 294, 234, 236, 346, 350, 316, 232, 1882, 1912, 1920, 1922, 1930, 1932, 1934, 1936, 1938, 1940, 1942],
  [352, 350, 256, 258, 260, 262, 264, 266, 294, 374, 342, 346, 368, 288, 396, 398, 394, 228, 400, 402, 404, 406, 408, 410, 412, 392, 420, 422, 424, 390, 1882, 1926, 1930, 1878, 1912, 1920, 1922, 344, 416, 254, 1934, 1936],
  [350, 344, 342, 256, 258, 260, 262, 264, 266, 294, 374, 346, 368, 288, 396, 398, 394, 228, 400, 402, 404, 406, 408, 410, 412, 392, 420, 422, 424, 390, 1882, 1926, 1930, 1878, 1912, 1920, 1922, 416, 254, 1934, 1936],
  [344, 342, 256, 258, 260, 262, 264, 266, 294, 374, 346, 368, 288, 396, 398, 394, 228, 400, 402, 404, 406, 408, 410, 412, 392, 420, 422, 424, 390, 1882, 1926, 1930, 1878, 1912, 1920, 1922, 416, 254, 1934, 1936],
  [307, 344, 246, 250, 248, 244, 240, 242, 238, 252, 254, 256, 258, 260, 262, 264, 266, 268, 284, 286, 288, 294, 234, 236, 230, 1878, 232, 1882, 1926, 1928, 1930, 1932, 1934, 1936, 1938],
  [295],
  [300, 236, 304, 316, 308, 310, 312, 314, 342, 344, 246, 250, 248, 244, 242, 238, 252, 254, 256, 258, 260, 262, 264, 266, 268, 284, 286, 288, 234, 240, 306, 346, 230, 1878, 232, 1882, 1926, 1928, 1930, 1932, 1934, 1936, 1938],
  [1921],
  [425, 416, 412, 396, 398, 394, 390, 400, 402, 404, 406, 408, 410, 392, 374],
  [369, 416, 392, 396, 398, 394, 390, 400, 402, 404, 406, 408, 410, 374, 412],
  [378, 416, 1912, 256, 258, 262, 266, 264, 344, 260, 288, 346, 394, 228, 400, 398, 402, 406, 408, 410, 404, 392, 396, 412, 374, 390, 1882, 1930, 1878, 1926, 342, 254, 1934, 1936],
  [304, 312, 228, 390, 288, 374, 384, 388, 308, 346, 368, 342, 344, 386, 382, 412, 1882, 1912, 1926, 1930, 1934, 1936, 1878, 310, 254, 256, 258, 260, 262, 264, 266],
  [305, 246, 342, 344, 250, 248, 244, 314, 242, 238, 252, 254, 256, 258, 260, 262, 264, 266, 268, 284, 286, 288, 234, 240, 236, 346, 230, 1878, 232, 1882, 1926, 1928, 1930, 1932, 1934, 1936, 1938],
  [353]
]

def rowsAtPart196 : Array (List ℕ) := #[
  [228, 350, 1878, 314, 304, 254, 288, 346, 1912, 1882, 1930, 1934, 1936, 342, 256, 258, 260, 262, 264, 266, 344, 1926, 300],
  [229, 1938, 256, 258, 266, 1878, 1934, 1936, 254, 1940, 1942],
  [417, 308, 288, 390, 374, 304, 312, 346, 368, 342, 344, 412, 1882, 1912, 1926, 1930, 1934, 1936, 1878, 310, 254, 256, 258, 260, 262, 264, 266],
  [385, 394, 256, 258, 262, 266, 264, 344, 260, 288, 346, 416, 1912, 412, 374, 390, 1882, 1930, 1878, 1926, 342, 254, 1934, 1936],
  [386, 388, 256, 258, 262, 266, 264, 344, 260, 288, 346, 412, 374, 390, 1882, 1930, 1878, 1926, 342, 254, 1934, 1936, 304, 308, 312, 368, 1912, 310, 320, 322, 324, 326, 328, 330, 332, 334, 336, 348, 350, 354, 356, 358],
  [387, 416, 256, 258, 262, 266, 264, 344, 260, 288, 346, 1912, 412, 374, 390, 1882, 1930, 1878, 1926, 342, 254, 1934, 1936],
  [350, 332, 256, 258, 262, 266, 264, 344, 260, 288, 346, 412, 374, 390, 1882, 1930, 1878, 1926, 342, 254, 1934, 1936, 304, 368, 1912, 314],
  [351],
  [489, 448, 254, 256, 258, 266, 262, 288, 264, 346, 260, 1882, 1926, 1930, 1878, 228, 390, 344, 1934, 412, 1912, 368, 392, 396, 398, 394, 402, 404, 406, 408, 410, 400, 308, 378, 486, 342, 500, 502, 1936, 310, 312, 420, 422, 424, 426, 428],
  [448, 500, 254, 256, 258, 266, 262, 264, 422, 288, 260, 1878, 346, 1882, 1926, 1930, 342, 1936, 228, 390, 344, 368, 412, 1912, 392, 396, 398, 394, 402, 404, 406, 408, 410, 400, 378, 308, 304, 486, 1934, 502, 310, 312, 420, 424, 426, 428],
  [513],
  [557],
  [517, 508, 526, 522, 528, 530, 572],
  [501, 442, 386, 246, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 242, 244, 272, 276, 282, 284, 286, 392, 302, 388, 308, 310, 312, 368, 304, 288, 396, 270, 274, 394, 234, 228, 400, 402, 404, 406, 408, 410, 412, 414, 416, 418, 420, 422, 424, 430, 390, 398, 448, 378, 432, 1878, 1882, 1886, 1888, 1892, 1894, 1896],
  [442, 432, 386, 246, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 242, 244, 272, 276, 282, 284, 286, 392, 302, 388, 308, 310, 312, 368, 304, 288, 396, 270, 274, 394, 234, 228, 400, 402, 404, 406, 408, 410, 412, 414, 416, 418, 420, 422, 424, 430, 390, 398, 448, 378, 1878, 1882, 1886, 1888, 1892, 1894, 1896, 346, 1926, 1930, 342, 1936, 344, 1912, 486, 1934],
  [443],
  [1935, 1926, 1878, 1892, 1882, 1912, 1886, 1930],
  [1937, 1888, 1882, 1892, 1894, 1896, 1886, 1878, 1912, 1926, 1930],
  [1927],
  [311, 238, 1878, 246, 250, 248, 244, 242, 252, 254, 268, 270, 272, 288, 234, 240, 236, 230, 232, 1882, 1912, 1930, 1934, 1936]
]

def rowsAtPart197 : Array (List ℕ) := #[
  [345, 346, 238, 246, 250, 248, 244, 242, 252, 254, 268, 270, 272, 288, 234, 240, 236, 1878, 230, 232, 1882, 1912, 1930, 1934, 1936],
  [304, 300, 308, 332, 1878, 254, 288, 346, 1882, 1912, 1930, 1934, 1936, 256, 258, 260, 262, 264, 266, 228],
  [305, 314, 344, 250, 248, 244, 246, 242, 238, 252, 254, 256, 258, 260, 262, 264, 266, 268, 284, 286, 288, 234, 240, 236, 346, 230, 1878, 232, 1882, 1928, 1930, 1932, 1934, 1936, 1938],
  [261, 266, 256, 258, 254, 1878, 1934, 1936, 1938, 1940, 1942],
  [347, 300, 310, 314, 308, 304, 344, 332],
  [265, 270, 248, 230, 232, 244, 238, 242, 246, 250, 252, 254, 256, 258, 266, 268, 234, 272, 240, 1878, 236, 1934, 1936, 1938, 1940, 1942],
  [231, 268, 258, 260, 266, 1902, 1890, 256, 254, 1878, 1886, 1892, 1894, 1896, 1898, 1900, 1888, 1904, 1906],
  [263, 1928, 1902, 1930, 1878, 1886, 1892, 1894, 1896, 1898, 1900, 1888, 1906, 1912, 1922, 1904],
  [256, 258, 1886, 1898, 1892, 1894, 1896, 1888, 1900, 1904, 1906, 1912, 1922, 1928, 1930, 226, 254, 1878, 264, 266, 1936, 1934, 1938, 1940, 1942],
  [258, 266, 230, 254, 264, 272, 268, 226, 1878, 1912, 1934, 1936, 1938, 1940, 1942, 1886, 1898, 1892, 1894, 1896, 1888, 1900, 1904, 1906, 1922, 1928, 1930],
  [259, 230, 1902, 272, 226, 1878, 1886, 1892, 1894, 1896, 1898, 1900, 1888, 1904, 1906, 1912, 1922, 1928, 1930],
  [230, 254, 226, 1878, 1886, 1892, 1894, 1896, 1898, 1900, 1888, 1904, 1906, 1912, 1922, 1928, 1930, 272, 264, 268, 1934, 1936, 1938, 1940, 1942],
  [255, 1902, 1930, 1928, 1878, 1886, 1892, 1894, 1896, 1898, 1900, 1888, 1904, 1906, 1912, 1922],
  [269, 278, 272, 230, 1878, 228, 1886, 1888, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1912, 1922, 1928, 1930],
  [278, 228, 272, 1878, 1934, 1936, 1938, 1940, 1942, 1886, 1892, 1894, 1896, 1898, 1900, 1888, 1904, 1906, 1912, 1922, 1928, 1930, 226, 230],
  [228, 230, 1878, 1934, 1936, 1938, 1940, 1942, 1886, 1892, 1894, 1896, 1898, 1900, 1888, 1904, 1906, 1912, 1922, 1928, 1930, 226, 272],
  [230, 272, 1878, 1934, 1936, 1940, 1942, 1886, 1892, 1894, 1896, 1898, 1900, 1888, 1904, 1906, 1912, 1922, 1928, 1930, 226, 1938],
  [231, 1902, 1890, 1906, 1878, 1886, 1892, 1894, 1896, 1898, 1900, 1888, 1904],
  [301, 304, 288, 390, 382, 308, 388, 374, 368, 344, 384, 386, 412, 1882, 1912, 1930, 1934, 1936, 1878, 310, 256, 258, 264, 266],
  [346, 304, 308, 288, 1882, 1912, 1930, 1934, 1936, 256, 258, 1878, 300, 266, 344, 272]
]

def rowsAtPart198 : Array (List ℕ) := #[
  [304, 344, 308, 288, 1882, 1912, 1930, 1934, 1936, 256, 258, 1878, 266, 272, 390, 382, 388, 374, 368, 384, 386, 412],
  [345, 288, 272, 1878, 1882, 1912, 1930, 1934, 1936],
  [487, 448, 378, 386, 246, 248, 252, 254, 256, 258, 260, 262, 264, 266, 268, 242, 250, 272, 276, 278, 280, 282, 284, 286, 392, 302, 388, 308, 310, 312, 368, 304, 288, 396, 270, 274, 394, 234, 228, 400, 402, 404, 406, 408, 410, 412, 414, 416, 418, 420, 422, 424, 426, 428, 430, 390, 398, 244, 1878, 1882, 1886, 1888, 1892, 1894, 1896],
  [448, 500, 256, 258, 266, 308, 368, 288, 412, 390, 1878, 1882, 346, 1930, 1936, 1912, 1934, 272],
  [572, 522, 526, 528, 1878, 452, 246, 248, 254, 250, 252, 260, 262, 264, 266, 268, 258, 278, 280, 282, 284, 286, 234, 302, 308, 256, 312, 276, 310, 342, 344, 346, 368, 316, 392, 398, 288, 394, 244, 228, 400, 402, 404, 406, 408, 410, 412, 420, 422, 424, 426, 428, 430, 378, 390, 314, 454, 456, 232, 486, 488, 490, 376, 458, 432, 396, 1882, 1886, 1892, 1894, 1896, 1898, 1900, 1928, 1930, 460, 242, 272, 1912, 1922, 304, 1888, 1904, 1906, 388, 386, 414, 416, 418, 238, 332, 462, 466, 468, 470, 472, 474, 476, 478, 480, 482, 500, 502, 450, 484],
  [522, 526, 528, 1878, 452, 246, 248, 254, 250, 252, 260, 262, 264, 266, 268, 258, 278, 280, 282, 284, 286, 234, 302, 308, 256, 312, 276, 310, 342, 344, 346, 368, 316, 392, 398, 288, 394, 244, 228, 400, 402, 404, 406, 408, 410, 412, 420, 422, 424, 426, 428, 430, 378, 390, 314, 454, 456, 232, 486, 488, 490, 376, 458, 432, 396, 1882, 1886, 1892, 1894, 1896, 1898, 1900, 1928, 1930, 460, 242, 272, 1912, 1922, 304, 1888, 1904, 1906, 388, 386, 414, 416, 418, 238, 332, 462, 466, 468, 470, 472, 474, 476, 478, 480, 482, 500, 502, 450, 484],
  [577],
  [583],
  [517],
  [1889],
  [1913, 1934, 1882, 1922, 1930, 1878, 1936],
  [419, 414, 392, 416, 396, 386, 388, 398, 394, 390, 402, 404, 406, 408, 410, 400],
  [431, 378, 392, 414, 396, 386, 388, 398, 394, 390, 402, 404, 406, 408, 410, 400, 416],
  [433],
  [303, 236, 246, 250, 248, 284, 244, 1878, 238, 252, 254, 256, 258, 260, 262, 264, 266, 268, 242, 286, 230, 288, 234, 344, 240, 232, 1882, 1928, 1930, 1932, 1934, 1936, 1938],
  [1934, 448, 308, 304, 256, 258, 266, 368, 288, 412, 390, 1878, 1882, 310, 1930, 1936, 272, 246, 248, 250, 252, 254, 260, 262, 264, 268, 242, 244, 276, 282, 284, 286, 392, 388, 312, 396, 394, 228, 400, 402, 404, 406, 408, 410, 414, 416, 420, 422, 424, 398, 386, 378, 1892, 1894, 1896, 1922],
  [347],
  [1937, 1922, 1892, 1894, 1896, 1878, 1912, 1882, 1928, 1930],
  [522, 490, 248, 254, 246, 252, 260, 250, 264, 266, 268, 258, 262, 280, 284, 286, 282, 1878, 308, 256, 312, 276, 310, 234, 344, 302, 368, 452, 392, 398, 288, 394, 244, 228, 400, 402, 404, 406, 408, 410, 412, 420, 422, 424, 378, 390, 314, 454, 456, 232, 486, 316, 342, 376, 458, 488, 396, 1882, 1886, 1892, 1894, 1896, 1898, 1900, 1928, 1930, 460, 242, 272, 1912, 1922, 304, 1904, 388, 386, 414, 416, 238, 332, 462, 466, 468, 470, 472, 474, 476, 478, 480, 482, 500, 502, 450, 484],
  [591, 598, 622, 632, 600, 608, 604, 626, 630, 610, 606, 614, 618, 612, 616, 624, 596, 620]
]

def rowsAtPart199 : Array (List ℕ) := #[
  [598, 600, 622, 632, 608, 604, 626, 630, 610, 606, 614, 618, 612, 616, 624, 596, 620, 246, 248, 250, 254, 252, 258, 260, 242, 264, 266, 268, 256, 244, 272, 262, 280, 282, 284, 286, 276, 302, 392, 308, 310, 312, 368, 270, 288, 396, 388, 386, 394, 232, 228, 400, 402, 404, 406, 408, 410, 412, 414, 416, 420, 422, 424, 430, 390, 398, 456, 274, 452, 454, 306, 376, 450, 532, 538, 540, 542, 544, 546, 548, 550, 552, 536, 560, 562, 564, 566, 568, 570, 572, 554, 558, 530, 534, 1878, 1882, 1886, 1890, 1892, 1894, 1896],
  [599, 612, 228, 268, 284, 286, 450, 462, 302, 308, 316, 318, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 342, 344, 348, 354, 368, 376, 240, 242, 386, 412, 428, 430, 382, 384, 306, 452, 238, 464, 466, 468, 470, 472, 474, 476, 478, 480, 482, 486, 488, 490, 492, 498, 460, 526, 530, 572, 528, 626, 630, 596, 604, 606, 608, 610, 288, 614, 616, 618, 620, 622, 624, 232, 632, 1878, 1882, 1892, 1912, 1922, 1928, 1930, 1934, 1936],
  [612, 624, 450, 462, 302, 308, 316, 318, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 342, 344, 348, 354, 368, 376, 386, 412, 430, 382, 384, 452, 464, 466, 468, 470, 472, 474, 476, 478, 480, 482, 486, 488, 490, 492, 498, 460, 526, 530, 572, 528, 626, 630, 596, 604, 606, 608, 610, 614, 616, 618, 620, 622, 288, 632, 1878, 1882, 1892, 1912, 1922, 1928, 1930, 1934, 258, 264, 266, 256, 392, 310, 312, 396, 388, 394, 400, 402, 404, 406, 408, 410, 414, 416, 420, 422, 424, 390, 398, 456, 454, 532, 538, 540, 542, 544, 546, 548, 550, 552, 536, 560, 562, 564, 566, 568, 570, 554, 558, 534, 1894, 1896],
  [613, 596, 248, 250, 254, 252, 258, 260, 242, 264, 266, 268, 256, 244, 272, 262, 280, 282, 284, 286, 276, 302, 392, 308, 310, 312, 368, 270, 288, 396, 388, 386, 394, 232, 228, 400, 402, 404, 406, 408, 410, 412, 414, 416, 420, 422, 424, 430, 390, 398, 456, 274, 452, 454, 306, 376, 450, 532, 538, 540, 542, 544, 546, 548, 550, 552, 536, 560, 562, 564, 566, 568, 570, 572, 554, 558, 530, 534, 246, 1878, 1882, 1886, 1890, 1892, 1894, 1896],
  [600, 590, 632, 596, 246, 248, 250, 254, 252, 258, 260, 242, 264, 266, 268, 256, 244, 272, 262, 280, 282, 284, 286, 276, 302, 392, 308, 310, 312, 368, 270, 288, 396, 388, 386, 394, 232, 228, 400, 402, 404, 406, 408, 410, 412, 414, 416, 420, 422, 424, 430, 390, 398, 456, 274, 452, 454, 306, 376, 450, 532, 538, 540, 542, 544, 546, 548, 550, 552, 536, 560, 562, 564, 566, 568, 570, 572, 554, 558, 530, 534, 1878, 1882, 1886, 1890, 1892, 1894, 1896, 598],
  [601, 596, 462, 302, 308, 316, 318, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 342, 344, 348, 354, 368, 376, 386, 412, 430, 382, 384, 452, 464, 466, 468, 470, 472, 474, 476, 478, 480, 482, 486, 488, 490, 492, 498, 460, 526, 530, 572, 528, 450, 288, 632, 1878, 1882, 1892, 1912, 1922, 1928, 1930, 1934, 258, 264, 266, 256, 392, 310, 312, 396, 388, 394, 400, 402, 404, 406, 408, 410, 414, 416, 420, 422, 424, 390, 398, 456, 454, 532, 538, 540, 542, 544, 546, 548, 550, 552, 536, 560, 562, 564, 566, 568, 570, 554, 558, 534, 1894, 1896],
  [598, 600, 632, 596, 246, 248, 250, 254, 252, 258, 260, 242, 264, 266, 268, 256, 244, 272, 262, 280, 282, 284, 286, 276, 302, 392, 308, 310, 312, 368, 270, 288, 396, 388, 386, 394, 232, 228, 400, 402, 404, 406, 408, 410, 412, 414, 416, 420, 422, 424, 430, 390, 398, 456, 274, 452, 454, 306, 376, 450, 532, 538, 540, 542, 544, 546, 548, 550, 552, 536, 560, 562, 564, 566, 568, 570, 572, 554, 558, 530, 534, 1878, 1882, 1886, 1890, 1892, 1894, 1896],
  [596, 632, 462, 302, 308, 316, 318, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 342, 344, 348, 354, 368, 376, 386, 412, 430, 382, 384, 452, 464, 466, 468, 470, 472, 474, 476, 478, 480, 482, 486, 488, 490, 492, 498, 460, 526, 530, 572, 528, 288, 450, 1878, 1882, 1892, 1912, 1922, 1928, 1930, 1934, 258, 264, 266, 256, 392, 310, 312, 396, 388, 394, 400, 402, 404, 406, 408, 410, 414, 416, 420, 422, 424, 390, 398, 456, 454, 532, 538, 540, 542, 544, 546, 548, 550, 552, 536, 560, 562, 564, 566, 568, 570, 554, 558, 534, 1894, 1896],
  [701, 672, 676, 678, 686, 688, 690, 692, 702, 716],
  [727, 788, 748, 750, 752, 754, 756, 758, 760, 762, 764, 766, 768, 770, 774, 776, 746, 790],
  [788, 784, 748, 750, 752, 754, 756, 758, 760, 762, 764, 766, 768, 770, 774, 776, 790, 288, 228, 268, 460, 302, 306, 310, 316, 318, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 342, 344, 348, 354, 356, 358, 368, 376, 380, 240, 386, 242, 412, 384, 454, 236, 462, 464, 466, 468, 470, 472, 474, 476, 478, 480, 482, 486, 488, 490, 492, 498, 500, 502, 450, 528, 530, 590, 630, 598, 586, 604, 606, 608, 610, 612, 614, 616, 618, 620, 622, 624, 232, 632, 634, 636, 638, 640, 642, 644, 646, 524, 626, 660, 664, 656, 672, 720, 700, 730, 734, 738, 674, 778, 780, 782, 746, 800, 804, 808, 812, 818, 1878, 1882, 1894, 1912, 1922, 1928, 1930, 1934, 1936],
  [789, 752, 748, 750, 746, 754, 756, 758, 760, 762, 774, 776, 1822, 1826, 1828, 1830, 1832, 1834, 1836, 1838, 1840, 1842, 1854, 1856],
  [722, 744, 746, 776, 774, 1822, 1826, 1854, 1856, 748, 750, 752, 754, 756, 758, 760, 762, 1828, 1830, 1832, 1834, 1836, 1838, 1840, 1842],
  [753, 746, 774, 776, 1822, 1826, 1854, 1856],
  [675, 672, 700, 702, 1820, 1822, 1854, 1856],
  [701],
  [801],
  [805],
  [1821],
  [279]
]

def rowsAtPart200 : Array (List ℕ) := #[
  [1913],
  [413],
  [763, 722, 746, 776, 774, 1822, 1826, 1854, 1856],
  [744, 788, 774, 1822, 776, 1854, 1856, 1828, 722, 1826, 1830, 1832, 1834, 1836, 1838, 1840, 1842, 746],
  [661, 1822, 1854, 1856],
  [597, 612, 268, 228, 242, 238, 272, 240, 316, 318, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 288, 354, 356, 358, 386, 302, 348, 306, 368, 384, 414, 416, 382, 376, 380, 236, 270, 466, 468, 470, 472, 474, 476, 478, 480, 482, 490, 492, 498, 500, 502, 460, 450, 462, 464, 530, 558, 560, 524, 528, 670, 704, 1878, 526, 660, 656, 672, 674, 702, 664, 232, 1882, 1930, 1934, 1936],
  [596, 392, 248, 250, 254, 252, 258, 260, 262, 264, 266, 268, 256, 244, 272, 276, 282, 284, 286, 246, 302, 270, 308, 310, 312, 368, 274, 288, 396, 388, 386, 394, 232, 228, 400, 402, 404, 406, 408, 410, 414, 416, 418, 420, 422, 424, 426, 428, 430, 390, 398, 456, 450, 452, 454, 306, 376, 532, 534, 538, 540, 542, 544, 546, 548, 550, 552, 536, 560, 562, 564, 566, 568, 570, 572, 554, 558, 530, 242, 1878, 1882, 1886, 1892, 1894, 1896, 382, 462, 316, 318, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 342, 344, 354, 348, 526, 384, 464, 466, 468, 470, 472, 474, 476, 478, 480, 482, 486, 488, 490, 492, 498, 460, 528, 1922, 1928, 1930, 1934],
  [704, 670, 228, 242, 238, 272, 240, 316, 318, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 288, 354, 356, 358, 386, 302, 348, 306, 368, 384, 414, 416, 382, 376, 380, 236, 270, 466, 468, 470, 472, 474, 476, 478, 480, 482, 490, 492, 498, 500, 502, 460, 450, 462, 464, 530, 558, 560, 524, 528, 597, 1878, 526, 268, 672, 702, 232, 1882, 1930, 1934, 1936, 1822, 1854, 1856],
  [670, 702, 238, 288, 458, 280, 284, 286, 276, 302, 306, 312, 314, 316, 318, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 342, 344, 368, 376, 380, 282, 268, 420, 422, 424, 426, 428, 430, 382, 456, 236, 460, 462, 464, 466, 468, 470, 472, 474, 476, 478, 480, 482, 486, 488, 490, 450, 526, 564, 566, 568, 570, 572, 232, 524, 1878, 1882, 1930, 242, 272, 240, 354, 356, 358, 386, 348, 384, 414, 416, 270, 492, 498, 500, 502, 530, 558, 560, 528, 597, 672, 228, 1934, 1936, 1822, 1854, 1856],
  [809],
  [813, 834, 832, 822, 828, 826, 818, 860, 838, 830, 836, 842, 820, 840, 824],
  [745, 788, 644, 660, 674, 812, 288, 228, 268, 460, 302, 306, 316, 318, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 342, 344, 656, 368, 376, 380, 664, 386, 310, 358, 356, 236, 462, 464, 466, 468, 470, 472, 474, 476, 478, 480, 482, 486, 488, 490, 454, 348, 354, 242, 450, 528, 530, 590, 630, 598, 586, 604, 606, 608, 610, 612, 614, 616, 618, 620, 622, 624, 232, 632, 634, 384, 492, 502, 498, 500, 240, 524, 626, 646, 672, 640, 638, 642, 636, 818, 1878, 1882, 1930, 1934, 1936],
  [1827],
  [723, 762, 752, 788, 774, 776, 288, 228, 268, 460, 302, 306, 310, 316, 318, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 342, 344, 348, 354, 356, 358, 368, 376, 380, 240, 386, 242, 384, 454, 236, 462, 464, 466, 468, 470, 472, 474, 476, 478, 480, 482, 486, 488, 490, 492, 498, 500, 502, 450, 528, 530, 590, 630, 598, 586, 604, 606, 608, 610, 612, 614, 616, 618, 620, 622, 624, 232, 632, 634, 636, 638, 640, 642, 644, 646, 524, 626, 660, 664, 656, 672, 674, 746, 812, 818, 1878, 1882, 1930, 1934, 1936],
  [762, 746, 774, 776, 788, 1822, 1854, 1856, 288, 228, 268, 460, 302, 306, 310, 316, 318, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 342, 344, 348, 354, 356, 358, 368, 376, 380, 240, 386, 242, 384, 454, 236, 462, 464, 466, 468, 470, 472, 474, 476, 478, 480, 482, 486, 488, 490, 492, 498, 500, 502, 450, 528, 530, 590, 630, 598, 586, 604, 606, 608, 610, 612, 614, 616, 618, 620, 622, 624, 232, 632, 634, 636, 638, 640, 642, 644, 646, 524, 626, 660, 664, 656, 672, 674, 812, 1878, 1882, 1930, 1934, 1936],
  [746, 776, 774, 1822, 1854, 1856, 788, 288, 228, 268, 460, 302, 306, 310, 316, 318, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 342, 344, 348, 354, 356, 358, 368, 376, 380, 240, 386, 242, 384, 454, 236, 462, 464, 466, 468, 470, 472, 474, 476, 478, 480, 482, 486, 488, 490, 492, 498, 500, 502, 450, 528, 530, 590, 630, 598, 586, 604, 606, 608, 610, 612, 614, 616, 618, 620, 622, 624, 232, 632, 634, 636, 638, 640, 642, 644, 646, 524, 626, 660, 664, 656, 672, 674, 812, 1878, 1882, 1930, 1934, 1936],
  [776, 774, 268, 228, 302, 316, 306, 320, 318, 326, 328, 330, 332, 334, 336, 338, 460, 344, 324, 322, 590, 644, 368, 376, 380, 660, 386, 310, 358, 356, 236, 462, 464, 466, 468, 470, 472, 474, 476, 478, 480, 482, 342, 488, 490, 454, 348, 354, 242, 450, 528, 530, 664, 630, 598, 586, 604, 606, 608, 610, 612, 614, 616, 618, 620, 622, 624, 232, 632, 634, 384, 492, 502, 498, 500, 240, 486, 626, 646, 524, 656, 674, 812, 672, 288, 788, 640, 638, 642, 636, 1878, 1882, 1930, 1934, 1936, 1822, 1854, 1856],
  [391, 272, 236, 240, 242, 268, 320, 316, 368, 382, 232, 318, 348, 354, 358, 416, 288, 356, 384, 386, 376, 228, 414, 380, 1878, 1882, 1930, 1934, 1936],
  [702, 1822, 272, 236, 302, 316, 354, 358, 368, 306, 380, 288, 232, 228, 414, 416, 356, 376, 460, 498, 500, 502, 450, 524, 586, 604, 590, 660, 664, 744, 656, 786, 790, 720, 730, 734, 738, 746, 748, 726, 788, 1882, 1930, 472, 344, 242, 1878, 386, 342, 474, 476, 478, 480, 482, 486, 488, 470, 462, 466, 530, 528, 468, 1934, 1936, 332, 318, 320, 322, 324, 326, 328, 330, 334, 336, 338, 382, 464, 490, 240, 348, 384, 492, 597, 672, 268, 1854, 1856],
  [703, 238, 228, 288, 458, 280, 284, 286, 276, 302, 306, 312, 314, 316, 318, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 342, 344, 368, 376, 380, 282, 268, 420, 422, 424, 426, 428, 430, 382, 456, 236, 460, 462, 464, 466, 468, 470, 472, 474, 476, 478, 480, 482, 486, 488, 490, 450, 526, 564, 566, 568, 570, 572, 626, 630, 590, 600, 602, 604, 606, 608, 610, 612, 614, 616, 618, 620, 622, 624, 232, 632, 634, 524, 586, 660, 664, 656, 1878, 1882, 1886, 1896, 1898, 1900, 1902, 1904, 1906, 1922, 1928, 1930]
]

def rowsAtPart201 : Array (List ℕ) := #[
  [1823],
  [417, 308, 288, 304, 312, 368, 342, 344, 1882, 1930, 1934, 1936, 1878, 310, 256, 258, 260, 264, 266],
  [281],
  [1937],
  [391, 318, 320, 242, 268, 236, 240, 368, 232, 316, 348, 354, 358, 272, 288, 356, 228, 416, 1878, 1882, 1930, 1934],
  [787],
  [719, 670, 228, 242, 560, 238, 240, 316, 318, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 288, 354, 356, 358, 386, 302, 348, 306, 368, 384, 272, 416, 382, 376, 380, 236, 270, 466, 468, 470, 472, 474, 476, 478, 480, 482, 490, 492, 498, 500, 502, 460, 450, 462, 464, 530, 672, 414, 524, 528, 597, 1878, 526, 660, 664, 558, 268, 702, 656, 232, 1882, 1930, 1934],
  [670, 714, 228, 242, 560, 238, 240, 316, 318, 320, 332, 288, 354, 356, 358, 386, 302, 348, 306, 368, 384, 272, 416, 382, 376, 380, 236, 466, 468, 470, 472, 474, 476, 478, 480, 482, 490, 492, 498, 500, 502, 460, 450, 462, 464, 530, 672, 414, 524, 528, 597, 1878, 526, 660, 664, 558, 656, 232, 1882, 1930, 458, 284, 286, 312, 314, 342, 344, 420, 422, 424, 426, 428, 430, 456, 486, 488, 564, 566, 568, 570, 572, 708, 712, 268, 716, 1922],
  [675, 490, 670, 242, 238, 240, 316, 318, 320, 332, 288, 354, 356, 358, 386, 302, 348, 306, 368, 384, 272, 416, 382, 376, 380, 236, 466, 468, 470, 472, 474, 476, 478, 480, 482, 228, 492, 498, 500, 502, 460, 450, 462, 464, 530, 672, 414, 524, 528, 597, 1878, 526, 660, 664, 558, 656, 232, 1882, 1930, 458, 284, 286, 312, 314, 342, 344, 420, 422, 424, 426, 428, 430, 456, 486, 488, 564, 566, 568, 570, 572, 560, 268, 1922],
  [336, 328, 670, 316, 318, 320, 332, 288, 354, 356, 358, 386, 302, 348, 306, 368, 384, 272, 416, 382, 376, 380, 236, 466, 468, 470, 472, 474, 476, 478, 480, 482, 498, 500, 502, 460, 450, 462, 672, 414, 524, 1878, 660, 664, 656, 232, 1882, 1930, 268, 228, 330, 334, 338, 702, 1934],
  [342, 1934, 670, 288, 302, 306, 316, 318, 320, 332, 368, 376, 380, 268, 382, 236, 460, 450, 232, 524, 660, 664, 656, 1878, 1882, 1930, 272, 414, 416, 354, 348, 498, 228, 500, 502, 356, 358, 702],
  [1935],
  [273, 1930, 1878, 1928, 1886, 1892, 1896, 1894, 1900, 1898, 1904, 1906, 1922],
  [300, 288, 1930, 1882, 1878],
  [664, 656, 368, 670, 660, 1878, 1882, 1930, 288],
  [665],
  [657],
  [369],
  [661],
  [289]
]

def rowsAtPart202 : Array (List ℕ) := #[
  [1883],
  [1931],
  [727],
  [2155, 2580, 2572],
  [2078, 1980, 2558, 1864, 1858, 1954, 1966, 1994, 1956, 1962, 1958, 1960, 1952, 1950, 1860, 1854, 2572, 1964, 2560, 2562, 2564, 2566, 2568, 2570, 2576, 2578, 2580, 2584, 2586, 2588, 852, 860, 850, 846, 1992, 1984, 1986, 796, 2132, 1990, 1974, 1982, 1988, 1862, 1978, 1976, 1970, 1972, 2114, 2098, 2102, 2104, 2106, 2144, 2134, 2136, 2128, 2110, 2118, 2120, 2130, 2122, 2124, 2126, 2096, 2094, 2112, 2158, 2224],
  [1980, 1978, 860, 796, 1858, 1854, 1860, 850, 852, 2558, 1864, 1954, 1966, 1994, 1956, 1962, 1958, 1960, 1952, 1950, 2572, 1964, 2560, 2562, 2564, 2566, 2568, 2570, 2576, 2578, 2580, 2584, 2586, 2588, 1992, 1984, 1986, 2132, 1990, 1974, 1982, 1988, 1862, 846, 1976, 1970, 1972, 2114, 2098, 2102, 2104, 2106, 2144, 2134, 2136, 2128, 2110, 2118, 2120, 2130, 2122, 2124, 2126, 2096, 2094, 2112, 2158, 2224],
  [1981, 1958, 1954, 1956, 1966, 1964, 1952, 1960, 1962, 1950, 1994, 2004, 2012, 2014],
  [1993, 2006, 1950, 1994, 2002, 2004, 1954, 2008, 2010, 2012, 2014],
  [1997, 1974, 1860, 1854, 1956, 1954, 1958, 1966, 1960, 1962, 1964, 1994, 2002, 1972, 1970, 1864, 1862, 1992, 1952, 1950],
  [2006, 2008, 1860, 1854, 1956, 1954, 1958, 1966, 1960, 1962, 1964, 1994, 2002, 1864, 1952, 1950, 1862, 2010],
  [2008, 2010, 1862, 1860, 1854, 1956, 1954, 1958, 1966, 1960, 1962, 1964, 1994, 2002, 1952, 1950, 1864],
  [2009, 2002, 1860, 1854, 1956, 1954, 1958, 1966, 1960, 1962, 1964, 1994, 1864, 1862, 1952, 1950],
  [2002, 1958, 1862, 1860, 1854, 1956, 1954, 1864, 1966, 1960, 1962, 1964, 1994, 1952, 1950],
  [1958, 1962, 796, 1858, 1854, 1860, 850, 852, 2558, 1864, 1954, 1966, 1994, 1956, 860, 1960, 1952, 1950, 2572, 1964, 2560, 2562, 2564, 2566, 2568, 2570, 2576, 2578, 2580, 2584, 2586, 2588, 2132, 1862, 846, 2114, 2098, 2102, 2104, 2106, 2144, 2134, 2136, 2128, 2110, 2118, 2120, 2130, 2122, 2124, 2126, 2096, 2094, 2112, 2158, 2224],
  [1959, 1994, 2572, 2012, 2558, 2560, 2562, 2564, 2566, 2568, 2570, 2576, 2578, 2580, 2584, 2586, 2588],
  [1965, 2008, 1994, 2002, 1954, 2014, 1992, 1988, 2004, 1990, 1986, 2012, 1950],
  [1957, 2006, 1994, 2002, 1954, 2014, 2008, 1992, 1988, 2004, 1990, 1986, 2010, 2012, 1950],
  [1947, 1956, 1860, 1854, 1982, 1954, 1958, 1966, 1964, 1862, 1994, 2002, 1864, 1992, 1990, 1984, 1988, 1986, 1950],
  [2006, 2010, 1860, 1854, 1984, 1954, 1958, 1966, 1994, 2002, 1864, 1992, 1986, 1950, 2008, 1988, 2004, 1990, 1862, 1982],
  [2010, 2008, 1986, 1966, 1984, 1950, 2002, 1954, 1992, 1994, 1862, 1860, 1854, 1864, 1958, 1988, 2004, 1990, 1982]
]

def rowsAtPart203 : Array (List ℕ) := #[
  [2008, 1982, 1860, 1854, 1958, 1954, 1864, 1966, 2002, 1994, 1950, 1986, 1984, 1992, 1988, 2004, 1990, 1862],
  [2009, 1984, 1860, 1854, 1862, 1954, 1958, 1966, 1994, 1864, 2002, 1986, 1992, 1950],
  [1953, 1984, 1854, 1958, 1954, 1864, 1966, 2002, 1994, 1950, 1986, 1860, 1992, 1862],
  [2004, 1988, 1992, 1994, 1986, 2002, 1990, 1860, 1854, 1958, 1954, 1864, 1966, 1950, 1984, 1862],
  [1988, 1990, 1860, 1854, 1956, 1954, 1958, 1966, 1862, 1964, 2002, 1984, 1864, 1986, 1992, 1994, 1950],
  [1989, 1964, 1860, 1854, 1958, 1954, 1864, 1966, 2002, 1952, 1956, 1994, 1862, 1950],
  [1991, 2008, 1950, 1966, 1994, 2002, 1954, 2012, 2014],
  [1989, 1952, 1854, 1958, 1954, 1864, 1966, 2002, 1860, 1994, 1862, 1950],
  [1984, 1986, 1860, 1854, 1954, 1958, 1966, 2002, 1864, 1862, 1992, 1994, 1950],
  [1985, 2002, 1860, 1854, 1958, 1954, 1864, 1966, 1862, 1994, 1950],
  [1991, 2002, 1950, 1966, 1994, 1954, 2012, 2014],
  [1987],
  [1860, 1862, 1854, 1958, 1954, 1864, 1966, 2002, 1994, 1950, 1992],
  [777, 790, 1856, 746, 748, 744, 788, 1878, 597, 1854],
  [790, 788, 1856, 746, 748, 1854, 1878, 597, 812],
  [788, 748, 746, 1856, 1854, 1878, 597, 812],
  [748, 746, 1828, 1830, 1832, 1834, 1836, 1838, 1840, 1842, 1854, 1856, 1878, 597, 812],
  [746, 1878, 1856, 1828, 1830, 1832, 1834, 1836, 1838, 1840, 1842, 1854, 597, 812],
  [1878, 812, 1856, 1828, 1830, 1832, 1834, 1836, 1838, 1840, 1842, 1854, 554],
  [69, 12, 30, 32, 34, 8, 56]
]

def rowsAtPart204 : Array (List ℕ) := #[
  [47, 1938, 1928, 1922, 1886, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1910],
  [57, 8, 64, 68, 60, 10, 70, 1886, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1910, 1922, 1928, 1938],
  [63, 56, 10, 16, 20, 18, 14, 46, 24, 26, 28, 36, 38, 22, 8, 54],
  [8, 10, 16, 20, 18, 14, 24, 26, 28, 36, 38, 22, 54, 60, 64, 68, 70, 1886, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1910, 1922, 1928, 1938],
  [9, 22, 70, 14, 18, 24, 20, 26, 38, 36, 54, 68, 1880, 16, 28, 1922, 1932, 1938],
  [11, 38, 36, 1880, 20, 68, 54, 26, 1922, 1932, 1938],
  [8, 56, 10, 54, 60, 64, 68, 70, 1886, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1910, 16, 20, 18, 14, 24, 26, 28, 36, 38, 1922, 1928, 1938],
  [9, 38, 14, 18, 24, 20, 26, 70, 36, 54, 68, 1880, 16, 28, 1922, 1932, 1938],
  [38, 16, 60, 64, 68, 70, 1886, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1910, 54, 20, 18, 14, 24, 26, 28, 36, 1922, 1928, 1938, 1880, 1932],
  [16, 20, 70, 68, 14, 18, 24, 28, 26, 54, 1910, 1922, 1932, 1938, 60, 64, 1886, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 36, 1928, 1880],
  [17, 54, 46, 60, 64, 68, 70, 1886, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1910],
  [25, 10, 46, 56, 54, 8, 60, 64, 68, 70, 1886, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1910],
  [63, 10, 16, 46, 24, 26, 28, 36, 56, 8, 54],
  [11, 56, 36, 1880, 68, 54, 26, 1922, 1932, 1938],
  [55, 1938, 1928, 1922, 1910, 1886, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906],
  [65],
  [1928, 60, 54, 56, 26, 8, 36, 10, 28, 68, 70, 1886, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1910, 1922, 1938],
  [1929],
  [1893],
  [69]
]

def rowsAtPart205 : Array (List ℕ) := #[
  [1923],
  [29, 10, 1886, 1894, 54, 56, 46, 8, 60, 1890, 70, 1896, 1898, 1900, 1902, 1904, 1906, 1910],
  [53, 10, 70, 1886, 60, 1890, 1898, 1900, 1902, 1894, 1904, 1910, 56, 1896, 1906, 8, 1938],
  [10, 56, 8, 1886, 1894, 70, 60, 1890, 1896, 1898, 1900, 1902, 1904, 1906, 1910, 1938],
  [813],
  [747, 774, 454, 818, 228, 268, 460, 376, 380, 236, 462, 464, 466, 468, 470, 472, 474, 476, 478, 480, 482, 488, 490, 386, 242, 450, 528, 530, 630, 598, 586, 604, 606, 608, 610, 612, 614, 616, 618, 620, 622, 624, 232, 632, 634, 384, 492, 502, 498, 500, 240, 486, 626, 646, 524, 590, 644, 1878, 640, 638, 642, 636, 1886, 1890, 1894, 1900, 1902, 1904, 1906, 1910],
  [748, 746, 774, 1856, 1854, 1878, 597],
  [774, 1856, 1854, 1878, 597, 454, 818, 228, 268, 460, 376, 380, 236, 462, 464, 466, 468, 470, 472, 474, 476, 478, 480, 482, 488, 490, 386, 242, 450, 528, 530, 232, 384, 492, 502, 498, 500, 240, 486, 524, 1886, 1890, 1894, 1900, 1902, 1904, 1906, 1910],
  [1856, 1854, 232, 416, 380, 272, 376, 502, 450, 498, 460, 414, 236, 500, 524, 472, 242, 1878, 386, 474, 476, 478, 480, 482, 486, 488, 470, 462, 466, 530, 528, 468, 382, 464, 490, 240, 384, 492, 597, 268, 228, 454, 818, 1886, 1890, 1894, 1900, 1902, 1904, 1906, 1910],
  [721],
  [731, 722, 744, 748, 790, 776, 774, 746, 788],
  [769, 730, 746, 744, 788, 748, 790, 1878],
  [735, 768, 744, 748, 788, 790, 776, 746, 1878, 774],
  [730, 776, 744, 748, 788, 790, 746, 1878, 774],
  [776, 790, 748, 744, 774, 746, 788, 1878],
  [790, 788, 746, 744, 1878, 748, 774],
  [791],
  [56, 8, 1932, 1938, 1886, 1880, 1894, 70, 60, 1890, 1896, 1898, 1900, 1902, 1904, 1906, 1910],
  [8, 60, 70, 1886, 1890, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1910, 1938, 1932, 1880],
  [60, 70, 1880, 1932, 1938, 1886, 1890, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1910]
]

def rowsAtPart206 : Array (List ℕ) := #[
  [61],
  [1905],
  [71],
  [1907],
  [744, 774, 746, 748, 1878],
  [1993],
  [1947, 1862, 1860, 1854, 1864],
  [1959, 1994, 1990, 2002, 1954, 2014, 1946, 2012, 1950],
  [1994, 1950, 2002, 1954, 1990, 1860, 1864, 1862, 1854],
  [129],
  [56, 8, 80, 1886, 1894, 1890, 1902, 1900, 72, 1896, 1898, 1910, 1938],
  [8, 1886, 1890, 1894, 1896, 1898, 1900, 1902, 1910, 1938, 80, 72],
  [1878, 80, 72],
  [1879],
  [2573, 136, 126, 118, 116, 132, 84, 88],
  [2526, 2548, 80, 2542, 2546, 2544],
  [2548, 2546, 2542, 2544, 80],
  [2546, 2542, 2544, 80],
  [2547, 1982, 1994, 2002, 1996, 1946, 1990, 2008, 2004, 1984, 2010, 2012, 1988, 2006],
  [2543, 1982, 1994, 2002, 1996, 1946, 1990, 2008, 2004, 1984, 2010, 2012, 1988, 2006]
]

def rowsAtPart207 : Array (List ℕ) := #[
  [1863],
  [1854, 1856],
  [1856],
  [1997],
  [1954, 1950, 1994, 2002],
  [2565],
  [2529],
  [2544, 2546, 2542, 2572],
  [1955, 2560, 2570, 2580, 2578, 2572, 2562, 2558, 2568, 2566, 2576],
  [1994, 2002, 2570, 2560, 2572, 2562, 2558, 2568, 2566, 2576, 2578, 2580],
  [1995],
  [745, 818],
  [748, 746, 788, 744],
  [2079, 2076, 744, 788, 780, 722, 1954, 774, 778, 1950],
  [2076, 2106, 2526, 2532, 2534, 2536, 2538, 2540, 2552, 2554, 2556, 2558, 2560, 2562, 2566, 2568, 2570, 2572, 2578, 2580, 2132, 1954, 1950, 2114, 2098, 2102, 2104, 2542, 2004, 2144, 2134, 2136, 2128, 2110, 2118, 2120, 2130, 2122, 2124, 2126, 2096, 2094, 2112, 2158, 2584, 744, 788, 780, 722, 774, 778],
  [2106, 2110, 2132, 1954, 1950, 2114, 2098, 2102, 2104, 2004, 2144, 2134, 2136, 2128, 2572, 2118, 2120, 2130, 2122, 2124, 2126, 2096, 2094, 2112, 2158, 2584, 2526, 2532, 2534, 2536, 2538, 2540, 2552, 2554, 2556, 2558, 2560, 2562, 2566, 2568, 2570, 2578, 2580, 2542, 744, 788, 780, 722, 774, 778],
  [2107, 2580, 2572],
  [2121, 2580, 2572],
  [2527],
  [2544, 2542, 2572]
]

def rowsAtPart208 : Array (List ℕ) := #[
  [2123, 2104, 2100, 2102, 2106, 2094, 2098, 2096, 2154, 2158],
  [2151, 2104, 2144, 2134, 2102, 2132, 2572, 2118, 2128, 2130, 2114, 2124, 2126, 2096, 2094, 2098, 2158, 2110, 2580, 2542, 744, 788, 780, 722, 774, 778],
  [2113, 2104, 2580, 2110, 2572, 2102, 2094, 2098, 2108, 2096, 2150, 2542],
  [2104, 2114, 2580, 2110, 2102, 2094, 2098, 2096, 2542, 2144, 2134, 2132, 2118, 2128, 2130, 2572, 2124, 2126, 2158, 744, 788, 780, 722, 774, 778],
  [2105, 2572],
  [779],
  [781],
  [749, 2542, 2098, 2096, 2114, 2144, 2134, 2132, 2118, 2128, 2130, 2572, 2124, 2126, 2158, 2110, 2102, 2094],
  [2542, 2094, 2098, 2096, 2114, 2144, 2134, 2132, 2118, 2128, 2130, 2572, 2124, 2126, 2158, 2110, 2102, 744, 788],
  [819, 850, 2558, 2572, 2560, 2562, 2566, 2568, 2570, 2576, 2578, 2580, 2584, 2586, 2588, 2132, 2114, 2098, 2102, 2106, 2144, 2134, 2136, 2128, 2110, 2118, 2120, 2130, 2122, 2124, 2126, 2096, 2094, 2112, 2158],
  [747, 818],
  [2069, 1952, 1950, 744, 788, 722, 1954, 1956, 1958, 1960, 1962, 1964, 1970, 1972, 1974, 1976, 1978, 1980, 1982, 1984, 1988, 1990, 2006, 2008, 2010, 774],
  [2091, 2572, 788, 744],
  [847, 2568, 2572, 2534, 2544, 2566, 2570, 2538, 2546, 2548, 2532, 2536],
  [2095, 2572],
  [774, 1950, 2154, 2156, 1958, 2150, 1954, 2098, 2100, 2102, 2106, 2096, 2158, 2572, 2152, 818, 2132, 2144, 2134, 2128, 2130, 2124, 2126, 2114, 2110, 2118],
  [775],
  [2159, 2572],
  [81, 2106, 2154, 2150, 2096, 2098, 2100, 2102, 2104, 2090, 2094, 2156, 2152, 2158],
  [2090, 2572, 2150]
]

def rowsAtPart209 : Array (List ℕ) := #[
  [1955, 2572],
  [2002, 2572],
  [2572, 2150],
  [2573],
  [818, 748],
  [2542],
  [2076],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 2100 then (if i < 1040 then (if i < 520 then (if i < 260 then (if i < 120 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 80 then rowsAtPart3[i-60]?.getD [] else (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []))) else (if i < 180 then (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])) else (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD [])))) else (if i < 380 then (if i < 320 then (if i < 280 then rowsAtPart13[i-260]?.getD [] else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD [])) else (if i < 340 then rowsAtPart16[i-320]?.getD [] else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []))) else (if i < 440 then (if i < 400 then rowsAtPart19[i-380]?.getD [] else (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD [])) else (if i < 480 then (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []) else (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD []))))) else (if i < 780 then (if i < 640 then (if i < 580 then (if i < 540 then rowsAtPart26[i-520]?.getD [] else (if i < 560 then rowsAtPart27[i-540]?.getD [] else rowsAtPart28[i-560]?.getD [])) else (if i < 600 then rowsAtPart29[i-580]?.getD [] else (if i < 620 then rowsAtPart30[i-600]?.getD [] else rowsAtPart31[i-620]?.getD []))) else (if i < 700 then (if i < 660 then rowsAtPart32[i-640]?.getD [] else (if i < 680 then rowsAtPart33[i-660]?.getD [] else rowsAtPart34[i-680]?.getD [])) else (if i < 740 then (if i < 720 then rowsAtPart35[i-700]?.getD [] else rowsAtPart36[i-720]?.getD []) else (if i < 760 then rowsAtPart37[i-740]?.getD [] else rowsAtPart38[i-760]?.getD [])))) else (if i < 900 then (if i < 840 then (if i < 800 then rowsAtPart39[i-780]?.getD [] else (if i < 820 then rowsAtPart40[i-800]?.getD [] else rowsAtPart41[i-820]?.getD [])) else (if i < 860 then rowsAtPart42[i-840]?.getD [] else (if i < 880 then rowsAtPart43[i-860]?.getD [] else rowsAtPart44[i-880]?.getD []))) else (if i < 960 then (if i < 920 then rowsAtPart45[i-900]?.getD [] else (if i < 940 then rowsAtPart46[i-920]?.getD [] else rowsAtPart47[i-940]?.getD [])) else (if i < 1000 then (if i < 980 then rowsAtPart48[i-960]?.getD [] else rowsAtPart49[i-980]?.getD []) else (if i < 1020 then rowsAtPart50[i-1000]?.getD [] else rowsAtPart51[i-1020]?.getD [])))))) else (if i < 1560 then (if i < 1300 then (if i < 1160 then (if i < 1100 then (if i < 1060 then rowsAtPart52[i-1040]?.getD [] else (if i < 1080 then rowsAtPart53[i-1060]?.getD [] else rowsAtPart54[i-1080]?.getD [])) else (if i < 1120 then rowsAtPart55[i-1100]?.getD [] else (if i < 1140 then rowsAtPart56[i-1120]?.getD [] else rowsAtPart57[i-1140]?.getD []))) else (if i < 1220 then (if i < 1180 then rowsAtPart58[i-1160]?.getD [] else (if i < 1200 then rowsAtPart59[i-1180]?.getD [] else rowsAtPart60[i-1200]?.getD [])) else (if i < 1260 then (if i < 1240 then rowsAtPart61[i-1220]?.getD [] else rowsAtPart62[i-1240]?.getD []) else (if i < 1280 then rowsAtPart63[i-1260]?.getD [] else rowsAtPart64[i-1280]?.getD [])))) else (if i < 1420 then (if i < 1360 then (if i < 1320 then rowsAtPart65[i-1300]?.getD [] else (if i < 1340 then rowsAtPart66[i-1320]?.getD [] else rowsAtPart67[i-1340]?.getD [])) else (if i < 1380 then rowsAtPart68[i-1360]?.getD [] else (if i < 1400 then rowsAtPart69[i-1380]?.getD [] else rowsAtPart70[i-1400]?.getD []))) else (if i < 1480 then (if i < 1440 then rowsAtPart71[i-1420]?.getD [] else (if i < 1460 then rowsAtPart72[i-1440]?.getD [] else rowsAtPart73[i-1460]?.getD [])) else (if i < 1520 then (if i < 1500 then rowsAtPart74[i-1480]?.getD [] else rowsAtPart75[i-1500]?.getD []) else (if i < 1540 then rowsAtPart76[i-1520]?.getD [] else rowsAtPart77[i-1540]?.getD []))))) else (if i < 1820 then (if i < 1680 then (if i < 1620 then (if i < 1580 then rowsAtPart78[i-1560]?.getD [] else (if i < 1600 then rowsAtPart79[i-1580]?.getD [] else rowsAtPart80[i-1600]?.getD [])) else (if i < 1640 then rowsAtPart81[i-1620]?.getD [] else (if i < 1660 then rowsAtPart82[i-1640]?.getD [] else rowsAtPart83[i-1660]?.getD []))) else (if i < 1740 then (if i < 1700 then rowsAtPart84[i-1680]?.getD [] else (if i < 1720 then rowsAtPart85[i-1700]?.getD [] else rowsAtPart86[i-1720]?.getD [])) else (if i < 1780 then (if i < 1760 then rowsAtPart87[i-1740]?.getD [] else rowsAtPart88[i-1760]?.getD []) else (if i < 1800 then rowsAtPart89[i-1780]?.getD [] else rowsAtPart90[i-1800]?.getD [])))) else (if i < 1960 then (if i < 1880 then (if i < 1840 then rowsAtPart91[i-1820]?.getD [] else (if i < 1860 then rowsAtPart92[i-1840]?.getD [] else rowsAtPart93[i-1860]?.getD [])) else (if i < 1920 then (if i < 1900 then rowsAtPart94[i-1880]?.getD [] else rowsAtPart95[i-1900]?.getD []) else (if i < 1940 then rowsAtPart96[i-1920]?.getD [] else rowsAtPart97[i-1940]?.getD []))) else (if i < 2020 then (if i < 1980 then rowsAtPart98[i-1960]?.getD [] else (if i < 2000 then rowsAtPart99[i-1980]?.getD [] else rowsAtPart100[i-2000]?.getD [])) else (if i < 2060 then (if i < 2040 then rowsAtPart101[i-2020]?.getD [] else rowsAtPart102[i-2040]?.getD []) else (if i < 2080 then rowsAtPart103[i-2060]?.getD [] else rowsAtPart104[i-2080]?.getD []))))))) else (if i < 3140 then (if i < 2620 then (if i < 2360 then (if i < 2220 then (if i < 2160 then (if i < 2120 then rowsAtPart105[i-2100]?.getD [] else (if i < 2140 then rowsAtPart106[i-2120]?.getD [] else rowsAtPart107[i-2140]?.getD [])) else (if i < 2180 then rowsAtPart108[i-2160]?.getD [] else (if i < 2200 then rowsAtPart109[i-2180]?.getD [] else rowsAtPart110[i-2200]?.getD []))) else (if i < 2280 then (if i < 2240 then rowsAtPart111[i-2220]?.getD [] else (if i < 2260 then rowsAtPart112[i-2240]?.getD [] else rowsAtPart113[i-2260]?.getD [])) else (if i < 2320 then (if i < 2300 then rowsAtPart114[i-2280]?.getD [] else rowsAtPart115[i-2300]?.getD []) else (if i < 2340 then rowsAtPart116[i-2320]?.getD [] else rowsAtPart117[i-2340]?.getD [])))) else (if i < 2480 then (if i < 2420 then (if i < 2380 then rowsAtPart118[i-2360]?.getD [] else (if i < 2400 then rowsAtPart119[i-2380]?.getD [] else rowsAtPart120[i-2400]?.getD [])) else (if i < 2440 then rowsAtPart121[i-2420]?.getD [] else (if i < 2460 then rowsAtPart122[i-2440]?.getD [] else rowsAtPart123[i-2460]?.getD []))) else (if i < 2540 then (if i < 2500 then rowsAtPart124[i-2480]?.getD [] else (if i < 2520 then rowsAtPart125[i-2500]?.getD [] else rowsAtPart126[i-2520]?.getD [])) else (if i < 2580 then (if i < 2560 then rowsAtPart127[i-2540]?.getD [] else rowsAtPart128[i-2560]?.getD []) else (if i < 2600 then rowsAtPart129[i-2580]?.getD [] else rowsAtPart130[i-2600]?.getD []))))) else (if i < 2880 then (if i < 2740 then (if i < 2680 then (if i < 2640 then rowsAtPart131[i-2620]?.getD [] else (if i < 2660 then rowsAtPart132[i-2640]?.getD [] else rowsAtPart133[i-2660]?.getD [])) else (if i < 2700 then rowsAtPart134[i-2680]?.getD [] else (if i < 2720 then rowsAtPart135[i-2700]?.getD [] else rowsAtPart136[i-2720]?.getD []))) else (if i < 2800 then (if i < 2760 then rowsAtPart137[i-2740]?.getD [] else (if i < 2780 then rowsAtPart138[i-2760]?.getD [] else rowsAtPart139[i-2780]?.getD [])) else (if i < 2840 then (if i < 2820 then rowsAtPart140[i-2800]?.getD [] else rowsAtPart141[i-2820]?.getD []) else (if i < 2860 then rowsAtPart142[i-2840]?.getD [] else rowsAtPart143[i-2860]?.getD [])))) else (if i < 3000 then (if i < 2940 then (if i < 2900 then rowsAtPart144[i-2880]?.getD [] else (if i < 2920 then rowsAtPart145[i-2900]?.getD [] else rowsAtPart146[i-2920]?.getD [])) else (if i < 2960 then rowsAtPart147[i-2940]?.getD [] else (if i < 2980 then rowsAtPart148[i-2960]?.getD [] else rowsAtPart149[i-2980]?.getD []))) else (if i < 3060 then (if i < 3020 then rowsAtPart150[i-3000]?.getD [] else (if i < 3040 then rowsAtPart151[i-3020]?.getD [] else rowsAtPart152[i-3040]?.getD [])) else (if i < 3100 then (if i < 3080 then rowsAtPart153[i-3060]?.getD [] else rowsAtPart154[i-3080]?.getD []) else (if i < 3120 then rowsAtPart155[i-3100]?.getD [] else rowsAtPart156[i-3120]?.getD [])))))) else (if i < 3660 then (if i < 3400 then (if i < 3260 then (if i < 3200 then (if i < 3160 then rowsAtPart157[i-3140]?.getD [] else (if i < 3180 then rowsAtPart158[i-3160]?.getD [] else rowsAtPart159[i-3180]?.getD [])) else (if i < 3220 then rowsAtPart160[i-3200]?.getD [] else (if i < 3240 then rowsAtPart161[i-3220]?.getD [] else rowsAtPart162[i-3240]?.getD []))) else (if i < 3320 then (if i < 3280 then rowsAtPart163[i-3260]?.getD [] else (if i < 3300 then rowsAtPart164[i-3280]?.getD [] else rowsAtPart165[i-3300]?.getD [])) else (if i < 3360 then (if i < 3340 then rowsAtPart166[i-3320]?.getD [] else rowsAtPart167[i-3340]?.getD []) else (if i < 3380 then rowsAtPart168[i-3360]?.getD [] else rowsAtPart169[i-3380]?.getD [])))) else (if i < 3520 then (if i < 3460 then (if i < 3420 then rowsAtPart170[i-3400]?.getD [] else (if i < 3440 then rowsAtPart171[i-3420]?.getD [] else rowsAtPart172[i-3440]?.getD [])) else (if i < 3480 then rowsAtPart173[i-3460]?.getD [] else (if i < 3500 then rowsAtPart174[i-3480]?.getD [] else rowsAtPart175[i-3500]?.getD []))) else (if i < 3580 then (if i < 3540 then rowsAtPart176[i-3520]?.getD [] else (if i < 3560 then rowsAtPart177[i-3540]?.getD [] else rowsAtPart178[i-3560]?.getD [])) else (if i < 3620 then (if i < 3600 then rowsAtPart179[i-3580]?.getD [] else rowsAtPart180[i-3600]?.getD []) else (if i < 3640 then rowsAtPart181[i-3620]?.getD [] else rowsAtPart182[i-3640]?.getD []))))) else (if i < 3920 then (if i < 3780 then (if i < 3720 then (if i < 3680 then rowsAtPart183[i-3660]?.getD [] else (if i < 3700 then rowsAtPart184[i-3680]?.getD [] else rowsAtPart185[i-3700]?.getD [])) else (if i < 3740 then rowsAtPart186[i-3720]?.getD [] else (if i < 3760 then rowsAtPart187[i-3740]?.getD [] else rowsAtPart188[i-3760]?.getD []))) else (if i < 3840 then (if i < 3800 then rowsAtPart189[i-3780]?.getD [] else (if i < 3820 then rowsAtPart190[i-3800]?.getD [] else rowsAtPart191[i-3820]?.getD [])) else (if i < 3880 then (if i < 3860 then rowsAtPart192[i-3840]?.getD [] else rowsAtPart193[i-3860]?.getD []) else (if i < 3900 then rowsAtPart194[i-3880]?.getD [] else rowsAtPart195[i-3900]?.getD [])))) else (if i < 4060 then (if i < 3980 then (if i < 3940 then rowsAtPart196[i-3920]?.getD [] else (if i < 3960 then rowsAtPart197[i-3940]?.getD [] else rowsAtPart198[i-3960]?.getD [])) else (if i < 4020 then (if i < 4000 then rowsAtPart199[i-3980]?.getD [] else rowsAtPart200[i-4000]?.getD []) else (if i < 4040 then rowsAtPart201[i-4020]?.getD [] else rowsAtPart202[i-4040]?.getD []))) else (if i < 4120 then (if i < 4080 then rowsAtPart203[i-4060]?.getD [] else (if i < 4100 then rowsAtPart204[i-4080]?.getD [] else rowsAtPart205[i-4100]?.getD [])) else (if i < 4160 then (if i < 4140 then rowsAtPart206[i-4120]?.getD [] else rowsAtPart207[i-4140]?.getD []) else (if i < 4180 then rowsAtPart208[i-4160]?.getD [] else rowsAtPart209[i-4180]?.getD []))))))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 4),
  (1, 0, 2, 5),
  (1, 0, 2, 7),
  (1, 0, 2, 8),
  (1, 0, 2, 9),
  (1, 0, 2, 11),
  (1, 0, 2, 12),
  (1, 0, 2, 14),
  (1, 0, 2, 17),
  (1, 0, 2, 26),
  (1, 0, 2, 30),
  (1, 0, 2, 31),
  (1, 0, 2, 32),
  (1, 0, 2, 34),
  (1, 0, 2, 35),
  (1, 0, 4, 5),
  (1, 0, 4, 6),
  (1, 0, 4, 7),
  (1, 0, 4, 8),
  (1, 0, 4, 9)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 4, 10),
  (1, 0, 4, 11),
  (1, 0, 4, 12),
  (1, 0, 4, 13),
  (1, 0, 4, 14),
  (1, 0, 4, 15),
  (1, 0, 4, 16),
  (1, 0, 4, 17),
  (1, 0, 4, 18),
  (1, 0, 4, 19),
  (1, 0, 4, 21),
  (1, 0, 4, 22),
  (1, 0, 4, 23),
  (1, 0, 4, 24),
  (1, 0, 4, 26),
  (1, 0, 4, 27),
  (1, 0, 4, 28),
  (1, 0, 4, 29),
  (1, 0, 4, 30),
  (1, 0, 4, 31)
]

def keysAtPart2 : Array (Key) := #[
  (1, 0, 4, 32),
  (1, 0, 4, 33),
  (1, 0, 4, 34),
  (1, 0, 4, 35),
  (1, 0, 5, 6),
  (1, 0, 5, 7),
  (1, 0, 5, 8),
  (1, 0, 5, 9),
  (1, 0, 5, 10),
  (1, 0, 5, 11),
  (1, 0, 5, 12),
  (1, 0, 5, 13),
  (1, 0, 5, 14),
  (1, 0, 5, 15),
  (1, 0, 5, 16),
  (1, 0, 5, 17),
  (1, 0, 5, 18),
  (1, 0, 5, 19),
  (1, 0, 5, 21),
  (1, 0, 5, 22)
]

def keysAtPart3 : Array (Key) := #[
  (1, 0, 5, 23),
  (1, 0, 5, 24),
  (1, 0, 5, 26),
  (1, 0, 5, 27),
  (1, 0, 5, 28),
  (1, 0, 5, 29),
  (1, 0, 5, 30),
  (1, 0, 5, 31),
  (1, 0, 5, 32),
  (1, 0, 5, 33),
  (1, 0, 5, 34),
  (1, 0, 5, 35),
  (1, 0, 6, 26),
  (1, 0, 6, 30),
  (1, 0, 6, 31),
  (1, 0, 6, 32),
  (1, 0, 6, 34),
  (1, 0, 6, 35),
  (1, 0, 7, 22),
  (1, 0, 7, 24)
]

def keysAtPart4 : Array (Key) := #[
  (1, 0, 7, 26),
  (1, 0, 7, 29),
  (1, 0, 7, 30),
  (1, 0, 7, 31),
  (1, 0, 7, 32),
  (1, 0, 7, 33),
  (1, 0, 7, 34),
  (1, 0, 7, 35),
  (1, 0, 8, 21),
  (1, 0, 8, 22),
  (1, 0, 8, 24),
  (1, 0, 8, 25),
  (1, 0, 8, 26),
  (1, 0, 8, 28),
  (1, 0, 8, 29),
  (1, 0, 8, 30),
  (1, 0, 8, 31),
  (1, 0, 8, 32),
  (1, 0, 8, 33),
  (1, 0, 8, 34)
]

def keysAtPart5 : Array (Key) := #[
  (1, 0, 8, 35),
  (1, 0, 9, 22),
  (1, 0, 9, 24),
  (1, 0, 9, 26),
  (1, 0, 9, 29),
  (1, 0, 9, 30),
  (1, 0, 9, 31),
  (1, 0, 9, 32),
  (1, 0, 9, 33),
  (1, 0, 9, 34),
  (1, 0, 9, 35),
  (1, 0, 10, 26),
  (1, 0, 10, 30),
  (1, 0, 10, 31),
  (1, 0, 10, 32),
  (1, 0, 10, 34),
  (1, 0, 10, 35),
  (1, 0, 11, 19),
  (1, 0, 11, 22),
  (1, 0, 11, 24)
]

def keysAtPart6 : Array (Key) := #[
  (1, 0, 11, 26),
  (1, 0, 11, 29),
  (1, 0, 11, 30),
  (1, 0, 11, 31),
  (1, 0, 11, 32),
  (1, 0, 11, 33),
  (1, 0, 11, 34),
  (1, 0, 11, 35),
  (1, 0, 12, 21),
  (1, 0, 12, 22),
  (1, 0, 12, 24),
  (1, 0, 12, 25),
  (1, 0, 12, 26),
  (1, 0, 12, 29),
  (1, 0, 12, 30),
  (1, 0, 12, 31),
  (1, 0, 12, 32),
  (1, 0, 12, 33),
  (1, 0, 12, 34),
  (1, 0, 12, 35)
]

def keysAtPart7 : Array (Key) := #[
  (1, 0, 13, 26),
  (1, 0, 13, 30),
  (1, 0, 13, 31),
  (1, 0, 13, 32),
  (1, 0, 13, 34),
  (1, 0, 13, 35),
  (1, 0, 14, 21),
  (1, 0, 14, 22),
  (1, 0, 14, 24),
  (1, 0, 14, 25),
  (1, 0, 14, 26),
  (1, 0, 14, 29),
  (1, 0, 14, 30),
  (1, 0, 14, 31),
  (1, 0, 14, 32),
  (1, 0, 14, 33),
  (1, 0, 14, 34),
  (1, 0, 14, 35),
  (1, 0, 15, 19),
  (1, 0, 15, 26)
]

def keysAtPart8 : Array (Key) := #[
  (1, 0, 15, 30),
  (1, 0, 15, 31),
  (1, 0, 15, 32),
  (1, 0, 15, 34),
  (1, 0, 15, 35),
  (1, 0, 16, 19),
  (1, 0, 16, 26),
  (1, 0, 16, 30),
  (1, 0, 16, 31),
  (1, 0, 16, 32),
  (1, 0, 16, 34),
  (1, 0, 16, 35),
  (1, 0, 17, 19),
  (1, 0, 17, 22),
  (1, 0, 17, 24),
  (1, 0, 17, 26),
  (1, 0, 17, 29),
  (1, 0, 17, 30),
  (1, 0, 17, 31),
  (1, 0, 17, 32)
]

def keysAtPart9 : Array (Key) := #[
  (1, 0, 17, 33),
  (1, 0, 17, 34),
  (1, 0, 17, 35),
  (1, 0, 18, 26),
  (1, 0, 18, 30),
  (1, 0, 18, 31),
  (1, 0, 18, 32),
  (1, 0, 18, 34),
  (1, 0, 18, 35),
  (1, 0, 19, 26),
  (1, 0, 19, 28),
  (1, 0, 19, 30),
  (1, 0, 19, 31),
  (1, 0, 19, 32),
  (1, 0, 19, 34),
  (1, 0, 19, 35),
  (1, 0, 20, 26),
  (1, 0, 20, 29),
  (1, 0, 20, 30),
  (1, 0, 20, 31)
]

def keysAtPart10 : Array (Key) := #[
  (1, 0, 20, 32),
  (1, 0, 20, 33),
  (1, 0, 20, 34),
  (1, 0, 20, 35),
  (1, 0, 21, 26),
  (1, 0, 21, 30),
  (1, 0, 21, 31),
  (1, 0, 21, 32),
  (1, 0, 21, 34),
  (1, 0, 21, 35),
  (1, 0, 22, 26),
  (1, 0, 22, 29),
  (1, 0, 22, 30),
  (1, 0, 22, 31),
  (1, 0, 22, 32),
  (1, 0, 22, 34),
  (1, 0, 22, 35),
  (1, 0, 23, 26),
  (1, 0, 23, 30),
  (1, 0, 23, 31)
]

def keysAtPart11 : Array (Key) := #[
  (1, 0, 23, 32),
  (1, 0, 23, 34),
  (1, 0, 23, 35),
  (1, 0, 24, 26),
  (1, 0, 24, 30),
  (1, 0, 24, 31),
  (1, 0, 24, 32),
  (1, 0, 24, 34),
  (1, 0, 24, 35),
  (1, 0, 25, 26),
  (1, 0, 25, 29),
  (1, 0, 25, 30),
  (1, 0, 25, 31),
  (1, 0, 25, 32),
  (1, 0, 25, 33),
  (1, 0, 25, 34),
  (1, 0, 25, 35),
  (1, 0, 26, 27),
  (1, 0, 26, 28),
  (1, 0, 27, 30)
]

def keysAtPart12 : Array (Key) := #[
  (1, 0, 27, 31),
  (1, 0, 27, 32),
  (1, 0, 27, 34),
  (1, 0, 27, 35),
  (1, 0, 28, 30),
  (1, 0, 28, 31),
  (1, 0, 28, 32),
  (1, 0, 28, 34),
  (1, 0, 28, 35),
  (1, 1, 0, 5),
  (1, 1, 0, 6),
  (1, 1, 0, 7),
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 0, 10),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 13),
  (1, 1, 0, 14),
  (1, 1, 0, 15)
]

def keysAtPart13 : Array (Key) := #[
  (1, 1, 0, 16),
  (1, 1, 0, 17),
  (1, 1, 0, 18),
  (1, 1, 0, 19),
  (1, 1, 0, 20),
  (1, 1, 0, 21),
  (1, 1, 0, 22),
  (1, 1, 0, 23),
  (1, 1, 0, 24),
  (1, 1, 0, 25),
  (1, 1, 0, 27),
  (1, 1, 0, 28),
  (1, 1, 0, 29),
  (1, 1, 0, 30),
  (1, 1, 0, 31),
  (1, 1, 0, 32),
  (1, 1, 0, 33),
  (1, 1, 0, 34),
  (1, 1, 0, 35),
  (1, 1, 3, 5)
]

def keysAtPart14 : Array (Key) := #[
  (1, 1, 3, 6),
  (1, 1, 3, 7),
  (1, 1, 3, 8),
  (1, 1, 3, 9),
  (1, 1, 3, 10),
  (1, 1, 3, 11),
  (1, 1, 3, 12),
  (1, 1, 3, 13),
  (1, 1, 3, 14),
  (1, 1, 3, 15),
  (1, 1, 3, 16),
  (1, 1, 3, 17),
  (1, 1, 3, 18),
  (1, 1, 3, 19),
  (1, 1, 3, 20),
  (1, 1, 3, 21),
  (1, 1, 3, 22),
  (1, 1, 3, 23),
  (1, 1, 3, 24),
  (1, 1, 3, 25)
]

def keysAtPart15 : Array (Key) := #[
  (1, 1, 3, 27),
  (1, 1, 3, 28),
  (1, 1, 3, 29),
  (1, 1, 3, 30),
  (1, 1, 3, 31),
  (1, 1, 3, 32),
  (1, 1, 3, 33),
  (1, 1, 3, 34),
  (1, 1, 3, 35),
  (1, 1, 4, 6),
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 4, 9),
  (1, 1, 4, 10),
  (1, 1, 4, 11),
  (1, 1, 4, 12),
  (1, 1, 4, 13),
  (1, 1, 4, 14),
  (1, 1, 4, 15),
  (1, 1, 4, 16)
]

def keysAtPart16 : Array (Key) := #[
  (1, 1, 4, 17),
  (1, 1, 4, 18),
  (1, 1, 4, 19),
  (1, 1, 4, 20),
  (1, 1, 4, 21),
  (1, 1, 4, 22),
  (1, 1, 4, 23),
  (1, 1, 4, 24),
  (1, 1, 4, 25),
  (1, 1, 4, 27),
  (1, 1, 4, 28),
  (1, 1, 4, 29),
  (1, 1, 4, 30),
  (1, 1, 4, 31),
  (1, 1, 4, 32),
  (1, 1, 4, 33),
  (1, 1, 4, 34),
  (1, 1, 4, 35),
  (1, 1, 5, 29),
  (1, 1, 5, 31)
]

def keysAtPart17 : Array (Key) := #[
  (1, 1, 5, 33),
  (1, 1, 5, 34),
  (1, 1, 5, 35),
  (1, 1, 6, 29),
  (1, 1, 6, 31),
  (1, 1, 6, 33),
  (1, 1, 6, 34),
  (1, 1, 6, 35),
  (1, 1, 7, 29),
  (1, 1, 7, 31),
  (1, 1, 7, 33),
  (1, 1, 7, 34),
  (1, 1, 7, 35),
  (1, 1, 8, 29),
  (1, 1, 8, 31),
  (1, 1, 8, 33),
  (1, 1, 8, 34),
  (1, 1, 8, 35),
  (1, 1, 9, 29),
  (1, 1, 9, 31)
]

def keysAtPart18 : Array (Key) := #[
  (1, 1, 9, 33),
  (1, 1, 9, 34),
  (1, 1, 9, 35),
  (1, 1, 10, 29),
  (1, 1, 10, 31),
  (1, 1, 10, 33),
  (1, 1, 10, 34),
  (1, 1, 10, 35),
  (1, 1, 11, 29),
  (1, 1, 11, 31),
  (1, 1, 11, 33),
  (1, 1, 11, 34),
  (1, 1, 11, 35),
  (1, 1, 12, 29),
  (1, 1, 12, 31),
  (1, 1, 12, 33),
  (1, 1, 12, 34),
  (1, 1, 12, 35),
  (1, 1, 13, 29),
  (1, 1, 13, 31)
]

def keysAtPart19 : Array (Key) := #[
  (1, 1, 13, 33),
  (1, 1, 13, 34),
  (1, 1, 13, 35),
  (1, 1, 14, 29),
  (1, 1, 14, 31),
  (1, 1, 14, 33),
  (1, 1, 14, 34),
  (1, 1, 14, 35),
  (1, 1, 15, 29),
  (1, 1, 15, 31),
  (1, 1, 15, 33),
  (1, 1, 15, 34),
  (1, 1, 15, 35),
  (1, 1, 16, 29),
  (1, 1, 16, 31),
  (1, 1, 16, 33),
  (1, 1, 16, 34),
  (1, 1, 16, 35),
  (1, 1, 17, 29),
  (1, 1, 17, 31)
]

def keysAtPart20 : Array (Key) := #[
  (1, 1, 17, 33),
  (1, 1, 17, 34),
  (1, 1, 17, 35),
  (1, 1, 18, 29),
  (1, 1, 18, 31),
  (1, 1, 18, 33),
  (1, 1, 18, 34),
  (1, 1, 18, 35),
  (1, 1, 19, 29),
  (1, 1, 19, 31),
  (1, 1, 19, 33),
  (1, 1, 19, 34),
  (1, 1, 19, 35),
  (1, 1, 20, 29),
  (1, 1, 20, 31),
  (1, 1, 20, 33),
  (1, 1, 20, 34),
  (1, 1, 20, 35),
  (1, 1, 21, 29),
  (1, 1, 21, 31)
]

def keysAtPart21 : Array (Key) := #[
  (1, 1, 21, 33),
  (1, 1, 21, 34),
  (1, 1, 21, 35),
  (1, 1, 22, 29),
  (1, 1, 22, 31),
  (1, 1, 22, 33),
  (1, 1, 22, 34),
  (1, 1, 22, 35),
  (1, 1, 23, 29),
  (1, 1, 23, 31),
  (1, 1, 23, 33),
  (1, 1, 23, 34),
  (1, 1, 23, 35),
  (1, 1, 24, 29),
  (1, 1, 24, 31),
  (1, 1, 24, 33),
  (1, 1, 24, 34),
  (1, 1, 24, 35),
  (1, 1, 25, 29),
  (1, 1, 25, 31)
]

def keysAtPart22 : Array (Key) := #[
  (1, 1, 25, 33),
  (1, 1, 25, 34),
  (1, 1, 25, 35),
  (1, 1, 27, 29),
  (1, 1, 27, 31),
  (1, 1, 27, 33),
  (1, 1, 27, 34),
  (1, 1, 27, 35),
  (1, 2, 1, 3),
  (1, 2, 1, 4),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 10),
  (1, 2, 1, 11),
  (1, 2, 1, 12),
  (1, 2, 1, 13),
  (1, 2, 1, 14)
]

def keysAtPart23 : Array (Key) := #[
  (1, 2, 1, 15),
  (1, 2, 1, 16),
  (1, 2, 1, 17),
  (1, 2, 1, 18),
  (1, 2, 1, 19),
  (1, 2, 1, 20),
  (1, 2, 1, 21),
  (1, 2, 1, 22),
  (1, 2, 1, 23),
  (1, 2, 1, 24),
  (1, 2, 1, 25),
  (1, 2, 1, 28),
  (1, 2, 1, 29),
  (1, 2, 3, 6),
  (1, 2, 3, 10),
  (1, 2, 3, 24),
  (1, 2, 3, 25),
  (1, 2, 3, 26),
  (1, 2, 3, 28),
  (1, 2, 3, 29)
]

def keysAtPart24 : Array (Key) := #[
  (1, 2, 3, 30),
  (1, 2, 3, 31),
  (1, 2, 3, 32),
  (1, 2, 3, 33),
  (1, 2, 3, 34),
  (1, 2, 3, 35),
  (1, 2, 4, 26),
  (1, 2, 4, 28),
  (1, 2, 4, 29),
  (1, 2, 4, 30),
  (1, 2, 4, 31),
  (1, 2, 4, 32),
  (1, 2, 4, 33),
  (1, 2, 4, 34),
  (1, 2, 4, 35),
  (1, 2, 5, 10),
  (1, 2, 5, 26),
  (1, 2, 5, 28),
  (1, 2, 5, 29),
  (1, 2, 5, 30)
]

def keysAtPart25 : Array (Key) := #[
  (1, 2, 5, 31),
  (1, 2, 5, 32),
  (1, 2, 5, 33),
  (1, 2, 5, 34),
  (1, 2, 5, 35),
  (1, 2, 6, 21),
  (1, 2, 6, 22),
  (1, 2, 6, 23),
  (1, 2, 6, 26),
  (1, 2, 6, 28),
  (1, 2, 6, 29),
  (1, 2, 6, 30),
  (1, 2, 6, 31),
  (1, 2, 6, 32),
  (1, 2, 6, 33),
  (1, 2, 6, 34),
  (1, 2, 6, 35),
  (1, 2, 7, 21),
  (1, 2, 7, 22),
  (1, 2, 7, 26)
]

def keysAtPart26 : Array (Key) := #[
  (1, 2, 7, 28),
  (1, 2, 7, 29),
  (1, 2, 7, 30),
  (1, 2, 7, 31),
  (1, 2, 7, 32),
  (1, 2, 7, 33),
  (1, 2, 7, 34),
  (1, 2, 7, 35),
  (1, 2, 8, 26),
  (1, 2, 8, 28),
  (1, 2, 8, 29),
  (1, 2, 8, 30),
  (1, 2, 8, 31),
  (1, 2, 8, 32),
  (1, 2, 8, 33),
  (1, 2, 8, 34),
  (1, 2, 8, 35),
  (1, 2, 9, 26),
  (1, 2, 9, 28),
  (1, 2, 9, 29)
]

def keysAtPart27 : Array (Key) := #[
  (1, 2, 9, 30),
  (1, 2, 9, 31),
  (1, 2, 9, 32),
  (1, 2, 9, 33),
  (1, 2, 9, 34),
  (1, 2, 9, 35),
  (1, 2, 10, 21),
  (1, 2, 10, 22),
  (1, 2, 10, 23),
  (1, 2, 10, 26),
  (1, 2, 10, 28),
  (1, 2, 10, 29),
  (1, 2, 10, 30),
  (1, 2, 10, 31),
  (1, 2, 10, 32),
  (1, 2, 10, 33),
  (1, 2, 10, 34),
  (1, 2, 10, 35),
  (1, 2, 11, 26),
  (1, 2, 11, 28)
]

def keysAtPart28 : Array (Key) := #[
  (1, 2, 11, 29),
  (1, 2, 11, 30),
  (1, 2, 11, 31),
  (1, 2, 11, 32),
  (1, 2, 11, 33),
  (1, 2, 11, 34),
  (1, 2, 11, 35),
  (1, 2, 12, 26),
  (1, 2, 12, 28),
  (1, 2, 12, 29),
  (1, 2, 12, 30),
  (1, 2, 12, 31),
  (1, 2, 12, 32),
  (1, 2, 12, 33),
  (1, 2, 12, 34),
  (1, 2, 12, 35),
  (1, 2, 13, 26),
  (1, 2, 13, 28),
  (1, 2, 13, 29),
  (1, 2, 13, 30)
]

def keysAtPart29 : Array (Key) := #[
  (1, 2, 13, 31),
  (1, 2, 13, 32),
  (1, 2, 13, 33),
  (1, 2, 13, 34),
  (1, 2, 13, 35),
  (1, 2, 14, 26),
  (1, 2, 14, 28),
  (1, 2, 14, 29),
  (1, 2, 14, 30),
  (1, 2, 14, 31),
  (1, 2, 14, 32),
  (1, 2, 14, 33),
  (1, 2, 14, 34),
  (1, 2, 14, 35),
  (1, 2, 15, 26),
  (1, 2, 15, 28),
  (1, 2, 15, 29),
  (1, 2, 15, 30),
  (1, 2, 15, 31),
  (1, 2, 15, 32)
]

def keysAtPart30 : Array (Key) := #[
  (1, 2, 15, 33),
  (1, 2, 15, 34),
  (1, 2, 15, 35),
  (1, 2, 16, 26),
  (1, 2, 16, 28),
  (1, 2, 16, 29),
  (1, 2, 16, 30),
  (1, 2, 16, 31),
  (1, 2, 16, 32),
  (1, 2, 16, 33),
  (1, 2, 16, 34),
  (1, 2, 16, 35),
  (1, 2, 17, 26),
  (1, 2, 17, 28),
  (1, 2, 17, 29),
  (1, 2, 17, 30),
  (1, 2, 17, 31),
  (1, 2, 17, 32),
  (1, 2, 17, 33),
  (1, 2, 17, 34)
]

def keysAtPart31 : Array (Key) := #[
  (1, 2, 17, 35),
  (1, 2, 18, 26),
  (1, 2, 18, 28),
  (1, 2, 18, 29),
  (1, 2, 18, 30),
  (1, 2, 18, 31),
  (1, 2, 18, 32),
  (1, 2, 18, 33),
  (1, 2, 18, 34),
  (1, 2, 18, 35),
  (1, 2, 19, 26),
  (1, 2, 19, 28),
  (1, 2, 19, 29),
  (1, 2, 19, 30),
  (1, 2, 19, 31),
  (1, 2, 19, 32),
  (1, 2, 19, 33),
  (1, 2, 19, 34),
  (1, 2, 19, 35),
  (1, 2, 20, 26)
]

def keysAtPart32 : Array (Key) := #[
  (1, 2, 20, 28),
  (1, 2, 20, 29),
  (1, 2, 20, 30),
  (1, 2, 20, 31),
  (1, 2, 20, 32),
  (1, 2, 20, 33),
  (1, 2, 20, 34),
  (1, 2, 20, 35),
  (1, 2, 21, 24),
  (1, 2, 21, 25),
  (1, 2, 21, 26),
  (1, 2, 21, 28),
  (1, 2, 21, 29),
  (1, 2, 21, 30),
  (1, 2, 21, 31),
  (1, 2, 21, 32),
  (1, 2, 21, 33),
  (1, 2, 21, 34),
  (1, 2, 21, 35),
  (1, 2, 22, 24)
]

def keysAtPart33 : Array (Key) := #[
  (1, 2, 22, 25),
  (1, 2, 22, 26),
  (1, 2, 22, 28),
  (1, 2, 22, 29),
  (1, 2, 22, 30),
  (1, 2, 22, 31),
  (1, 2, 22, 32),
  (1, 2, 22, 33),
  (1, 2, 22, 34),
  (1, 2, 22, 35),
  (1, 2, 23, 24),
  (1, 2, 23, 26),
  (1, 2, 23, 28),
  (1, 2, 23, 29),
  (1, 2, 23, 30),
  (1, 2, 23, 31),
  (1, 2, 23, 32),
  (1, 2, 23, 33),
  (1, 2, 23, 34),
  (1, 2, 23, 35)
]

def keysAtPart34 : Array (Key) := #[
  (1, 2, 24, 26),
  (1, 2, 24, 28),
  (1, 2, 24, 29),
  (1, 2, 24, 30),
  (1, 2, 24, 31),
  (1, 2, 24, 32),
  (1, 2, 24, 33),
  (1, 2, 24, 34),
  (1, 2, 24, 35),
  (1, 2, 25, 26),
  (1, 2, 25, 28),
  (1, 2, 25, 29),
  (1, 2, 25, 30),
  (1, 2, 25, 31),
  (1, 2, 25, 32),
  (1, 2, 25, 33),
  (1, 2, 25, 34),
  (1, 2, 25, 35),
  (1, 2, 28, 35),
  (1, 2, 29, 35)
]

def keysAtPart35 : Array (Key) := #[
  (1, 3, 2, 26),
  (1, 3, 2, 30),
  (1, 3, 2, 31),
  (1, 3, 2, 32),
  (1, 3, 2, 33),
  (1, 3, 2, 34),
  (1, 3, 2, 35),
  (1, 3, 5, 6),
  (1, 3, 5, 7),
  (1, 3, 5, 8),
  (1, 3, 5, 9),
  (1, 3, 5, 10),
  (1, 3, 5, 11),
  (1, 3, 5, 12),
  (1, 3, 5, 13),
  (1, 3, 5, 14),
  (1, 3, 5, 15),
  (1, 3, 5, 16),
  (1, 3, 5, 17),
  (1, 3, 5, 18)
]

def keysAtPart36 : Array (Key) := #[
  (1, 3, 5, 19),
  (1, 3, 5, 20),
  (1, 3, 5, 21),
  (1, 3, 5, 22),
  (1, 3, 5, 23),
  (1, 3, 5, 24),
  (1, 3, 5, 25),
  (1, 3, 5, 26),
  (1, 3, 5, 27),
  (1, 3, 5, 28),
  (1, 3, 5, 29),
  (1, 3, 5, 30),
  (1, 3, 5, 31),
  (1, 3, 5, 32),
  (1, 3, 5, 33),
  (1, 3, 5, 34),
  (1, 3, 5, 35),
  (1, 3, 6, 7),
  (1, 3, 6, 8),
  (1, 3, 6, 9)
]

def keysAtPart37 : Array (Key) := #[
  (1, 3, 6, 10),
  (1, 3, 6, 11),
  (1, 3, 6, 12),
  (1, 3, 6, 13),
  (1, 3, 6, 14),
  (1, 3, 6, 15),
  (1, 3, 6, 16),
  (1, 3, 6, 17),
  (1, 3, 6, 18),
  (1, 3, 6, 19),
  (1, 3, 6, 20),
  (1, 3, 6, 21),
  (1, 3, 6, 25),
  (1, 3, 6, 26),
  (1, 3, 6, 27),
  (1, 3, 6, 28),
  (1, 3, 6, 29),
  (1, 3, 6, 30),
  (1, 3, 6, 31),
  (1, 3, 6, 32)
]

def keysAtPart38 : Array (Key) := #[
  (1, 3, 6, 33),
  (1, 3, 6, 34),
  (1, 3, 6, 35),
  (1, 3, 7, 16),
  (1, 3, 7, 19),
  (1, 3, 7, 20),
  (1, 3, 7, 21),
  (1, 3, 7, 22),
  (1, 3, 7, 23),
  (1, 3, 7, 24),
  (1, 3, 7, 25),
  (1, 3, 7, 26),
  (1, 3, 7, 27),
  (1, 3, 7, 28),
  (1, 3, 7, 29),
  (1, 3, 7, 30),
  (1, 3, 7, 31),
  (1, 3, 7, 32),
  (1, 3, 7, 33),
  (1, 3, 7, 34)
]

def keysAtPart39 : Array (Key) := #[
  (1, 3, 7, 35),
  (1, 3, 8, 20),
  (1, 3, 8, 22),
  (1, 3, 8, 24),
  (1, 3, 8, 26),
  (1, 3, 8, 30),
  (1, 3, 8, 31),
  (1, 3, 8, 32),
  (1, 3, 8, 33),
  (1, 3, 8, 34),
  (1, 3, 8, 35),
  (1, 3, 9, 20),
  (1, 3, 9, 22),
  (1, 3, 9, 24),
  (1, 3, 9, 26),
  (1, 3, 9, 30),
  (1, 3, 9, 31),
  (1, 3, 9, 32),
  (1, 3, 9, 33),
  (1, 3, 9, 34)
]

def keysAtPart40 : Array (Key) := #[
  (1, 3, 9, 35),
  (1, 3, 10, 20),
  (1, 3, 10, 22),
  (1, 3, 10, 24),
  (1, 3, 10, 26),
  (1, 3, 10, 30),
  (1, 3, 10, 31),
  (1, 3, 10, 32),
  (1, 3, 10, 33),
  (1, 3, 10, 34),
  (1, 3, 10, 35),
  (1, 3, 11, 20),
  (1, 3, 11, 22),
  (1, 3, 11, 24),
  (1, 3, 11, 26),
  (1, 3, 11, 30),
  (1, 3, 11, 31),
  (1, 3, 11, 32),
  (1, 3, 11, 33),
  (1, 3, 11, 34)
]

def keysAtPart41 : Array (Key) := #[
  (1, 3, 11, 35),
  (1, 3, 12, 20),
  (1, 3, 12, 22),
  (1, 3, 12, 24),
  (1, 3, 12, 26),
  (1, 3, 12, 30),
  (1, 3, 12, 31),
  (1, 3, 12, 32),
  (1, 3, 12, 33),
  (1, 3, 12, 34),
  (1, 3, 12, 35),
  (1, 3, 13, 20),
  (1, 3, 13, 22),
  (1, 3, 13, 24),
  (1, 3, 13, 26),
  (1, 3, 13, 30),
  (1, 3, 13, 31),
  (1, 3, 13, 32),
  (1, 3, 13, 33),
  (1, 3, 13, 34)
]

def keysAtPart42 : Array (Key) := #[
  (1, 3, 13, 35),
  (1, 3, 14, 20),
  (1, 3, 14, 22),
  (1, 3, 14, 24),
  (1, 3, 14, 26),
  (1, 3, 14, 30),
  (1, 3, 14, 31),
  (1, 3, 14, 32),
  (1, 3, 14, 33),
  (1, 3, 14, 34),
  (1, 3, 14, 35),
  (1, 3, 15, 20),
  (1, 3, 15, 22),
  (1, 3, 15, 24),
  (1, 3, 15, 26),
  (1, 3, 15, 30),
  (1, 3, 15, 31),
  (1, 3, 15, 32),
  (1, 3, 15, 33),
  (1, 3, 15, 34)
]

def keysAtPart43 : Array (Key) := #[
  (1, 3, 15, 35),
  (1, 3, 16, 19),
  (1, 3, 16, 20),
  (1, 3, 16, 21),
  (1, 3, 16, 22),
  (1, 3, 16, 23),
  (1, 3, 16, 24),
  (1, 3, 16, 25),
  (1, 3, 16, 26),
  (1, 3, 16, 28),
  (1, 3, 16, 30),
  (1, 3, 16, 31),
  (1, 3, 16, 32),
  (1, 3, 16, 33),
  (1, 3, 16, 34),
  (1, 3, 16, 35),
  (1, 3, 17, 20),
  (1, 3, 17, 22),
  (1, 3, 17, 24),
  (1, 3, 17, 26)
]

def keysAtPart44 : Array (Key) := #[
  (1, 3, 17, 30),
  (1, 3, 17, 31),
  (1, 3, 17, 32),
  (1, 3, 17, 33),
  (1, 3, 17, 34),
  (1, 3, 17, 35),
  (1, 3, 18, 20),
  (1, 3, 18, 22),
  (1, 3, 18, 24),
  (1, 3, 18, 26),
  (1, 3, 18, 30),
  (1, 3, 18, 31),
  (1, 3, 18, 32),
  (1, 3, 18, 33),
  (1, 3, 18, 34),
  (1, 3, 18, 35),
  (1, 3, 19, 26),
  (1, 3, 19, 28),
  (1, 3, 19, 30),
  (1, 3, 19, 31)
]

def keysAtPart45 : Array (Key) := #[
  (1, 3, 19, 32),
  (1, 3, 19, 33),
  (1, 3, 19, 34),
  (1, 3, 19, 35),
  (1, 3, 20, 22),
  (1, 3, 20, 23),
  (1, 3, 20, 24),
  (1, 3, 20, 26),
  (1, 3, 20, 28),
  (1, 3, 20, 29),
  (1, 3, 20, 30),
  (1, 3, 20, 31),
  (1, 3, 20, 32),
  (1, 3, 21, 26),
  (1, 3, 21, 28),
  (1, 3, 21, 30),
  (1, 3, 21, 31),
  (1, 3, 21, 32),
  (1, 3, 21, 33),
  (1, 3, 21, 34)
]

def keysAtPart46 : Array (Key) := #[
  (1, 3, 21, 35),
  (1, 3, 22, 26),
  (1, 3, 22, 27),
  (1, 3, 22, 28),
  (1, 3, 22, 29),
  (1, 3, 22, 30),
  (1, 3, 22, 31),
  (1, 3, 22, 32),
  (1, 3, 23, 26),
  (1, 3, 23, 28),
  (1, 3, 23, 30),
  (1, 3, 23, 31),
  (1, 3, 23, 32),
  (1, 3, 23, 33),
  (1, 3, 23, 34),
  (1, 3, 23, 35),
  (1, 3, 24, 25),
  (1, 3, 24, 26),
  (1, 3, 24, 27),
  (1, 3, 24, 28)
]

def keysAtPart47 : Array (Key) := #[
  (1, 3, 24, 29),
  (1, 3, 24, 30),
  (1, 3, 24, 31),
  (1, 3, 24, 32),
  (1, 3, 25, 26),
  (1, 3, 25, 28),
  (1, 3, 25, 30),
  (1, 3, 25, 31),
  (1, 3, 25, 32),
  (1, 3, 25, 33),
  (1, 3, 25, 34),
  (1, 3, 25, 35),
  (1, 3, 26, 27),
  (1, 3, 26, 28),
  (1, 3, 26, 31),
  (1, 3, 26, 32),
  (1, 3, 26, 33),
  (1, 3, 27, 30),
  (1, 3, 27, 31),
  (1, 3, 27, 32)
]

def keysAtPart48 : Array (Key) := #[
  (1, 3, 27, 33),
  (1, 3, 27, 34),
  (1, 3, 27, 35),
  (1, 3, 28, 30),
  (1, 3, 28, 31),
  (1, 3, 28, 32),
  (1, 3, 28, 33),
  (1, 3, 28, 34),
  (1, 3, 28, 35),
  (1, 4, 0, 1),
  (1, 4, 0, 6),
  (1, 4, 0, 7),
  (1, 4, 0, 8),
  (1, 4, 0, 9),
  (1, 4, 0, 10),
  (1, 4, 0, 11),
  (1, 4, 0, 12),
  (1, 4, 0, 13),
  (1, 4, 0, 14),
  (1, 4, 0, 15)
]

def keysAtPart49 : Array (Key) := #[
  (1, 4, 0, 16),
  (1, 4, 0, 17),
  (1, 4, 0, 18),
  (1, 4, 0, 19),
  (1, 4, 0, 20),
  (1, 4, 0, 21),
  (1, 4, 0, 22),
  (1, 4, 0, 23),
  (1, 4, 0, 24),
  (1, 4, 0, 25),
  (1, 4, 0, 26),
  (1, 4, 0, 27),
  (1, 4, 0, 28),
  (1, 4, 1, 3),
  (1, 4, 1, 6),
  (1, 4, 1, 29),
  (1, 4, 1, 30),
  (1, 4, 1, 31),
  (1, 4, 1, 32),
  (1, 4, 1, 33)
]

def keysAtPart50 : Array (Key) := #[
  (1, 4, 1, 34),
  (1, 4, 1, 35),
  (1, 4, 3, 6),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 9),
  (1, 4, 3, 10),
  (1, 4, 3, 11),
  (1, 4, 3, 12),
  (1, 4, 3, 13),
  (1, 4, 3, 14),
  (1, 4, 3, 15),
  (1, 4, 3, 16),
  (1, 4, 3, 17),
  (1, 4, 3, 18),
  (1, 4, 3, 19),
  (1, 4, 3, 20),
  (1, 4, 3, 21),
  (1, 4, 3, 22),
  (1, 4, 3, 23)
]

def keysAtPart51 : Array (Key) := #[
  (1, 4, 3, 24),
  (1, 4, 3, 25),
  (1, 4, 3, 26),
  (1, 4, 3, 27),
  (1, 4, 3, 28),
  (1, 4, 6, 7),
  (1, 4, 6, 8),
  (1, 4, 6, 9),
  (1, 4, 6, 10),
  (1, 4, 6, 11),
  (1, 4, 6, 12),
  (1, 4, 6, 13),
  (1, 4, 6, 14),
  (1, 4, 6, 15),
  (1, 4, 6, 16),
  (1, 4, 6, 17),
  (1, 4, 6, 18),
  (1, 4, 6, 19),
  (1, 4, 6, 20),
  (1, 4, 6, 21)
]

def keysAtPart52 : Array (Key) := #[
  (1, 4, 6, 22),
  (1, 4, 6, 23),
  (1, 4, 6, 24),
  (1, 4, 6, 25),
  (1, 4, 6, 27),
  (1, 4, 6, 28),
  (1, 4, 6, 29),
  (1, 4, 6, 30),
  (1, 4, 6, 31),
  (1, 4, 6, 32),
  (1, 4, 6, 33),
  (1, 4, 6, 34),
  (1, 4, 6, 35),
  (1, 4, 7, 8),
  (1, 4, 7, 10),
  (1, 4, 7, 11),
  (1, 4, 7, 12),
  (1, 4, 7, 13),
  (1, 4, 7, 14),
  (1, 4, 7, 27)
]

def keysAtPart53 : Array (Key) := #[
  (1, 4, 7, 29),
  (1, 4, 7, 30),
  (1, 4, 7, 31),
  (1, 4, 7, 32),
  (1, 4, 7, 33),
  (1, 4, 8, 9),
  (1, 4, 8, 22),
  (1, 4, 8, 23),
  (1, 4, 8, 24),
  (1, 4, 8, 25),
  (1, 4, 8, 27),
  (1, 4, 8, 28),
  (1, 4, 8, 29),
  (1, 4, 8, 30),
  (1, 4, 8, 31),
  (1, 4, 8, 32),
  (1, 4, 8, 33),
  (1, 4, 8, 34),
  (1, 4, 8, 35),
  (1, 4, 9, 10)
]

def keysAtPart54 : Array (Key) := #[
  (1, 4, 9, 11),
  (1, 4, 9, 12),
  (1, 4, 9, 13),
  (1, 4, 9, 14),
  (1, 4, 9, 27),
  (1, 4, 9, 29),
  (1, 4, 9, 30),
  (1, 4, 9, 31),
  (1, 4, 9, 32),
  (1, 4, 9, 33),
  (1, 4, 10, 27),
  (1, 4, 10, 28),
  (1, 4, 10, 29),
  (1, 4, 10, 30),
  (1, 4, 10, 31),
  (1, 4, 10, 32),
  (1, 4, 10, 33),
  (1, 4, 11, 20),
  (1, 4, 11, 21),
  (1, 4, 11, 22)
]

def keysAtPart55 : Array (Key) := #[
  (1, 4, 11, 23),
  (1, 4, 11, 24),
  (1, 4, 11, 25),
  (1, 4, 11, 29),
  (1, 4, 11, 30),
  (1, 4, 11, 31),
  (1, 4, 11, 32),
  (1, 4, 11, 33),
  (1, 4, 11, 34),
  (1, 4, 11, 35),
  (1, 4, 12, 29),
  (1, 4, 12, 30),
  (1, 4, 12, 31),
  (1, 4, 12, 32),
  (1, 4, 12, 33),
  (1, 4, 13, 20),
  (1, 4, 13, 21),
  (1, 4, 13, 22),
  (1, 4, 13, 23),
  (1, 4, 13, 24)
]

def keysAtPart56 : Array (Key) := #[
  (1, 4, 13, 25),
  (1, 4, 13, 29),
  (1, 4, 13, 30),
  (1, 4, 13, 31),
  (1, 4, 13, 32),
  (1, 4, 13, 33),
  (1, 4, 13, 34),
  (1, 4, 13, 35),
  (1, 4, 14, 29),
  (1, 4, 14, 30),
  (1, 4, 14, 31),
  (1, 4, 14, 32),
  (1, 4, 14, 33),
  (1, 4, 15, 29),
  (1, 4, 15, 30),
  (1, 4, 15, 31),
  (1, 4, 15, 32),
  (1, 4, 15, 33),
  (1, 4, 16, 29),
  (1, 4, 16, 30)
]

def keysAtPart57 : Array (Key) := #[
  (1, 4, 16, 31),
  (1, 4, 16, 32),
  (1, 4, 16, 33),
  (1, 4, 17, 29),
  (1, 4, 17, 30),
  (1, 4, 17, 31),
  (1, 4, 17, 32),
  (1, 4, 17, 33),
  (1, 4, 18, 29),
  (1, 4, 18, 30),
  (1, 4, 18, 31),
  (1, 4, 18, 32),
  (1, 4, 18, 33),
  (1, 4, 19, 29),
  (1, 4, 19, 30),
  (1, 4, 19, 31),
  (1, 4, 19, 32),
  (1, 4, 19, 33),
  (1, 4, 20, 27),
  (1, 4, 20, 28)
]

def keysAtPart58 : Array (Key) := #[
  (1, 4, 20, 29),
  (1, 4, 20, 30),
  (1, 4, 20, 31),
  (1, 4, 20, 32),
  (1, 4, 20, 33),
  (1, 4, 21, 27),
  (1, 4, 21, 28),
  (1, 4, 21, 29),
  (1, 4, 21, 30),
  (1, 4, 21, 31),
  (1, 4, 21, 32),
  (1, 4, 21, 33),
  (1, 4, 22, 27),
  (1, 4, 22, 28),
  (1, 4, 22, 29),
  (1, 4, 22, 30),
  (1, 4, 22, 31),
  (1, 4, 22, 32),
  (1, 4, 22, 33),
  (1, 4, 23, 27)
]

def keysAtPart59 : Array (Key) := #[
  (1, 4, 23, 28),
  (1, 4, 23, 29),
  (1, 4, 23, 30),
  (1, 4, 23, 31),
  (1, 4, 23, 32),
  (1, 4, 23, 33),
  (1, 4, 24, 27),
  (1, 4, 24, 28),
  (1, 4, 24, 29),
  (1, 4, 24, 30),
  (1, 4, 24, 31),
  (1, 4, 24, 32),
  (1, 4, 24, 33),
  (1, 4, 25, 27),
  (1, 4, 25, 28),
  (1, 4, 25, 29),
  (1, 4, 25, 30),
  (1, 4, 25, 31),
  (1, 4, 25, 32),
  (1, 4, 25, 33)
]

def keysAtPart60 : Array (Key) := #[
  (1, 4, 26, 29),
  (1, 4, 26, 30),
  (1, 4, 26, 31),
  (1, 4, 26, 32),
  (1, 4, 26, 33),
  (1, 4, 27, 29),
  (1, 4, 27, 30),
  (1, 4, 27, 31),
  (1, 4, 27, 32),
  (1, 4, 27, 33),
  (1, 4, 27, 34),
  (1, 4, 27, 35),
  (1, 4, 28, 29),
  (1, 4, 28, 30),
  (1, 4, 28, 31),
  (1, 4, 28, 32),
  (1, 4, 28, 33),
  (1, 4, 28, 34),
  (1, 4, 28, 35),
  (1, 5, 2, 4)
]

def keysAtPart61 : Array (Key) := #[
  (1, 5, 2, 26),
  (1, 5, 2, 29),
  (1, 5, 2, 30),
  (1, 5, 2, 31),
  (1, 5, 2, 32),
  (1, 5, 2, 33),
  (1, 5, 2, 34),
  (1, 5, 2, 35),
  (1, 5, 4, 7),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 4, 11),
  (1, 5, 4, 12),
  (1, 5, 4, 13),
  (1, 5, 4, 14),
  (1, 5, 4, 15),
  (1, 5, 4, 16),
  (1, 5, 4, 17),
  (1, 5, 4, 18)
]

def keysAtPart62 : Array (Key) := #[
  (1, 5, 4, 19),
  (1, 5, 4, 20),
  (1, 5, 4, 21),
  (1, 5, 4, 22),
  (1, 5, 4, 23),
  (1, 5, 4, 24),
  (1, 5, 4, 25),
  (1, 5, 4, 27),
  (1, 5, 4, 28),
  (1, 5, 7, 8),
  (1, 5, 7, 9),
  (1, 5, 7, 10),
  (1, 5, 7, 11),
  (1, 5, 7, 12),
  (1, 5, 7, 13),
  (1, 5, 7, 14),
  (1, 5, 7, 15),
  (1, 5, 7, 16),
  (1, 5, 7, 17),
  (1, 5, 7, 18)
]

def keysAtPart63 : Array (Key) := #[
  (1, 5, 7, 19),
  (1, 5, 7, 20),
  (1, 5, 7, 21),
  (1, 5, 7, 22),
  (1, 5, 7, 23),
  (1, 5, 7, 24),
  (1, 5, 7, 25),
  (1, 5, 7, 26),
  (1, 5, 7, 27),
  (1, 5, 7, 28),
  (1, 5, 7, 29),
  (1, 5, 7, 30),
  (1, 5, 7, 31),
  (1, 5, 7, 32),
  (1, 5, 7, 33),
  (1, 5, 7, 34),
  (1, 5, 7, 35),
  (1, 5, 8, 15),
  (1, 5, 8, 26),
  (1, 5, 8, 29)
]

def keysAtPart64 : Array (Key) := #[
  (1, 5, 8, 30),
  (1, 5, 8, 31),
  (1, 5, 8, 32),
  (1, 5, 8, 33),
  (1, 5, 8, 34),
  (1, 5, 8, 35),
  (1, 5, 9, 11),
  (1, 5, 9, 12),
  (1, 5, 9, 13),
  (1, 5, 9, 14),
  (1, 5, 9, 15),
  (1, 5, 9, 26),
  (1, 5, 9, 29),
  (1, 5, 9, 32),
  (1, 5, 9, 33),
  (1, 5, 9, 34),
  (1, 5, 10, 15),
  (1, 5, 10, 26),
  (1, 5, 10, 29),
  (1, 5, 10, 30)
]

def keysAtPart65 : Array (Key) := #[
  (1, 5, 10, 31),
  (1, 5, 10, 32),
  (1, 5, 10, 33),
  (1, 5, 10, 34),
  (1, 5, 10, 35),
  (1, 5, 11, 15),
  (1, 5, 11, 16),
  (1, 5, 11, 17),
  (1, 5, 11, 18),
  (1, 5, 11, 19),
  (1, 5, 11, 20),
  (1, 5, 11, 21),
  (1, 5, 11, 22),
  (1, 5, 11, 23),
  (1, 5, 11, 24),
  (1, 5, 11, 25),
  (1, 5, 11, 26),
  (1, 5, 11, 28),
  (1, 5, 11, 29),
  (1, 5, 11, 30)
]

def keysAtPart66 : Array (Key) := #[
  (1, 5, 11, 31),
  (1, 5, 11, 32),
  (1, 5, 11, 33),
  (1, 5, 11, 34),
  (1, 5, 11, 35),
  (1, 5, 12, 15),
  (1, 5, 12, 16),
  (1, 5, 12, 17),
  (1, 5, 12, 18),
  (1, 5, 12, 19),
  (1, 5, 12, 20),
  (1, 5, 12, 21),
  (1, 5, 12, 22),
  (1, 5, 12, 23),
  (1, 5, 12, 24),
  (1, 5, 12, 25),
  (1, 5, 12, 26),
  (1, 5, 12, 28),
  (1, 5, 12, 29),
  (1, 5, 12, 30)
]

def keysAtPart67 : Array (Key) := #[
  (1, 5, 12, 31),
  (1, 5, 12, 32),
  (1, 5, 12, 33),
  (1, 5, 12, 34),
  (1, 5, 12, 35),
  (1, 5, 13, 15),
  (1, 5, 13, 16),
  (1, 5, 13, 17),
  (1, 5, 13, 18),
  (1, 5, 13, 19),
  (1, 5, 13, 20),
  (1, 5, 13, 21),
  (1, 5, 13, 22),
  (1, 5, 13, 23),
  (1, 5, 13, 24),
  (1, 5, 13, 25),
  (1, 5, 13, 26),
  (1, 5, 13, 28),
  (1, 5, 13, 30),
  (1, 5, 13, 31)
]

def keysAtPart68 : Array (Key) := #[
  (1, 5, 13, 32),
  (1, 5, 13, 33),
  (1, 5, 13, 34),
  (1, 5, 14, 16),
  (1, 5, 14, 17),
  (1, 5, 14, 18),
  (1, 5, 14, 19),
  (1, 5, 14, 20),
  (1, 5, 14, 21),
  (1, 5, 14, 22),
  (1, 5, 14, 23),
  (1, 5, 14, 24),
  (1, 5, 14, 25),
  (1, 5, 14, 26),
  (1, 5, 14, 28),
  (1, 5, 14, 30),
  (1, 5, 14, 31),
  (1, 5, 14, 32),
  (1, 5, 14, 33),
  (1, 5, 14, 34)
]

def keysAtPart69 : Array (Key) := #[
  (1, 5, 15, 17),
  (1, 5, 15, 18),
  (1, 5, 15, 19),
  (1, 5, 15, 20),
  (1, 5, 15, 21),
  (1, 5, 15, 22),
  (1, 5, 15, 23),
  (1, 5, 15, 24),
  (1, 5, 15, 25),
  (1, 5, 15, 26),
  (1, 5, 15, 27),
  (1, 5, 15, 28),
  (1, 5, 16, 26),
  (1, 5, 17, 26),
  (1, 5, 18, 26),
  (1, 5, 19, 26),
  (1, 5, 20, 26),
  (1, 5, 21, 26),
  (1, 5, 22, 26),
  (1, 5, 23, 26)
]

def keysAtPart70 : Array (Key) := #[
  (1, 5, 24, 26),
  (1, 5, 25, 26),
  (1, 5, 26, 27),
  (1, 5, 26, 28),
  (1, 5, 27, 30),
  (1, 5, 27, 31),
  (1, 5, 27, 32),
  (1, 5, 27, 33),
  (1, 5, 27, 34),
  (1, 5, 28, 33),
  (1, 5, 28, 34),
  (1, 5, 32, 34),
  (1, 6, 0, 1),
  (1, 6, 0, 8),
  (1, 6, 0, 9),
  (1, 6, 0, 10),
  (1, 6, 0, 11),
  (1, 6, 0, 12),
  (1, 6, 0, 13),
  (1, 6, 0, 14)
]

def keysAtPart71 : Array (Key) := #[
  (1, 6, 0, 15),
  (1, 6, 0, 16),
  (1, 6, 0, 17),
  (1, 6, 0, 18),
  (1, 6, 0, 19),
  (1, 6, 0, 20),
  (1, 6, 0, 21),
  (1, 6, 0, 22),
  (1, 6, 0, 23),
  (1, 6, 0, 24),
  (1, 6, 0, 25),
  (1, 6, 0, 26),
  (1, 6, 0, 27),
  (1, 6, 0, 28),
  (1, 6, 0, 29),
  (1, 6, 0, 30),
  (1, 6, 0, 35),
  (1, 6, 1, 3),
  (1, 6, 1, 5),
  (1, 6, 1, 13)
]

def keysAtPart72 : Array (Key) := #[
  (1, 6, 1, 14),
  (1, 6, 1, 16),
  (1, 6, 1, 29),
  (1, 6, 1, 30),
  (1, 6, 1, 31),
  (1, 6, 1, 32),
  (1, 6, 1, 33),
  (1, 6, 1, 34),
  (1, 6, 3, 8),
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 3, 11),
  (1, 6, 3, 12),
  (1, 6, 3, 13),
  (1, 6, 3, 14),
  (1, 6, 3, 15),
  (1, 6, 3, 16),
  (1, 6, 3, 17),
  (1, 6, 3, 18),
  (1, 6, 3, 19)
]

def keysAtPart73 : Array (Key) := #[
  (1, 6, 3, 20),
  (1, 6, 3, 21),
  (1, 6, 3, 22),
  (1, 6, 3, 23),
  (1, 6, 3, 24),
  (1, 6, 3, 25),
  (1, 6, 3, 26),
  (1, 6, 3, 27),
  (1, 6, 3, 28),
  (1, 6, 3, 29),
  (1, 6, 3, 30),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 5, 14),
  (1, 6, 5, 15),
  (1, 6, 5, 16)
]

def keysAtPart74 : Array (Key) := #[
  (1, 6, 5, 17),
  (1, 6, 5, 18),
  (1, 6, 5, 19),
  (1, 6, 5, 20),
  (1, 6, 5, 21),
  (1, 6, 5, 22),
  (1, 6, 5, 23),
  (1, 6, 5, 24),
  (1, 6, 5, 25),
  (1, 6, 5, 26),
  (1, 6, 5, 27),
  (1, 6, 5, 28),
  (1, 6, 5, 29),
  (1, 6, 5, 30),
  (1, 6, 8, 9),
  (1, 6, 8, 10),
  (1, 6, 8, 11),
  (1, 6, 8, 12),
  (1, 6, 8, 13),
  (1, 6, 8, 14)
]

def keysAtPart75 : Array (Key) := #[
  (1, 6, 8, 15),
  (1, 6, 8, 16),
  (1, 6, 8, 17),
  (1, 6, 8, 18),
  (1, 6, 8, 19),
  (1, 6, 8, 20),
  (1, 6, 8, 21),
  (1, 6, 8, 22),
  (1, 6, 8, 23),
  (1, 6, 8, 24),
  (1, 6, 8, 25),
  (1, 6, 8, 26),
  (1, 6, 8, 27),
  (1, 6, 8, 28),
  (1, 6, 8, 29),
  (1, 6, 8, 30),
  (1, 6, 8, 31),
  (1, 6, 8, 32),
  (1, 6, 8, 33),
  (1, 6, 8, 34)
]

def keysAtPart76 : Array (Key) := #[
  (1, 6, 8, 35),
  (1, 6, 9, 29),
  (1, 6, 9, 30),
  (1, 6, 9, 31),
  (1, 6, 9, 32),
  (1, 6, 9, 33),
  (1, 6, 9, 34),
  (1, 6, 10, 13),
  (1, 6, 10, 14),
  (1, 6, 10, 16),
  (1, 6, 10, 27),
  (1, 6, 10, 29),
  (1, 6, 10, 30),
  (1, 6, 10, 31),
  (1, 6, 10, 32),
  (1, 6, 10, 33),
  (1, 6, 10, 34),
  (1, 6, 10, 35),
  (1, 6, 11, 27),
  (1, 6, 11, 29)
]

def keysAtPart77 : Array (Key) := #[
  (1, 6, 11, 30),
  (1, 6, 11, 31),
  (1, 6, 11, 32),
  (1, 6, 11, 33),
  (1, 6, 11, 34),
  (1, 6, 11, 35),
  (1, 6, 12, 27),
  (1, 6, 12, 29),
  (1, 6, 12, 30),
  (1, 6, 12, 31),
  (1, 6, 12, 32),
  (1, 6, 12, 33),
  (1, 6, 12, 34),
  (1, 6, 12, 35),
  (1, 6, 13, 29),
  (1, 6, 13, 30),
  (1, 6, 13, 31),
  (1, 6, 13, 32),
  (1, 6, 13, 33),
  (1, 6, 13, 34)
]

def keysAtPart78 : Array (Key) := #[
  (1, 6, 14, 29),
  (1, 6, 14, 30),
  (1, 6, 14, 31),
  (1, 6, 14, 32),
  (1, 6, 14, 33),
  (1, 6, 14, 34),
  (1, 6, 15, 29),
  (1, 6, 15, 30),
  (1, 6, 15, 31),
  (1, 6, 15, 32),
  (1, 6, 15, 33),
  (1, 6, 15, 34),
  (1, 6, 16, 29),
  (1, 6, 16, 30),
  (1, 6, 16, 31),
  (1, 6, 16, 32),
  (1, 6, 16, 33),
  (1, 6, 16, 34),
  (1, 6, 17, 29),
  (1, 6, 17, 30)
]

def keysAtPart79 : Array (Key) := #[
  (1, 6, 17, 31),
  (1, 6, 17, 32),
  (1, 6, 17, 33),
  (1, 6, 17, 34),
  (1, 6, 18, 29),
  (1, 6, 18, 30),
  (1, 6, 18, 31),
  (1, 6, 18, 32),
  (1, 6, 18, 33),
  (1, 6, 18, 34),
  (1, 6, 19, 29),
  (1, 6, 19, 30),
  (1, 6, 19, 31),
  (1, 6, 19, 32),
  (1, 6, 19, 33),
  (1, 6, 19, 34),
  (1, 6, 20, 29),
  (1, 6, 20, 30),
  (1, 6, 20, 31),
  (1, 6, 20, 32)
]

def keysAtPart80 : Array (Key) := #[
  (1, 6, 20, 33),
  (1, 6, 20, 34),
  (1, 6, 21, 29),
  (1, 6, 21, 30),
  (1, 6, 21, 31),
  (1, 6, 21, 32),
  (1, 6, 21, 33),
  (1, 6, 21, 34),
  (1, 6, 22, 29),
  (1, 6, 22, 30),
  (1, 6, 22, 31),
  (1, 6, 22, 32),
  (1, 6, 22, 33),
  (1, 6, 22, 34),
  (1, 6, 23, 29),
  (1, 6, 23, 30),
  (1, 6, 23, 31),
  (1, 6, 23, 32),
  (1, 6, 23, 33),
  (1, 6, 23, 34)
]

def keysAtPart81 : Array (Key) := #[
  (1, 6, 24, 29),
  (1, 6, 24, 30),
  (1, 6, 24, 31),
  (1, 6, 24, 32),
  (1, 6, 24, 33),
  (1, 6, 24, 34),
  (1, 6, 25, 29),
  (1, 6, 25, 30),
  (1, 6, 25, 31),
  (1, 6, 25, 32),
  (1, 6, 25, 33),
  (1, 6, 25, 34),
  (1, 6, 26, 29),
  (1, 6, 26, 30),
  (1, 6, 26, 31),
  (1, 6, 26, 32),
  (1, 6, 26, 33),
  (1, 6, 26, 34),
  (1, 6, 27, 31),
  (1, 6, 27, 32)
]

def keysAtPart82 : Array (Key) := #[
  (1, 6, 27, 34),
  (1, 6, 28, 29),
  (1, 6, 28, 30),
  (1, 6, 28, 31),
  (1, 6, 28, 32),
  (1, 6, 28, 33),
  (1, 6, 28, 34),
  (1, 6, 29, 31),
  (1, 6, 29, 32),
  (1, 6, 29, 34),
  (1, 6, 30, 31),
  (1, 6, 30, 32),
  (1, 6, 30, 34),
  (1, 7, 2, 4),
  (1, 7, 2, 6),
  (1, 7, 2, 25),
  (1, 7, 2, 26),
  (1, 7, 2, 33),
  (1, 7, 2, 34),
  (1, 7, 2, 35)
]

def keysAtPart83 : Array (Key) := #[
  (1, 7, 4, 9),
  (1, 7, 4, 10),
  (1, 7, 4, 11),
  (1, 7, 4, 12),
  (1, 7, 4, 13),
  (1, 7, 4, 14),
  (1, 7, 4, 15),
  (1, 7, 4, 16),
  (1, 7, 4, 17),
  (1, 7, 4, 18),
  (1, 7, 4, 19),
  (1, 7, 4, 20),
  (1, 7, 4, 21),
  (1, 7, 4, 22),
  (1, 7, 4, 23),
  (1, 7, 4, 24),
  (1, 7, 4, 25),
  (1, 7, 4, 27),
  (1, 7, 4, 28),
  (1, 7, 6, 9)
]

def keysAtPart84 : Array (Key) := #[
  (1, 7, 6, 10),
  (1, 7, 6, 11),
  (1, 7, 6, 12),
  (1, 7, 6, 13),
  (1, 7, 6, 14),
  (1, 7, 6, 15),
  (1, 7, 6, 16),
  (1, 7, 6, 17),
  (1, 7, 6, 18),
  (1, 7, 6, 19),
  (1, 7, 6, 20),
  (1, 7, 6, 21),
  (1, 7, 6, 22),
  (1, 7, 6, 23),
  (1, 7, 6, 24),
  (1, 7, 6, 25),
  (1, 7, 6, 27),
  (1, 7, 6, 28),
  (1, 7, 6, 34),
  (1, 7, 9, 10)
]

def keysAtPart85 : Array (Key) := #[
  (1, 7, 9, 11),
  (1, 7, 9, 12),
  (1, 7, 9, 13),
  (1, 7, 9, 14),
  (1, 7, 9, 15),
  (1, 7, 9, 16),
  (1, 7, 9, 17),
  (1, 7, 9, 18),
  (1, 7, 9, 19),
  (1, 7, 9, 20),
  (1, 7, 9, 21),
  (1, 7, 9, 22),
  (1, 7, 9, 23),
  (1, 7, 9, 24),
  (1, 7, 9, 25),
  (1, 7, 9, 26),
  (1, 7, 9, 27),
  (1, 7, 9, 28),
  (1, 7, 9, 29),
  (1, 7, 9, 30)
]

def keysAtPart86 : Array (Key) := #[
  (1, 7, 9, 31),
  (1, 7, 9, 32),
  (1, 7, 9, 33),
  (1, 7, 9, 34),
  (1, 7, 9, 35),
  (1, 7, 10, 25),
  (1, 7, 10, 26),
  (1, 7, 10, 33),
  (1, 7, 10, 34),
  (1, 7, 10, 35),
  (1, 7, 11, 15),
  (1, 7, 11, 16),
  (1, 7, 11, 17),
  (1, 7, 11, 18),
  (1, 7, 11, 19),
  (1, 7, 11, 20),
  (1, 7, 11, 21),
  (1, 7, 11, 22),
  (1, 7, 11, 23),
  (1, 7, 11, 24)
]

def keysAtPart87 : Array (Key) := #[
  (1, 7, 11, 25),
  (1, 7, 11, 26),
  (1, 7, 11, 30),
  (1, 7, 11, 31),
  (1, 7, 11, 32),
  (1, 7, 11, 33),
  (1, 7, 11, 34),
  (1, 7, 11, 35),
  (1, 7, 12, 15),
  (1, 7, 12, 16),
  (1, 7, 12, 17),
  (1, 7, 12, 18),
  (1, 7, 12, 19),
  (1, 7, 12, 20),
  (1, 7, 12, 21),
  (1, 7, 12, 22),
  (1, 7, 12, 23),
  (1, 7, 12, 24),
  (1, 7, 12, 25),
  (1, 7, 12, 26)
]

def keysAtPart88 : Array (Key) := #[
  (1, 7, 12, 30),
  (1, 7, 12, 31),
  (1, 7, 12, 32),
  (1, 7, 12, 33),
  (1, 7, 12, 34),
  (1, 7, 12, 35),
  (1, 7, 13, 15),
  (1, 7, 13, 16),
  (1, 7, 13, 17),
  (1, 7, 13, 18),
  (1, 7, 13, 19),
  (1, 7, 13, 20),
  (1, 7, 13, 21),
  (1, 7, 13, 22),
  (1, 7, 13, 23),
  (1, 7, 13, 24),
  (1, 7, 13, 25),
  (1, 7, 13, 26),
  (1, 7, 13, 30),
  (1, 7, 13, 31)
]

def keysAtPart89 : Array (Key) := #[
  (1, 7, 13, 32),
  (1, 7, 13, 33),
  (1, 7, 13, 34),
  (1, 7, 13, 35),
  (1, 7, 14, 26),
  (1, 7, 14, 33),
  (1, 7, 14, 34),
  (1, 7, 14, 35),
  (1, 7, 15, 26),
  (1, 7, 15, 34),
  (1, 7, 15, 35),
  (1, 7, 16, 26),
  (1, 7, 16, 34),
  (1, 7, 16, 35),
  (1, 7, 17, 26),
  (1, 7, 17, 34),
  (1, 7, 17, 35),
  (1, 7, 18, 26),
  (1, 7, 18, 34),
  (1, 7, 18, 35)
]

def keysAtPart90 : Array (Key) := #[
  (1, 7, 19, 26),
  (1, 7, 19, 34),
  (1, 7, 19, 35),
  (1, 7, 20, 26),
  (1, 7, 20, 34),
  (1, 7, 20, 35),
  (1, 7, 21, 26),
  (1, 7, 21, 34),
  (1, 7, 21, 35),
  (1, 7, 22, 26),
  (1, 7, 22, 34),
  (1, 7, 22, 35),
  (1, 7, 23, 26),
  (1, 7, 23, 34),
  (1, 7, 23, 35),
  (1, 7, 24, 26),
  (1, 7, 24, 34),
  (1, 7, 24, 35),
  (1, 7, 25, 26),
  (1, 7, 25, 27)
]

def keysAtPart91 : Array (Key) := #[
  (1, 7, 25, 28),
  (1, 7, 25, 34),
  (1, 7, 25, 35),
  (1, 7, 26, 27),
  (1, 7, 26, 28),
  (1, 7, 27, 33),
  (1, 7, 27, 34),
  (1, 7, 27, 35),
  (1, 7, 28, 33),
  (1, 7, 28, 34),
  (1, 7, 28, 35),
  (1, 8, 0, 1),
  (1, 8, 0, 10),
  (1, 8, 0, 11),
  (1, 8, 0, 12),
  (1, 8, 0, 13),
  (1, 8, 0, 14),
  (1, 8, 0, 15),
  (1, 8, 0, 16),
  (1, 8, 0, 17)
]

def keysAtPart92 : Array (Key) := #[
  (1, 8, 0, 18),
  (1, 8, 0, 19),
  (1, 8, 0, 20),
  (1, 8, 0, 21),
  (1, 8, 0, 22),
  (1, 8, 0, 23),
  (1, 8, 0, 24),
  (1, 8, 0, 25),
  (1, 8, 0, 26),
  (1, 8, 0, 27),
  (1, 8, 0, 28),
  (1, 8, 0, 34),
  (1, 8, 0, 35),
  (1, 8, 1, 3),
  (1, 8, 1, 5),
  (1, 8, 1, 7),
  (1, 8, 3, 10),
  (1, 8, 3, 11),
  (1, 8, 3, 12),
  (1, 8, 3, 13)
]

def keysAtPart93 : Array (Key) := #[
  (1, 8, 3, 14),
  (1, 8, 3, 15),
  (1, 8, 3, 16),
  (1, 8, 3, 17),
  (1, 8, 3, 18),
  (1, 8, 3, 19),
  (1, 8, 3, 20),
  (1, 8, 3, 21),
  (1, 8, 3, 22),
  (1, 8, 3, 23),
  (1, 8, 3, 24),
  (1, 8, 3, 25),
  (1, 8, 3, 26),
  (1, 8, 3, 27),
  (1, 8, 3, 28),
  (1, 8, 3, 34),
  (1, 8, 3, 35),
  (1, 8, 5, 10),
  (1, 8, 5, 11),
  (1, 8, 5, 12)
]

def keysAtPart94 : Array (Key) := #[
  (1, 8, 5, 13),
  (1, 8, 5, 14),
  (1, 8, 5, 15),
  (1, 8, 5, 16),
  (1, 8, 5, 17),
  (1, 8, 5, 18),
  (1, 8, 5, 19),
  (1, 8, 5, 20),
  (1, 8, 5, 21),
  (1, 8, 5, 22),
  (1, 8, 5, 23),
  (1, 8, 5, 24),
  (1, 8, 5, 25),
  (1, 8, 5, 26),
  (1, 8, 5, 27),
  (1, 8, 5, 28),
  (1, 8, 5, 34),
  (1, 8, 5, 35),
  (1, 8, 7, 10),
  (1, 8, 7, 11)
]

def keysAtPart95 : Array (Key) := #[
  (1, 8, 7, 12),
  (1, 8, 7, 13),
  (1, 8, 7, 14),
  (1, 8, 7, 15),
  (1, 8, 7, 16),
  (1, 8, 7, 17),
  (1, 8, 7, 18),
  (1, 8, 7, 19),
  (1, 8, 7, 20),
  (1, 8, 7, 21),
  (1, 8, 7, 22),
  (1, 8, 7, 23),
  (1, 8, 7, 24),
  (1, 8, 7, 25),
  (1, 8, 7, 26),
  (1, 8, 7, 27),
  (1, 8, 7, 28),
  (1, 8, 7, 34),
  (1, 8, 7, 35),
  (1, 8, 10, 11)
]

def keysAtPart96 : Array (Key) := #[
  (1, 8, 10, 12),
  (1, 8, 10, 13),
  (1, 8, 10, 14),
  (1, 8, 10, 15),
  (1, 8, 10, 16),
  (1, 8, 10, 17),
  (1, 8, 10, 18),
  (1, 8, 10, 19),
  (1, 8, 10, 20),
  (1, 8, 10, 21),
  (1, 8, 10, 22),
  (1, 8, 10, 23),
  (1, 8, 10, 24),
  (1, 8, 10, 25),
  (1, 8, 10, 27),
  (1, 8, 10, 28),
  (1, 8, 10, 29),
  (1, 8, 10, 30),
  (1, 8, 10, 31),
  (1, 8, 10, 32)
]

def keysAtPart97 : Array (Key) := #[
  (1, 8, 10, 33),
  (1, 8, 10, 34),
  (1, 8, 10, 35),
  (1, 8, 11, 14),
  (1, 8, 11, 15),
  (1, 8, 11, 16),
  (1, 8, 11, 17),
  (1, 8, 11, 18),
  (1, 8, 11, 19),
  (1, 8, 11, 20),
  (1, 8, 11, 21),
  (1, 8, 11, 22),
  (1, 8, 11, 23),
  (1, 8, 11, 24),
  (1, 8, 11, 25),
  (1, 8, 11, 27),
  (1, 8, 11, 28),
  (1, 8, 11, 29),
  (1, 8, 11, 30),
  (1, 8, 11, 31)
]

def keysAtPart98 : Array (Key) := #[
  (1, 8, 11, 32),
  (1, 8, 11, 33),
  (1, 8, 12, 14),
  (1, 8, 12, 15),
  (1, 8, 12, 16),
  (1, 8, 12, 17),
  (1, 8, 12, 18),
  (1, 8, 12, 19),
  (1, 8, 12, 20),
  (1, 8, 12, 21),
  (1, 8, 12, 22),
  (1, 8, 12, 23),
  (1, 8, 12, 24),
  (1, 8, 12, 25),
  (1, 8, 12, 27),
  (1, 8, 12, 28),
  (1, 8, 12, 29),
  (1, 8, 12, 30),
  (1, 8, 12, 31),
  (1, 8, 12, 32)
]

def keysAtPart99 : Array (Key) := #[
  (1, 8, 12, 33),
  (1, 9, 2, 4),
  (1, 9, 2, 6),
  (1, 9, 2, 8),
  (1, 9, 2, 13),
  (1, 9, 2, 26),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 4, 13),
  (1, 9, 4, 14),
  (1, 9, 4, 15),
  (1, 9, 4, 16),
  (1, 9, 4, 17),
  (1, 9, 4, 18),
  (1, 9, 4, 19),
  (1, 9, 4, 20),
  (1, 9, 4, 21),
  (1, 9, 4, 22),
  (1, 9, 4, 23),
  (1, 9, 4, 24)
]

def keysAtPart100 : Array (Key) := #[
  (1, 9, 4, 25),
  (1, 9, 4, 27),
  (1, 9, 4, 28),
  (1, 9, 4, 34),
  (1, 9, 4, 35),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 9, 6, 14),
  (1, 9, 6, 15),
  (1, 9, 6, 16),
  (1, 9, 6, 17),
  (1, 9, 6, 18),
  (1, 9, 6, 19),
  (1, 9, 6, 20),
  (1, 9, 6, 21),
  (1, 9, 6, 22),
  (1, 9, 6, 23),
  (1, 9, 6, 24),
  (1, 9, 6, 25)
]

def keysAtPart101 : Array (Key) := #[
  (1, 9, 6, 27),
  (1, 9, 6, 28),
  (1, 9, 6, 34),
  (1, 9, 6, 35),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 8, 14),
  (1, 9, 8, 15),
  (1, 9, 8, 16),
  (1, 9, 8, 17),
  (1, 9, 8, 18),
  (1, 9, 8, 19),
  (1, 9, 8, 20),
  (1, 9, 8, 21),
  (1, 9, 8, 22),
  (1, 9, 8, 23),
  (1, 9, 8, 24),
  (1, 9, 8, 25),
  (1, 9, 8, 27)
]

def keysAtPart102 : Array (Key) := #[
  (1, 9, 8, 28),
  (1, 9, 8, 34),
  (1, 9, 8, 35),
  (1, 9, 11, 12),
  (1, 9, 11, 13),
  (1, 9, 11, 15),
  (1, 9, 11, 16),
  (1, 9, 11, 17),
  (1, 9, 11, 18),
  (1, 9, 11, 19),
  (1, 9, 11, 20),
  (1, 9, 11, 21),
  (1, 9, 11, 22),
  (1, 9, 11, 23),
  (1, 9, 11, 24),
  (1, 9, 11, 25),
  (1, 9, 11, 26),
  (1, 9, 11, 27),
  (1, 9, 11, 28),
  (1, 9, 11, 29)
]

def keysAtPart103 : Array (Key) := #[
  (1, 9, 11, 30),
  (1, 9, 11, 31),
  (1, 9, 11, 32),
  (1, 9, 12, 26),
  (1, 9, 12, 27),
  (1, 9, 12, 30),
  (1, 9, 12, 31),
  (1, 9, 12, 32),
  (1, 9, 12, 33),
  (1, 9, 12, 34),
  (1, 9, 12, 35),
  (1, 9, 13, 26),
  (1, 9, 13, 28),
  (1, 9, 13, 30),
  (1, 9, 13, 31),
  (1, 9, 13, 32),
  (1, 9, 13, 33),
  (1, 9, 13, 34),
  (1, 9, 13, 35),
  (1, 9, 14, 26)
]

def keysAtPart104 : Array (Key) := #[
  (1, 9, 15, 26),
  (1, 9, 16, 26),
  (1, 9, 17, 26),
  (1, 9, 18, 26),
  (1, 9, 19, 26),
  (1, 9, 20, 26),
  (1, 9, 21, 26),
  (1, 9, 22, 26),
  (1, 9, 23, 26),
  (1, 9, 24, 26),
  (1, 9, 25, 26),
  (1, 9, 26, 27),
  (1, 9, 26, 28),
  (1, 9, 26, 34),
  (1, 9, 26, 35),
  (1, 9, 27, 30),
  (1, 9, 27, 31),
  (1, 9, 27, 32),
  (1, 9, 27, 33),
  (1, 9, 27, 34)
]

def keysAtPart105 : Array (Key) := #[
  (1, 9, 27, 35),
  (1, 9, 28, 30),
  (1, 9, 28, 31),
  (1, 9, 28, 32),
  (1, 9, 28, 33),
  (1, 9, 28, 34),
  (1, 9, 28, 35),
  (1, 10, 0, 1),
  (1, 10, 0, 12),
  (1, 10, 0, 13),
  (1, 10, 0, 14),
  (1, 10, 0, 15),
  (1, 10, 0, 16),
  (1, 10, 0, 17),
  (1, 10, 0, 18),
  (1, 10, 0, 19),
  (1, 10, 0, 20),
  (1, 10, 0, 21),
  (1, 10, 0, 22),
  (1, 10, 0, 23)
]

def keysAtPart106 : Array (Key) := #[
  (1, 10, 0, 24),
  (1, 10, 0, 25),
  (1, 10, 0, 27),
  (1, 10, 0, 28),
  (1, 10, 1, 3),
  (1, 10, 1, 5),
  (1, 10, 1, 7),
  (1, 10, 1, 9),
  (1, 10, 1, 13),
  (1, 10, 1, 14),
  (1, 10, 1, 15),
  (1, 10, 1, 16),
  (1, 10, 1, 17),
  (1, 10, 1, 18),
  (1, 10, 1, 19),
  (1, 10, 1, 20),
  (1, 10, 1, 21),
  (1, 10, 1, 22),
  (1, 10, 1, 23),
  (1, 10, 1, 24)
]

def keysAtPart107 : Array (Key) := #[
  (1, 10, 1, 25),
  (1, 10, 1, 29),
  (1, 10, 1, 30),
  (1, 10, 1, 31),
  (1, 10, 1, 32),
  (1, 10, 1, 33),
  (1, 10, 1, 34),
  (1, 10, 1, 35),
  (1, 10, 3, 12),
  (1, 10, 3, 13),
  (1, 10, 3, 14),
  (1, 10, 3, 15),
  (1, 10, 3, 16),
  (1, 10, 3, 17),
  (1, 10, 3, 18),
  (1, 10, 3, 19),
  (1, 10, 3, 20),
  (1, 10, 3, 21),
  (1, 10, 3, 22),
  (1, 10, 3, 23)
]

def keysAtPart108 : Array (Key) := #[
  (1, 10, 3, 24),
  (1, 10, 3, 25),
  (1, 10, 3, 27),
  (1, 10, 3, 28),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 5, 15),
  (1, 10, 5, 16),
  (1, 10, 5, 17),
  (1, 10, 5, 18),
  (1, 10, 5, 19),
  (1, 10, 5, 20),
  (1, 10, 5, 21),
  (1, 10, 5, 22),
  (1, 10, 5, 23),
  (1, 10, 5, 24),
  (1, 10, 5, 25),
  (1, 10, 5, 27),
  (1, 10, 5, 28),
  (1, 10, 7, 12)
]

def keysAtPart109 : Array (Key) := #[
  (1, 10, 7, 13),
  (1, 10, 7, 15),
  (1, 10, 7, 16),
  (1, 10, 7, 17),
  (1, 10, 7, 18),
  (1, 10, 7, 19),
  (1, 10, 7, 20),
  (1, 10, 7, 21),
  (1, 10, 7, 22),
  (1, 10, 7, 23),
  (1, 10, 7, 24),
  (1, 10, 7, 25),
  (1, 10, 7, 27),
  (1, 10, 7, 28),
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 9, 15),
  (1, 10, 9, 16),
  (1, 10, 9, 17),
  (1, 10, 9, 18)
]

def keysAtPart110 : Array (Key) := #[
  (1, 10, 9, 19),
  (1, 10, 9, 20),
  (1, 10, 9, 21),
  (1, 10, 9, 22),
  (1, 10, 9, 23),
  (1, 10, 9, 24),
  (1, 10, 9, 25),
  (1, 10, 9, 27),
  (1, 10, 9, 28),
  (1, 10, 12, 13),
  (1, 10, 12, 14),
  (1, 10, 12, 15),
  (1, 10, 12, 16),
  (1, 10, 12, 17),
  (1, 10, 12, 18),
  (1, 10, 12, 19),
  (1, 10, 12, 20),
  (1, 10, 12, 21),
  (1, 10, 12, 22),
  (1, 10, 12, 23)
]

def keysAtPart111 : Array (Key) := #[
  (1, 10, 12, 24),
  (1, 10, 12, 25),
  (1, 10, 12, 27),
  (1, 10, 12, 28),
  (1, 10, 12, 29),
  (1, 10, 12, 30),
  (1, 10, 12, 31),
  (1, 10, 12, 32),
  (1, 10, 12, 33),
  (1, 10, 12, 34),
  (1, 10, 12, 35),
  (1, 10, 13, 14),
  (1, 10, 13, 15),
  (1, 10, 13, 16),
  (1, 10, 13, 17),
  (1, 10, 13, 18),
  (1, 10, 13, 19),
  (1, 10, 13, 20),
  (1, 10, 13, 21),
  (1, 10, 13, 22)
]

def keysAtPart112 : Array (Key) := #[
  (1, 10, 13, 23),
  (1, 10, 13, 24),
  (1, 10, 13, 25),
  (1, 10, 13, 27),
  (1, 10, 13, 28),
  (1, 10, 13, 29),
  (1, 10, 13, 30),
  (1, 10, 13, 31),
  (1, 10, 13, 32),
  (1, 10, 13, 33),
  (1, 10, 13, 34),
  (1, 10, 13, 35),
  (1, 10, 14, 21),
  (1, 10, 14, 27),
  (1, 10, 14, 28),
  (1, 10, 14, 29),
  (1, 10, 14, 30),
  (1, 10, 14, 33),
  (1, 10, 14, 34),
  (1, 10, 14, 35)
]

def keysAtPart113 : Array (Key) := #[
  (1, 10, 15, 33),
  (1, 10, 15, 34),
  (1, 10, 15, 35),
  (1, 10, 16, 33),
  (1, 10, 16, 34),
  (1, 10, 16, 35),
  (1, 10, 17, 33),
  (1, 10, 17, 34),
  (1, 10, 17, 35),
  (1, 10, 18, 33),
  (1, 10, 18, 34),
  (1, 10, 18, 35),
  (1, 10, 19, 33),
  (1, 10, 19, 34),
  (1, 10, 19, 35),
  (1, 10, 20, 33),
  (1, 10, 20, 34),
  (1, 10, 20, 35),
  (1, 10, 21, 33),
  (1, 10, 21, 34)
]

def keysAtPart114 : Array (Key) := #[
  (1, 10, 21, 35),
  (1, 10, 22, 33),
  (1, 10, 22, 34),
  (1, 10, 22, 35),
  (1, 10, 23, 33),
  (1, 10, 23, 34),
  (1, 10, 23, 35),
  (1, 10, 24, 33),
  (1, 10, 24, 34),
  (1, 10, 24, 35),
  (1, 10, 25, 33),
  (1, 10, 25, 34),
  (1, 10, 25, 35),
  (1, 10, 26, 34),
  (1, 10, 26, 35),
  (1, 10, 27, 29),
  (1, 10, 27, 30),
  (1, 10, 27, 33),
  (1, 10, 27, 34),
  (1, 10, 27, 35)
]

def keysAtPart115 : Array (Key) := #[
  (1, 10, 28, 33),
  (1, 10, 28, 34),
  (1, 10, 28, 35),
  (1, 11, 0, 2),
  (1, 11, 0, 27),
  (1, 11, 0, 29),
  (1, 11, 2, 3),
  (1, 11, 2, 4),
  (1, 11, 2, 5),
  (1, 11, 2, 6),
  (1, 11, 2, 7),
  (1, 11, 2, 8),
  (1, 11, 2, 9),
  (1, 11, 2, 10),
  (1, 11, 2, 13),
  (1, 11, 2, 15),
  (1, 11, 2, 16),
  (1, 11, 2, 17),
  (1, 11, 2, 18),
  (1, 11, 2, 19)
]

def keysAtPart116 : Array (Key) := #[
  (1, 11, 2, 20),
  (1, 11, 2, 21),
  (1, 11, 2, 22),
  (1, 11, 2, 23),
  (1, 11, 2, 24),
  (1, 11, 2, 25),
  (1, 11, 2, 26),
  (1, 11, 2, 35),
  (1, 11, 3, 27),
  (1, 11, 3, 29),
  (1, 11, 4, 13),
  (1, 11, 4, 14),
  (1, 11, 4, 15),
  (1, 11, 4, 16),
  (1, 11, 4, 17),
  (1, 11, 4, 18),
  (1, 11, 4, 19),
  (1, 11, 4, 20),
  (1, 11, 4, 21),
  (1, 11, 4, 22)
]

def keysAtPart117 : Array (Key) := #[
  (1, 11, 4, 23),
  (1, 11, 4, 24),
  (1, 11, 4, 25),
  (1, 11, 4, 27),
  (1, 11, 4, 28),
  (1, 11, 4, 29),
  (1, 11, 4, 34),
  (1, 11, 5, 27),
  (1, 11, 5, 29),
  (1, 11, 6, 13),
  (1, 11, 6, 14),
  (1, 11, 6, 15),
  (1, 11, 6, 16),
  (1, 11, 6, 17),
  (1, 11, 6, 18),
  (1, 11, 6, 19),
  (1, 11, 6, 20),
  (1, 11, 6, 21),
  (1, 11, 6, 22),
  (1, 11, 6, 23)
]

def keysAtPart118 : Array (Key) := #[
  (1, 11, 6, 24),
  (1, 11, 6, 25),
  (1, 11, 6, 27),
  (1, 11, 6, 28),
  (1, 11, 6, 29),
  (1, 11, 6, 34),
  (1, 11, 7, 27),
  (1, 11, 7, 29),
  (1, 11, 8, 13),
  (1, 11, 8, 14),
  (1, 11, 8, 15),
  (1, 11, 8, 16),
  (1, 11, 8, 17),
  (1, 11, 8, 18),
  (1, 11, 8, 19),
  (1, 11, 8, 20),
  (1, 11, 8, 21),
  (1, 11, 8, 22),
  (1, 11, 8, 23),
  (1, 11, 8, 24)
]

def keysAtPart119 : Array (Key) := #[
  (1, 11, 8, 25),
  (1, 11, 8, 27),
  (1, 11, 8, 28),
  (1, 11, 8, 29),
  (1, 11, 8, 34),
  (1, 11, 9, 27),
  (1, 11, 9, 29),
  (1, 11, 10, 13),
  (1, 11, 10, 14),
  (1, 11, 10, 15),
  (1, 11, 10, 16),
  (1, 11, 10, 17),
  (1, 11, 10, 18),
  (1, 11, 10, 19),
  (1, 11, 10, 20),
  (1, 11, 10, 21),
  (1, 11, 10, 22),
  (1, 11, 10, 23),
  (1, 11, 10, 24),
  (1, 11, 10, 25)
]

def keysAtPart120 : Array (Key) := #[
  (1, 11, 10, 27),
  (1, 11, 10, 28),
  (1, 11, 10, 34),
  (1, 11, 13, 26),
  (1, 11, 13, 27),
  (1, 11, 13, 28),
  (1, 11, 13, 29),
  (1, 11, 13, 30),
  (1, 11, 13, 34),
  (1, 11, 13, 35),
  (1, 11, 14, 26),
  (1, 11, 14, 27),
  (1, 11, 14, 35),
  (1, 11, 15, 26),
  (1, 11, 15, 27),
  (1, 11, 15, 29),
  (1, 11, 15, 35),
  (1, 11, 16, 26),
  (1, 11, 16, 27),
  (1, 11, 16, 29)
]

def keysAtPart121 : Array (Key) := #[
  (1, 11, 16, 35),
  (1, 11, 17, 26),
  (1, 11, 17, 27),
  (1, 11, 17, 29),
  (1, 11, 17, 35),
  (1, 11, 18, 26),
  (1, 11, 18, 27),
  (1, 11, 18, 29),
  (1, 11, 18, 35),
  (1, 11, 19, 26),
  (1, 11, 19, 27),
  (1, 11, 19, 29),
  (1, 11, 19, 35),
  (1, 11, 20, 26),
  (1, 11, 20, 29),
  (1, 11, 20, 35),
  (1, 11, 21, 26),
  (1, 11, 21, 29),
  (1, 11, 21, 35),
  (1, 11, 22, 26)
]

def keysAtPart122 : Array (Key) := #[
  (1, 11, 22, 29),
  (1, 11, 22, 35),
  (1, 11, 23, 26),
  (1, 11, 23, 27),
  (1, 11, 23, 29),
  (1, 11, 23, 35),
  (1, 11, 24, 26),
  (1, 11, 24, 27),
  (1, 11, 24, 29),
  (1, 11, 24, 35),
  (1, 11, 25, 26),
  (1, 11, 25, 27),
  (1, 11, 25, 29),
  (1, 11, 25, 35),
  (1, 11, 26, 27),
  (1, 11, 26, 28),
  (1, 11, 26, 34),
  (1, 11, 27, 35),
  (1, 11, 28, 35),
  (1, 11, 34, 35)
]

def keysAtPart123 : Array (Key) := #[
  (1, 25, 0, 28),
  (1, 25, 3, 28),
  (1, 25, 4, 28),
  (1, 25, 5, 28),
  (1, 25, 6, 28),
  (1, 25, 7, 28),
  (1, 25, 8, 28),
  (1, 25, 8, 31),
  (1, 25, 9, 28),
  (1, 25, 9, 31),
  (1, 25, 10, 27),
  (1, 25, 10, 28),
  (1, 25, 10, 29),
  (1, 25, 10, 30),
  (1, 25, 10, 31),
  (1, 25, 10, 32),
  (1, 25, 11, 27),
  (1, 25, 11, 28),
  (1, 25, 11, 29),
  (1, 25, 11, 30)
]

def keysAtPart124 : Array (Key) := #[
  (1, 25, 11, 31),
  (1, 25, 11, 32),
  (1, 25, 12, 27),
  (1, 25, 12, 28),
  (1, 25, 12, 29),
  (1, 25, 12, 30),
  (1, 25, 12, 31),
  (1, 25, 12, 32),
  (1, 25, 13, 27),
  (1, 25, 13, 28),
  (1, 25, 13, 29),
  (1, 25, 13, 30),
  (1, 25, 13, 31),
  (1, 25, 13, 32),
  (1, 25, 14, 31),
  (1, 25, 15, 31),
  (1, 25, 16, 31),
  (1, 25, 17, 31),
  (1, 25, 18, 31),
  (1, 25, 19, 31)
]

def keysAtPart125 : Array (Key) := #[
  (1, 25, 20, 31),
  (1, 25, 21, 31),
  (1, 25, 26, 27),
  (1, 25, 26, 28),
  (1, 25, 26, 29),
  (1, 25, 26, 30),
  (1, 25, 26, 31),
  (1, 25, 26, 32),
  (1, 25, 27, 28),
  (1, 25, 27, 29),
  (1, 25, 27, 30),
  (1, 25, 27, 31),
  (1, 25, 27, 32),
  (1, 25, 27, 33),
  (1, 25, 27, 34),
  (1, 25, 27, 35),
  (1, 25, 28, 29),
  (1, 25, 28, 30),
  (1, 25, 28, 31),
  (1, 25, 28, 32)
]

def keysAtPart126 : Array (Key) := #[
  (1, 25, 28, 33),
  (1, 25, 28, 34),
  (1, 25, 28, 35),
  (1, 25, 29, 33),
  (1, 25, 29, 34),
  (1, 25, 29, 35),
  (1, 25, 30, 33),
  (1, 25, 30, 34),
  (1, 25, 30, 35),
  (1, 25, 31, 33),
  (1, 25, 31, 34),
  (1, 25, 31, 35),
  (1, 25, 32, 33),
  (1, 25, 32, 34),
  (1, 25, 32, 35),
  (1, 26, 3, 4),
  (1, 26, 3, 5),
  (1, 26, 3, 6),
  (1, 26, 3, 7),
  (1, 26, 3, 8)
]

def keysAtPart127 : Array (Key) := #[
  (1, 26, 3, 9),
  (1, 26, 3, 10),
  (1, 26, 3, 11),
  (1, 26, 3, 12),
  (1, 26, 3, 13),
  (1, 26, 3, 14),
  (1, 26, 3, 15),
  (1, 26, 3, 16),
  (1, 26, 3, 17),
  (1, 26, 3, 18),
  (1, 26, 3, 19),
  (1, 26, 3, 20),
  (1, 26, 3, 21),
  (1, 26, 3, 22),
  (1, 26, 3, 23),
  (1, 26, 3, 24),
  (1, 26, 3, 25),
  (1, 26, 3, 27),
  (1, 26, 3, 28),
  (1, 26, 3, 29)
]

def keysAtPart128 : Array (Key) := #[
  (1, 26, 3, 30),
  (1, 26, 3, 31),
  (1, 26, 3, 32),
  (1, 26, 3, 33),
  (1, 26, 4, 5),
  (1, 26, 4, 6),
  (1, 26, 4, 7),
  (1, 26, 4, 8),
  (1, 26, 4, 9),
  (1, 26, 4, 10),
  (1, 26, 4, 11),
  (1, 26, 4, 12),
  (1, 26, 4, 13),
  (1, 26, 4, 14),
  (1, 26, 4, 15),
  (1, 26, 4, 16),
  (1, 26, 4, 17),
  (1, 26, 4, 18),
  (1, 26, 4, 19),
  (1, 26, 4, 20)
]

def keysAtPart129 : Array (Key) := #[
  (1, 26, 4, 21),
  (1, 26, 4, 22),
  (1, 26, 4, 23),
  (1, 26, 4, 24),
  (1, 26, 4, 25),
  (1, 26, 4, 27),
  (1, 26, 4, 28),
  (1, 26, 4, 29),
  (1, 26, 4, 30),
  (1, 26, 4, 31),
  (1, 26, 4, 32),
  (1, 26, 4, 33),
  (1, 26, 4, 34),
  (1, 26, 4, 35),
  (1, 26, 5, 8),
  (1, 26, 5, 9),
  (1, 26, 5, 19),
  (1, 26, 5, 20),
  (1, 26, 5, 21),
  (1, 26, 5, 22)
]

def keysAtPart130 : Array (Key) := #[
  (1, 26, 5, 23),
  (1, 26, 5, 24),
  (1, 26, 5, 25),
  (1, 26, 5, 29),
  (1, 26, 5, 30),
  (1, 26, 5, 31),
  (1, 26, 5, 32),
  (1, 26, 5, 33),
  (1, 26, 6, 20),
  (1, 26, 6, 21),
  (1, 26, 6, 22),
  (1, 26, 6, 23),
  (1, 26, 6, 24),
  (1, 26, 6, 25),
  (1, 26, 6, 27),
  (1, 26, 6, 31),
  (1, 26, 6, 32),
  (1, 26, 6, 33),
  (1, 26, 7, 8),
  (1, 26, 7, 9)
]

def keysAtPart131 : Array (Key) := #[
  (1, 26, 7, 31),
  (1, 26, 7, 32),
  (1, 26, 7, 33),
  (1, 26, 8, 9),
  (1, 26, 8, 10),
  (1, 26, 8, 11),
  (1, 26, 8, 12),
  (1, 26, 8, 13),
  (1, 26, 8, 14),
  (1, 26, 8, 20),
  (1, 26, 8, 25),
  (1, 26, 8, 28),
  (1, 26, 8, 29),
  (1, 26, 8, 31),
  (1, 26, 8, 32),
  (1, 26, 8, 33),
  (1, 26, 9, 10),
  (1, 26, 9, 11),
  (1, 26, 9, 12),
  (1, 26, 9, 13)
]

def keysAtPart132 : Array (Key) := #[
  (1, 26, 9, 14),
  (1, 26, 9, 16),
  (1, 26, 9, 17),
  (1, 26, 9, 19),
  (1, 26, 9, 21),
  (1, 26, 9, 28),
  (1, 26, 9, 31),
  (1, 26, 9, 32),
  (1, 26, 9, 33),
  (1, 26, 10, 25),
  (1, 26, 10, 31),
  (1, 26, 10, 32),
  (1, 26, 10, 33),
  (1, 26, 11, 31),
  (1, 26, 11, 32),
  (1, 26, 11, 33),
  (1, 26, 12, 31),
  (1, 26, 12, 32),
  (1, 26, 12, 33),
  (1, 26, 13, 31)
]

def keysAtPart133 : Array (Key) := #[
  (1, 26, 13, 32),
  (1, 26, 13, 33),
  (1, 26, 14, 31),
  (1, 26, 14, 32),
  (1, 26, 14, 33),
  (1, 26, 15, 27),
  (1, 26, 15, 31),
  (1, 26, 15, 32),
  (1, 26, 15, 33),
  (1, 26, 16, 31),
  (1, 26, 16, 32),
  (1, 26, 16, 33),
  (1, 26, 17, 19),
  (1, 26, 17, 21),
  (1, 26, 17, 23),
  (1, 26, 17, 25),
  (1, 26, 17, 30),
  (1, 26, 17, 31),
  (1, 26, 17, 32),
  (1, 26, 17, 33)
]

def keysAtPart134 : Array (Key) := #[
  (1, 26, 18, 20),
  (1, 26, 18, 21),
  (1, 26, 18, 22),
  (1, 26, 18, 23),
  (1, 26, 18, 24),
  (1, 26, 18, 25),
  (1, 26, 18, 27),
  (1, 26, 18, 31),
  (1, 26, 18, 32),
  (1, 26, 18, 33),
  (1, 26, 19, 21),
  (1, 26, 19, 22),
  (1, 26, 19, 23),
  (1, 26, 19, 24),
  (1, 26, 19, 25),
  (1, 26, 19, 27),
  (1, 26, 19, 28),
  (1, 26, 19, 31),
  (1, 26, 19, 32),
  (1, 26, 19, 33)
]

def keysAtPart135 : Array (Key) := #[
  (1, 26, 20, 21),
  (1, 26, 20, 22),
  (1, 26, 20, 23),
  (1, 26, 20, 24),
  (1, 26, 20, 25),
  (1, 26, 20, 27),
  (1, 26, 20, 28),
  (1, 26, 20, 29),
  (1, 26, 20, 30),
  (1, 26, 20, 31),
  (1, 26, 20, 32),
  (1, 26, 20, 33),
  (1, 26, 21, 23),
  (1, 26, 21, 24),
  (1, 26, 21, 25),
  (1, 26, 21, 27),
  (1, 26, 21, 29),
  (1, 26, 21, 30),
  (1, 26, 21, 31),
  (1, 26, 21, 32)
]

def keysAtPart136 : Array (Key) := #[
  (1, 26, 21, 33),
  (1, 26, 22, 24),
  (1, 26, 22, 25),
  (1, 26, 22, 29),
  (1, 26, 22, 30),
  (1, 26, 22, 31),
  (1, 26, 22, 32),
  (1, 26, 22, 33),
  (1, 26, 23, 24),
  (1, 26, 23, 25),
  (1, 26, 23, 29),
  (1, 26, 23, 30),
  (1, 26, 23, 31),
  (1, 26, 23, 32),
  (1, 26, 23, 33),
  (1, 26, 24, 29),
  (1, 26, 24, 30),
  (1, 26, 24, 31),
  (1, 26, 24, 32),
  (1, 26, 24, 33)
]

def keysAtPart137 : Array (Key) := #[
  (1, 26, 25, 27),
  (1, 26, 25, 28),
  (1, 26, 25, 29),
  (1, 26, 25, 30),
  (1, 26, 25, 31),
  (1, 26, 25, 32),
  (1, 26, 25, 33),
  (1, 26, 27, 29),
  (1, 26, 27, 30),
  (1, 26, 27, 31),
  (1, 26, 27, 32),
  (1, 26, 27, 33),
  (1, 26, 28, 31),
  (1, 26, 28, 32),
  (1, 26, 28, 33),
  (1, 26, 29, 31),
  (1, 26, 29, 32),
  (1, 26, 29, 33),
  (1, 27, 1, 3),
  (1, 27, 1, 4)
]

def keysAtPart138 : Array (Key) := #[
  (1, 27, 1, 5),
  (1, 27, 1, 6),
  (1, 27, 1, 7),
  (1, 27, 1, 8),
  (1, 27, 1, 9),
  (1, 27, 1, 10),
  (1, 27, 1, 11),
  (1, 27, 1, 12),
  (1, 27, 1, 13),
  (1, 27, 1, 14),
  (1, 27, 1, 15),
  (1, 27, 1, 16),
  (1, 27, 1, 17),
  (1, 27, 1, 18),
  (1, 27, 1, 19),
  (1, 27, 1, 20),
  (1, 27, 1, 21),
  (1, 27, 1, 22),
  (1, 27, 1, 23),
  (1, 27, 1, 24)
]

def keysAtPart139 : Array (Key) := #[
  (1, 27, 1, 25),
  (1, 27, 1, 29),
  (1, 27, 3, 11),
  (1, 27, 3, 19),
  (1, 27, 3, 20),
  (1, 27, 3, 21),
  (1, 27, 3, 22),
  (1, 27, 3, 23),
  (1, 27, 3, 24),
  (1, 27, 3, 25),
  (1, 27, 3, 26),
  (1, 27, 3, 29),
  (1, 27, 3, 30),
  (1, 27, 3, 31),
  (1, 27, 3, 32),
  (1, 27, 3, 33),
  (1, 27, 3, 34),
  (1, 27, 3, 35),
  (1, 27, 4, 19),
  (1, 27, 4, 20)
]

def keysAtPart140 : Array (Key) := #[
  (1, 27, 4, 21),
  (1, 27, 4, 22),
  (1, 27, 4, 23),
  (1, 27, 4, 24),
  (1, 27, 4, 25),
  (1, 27, 4, 26),
  (1, 27, 4, 29),
  (1, 27, 4, 30),
  (1, 27, 4, 31),
  (1, 27, 4, 32),
  (1, 27, 4, 33),
  (1, 27, 4, 34),
  (1, 27, 4, 35),
  (1, 27, 5, 11),
  (1, 27, 5, 19),
  (1, 27, 5, 20),
  (1, 27, 5, 21),
  (1, 27, 5, 22),
  (1, 27, 5, 23),
  (1, 27, 5, 24)
]

def keysAtPart141 : Array (Key) := #[
  (1, 27, 5, 25),
  (1, 27, 5, 26),
  (1, 27, 5, 29),
  (1, 27, 5, 30),
  (1, 27, 5, 31),
  (1, 27, 5, 32),
  (1, 27, 5, 33),
  (1, 27, 5, 34),
  (1, 27, 5, 35),
  (1, 27, 6, 19),
  (1, 27, 6, 20),
  (1, 27, 6, 21),
  (1, 27, 6, 22),
  (1, 27, 6, 23),
  (1, 27, 6, 24),
  (1, 27, 6, 25),
  (1, 27, 6, 26),
  (1, 27, 6, 29),
  (1, 27, 6, 30),
  (1, 27, 6, 31)
]

def keysAtPart142 : Array (Key) := #[
  (1, 27, 6, 32),
  (1, 27, 6, 33),
  (1, 27, 6, 34),
  (1, 27, 6, 35),
  (1, 27, 7, 19),
  (1, 27, 7, 20),
  (1, 27, 7, 21),
  (1, 27, 7, 22),
  (1, 27, 7, 23),
  (1, 27, 7, 24),
  (1, 27, 7, 25),
  (1, 27, 7, 26),
  (1, 27, 7, 29),
  (1, 27, 7, 30),
  (1, 27, 7, 31),
  (1, 27, 7, 32),
  (1, 27, 7, 33),
  (1, 27, 7, 34),
  (1, 27, 7, 35),
  (1, 27, 8, 19)
]

def keysAtPart143 : Array (Key) := #[
  (1, 27, 8, 20),
  (1, 27, 8, 21),
  (1, 27, 8, 22),
  (1, 27, 8, 23),
  (1, 27, 8, 24),
  (1, 27, 8, 25),
  (1, 27, 8, 26),
  (1, 27, 8, 29),
  (1, 27, 8, 30),
  (1, 27, 8, 31),
  (1, 27, 8, 32),
  (1, 27, 8, 33),
  (1, 27, 8, 34),
  (1, 27, 8, 35),
  (1, 27, 9, 19),
  (1, 27, 9, 20),
  (1, 27, 9, 21),
  (1, 27, 9, 22),
  (1, 27, 9, 23),
  (1, 27, 9, 24)
]

def keysAtPart144 : Array (Key) := #[
  (1, 27, 9, 25),
  (1, 27, 9, 26),
  (1, 27, 9, 29),
  (1, 27, 9, 30),
  (1, 27, 9, 31),
  (1, 27, 9, 32),
  (1, 27, 9, 33),
  (1, 27, 9, 34),
  (1, 27, 9, 35),
  (1, 27, 10, 20),
  (1, 27, 10, 21),
  (1, 27, 10, 22),
  (1, 27, 10, 23),
  (1, 27, 10, 24),
  (1, 27, 10, 25),
  (1, 27, 10, 26),
  (1, 27, 10, 29),
  (1, 27, 10, 30),
  (1, 27, 10, 31),
  (1, 27, 10, 32)
]

def keysAtPart145 : Array (Key) := #[
  (1, 27, 10, 33),
  (1, 27, 10, 34),
  (1, 27, 10, 35),
  (1, 27, 11, 21),
  (1, 27, 11, 22),
  (1, 27, 11, 23),
  (1, 27, 11, 24),
  (1, 27, 11, 25),
  (1, 27, 11, 26),
  (1, 27, 11, 29),
  (1, 27, 11, 30),
  (1, 27, 11, 31),
  (1, 27, 11, 32),
  (1, 27, 11, 33),
  (1, 27, 11, 34),
  (1, 27, 11, 35),
  (1, 27, 12, 21),
  (1, 27, 12, 22),
  (1, 27, 12, 23),
  (1, 27, 12, 24)
]

def keysAtPart146 : Array (Key) := #[
  (1, 27, 12, 25),
  (1, 27, 12, 26),
  (1, 27, 12, 29),
  (1, 27, 12, 30),
  (1, 27, 12, 31),
  (1, 27, 12, 32),
  (1, 27, 12, 33),
  (1, 27, 12, 34),
  (1, 27, 12, 35),
  (1, 27, 13, 19),
  (1, 27, 13, 20),
  (1, 27, 13, 21),
  (1, 27, 13, 22),
  (1, 27, 13, 23),
  (1, 27, 13, 24),
  (1, 27, 13, 26),
  (1, 27, 13, 29),
  (1, 27, 13, 30),
  (1, 27, 13, 31),
  (1, 27, 13, 32)
]

def keysAtPart147 : Array (Key) := #[
  (1, 27, 13, 33),
  (1, 27, 13, 34),
  (1, 27, 13, 35),
  (1, 27, 14, 21),
  (1, 27, 14, 22),
  (1, 27, 14, 23),
  (1, 27, 14, 24),
  (1, 27, 14, 25),
  (1, 27, 14, 26),
  (1, 27, 14, 29),
  (1, 27, 14, 30),
  (1, 27, 14, 31),
  (1, 27, 14, 32),
  (1, 27, 14, 33),
  (1, 27, 14, 34),
  (1, 27, 14, 35),
  (1, 27, 15, 26),
  (1, 27, 15, 29),
  (1, 27, 15, 30),
  (1, 27, 15, 31)
]

def keysAtPart148 : Array (Key) := #[
  (1, 27, 15, 32),
  (1, 27, 15, 33),
  (1, 27, 15, 34),
  (1, 27, 15, 35),
  (1, 27, 16, 26),
  (1, 27, 16, 29),
  (1, 27, 16, 30),
  (1, 27, 16, 31),
  (1, 27, 16, 32),
  (1, 27, 16, 33),
  (1, 27, 16, 34),
  (1, 27, 16, 35),
  (1, 27, 17, 26),
  (1, 27, 17, 29),
  (1, 27, 17, 30),
  (1, 27, 17, 31),
  (1, 27, 17, 32),
  (1, 27, 17, 33),
  (1, 27, 17, 34),
  (1, 27, 17, 35)
]

def keysAtPart149 : Array (Key) := #[
  (1, 27, 18, 21),
  (1, 27, 18, 22),
  (1, 27, 18, 23),
  (1, 27, 18, 24),
  (1, 27, 18, 26),
  (1, 27, 18, 29),
  (1, 27, 18, 30),
  (1, 27, 18, 31),
  (1, 27, 18, 32),
  (1, 27, 18, 33),
  (1, 27, 18, 34),
  (1, 27, 18, 35),
  (1, 27, 19, 26),
  (1, 27, 19, 29),
  (1, 27, 19, 30),
  (1, 27, 19, 31),
  (1, 27, 19, 32),
  (1, 27, 19, 33),
  (1, 27, 19, 34),
  (1, 27, 19, 35)
]

def keysAtPart150 : Array (Key) := #[
  (1, 27, 20, 21),
  (1, 27, 20, 22),
  (1, 27, 20, 23),
  (1, 27, 20, 24),
  (1, 27, 20, 26),
  (1, 27, 20, 29),
  (1, 27, 20, 30),
  (1, 27, 20, 31),
  (1, 27, 20, 32),
  (1, 27, 20, 33),
  (1, 27, 20, 34),
  (1, 27, 20, 35),
  (1, 27, 21, 25),
  (1, 27, 21, 26),
  (1, 27, 21, 29),
  (1, 27, 21, 30),
  (1, 27, 21, 31),
  (1, 27, 21, 32),
  (1, 27, 21, 33),
  (1, 27, 21, 34)
]

def keysAtPart151 : Array (Key) := #[
  (1, 27, 21, 35),
  (1, 27, 22, 26),
  (1, 27, 22, 29),
  (1, 27, 22, 30),
  (1, 27, 22, 31),
  (1, 27, 22, 32),
  (1, 27, 22, 33),
  (1, 27, 22, 34),
  (1, 27, 22, 35),
  (1, 27, 23, 26),
  (1, 27, 23, 29),
  (1, 27, 23, 30),
  (1, 27, 23, 31),
  (1, 27, 23, 32),
  (1, 27, 23, 33),
  (1, 27, 23, 34),
  (1, 27, 23, 35),
  (1, 27, 24, 25),
  (1, 27, 24, 26),
  (1, 27, 24, 29)
]

def keysAtPart152 : Array (Key) := #[
  (1, 27, 24, 30),
  (1, 27, 24, 31),
  (1, 27, 24, 32),
  (1, 27, 24, 33),
  (1, 27, 24, 34),
  (1, 27, 24, 35),
  (1, 27, 25, 26),
  (1, 27, 25, 29),
  (1, 27, 25, 30),
  (1, 27, 25, 31),
  (1, 27, 25, 32),
  (1, 27, 25, 33),
  (1, 27, 25, 34),
  (1, 27, 25, 35),
  (1, 27, 26, 29),
  (1, 27, 29, 30),
  (1, 27, 29, 31),
  (1, 27, 29, 32),
  (1, 27, 29, 33),
  (1, 27, 29, 34)
]

def keysAtPart153 : Array (Key) := #[
  (1, 27, 29, 35),
  (1, 28, 0, 2),
  (1, 28, 0, 12),
  (1, 28, 0, 27),
  (1, 28, 0, 32),
  (1, 28, 2, 3),
  (1, 28, 2, 4),
  (1, 28, 2, 5),
  (1, 28, 2, 9),
  (1, 28, 2, 15),
  (1, 28, 2, 16),
  (1, 28, 2, 17),
  (1, 28, 2, 18),
  (1, 28, 2, 19),
  (1, 28, 2, 20),
  (1, 28, 2, 21),
  (1, 28, 2, 23),
  (1, 28, 2, 24),
  (1, 28, 2, 25),
  (1, 28, 2, 26)
]

def keysAtPart154 : Array (Key) := #[
  (1, 28, 2, 30),
  (1, 28, 2, 31),
  (1, 28, 2, 32),
  (1, 28, 2, 33),
  (1, 28, 2, 34),
  (1, 28, 2, 35),
  (1, 28, 3, 12),
  (1, 28, 3, 27),
  (1, 28, 3, 32),
  (1, 28, 4, 12),
  (1, 28, 4, 27),
  (1, 28, 5, 12),
  (1, 28, 5, 27),
  (1, 28, 5, 32),
  (1, 28, 6, 32),
  (1, 28, 7, 32),
  (1, 28, 8, 32),
  (1, 28, 9, 12),
  (1, 28, 9, 27),
  (1, 28, 9, 32)
]

def keysAtPart155 : Array (Key) := #[
  (1, 28, 10, 32),
  (1, 28, 11, 26),
  (1, 28, 11, 31),
  (1, 28, 11, 32),
  (1, 28, 12, 15),
  (1, 28, 12, 16),
  (1, 28, 12, 17),
  (1, 28, 12, 18),
  (1, 28, 12, 19),
  (1, 28, 12, 20),
  (1, 28, 12, 21),
  (1, 28, 12, 23),
  (1, 28, 12, 24),
  (1, 28, 12, 25),
  (1, 28, 12, 26),
  (1, 28, 12, 30),
  (1, 28, 12, 31),
  (1, 28, 12, 32),
  (1, 28, 12, 33),
  (1, 28, 12, 34)
]

def keysAtPart156 : Array (Key) := #[
  (1, 28, 12, 35),
  (1, 28, 15, 27),
  (1, 28, 15, 32),
  (1, 28, 16, 27),
  (1, 28, 16, 32),
  (1, 28, 17, 27),
  (1, 28, 17, 32),
  (1, 28, 18, 27),
  (1, 28, 18, 32),
  (1, 28, 19, 27),
  (1, 28, 19, 32),
  (1, 28, 20, 27),
  (1, 28, 20, 32),
  (1, 28, 21, 27),
  (1, 28, 21, 32),
  (1, 28, 22, 32),
  (1, 28, 23, 27),
  (1, 28, 23, 32),
  (1, 28, 24, 27),
  (1, 28, 24, 32)
]

def keysAtPart157 : Array (Key) := #[
  (1, 28, 25, 27),
  (1, 28, 25, 32),
  (1, 28, 26, 27),
  (1, 28, 26, 30),
  (1, 28, 26, 31),
  (1, 28, 26, 32),
  (1, 28, 26, 34),
  (1, 28, 26, 35),
  (1, 28, 27, 30),
  (1, 28, 27, 31),
  (1, 28, 27, 32),
  (1, 28, 27, 33),
  (1, 28, 27, 34),
  (1, 28, 27, 35),
  (1, 28, 30, 31),
  (1, 28, 30, 32),
  (1, 28, 30, 33),
  (1, 28, 30, 34),
  (1, 28, 31, 34),
  (1, 28, 31, 35)
]

def keysAtPart158 : Array (Key) := #[
  (1, 28, 32, 34),
  (1, 28, 32, 35),
  (1, 29, 1, 3),
  (1, 29, 1, 4),
  (1, 29, 1, 5),
  (1, 29, 1, 6),
  (1, 29, 1, 7),
  (1, 29, 1, 8),
  (1, 29, 1, 9),
  (1, 29, 1, 10),
  (1, 29, 1, 11),
  (1, 29, 1, 12),
  (1, 29, 1, 13),
  (1, 29, 1, 14),
  (1, 29, 1, 15),
  (1, 29, 1, 16),
  (1, 29, 1, 17),
  (1, 29, 1, 18),
  (1, 29, 1, 19),
  (1, 29, 1, 20)
]

def keysAtPart159 : Array (Key) := #[
  (1, 29, 1, 21),
  (1, 29, 1, 22),
  (1, 29, 1, 23),
  (1, 29, 1, 24),
  (1, 29, 1, 25),
  (1, 29, 1, 28),
  (1, 29, 1, 31),
  (1, 29, 1, 32),
  (1, 29, 1, 33),
  (1, 29, 1, 34),
  (1, 29, 1, 35),
  (1, 29, 3, 26),
  (1, 29, 3, 31),
  (1, 29, 4, 26),
  (1, 29, 4, 31),
  (1, 29, 5, 26),
  (1, 29, 5, 31),
  (1, 29, 6, 26),
  (1, 29, 6, 31),
  (1, 29, 7, 26)
]

def keysAtPart160 : Array (Key) := #[
  (1, 29, 7, 31),
  (1, 29, 8, 26),
  (1, 29, 8, 31),
  (1, 29, 9, 26),
  (1, 29, 9, 31),
  (1, 29, 10, 26),
  (1, 29, 10, 31),
  (1, 29, 10, 32),
  (1, 29, 10, 33),
  (1, 29, 10, 34),
  (1, 29, 11, 26),
  (1, 29, 11, 31),
  (1, 29, 12, 26),
  (1, 29, 12, 31),
  (1, 29, 13, 26),
  (1, 29, 13, 31),
  (1, 29, 14, 26),
  (1, 29, 14, 31),
  (1, 29, 15, 26),
  (1, 29, 15, 31)
]

def keysAtPart161 : Array (Key) := #[
  (1, 29, 16, 26),
  (1, 29, 16, 31),
  (1, 29, 17, 26),
  (1, 29, 17, 31),
  (1, 29, 17, 32),
  (1, 29, 17, 34),
  (1, 29, 18, 26),
  (1, 29, 18, 31),
  (1, 29, 19, 26),
  (1, 29, 19, 31),
  (1, 29, 20, 26),
  (1, 29, 20, 31),
  (1, 29, 21, 26),
  (1, 29, 21, 31),
  (1, 29, 22, 26),
  (1, 29, 22, 31),
  (1, 29, 23, 26),
  (1, 29, 23, 31),
  (1, 29, 24, 26),
  (1, 29, 24, 31)
]

def keysAtPart162 : Array (Key) := #[
  (1, 29, 25, 26),
  (1, 29, 25, 31),
  (1, 29, 25, 32),
  (1, 29, 25, 33),
  (1, 29, 25, 34),
  (1, 29, 26, 28),
  (1, 29, 26, 32),
  (1, 29, 26, 33),
  (1, 29, 26, 34),
  (1, 29, 26, 35),
  (1, 29, 28, 31),
  (1, 29, 31, 33),
  (1, 29, 31, 35),
  (1, 30, 0, 2),
  (1, 30, 0, 26),
  (1, 30, 0, 27),
  (1, 30, 0, 28),
  (1, 30, 0, 29),
  (1, 30, 0, 32),
  (1, 30, 0, 33)
]

def keysAtPart163 : Array (Key) := #[
  (1, 30, 0, 34),
  (1, 30, 0, 35),
  (1, 30, 3, 26),
  (1, 30, 3, 32),
  (1, 30, 4, 26),
  (1, 30, 4, 32),
  (1, 30, 5, 26),
  (1, 30, 5, 32),
  (1, 30, 6, 26),
  (1, 30, 6, 32),
  (1, 30, 7, 26),
  (1, 30, 7, 32),
  (1, 30, 11, 32),
  (1, 30, 13, 26),
  (1, 30, 13, 32),
  (1, 30, 14, 26),
  (1, 30, 15, 26),
  (1, 30, 26, 32),
  (1, 30, 26, 33),
  (1, 30, 26, 34)
]

def keysAtPart164 : Array (Key) := #[
  (1, 30, 26, 35),
  (1, 35, 2, 13),
  (1, 35, 3, 4),
  (1, 35, 3, 5),
  (1, 35, 3, 6),
  (1, 35, 3, 7),
  (1, 35, 3, 8),
  (1, 35, 3, 9),
  (1, 35, 3, 10),
  (1, 35, 3, 11),
  (1, 35, 3, 12),
  (1, 35, 3, 13),
  (1, 35, 3, 14),
  (1, 35, 3, 15),
  (1, 35, 3, 16),
  (1, 35, 3, 17),
  (1, 35, 3, 18),
  (1, 35, 3, 19),
  (1, 35, 3, 20),
  (1, 35, 3, 21)
]

def keysAtPart165 : Array (Key) := #[
  (1, 35, 3, 22),
  (1, 35, 3, 23),
  (1, 35, 3, 24),
  (1, 35, 3, 25),
  (1, 35, 3, 26),
  (1, 35, 3, 30),
  (1, 35, 3, 31),
  (1, 35, 4, 6),
  (1, 35, 4, 7),
  (1, 35, 4, 8),
  (1, 35, 4, 9),
  (1, 35, 4, 10),
  (1, 35, 4, 11),
  (1, 35, 4, 12),
  (1, 35, 4, 13),
  (1, 35, 4, 14),
  (1, 35, 4, 15),
  (1, 35, 4, 16),
  (1, 35, 4, 17),
  (1, 35, 4, 18)
]

def keysAtPart166 : Array (Key) := #[
  (1, 35, 4, 19),
  (1, 35, 4, 20),
  (1, 35, 4, 21),
  (1, 35, 4, 22),
  (1, 35, 4, 23),
  (1, 35, 4, 24),
  (1, 35, 4, 25),
  (1, 35, 4, 26),
  (1, 35, 4, 30),
  (1, 35, 4, 31),
  (1, 35, 5, 7),
  (1, 35, 5, 8),
  (1, 35, 5, 9),
  (1, 35, 5, 10),
  (1, 35, 5, 11),
  (1, 35, 5, 12),
  (1, 35, 5, 13),
  (1, 35, 5, 14),
  (1, 35, 5, 15),
  (1, 35, 5, 16)
]

def keysAtPart167 : Array (Key) := #[
  (1, 35, 5, 17),
  (1, 35, 5, 18),
  (1, 35, 5, 19),
  (1, 35, 5, 20),
  (1, 35, 5, 21),
  (1, 35, 5, 22),
  (1, 35, 5, 23),
  (1, 35, 5, 24),
  (1, 35, 5, 25),
  (1, 35, 5, 26),
  (1, 35, 5, 30),
  (1, 35, 5, 31),
  (1, 35, 6, 9),
  (1, 35, 6, 10),
  (1, 35, 6, 11),
  (1, 35, 6, 12),
  (1, 35, 6, 13),
  (1, 35, 6, 14),
  (1, 35, 6, 15),
  (1, 35, 6, 16)
]

def keysAtPart168 : Array (Key) := #[
  (1, 35, 6, 17),
  (1, 35, 6, 18),
  (1, 35, 6, 19),
  (1, 35, 6, 20),
  (1, 35, 6, 21),
  (1, 35, 6, 22),
  (1, 35, 6, 23),
  (1, 35, 6, 24),
  (1, 35, 6, 25),
  (1, 35, 6, 30),
  (1, 35, 6, 31),
  (1, 35, 7, 9),
  (1, 35, 7, 10),
  (1, 35, 7, 11),
  (1, 35, 7, 12),
  (1, 35, 7, 13),
  (1, 35, 7, 14),
  (1, 35, 7, 15),
  (1, 35, 7, 16),
  (1, 35, 7, 17)
]

def keysAtPart169 : Array (Key) := #[
  (1, 35, 7, 18),
  (1, 35, 7, 19),
  (1, 35, 7, 20),
  (1, 35, 7, 21),
  (1, 35, 7, 22),
  (1, 35, 7, 23),
  (1, 35, 7, 24),
  (1, 35, 7, 25),
  (1, 35, 7, 26),
  (1, 35, 7, 30),
  (1, 35, 7, 31),
  (1, 35, 8, 10),
  (1, 35, 8, 11),
  (1, 35, 8, 12),
  (1, 35, 8, 13),
  (1, 35, 8, 14),
  (1, 35, 8, 15),
  (1, 35, 8, 16),
  (1, 35, 8, 17),
  (1, 35, 8, 18)
]

def keysAtPart170 : Array (Key) := #[
  (1, 35, 8, 19),
  (1, 35, 8, 20),
  (1, 35, 8, 21),
  (1, 35, 8, 22),
  (1, 35, 8, 23),
  (1, 35, 8, 24),
  (1, 35, 8, 25),
  (1, 35, 8, 26),
  (1, 35, 8, 30),
  (1, 35, 8, 31),
  (1, 35, 9, 11),
  (1, 35, 9, 12),
  (1, 35, 9, 13),
  (1, 35, 9, 14),
  (1, 35, 9, 15),
  (1, 35, 9, 16),
  (1, 35, 9, 17),
  (1, 35, 9, 18),
  (1, 35, 9, 19),
  (1, 35, 9, 20)
]

def keysAtPart171 : Array (Key) := #[
  (1, 35, 9, 21),
  (1, 35, 9, 22),
  (1, 35, 9, 23),
  (1, 35, 9, 24),
  (1, 35, 9, 25),
  (1, 35, 9, 26),
  (1, 35, 9, 30),
  (1, 35, 9, 31),
  (1, 35, 10, 12),
  (1, 35, 10, 13),
  (1, 35, 10, 14),
  (1, 35, 10, 15),
  (1, 35, 10, 16),
  (1, 35, 10, 17),
  (1, 35, 10, 18),
  (1, 35, 10, 19),
  (1, 35, 10, 20),
  (1, 35, 10, 21),
  (1, 35, 10, 22),
  (1, 35, 10, 23)
]

def keysAtPart172 : Array (Key) := #[
  (1, 35, 10, 24),
  (1, 35, 10, 25),
  (1, 35, 10, 26),
  (1, 35, 10, 30),
  (1, 35, 10, 31),
  (1, 35, 11, 12),
  (1, 35, 11, 13),
  (1, 35, 11, 14),
  (1, 35, 11, 15),
  (1, 35, 11, 16),
  (1, 35, 11, 17),
  (1, 35, 11, 18),
  (1, 35, 11, 19),
  (1, 35, 11, 20),
  (1, 35, 11, 21),
  (1, 35, 11, 22),
  (1, 35, 11, 23),
  (1, 35, 11, 24),
  (1, 35, 11, 25),
  (1, 35, 11, 26)
]

def keysAtPart173 : Array (Key) := #[
  (1, 35, 11, 28),
  (1, 35, 11, 29),
  (1, 35, 11, 30),
  (1, 35, 11, 31),
  (1, 35, 11, 32),
  (1, 35, 11, 33),
  (1, 35, 11, 34),
  (1, 35, 12, 15),
  (1, 35, 12, 16),
  (1, 35, 12, 17),
  (1, 35, 12, 18),
  (1, 35, 12, 19),
  (1, 35, 12, 20),
  (1, 35, 12, 21),
  (1, 35, 12, 22),
  (1, 35, 12, 23),
  (1, 35, 12, 24),
  (1, 35, 12, 25),
  (1, 35, 12, 26),
  (1, 35, 12, 28)
]

def keysAtPart174 : Array (Key) := #[
  (1, 35, 12, 29),
  (1, 35, 12, 30),
  (1, 35, 12, 31),
  (1, 35, 12, 32),
  (1, 35, 12, 33),
  (1, 35, 12, 34),
  (1, 35, 13, 15),
  (1, 35, 13, 19),
  (1, 35, 13, 20),
  (1, 35, 13, 21),
  (1, 35, 13, 22),
  (1, 35, 13, 23),
  (1, 35, 13, 24),
  (1, 35, 13, 25),
  (1, 35, 13, 26),
  (1, 35, 13, 27),
  (1, 35, 13, 28),
  (1, 35, 13, 29),
  (1, 35, 13, 30),
  (1, 35, 13, 31)
]

def keysAtPart175 : Array (Key) := #[
  (1, 35, 14, 21),
  (1, 35, 14, 22),
  (1, 35, 14, 23),
  (1, 35, 14, 24),
  (1, 35, 14, 25),
  (1, 35, 14, 26),
  (1, 35, 14, 30),
  (1, 35, 14, 31),
  (1, 35, 15, 21),
  (1, 35, 15, 22),
  (1, 35, 15, 23),
  (1, 35, 15, 24),
  (1, 35, 15, 25),
  (1, 35, 15, 26),
  (1, 35, 15, 30),
  (1, 35, 15, 31),
  (1, 35, 16, 26),
  (1, 35, 17, 26),
  (1, 35, 18, 26),
  (1, 35, 19, 26)
]

def keysAtPart176 : Array (Key) := #[
  (1, 35, 20, 26),
  (1, 35, 21, 26),
  (1, 35, 22, 26),
  (1, 35, 25, 26),
  (1, 35, 26, 31),
  (2, 52076478342, 0, 0),
  (2, 52076478214, 0, 0),
  (2, 52076478454, 0, 0),
  (2, 52076477446, 0, 0),
  (2, 52076477958, 0, 0),
  (2, 52076474374, 0, 0),
  (2, 67108857, 0, 0),
  (2, 60263759865, 0, 0),
  (2, 1006632957, 0, 0),
  (2, 134217699, 0, 0),
  (2, 134217219, 0, 0),
  (2, 134215907, 0, 0),
  (2, 1006632953, 0, 0),
  (2, 52010418058, 0, 0),
  (2, 52009631674, 0, 0)
]

def keysAtPart177 : Array (Key) := #[
  (2, 52009631714, 0, 0),
  (2, 52018020226, 0, 0),
  (2, 53486813154, 0, 0),
  (2, 52068351874, 0, 0),
  (2, 52024311682, 0, 0),
  (2, 52013301634, 0, 0),
  (2, 2097093, 0, 0),
  (2, 469762046, 0, 0),
  (2, 524237, 0, 0),
  (2, 940048141, 0, 0),
  (2, 536870902, 0, 0),
  (2, 52428788, 0, 0),
  (2, 2118123442, 0, 0),
  (2, 9596567493, 0, 0),
  (2, 2012217330, 0, 0),
  (2, 1006632909, 0, 0),
  (2, 469762038, 0, 0),
  (2, 939524089, 0, 0),
  (2, 136314836, 0, 0),
  (2, 201326585, 0, 0)
]

def keysAtPart178 : Array (Key) := #[
  (2, 67108860, 0, 0),
  (2, 37748283, 0, 0),
  (2, 5838471138, 0, 0),
  (2, 268435453, 0, 0),
  (2, 67174395, 0, 0),
  (2, 132136955, 0, 0),
  (2, 34494480380, 0, 0),
  (2, 64559251452, 0, 0),
  (2, 470810514, 0, 0),
  (2, 536870886, 0, 0),
  (2, 167768068, 0, 0),
  (2, 201322500, 0, 0),
  (2, 68154363, 0, 0),
  (2, 125891579, 0, 0),
  (2, 872415225, 0, 0),
  (2, 71303058, 0, 0),
  (2, 998244333, 0, 0),
  (2, 51673825170, 0, 0),
  (2, 60532195321, 0, 0),
  (2, 64827191316, 0, 0)
]

def keysAtPart179 : Array (Key) := #[
  (2, 67172562, 0, 0),
  (2, 1677721593, 0, 0),
  (2, 17649627142, 0, 0),
  (2, 66504882116, 0, 0),
  (2, 201334783, 0, 0),
  (2, 266338293, 0, 0),
  (2, 2147483526, 0, 0),
  (2, 1006629293, 0, 0),
  (2, 469761990, 0, 0),
  (2, 7981, 0, 0),
  (2, 35030859565, 0, 0),
  (2, 402652754, 0, 0),
  (2, 536756178, 0, 0),
  (2, 1006631940, 0, 0),
  (2, 406879684, 0, 0),
  (2, 51606731602, 0, 0),
  (2, 51606731090, 0, 0),
  (2, 7853, 0, 0),
  (2, 402661126, 0, 0),
  (2, 7597, 0, 0)
]

def keysAtPart180 : Array (Key) := #[
  (2, 939556013, 0, 0),
  (2, 469777746, 0, 0),
  (2, 469769222, 0, 0),
  (2, 1006629549, 0, 0),
  (2, 469761798, 0, 0),
  (2, 52009368582, 0, 0),
  (2, 473954310, 0, 0),
  (2, 60129573549, 0, 0),
  (2, 67122514, 0, 0),
  (2, 53351550982, 0, 0),
  (2, 738201606, 0, 0),
  (2, 65431138308, 0, 0),
  (2, 65431142396, 0, 0),
  (2, 402657286, 0, 0),
  (2, 51942275078, 0, 0),
  (2, 1073740804, 0, 0),
  (2, 469760006, 0, 0),
  (2, 53284444166, 0, 0),
  (2, 35769024505, 0, 0),
  (2, 2147426052, 0, 0)
]

def keysAtPart181 : Array (Key) := #[
  (2, 62209916924, 0, 0),
  (2, 134198267, 0, 0),
  (2, 66504875780, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 1820 then (if i < 900 then (if i < 440 then (if i < 220 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 160 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0))) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))))) else (if i < 320 then (if i < 260 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0)) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0)))) else (if i < 380 then (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0))) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0)))))) else (if i < 660 then (if i < 540 then (if i < 480 then (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0)) else (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else (if i < 520 then keysAtPart25[i-500]?.getD (3,0,0,0) else keysAtPart26[i-520]?.getD (3,0,0,0)))) else (if i < 600 then (if i < 560 then keysAtPart27[i-540]?.getD (3,0,0,0) else (if i < 580 then keysAtPart28[i-560]?.getD (3,0,0,0) else keysAtPart29[i-580]?.getD (3,0,0,0))) else (if i < 620 then keysAtPart30[i-600]?.getD (3,0,0,0) else (if i < 640 then keysAtPart31[i-620]?.getD (3,0,0,0) else keysAtPart32[i-640]?.getD (3,0,0,0))))) else (if i < 780 then (if i < 720 then (if i < 680 then keysAtPart33[i-660]?.getD (3,0,0,0) else (if i < 700 then keysAtPart34[i-680]?.getD (3,0,0,0) else keysAtPart35[i-700]?.getD (3,0,0,0))) else (if i < 740 then keysAtPart36[i-720]?.getD (3,0,0,0) else (if i < 760 then keysAtPart37[i-740]?.getD (3,0,0,0) else keysAtPart38[i-760]?.getD (3,0,0,0)))) else (if i < 840 then (if i < 800 then keysAtPart39[i-780]?.getD (3,0,0,0) else (if i < 820 then keysAtPart40[i-800]?.getD (3,0,0,0) else keysAtPart41[i-820]?.getD (3,0,0,0))) else (if i < 860 then keysAtPart42[i-840]?.getD (3,0,0,0) else (if i < 880 then keysAtPart43[i-860]?.getD (3,0,0,0) else keysAtPart44[i-880]?.getD (3,0,0,0))))))) else (if i < 1360 then (if i < 1120 then (if i < 1000 then (if i < 940 then (if i < 920 then keysAtPart45[i-900]?.getD (3,0,0,0) else keysAtPart46[i-920]?.getD (3,0,0,0)) else (if i < 960 then keysAtPart47[i-940]?.getD (3,0,0,0) else (if i < 980 then keysAtPart48[i-960]?.getD (3,0,0,0) else keysAtPart49[i-980]?.getD (3,0,0,0)))) else (if i < 1060 then (if i < 1020 then keysAtPart50[i-1000]?.getD (3,0,0,0) else (if i < 1040 then keysAtPart51[i-1020]?.getD (3,0,0,0) else keysAtPart52[i-1040]?.getD (3,0,0,0))) else (if i < 1080 then keysAtPart53[i-1060]?.getD (3,0,0,0) else (if i < 1100 then keysAtPart54[i-1080]?.getD (3,0,0,0) else keysAtPart55[i-1100]?.getD (3,0,0,0))))) else (if i < 1240 then (if i < 1180 then (if i < 1140 then keysAtPart56[i-1120]?.getD (3,0,0,0) else (if i < 1160 then keysAtPart57[i-1140]?.getD (3,0,0,0) else keysAtPart58[i-1160]?.getD (3,0,0,0))) else (if i < 1200 then keysAtPart59[i-1180]?.getD (3,0,0,0) else (if i < 1220 then keysAtPart60[i-1200]?.getD (3,0,0,0) else keysAtPart61[i-1220]?.getD (3,0,0,0)))) else (if i < 1300 then (if i < 1260 then keysAtPart62[i-1240]?.getD (3,0,0,0) else (if i < 1280 then keysAtPart63[i-1260]?.getD (3,0,0,0) else keysAtPart64[i-1280]?.getD (3,0,0,0))) else (if i < 1320 then keysAtPart65[i-1300]?.getD (3,0,0,0) else (if i < 1340 then keysAtPart66[i-1320]?.getD (3,0,0,0) else keysAtPart67[i-1340]?.getD (3,0,0,0)))))) else (if i < 1580 then (if i < 1460 then (if i < 1400 then (if i < 1380 then keysAtPart68[i-1360]?.getD (3,0,0,0) else keysAtPart69[i-1380]?.getD (3,0,0,0)) else (if i < 1420 then keysAtPart70[i-1400]?.getD (3,0,0,0) else (if i < 1440 then keysAtPart71[i-1420]?.getD (3,0,0,0) else keysAtPart72[i-1440]?.getD (3,0,0,0)))) else (if i < 1520 then (if i < 1480 then keysAtPart73[i-1460]?.getD (3,0,0,0) else (if i < 1500 then keysAtPart74[i-1480]?.getD (3,0,0,0) else keysAtPart75[i-1500]?.getD (3,0,0,0))) else (if i < 1540 then keysAtPart76[i-1520]?.getD (3,0,0,0) else (if i < 1560 then keysAtPart77[i-1540]?.getD (3,0,0,0) else keysAtPart78[i-1560]?.getD (3,0,0,0))))) else (if i < 1700 then (if i < 1640 then (if i < 1600 then keysAtPart79[i-1580]?.getD (3,0,0,0) else (if i < 1620 then keysAtPart80[i-1600]?.getD (3,0,0,0) else keysAtPart81[i-1620]?.getD (3,0,0,0))) else (if i < 1660 then keysAtPart82[i-1640]?.getD (3,0,0,0) else (if i < 1680 then keysAtPart83[i-1660]?.getD (3,0,0,0) else keysAtPart84[i-1680]?.getD (3,0,0,0)))) else (if i < 1760 then (if i < 1720 then keysAtPart85[i-1700]?.getD (3,0,0,0) else (if i < 1740 then keysAtPart86[i-1720]?.getD (3,0,0,0) else keysAtPart87[i-1740]?.getD (3,0,0,0))) else (if i < 1780 then keysAtPart88[i-1760]?.getD (3,0,0,0) else (if i < 1800 then keysAtPart89[i-1780]?.getD (3,0,0,0) else keysAtPart90[i-1800]?.getD (3,0,0,0)))))))) else (if i < 2720 then (if i < 2260 then (if i < 2040 then (if i < 1920 then (if i < 1860 then (if i < 1840 then keysAtPart91[i-1820]?.getD (3,0,0,0) else keysAtPart92[i-1840]?.getD (3,0,0,0)) else (if i < 1880 then keysAtPart93[i-1860]?.getD (3,0,0,0) else (if i < 1900 then keysAtPart94[i-1880]?.getD (3,0,0,0) else keysAtPart95[i-1900]?.getD (3,0,0,0)))) else (if i < 1980 then (if i < 1940 then keysAtPart96[i-1920]?.getD (3,0,0,0) else (if i < 1960 then keysAtPart97[i-1940]?.getD (3,0,0,0) else keysAtPart98[i-1960]?.getD (3,0,0,0))) else (if i < 2000 then keysAtPart99[i-1980]?.getD (3,0,0,0) else (if i < 2020 then keysAtPart100[i-2000]?.getD (3,0,0,0) else keysAtPart101[i-2020]?.getD (3,0,0,0))))) else (if i < 2140 then (if i < 2080 then (if i < 2060 then keysAtPart102[i-2040]?.getD (3,0,0,0) else keysAtPart103[i-2060]?.getD (3,0,0,0)) else (if i < 2100 then keysAtPart104[i-2080]?.getD (3,0,0,0) else (if i < 2120 then keysAtPart105[i-2100]?.getD (3,0,0,0) else keysAtPart106[i-2120]?.getD (3,0,0,0)))) else (if i < 2200 then (if i < 2160 then keysAtPart107[i-2140]?.getD (3,0,0,0) else (if i < 2180 then keysAtPart108[i-2160]?.getD (3,0,0,0) else keysAtPart109[i-2180]?.getD (3,0,0,0))) else (if i < 2220 then keysAtPart110[i-2200]?.getD (3,0,0,0) else (if i < 2240 then keysAtPart111[i-2220]?.getD (3,0,0,0) else keysAtPart112[i-2240]?.getD (3,0,0,0)))))) else (if i < 2480 then (if i < 2360 then (if i < 2300 then (if i < 2280 then keysAtPart113[i-2260]?.getD (3,0,0,0) else keysAtPart114[i-2280]?.getD (3,0,0,0)) else (if i < 2320 then keysAtPart115[i-2300]?.getD (3,0,0,0) else (if i < 2340 then keysAtPart116[i-2320]?.getD (3,0,0,0) else keysAtPart117[i-2340]?.getD (3,0,0,0)))) else (if i < 2420 then (if i < 2380 then keysAtPart118[i-2360]?.getD (3,0,0,0) else (if i < 2400 then keysAtPart119[i-2380]?.getD (3,0,0,0) else keysAtPart120[i-2400]?.getD (3,0,0,0))) else (if i < 2440 then keysAtPart121[i-2420]?.getD (3,0,0,0) else (if i < 2460 then keysAtPart122[i-2440]?.getD (3,0,0,0) else keysAtPart123[i-2460]?.getD (3,0,0,0))))) else (if i < 2600 then (if i < 2540 then (if i < 2500 then keysAtPart124[i-2480]?.getD (3,0,0,0) else (if i < 2520 then keysAtPart125[i-2500]?.getD (3,0,0,0) else keysAtPart126[i-2520]?.getD (3,0,0,0))) else (if i < 2560 then keysAtPart127[i-2540]?.getD (3,0,0,0) else (if i < 2580 then keysAtPart128[i-2560]?.getD (3,0,0,0) else keysAtPart129[i-2580]?.getD (3,0,0,0)))) else (if i < 2660 then (if i < 2620 then keysAtPart130[i-2600]?.getD (3,0,0,0) else (if i < 2640 then keysAtPart131[i-2620]?.getD (3,0,0,0) else keysAtPart132[i-2640]?.getD (3,0,0,0))) else (if i < 2680 then keysAtPart133[i-2660]?.getD (3,0,0,0) else (if i < 2700 then keysAtPart134[i-2680]?.getD (3,0,0,0) else keysAtPart135[i-2700]?.getD (3,0,0,0))))))) else (if i < 3180 then (if i < 2940 then (if i < 2820 then (if i < 2760 then (if i < 2740 then keysAtPart136[i-2720]?.getD (3,0,0,0) else keysAtPart137[i-2740]?.getD (3,0,0,0)) else (if i < 2780 then keysAtPart138[i-2760]?.getD (3,0,0,0) else (if i < 2800 then keysAtPart139[i-2780]?.getD (3,0,0,0) else keysAtPart140[i-2800]?.getD (3,0,0,0)))) else (if i < 2880 then (if i < 2840 then keysAtPart141[i-2820]?.getD (3,0,0,0) else (if i < 2860 then keysAtPart142[i-2840]?.getD (3,0,0,0) else keysAtPart143[i-2860]?.getD (3,0,0,0))) else (if i < 2900 then keysAtPart144[i-2880]?.getD (3,0,0,0) else (if i < 2920 then keysAtPart145[i-2900]?.getD (3,0,0,0) else keysAtPart146[i-2920]?.getD (3,0,0,0))))) else (if i < 3060 then (if i < 3000 then (if i < 2960 then keysAtPart147[i-2940]?.getD (3,0,0,0) else (if i < 2980 then keysAtPart148[i-2960]?.getD (3,0,0,0) else keysAtPart149[i-2980]?.getD (3,0,0,0))) else (if i < 3020 then keysAtPart150[i-3000]?.getD (3,0,0,0) else (if i < 3040 then keysAtPart151[i-3020]?.getD (3,0,0,0) else keysAtPart152[i-3040]?.getD (3,0,0,0)))) else (if i < 3120 then (if i < 3080 then keysAtPart153[i-3060]?.getD (3,0,0,0) else (if i < 3100 then keysAtPart154[i-3080]?.getD (3,0,0,0) else keysAtPart155[i-3100]?.getD (3,0,0,0))) else (if i < 3140 then keysAtPart156[i-3120]?.getD (3,0,0,0) else (if i < 3160 then keysAtPart157[i-3140]?.getD (3,0,0,0) else keysAtPart158[i-3160]?.getD (3,0,0,0)))))) else (if i < 3400 then (if i < 3280 then (if i < 3220 then (if i < 3200 then keysAtPart159[i-3180]?.getD (3,0,0,0) else keysAtPart160[i-3200]?.getD (3,0,0,0)) else (if i < 3240 then keysAtPart161[i-3220]?.getD (3,0,0,0) else (if i < 3260 then keysAtPart162[i-3240]?.getD (3,0,0,0) else keysAtPart163[i-3260]?.getD (3,0,0,0)))) else (if i < 3340 then (if i < 3300 then keysAtPart164[i-3280]?.getD (3,0,0,0) else (if i < 3320 then keysAtPart165[i-3300]?.getD (3,0,0,0) else keysAtPart166[i-3320]?.getD (3,0,0,0))) else (if i < 3360 then keysAtPart167[i-3340]?.getD (3,0,0,0) else (if i < 3380 then keysAtPart168[i-3360]?.getD (3,0,0,0) else keysAtPart169[i-3380]?.getD (3,0,0,0))))) else (if i < 3520 then (if i < 3460 then (if i < 3420 then keysAtPart170[i-3400]?.getD (3,0,0,0) else (if i < 3440 then keysAtPart171[i-3420]?.getD (3,0,0,0) else keysAtPart172[i-3440]?.getD (3,0,0,0))) else (if i < 3480 then keysAtPart173[i-3460]?.getD (3,0,0,0) else (if i < 3500 then keysAtPart174[i-3480]?.getD (3,0,0,0) else keysAtPart175[i-3500]?.getD (3,0,0,0)))) else (if i < 3580 then (if i < 3540 then keysAtPart176[i-3520]?.getD (3,0,0,0) else (if i < 3560 then keysAtPart177[i-3540]?.getD (3,0,0,0) else keysAtPart178[i-3560]?.getD (3,0,0,0))) else (if i < 3600 then keysAtPart179[i-3580]?.getD (3,0,0,0) else (if i < 3620 then keysAtPart180[i-3600]?.getD (3,0,0,0) else keysAtPart181[i-3620]?.getD (3,0,0,0)))))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(479, 151), (488, 153), (510, 157), (521, 159), (530, 161), (539, 163), (551, 165), (560, 167), (569, 169), (578, 171), (587, 173), (596, 175), (605, 177), (614, 179), (623, 181), (632, 183), (641, 185), (652, 187), (663, 189), (673, 191), (682, 193), (3559, 0)],
  [(469, 147), (475, 151), (648, 187), (659, 189), (670, 191), (680, 197), (681, 201), (682, 203), (683, 205), (684, 207), (685, 209), (686, 211), (687, 213), (688, 215), (3551, 0)],
  [(2515, 1855), (2522, 1857), (2525, 1859), (2528, 1861), (2531, 1863), (2534, 1865), (3532, 0)],
  [(3624, 193), (3625, 1871), (485, 151), (494, 153), (504, 155), (516, 157), (527, 159), (536, 161), (545, 163), (557, 165), (566, 167), (575, 169), (584, 171), (593, 173), (602, 175), (611, 177), (620, 179), (629, 181), (638, 183), (647, 185), (658, 187), (669, 189), (679, 191), (697, 195), (698, 201), (699, 203), (3532, 1854), (2502, 1853), (2513, 1867), (2514, 1869), (3537, 0)],
  [(451, 147), (473, 151), (505, 187), (506, 189), (507, 191), (508, 197), (509, 201), (510, 203), (511, 205), (512, 207), (513, 209), (514, 211), (515, 213), (516, 215), (3551, 0)],
  [(3624, 193), (3625, 1871), (3627, 157), (448, 151), (449, 153), (450, 155), (452, 159), (453, 161), (454, 163), (455, 165), (456, 167), (457, 169), (458, 171), (459, 173), (460, 175), (461, 177), (462, 179), (463, 181), (464, 183), (465, 185), (466, 187), (467, 189), (468, 191), (470, 195), (471, 201), (472, 203), (3532, 1854), (2502, 1853), (2513, 1867), (2514, 1869), (3537, 0)],
  [(455, 147), (474, 151), (546, 187), (547, 189), (548, 191), (549, 197), (550, 201), (552, 205), (553, 207), (554, 209), (555, 211), (3551, 0)],
  [(468, 147), (671, 197), (672, 201), (673, 203), (674, 205), (675, 207), (676, 209), (677, 211), (678, 213), (679, 215), (3560, 0)],
  [(3630, 191), (452, 147), (523, 207), (524, 209), (3551, 0)],
  [(2502, 1855), (2503, 1857), (2504, 1859), (2505, 1861), (2506, 1863), (2507, 1865), (3532, 0)],
  [(2513, 1855), (2520, 1857), (2523, 1859), (2526, 1861), (2529, 1863), (2532, 1865), (3532, 0)],
  [(2514, 1855), (2521, 1857), (2524, 1859), (2527, 1861), (2530, 1863), (2533, 1865), (3532, 0)],
  [(3624, 193), (3625, 1871), (3627, 157), (3630, 191), (3632, 1853), (3633, 1867), (3634, 1869), (489, 153), (499, 155), (531, 161), (540, 163), (552, 165), (561, 167), (570, 169), (579, 171), (588, 173), (597, 175), (606, 177), (615, 179), (624, 181), (633, 183), (642, 185), (653, 187), (664, 189), (692, 195), (3559, 0)],
  [(3630, 191), (476, 151), (649, 187), (660, 189), (689, 197), (693, 207), (695, 211), (3551, 0)],
  [(3624, 193), (3625, 1871), (3627, 157), (3630, 191), (3632, 1853), (3633, 1867), (3634, 1869), (490, 153), (500, 155), (532, 161), (541, 163), (562, 167), (571, 169), (580, 171), (589, 173), (598, 175), (607, 177), (616, 179), (625, 181), (634, 183), (643, 185), (654, 187), (665, 189), (3537, 0)],
  [(3624, 193), (3625, 1871), (3627, 157), (3630, 191), (3632, 1853), (3633, 1867), (3634, 1869), (3636, 195), (3637, 207), (3560, 196), (486, 153), (496, 155), (528, 161), (537, 163), (558, 167), (567, 169), (576, 171), (585, 173), (594, 175), (603, 177), (612, 179), (621, 181), (630, 183), (639, 185), (650, 187), (661, 189), (3537, 0)],
  [(3632, 1853), (3633, 1867), (3634, 1869), (495, 155), (3629, 0)],
  [(3624, 193), (3625, 1871), (3627, 157), (3630, 191), (3632, 1853), (3633, 1867), (3634, 1869), (3626, 215), (3628, 147), (3635, 205), (3636, 195), (3639, 165), (3638, 210), (492, 153), (502, 155), (534, 161), (543, 163), (564, 167), (573, 169), (582, 171), (591, 173), (600, 175), (609, 177), (618, 179), (627, 181), (636, 183), (645, 185), (656, 187), (667, 189), (3537, 0)],
  [(3626, 215), (3640, 158), (517, 187), (518, 189), (519, 197), (522, 205), (525, 211), (3631, 0)],
  [(3624, 193), (3625, 1871), (3627, 157), (3630, 191), (3632, 1853), (3633, 1867), (3634, 1869), (3641, 212), (493, 153), (503, 155), (526, 159), (535, 161), (544, 163), (556, 165), (565, 167), (574, 169), (583, 171), (592, 173), (601, 175), (610, 177), (619, 179), (628, 181), (637, 183), (646, 185), (657, 187), (668, 189), (696, 195), (3537, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(3626, 215), (3628, 147), (3642, 150), (477, 197), (480, 205), (481, 207), (483, 211), (484, 213), (3560, 0)],
  [(3625, 1871), (3632, 1853), (3633, 1867), (3634, 1869), (498, 155), (691, 195), (3623, 0)],
  [(3624, 193), (3625, 1871), (3627, 157), (3630, 191), (3632, 1853), (3633, 1867), (3634, 1869), (3644, 203), (3643, 208), (482, 151), (491, 153), (501, 155), (524, 159), (533, 161), (542, 163), (563, 167), (572, 169), (581, 171), (590, 173), (599, 175), (608, 177), (617, 179), (626, 181), (635, 183), (644, 185), (655, 187), (666, 189), (3537, 0)],
  [(3624, 193), (3625, 1871), (3627, 157), (3630, 191), (3632, 1853), (3633, 1867), (3634, 1869), (3645, 200), (478, 151), (487, 153), (497, 155), (520, 159), (529, 161), (538, 163), (559, 167), (568, 169), (577, 171), (586, 173), (595, 175), (604, 177), (613, 179), (622, 181), (631, 183), (640, 185), (651, 187), (662, 189), (3559, 0)],
  [(3626, 215), (3644, 203), (3646, 164), (556, 213), (3639, 0)],
  [(3630, 191), (470, 147), (476, 151), (649, 187), (660, 189), (689, 197), (690, 201), (691, 203), (692, 205), (693, 207), (694, 209), (695, 211), (696, 213), (697, 215), (3551, 0)],
  [(2314, 797), (2404, 847), (2405, 849), (3613, 0)],
  [(3391, 2541), (3399, 2557), (3404, 2567), (3406, 2571), (3535, 0)],
  [(268, 73), (298, 79), (327, 81), (433, 131), (434, 135), (435, 139), (436, 141), (437, 143), (3562, 0)],
  [(3651, 121), (277, 73), (307, 79), (336, 81), (341, 83), (346, 85), (351, 87), (356, 89), (361, 91), (366, 93), (371, 95), (376, 97), (381, 99), (386, 101), (391, 103), (396, 105), (401, 107), (406, 109), (411, 111), (416, 113), (421, 115), (426, 117), (431, 119), (441, 123), (446, 127), (3563, 0)],
  [(3652, 141), (251, 73), (281, 79), (310, 81), (348, 131), (349, 135), (350, 139), (352, 143), (3562, 0)],
  [(3651, 121), (3653, 87), (274, 73), (304, 79), (333, 81), (339, 83), (344, 85), (354, 89), (359, 91), (364, 93), (369, 95), (374, 97), (379, 99), (384, 101), (389, 103), (394, 105), (399, 107), (404, 109), (409, 111), (414, 113), (419, 115), (424, 117), (429, 119), (439, 123), (444, 127), (3563, 0)],
  [(3652, 141), (3654, 135), (262, 73), (292, 79), (321, 81), (403, 131), (405, 139), (407, 143), (3562, 0)],
  [(3651, 121), (3653, 87), (3655, 109), (276, 73), (306, 79), (335, 81), (340, 83), (345, 85), (355, 89), (360, 91), (365, 93), (370, 95), (375, 97), (380, 99), (385, 101), (390, 103), (395, 105), (400, 107), (410, 111), (415, 113), (420, 115), (425, 117), (430, 119), (440, 123), (445, 127), (3563, 0)],
  [(3651, 121), (3653, 87), (3655, 109), (272, 73), (302, 79), (331, 81), (338, 83), (343, 85), (353, 89), (358, 91), (363, 93), (368, 95), (373, 97), (378, 99), (383, 101), (388, 103), (393, 105), (398, 107), (408, 111), (413, 113), (418, 115), (423, 117), (428, 119), (438, 123), (443, 127), (3563, 0)],
  [(3651, 121), (3652, 141), (3653, 87), (3654, 135), (3655, 109), (3656, 139), (3657, 131), (3562, 142), (342, 83), (347, 85), (357, 89), (362, 91), (367, 93), (372, 95), (377, 97), (382, 99), (387, 101), (392, 103), (397, 105), (402, 107), (412, 111), (417, 113), (422, 115), (427, 117), (432, 119), (442, 123), (447, 127), (3563, 0)],
  [(3651, 121), (3652, 141), (3653, 87), (3654, 135), (3656, 139), (3657, 131), (3327, 2529), (3349, 2531), (3523, 2571), (3561, 0)],
  [(3651, 121), (3652, 141), (3653, 87), (3654, 135), (3656, 139), (3657, 131), (3659, 2573), (3561, 2570), (3564, 2532), (3368, 0)],
  [(3659, 2573), (3660, 2528), (3307, 2533), (3324, 2567), (3326, 2571), (3534, 0)],
  [(3659, 2573), (3661, 2530), (3346, 2567), (3348, 2571), (3535, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(3662, 2540), (3333, 2531), (3353, 2533), (3439, 2567), (3441, 2571), (3442, 2573), (3536, 0)],
  [(3321, 2529), (3343, 2531), (3363, 2533), (3382, 2535), (3436, 2541), (3520, 2573), (3564, 0)],
  [(3664, 2561), (3660, 2562), (3364, 2533), (3521, 2573), (3564, 0)],
  [(3664, 2561), (3665, 2528), (3322, 2563), (3323, 2565), (3325, 2569), (3661, 0)],
  [(3651, 121), (3652, 141), (3653, 87), (3654, 135), (3656, 139), (3657, 131), (3308, 2529), (3330, 2531), (3372, 2541), (3382, 2561), (3383, 2563), (3387, 2571), (3561, 0)],
  [(3330, 2535), (3333, 2541), (3343, 2561), (3345, 2565), (3347, 2569), (3662, 0)],
  [(3664, 2561), (3667, 2535), (3668, 2531), (3666, 2540), (3438, 2565), (3440, 2569), (3663, 0)],
  [(3667, 2535), (3669, 2562), (3322, 2529), (3344, 2531), (3437, 2541), (3665, 0)],
  [(2307, 797), (2337, 833), (2338, 835), (2339, 837), (2340, 839), (2342, 843), (2343, 847), (2344, 849), (2346, 861), (3582, 0)],
  [(2309, 797), (2357, 835), (2362, 847), (2363, 849), (3582, 0)],
  [(2311, 797), (2381, 847), (2382, 849), (3582, 0)],
  [(3625, 1871), (3633, 1867), (3634, 1869), (3567, 1946), (2758, 1951), (2759, 1953), (2760, 1955), (2761, 1957), (2762, 1959), (2763, 1961), (2764, 1963), (2765, 1965), (2766, 1967), (2767, 1969), (2768, 1971), (2769, 1973), (2770, 1975), (2771, 1977), (2772, 1979), (2773, 1981), (3557, 0)],
  [(2774, 1947), (2783, 1951), (2814, 1955), (3558, 0)],
  [(3675, 1983), (3674, 1984), (2775, 1947), (2784, 1951), (2815, 1955), (3558, 0)],
  [(2776, 1947), (2785, 1951), (2800, 1953), (2816, 1955), (2831, 1957), (2846, 1959), (2861, 1961), (2876, 1963), (2890, 1965), (2903, 1967), (3570, 0)],
  [(2803, 1953), (2834, 1957), (2849, 1959), (2864, 1961), (2879, 1963), (2893, 1965), (2906, 1967), (3570, 0)],
  [(2766, 1947), (2782, 1951), (2813, 1955), (2903, 1987), (2904, 1989), (2905, 1991), (3558, 0)],
  [(2802, 1953), (2833, 1957), (2848, 1959), (2863, 1961), (2878, 1963), (2892, 1965), (3570, 0)],
  [(3677, 1987), (3678, 1993), (3679, 1967), (3680, 1991), (3558, 1988), (2801, 1953), (2832, 1957), (2847, 1959), (2862, 1961), (2877, 1963), (2891, 1965), (3570, 0)],
  [(2760, 1947), (2814, 1983), (2815, 1985), (2816, 1987), (2817, 1989), (2818, 1991), (2819, 1993), (3566, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(2777, 1947), (2786, 1951), (2817, 1955), (3681, 0)],
  [(2779, 1947), (2788, 1951), (3678, 0)],
  [(3677, 1987), (3682, 1955), (3683, 1989), (3684, 1993), (3676, 1990), (3679, 1967), (2778, 1947), (2787, 1951), (3680, 0)],
  [(3685, 1994), (2780, 1947), (2789, 1951), (2804, 1953), (2820, 1955), (2835, 1957), (2850, 1959), (2865, 1961), (2880, 1963), (2894, 1965), (2907, 1967), (3571, 0)],
  [(3625, 1871), (3632, 1853), (3633, 1867), (3634, 1869), (3686, 1996), (2790, 1951), (2805, 1953), (2821, 1955), (2836, 1957), (2851, 1959), (2866, 1961), (2881, 1963), (2895, 1965), (2908, 1967), (2921, 1969), (2935, 1971), (2948, 1973), (2956, 1975), (2964, 1977), (2972, 1979), (2984, 1981), (2992, 1983), (3004, 1985), (3013, 1987), (3021, 1989), (3029, 1991), (3038, 1993), (3046, 1995), (3574, 0)],
  [(3625, 1871), (3632, 1853), (3633, 1867), (3634, 1869), (2793, 1951), (2808, 1953), (2824, 1955), (2839, 1957), (2854, 1959), (2869, 1961), (2884, 1963), (2898, 1965), (2911, 1967), (2924, 1969), (2938, 1971), (2951, 1973), (2959, 1975), (2967, 1977), (2975, 1979), (2987, 1981), (2995, 1983), (3007, 1985), (3016, 1987), (3024, 1989), (3032, 1991), (3041, 1993), (3049, 1995), (3056, 2003), (3574, 0)],
  [(3625, 1871), (3632, 1853), (3633, 1867), (3634, 1869), (2797, 1951), (2812, 1953), (2828, 1955), (2843, 1957), (2858, 1959), (2873, 1961), (2888, 1963), (2902, 1965), (2915, 1967), (2928, 1969), (2942, 1971), (2955, 1973), (2963, 1975), (2971, 1977), (2979, 1979), (2991, 1981), (2999, 1983), (3011, 1985), (3020, 1987), (3028, 1989), (3036, 1991), (3045, 1993), (3053, 1995), (3060, 2003), (3574, 0)],
  [(3632, 1853), (3633, 1867), (3634, 1869), (3620, 2160), (3259, 2227), (3260, 2229), (3618, 0)],
  [(3184, 2091), (3240, 2141), (3241, 2151), (3242, 2153), (3243, 2155), (3244, 2157), (3593, 0)],
  [(3169, 2091), (3205, 2141), (3206, 2151), (3207, 2153), (3208, 2155), (3209, 2157), (3593, 0)],
  [(3206, 2109), (3211, 2111), (3213, 2113), (3215, 2115), (3217, 2117), (3219, 2119), (3221, 2121), (3223, 2123), (3227, 2125), (3229, 2127), (3231, 2129), (3233, 2131), (3235, 2133), (3237, 2135), (3239, 2137), (3241, 2139), (3620, 2160), (3253, 2165), (3255, 2215), (3257, 2219), (3690, 0)],
  [(3173, 2091), (3216, 2141), (3217, 2151), (3612, 0)],
  [(3625, 1871), (3632, 1853), (3633, 1867), (3634, 1869), (3691, 2139), (3692, 2109), (3620, 2160), (3253, 2165), (3255, 2215), (3256, 2217), (3257, 2219), (3259, 2227), (3260, 2229), (3261, 2231), (3581, 1856), (2517, 1861), (3574, 2002), (3054, 1997), (3058, 2011), (3059, 2013), (3578, 2076), (3143, 2069), (3156, 2083), (3157, 2085), (3618, 0)],
  [(3651, 121), (3655, 109), (3657, 131), (3254, 2161), (3262, 2167), (3264, 2169), (3266, 2171), (3268, 2173), (3270, 2175), (3273, 2187), (3275, 2189), (3276, 2191), (3277, 2225), (3278, 2227), (3279, 2229), (3280, 2231), (3619, 0)],
  [(2305, 793), (2329, 799), (2345, 801), (2348, 803), (2364, 805), (2367, 807), (2383, 809), (2386, 811), (2406, 819), (2415, 823), (2419, 825), (2423, 827), (2427, 829), (2431, 831), (2434, 833), (2437, 835), (2440, 837), (2444, 839), (2448, 841), (2452, 843), (3621, 0)],
  [(259, 73), (289, 79), (318, 81), (3658, 0)],
  [(258, 73), (288, 79), (317, 81), (3658, 0)],
  [(2767, 1947), (2916, 1987), (2917, 1989), (2918, 1991), (2919, 1993), (2920, 1995), (2921, 1997), (2922, 2003), (2923, 2005), (2924, 2007), (2925, 2009), (2926, 2011), (2927, 2013), (3558, 0)],
  [(3625, 1871), (3632, 1853), (3633, 1867), (3634, 1869), (3689, 2015), (3700, 1969), (3574, 2002), (3054, 1997), (3056, 2007), (3057, 2009), (3058, 2011), (3059, 2013), (3578, 2080), (3117, 2041), (3160, 2085), (3161, 2087), (3609, 0)],
  [(3632, 1853), (3205, 2109), (3210, 2111), (3214, 2115), (3216, 2117), (3218, 2119), (3220, 2121), (3222, 2123), (3226, 2125), (3228, 2127), (3230, 2129), (3232, 2131), (3234, 2133), (3236, 2135), (3238, 2137), (3240, 2139), (3245, 2145), (3610, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(3306, 2527), (3329, 2529), (3351, 2531), (3370, 2533), (3390, 2535), (3409, 2537), (3427, 2539), (3444, 2541), (3463, 2543), (3482, 2545), (3499, 2547), (3507, 2549), (3515, 2551), (3524, 2573), (3564, 0)],
  [(3703, 2583), (3612, 2580), (3305, 2527), (3328, 2529), (3350, 2531), (3369, 2533), (3389, 2535), (3408, 2537), (3426, 2539), (3443, 2541), (3462, 2543), (3481, 2545), (3498, 2547), (3506, 2549), (3514, 2551), (3564, 0)],
  [(249, 83), (250, 85), (252, 89), (273, 133), (275, 137), (3666, 0)],
  [(3652, 141), (3654, 135), (3656, 139), (3657, 131), (3705, 73), (3562, 78), (279, 83), (280, 85), (282, 89), (303, 133), (305, 137), (3666, 0)],
  [(3706, 80), (309, 85), (311, 89), (332, 133), (334, 137), (3660, 0)],
  [(278, 73), (308, 79), (337, 81), (3658, 0)],
  [(3319, 2529), (3361, 2533), (3518, 2573), (3564, 0)],
  [(3708, 143), (3359, 2553), (3360, 2555), (3361, 2557), (3362, 2559), (3706, 0)],
  [(3317, 2529), (3516, 2573), (3564, 0)],
  [(3708, 143), (3327, 2529), (3349, 2531), (3388, 2535), (3407, 2537), (3517, 2555), (3519, 2559), (3665, 0)],
  [(3708, 143), (3664, 2561), (3709, 2557), (3710, 2533), (3711, 2553), (3712, 2573), (3564, 2528), (3318, 2555), (3320, 2559), (3666, 0)],
  [(3708, 143), (3713, 2540), (3432, 2553), (3433, 2555), (3434, 2557), (3435, 2559), (3670, 0)],
  [(3625, 1871), (3632, 1853), (3633, 1867), (3634, 1869), (2482, 1855), (2483, 1857), (2484, 1859), (2485, 1861), (2486, 1863), (2487, 1865), (3531, 0)],
  [(3062, 2017), (3086, 2023), (3089, 2025), (3091, 2027), (3097, 2035), (3104, 2047), (3105, 2049), (3106, 2051), (3107, 2053), (3108, 2055), (3109, 2057), (3110, 2059), (3111, 2063), (3112, 2065), (3113, 2067), (3114, 2069), (3115, 2077), (3116, 2079), (3117, 2081), (3118, 2083), (3119, 2085), (3120, 2087), (3594, 0)],
  [(2303, 793), (2306, 799), (2307, 801), (2308, 803), (2309, 805), (2310, 807), (2311, 809), (2312, 811), (2315, 823), (2316, 825), (2317, 827), (2318, 829), (2319, 831), (2320, 833), (2321, 835), (2322, 837), (2323, 839), (2324, 841), (2325, 843), (3621, 0)],
  [(3353, 2541), (3354, 2543), (3359, 2553), (3360, 2555), (3361, 2557), (3362, 2559), (3363, 2561), (3364, 2563), (3365, 2565), (3366, 2567), (3367, 2569), (3368, 2571), (3535, 0)],
  [(3718, 2533), (3664, 2561), (3709, 2557), (3564, 2528), (3318, 2555), (3322, 2563), (3323, 2565), (3324, 2567), (3325, 2569), (3326, 2571), (3534, 0)],
  [(3333, 2531), (3353, 2533), (3372, 2535), (3433, 2555), (3434, 2557), (3437, 2563), (3438, 2565), (3439, 2567), (3440, 2569), (3441, 2571), (3536, 0)],
  [(3323, 2529), (3345, 2531), (3365, 2533), (3384, 2535), (3564, 0)],
  [(3332, 2539), (3333, 2541), (3340, 2555), (3344, 2563), (3346, 2567), (3347, 2569), (3348, 2571), (3535, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(3664, 2561), (3720, 2541), (3721, 2565), (3722, 2531), (3719, 2534), (3379, 2555), (3383, 2563), (3385, 2567), (3386, 2569), (3387, 2571), (3535, 0)],
  [(3664, 2561), (3718, 2533), (3723, 2556), (3720, 2541), (3319, 2529), (3341, 2531), (3380, 2535), (3564, 0)],
  [(3724, 2536), (3398, 2555), (3401, 2561), (3402, 2563), (3403, 2565), (3405, 2569), (3650, 0)],
  [(2326, 797), (2403, 819), (2410, 821), (2413, 823), (2417, 825), (2421, 827), (2425, 829), (2429, 831), (2433, 833), (2436, 835), (2439, 837), (2442, 839), (2446, 841), (2450, 843), (2454, 847), (2455, 849), (2456, 861), (3582, 0)],
  [(3703, 2583), (2761, 1947), (2829, 1983), (2830, 1985), (2831, 1987), (2832, 1989), (2833, 1991), (2834, 1993), (2835, 1995), (2836, 1997), (2837, 2003), (2838, 2005), (2839, 2007), (3567, 0)],
  [(3625, 1871), (3632, 1853), (3633, 1867), (3634, 1869), (2796, 1951), (2811, 1953), (2827, 1955), (2842, 1957), (2857, 1959), (2872, 1961), (2887, 1963), (2901, 1965), (2914, 1967), (2927, 1969), (2941, 1971), (2954, 1973), (2962, 1975), (2970, 1977), (2978, 1979), (2990, 1981), (2998, 1983), (3010, 1985), (3019, 1987), (3027, 1989), (3035, 1991), (3044, 1993), (3052, 1995), (3059, 2003), (3574, 0)],
  [(3703, 2583), (2768, 1947), (2929, 1983), (2930, 1985), (2931, 1987), (2932, 1989), (2933, 1991), (2934, 1993), (2935, 1997), (2936, 2003), (2937, 2005), (2938, 2007), (3567, 0)],
  [(3625, 1871), (3632, 1853), (3633, 1867), (3634, 1869), (2923, 1969), (2950, 1973), (2958, 1975), (2966, 1977), (2974, 1979), (2986, 1981), (3574, 0)],
  [(2775, 1947), (3000, 1987), (3001, 1989), (3002, 1991), (3003, 1993), (3004, 1997), (3006, 2005), (3007, 2007), (3008, 2009), (3010, 2013), (3011, 2015), (3558, 0)],
  [(3625, 1871), (3632, 1853), (3633, 1867), (3634, 1869), (3703, 2583), (3689, 2015), (3728, 2013), (3727, 1957), (3688, 2007), (3687, 2008), (2794, 1951), (2809, 1953), (2825, 1955), (2855, 1959), (2870, 1961), (2885, 1963), (2899, 1965), (2912, 1967), (2925, 1969), (2939, 1971), (2952, 1973), (2960, 1975), (2968, 1977), (2976, 1979), (2988, 1981), (2996, 1983), (3017, 1987), (3025, 1989), (3033, 1991), (3042, 1993), (3574, 0)],
  [(3625, 1871), (3632, 1853), (3633, 1867), (3634, 1869), (3689, 2015), (3729, 1971), (3731, 1985), (3700, 1969), (3732, 2004), (2950, 1973), (2958, 1975), (2966, 1977), (2974, 1979), (2986, 1981), (2994, 1983), (3015, 1987), (3023, 1989), (3031, 1991), (3040, 1993), (3574, 0)],
  [(3689, 2015), (3728, 2013), (3729, 1971), (3733, 2002), (3700, 1969), (2949, 1973), (2957, 1975), (2965, 1977), (2973, 1979), (2985, 1981), (2993, 1983), (3005, 1985), (3014, 1987), (3022, 1989), (3030, 1991), (3039, 1993), (3054, 1997), (3578, 0)],
  [(2780, 1947), (3046, 1997), (3047, 2003), (3049, 2007), (3050, 2009), (3571, 0)],
  [(3625, 1871), (3633, 1867), (3634, 1869), (3689, 2015), (3728, 2013), (3700, 1969), (3571, 1946), (3735, 1995), (2768, 1971), (2769, 1973), (2770, 1975), (2771, 1977), (2772, 1979), (2773, 1981), (2774, 1983), (2775, 1985), (2776, 1987), (2777, 1989), (2778, 1991), (2779, 1993), (3557, 0)],
  [(3625, 1871), (3633, 1867), (3634, 1869), (3689, 2015), (3728, 2013), (3736, 2008), (3700, 1969), (3735, 1995), (2939, 1971), (2952, 1973), (2960, 1975), (2968, 1977), (2976, 1979), (2988, 1981), (2996, 1983), (3008, 1985), (3017, 1987), (3025, 1989), (3033, 1991), (3042, 1993), (3557, 0)],
  [(3715, 1825), (3726, 845), (2935, 1971), (2948, 1973), (2956, 1975), (2964, 1977), (2972, 1979), (2984, 1981), (2992, 1983), (3004, 1985), (3013, 1987), (3021, 1989), (3029, 1991), (3038, 1993), (3701, 0)],
  [(3625, 1871), (3632, 1853), (3633, 1867), (3634, 1869), (2923, 1969), (2937, 1971), (2950, 1973), (2958, 1975), (2966, 1977), (2974, 1979), (2986, 1981), (2994, 1983), (3006, 1985), (3015, 1987), (3023, 1989), (3031, 1991), (3040, 1993), (3048, 1995), (3055, 2003), (3574, 0)],
  [(3625, 1871), (3633, 1867), (3634, 1869), (3689, 2015), (3739, 2005), (3738, 1997), (3700, 1969), (3737, 2010), (2940, 1971), (2953, 1973), (2961, 1975), (2969, 1977), (2977, 1979), (2989, 1981), (2997, 1983), (3026, 1989), (3034, 1991), (3557, 0)],
  [(3625, 1871), (3632, 1853), (3633, 1867), (3634, 1869), (3689, 2015), (3739, 2005), (3740, 2068), (3700, 1969), (3145, 2081), (3732, 2010), (2940, 1971), (2953, 1973), (2961, 1975), (2969, 1977), (2977, 1979), (2989, 1981), (2997, 1983), (3026, 1989), (3034, 1991), (3574, 0)],
  [(3715, 1825), (3726, 845), (2936, 1971), (2949, 1973), (2957, 1975), (2965, 1977), (2973, 1979), (2985, 1981), (2993, 1983), (3022, 1989), (3030, 1991), (3058, 2011), (3701, 2068), (3734, 2080), (3145, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(3625, 1871), (3632, 1853), (3633, 1867), (3634, 1869), (3689, 2015), (3742, 2003), (3700, 1969), (3741, 2006), (2938, 1971), (2951, 1973), (2959, 1975), (2967, 1977), (2975, 1979), (2987, 1981), (2995, 1983), (3024, 1989), (3032, 1991), (3574, 0)],
  [(3061, 2017), (3065, 2023), (3066, 2025), (3067, 2027), (3068, 2035), (3069, 2047), (3070, 2049), (3071, 2051), (3072, 2053), (3073, 2055), (3074, 2057), (3075, 2059), (3076, 2063), (3077, 2065), (3078, 2067), (3079, 2069), (3080, 2077), (3081, 2079), (3082, 2081), (3083, 2083), (3084, 2085), (3085, 2087), (3594, 0)],
  [(3625, 1871), (3632, 1853), (3633, 1867), (3634, 1869), (2925, 1969), (2939, 1971), (2952, 1973), (2960, 1975), (2968, 1977), (2976, 1979), (2988, 1981), (2996, 1983), (3025, 1989), (3033, 1991), (3574, 0)],
  [(2769, 1947), (2943, 1987), (2944, 1989), (2945, 1991), (2946, 1993), (2947, 1995), (2948, 1997), (2951, 2007), (3558, 0)],
  [(2770, 1947), (2956, 1997), (3571, 0)],
  [(3625, 1871), (3632, 1853), (3633, 1867), (3634, 1869), (2767, 1969), (2771, 1977), (2772, 1979), (2773, 1981), (3574, 0)],
  [(3625, 1871), (3632, 1853), (3633, 1867), (3634, 1869), (3689, 2015), (3728, 2013), (3730, 2005), (3745, 2009), (3700, 1969), (3746, 1973), (3747, 1975), (3748, 1947), (3558, 1996), (2964, 1977), (2972, 1979), (2984, 1981), (3574, 0)],
  [(3625, 1871), (3632, 1853), (3633, 1867), (3634, 1869), (3689, 2015), (3728, 2013), (3730, 2005), (3745, 2009), (3749, 2006), (3700, 1969), (3746, 1973), (2959, 1975), (2967, 1977), (2975, 1979), (2987, 1981), (3574, 0)],
  [(2768, 1947), (2931, 1987), (2932, 1989), (2933, 1991), (2934, 1993), (2935, 1997), (2938, 2007), (3558, 0)],
  [(3625, 1871), (3632, 1853), (3633, 1867), (3634, 1869), (2921, 1969), (2964, 1977), (2972, 1979), (2984, 1981), (2992, 1983), (3021, 1989), (3029, 1991), (3574, 0)],
  [(3689, 2015), (3728, 2013), (3739, 2005), (3745, 2009), (3751, 1971), (3750, 1982), (2995, 2007), (3675, 0)],
  [(2778, 1947), (3032, 2007), (3680, 0)],
  [(3689, 2015), (3728, 2013), (3739, 2005), (3745, 2009), (3754, 1991), (3753, 1988), (2777, 1947), (3024, 2007), (3570, 0)],
  [(3689, 2015), (3728, 2013), (3739, 2005), (3745, 2009), (3755, 1996), (3746, 1973), (3751, 1971), (2956, 1975), (3752, 0)],
  [(2327, 797), (2409, 819), (2412, 821), (2416, 823), (2420, 825), (2424, 827), (2428, 829), (2432, 831), (2435, 833), (2438, 835), (2441, 837), (2445, 839), (2449, 841), (2453, 843), (2457, 847), (2458, 849), (2459, 861), (3582, 0)],
  [(3063, 2017), (3087, 2023), (3090, 2025), (3092, 2027), (3098, 2035), (3121, 2047), (3123, 2049), (3125, 2051), (3127, 2053), (3129, 2055), (3131, 2057), (3133, 2059), (3136, 2063), (3138, 2065), (3140, 2067), (3142, 2069), (3148, 2077), (3149, 2079), (3150, 2081), (3151, 2083), (3152, 2085), (3153, 2087), (3594, 0)],
  [(3718, 2533), (3725, 2552), (3317, 2529), (3378, 2535), (3397, 2537), (3432, 2541), (3564, 0)],
  [(3293, 2527), (3316, 2529), (3338, 2531), (3358, 2533), (3377, 2535), (3396, 2537), (3414, 2539), (3431, 2541), (3448, 2543), (3467, 2545), (3486, 2547), (3508, 2563), (3509, 2565), (3510, 2567), (3511, 2569), (3512, 2571), (3513, 2573), (3565, 0)],
  [(3703, 2583), (3165, 2091), (3197, 2141), (3198, 2151), (3612, 0)],
  [(252, 89), (253, 91), (254, 93), (255, 95), (256, 97), (260, 105), (261, 107), (263, 111), (264, 113), (265, 115), (266, 117), (267, 119), (269, 123), (270, 127), (271, 129), (273, 133), (3696, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(3652, 141), (3654, 135), (3656, 139), (3657, 131), (3708, 143), (265, 73), (295, 79), (324, 81), (3562, 0)],
  [(3763, 115), (311, 89), (312, 91), (313, 93), (314, 95), (315, 97), (319, 105), (320, 107), (322, 111), (323, 113), (325, 117), (326, 119), (328, 123), (329, 127), (330, 129), (332, 133), (3696, 0)],
  [(3651, 121), (3652, 141), (3654, 135), (3655, 109), (3656, 139), (3657, 131), (3708, 143), (3763, 115), (3254, 2161), (3262, 2167), (3264, 2169), (3266, 2171), (3268, 2173), (3270, 2175), (3273, 2187), (3275, 2189), (3276, 2191), (3277, 2225), (3278, 2227), (3279, 2229), (3280, 2231), (3762, 73), (3764, 81), (3562, 78), (282, 89), (283, 91), (284, 93), (285, 95), (286, 97), (290, 105), (291, 107), (293, 111), (294, 113), (296, 117), (297, 119), (299, 123), (300, 127), (301, 129), (303, 133), (3619, 0)],
  [(3703, 2583), (3765, 2213), (3291, 2527), (3314, 2529), (3336, 2531), (3446, 2543), (3494, 2573), (3583, 0)],
  [(3703, 2583), (3765, 2213), (3766, 2547), (3583, 2542), (3354, 2533), (3373, 2535), (3622, 0)],
  [(3283, 2527), (3331, 2537), (3332, 2539), (3334, 2543), (3335, 2545), (3336, 2547), (3337, 2549), (3338, 2551), (3339, 2553), (3341, 2557), (3342, 2559), (3349, 2573), (3723, 0)],
  [(3768, 2531), (3759, 2538), (3352, 2533), (3371, 2535), (3415, 2553), (3416, 2555), (3417, 2557), (3419, 2561), (3420, 2563), (3421, 2565), (3422, 2567), (3423, 2569), (3424, 2571), (3536, 0)],
  [(3768, 2531), (3377, 2535), (3396, 2537), (3414, 2539), (3431, 2541), (3508, 2563), (3509, 2565), (3510, 2567), (3511, 2569), (3512, 2571), (3565, 0)],
  [(3768, 2531), (3770, 2551), (3769, 2558), (3381, 2535), (3400, 2537), (3418, 2539), (3435, 2541), (3564, 0)],
  [(3771, 2532), (3352, 2539), (3358, 2551), (3718, 0)],
  [(3768, 2531), (3772, 2548), (3357, 2533), (3376, 2535), (3395, 2537), (3413, 2539), (3430, 2541), (3500, 2563), (3501, 2565), (3502, 2567), (3503, 2569), (3504, 2571), (3565, 0)],
  [(3768, 2531), (3258, 2161), (3263, 2167), (3265, 2169), (3267, 2171), (3269, 2173), (3271, 2175), (3272, 2183), (3274, 2187), (3767, 0)],
  [(41, 9), (69, 11), (85, 15), (98, 17), (108, 19), (125, 23), (137, 25), (155, 29), (180, 35), (201, 41), (234, 51), (3547, 0)],
  [(3651, 121), (3653, 87), (3655, 109), (3698, 103), (3699, 101), (3775, 67), (3658, 78), (279, 83), (280, 85), (287, 99), (3585, 62), (39, 9), (67, 11), (83, 15), (96, 17), (106, 19), (123, 23), (135, 25), (153, 29), (178, 35), (199, 41), (232, 51), (3547, 0)],
  [(3776, 44), (31, 9), (59, 11), (78, 15), (89, 17), (101, 19), (118, 23), (129, 25), (147, 29), (173, 35), (210, 53), (3539, 0)],
  [(32, 9), (60, 11), (217, 53), (219, 63), (3553, 0)],
  [(12, 5), (40, 9), (68, 11), (84, 15), (97, 17), (107, 19), (114, 21), (124, 23), (136, 25), (154, 29), (179, 35), (200, 41), (207, 43), (214, 45), (220, 47), (226, 49), (233, 51), (3547, 0)],
  [(37, 9), (81, 15), (94, 17), (104, 19), (121, 23), (133, 25), (151, 29), (176, 35), (197, 41), (211, 45), (230, 51), (3547, 0)],
  [(3779, 65), (3780, 59), (3777, 70), (43, 9), (87, 15), (100, 17), (110, 19), (127, 23), (139, 25), (157, 29), (182, 35), (203, 41), (216, 45), (236, 51), (3547, 0)],
  [(0, 9), (2, 15), (3, 17), (4, 19), (5, 23), (6, 25), (7, 29), (8, 35), (9, 53), (14, 71), (3539, 0)]
]

def hintsAtPart8 : Array (List (ℕ × ℕ)) := #[
  [(3782, 5), (3781, 48), (33, 9), (79, 15), (90, 17), (102, 19), (119, 23), (130, 25), (148, 29), (174, 35), (223, 53), (228, 71), (3539, 0)],
  [(45, 15), (46, 17), (47, 19), (49, 23), (50, 25), (52, 29), (55, 35), (62, 53), (71, 71), (3538, 0)],
  [(994, 301), (995, 347), (996, 349), (998, 353), (999, 355), (1000, 357), (1001, 359), (3568, 0)],
  [(1307, 383), (1327, 385), (1364, 389), (3580, 0)],
  [(717, 227), (870, 277), (3555, 0)],
  [(715, 227), (845, 277), (3555, 0)],
  [(712, 227), (815, 277), (3555, 0)],
  [(1412, 433), (1437, 439), (1438, 443), (1439, 459), (1440, 461), (1441, 465), (3587, 0)],
  [(1473, 453), (1476, 459), (1477, 461), (1479, 465), (3525, 0)],
  [(1418, 459), (1419, 461), (1421, 465), (3525, 0)],
  [(1438, 435), (1471, 449), (1475, 457), (3791, 0)],
  [(3791, 443), (3792, 433), (3599, 438), (1453, 459), (1454, 461), (1456, 465), (3525, 0)],
  [(3793, 443), (3790, 435), (3794, 452), (1415, 433), (1450, 439), (1527, 459), (1528, 461), (1529, 465), (3587, 0)],
  [(3715, 1825), (1655, 509), (1714, 523), (1725, 525), (1740, 527), (1758, 529), (1819, 559), (1820, 561), (3598, 0)],
  [(3540, 1880), (3793, 443), (2565, 1885), (2568, 1891), (2574, 1903), (2592, 1941), (2593, 1943), (3555, 226), (708, 231), (709, 233), (711, 237), (728, 271), (730, 275), (3577, 300), (1027, 307), (1033, 319), (1051, 357), (1052, 359), (3589, 374), (1249, 377), (1251, 381), (3795, 448), (1413, 433), (1448, 439), (1495, 453), (1499, 461), (1501, 465), (1516, 495), (1517, 497), (3595, 0)],
  [(1446, 435), (1518, 449), (3794, 0)],
  [(3793, 443), (3794, 434), (1412, 433), (1437, 439), (3599, 0)],
  [(996, 291), (1047, 301), (1061, 303), (1086, 307), (1134, 319), (1201, 341), (1206, 343), (1213, 345), (3569, 0)],
  [(3540, 1880), (2565, 1885), (2568, 1891), (2574, 1903), (2592, 1941), (2593, 1943), (3555, 226), (708, 231), (709, 233), (711, 237), (728, 271), (730, 275), (3800, 349), (3577, 300), (3797, 384), (1027, 307), (1253, 375), (3589, 0)],
  [(1049, 301), (1088, 307), (1136, 319), (1203, 341), (3569, 0)]
]

def hintsAtPart9 : Array (List (ℕ × ℕ)) := #[
  [(3540, 1880), (2565, 1885), (2568, 1891), (2574, 1903), (2592, 1941), (2593, 1943), (3555, 226), (708, 231), (709, 233), (711, 237), (728, 271), (3785, 291), (3802, 353), (3801, 354), (1050, 301), (1089, 307), (1137, 319), (3576, 0)],
  [(1040, 301), (1175, 349), (1177, 353), (1178, 355), (3577, 0)],
  [(999, 291), (1064, 303), (1089, 307), (1137, 319), (1142, 321), (1147, 323), (1152, 325), (1157, 327), (1164, 329), (1171, 331), (1185, 335), (1192, 337), (1199, 339), (1204, 341), (1209, 343), (1216, 345), (3569, 0)],
  [(1139, 321), (1144, 323), (1149, 325), (1154, 327), (1161, 329), (1168, 331), (1182, 335), (1189, 337), (1196, 339), (3800, 0)],
  [(1043, 301), (1199, 355), (3577, 0)],
  [(3577, 354), (3804, 333), (3805, 0)],
  [(3540, 1880), (2565, 1885), (2568, 1891), (2574, 1903), (2592, 1941), (2593, 1943), (3555, 226), (708, 231), (709, 233), (711, 237), (728, 271), (3804, 333), (3806, 349), (3807, 339), (3808, 300), (1034, 321), (1035, 323), (1036, 325), (1037, 327), (1038, 329), (1039, 331), (1041, 335), (1042, 337), (3803, 0)],
  [(3540, 1880), (3809, 352), (2565, 1885), (2568, 1891), (2574, 1903), (1049, 301), (1088, 307), (1136, 319), (1141, 321), (1146, 323), (1151, 325), (1156, 327), (1163, 329), (1170, 331), (1177, 333), (1191, 337), (1198, 339), (3576, 0)],
  [(997, 291), (1048, 301), (1087, 307), (1135, 319), (1140, 321), (1145, 323), (1150, 325), (1155, 327), (1162, 329), (1169, 331), (1176, 333), (1183, 335), (1190, 337), (1197, 339), (1202, 341), (3569, 0)],
  [(3805, 355), (3542, 1880), (2565, 1885), (2568, 1891), (2574, 1903), (2592, 1941), (2593, 1943), (3555, 226), (708, 231), (709, 233), (711, 237), (728, 271), (3577, 348), (3806, 0)],
  [(2590, 1881), (2616, 1885), (2647, 1891), (2667, 1903), (3533, 0)],
  [(2589, 1881), (2646, 1891), (2666, 1903), (3533, 0)],
  [(3813, 1937), (3533, 1880), (3555, 226), (3814, 1935), (2588, 1933), (2591, 1939), (713, 241), (3812, 0)],
  [(2574, 1881), (2665, 1927), (2668, 1939), (3542, 0)],
  [(3813, 1937), (3814, 1935), (3542, 1938), (3816, 1903), (2648, 1891), (3533, 0)],
  [(3813, 1937), (3814, 1935), (3817, 1880), (3816, 1903), (2568, 1891), (2588, 1933), (2591, 1939), (3555, 226), (708, 231), (713, 241), (728, 271), (730, 275), (3810, 382), (1252, 375), (3589, 306), (1027, 301), (1088, 353), (3812, 0)],
  [(3813, 1937), (3814, 1935), (3817, 1880), (3818, 314), (3816, 1903), (2568, 1891), (2588, 1933), (2591, 1939), (2592, 1941), (2593, 1943), (1031, 301), (1118, 335), (1119, 337), (1120, 339), (1122, 349), (1124, 353), (1125, 355), (1126, 357), (1127, 359), (3555, 226), (708, 231), (709, 233), (711, 237), (713, 241), (3575, 0)],
  [(1123, 315), (3811, 0)],
  [(3811, 351), (3542, 1880), (3816, 1903), (2568, 1891), (2572, 1899), (2575, 1905), (2576, 1907), (2588, 1933), (3555, 226), (3789, 239), (708, 231), (709, 233), (711, 237), (713, 241), (728, 271), (730, 275), (3804, 333), (3798, 499), (3799, 448), (1514, 491), (1515, 493), (3818, 0)],
  [(3816, 1903), (3821, 1938), (2591, 1881), (2648, 1891), (2661, 1899), (2671, 1905), (2679, 1907), (3533, 0)]
]

def hintsAtPart10 : Array (List (ℕ × ℕ)) := #[
  [(2565, 1881), (2617, 1939), (3542, 0)],
  [(3542, 1880), (3816, 1903), (3823, 1885), (2568, 1891), (2572, 1899), (2575, 1905), (2576, 1907), (2588, 1933), (2592, 1941), (2593, 1943), (3555, 226), (3789, 239), (708, 231), (709, 233), (711, 237), (713, 241), (3575, 0)],
  [(3816, 1903), (3823, 1885), (3820, 351), (3822, 314), (1031, 301), (1117, 333), (1118, 335), (1119, 337), (1120, 339), (1122, 349), (1124, 353), (1125, 355), (1126, 357), (1127, 359), (3824, 1938), (2591, 1881), (2648, 1891), (2661, 1899), (2671, 1905), (2679, 1907), (3533, 0)],
  [(2590, 1881), (2616, 1885), (2647, 1891), (2660, 1899), (2667, 1903), (2670, 1905), (2678, 1907), (3533, 0)],
  [(3826, 1937), (3825, 1934), (2589, 1881), (2615, 1885), (2646, 1891), (2659, 1899), (2666, 1903), (2669, 1905), (2677, 1907), (3533, 0)],
  [(2578, 1881), (2697, 1935), (2698, 1937), (2699, 1939), (3542, 0)],
  [(2583, 1881), (2612, 1885), (2684, 1909), (2693, 1911), (2736, 1933), (2737, 1935), (2738, 1937), (2739, 1939), (3543, 0)],
  [(2553, 1879), (2581, 1881), (2599, 1883), (2610, 1885), (2682, 1909), (2691, 1911), (2701, 1913), (2721, 1921), (2722, 1923), (2723, 1931), (2724, 1933), (2725, 1935), (2726, 1937), (2727, 1939), (3544, 0)],
  [(3830, 1917), (3543, 1932), (2731, 1919), (2743, 1923), (2748, 1927), (3542, 0)],
  [(3831, 1914), (2714, 1923), (2717, 1933), (3544, 0)],
  [(3830, 1917), (2537, 1879), (2608, 1913), (2609, 1915), (2611, 1919), (2612, 1921), (2613, 1923), (2614, 1927), (2615, 1935), (2616, 1937), (3823, 0)],
  [(3830, 1917), (3833, 1885), (3820, 351), (3827, 452), (1531, 491), (1532, 493), (1535, 499), (3819, 0)],
  [(3830, 1917), (3833, 1885), (1031, 301), (1115, 329), (1116, 331), (1118, 335), (1119, 337), (1120, 339), (1122, 349), (1124, 353), (1125, 355), (1126, 357), (1127, 359), (3568, 0)],
  [(998, 291), (1141, 321), (1146, 323), (1151, 325), (1156, 327), (1163, 329), (1170, 331), (1184, 335), (1191, 337), (1198, 339), (3802, 0)],
  [(1730, 535), (1731, 537), (1732, 539), (1733, 541), (1734, 543), (1735, 545), (1736, 547), (1737, 549), (1738, 551), (1739, 553), (1740, 555), (1742, 565), (1743, 567), (1744, 569), (1745, 571), (3600, 0)],
  [(3600, 570), (3837, 527), (1657, 509), (1727, 525), (1763, 529), (1781, 531), (1785, 533), (1825, 559), (1828, 561), (3526, 0)],
  [(1749, 529), (1767, 531), (3834, 0)],
  [(1748, 535), (1750, 539), (1751, 541), (1752, 543), (1753, 545), (1754, 547), (1755, 549), (1756, 551), (1757, 553), (1758, 555), (1760, 565), (1761, 567), (1762, 569), (3838, 0)],
  [(3830, 1917), (3833, 1885), (3793, 443), (3813, 1937), (3814, 1935), (3817, 1880), (3837, 527), (2591, 1939), (3839, 537), (3840, 529), (3821, 530), (1766, 535), (1768, 539), (1769, 541), (1770, 543), (1771, 545), (1772, 547), (1773, 549), (1774, 551), (1775, 553), (1776, 555), (1778, 565), (1779, 567), (1780, 569), (3838, 0)],
  [(1659, 509), (1724, 523), (1729, 525), (1747, 527), (1765, 529), (1783, 531), (1787, 533), (1790, 535), (1793, 537), (1796, 539), (1799, 541), (1802, 543), (1805, 545), (1808, 547), (1811, 549), (1814, 551), (1817, 553), (1822, 555), (1827, 559), (1830, 561), (3604, 0)]
]

def hintsAtPart11 : Array (List (ℕ × ℕ)) := #[
  [(3830, 1917), (3833, 1885), (3828, 1911), (3813, 1937), (3814, 1935), (3817, 1880), (3816, 1903), (2568, 1891), (2593, 1943), (3555, 226), (3815, 300), (708, 231), (1027, 307), (1052, 359), (3590, 0)],
  [(3830, 1917), (2576, 1881), (2673, 1915), (2674, 1919), (2675, 1923), (2676, 1933), (2677, 1935), (2679, 1939), (3540, 0)],
  [(3830, 1917), (3833, 1885), (3828, 1911), (3826, 1937), (3542, 1938), (3844, 1907), (2671, 1905), (3817, 0)],
  [(3830, 1917), (3833, 1885), (3845, 1880), (3811, 351), (3836, 353), (3828, 1911), (2568, 1891), (2574, 1903), (2575, 1905), (2576, 1907), (2588, 1933), (2590, 1937), (2591, 1939), (2592, 1941), (2593, 1943), (3555, 226), (3815, 300), (3843, 374), (711, 237), (713, 241), (1047, 349), (1050, 355), (1051, 357), (1052, 359), (1251, 381), (1252, 383), (1253, 385), (1254, 387), (1255, 389), (3591, 0)],
  [(3830, 1917), (3833, 1885), (3811, 351), (3836, 353), (3845, 1880), (3846, 416), (3828, 1911), (2568, 1891), (2574, 1903), (2575, 1905), (2576, 1907), (2588, 1933), (2590, 1937), (2591, 1939), (2592, 1941), (2593, 1943), (1269, 375), (1317, 383), (1337, 385), (1357, 387), (1374, 389), (3555, 226), (3815, 300), (708, 231), (713, 241), (1027, 307), (1034, 321), (1035, 323), (1036, 325), (1037, 327), (1038, 329), (1039, 331), (1041, 335), (1042, 337), (1043, 339), (1047, 349), (1050, 355), (1051, 357), (1052, 359), (3580, 0)],
  [(3830, 1917), (2577, 1881), (2687, 1935), (2688, 1937), (2689, 1939), (3542, 0)],
  [(3830, 1917), (3848, 1909), (3542, 1938), (3845, 1888), (2635, 0)],
  [(3830, 1917), (3833, 1885), (3848, 1909), (3811, 351), (3849, 1880), (3828, 1911), (2567, 1889), (2568, 1891), (2574, 1903), (2575, 1905), (2576, 1907), (2588, 1933), (2591, 1939), (3555, 226), (3788, 245), (3789, 239), (708, 231), (711, 237), (713, 241), (714, 243), (729, 273), (3804, 333), (3847, 0)],
  [(3830, 1917), (3833, 1885), (3848, 1909), (3849, 1880), (3850, 304), (3828, 1911), (2567, 1889), (2568, 1891), (2574, 1903), (2575, 1905), (2576, 1907), (2591, 1939), (1026, 301), (1066, 333), (1067, 335), (1068, 337), (1069, 339), (1073, 349), (1074, 351), (1075, 353), (1076, 355), (1077, 357), (1078, 359), (3555, 226), (3788, 245), (714, 243), (3824, 0)],
  [(3830, 1917), (3833, 1885), (2554, 1879), (2582, 1881), (2600, 1883), (2683, 1909), (2692, 1911), (2702, 1913), (2712, 1915), (2728, 1921), (2729, 1923), (2730, 1931), (2731, 1933), (2732, 1935), (2733, 1937), (2734, 1939), (3541, 0)],
  [(1445, 435), (1517, 449), (1524, 451), (1534, 453), (1542, 455), (1550, 457), (1557, 459), (1563, 461), (1569, 463), (1575, 465), (1581, 467), (1587, 469), (1593, 471), (1599, 473), (1605, 475), (1611, 477), (1617, 479), (1623, 481), (1629, 483), (1635, 485), (1639, 487), (1644, 489), (1648, 491), (1651, 493), (3586, 0)],
  [(1444, 435), (1516, 449), (1523, 451), (1533, 453), (1541, 455), (1549, 457), (1556, 459), (1562, 461), (1568, 463), (1574, 465), (1580, 467), (1586, 469), (1592, 471), (1598, 473), (1604, 475), (1610, 477), (1616, 479), (1622, 481), (1628, 483), (1634, 485), (1638, 487), (1643, 489), (1647, 491), (1650, 493), (3586, 0)],
  [(3852, 1919), (3853, 497), (3854, 495), (1555, 493), (1558, 499), (3851, 0)],
  [(1446, 435), (1525, 451), (1564, 461), (1570, 463), (1576, 465), (1582, 467), (1588, 469), (1594, 471), (1600, 473), (1606, 475), (1612, 477), (1618, 479), (1624, 481), (1630, 483), (1636, 485), (3525, 0)],
  [(3852, 1919), (3853, 497), (3854, 495), (3855, 459), (3856, 499), (3851, 492), (1443, 435), (1522, 451), (1561, 461), (1567, 463), (1573, 465), (1579, 467), (1585, 469), (1591, 471), (1597, 473), (1603, 475), (1609, 477), (1615, 479), (1621, 481), (1627, 483), (1633, 485), (3525, 0)],
  [(1437, 435), (1449, 451), (1453, 459), (1454, 461), (1455, 463), (1456, 465), (1457, 467), (1458, 469), (1459, 471), (1460, 473), (1461, 475), (1462, 477), (1463, 479), (1464, 481), (1465, 483), (1466, 485), (3525, 0)],
  [(1431, 433), (1466, 439), (1489, 443), (3857, 0)],
  [(1412, 435), (1414, 451), (1418, 459), (1419, 461), (1420, 463), (1421, 465), (1422, 467), (1423, 469), (1424, 471), (1425, 473), (1426, 475), (1427, 477), (1428, 479), (1429, 481), (1430, 483), (3525, 0)],
  [(3858, 439), (3859, 485), (3860, 433), (3857, 442), (1438, 435), (1472, 451), (1476, 459), (1477, 461), (1478, 463), (1479, 465), (1480, 467), (1481, 469), (1482, 471), (1483, 473), (1484, 475), (1485, 477), (1486, 479), (1487, 481), (1488, 483), (3525, 0)],
  [(3852, 1919), (3853, 497), (3854, 495), (3861, 452), (1415, 433), (1450, 439), (1473, 443), (1532, 493), (1535, 499), (3851, 0)]
]

def hintsAtPart12 : Array (List (ℕ × ℕ)) := #[
  [(3862, 490), (1442, 435), (1521, 451), (1531, 453), (1554, 459), (1560, 461), (1566, 463), (1572, 465), (1578, 467), (1584, 469), (1590, 471), (1596, 473), (1602, 475), (1608, 477), (1614, 479), (1620, 481), (1626, 483), (1632, 485), (3525, 0)],
  [(3852, 1919), (3853, 497), (3854, 495), (1416, 433), (1451, 439), (1474, 443), (1539, 491), (1540, 493), (1543, 499), (3851, 0)],
  [(3852, 1919), (3853, 497), (3854, 495), (1491, 443), (1642, 493), (1645, 499), (3851, 0)],
  [(3852, 1919), (3853, 497), (3854, 495), (3864, 455), (3865, 489), (3862, 456), (1475, 443), (1548, 493), (1551, 499), (3851, 0)],
  [(1437, 435), (1448, 449), (1449, 451), (1450, 453), (1451, 455), (1452, 457), (1453, 459), (1454, 461), (1455, 463), (1456, 465), (1457, 467), (1458, 469), (1459, 471), (1460, 473), (1461, 475), (1462, 477), (1463, 479), (1464, 481), (1465, 483), (1466, 485), (1467, 487), (1468, 489), (1469, 491), (1470, 493), (3586, 0)],
  [(3852, 1919), (1117, 333), (1123, 351), (3835, 0)],
  [(3852, 1919), (3836, 353), (3848, 1909), (3843, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3828, 1911), (3848, 1909), (3849, 1880), (3816, 1903), (3844, 1907), (2567, 1889), (2568, 1891), (2575, 1905), (2588, 1933), (2591, 1939), (2592, 1941), (2593, 1943), (3555, 226), (3788, 245), (3789, 239), (708, 231), (709, 233), (711, 237), (713, 241), (714, 243), (728, 271), (729, 273), (3804, 333), (3868, 315), (3869, 304), (1026, 301), (1073, 349), (1075, 353), (1076, 355), (3577, 0)],
  [(3833, 1885), (1025, 301), (1053, 305), (1054, 309), (1055, 311), (1056, 313), (1057, 315), (1058, 317), (1061, 349), (1062, 351), (1063, 353), (3808, 0)],
  [(1225, 365), (1274, 375), (1283, 377), (1294, 379), (1302, 381), (1322, 383), (1342, 385), (1361, 387), (1378, 389), (1407, 415), (1409, 417), (3588, 0)],
  [(1224, 365), (1282, 377), (1301, 381), (1321, 383), (1341, 385), (1360, 387), (1377, 389), (1406, 415), (3588, 0)],
  [(1226, 365), (1275, 375), (1284, 377), (1295, 379), (1303, 381), (1323, 383), (1343, 385), (1362, 387), (1379, 389), (1408, 415), (1410, 417), (3588, 0)],
  [(1222, 365), (1280, 377), (1299, 381), (1319, 383), (1339, 385), (1358, 387), (1375, 389), (1404, 415), (3588, 0)],
  [(702, 221), (732, 227), (776, 231), (786, 233), (806, 237), (816, 239), (826, 241), (836, 243), (846, 245), (954, 269), (958, 271), (964, 273), (3550, 0)],
  [(703, 221), (733, 227), (777, 231), (787, 233), (807, 237), (817, 239), (827, 241), (837, 243), (847, 245), (955, 269), (959, 271), (965, 273), (3550, 0)],
  [(3833, 1885), (2584, 1881), (2694, 1911), (2746, 1939), (3832, 0)],
  [(3852, 1919), (2549, 1879), (2680, 1913), (2681, 1915), (2684, 1921), (2685, 1923), (2686, 1927), (3848, 0)],
  [(3833, 1885), (3879, 1909), (2586, 1881), (2696, 1911), (2706, 1913), (2754, 1939), (3832, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (3542, 1914), (3832, 1910), (2690, 0)],
  [(3852, 1919), (3879, 1909), (3880, 1929), (3881, 1938), (2622, 1887), (2635, 1889), (2652, 1893), (2655, 1895), (2658, 1897), (2661, 1899), (2664, 1901), (2720, 1915), (3845, 0)]
]

def hintsAtPart13 : Array (List (ℕ × ℕ)) := #[
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (3549, 276), (3787, 249), (3788, 245), (3789, 239), (701, 221), (785, 233), (795, 235), (805, 237), (825, 241), (835, 243), (855, 247), (880, 251), (890, 253), (957, 271), (963, 273), (3527, 0)],
  [(706, 221), (790, 233), (800, 235), (810, 237), (820, 239), (830, 241), (840, 243), (850, 245), (860, 247), (875, 249), (885, 251), (895, 253), (962, 271), (968, 273), (3550, 0)],
  [(3884, 287), (3883, 284), (705, 221), (789, 233), (799, 235), (809, 237), (819, 239), (829, 241), (839, 243), (849, 245), (859, 247), (874, 249), (884, 251), (894, 253), (961, 271), (967, 273), (3550, 0)],
  [(3885, 268), (700, 221), (784, 233), (794, 235), (804, 237), (814, 239), (824, 241), (834, 243), (844, 245), (854, 247), (868, 249), (879, 251), (889, 253), (952, 271), (953, 273), (3556, 0)],
  [(796, 235), (856, 247), (871, 249), (881, 251), (891, 253), (3876, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (2568, 1881), (2595, 1883), (2619, 1887), (2623, 1889), (2636, 1893), (2637, 1895), (2638, 1897), (2639, 1899), (2640, 1901), (2641, 1905), (2642, 1907), (2643, 1911), (2644, 1915), (2645, 1929), (3817, 0)],
  [(704, 221), (788, 233), (808, 237), (818, 239), (828, 241), (838, 243), (848, 245), (956, 269), (960, 271), (966, 273), (3550, 0)],
  [(3830, 1917), (3852, 1919), (3887, 279), (3888, 1891), (3882, 1880), (3828, 1911), (2567, 1889), (2574, 1903), (2575, 1905), (2576, 1907), (3886, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (3888, 1891), (3890, 1934), (3828, 1911), (2589, 1881), (2633, 1889), (2666, 1903), (2669, 1905), (2677, 1907), (3533, 0)],
  [(3830, 1917), (3852, 1919), (3879, 1909), (3891, 1936), (3828, 1911), (2634, 1889), (3826, 0)],
  [(3830, 1917), (3852, 1919), (3879, 1909), (2564, 1881), (2596, 1911), (2603, 1931), (2604, 1933), (2605, 1935), (2606, 1937), (2607, 1939), (3540, 0)],
  [(797, 235), (857, 247), (882, 251), (892, 253), (3877, 0)],
  [(3893, 1883), (3880, 1929), (3882, 1880), (2566, 1887), (2569, 1893), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (3890, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (2589, 1881), (2605, 1883), (2620, 1887), (2633, 1889), (2646, 1891), (2650, 1893), (2653, 1895), (2656, 1897), (2659, 1899), (2662, 1901), (2666, 1903), (2669, 1905), (2697, 1911), (2752, 1929), (3533, 0)],
  [(3830, 1917), (3852, 1919), (3879, 1909), (3893, 1883), (3894, 281), (3828, 1911), (3844, 1907), (3896, 1935), (3895, 282), (798, 235), (858, 247), (883, 251), (893, 253), (3889, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (3887, 279), (3893, 1883), (3888, 1891), (3894, 281), (3897, 230), (3828, 1911), (771, 269), (772, 271), (773, 273), (774, 275), (775, 277), (778, 283), (779, 285), (3844, 1907), (3896, 1935), (3816, 1903), (3882, 1880), (2566, 1887), (2567, 1889), (2569, 1893), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2575, 1905), (3548, 0)],
  [(2552, 1879), (2580, 1881), (2598, 1883), (2700, 1913), (2713, 1921), (2714, 1923), (2715, 1927), (2716, 1931), (2718, 1935), (2719, 1937), (3882, 0)],
  [(3899, 1915), (3897, 230), (3898, 286), (780, 0)],
  [(3899, 1915), (717, 227), (746, 229), (763, 231), (861, 255), (862, 257), (863, 259), (864, 261), (865, 263), (866, 265), (867, 267), (872, 281), (873, 283), (3893, 1883), (3892, 0)],
  [(1223, 365), (1281, 377), (1300, 381), (1320, 383), (1340, 385), (1359, 387), (1376, 389), (1405, 415), (3588, 0)]
]

def hintsAtPart14 : Array (List (ℕ × ℕ)) := #[
  [(3899, 1915), (3887, 279), (3874, 429), (3880, 1929), (3882, 1880), (3872, 427), (2566, 1887), (2567, 1889), (2569, 1893), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2574, 1903), (2575, 1905), (2576, 1907), (2588, 1933), (2591, 1939), (2592, 1941), (2593, 1943), (3901, 249), (3894, 281), (3900, 226), (708, 231), (709, 233), (710, 235), (711, 237), (712, 239), (713, 241), (714, 243), (715, 245), (716, 247), (718, 251), (719, 253), (727, 269), (728, 271), (729, 273), (731, 277), (734, 283), (735, 285), (736, 287), (3868, 315), (3871, 303), (3870, 350), (1074, 305), (3811, 0)],
  [(3833, 1885), (1032, 301), (1129, 349), (1130, 351), (1131, 353), (1132, 355), (3577, 0)],
  [(3833, 1885), (3904, 317), (3577, 354), (3804, 333), (1076, 305), (1096, 309), (1107, 311), (1114, 313), (3805, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3899, 1915), (1073, 305), (1093, 309), (1104, 311), (1111, 313), (1122, 315), (3806, 0)],
  [(3833, 1885), (3852, 1919), (3879, 1909), (3899, 1915), (3874, 429), (3887, 279), (3880, 1929), (3882, 1880), (3872, 427), (2566, 1887), (2567, 1889), (2569, 1893), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2574, 1903), (2575, 1905), (2576, 1907), (2588, 1933), (2591, 1939), (2592, 1941), (2593, 1943), (3901, 249), (3894, 281), (3900, 226), (708, 231), (709, 233), (710, 235), (711, 237), (712, 239), (713, 241), (714, 243), (715, 245), (716, 247), (718, 251), (719, 253), (727, 269), (728, 271), (729, 273), (731, 277), (734, 283), (735, 285), (736, 287), (3868, 315), (3804, 333), (3904, 317), (3906, 349), (3905, 300), (1026, 305), (1028, 309), (1029, 311), (1030, 313), (3843, 0)],
  [(3907, 352), (1095, 309), (1106, 311), (1113, 313), (1131, 317), (3903, 0)],
  [(3908, 350), (1062, 303), (1074, 305), (1094, 309), (1105, 311), (1112, 313), (1130, 317), (3820, 0)],
  [(3833, 1885), (1027, 301), (1065, 305), (1079, 309), (1080, 311), (1081, 313), (1082, 315), (1083, 317), (1084, 343), (1085, 347), (1086, 349), (1087, 351), (1088, 353), (3808, 0)],
  [(993, 291), (1002, 301), (1003, 303), (1004, 305), (1005, 307), (1006, 309), (1007, 311), (1008, 313), (1009, 315), (1010, 317), (1011, 319), (1012, 321), (1013, 323), (1014, 325), (1015, 327), (1016, 329), (1017, 331), (1018, 333), (1019, 335), (1020, 337), (1021, 339), (1022, 341), (1023, 343), (1024, 345), (3569, 0)],
  [(3833, 1885), (3911, 295), (3871, 303), (3811, 351), (3804, 333), (3805, 355), (3836, 353), (3577, 348), (996, 291), (1134, 319), (1139, 321), (1144, 323), (1149, 325), (1154, 327), (1161, 329), (1168, 331), (1182, 335), (1189, 337), (1196, 339), (1201, 341), (3569, 0)],
  [(3830, 1917), (3899, 1915), (2555, 1879), (2601, 1883), (2703, 1913), (2735, 1931), (3829, 0)],
  [(1293, 379), (1411, 429), (3873, 0)],
  [(1219, 365), (1229, 377), (1230, 379), (1231, 381), (1232, 383), (1233, 385), (1234, 387), (1235, 389), (1247, 415), (3588, 0)],
  [(3879, 1909), (3911, 295), (3913, 1921), (3875, 421), (3902, 423), (3914, 425), (3915, 369), (3878, 1923), (3909, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3887, 279), (3878, 1923), (3828, 1911), (3880, 1929), (3882, 1880), (3888, 1891), (3816, 1903), (3844, 1907), (2566, 1887), (2567, 1889), (2569, 1893), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2575, 1905), (2588, 1933), (2591, 1939), (2592, 1941), (2593, 1943), (3901, 249), (3900, 226), (708, 231), (709, 233), (710, 235), (711, 237), (712, 239), (713, 241), (714, 243), (715, 245), (716, 247), (718, 251), (719, 253), (727, 269), (728, 271), (729, 273), (735, 285), (736, 287), (3868, 315), (3871, 303), (3904, 317), (3910, 307), (3811, 351), (3912, 300), (3804, 333), (1034, 321), (1035, 323), (1036, 325), (1037, 327), (1038, 329), (1039, 331), (1041, 335), (1042, 337), (1043, 339), (1047, 349), (1049, 353), (1050, 355), (1051, 357), (1052, 359), (3580, 0)],
  [(3911, 295), (1026, 301), (1073, 349), (1074, 351), (1075, 353), (3905, 0)],
  [(998, 291), (1049, 301), (1063, 303), (1075, 305), (1088, 307), (1095, 309), (1106, 311), (1113, 313), (1124, 315), (1131, 317), (1136, 319), (1141, 321), (1146, 323), (1151, 325), (1156, 327), (1163, 329), (1170, 331), (1177, 333), (1184, 335), (1191, 337), (1198, 339), (1203, 341), (1208, 343), (1215, 345), (3569, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3919, 353), (3887, 279), (3878, 1923), (3828, 1911), (3880, 1929), (3882, 1880), (3816, 1903), (3844, 1907), (2566, 1887), (2567, 1889), (2569, 1893), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2575, 1905), (2588, 1933), (2591, 1939), (2592, 1941), (2593, 1943), (3901, 249), (3900, 226), (708, 231), (709, 233), (710, 235), (711, 237), (712, 239), (713, 241), (714, 243), (715, 245), (716, 247), (718, 251), (719, 253), (727, 269), (728, 271), (729, 273), (735, 285), (736, 287), (3804, 333), (3904, 317), (3905, 348), (3906, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3913, 1921), (707, 227), (737, 231), (738, 233), (739, 235), (740, 237), (741, 239), (742, 241), (743, 243), (744, 245), (745, 247), (746, 249), (747, 251), (748, 253), (753, 269), (754, 271), (755, 273), (756, 275), (757, 277), (3552, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (3899, 1915), (3913, 1921), (1317, 383), (1337, 385), (1357, 387), (1374, 389), (3878, 1923), (3917, 228), (3828, 1911), (3882, 1880), (3888, 1891), (707, 227), (753, 269), (754, 271), (755, 273), (756, 275), (757, 277), (758, 279), (759, 281), (760, 283), (761, 285), (762, 287), (3816, 1903), (3844, 1907), (2566, 1887), (2567, 1889), (2569, 1893), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2575, 1905), (3548, 0)]
]

def hintsAtPart15 : Array (List (ℕ × ℕ)) := #[
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (3899, 1915), (3913, 1921), (1287, 379), (1326, 393), (1328, 397), (1329, 399), (1330, 401), (1331, 403), (1332, 405), (1333, 407), (1334, 409), (1335, 411), (3878, 1923), (3916, 228), (3828, 1911), (3882, 1880), (3888, 1891), (707, 227), (753, 269), (754, 271), (755, 273), (756, 275), (757, 277), (758, 279), (759, 281), (760, 283), (761, 285), (762, 287), (3816, 1903), (3844, 1907), (2566, 1887), (2567, 1889), (2569, 1893), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2575, 1905), (3548, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3919, 353), (3922, 417), (3878, 1923), (3828, 1911), (3880, 1929), (3882, 1880), (3888, 1891), (3816, 1903), (3844, 1907), (2566, 1887), (2567, 1889), (2569, 1893), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2575, 1905), (2588, 1933), (2591, 1939), (2592, 1941), (2593, 1943), (3921, 229), (3887, 279), (3901, 249), (3900, 226), (708, 231), (709, 233), (710, 235), (711, 237), (712, 239), (713, 241), (714, 243), (715, 245), (716, 247), (718, 251), (719, 253), (727, 269), (735, 285), (736, 287), (3807, 339), (3910, 307), (3786, 395), (3923, 385), (3580, 382), (1286, 379), (1306, 393), (1308, 397), (1309, 399), (1310, 401), (1311, 403), (1312, 405), (1313, 407), (1314, 409), (1315, 411), (3916, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (3899, 1915), (3913, 1921), (1288, 379), (1346, 393), (1347, 395), (1348, 397), (1349, 399), (1350, 401), (1351, 403), (1352, 405), (1353, 407), (1354, 409), (1355, 411), (3878, 1923), (3916, 228), (3828, 1911), (3882, 1880), (3888, 1891), (707, 227), (753, 269), (754, 271), (755, 273), (756, 275), (757, 277), (758, 279), (759, 281), (760, 283), (761, 285), (762, 287), (3816, 1903), (3844, 1907), (2566, 1887), (2567, 1889), (2569, 1893), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2575, 1905), (3548, 0)],
  [(3830, 1917), (3852, 1919), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3919, 353), (3878, 1923), (3828, 1911), (3880, 1929), (3882, 1880), (3888, 1891), (3816, 1903), (3844, 1907), (2566, 1887), (2567, 1889), (2569, 1893), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2575, 1905), (2588, 1933), (2591, 1939), (2592, 1941), (2593, 1943), (3921, 229), (3887, 279), (3920, 300), (3901, 249), (1027, 307), (1028, 309), (1029, 311), (1030, 313), (1034, 321), (1035, 323), (1036, 325), (1037, 327), (1038, 329), (1039, 331), (1041, 335), (1042, 337), (1043, 339), (1047, 349), (1050, 355), (1051, 357), (1052, 359), (3900, 226), (3922, 417), (708, 231), (712, 239), (713, 241), (714, 243), (715, 245), (716, 247), (727, 269), (3925, 387), (3786, 395), (3924, 388), (1289, 379), (1363, 393), (1365, 397), (1366, 399), (1367, 401), (1368, 403), (1369, 405), (1370, 407), (1371, 409), (1372, 411), (3916, 0)],
  [(997, 291), (1048, 301), (1062, 303), (1074, 305), (1087, 307), (1094, 309), (1105, 311), (1112, 313), (1123, 315), (1130, 317), (1135, 319), (1140, 321), (1145, 323), (1150, 325), (1155, 327), (1162, 329), (1169, 331), (1176, 333), (1183, 335), (1190, 337), (1197, 339), (1202, 341), (1207, 343), (1214, 345), (3569, 0)],
  [(3830, 1917), (3852, 1919), (3853, 497), (3854, 495), (3867, 439), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (1433, 433), (1491, 443), (1641, 491), (1642, 493), (1645, 499), (3887, 279), (3878, 1923), (3828, 1911), (3880, 1929), (3882, 1880), (3816, 1903), (3844, 1907), (2566, 1887), (2567, 1889), (2569, 1893), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2575, 1905), (2588, 1933), (2591, 1939), (2592, 1941), (2593, 1943), (3901, 249), (3894, 281), (3900, 226), (708, 231), (709, 233), (710, 235), (711, 237), (712, 239), (713, 241), (714, 243), (715, 245), (716, 247), (718, 251), (719, 253), (727, 269), (728, 271), (729, 273), (731, 277), (734, 283), (735, 285), (736, 287), (3868, 315), (3871, 303), (3904, 317), (3851, 0)],
  [(3830, 1917), (3852, 1919), (3867, 439), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3887, 279), (3928, 489), (3878, 1923), (3828, 1911), (3880, 1929), (3882, 1880), (3816, 1903), (3844, 1907), (2566, 1887), (2567, 1889), (2569, 1893), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2575, 1905), (2588, 1933), (2591, 1939), (2592, 1941), (2593, 1943), (3901, 249), (3894, 281), (3900, 226), (708, 231), (709, 233), (710, 235), (711, 237), (712, 239), (713, 241), (714, 243), (715, 245), (716, 247), (718, 251), (719, 253), (727, 269), (728, 271), (729, 273), (731, 277), (734, 283), (735, 285), (736, 287), (3868, 315), (3871, 303), (3904, 317), (3864, 455), (3863, 456), (1417, 433), (1547, 491), (3866, 0)],
  [(1653, 509), (1660, 523), (1661, 525), (1662, 527), (1663, 529), (1664, 531), (1665, 533), (1666, 535), (1667, 537), (1668, 539), (1669, 541), (1670, 543), (1671, 545), (1672, 547), (1673, 549), (1674, 551), (1675, 553), (1676, 555), (1677, 559), (1678, 561), (3604, 0)],
  [(1656, 509), (1715, 523), (1726, 525), (1741, 527), (1759, 529), (1777, 531), (1784, 533), (1788, 535), (1791, 537), (1794, 539), (1797, 541), (1800, 543), (1803, 545), (1806, 547), (1809, 549), (1812, 551), (1815, 553), (1818, 555), (1823, 559), (1824, 561), (3604, 0)],
  [(3842, 575), (3931, 557), (1680, 525), (1684, 533), (1685, 535), (1686, 537), (1687, 539), (1688, 541), (1689, 543), (1690, 545), (1691, 547), (1692, 549), (1693, 551), (1694, 553), (1695, 555), (1696, 559), (1697, 561), (3526, 0)],
  [(1447, 435), (1526, 451), (1536, 453), (1544, 455), (1552, 457), (1559, 459), (1565, 461), (1571, 463), (1577, 465), (1583, 467), (1589, 469), (1595, 471), (1601, 473), (1607, 475), (1613, 477), (1619, 479), (1625, 481), (1631, 483), (1637, 485), (1640, 487), (1646, 489), (1649, 491), (1652, 493), (3586, 0)],
  [(3867, 439), (3911, 295), (3876, 279), (3877, 281), (3874, 429), (3933, 501), (3872, 427), (3929, 502), (1537, 453), (1545, 455), (1553, 457), (3599, 0)],
  [(1438, 435), (1471, 449), (1472, 451), (1473, 453), (1474, 455), (1475, 457), (1476, 459), (1477, 461), (1478, 463), (1479, 465), (1480, 467), (1481, 469), (1482, 471), (1483, 473), (1484, 475), (1485, 477), (1486, 479), (1487, 481), (1488, 483), (1489, 485), (1490, 487), (1491, 489), (1492, 491), (1493, 493), (3586, 0)],
  [(3899, 1915), (3913, 1921), (2677, 1907), (2744, 1923), (3896, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (3899, 1915), (3913, 1921), (2590, 1881), (2647, 1891), (2660, 1899), (2663, 1901), (2667, 1903), (2670, 1905), (2678, 1907), (2698, 1911), (2745, 1923), (2753, 1929), (3533, 0)],
  [(3830, 1917), (3852, 1919), (3879, 1909), (3899, 1915), (3913, 1921), (2557, 1879), (2585, 1881), (2695, 1911), (2705, 1913), (2740, 1923), (2747, 1931), (2748, 1933), (2749, 1935), (2750, 1937), (2751, 1939), (3540, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3919, 353), (3927, 351), (3938, 1927), (1029, 301), (1097, 329), (1098, 331), (1099, 333), (1100, 335), (1101, 337), (1102, 339), (1103, 347), (1104, 349), (1107, 355), (1108, 357), (1109, 359), (3878, 1923), (3882, 1880), (2588, 1933), (2591, 1939), (2592, 1941), (2593, 1943), (3568, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3919, 353), (3927, 351), (3938, 1927), (1045, 301), (1159, 329), (1166, 331), (1173, 333), (1180, 335), (1187, 337), (1194, 339), (1213, 349), (1216, 355), (1217, 357), (1218, 359), (3878, 1923), (3882, 1880), (2588, 1933), (2591, 1939), (2592, 1941), (2593, 1943), (3568, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3919, 353), (3927, 351), (3938, 1927), (3887, 279), (3878, 1923), (3828, 1911), (3880, 1929), (3882, 1880), (3816, 1903), (3844, 1907), (2566, 1887), (2567, 1889), (2569, 1893), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2575, 1905), (2588, 1933), (2591, 1939), (2592, 1941), (2593, 1943), (3901, 249), (3900, 226), (708, 231), (709, 233), (710, 235), (711, 237), (712, 239), (713, 241), (714, 243), (715, 245), (716, 247), (718, 251), (719, 253), (727, 269), (728, 271), (729, 273), (3835, 315), (3940, 345), (3920, 342), (1158, 329), (1165, 331), (1179, 335), (1186, 337), (1193, 339), (1206, 349), (1209, 355), (1210, 357), (1211, 359), (3568, 0)],
  [(3938, 1927), (1070, 343), (3918, 0)]
]

def hintsAtPart16 : Array (List (ℕ × ℕ)) := #[
  [(3830, 1917), (3833, 1885), (3852, 1919), (3913, 1921), (723, 227), (767, 231), (782, 233), (792, 235), (802, 237), (812, 239), (822, 241), (832, 243), (842, 245), (852, 247), (864, 249), (877, 251), (887, 253), (921, 269), (922, 271), (923, 273), (924, 275), (925, 277), (3552, 0)],
  [(995, 291), (1060, 303), (1085, 307), (1110, 313), (1128, 317), (1133, 319), (1138, 321), (1143, 323), (1148, 325), (1153, 327), (1160, 329), (1167, 331), (1181, 335), (1188, 337), (1195, 339), (1200, 341), (1205, 343), (3569, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3913, 1921), (725, 227), (940, 275), (941, 277), (3552, 0)],
  [(3833, 1885), (3879, 1909), (708, 227), (768, 263), (769, 265), (772, 271), (773, 273), (774, 275), (775, 277), (776, 279), (777, 281), (778, 283), (779, 285), (780, 287), (3548, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (3899, 1915), (3913, 1921), (3938, 1927), (724, 227), (928, 269), (930, 277), (931, 279), (932, 281), (933, 283), (934, 285), (935, 287), (3828, 1911), (3888, 1891), (3555, 0)],
  [(3830, 1917), (3852, 1919), (3899, 1915), (3913, 1921), (3938, 1927), (3921, 229), (3943, 261), (3542, 1880), (2574, 1903), (3947, 263), (3887, 279), (3900, 248), (3901, 0)],
  [(3938, 1927), (3948, 256), (750, 229), (781, 233), (791, 235), (801, 237), (811, 239), (821, 241), (831, 243), (841, 245), (851, 247), (862, 249), (876, 251), (886, 253), (904, 261), (905, 263), (909, 275), (910, 277), (3554, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (3899, 1915), (3913, 1921), (3938, 1927), (913, 269), (915, 277), (916, 279), (917, 281), (918, 283), (919, 285), (920, 287), (3828, 1911), (3888, 1891), (3555, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (3899, 1915), (3913, 1921), (3938, 1927), (3542, 1880), (3828, 1911), (3888, 1891), (2574, 1903), (3950, 259), (3949, 266), (946, 277), (947, 279), (948, 281), (949, 283), (950, 285), (951, 287), (3555, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (3899, 1915), (3913, 1921), (3938, 1927), (720, 227), (896, 269), (898, 277), (899, 279), (900, 281), (901, 283), (902, 285), (903, 287), (3828, 1911), (3888, 1891), (3555, 0)],
  [(700, 221), (727, 227), (784, 233), (794, 235), (804, 237), (814, 239), (824, 241), (834, 243), (844, 245), (854, 247), (868, 249), (879, 251), (889, 253), (896, 255), (907, 257), (913, 259), (921, 261), (928, 263), (937, 265), (944, 267), (952, 271), (3556, 0)],
  [(3830, 1917), (3852, 1919), (3899, 1915), (3913, 1921), (3938, 1927), (3542, 1880), (2574, 1903), (3901, 249), (3950, 259), (3952, 255), (3953, 269), (3951, 264), (783, 233), (793, 235), (803, 237), (813, 239), (823, 241), (833, 243), (843, 245), (853, 247), (878, 251), (888, 253), (906, 257), (936, 267), (938, 271), (3945, 0)],
  [(3954, 278), (796, 235), (856, 247), (871, 249), (881, 251), (891, 253), (899, 255), (911, 257), (916, 259), (926, 261), (931, 263), (942, 265), (947, 267), (3876, 0)],
  [(3955, 228), (749, 255), (750, 257), (751, 259), (752, 267), (3921, 0)],
  [(764, 255), (765, 257), (766, 259), (767, 261), (770, 267), (771, 269), (3946, 0)],
  [(3830, 1917), (3852, 1919), (3879, 1909), (3899, 1915), (3913, 1921), (3927, 351), (3938, 1927), (1030, 313), (1034, 321), (1035, 323), (1036, 325), (1037, 327), (1038, 329), (1039, 331), (1040, 333), (1041, 335), (1042, 337), (1044, 343), (1046, 347), (1047, 349), (1050, 355), (1051, 357), (1052, 359), (3878, 1923), (3828, 1911), (3880, 1929), (3882, 1880), (3816, 1903), (3844, 1907), (2566, 1887), (2567, 1889), (2569, 1893), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2575, 1905), (2591, 1939), (2592, 1941), (2593, 1943), (3947, 263), (3952, 255), (3924, 260), (3943, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3927, 351), (3938, 1927), (3878, 1923), (3828, 1911), (3880, 1929), (3882, 1880), (3888, 1891), (3816, 1903), (3844, 1907), (2566, 1887), (2567, 1889), (2569, 1893), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2575, 1905), (2588, 1933), (2591, 1939), (2592, 1941), (2593, 1943), (3947, 263), (3952, 255), (3957, 231), (3921, 229), (3943, 261), (3956, 226), (709, 233), (710, 235), (711, 237), (712, 239), (713, 241), (714, 243), (715, 245), (716, 247), (717, 249), (718, 251), (719, 253), (725, 265), (727, 269), (735, 285), (736, 287), (3941, 332), (1172, 343), (3804, 0)],
  [(3830, 1917), (3852, 1919), (3879, 1909), (3899, 1915), (3913, 1921), (3938, 1927), (3878, 1923), (3828, 1911), (3880, 1929), (3882, 1880), (3888, 1891), (3816, 1903), (3844, 1907), (2566, 1887), (2567, 1889), (2569, 1893), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2575, 1905), (2591, 1939), (2592, 1941), (2593, 1943), (3952, 255), (3957, 231), (3956, 226), (709, 233), (710, 235), (711, 237), (712, 239), (713, 241), (714, 243), (715, 245), (716, 247), (717, 249), (718, 251), (719, 253), (725, 265), (727, 269), (728, 271), (3939, 311), (3958, 301), (3959, 346), (1121, 315), (1174, 333), (3944, 0)],
  [(3830, 1917), (3852, 1919), (3879, 1909), (3899, 1915), (3913, 1921), (3938, 1927), (1045, 301), (1071, 305), (1091, 309), (1173, 333), (1212, 347), (3878, 1923), (3828, 1911), (3880, 1929), (3882, 1880), (3888, 1891), (3816, 1903), (3844, 1907), (2566, 1887), (2567, 1889), (2569, 1893), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2575, 1905), (2591, 1939), (2592, 1941), (2593, 1943), (3947, 263), (3952, 255), (3957, 231), (3956, 226), (707, 229), (721, 257), (722, 259), (723, 261), (725, 265), (726, 267), (3941, 0)],
  [(3867, 439), (3911, 295), (3935, 443), (1432, 433), (1530, 453), (1538, 455), (1546, 457), (3599, 0)]
]

def hintsAtPart17 : Array (List (ℕ × ℕ)) := #[
  [(3830, 1917), (3852, 1919), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3927, 351), (3935, 443), (3938, 1927), (3961, 345), (3878, 1923), (3828, 1911), (3880, 1929), (3882, 1880), (3888, 1891), (3816, 1903), (3844, 1907), (2566, 1887), (2567, 1889), (2569, 1893), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2575, 1905), (2588, 1933), (2591, 1939), (2592, 1941), (2593, 1943), (3947, 263), (3952, 255), (3957, 231), (3921, 229), (3943, 261), (3956, 226), (709, 233), (710, 235), (711, 237), (712, 239), (713, 241), (714, 243), (715, 245), (716, 247), (717, 249), (718, 251), (719, 253), (725, 265), (727, 269), (728, 271), (730, 275), (731, 277), (732, 279), (733, 281), (734, 283), (735, 285), (736, 287), (3868, 315), (3939, 311), (3942, 305), (3959, 300), (1025, 303), (1030, 313), (1040, 333), (1044, 343), (3926, 374), (1250, 379), (1254, 387), (1255, 389), (1257, 393), (1258, 395), (1259, 397), (1260, 399), (1261, 401), (1262, 403), (1263, 405), (1264, 407), (1265, 409), (1266, 411), (1268, 415), (1269, 417), (1270, 419), (1271, 421), (1272, 423), (1273, 425), (1274, 427), (1275, 429), (1276, 431), (3962, 487), (3929, 502), (3934, 432), (1436, 0)],
  [(3830, 1917), (3842, 575), (3852, 1919), (3867, 439), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3930, 513), (3931, 557), (3938, 1927), (3828, 1911), (3841, 516), (1654, 509), (1683, 531), (3932, 0)],
  [(3964, 572), (1658, 509), (1728, 525), (1782, 531), (1786, 533), (1789, 535), (1792, 537), (1795, 539), (1798, 541), (1801, 543), (1804, 545), (1807, 547), (1810, 549), (1813, 551), (1816, 553), (1821, 555), (1826, 559), (1829, 561), (3604, 0)],
  [(1831, 579), (1832, 597), (1833, 599), (1834, 601), (1835, 603), (1836, 605), (1837, 607), (1838, 609), (1839, 611), (1840, 613), (1841, 615), (1842, 617), (1843, 619), (1844, 621), (1845, 623), (1846, 625), (1847, 627), (1848, 629), (1849, 631), (1850, 633), (1851, 645), (1852, 647), (3529, 0)],
  [(1853, 579), (1856, 597), (1857, 599), (1858, 601), (1859, 603), (1860, 605), (1861, 607), (1862, 609), (1863, 611), (1864, 613), (1865, 615), (1866, 617), (1867, 619), (1868, 621), (1869, 623), (1870, 625), (1871, 627), (1872, 629), (1873, 631), (1874, 633), (1875, 645), (1876, 647), (3529, 0)],
  [(1654, 509), (1679, 523), (1681, 527), (1682, 529), (1683, 531), (1698, 573), (3932, 0)],
  [(3852, 1919), (3899, 1915), (3913, 1921), (3938, 1927), (2539, 1879), (2567, 1881), (2594, 1883), (2618, 1887), (2624, 1893), (2625, 1895), (2626, 1897), (2627, 1899), (2628, 1901), (2629, 1913), (2630, 1923), (2631, 1929), (2632, 1931), (2633, 1935), (2634, 1937), (3849, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (3913, 1921), (2579, 1881), (2708, 1933), (2711, 1939), (3545, 0)],
  [(1221, 365), (1270, 375), (1279, 377), (1292, 379), (1298, 381), (1318, 383), (1338, 385), (3588, 0)],
  [(1227, 365), (1276, 375), (1285, 377), (1304, 381), (1324, 383), (1344, 385), (3588, 0)],
  [(1412, 435), (1413, 449), (1414, 451), (1415, 453), (1416, 455), (1417, 457), (1418, 459), (1419, 461), (1420, 463), (1421, 465), (1422, 467), (1423, 469), (1424, 471), (1425, 473), (1426, 475), (1427, 477), (1428, 479), (1429, 481), (1430, 483), (1431, 485), (1432, 487), (1433, 489), (1434, 491), (1435, 493), (3586, 0)],
  [(3911, 295), (3938, 1927), (1059, 343), (1060, 347), (3871, 0)],
  [(3899, 1915), (3913, 1921), (3935, 443), (3938, 1927), (3969, 1889), (3973, 433), (3971, 419), (3972, 431), (3970, 1913), (3880, 1929), (3882, 1880), (3898, 226), (3961, 345), (2566, 1887), (2588, 1933), (2591, 1939), (708, 231), (709, 233), (710, 235), (711, 237), (712, 239), (713, 241), (728, 271), (730, 275), (3974, 303), (3933, 501), (3963, 346), (1046, 301), (1121, 315), (1174, 333), (3944, 0)],
  [(1046, 301), (1072, 305), (1092, 309), (1103, 311), (1121, 315), (1174, 333), (1212, 345), (3944, 0)],
  [(3938, 1927), (3969, 1889), (2621, 1887), (3937, 0)],
  [(3830, 1917), (3842, 575), (3852, 1919), (3867, 439), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3930, 513), (3931, 557), (3938, 1927), (3968, 517), (3969, 1889), (3973, 433), (3976, 347), (3876, 279), (3874, 429), (3977, 1937), (3971, 419), (3972, 431), (3828, 1911), (3872, 427), (3844, 1907), (3841, 572), (1746, 527), (1764, 529), (3965, 0)],
  [(1855, 579), (1901, 603), (1914, 629), (1917, 645), (1918, 647), (3529, 0)],
  [(3842, 575), (3867, 439), (3911, 295), (3930, 513), (3931, 557), (3935, 443), (3966, 577), (3967, 583), (3968, 517), (3973, 433), (3979, 591), (3887, 279), (3874, 429), (3971, 419), (3872, 427), (3597, 586), (1854, 579), (1880, 603), (1893, 629), (1896, 645), (1897, 647), (3529, 0)],
  [(3830, 1917), (3842, 575), (3852, 1919), (3853, 497), (3854, 495), (3867, 439), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3919, 353), (3927, 351), (3930, 513), (3931, 557), (3935, 443), (3938, 1927), (3966, 577), (3967, 583), (3968, 517), (3973, 433), (3976, 347), (1878, 587), (1899, 591), (1957, 635), (1958, 637), (1959, 639), (1960, 641), (1961, 643), (3828, 1911), (3882, 1880), (3888, 1891), (3816, 1903), (3844, 1907), (2566, 1887), (2573, 1901), (2575, 1905), (2588, 1933), (2591, 1939), (3596, 0)],
  [(3830, 1917), (3842, 575), (3852, 1919), (3853, 497), (3854, 495), (3867, 439), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3919, 353), (3927, 351), (3930, 513), (3931, 557), (3935, 443), (3938, 1927), (3966, 577), (3967, 583), (3968, 517), (3969, 1889), (3973, 433), (3976, 347), (3874, 429), (3977, 1937), (3828, 1911), (3888, 1891), (3882, 1880), (3816, 1903), (3844, 1907), (2566, 1887), (2572, 1899), (2573, 1901), (2575, 1905), (2588, 1933), (2591, 1939), (2592, 1941), (2593, 1943), (3947, 263), (3952, 255), (3957, 231), (3921, 229), (3943, 261), (3948, 226), (709, 233), (710, 235), (711, 237), (712, 239), (713, 241), (714, 243), (715, 245), (716, 247), (717, 249), (718, 251), (719, 253), (727, 269), (728, 271), (729, 273), (730, 275), (731, 277), (733, 281), (734, 283), (735, 285), (736, 287), (3910, 307), (3981, 599), (3980, 600), (1879, 587), (1900, 591), (1976, 635), (1977, 637), (1978, 639), (1979, 641), (1980, 643), (3596, 0)]
]

def hintsAtPart18 : Array (List (ℕ × ℕ)) := #[
  [(3842, 575), (3867, 439), (3911, 295), (3930, 513), (3931, 557), (3935, 443), (3966, 577), (3967, 583), (3968, 517), (3973, 433), (1885, 587), (1906, 591), (1947, 599), (1966, 601), (3887, 279), (3874, 429), (3971, 419), (3872, 427), (3597, 0)],
  [(3842, 575), (3867, 439), (3911, 295), (3930, 513), (3931, 557), (3935, 443), (3966, 577), (3967, 583), (3968, 517), (3973, 433), (3887, 279), (3874, 429), (3971, 419), (3983, 613), (3872, 427), (3597, 586), (1881, 605), (1882, 607), (1883, 609), (1884, 611), (1886, 615), (1887, 617), (1888, 619), (1889, 621), (1890, 623), (1891, 625), (1892, 627), (1894, 631), (3980, 0)],
  [(1962, 605), (1963, 607), (1964, 609), (1965, 611), (1966, 613), (1967, 615), (1968, 617), (1969, 619), (1970, 621), (1971, 623), (1972, 625), (1973, 627), (1974, 631), (3982, 0)],
  [(3983, 613), (3984, 590), (1902, 605), (1903, 607), (1904, 609), (1905, 611), (1907, 615), (1908, 617), (1909, 619), (1910, 621), (1911, 623), (1912, 625), (1913, 627), (1915, 631), (3979, 0)],
  [(3830, 1917), (3852, 1919), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3938, 1927), (3969, 1889), (3874, 429), (3977, 1937), (3985, 601), (3828, 1911), (3888, 1891), (3882, 1880), (3816, 1903), (3844, 1907), (2566, 1887), (2572, 1899), (2573, 1901), (2575, 1905), (2588, 1933), (2591, 1939), (2592, 1941), (2593, 1943), (3947, 263), (3952, 255), (3957, 231), (3921, 229), (3943, 261), (3948, 226), (709, 233), (710, 235), (711, 237), (712, 239), (713, 241), (714, 243), (715, 245), (716, 247), (717, 249), (718, 251), (719, 253), (727, 269), (728, 271), (729, 273), (730, 275), (731, 277), (733, 281), (734, 283), (735, 285), (736, 287), (3910, 307), (3983, 613), (3986, 598), (1943, 605), (1944, 607), (1945, 609), (1946, 611), (1948, 615), (1949, 617), (1950, 619), (1951, 621), (1952, 623), (1953, 625), (1954, 627), (1955, 631), (3981, 0)],
  [(1985, 653), (2056, 671), (2071, 675), (2081, 681), (2082, 683), (2083, 685), (2088, 695), (2089, 697), (2090, 699), (2092, 705), (2094, 719), (3605, 0)],
  [(2124, 723), (2148, 745), (3616, 0)],
  [(3726, 845), (3830, 1917), (3852, 1919), (3853, 497), (3854, 495), (3867, 439), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3919, 353), (3927, 351), (3930, 513), (3931, 557), (3935, 443), (3938, 1927), (3966, 577), (3967, 583), (3968, 517), (3973, 433), (3976, 347), (3989, 727), (3828, 1911), (3882, 1880), (3888, 1891), (3816, 1903), (3844, 1907), (2566, 1887), (2573, 1901), (2575, 1905), (2588, 1933), (2591, 1939), (2592, 1941), (2593, 1943), (3608, 786), (2145, 723), (2228, 745), (3616, 0)],
  [(3632, 1853), (3715, 1825), (2146, 723), (2229, 745), (2293, 773), (3606, 0)],
  [(3625, 1871), (3632, 1853), (3634, 1869), (3715, 1825), (3991, 789), (3606, 772), (3614, 790), (2294, 0)],
  [(3625, 1871), (3634, 1869), (3715, 1825), (2131, 723), (2212, 745), (2264, 789), (2265, 791), (3614, 0)],
  [(3632, 1853), (3715, 1825), (1984, 653), (2044, 671), (2072, 705), (3602, 0)],
  [(2063, 673), (2079, 677), (2080, 679), (2084, 687), (2085, 689), (2086, 691), (2087, 693), (2091, 703), (2093, 717), (3988, 0)],
  [(3726, 845), (2330, 819), (2331, 821), (2332, 823), (2333, 825), (2334, 827), (2335, 829), (2336, 831), (2341, 841), (3671, 0)],
  [(2349, 819), (2350, 821), (2351, 823), (2352, 825), (2353, 827), (2354, 829), (2355, 831), (2356, 833), (2358, 837), (2359, 839), (2360, 841), (2361, 843), (2365, 861), (3672, 0)],
  [(3625, 1871), (3632, 1853), (3633, 1867), (3634, 1869), (2470, 1855), (2471, 1857), (2472, 1859), (2473, 1861), (2474, 1863), (2475, 1865), (3531, 0)],
  [(758, 229), (796, 235), (856, 247), (871, 249), (881, 251), (891, 253), (899, 255), (911, 257), (916, 259), (926, 261), (931, 263), (942, 265), (947, 267), (3876, 0)],
  [(2551, 1879), (2597, 1883), (2704, 1923), (2707, 1931), (2709, 1935), (2710, 1937), (3970, 0)],
  [(1220, 365), (1267, 375), (1278, 377), (1291, 379), (1297, 381), (1316, 383), (1336, 385), (1356, 387), (1373, 389), (1389, 391), (1392, 393), (1393, 395), (1394, 397), (1395, 399), (1396, 401), (1397, 403), (1398, 405), (1399, 407), (1400, 409), (1401, 411), (1402, 415), (1403, 417), (3588, 0)],
  [(3625, 1871), (3634, 1869), (3715, 1825), (2217, 745), (2279, 789), (2280, 791), (3614, 0)]
]

def hintsAtPart19 : Array (List (ℕ × ℕ)) := #[
  [(3625, 1871), (3634, 1869), (3715, 1825), (3993, 753), (4002, 763), (3614, 790), (2259, 749), (2262, 751), (2268, 755), (2271, 757), (2274, 759), (2277, 761), (3992, 0)],
  [(3632, 1853), (3715, 1825), (3995, 701), (3998, 1821), (1982, 653), (2005, 671), (2006, 673), (2020, 703), (2021, 705), (3602, 0)],
  [(3830, 1917), (3852, 1919), (3853, 497), (3854, 495), (3867, 439), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3919, 353), (3927, 351), (3930, 513), (3931, 557), (3935, 443), (3938, 1927), (3966, 577), (3967, 583), (3968, 517), (3973, 433), (3976, 347), (3995, 701), (4000, 1913), (4001, 413), (1877, 587), (1898, 591), (1922, 605), (1923, 607), (1924, 609), (1925, 611), (1927, 615), (1928, 617), (1929, 619), (1930, 621), (1931, 623), (1932, 625), (1933, 627), (1936, 635), (1937, 637), (1938, 639), (1939, 641), (1940, 643), (1941, 645), (1942, 647), (3878, 1923), (3828, 1911), (3882, 1880), (3888, 1891), (3816, 1903), (3844, 1907), (2566, 1887), (2573, 1901), (2575, 1905), (2588, 1933), (2591, 1939), (2592, 1941), (2593, 1943), (3601, 0)],
  [(3842, 575), (3867, 439), (3911, 295), (3913, 1921), (3930, 513), (3931, 557), (3935, 443), (3938, 1927), (3966, 577), (3967, 583), (3968, 517), (3973, 433), (3999, 279), (4000, 1913), (4001, 413), (3894, 281), (3888, 1891), (3987, 632), (1895, 587), (1916, 591), (1956, 599), (1975, 601), (3597, 0)],
  [(3632, 1853), (3715, 1825), (3995, 701), (3998, 1821), (1926, 613), (4004, 661), (3602, 652), (3994, 675), (1981, 657), (1983, 665), (4005, 0)],
  [(3830, 1917), (3842, 575), (3852, 1919), (3867, 439), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3930, 513), (3931, 557), (3935, 443), (3938, 1927), (3966, 577), (3967, 583), (3968, 517), (3973, 433), (3976, 347), (3995, 701), (3999, 279), (4000, 1913), (4001, 413), (1877, 587), (1898, 591), (1920, 601), (1921, 603), (1922, 605), (1923, 607), (1924, 609), (1925, 611), (1926, 613), (1927, 615), (1928, 617), (1929, 619), (1930, 621), (1931, 623), (1932, 625), (1933, 627), (1934, 631), (1935, 633), (1936, 635), (4004, 661), (4007, 704), (3878, 1923), (2002, 657), (2040, 665), (2101, 709), (2102, 711), (2103, 713), (2104, 715), (2105, 717), (2106, 719), (3828, 1911), (3880, 1929), (3882, 1880), (3888, 1891), (3816, 1903), (3844, 1907), (2566, 1887), (2571, 1897), (2572, 1899), (2573, 1901), (2575, 1905), (3603, 0)],
  [(2368, 819), (2369, 821), (2370, 823), (2371, 825), (2372, 827), (2373, 829), (2374, 831), (2375, 833), (2376, 835), (2377, 837), (2378, 839), (2379, 841), (2380, 843), (2384, 861), (3673, 0)],
  [(3726, 845), (3757, 863), (2313, 797), (2400, 847), (2401, 849), (3530, 0)],
  [(3879, 1909), (3913, 1921), (3938, 1927), (3995, 701), (3996, 801), (3997, 805), (4000, 1913), (4001, 413), (4009, 809), (2108, 721), (2164, 731), (2179, 735), (2194, 739), (2209, 747), (2210, 749), (2211, 751), (2212, 753), (2213, 755), (2214, 757), (2215, 759), (2216, 761), (2217, 763), (2218, 765), (2219, 767), (2220, 769), (2221, 771), (2222, 775), (2223, 777), (2224, 779), (2225, 781), (2226, 783), (2227, 785), (2230, 791), (3878, 1923), (3880, 1929), (3882, 1880), (3990, 1894), (2570, 0)],
  [(3625, 1871), (3632, 1853), (3633, 1867), (3634, 1869), (2488, 1855), (2489, 1857), (2490, 1859), (2491, 1861), (2492, 1863), (2493, 1865), (3531, 0)],
  [(3879, 1909), (3913, 1921), (3938, 1927), (3995, 701), (3996, 801), (3997, 805), (4000, 1913), (4001, 413), (4009, 809), (2107, 721), (2125, 731), (2126, 735), (2127, 739), (2129, 749), (2130, 751), (2132, 755), (2133, 757), (2134, 759), (2135, 761), (2137, 765), (2138, 767), (2139, 769), (2140, 771), (2141, 779), (2142, 781), (2143, 783), (2144, 785), (2147, 791), (3878, 1923), (3880, 1929), (3882, 1880), (3990, 1894), (2570, 0)],
  [(3625, 1871), (3634, 1869), (3715, 1825), (4012, 1827), (3649, 819), (3993, 753), (4011, 745), (4013, 723), (3614, 790), (2259, 749), (2262, 751), (2268, 755), (2271, 757), (2274, 759), (2277, 761), (2283, 765), (2286, 767), (2289, 769), (2292, 771), (3616, 0)],
  [(4012, 1827), (4014, 762), (2136, 723), (4002, 0)],
  [(3715, 1825), (3726, 845), (3830, 1917), (3852, 1919), (3853, 497), (3854, 495), (3867, 439), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3919, 353), (3927, 351), (3930, 513), (3931, 557), (3935, 443), (3938, 1927), (3966, 577), (3967, 583), (3968, 517), (3973, 433), (3976, 347), (3995, 701), (3996, 801), (3997, 805), (4000, 1913), (4001, 413), (4009, 809), (4015, 746), (3649, 819), (3878, 1923), (2109, 721), (2149, 727), (2165, 731), (2180, 735), (2195, 739), (2231, 749), (2232, 751), (2233, 753), (2234, 755), (2235, 757), (2236, 759), (2237, 761), (2238, 763), (2239, 765), (2240, 767), (2241, 769), (2242, 771), (2245, 779), (2246, 781), (2247, 783), (2248, 785), (2249, 787), (2251, 791), (3828, 1911), (3880, 1929), (3882, 1880), (3888, 1891), (3816, 1903), (3844, 1907), (2566, 1887), (2570, 1895), (2573, 1901), (2575, 1905), (2588, 1933), (2591, 1939), (2592, 1941), (2593, 1943), (3608, 0)],
  [(3830, 1917), (3852, 1919), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3919, 353), (3927, 351), (3938, 1927), (3969, 1889), (3976, 347), (3999, 279), (4000, 1913), (4001, 413), (1256, 375), (1290, 379), (1380, 395), (1381, 397), (1382, 399), (1383, 401), (1384, 403), (1385, 405), (1386, 407), (1387, 409), (1388, 411), (3878, 1923), (3828, 1911), (3880, 1929), (3882, 1880), (3888, 1891), (3816, 1903), (3844, 1907), (2566, 1887), (2569, 1893), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2575, 1905), (2588, 1933), (2591, 1939), (2592, 1941), (2593, 1943), (3947, 263), (3952, 255), (3957, 231), (3954, 226), (710, 235), (712, 239), (718, 251), (719, 253), (721, 257), (722, 259), (723, 261), (725, 265), (726, 267), (728, 271), (3592, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3867, 439), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3919, 353), (3927, 351), (3930, 513), (3931, 557), (3935, 443), (3938, 1927), (3966, 577), (3967, 583), (3968, 517), (3969, 1889), (3973, 433), (3976, 347), (3995, 701), (3999, 279), (4000, 1913), (4001, 413), (1919, 599), (1920, 601), (1921, 603), (1940, 643), (1941, 645), (1942, 647), (4017, 391), (3878, 1923), (3828, 1911), (3880, 1929), (3882, 1880), (3888, 1891), (3816, 1903), (3844, 1907), (2566, 1887), (2569, 1893), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2575, 1905), (2588, 1933), (2591, 1939), (2592, 1941), (2593, 1943), (3901, 249), (3947, 263), (3952, 255), (3957, 231), (3954, 226), (710, 235), (712, 239), (715, 245), (716, 247), (718, 251), (719, 253), (721, 257), (722, 259), (723, 261), (725, 265), (726, 267), (728, 271), (730, 275), (731, 277), (733, 281), (734, 283), (735, 285), (736, 287), (3575, 300), (3835, 315), (3939, 311), (1026, 305), (1028, 309), (1030, 313), (3926, 374), (3963, 448), (1250, 379), (1255, 389), (1257, 393), (1258, 395), (1259, 397), (1260, 399), (1261, 401), (1262, 403), (1263, 405), (1264, 407), (1265, 409), (1266, 411), (1270, 419), (1271, 421), (1272, 423), (1273, 425), (1274, 427), (1275, 429), (1276, 431), (1495, 453), (1496, 455), (1497, 457), (1498, 459), (1511, 485), (3978, 522), (1700, 527), (1704, 535), (1705, 537), (1706, 539), (1707, 541), (1708, 543), (1709, 545), (1710, 547), (1711, 549), (1712, 551), (1713, 553), (1714, 555), (1716, 559), (1717, 561), (1718, 563), (1719, 565), (1720, 567), (1721, 569), (1722, 571), (1723, 573), (4008, 670), (2045, 679), (2046, 681), (2047, 683), (2048, 685), (2049, 687), (2050, 689), (2051, 691), (2052, 693), (2053, 695), (2054, 697), (2055, 699), (2058, 705), (2059, 707), (2060, 709), (2061, 711), (2062, 713), (3607, 0)],
  [(3830, 1917), (3842, 575), (3852, 1919), (3867, 439), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3930, 513), (3931, 557), (3935, 443), (3938, 1927), (3966, 577), (3967, 583), (3968, 517), (3973, 433), (3976, 347), (3995, 701), (3999, 279), (4000, 1913), (4001, 413), (2057, 671), (2095, 709), (2096, 711), (2097, 713), (2098, 715), (2099, 717), (2100, 719), (3828, 1911), (3888, 1891), (3603, 0)],
  [(3625, 1871), (3632, 1853), (3633, 1867), (3634, 1869), (2476, 1855), (2477, 1857), (2478, 1859), (2479, 1861), (2480, 1863), (2481, 1865), (3531, 0)],
  [(3879, 1909), (3899, 1915), (3913, 1921), (3938, 1927), (4000, 1913), (4001, 413), (1269, 375), (1317, 383), (1337, 385), (1357, 387), (1374, 389), (1391, 391), (3878, 1923), (3960, 272), (729, 227), (755, 229), (773, 231), (869, 249), (897, 255), (929, 263), (3897, 0)],
  [(759, 229), (797, 235), (857, 247), (872, 249), (882, 251), (892, 253), (900, 255), (912, 257), (917, 259), (927, 261), (932, 263), (943, 265), (948, 267), (3877, 0)]
]

def hintsAtPart20 : Array (List (ℕ × ℕ)) := #[
  [(3938, 1927), (3969, 1889), (4000, 1913), (2562, 1879), (2606, 1883), (2621, 1887), (2651, 1893), (2654, 1895), (2657, 1897), (2756, 1931), (3937, 0)],
  [(4023, 1937), (1277, 377), (1296, 381), (1305, 383), (1325, 385), (1345, 387), (1390, 415), (4017, 0)],
  [(2145, 723), (2228, 745), (2249, 747), (2257, 749), (2260, 751), (2263, 753), (2266, 755), (2269, 757), (2272, 759), (2275, 761), (2278, 763), (2281, 765), (2284, 767), (2287, 769), (2290, 771), (2297, 775), (2300, 777), (3616, 0)],
  [(4023, 1937), (2078, 675), (2106, 705), (1926, 613), (4005, 0)],
  [(3830, 1917), (3833, 1885), (3842, 575), (3852, 1919), (3853, 497), (3854, 495), (3867, 439), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3919, 353), (3927, 351), (3930, 513), (3931, 557), (3935, 443), (3938, 1927), (3966, 577), (3967, 583), (3968, 517), (3969, 1889), (3973, 433), (3976, 347), (3995, 701), (3999, 279), (4000, 1913), (4001, 413), (4022, 281), (4023, 1937), (1877, 587), (1898, 591), (1920, 601), (1921, 603), (1922, 605), (1923, 607), (1924, 609), (1925, 611), (1926, 613), (1927, 615), (1928, 617), (1929, 619), (1930, 621), (1931, 623), (1932, 625), (1933, 627), (1934, 631), (1935, 633), (1936, 635), (1937, 637), (1938, 639), (1939, 641), (1940, 643), (1941, 645), (1942, 647), (3828, 1911), (3888, 1891), (3844, 1907), (3896, 1935), (3816, 1903), (3880, 1929), (3882, 1880), (2566, 1887), (2569, 1893), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2575, 1905), (2588, 1933), (2591, 1939), (2592, 1941), (2593, 1943), (3901, 249), (3947, 263), (3952, 255), (3957, 231), (3954, 226), (710, 235), (715, 245), (716, 247), (718, 251), (719, 253), (721, 257), (722, 259), (723, 261), (725, 265), (726, 267), (728, 271), (731, 277), (734, 283), (3577, 300), (3807, 339), (1035, 323), (1036, 325), (1037, 327), (1038, 329), (1039, 331), (1041, 335), (1042, 337), (4019, 703), (4026, 719), (3603, 710), (2074, 675), (2102, 705), (3601, 0)],
  [(2073, 709), (2075, 713), (2076, 715), (2077, 717), (4027, 0)],
  [(3830, 1917), (3833, 1885), (3842, 575), (3852, 1919), (3853, 497), (3854, 495), (3867, 439), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3919, 353), (3927, 351), (3930, 513), (3931, 557), (3935, 443), (3938, 1927), (3966, 577), (3967, 583), (3968, 517), (3969, 1889), (3973, 433), (3976, 347), (3995, 701), (3999, 279), (4000, 1913), (4001, 413), (4022, 281), (4023, 1937), (3878, 1923), (3961, 345), (3828, 1911), (3880, 1929), (3882, 1880), (3888, 1891), (3816, 1903), (3844, 1907), (2566, 1887), (2569, 1893), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2575, 1905), (2588, 1933), (2591, 1939), (2592, 1941), (2593, 1943), (3901, 249), (3947, 263), (3952, 255), (3957, 231), (3954, 226), (710, 235), (712, 239), (713, 241), (714, 243), (715, 245), (716, 247), (718, 251), (719, 253), (721, 257), (722, 259), (723, 261), (725, 265), (726, 267), (728, 271), (730, 275), (731, 277), (734, 283), (735, 285), (736, 287), (4017, 391), (3568, 300), (3835, 315), (3939, 311), (1026, 305), (1028, 309), (1030, 313), (1035, 323), (1036, 325), (1037, 327), (1044, 343), (3963, 448), (3926, 374), (1495, 453), (1496, 455), (1497, 457), (1498, 459), (1501, 465), (1511, 485), (1512, 487), (1513, 489), (1514, 491), (1515, 493), (1250, 379), (1255, 389), (1257, 393), (1258, 395), (1259, 397), (1260, 399), (1261, 401), (1262, 403), (1263, 405), (1264, 407), (1265, 409), (1266, 411), (1270, 419), (1271, 421), (1272, 423), (1273, 425), (1274, 427), (1275, 429), (1276, 431), (3978, 522), (1700, 527), (1701, 529), (1702, 531), (1703, 533), (1704, 535), (1705, 537), (1706, 539), (1707, 541), (1708, 543), (1709, 545), (1710, 547), (1711, 549), (1712, 551), (1713, 553), (1714, 555), (1716, 559), (1717, 561), (1718, 563), (1719, 565), (1720, 567), (1721, 569), (1722, 571), (1723, 573), (4006, 596), (1877, 587), (1898, 591), (1920, 601), (1921, 603), (1922, 605), (1923, 607), (1924, 609), (1925, 611), (1926, 613), (1927, 615), (1928, 617), (1929, 619), (1930, 621), (1931, 623), (1932, 625), (1933, 627), (1934, 631), (1935, 633), (1936, 635), (1937, 637), (1938, 639), (1939, 641), (1940, 643), (1941, 645), (1942, 647), (4026, 719), (4028, 675), (3601, 704), (2101, 709), (2102, 711), (2103, 713), (2104, 715), (2105, 717), (3603, 0)],
  [(3830, 1917), (3833, 1885), (3842, 575), (3852, 1919), (3867, 439), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3919, 353), (3927, 351), (3930, 513), (3931, 557), (3935, 443), (3938, 1927), (3966, 577), (3967, 583), (3968, 517), (3969, 1889), (3973, 433), (3976, 347), (3995, 701), (3999, 279), (4000, 1913), (4001, 413), (4022, 281), (4023, 1937), (3878, 1923), (3961, 345), (3828, 1911), (3880, 1929), (3882, 1880), (3888, 1891), (3816, 1903), (3844, 1907), (2566, 1887), (2569, 1893), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2575, 1905), (2588, 1933), (2591, 1939), (2592, 1941), (2593, 1943), (3901, 249), (3947, 263), (3952, 255), (3957, 231), (3954, 226), (710, 235), (712, 239), (713, 241), (714, 243), (715, 245), (716, 247), (718, 251), (719, 253), (721, 257), (722, 259), (723, 261), (725, 265), (726, 267), (728, 271), (730, 275), (731, 277), (734, 283), (735, 285), (736, 287), (4024, 391), (3835, 315), (3939, 311), (3577, 300), (3807, 339), (3918, 305), (1028, 309), (1030, 313), (1035, 323), (1036, 325), (1037, 327), (1038, 329), (1039, 331), (1041, 335), (1042, 337), (3926, 374), (3963, 448), (1250, 379), (1253, 385), (1254, 387), (1255, 389), (1257, 393), (1258, 395), (1259, 397), (1260, 399), (1261, 401), (1262, 403), (1263, 405), (1264, 407), (1265, 409), (1266, 411), (1270, 419), (1271, 421), (1272, 423), (1273, 425), (1274, 427), (1275, 429), (1276, 431), (1495, 453), (1496, 455), (1497, 457), (1498, 459), (1500, 463), (1501, 465), (1502, 467), (1503, 469), (1504, 471), (1505, 473), (1506, 475), (1507, 477), (1508, 479), (1509, 481), (1510, 483), (1511, 485), (1512, 487), (1513, 489), (1514, 491), (1515, 493), (4029, 672), (3978, 522), (2065, 709), (2066, 711), (2067, 713), (2068, 715), (2069, 717), (2070, 719), (1700, 527), (1701, 529), (1702, 531), (1703, 533), (1704, 535), (1705, 537), (1706, 539), (1707, 541), (1708, 543), (1709, 545), (1710, 547), (1711, 549), (1712, 551), (1713, 553), (1714, 555), (1716, 559), (1717, 561), (1718, 563), (1719, 565), (1720, 567), (1721, 569), (1722, 571), (1723, 573), (4006, 596), (1877, 587), (1898, 591), (1920, 601), (1921, 603), (1922, 605), (1923, 607), (1924, 609), (1925, 611), (1926, 613), (1927, 615), (1928, 617), (1929, 619), (1930, 621), (1931, 623), (1932, 625), (1933, 627), (1934, 631), (1935, 633), (1936, 635), (3603, 0)],
  [(3938, 1927), (4000, 1913), (2561, 1879), (2605, 1883), (2620, 1887), (2650, 1893), (2755, 1931), (3936, 0)],
  [(3899, 1915), (3913, 1921), (3938, 1927), (4000, 1913), (4023, 1937), (729, 227), (755, 229), (773, 231), (869, 249), (897, 255), (908, 257), (914, 259), (923, 261), (929, 263), (939, 265), (945, 267), (3897, 0)],
  [(3830, 1917), (3852, 1919), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3927, 351), (3938, 1927), (3969, 1889), (3976, 347), (3999, 279), (4000, 1913), (4023, 1937), (4031, 1935), (3878, 1923), (3828, 1911), (3880, 1929), (3882, 1880), (3888, 1891), (3816, 1903), (3844, 1907), (2566, 1887), (2569, 1893), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2575, 1905), (2588, 1933), (2591, 1939), (2592, 1941), (2593, 1943), (3901, 249), (3947, 263), (3952, 255), (3957, 231), (4032, 273), (3956, 226), (3961, 345), (707, 229), (709, 233), (710, 235), (711, 237), (712, 239), (713, 241), (714, 243), (715, 245), (716, 247), (718, 251), (719, 253), (721, 257), (722, 259), (723, 261), (725, 265), (726, 267), (727, 269), (728, 271), (735, 285), (736, 287), (3868, 315), (3942, 305), (3920, 342), (3959, 308), (1090, 0)],
  [(3830, 1917), (3852, 1919), (3879, 1909), (3899, 1915), (3913, 1921), (3927, 351), (3938, 1927), (3969, 1889), (3976, 347), (3999, 279), (4000, 1913), (4001, 413), (4022, 281), (4023, 1937), (4031, 1935), (4033, 300), (3878, 1923), (1025, 303), (1026, 305), (1027, 307), (1028, 309), (1029, 311), (1030, 313), (1031, 315), (1032, 317), (1033, 319), (1034, 321), (1035, 323), (1036, 325), (1037, 327), (1038, 329), (1039, 331), (1040, 333), (1041, 335), (1042, 337), (1043, 339), (1044, 343), (1045, 345), (1047, 349), (1050, 355), (1051, 357), (1052, 359), (3828, 1911), (3880, 1929), (3882, 1880), (3888, 1891), (3816, 1903), (3844, 1907), (2566, 1887), (2569, 1893), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2575, 1905), (2591, 1939), (2592, 1941), (2593, 1943), (3901, 249), (3947, 263), (3952, 255), (3957, 231), (4032, 273), (3956, 226), (707, 229), (709, 233), (710, 235), (711, 237), (712, 239), (713, 241), (714, 243), (715, 245), (716, 247), (718, 251), (719, 253), (721, 257), (722, 259), (723, 261), (725, 265), (726, 267), (727, 269), (728, 271), (730, 275), (731, 277), (734, 283), (735, 285), (736, 287), (4021, 417), (4024, 391), (3926, 374), (1249, 377), (1250, 379), (1251, 381), (1252, 383), (1253, 385), (1254, 387), (1255, 389), (1257, 393), (1258, 395), (1259, 397), (1260, 399), (1261, 401), (1262, 403), (1263, 405), (1264, 407), (1265, 409), (1266, 411), (1268, 415), (1270, 419), (1271, 421), (1272, 423), (1273, 425), (1274, 427), (1275, 429), (1276, 431), (3975, 448), (1494, 451), (1495, 453), (1496, 455), (1497, 457), (1498, 459), (1499, 461), (1500, 463), (1501, 465), (1502, 467), (1503, 469), (1504, 471), (1505, 473), (1506, 475), (1507, 477), (1508, 479), (1509, 481), (1510, 483), (1511, 485), (1512, 487), (1513, 489), (1514, 491), (1515, 493), (1518, 499), (1519, 501), (1520, 503), (3978, 522), (1699, 525), (1700, 527), (1701, 529), (1702, 531), (1703, 533), (1704, 535), (1705, 537), (1706, 539), (1707, 541), (1708, 543), (1709, 545), (1710, 547), (1711, 549), (1712, 551), (1713, 553), (1714, 555), (1716, 559), (1717, 561), (1718, 563), (1719, 565), (1720, 567), (1721, 569), (1722, 571), (1723, 573), (4030, 702), (4006, 596), (2064, 673), (2095, 709), (2097, 713), (2098, 715), (2099, 717), (4027, 0)],
  [(3995, 701), (1983, 653), (2024, 671), (2025, 673), (2026, 675), (2027, 677), (2028, 679), (2029, 681), (2030, 683), (2031, 685), (2032, 687), (2033, 689), (2034, 691), (2035, 693), (2036, 695), (2037, 697), (2038, 699), (2039, 703), (2040, 705), (2041, 717), (2042, 719), (3528, 0)],
  [(3995, 701), (1981, 653), (1986, 671), (1987, 673), (1988, 675), (1989, 677), (1990, 679), (1991, 681), (1992, 683), (1993, 685), (1994, 687), (1995, 689), (1996, 691), (1997, 693), (1998, 695), (1999, 697), (2000, 699), (2001, 703), (2002, 705), (2003, 717), (2004, 719), (3528, 0)],
  [(4001, 413), (1228, 375), (1236, 391), (1237, 393), (1238, 395), (1239, 397), (1240, 399), (1241, 401), (1242, 403), (1243, 405), (1244, 407), (1245, 409), (1246, 411), (1248, 417), (3915, 0)],
  [(3995, 701), (1982, 653), (2005, 671), (2006, 673), (2007, 675), (2008, 677), (2009, 679), (2010, 681), (2011, 683), (2012, 685), (2013, 687), (2014, 689), (2015, 691), (2016, 693), (2017, 695), (2018, 697), (2019, 699), (2020, 703), (2021, 705), (2022, 717), (2023, 719), (3528, 0)],
  [(969, 291), (970, 301), (971, 303), (972, 305), (973, 307), (974, 309), (975, 311), (976, 313), (977, 315), (978, 317), (979, 319), (980, 321), (981, 323), (982, 325), (983, 327), (984, 329), (985, 331), (986, 333), (987, 335), (988, 337), (989, 339), (990, 341), (991, 343), (992, 345), (3569, 0)],
  [(3899, 1915), (3913, 1921), (3938, 1927), (4000, 1913), (2536, 1879), (2602, 1923), (3893, 0)],
  [(3830, 1917), (3852, 1919), (3899, 1915), (3913, 1921), (3938, 1927), (4000, 1913), (4023, 1937), (4031, 1935), (2559, 1879), (2587, 1881), (2742, 1923), (2757, 1939), (3542, 0)],
  [(2124, 723), (2148, 745), (2149, 747), (2150, 749), (2151, 751), (2152, 753), (2153, 755), (2154, 757), (2155, 759), (2156, 761), (2157, 763), (2158, 765), (2159, 767), (2160, 769), (2161, 771), (2162, 775), (2163, 777), (3616, 0)]
]

def hintsAtPart21 : Array (List (ℕ × ℕ)) := #[
  [(3703, 2583), (3188, 2091), (3247, 2141), (3251, 2151), (3612, 0)],
  [(3703, 2583), (3744, 2021), (3757, 863), (3758, 2071), (3765, 2213), (3761, 2101), (3689, 2015), (3739, 2005), (3694, 2117), (3743, 2076), (3700, 1969), (3155, 2081), (3695, 0)],
  [(3625, 1871), (3632, 1853), (3633, 1867), (3634, 1869), (3715, 1825), (3716, 2041), (3726, 845), (3744, 2021), (3757, 863), (3758, 2071), (3689, 2015), (4044, 2078), (3700, 1969), (3144, 2069), (3154, 2077), (3158, 2085), (3159, 2087), (3574, 2002), (3056, 2007), (3057, 2009), (3058, 2011), (3609, 0)],
  [(2773, 1947), (2980, 1987), (2981, 1989), (2982, 1991), (2983, 1993), (2984, 1997), (2985, 2003), (2987, 2007), (2988, 2009), (2989, 2011), (3558, 0)],
  [(3038, 1997), (3684, 0)],
  [(3004, 1985), (3013, 1987), (3752, 0)],
  [(3689, 2015), (3728, 2013), (3739, 2005), (3746, 1973), (3747, 1975), (3751, 1971), (4047, 1993), (4048, 1997), (3570, 1946), (3677, 1987), (2775, 1985), (3755, 0)],
  [(4049, 2006), (3007, 1985), (3016, 1987), (3041, 1993), (3756, 0)],
  [(3008, 1985), (3017, 1987), (3042, 1993), (3745, 0)],
  [(3625, 1871), (3632, 1853), (3633, 1867), (3634, 1869), (3689, 2015), (3728, 2013), (3739, 2005), (4051, 2009), (3700, 1969), (4046, 1981), (4050, 2010), (2940, 1971), (2953, 1973), (2961, 1975), (2969, 1977), (2977, 1979), (2997, 1983), (3009, 1985), (3018, 1987), (3026, 1989), (3034, 1991), (3043, 1993), (3574, 0)],
  [(3689, 2015), (3728, 2013), (3739, 2005), (4052, 2002), (4046, 1981), (2936, 1971), (2949, 1973), (2957, 1975), (2965, 1977), (2973, 1979), (2993, 1983), (3005, 1985), (3014, 1987), (3022, 1989), (3030, 1991), (3039, 1993), (4045, 0)],
  [(3703, 2583), (2762, 1947), (2844, 1983), (2845, 1985), (2846, 1987), (2847, 1989), (2848, 1991), (2849, 1993), (2851, 1997), (2852, 2003), (2853, 2005), (2854, 2007), (3567, 0)],
  [(2765, 1947), (2895, 1997), (2898, 2007), (2900, 2011), (3558, 0)],
  [(2761, 1947), (2836, 1997), (3558, 0)],
  [(2759, 1953), (2763, 1961), (2764, 1963), (4052, 0)],
  [(3689, 2015), (3728, 2013), (4055, 1965), (4056, 1957), (4057, 1947), (3558, 1996), (2805, 1953), (2866, 1961), (2881, 1963), (3756, 0)],
  [(3689, 2015), (3728, 2013), (4058, 2006), (4055, 1965), (2808, 1953), (2839, 1957), (2869, 1961), (2884, 1963), (3756, 0)],
  [(3689, 2015), (3728, 2013), (4059, 2010), (4055, 1965), (2810, 1953), (2841, 1957), (2871, 1961), (2886, 1963), (4052, 0)],
  [(2809, 1953), (2840, 1957), (2870, 1961), (2885, 1963), (2899, 1965), (3745, 0)],
  [(2798, 1983), (2801, 1989), (2802, 1991), (2807, 2005), (2809, 2009), (4060, 0)]
]

def hintsAtPart22 : Array (List (ℕ × ℕ)) := #[
  [(3689, 2015), (3728, 2013), (4061, 2009), (4062, 1953), (4055, 1965), (4060, 1982), (2829, 1957), (2859, 1961), (2874, 1963), (4052, 0)],
  [(4062, 1953), (4063, 2004), (2868, 1961), (2883, 1963), (3739, 0)],
  [(2862, 1961), (2877, 1963), (4052, 0)],
  [(3029, 1997), (3031, 2005), (3034, 2011), (3754, 0)],
  [(2832, 1957), (2891, 1965), (4065, 0)],
  [(3689, 2015), (3728, 2013), (4061, 2009), (4062, 1953), (4066, 1991), (4067, 1989), (4063, 2004), (2838, 1957), (2897, 1965), (4064, 0)],
  [(2799, 1953), (2830, 1957), (2860, 1961), (2875, 1963), (2889, 1965), (4052, 0)],
  [(3033, 2009), (4066, 0)],
  [(2776, 1947), (2785, 1951), (2800, 1953), (2816, 1955), (2831, 1957), (2846, 1959), (2861, 1961), (2876, 1963), (2890, 1965), (2903, 1967), (3012, 1995), (3013, 1997), (3014, 2003), (3015, 2005), (3016, 2007), (3017, 2009), (3018, 2011), (3019, 2013), (3020, 2015), (3570, 0)],
  [(4071, 1987), (4069, 1985), (4068, 0)],
  [(3830, 1917), (3852, 1919), (3879, 1909), (3899, 1915), (3913, 1921), (3927, 351), (3938, 1927), (3969, 1889), (3976, 347), (3999, 279), (4000, 1913), (4001, 413), (4020, 1823), (4022, 281), (4023, 1937), (4025, 787), (4031, 1935), (4035, 665), (4036, 657), (4037, 369), (4038, 661), (4039, 289), (4040, 1883), (4041, 1931), (4042, 727), (2123, 721), (2178, 731), (2193, 735), (2208, 739), (1877, 587), (1898, 591), (1922, 605), (3878, 1923), (4033, 300), (4034, 670), (3828, 1911), (3880, 1929), (3882, 1880), (3888, 1891), (1025, 303), (1026, 305), (1027, 307), (1028, 309), (1029, 311), (1030, 313), (1031, 315), (1032, 317), (1033, 319), (1034, 321), (1035, 323), (1036, 325), (1037, 327), (1038, 329), (1039, 331), (1040, 333), (1041, 335), (1042, 337), (1043, 339), (1044, 343), (1045, 345), (1047, 349), (1050, 355), (1051, 357), (1052, 359), (2043, 673), (2057, 703), (3816, 1903), (3844, 1907), (2566, 1887), (2569, 1893), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2575, 1905), (2591, 1939), (2592, 1941), (2593, 1943), (3901, 249), (3947, 263), (3952, 255), (3957, 231), (4032, 273), (3956, 226), (707, 229), (709, 233), (710, 235), (711, 237), (712, 239), (713, 241), (714, 243), (715, 245), (716, 247), (718, 251), (719, 253), (721, 257), (722, 259), (723, 261), (725, 265), (726, 267), (727, 269), (731, 277), (734, 283), (735, 285), (736, 287), (4021, 417), (4024, 391), (3926, 374), (1249, 377), (1250, 379), (1251, 381), (1252, 383), (1253, 385), (1254, 387), (1255, 389), (1257, 393), (1258, 395), (1259, 397), (1260, 399), (1261, 401), (1262, 403), (1263, 405), (1264, 407), (1265, 409), (1266, 411), (1268, 415), (1271, 421), (1272, 423), (1273, 425), (3975, 448), (1494, 451), (1495, 453), (1496, 455), (1497, 457), (1498, 459), (1499, 461), (1500, 463), (1501, 465), (1502, 467), (1503, 469), (1504, 471), (1505, 473), (1506, 475), (1507, 477), (1508, 479), (1509, 481), (1510, 483), (1511, 485), (1512, 487), (1513, 489), (1514, 491), (1515, 493), (1518, 499), (1519, 501), (1520, 503), (3978, 522), (1699, 525), (1701, 529), (1702, 531), (4018, 0)],
  [(3715, 1825), (3830, 1917), (3852, 1919), (3867, 439), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3927, 351), (3930, 513), (3931, 557), (3935, 443), (3938, 1927), (3966, 577), (3967, 583), (3968, 517), (3969, 1889), (3973, 433), (3976, 347), (3995, 701), (3999, 279), (4000, 1913), (4001, 413), (4020, 1823), (4022, 281), (4023, 1937), (4025, 787), (4031, 1935), (4035, 665), (4036, 657), (4037, 369), (4038, 661), (4039, 289), (4040, 1883), (4041, 1931), (4042, 727), (1877, 587), (1898, 591), (1919, 599), (1920, 601), (1921, 603), (1922, 605), (1923, 607), (1924, 609), (1925, 611), (1926, 613), (1927, 615), (1928, 617), (1929, 619), (1930, 621), (1931, 623), (1932, 625), (1933, 627), (1934, 631), (1935, 633), (1936, 635), (1937, 637), (1938, 639), (1939, 641), (1940, 643), (1941, 645), (1942, 647), (3649, 819), (3878, 1923), (4033, 300), (4034, 670), (3828, 1911), (3880, 1929), (3882, 1880), (3888, 1891), (1025, 303), (1026, 305), (1027, 307), (1028, 309), (1029, 311), (1030, 313), (1031, 315), (1032, 317), (1033, 319), (1034, 321), (1035, 323), (1036, 325), (1037, 327), (1038, 329), (1039, 331), (1040, 333), (1041, 335), (1042, 337), (1043, 339), (1044, 343), (1045, 345), (1047, 349), (1050, 355), (1051, 357), (1052, 359), (2043, 673), (2044, 675), (2045, 679), (2046, 681), (2047, 683), (2048, 685), (2049, 687), (2050, 689), (2051, 691), (2052, 693), (2053, 695), (2054, 697), (2055, 699), (2057, 703), (2058, 705), (2059, 707), (2060, 709), (2061, 711), (2062, 713), (3816, 1903), (3844, 1907), (2566, 1887), (2569, 1893), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2575, 1905), (2591, 1939), (2592, 1941), (2593, 1943), (3901, 249), (3947, 263), (3952, 255), (3957, 231), (4032, 273), (3956, 226), (707, 229), (709, 233), (710, 235), (711, 237), (712, 239), (713, 241), (714, 243), (715, 245), (716, 247), (718, 251), (719, 253), (721, 257), (722, 259), (723, 261), (725, 265), (726, 267), (727, 269), (728, 271), (730, 275), (731, 277), (734, 283), (735, 285), (736, 287), (4021, 417), (4024, 391), (3926, 374), (1249, 377), (1250, 379), (1251, 381), (1253, 385), (1254, 387), (1255, 389), (1257, 393), (1258, 395), (1259, 397), (1260, 399), (1261, 401), (1262, 403), (1263, 405), (1264, 407), (1265, 409), (1266, 411), (1268, 415), (1270, 419), (1271, 421), (1272, 423), (1273, 425), (3975, 448), (1494, 451), (1495, 453), (1496, 455), (1497, 457), (1498, 459), (1499, 461), (1500, 463), (1501, 465), (1502, 467), (1503, 469), (1504, 471), (1505, 473), (1506, 475), (1507, 477), (1508, 479), (1509, 481), (1510, 483), (1511, 485), (1512, 487), (1513, 489), (1514, 491), (1515, 493), (1518, 499), (1519, 501), (1520, 503), (3978, 522), (1699, 525), (1701, 529), (1702, 531), (1704, 535), (1705, 537), (1706, 539), (1707, 541), (1708, 543), (1709, 545), (1710, 547), (1711, 549), (1712, 551), (1713, 553), (1714, 555), (1716, 559), (1717, 561), (1718, 563), (1719, 565), (1720, 567), (1721, 569), (4011, 745), (4073, 777), (4015, 774), (2122, 721), (2177, 731), (2192, 735), (2207, 739), (3607, 0)],
  [(4074, 790), (2147, 723), (2230, 745), (2262, 751), (2265, 753), (2268, 755), (2271, 757), (2274, 759), (2277, 761), (2280, 763), (2283, 765), (2286, 767), (2289, 769), (2292, 771), (2299, 775), (2302, 777), (3616, 0)],
  [(3632, 1853), (3715, 1825), (4012, 1827), (4020, 1823), (4075, 788), (2146, 723), (2229, 745), (2261, 751), (2264, 753), (2267, 755), (2270, 757), (2273, 759), (2276, 761), (2279, 763), (2293, 773), (2298, 775), (2301, 777), (3606, 0)],
  [(4012, 1827), (4020, 1823), (4076, 748), (2129, 723), (2210, 745), (2253, 775), (2254, 777), (2258, 789), (4003, 0)],
  [(3830, 1917), (3852, 1919), (3879, 1909), (3899, 1915), (3913, 1921), (3927, 351), (3938, 1927), (3969, 1889), (3976, 347), (3999, 279), (4000, 1913), (4001, 413), (4020, 1823), (4022, 281), (4023, 1937), (4031, 1935), (4035, 665), (4036, 657), (4037, 369), (4038, 661), (4039, 289), (4040, 1883), (4041, 1931), (3878, 1923), (4033, 300), (4034, 670), (3828, 1911), (3880, 1929), (3882, 1880), (3888, 1891), (1025, 303), (1026, 305), (1027, 307), (1028, 309), (1029, 311), (1030, 313), (1031, 315), (1032, 317), (1033, 319), (1034, 321), (1035, 323), (1036, 325), (1037, 327), (1038, 329), (1039, 331), (1040, 333), (1041, 335), (1042, 337), (1043, 339), (1044, 343), (1045, 345), (1047, 349), (1050, 355), (1051, 357), (1052, 359), (2043, 673), (2044, 675), (3816, 1903), (3844, 1907), (2566, 1887), (2569, 1893), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2575, 1905), (2591, 1939), (2592, 1941), (2593, 1943), (3901, 249), (3947, 263), (3952, 255), (3957, 231), (4032, 273), (3956, 226), (707, 229), (709, 233), (710, 235), (711, 237), (712, 239), (713, 241), (714, 243), (715, 245), (716, 247), (718, 251), (719, 253), (721, 257), (722, 259), (723, 261), (725, 265), (726, 267), (727, 269), (728, 271), (730, 275), (731, 277), (734, 283), (735, 285), (736, 287), (4021, 417), (4024, 391), (3926, 374), (1249, 377), (1250, 379), (1251, 381), (1252, 383), (1253, 385), (1254, 387), (1255, 389), (1257, 393), (1258, 395), (1259, 397), (1260, 399), (1261, 401), (1262, 403), (1263, 405), (1264, 407), (1265, 409), (1266, 411), (1268, 415), (1270, 419), (1271, 421), (1272, 423), (1273, 425), (1274, 427), (1275, 429), (1276, 431), (3975, 448), (1494, 451), (1495, 453), (1496, 455), (1497, 457), (1498, 459), (1499, 461), (1500, 463), (1501, 465), (1502, 467), (1503, 469), (1504, 471), (1505, 473), (1506, 475), (1507, 477), (1508, 479), (1509, 481), (1510, 483), (1511, 485), (1512, 487), (1513, 489), (1514, 491), (1515, 493), (1518, 499), (1519, 501), (1520, 503), (3978, 522), (1699, 525), (1700, 527), (1701, 529), (1702, 531), (1703, 533), (1704, 535), (1705, 537), (1706, 539), (1707, 541), (1708, 543), (1709, 545), (1710, 547), (1711, 549), (1712, 551), (1713, 553), (1716, 559), (1717, 561), (1718, 563), (1719, 565), (1720, 567), (1721, 569), (1722, 571), (1723, 573), (4006, 596), (1877, 587), (1898, 591), (1919, 599), (1922, 605), (1923, 607), (1924, 609), (1925, 611), (1926, 613), (1927, 615), (1928, 617), (1929, 619), (1930, 621), (1931, 623), (1932, 625), (1933, 627), (1934, 631), (1935, 633), (1936, 635), (1937, 637), (1938, 639), (1939, 641), (1940, 643), (1941, 645), (1942, 647), (4077, 746), (2243, 775), (2244, 777), (2250, 789), (4016, 0)],
  [(13, 5), (70, 11), (86, 15), (99, 17), (109, 19), (115, 21), (126, 23), (138, 25), (144, 27), (156, 29), (187, 37), (194, 39), (202, 41), (208, 43), (215, 45), (221, 47), (227, 49), (235, 51), (242, 55), (3547, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (3899, 1915), (3913, 1921), (3938, 1927), (3969, 1889), (4000, 1913), (4041, 1931), (32, 9), (60, 11), (217, 53), (218, 61), (219, 63), (220, 65), (221, 69), (222, 71), (3553, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (3899, 1915), (3913, 1921), (3938, 1927), (3969, 1889), (4000, 1913), (4041, 1931), (238, 53), (245, 63), (3553, 0)],
  [(11, 5), (74, 13), (161, 31), (168, 33), (178, 35), (199, 41), (206, 43), (213, 45), (225, 49), (232, 51), (3547, 0)]
]

def hintsAtPart23 : Array (List (ℕ × ℕ)) := #[
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (3899, 1915), (3913, 1921), (3938, 1927), (3969, 1889), (4000, 1913), (4041, 1931), (4080, 47), (4081, 57), (4082, 63), (3553, 52), (9, 5), (72, 13), (159, 31), (166, 33), (175, 35), (196, 41), (204, 43), (210, 45), (223, 49), (229, 51), (3547, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3899, 1915), (3913, 1921), (4000, 1913), (4023, 1937), (4031, 1935), (4040, 1883), (4041, 1931), (25, 31), (26, 33), (27, 35), (34, 53), (36, 57), (3538, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3899, 1915), (3913, 1921), (4000, 1913), (4023, 1937), (4031, 1935), (4040, 1883), (4041, 1931), (53, 31), (54, 33), (64, 57), (3784, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (3899, 1915), (3913, 1921), (3938, 1927), (3969, 1889), (4000, 1913), (4041, 1931), (4083, 22), (120, 53), (123, 63), (3553, 0)],
  [(21, 23), (4084, 0)],
  [(4085, 11), (4087, 9), (4081, 57), (4086, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (3899, 1915), (3913, 1921), (4000, 1913), (4023, 1937), (4031, 1935), (4041, 1931), (4088, 38), (29, 9), (57, 11), (117, 23), (158, 31), (165, 33), (172, 35), (189, 53), (190, 57), (3539, 0)],
  [(3833, 1885), (3879, 1909), (3969, 1889), (4000, 1913), (18, 9), (46, 11), (88, 43), (89, 45), (90, 49), (91, 51), (92, 53), (93, 57), (94, 59), (96, 63), (98, 67), (3546, 0)],
  [(3833, 1885), (3879, 1909), (3969, 1889), (4000, 1913), (128, 43), (129, 45), (130, 49), (131, 51), (132, 53), (133, 59), (135, 63), (137, 67), (3546, 0)],
  [(83, 15), (106, 19), (113, 21), (123, 23), (192, 39), (4082, 0)],
  [(48, 21), (57, 39), (4085, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (3899, 1915), (3913, 1921), (3938, 1927), (3969, 1889), (4000, 1913), (4041, 1931), (35, 9), (63, 11), (237, 53), (239, 61), (240, 63), (241, 65), (242, 69), (243, 71), (3553, 0)],
  [(12, 5), (40, 9), (68, 11), (75, 13), (84, 15), (97, 17), (107, 19), (114, 21), (124, 23), (136, 25), (143, 27), (154, 29), (162, 31), (169, 33), (179, 35), (186, 37), (193, 39), (200, 41), (207, 43), (214, 45), (220, 47), (226, 49), (233, 51), (241, 55), (246, 57), (3547, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (3899, 1915), (3913, 1921), (3938, 1927), (3969, 1889), (4000, 1913), (4041, 1931), (4095, 65), (4080, 47), (4090, 17), (4091, 25), (4092, 63), (3553, 52), (80, 15), (103, 19), (111, 21), (189, 39), (4086, 0)],
  [(3913, 1921), (4023, 1937), (4031, 1935), (4040, 1883), (4041, 1931), (2558, 1879), (2741, 1923), (3880, 0)],
  [(3913, 1921), (3938, 1927), (4000, 1913), (4023, 1937), (4031, 1935), (4040, 1883), (4041, 1931), (2541, 1879), (2569, 1881), (2649, 1923), (3882, 0)],
  [(42, 9), (76, 13), (163, 31), (170, 33), (181, 35), (247, 57), (4079, 0)],
  [(3879, 1909), (3913, 1921), (4000, 1913), (4023, 1937), (4031, 1935), (4040, 1883), (4041, 1931), (2556, 1879), (3878, 0)],
  [(3833, 1885), (3879, 1909), (3969, 1889), (4000, 1913), (4095, 65), (4098, 1893), (4099, 69), (146, 43), (147, 45), (148, 49), (149, 51), (150, 53), (151, 59), (153, 63), (155, 67), (3546, 0)],
  [(4097, 1929), (4098, 1893), (4099, 69), (4100, 1923), (140, 27), (150, 29), (183, 37), (237, 55), (4096, 0)]
]

def hintsAtPart24 : Array (List (ℕ × ℕ)) := #[
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (3899, 1915), (3913, 1921), (3938, 1927), (3969, 1889), (4000, 1913), (4041, 1931), (4095, 65), (4097, 1929), (4098, 1893), (4099, 69), (4100, 1923), (4102, 53), (3778, 47), (4094, 55), (3553, 62), (4090, 17), (4091, 25), (4101, 29), (142, 27), (185, 37), (4092, 0)],
  [(2387, 819), (2388, 821), (2389, 823), (2390, 825), (2391, 827), (2392, 829), (2393, 831), (2394, 833), (2395, 835), (2396, 837), (2397, 839), (2398, 841), (2399, 843), (2402, 861), (4010, 0)],
  [(3726, 845), (3830, 1917), (3852, 1919), (3853, 497), (3854, 495), (3867, 439), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3919, 353), (3927, 351), (3930, 513), (3931, 557), (3935, 443), (3938, 1927), (3966, 577), (3967, 583), (3968, 517), (3973, 433), (3976, 347), (3995, 701), (3996, 801), (3997, 805), (4000, 1913), (4001, 413), (4009, 809), (4023, 1937), (4025, 787), (4031, 1935), (4035, 665), (4036, 657), (4037, 369), (4038, 661), (4039, 289), (4040, 1883), (4041, 1931), (4042, 727), (4097, 1929), (4100, 1923), (4104, 813), (2109, 721), (2165, 731), (2180, 735), (2195, 739), (2231, 749), (2232, 751), (2233, 753), (2234, 755), (2235, 757), (2236, 759), (2237, 761), (2238, 763), (2239, 765), (2240, 767), (2241, 769), (2242, 771), (2244, 777), (2245, 779), (2246, 781), (2247, 783), (2248, 785), (2250, 789), (2251, 791), (4033, 300), (4034, 670), (3882, 1880), (1025, 303), (1027, 307), (1029, 311), (1032, 317), (1033, 319), (1034, 321), (1035, 323), (1036, 325), (1037, 327), (1038, 329), (1039, 331), (1040, 333), (1041, 335), (1042, 337), (1043, 339), (1044, 343), (1045, 345), (1047, 349), (1050, 355), (1051, 357), (1052, 359), (2043, 673), (2044, 675), (2588, 1933), (2591, 1939), (2592, 1941), (2593, 1943), (3608, 0)],
  [(4104, 813), (4075, 788), (2146, 723), (2229, 745), (2261, 751), (2264, 753), (2267, 755), (2270, 757), (2273, 759), (2276, 761), (2279, 763), (2282, 765), (2285, 767), (2288, 769), (2291, 771), (2301, 777), (3616, 0)],
  [(4020, 1823), (4023, 1937), (4031, 1935), (4035, 665), (4036, 657), (4037, 369), (4038, 661), (4039, 289), (4040, 1883), (4041, 1931), (4104, 813), (1877, 587), (1898, 591), (1919, 599), (1922, 605), (1923, 607), (1924, 609), (1925, 611), (1926, 613), (1927, 615), (1928, 617), (1929, 619), (1930, 621), (1931, 623), (1932, 625), (1933, 627), (1934, 631), (1935, 633), (1936, 635), (1937, 637), (1938, 639), (1939, 641), (1940, 643), (1941, 645), (1942, 647), (4033, 300), (4034, 670), (4105, 747), (1025, 303), (1027, 307), (1029, 311), (1032, 317), (1033, 319), (1034, 321), (1035, 323), (1036, 325), (1037, 327), (1038, 329), (1039, 331), (1040, 333), (1041, 335), (1042, 337), (1043, 339), (1044, 343), (1045, 345), (1047, 349), (1050, 355), (1051, 357), (1052, 359), (2043, 673), (2044, 675), (4106, 748), (2252, 763), (2254, 777), (2258, 789), (4014, 0)],
  [(4104, 813), (4107, 774), (2243, 747), (2253, 749), (2298, 789), (4075, 0)],
  [(2107, 723), (2108, 745), (2109, 747), (2110, 749), (2111, 751), (2112, 753), (2113, 755), (2114, 757), (2115, 759), (2116, 761), (2117, 763), (2118, 765), (2119, 767), (2120, 769), (2121, 771), (2122, 775), (2123, 777), (3616, 0)],
  [(2166, 751), (2167, 753), (2168, 755), (2169, 757), (2170, 759), (2171, 761), (2172, 763), (2173, 765), (2174, 767), (2175, 769), (2176, 771), (3616, 0)],
  [(3830, 1917), (3852, 1919), (3867, 439), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3927, 351), (3930, 513), (3931, 557), (3935, 443), (3938, 1927), (3966, 577), (3967, 583), (3968, 517), (3969, 1889), (3973, 433), (3976, 347), (3995, 701), (3999, 279), (4000, 1913), (4001, 413), (4022, 281), (4023, 1937), (4025, 787), (4031, 1935), (4035, 665), (4036, 657), (4037, 369), (4038, 661), (4039, 289), (4040, 1883), (4041, 1931), (4042, 727), (4097, 1929), (4098, 1893), (4100, 1923), (4109, 721), (2190, 735), (2205, 739), (4033, 300), (4034, 670), (3828, 1911), (3882, 1880), (3888, 1891), (1025, 303), (1026, 305), (1027, 307), (1028, 309), (1029, 311), (1030, 313), (1031, 315), (1032, 317), (1033, 319), (1034, 321), (1035, 323), (1036, 325), (1037, 327), (1038, 329), (1039, 331), (1040, 333), (1041, 335), (1042, 337), (1043, 339), (1044, 343), (1045, 345), (1047, 349), (1050, 355), (1051, 357), (1052, 359), (2045, 679), (2046, 681), (2047, 683), (2048, 685), (2049, 687), (2050, 689), (2051, 691), (2052, 693), (2053, 695), (2054, 697), (2055, 699), (2057, 703), (2058, 705), (2059, 707), (2060, 709), (2061, 711), (2062, 713), (3816, 1903), (3844, 1907), (2566, 1887), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2575, 1905), (2591, 1939), (2592, 1941), (2593, 1943), (3901, 249), (3947, 263), (3952, 255), (3957, 231), (4032, 273), (3956, 226), (707, 229), (709, 233), (710, 235), (711, 237), (712, 239), (713, 241), (714, 243), (715, 245), (716, 247), (718, 251), (719, 253), (721, 257), (722, 259), (723, 261), (725, 265), (726, 267), (727, 269), (728, 271), (730, 275), (731, 277), (734, 283), (735, 285), (736, 287), (4021, 417), (4024, 391), (3926, 374), (1249, 377), (1250, 379), (1251, 381), (1252, 383), (1253, 385), (1254, 387), (1255, 389), (1257, 393), (1258, 395), (1259, 397), (1260, 399), (1261, 401), (1262, 403), (1263, 405), (1264, 407), (1265, 409), (1266, 411), (1268, 415), (1270, 419), (1271, 421), (1272, 423), (1273, 425), (1274, 427), (1275, 429), (1276, 431), (3975, 448), (1494, 451), (1495, 453), (1496, 455), (1497, 457), (1498, 459), (1499, 461), (1500, 463), (1501, 465), (1502, 467), (1503, 469), (1504, 471), (1505, 473), (1506, 475), (1507, 477), (1508, 479), (1509, 481), (1510, 483), (1511, 485), (1512, 487), (1513, 489), (1514, 491), (1515, 493), (1518, 499), (1519, 501), (1520, 503), (3978, 522), (1699, 525), (1700, 527), (1701, 529), (1702, 531), (1703, 533), (1704, 535), (1705, 537), (1706, 539), (1707, 541), (1708, 543), (1709, 545), (1710, 547), (1711, 549), (1712, 551), (1713, 553), (1714, 555), (1716, 559), (1717, 561), (1718, 563), (1719, 565), (1720, 567), (1721, 569), (1722, 571), (1723, 573), (4006, 596), (1877, 587), (1898, 591), (1919, 599), (1920, 601), (1921, 603), (1922, 605), (1940, 643), (1941, 645), (1942, 647), (3607, 0)],
  [(2126, 723), (2181, 751), (2182, 753), (2183, 755), (2184, 757), (2185, 759), (2186, 761), (2187, 763), (2188, 765), (2189, 767), (2191, 771), (3616, 0)],
  [(3830, 1917), (3852, 1919), (3867, 439), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3927, 351), (3930, 513), (3931, 557), (3935, 443), (3938, 1927), (3966, 577), (3967, 583), (3968, 517), (3969, 1889), (3973, 433), (3976, 347), (3995, 701), (3999, 279), (4000, 1913), (4001, 413), (4022, 281), (4023, 1937), (4025, 787), (4031, 1935), (4035, 665), (4036, 657), (4037, 369), (4038, 661), (4039, 289), (4040, 1883), (4041, 1931), (4042, 727), (4097, 1929), (4098, 1893), (4100, 1923), (4109, 721), (4111, 769), (4033, 300), (4034, 670), (3828, 1911), (3882, 1880), (3888, 1891), (4112, 735), (1025, 303), (1026, 305), (1027, 307), (1028, 309), (1029, 311), (1030, 313), (1031, 315), (1032, 317), (1033, 319), (1034, 321), (1035, 323), (1036, 325), (1037, 327), (1038, 329), (1039, 331), (1040, 333), (1041, 335), (1042, 337), (1043, 339), (1044, 343), (1045, 345), (1047, 349), (1050, 355), (1051, 357), (1052, 359), (2045, 679), (2046, 681), (2047, 683), (2048, 685), (2049, 687), (2050, 689), (2051, 691), (2052, 693), (2053, 695), (2054, 697), (2055, 699), (2057, 703), (2058, 705), (2059, 707), (2060, 709), (2061, 711), (2062, 713), (3816, 1903), (3844, 1907), (2566, 1887), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2575, 1905), (2591, 1939), (2592, 1941), (2593, 1943), (3901, 249), (3947, 263), (3952, 255), (3957, 231), (4032, 273), (3956, 226), (707, 229), (709, 233), (710, 235), (711, 237), (712, 239), (713, 241), (714, 243), (715, 245), (716, 247), (718, 251), (719, 253), (721, 257), (722, 259), (723, 261), (725, 265), (726, 267), (727, 269), (728, 271), (730, 275), (731, 277), (734, 283), (735, 285), (736, 287), (4021, 417), (4024, 391), (3926, 374), (1249, 377), (1250, 379), (1251, 381), (1252, 383), (1253, 385), (1254, 387), (1255, 389), (1257, 393), (1258, 395), (1259, 397), (1260, 399), (1261, 401), (1262, 403), (1263, 405), (1264, 407), (1265, 409), (1266, 411), (1268, 415), (1270, 419), (1271, 421), (1272, 423), (1273, 425), (1274, 427), (1275, 429), (1276, 431), (3975, 448), (1494, 451), (1495, 453), (1496, 455), (1497, 457), (1498, 459), (1499, 461), (1500, 463), (1501, 465), (1502, 467), (1503, 469), (1504, 471), (1505, 473), (1506, 475), (1507, 477), (1508, 479), (1509, 481), (1510, 483), (1511, 485), (1512, 487), (1513, 489), (1514, 491), (1515, 493), (1518, 499), (1519, 501), (1520, 503), (3978, 522), (1699, 525), (1700, 527), (1701, 529), (1702, 531), (1703, 533), (1704, 535), (1705, 537), (1706, 539), (1707, 541), (1708, 543), (1709, 545), (1710, 547), (1711, 549), (1712, 551), (1713, 553), (1714, 555), (1716, 559), (1717, 561), (1718, 563), (1719, 565), (1720, 567), (1721, 569), (1722, 571), (1723, 573), (4006, 596), (1877, 587), (1898, 591), (1919, 599), (1920, 601), (1921, 603), (1922, 605), (1940, 643), (1941, 645), (1942, 647), (3607, 738), (2127, 723), (2196, 751), (2197, 753), (2198, 755), (2199, 757), (2200, 759), (2201, 761), (2202, 763), (2203, 765), (2204, 767), (2206, 771), (3616, 0)],
  [(4113, 730), (2125, 723), (4110, 0)],
  [(3830, 1917), (3852, 1919), (3867, 439), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3927, 351), (3930, 513), (3931, 557), (3935, 443), (3938, 1927), (3966, 577), (3967, 583), (3968, 517), (3969, 1889), (3973, 433), (3976, 347), (3995, 701), (3999, 279), (4000, 1913), (4001, 413), (4022, 281), (4023, 1937), (4025, 787), (4031, 1935), (4035, 665), (4036, 657), (4037, 369), (4038, 661), (4039, 289), (4040, 1883), (4041, 1931), (4042, 727), (4097, 1929), (4098, 1893), (4100, 1923), (4109, 721), (4114, 776), (4033, 300), (4034, 670), (3828, 1911), (3882, 1880), (3888, 1891), (2178, 731), (2193, 735), (2208, 739), (1025, 303), (1026, 305), (1027, 307), (1028, 309), (1029, 311), (1030, 313), (1031, 315), (1032, 317), (1033, 319), (1034, 321), (1035, 323), (1036, 325), (1037, 327), (1038, 329), (1039, 331), (1040, 333), (1041, 335), (1042, 337), (1043, 339), (1044, 343), (1045, 345), (1047, 349), (1050, 355), (1051, 357), (1052, 359), (2045, 679), (2046, 681), (2047, 683), (2048, 685), (2049, 687), (2050, 689), (2051, 691), (2052, 693), (2053, 695), (2054, 697), (2055, 699), (2057, 703), (2058, 705), (2059, 707), (2060, 709), (2061, 711), (2062, 713), (3816, 1903), (3844, 1907), (2566, 1887), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2575, 1905), (2591, 1939), (2592, 1941), (2593, 1943), (3901, 249), (3947, 263), (3952, 255), (3957, 231), (4032, 273), (3956, 226), (707, 229), (709, 233), (710, 235), (711, 237), (712, 239), (713, 241), (714, 243), (715, 245), (716, 247), (718, 251), (719, 253), (721, 257), (722, 259), (723, 261), (725, 265), (726, 267), (727, 269), (728, 271), (730, 275), (731, 277), (734, 283), (735, 285), (736, 287), (4021, 417), (4024, 391), (3926, 374), (1249, 377), (1250, 379), (1251, 381), (1252, 383), (1253, 385), (1254, 387), (1255, 389), (1257, 393), (1258, 395), (1259, 397), (1260, 399), (1261, 401), (1262, 403), (1263, 405), (1264, 407), (1265, 409), (1266, 411), (1268, 415), (1270, 419), (1271, 421), (1272, 423), (1273, 425), (1274, 427), (1275, 429), (1276, 431), (3975, 448), (1494, 451), (1495, 453), (1496, 455), (1497, 457), (1498, 459), (1499, 461), (1500, 463), (1501, 465), (1502, 467), (1503, 469), (1504, 471), (1505, 473), (1506, 475), (1507, 477), (1508, 479), (1509, 481), (1510, 483), (1511, 485), (1512, 487), (1513, 489), (1514, 491), (1515, 493), (1518, 499), (1519, 501), (1520, 503), (3978, 522), (1699, 525), (1700, 527), (1701, 529), (1702, 531), (1703, 533), (1704, 535), (1705, 537), (1706, 539), (1707, 541), (1708, 543), (1709, 545), (1710, 547), (1711, 549), (1712, 551), (1713, 553), (1714, 555), (1716, 559), (1717, 561), (1718, 563), (1719, 565), (1720, 567), (1721, 569), (1722, 571), (1723, 573), (4006, 596), (1877, 587), (1898, 591), (1919, 599), (1920, 601), (1921, 603), (1922, 605), (1940, 643), (1941, 645), (1942, 647), (3607, 0)],
  [(2147, 723), (2230, 745), (2251, 747), (2259, 749), (2262, 751), (2265, 753), (2268, 755), (2271, 757), (2274, 759), (2277, 761), (2280, 763), (2283, 765), (2286, 767), (2289, 769), (2292, 771), (2299, 775), (2302, 777), (3616, 0)],
  [(4097, 1929), (4098, 1893), (4099, 69), (4100, 1923), (4103, 10), (4094, 55), (51, 27), (56, 37), (4093, 0)],
  [(4095, 65), (4097, 1929), (4098, 1893), (4099, 69), (4100, 1923), (4117, 56), (64, 11), (4081, 0)],
  [(4095, 65), (4097, 1929), (4098, 1893), (4099, 69), (4100, 1923), (4118, 8), (4094, 55), (17, 15), (18, 17), (19, 19), (20, 21), (22, 25), (23, 27), (24, 29), (28, 37), (4089, 0)],
  [(10, 5), (38, 9), (66, 11), (73, 13), (82, 15), (95, 17), (105, 19), (112, 21), (122, 23), (134, 25), (141, 27), (152, 29), (160, 31), (167, 33), (177, 35), (184, 37), (191, 39), (198, 41), (205, 43), (212, 45), (218, 47), (224, 49), (231, 51), (239, 55), (244, 57), (3547, 0)],
  [(3913, 1921), (3938, 1927), (4000, 1913), (4023, 1937), (4031, 1935), (4040, 1883), (4041, 1931), (4100, 1923), (2547, 1879), (2575, 1881), (3882, 0)],
  [(14, 5), (43, 9), (71, 11), (77, 13), (87, 15), (100, 17), (110, 19), (116, 21), (127, 23), (139, 25), (145, 27), (157, 29), (164, 31), (171, 33), (182, 35), (188, 37), (195, 39), (203, 41), (209, 43), (216, 45), (222, 47), (228, 49), (236, 51), (243, 55), (248, 57), (3547, 0)]
]

def hintsAtPart25 : Array (List (ℕ × ℕ)) := #[
  [(3879, 1909), (3913, 1921), (4000, 1913), (4023, 1937), (4040, 1883), (4041, 1931), (2548, 1879), (2672, 1911), (3844, 0)],
  [(4116, 791), (4115, 788), (2146, 723), (2261, 751), (2264, 753), (2267, 755), (2270, 757), (2273, 759), (2276, 761), (2279, 763), (2282, 765), (2285, 767), (2288, 769), (2291, 771), (2301, 777), (3616, 0)],
  [(2779, 1947), (2788, 1951), (2803, 1953), (2819, 1955), (2834, 1957), (2849, 1959), (2864, 1961), (2879, 1963), (2893, 1965), (2906, 1967), (3037, 1995), (3038, 1997), (3039, 2003), (3040, 2005), (3041, 2007), (3042, 2009), (3043, 2011), (3044, 2013), (3045, 2015), (3570, 0)],
  [(3625, 1871), (3632, 1853), (3633, 1867), (3634, 1869), (4071, 1987), (4125, 1993), (2758, 1951), (2759, 1953), (2760, 1955), (2761, 1957), (2762, 1959), (2763, 1961), (2764, 1963), (2765, 1965), (2766, 1967), (2767, 1969), (2768, 1971), (2769, 1973), (2770, 1975), (2771, 1977), (2772, 1979), (2773, 1981), (2774, 1983), (2775, 1985), (2777, 1989), (2778, 1991), (2780, 1995), (2781, 2003), (3574, 0)],
  [(4071, 1987), (4125, 1993), (2847, 1989), (2851, 1997), (2853, 2005), (2854, 2007), (2855, 2009), (2856, 2011), (3558, 0)],
  [(4071, 1987), (4125, 1993), (3689, 2015), (3728, 2013), (4126, 1947), (4127, 1959), (4072, 1966), (2904, 1989), (2908, 1997), (2910, 2005), (2911, 2007), (2912, 2009), (2913, 2011), (3558, 0)],
  [(3652, 141), (3654, 135), (3656, 139), (3657, 131), (3708, 143), (271, 73), (301, 79), (330, 81), (3562, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (3899, 1915), (3913, 1921), (3938, 1927), (3969, 1889), (4000, 1913), (4041, 1931), (4095, 65), (4097, 1929), (4098, 1893), (4099, 69), (4100, 1923), (4120, 61), (4121, 1905), (4122, 71), (4123, 1907), (3658, 78), (3778, 47), (4094, 55), (4103, 10), (282, 89), (283, 91), (284, 93), (285, 95), (286, 97), (290, 105), (291, 107), (293, 111), (294, 113), (296, 117), (297, 119), (299, 123), (300, 127), (1, 5), (44, 13), (48, 21), (51, 27), (53, 31), (54, 33), (56, 37), (57, 39), (58, 43), (59, 45), (61, 49), (65, 59), (3776, 0)],
  [(4095, 65), (4097, 1929), (4098, 1893), (4099, 69), (4100, 1923), (4120, 61), (4121, 1905), (4122, 71), (4123, 1907), (4130, 56), (64, 11), (4081, 0)],
  [(3830, 1917), (3833, 1885), (3852, 1919), (3879, 1909), (3899, 1915), (3913, 1921), (3938, 1927), (3969, 1889), (4000, 1913), (4023, 1937), (4031, 1935), (4040, 1883), (4041, 1931), (4095, 65), (4097, 1929), (4098, 1893), (4099, 69), (4100, 1923), (4120, 61), (4121, 1905), (4122, 71), (4123, 1907), (3658, 78), (3828, 1911), (3882, 1880), (3888, 1891), (282, 89), (283, 91), (284, 93), (285, 95), (286, 97), (290, 105), (291, 107), (293, 111), (294, 113), (296, 117), (297, 119), (299, 123), (300, 127), (3816, 1903), (2566, 1887), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2588, 1933), (2591, 1939), (3778, 47), (4094, 55), (4131, 8), (15, 11), (16, 13), (20, 21), (23, 27), (25, 31), (26, 33), (28, 37), (29, 39), (30, 43), (36, 57), (3783, 0)],
  [(4120, 61), (4121, 1905), (4122, 71), (4123, 1907), (2535, 1881), (2538, 1887), (2540, 1891), (2542, 1895), (2543, 1897), (2544, 1899), (2545, 1901), (2546, 1903), (2550, 1911), (2560, 1933), (2563, 1939), (4119, 0)],
  [(3708, 143), (3768, 2531), (4129, 129), (3304, 2527), (3327, 2529), (3388, 2535), (3407, 2537), (3425, 2539), (3442, 2541), (3459, 2543), (3478, 2545), (3494, 2547), (3505, 2549), (3513, 2551), (3516, 2553), (3517, 2555), (3518, 2557), (3519, 2559), (3665, 0)],
  [(3768, 2531), (4129, 129), (4133, 1879), (4132, 72), (249, 83), (250, 85), (252, 89), (266, 117), (267, 119), (270, 127), (273, 133), (275, 137), (4134, 2573), (3772, 2528), (3308, 2535), (3309, 2537), (3310, 2539), (3316, 2551), (3714, 0)],
  [(3768, 2531), (4135, 2526), (3284, 2533), (3285, 2535), (3286, 2537), (3287, 2539), (3288, 2541), (3293, 2551), (3294, 2553), (3295, 2555), (3296, 2557), (3297, 2559), (3298, 2561), (3299, 2563), (3300, 2565), (3301, 2567), (3302, 2569), (3303, 2571), (3304, 2573), (3534, 0)],
  [(4136, 2548), (3292, 2527), (3315, 2529), (3505, 2573), (3773, 0)],
  [(3703, 2583), (4071, 1987), (4125, 1993), (3487, 2559), (3488, 2561), (3489, 2563), (3490, 2565), (3491, 2567), (3492, 2569), (3493, 2571), (3494, 2573), (3496, 2577), (3497, 2579), (3498, 2581), (3567, 0)],
  [(3703, 2583), (4071, 1987), (4125, 1993), (3452, 2559), (3453, 2561), (3454, 2563), (3455, 2565), (3456, 2567), (3457, 2569), (3458, 2571), (3459, 2573), (3460, 2577), (3461, 2579), (3462, 2581), (3567, 0)],
  [(3998, 1821), (4020, 1823), (4104, 813), (4133, 1879), (2467, 1817), (2469, 1819), (2494, 1829), (2495, 1831), (2496, 1833), (2497, 1835), (2498, 1837), (2499, 1839), (2500, 1841), (2501, 1843), (2511, 1855), (2518, 1857), (3796, 555), (4078, 0)],
  [(3715, 1825), (3830, 1917), (3852, 1919), (3879, 1909), (3899, 1915), (3913, 1921), (3927, 351), (3938, 1927), (3969, 1889), (3976, 347), (3999, 279), (4000, 1913), (4001, 413), (4022, 281), (4023, 1937), (4031, 1935), (4037, 369), (4039, 289), (4040, 1883), (4041, 1931), (4097, 1929), (4098, 1893), (4100, 1923), (4121, 1905), (4123, 1907), (4133, 1879), (3649, 819), (3828, 1911), (3882, 1880), (3888, 1891), (4033, 300), (3816, 1903), (2566, 1887), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2591, 1939), (2592, 1941), (2593, 1943), (1025, 303), (1026, 305), (1027, 307), (1028, 309), (1029, 311), (1030, 313), (1031, 315), (1032, 317), (1033, 319), (1034, 321), (1035, 323), (1036, 325), (1037, 327), (1038, 329), (1039, 331), (1040, 333), (1041, 335), (1042, 337), (1043, 339), (1044, 343), (1045, 345), (1047, 349), (1050, 355), (1051, 357), (1052, 359), (3901, 249), (3947, 263), (3952, 255), (3957, 231), (4032, 273), (3956, 226), (707, 229), (709, 233), (710, 235), (711, 237), (712, 239), (713, 241), (714, 243), (715, 245), (716, 247), (718, 251), (719, 253), (721, 257), (722, 259), (723, 261), (725, 265), (726, 267), (727, 269), (728, 271), (730, 275), (731, 277), (734, 283), (735, 285), (736, 287), (4021, 417), (4024, 391), (3926, 374), (1249, 377), (1250, 379), (1251, 381), (1252, 383), (1253, 385), (1254, 387), (1255, 389), (1257, 393), (1258, 395), (1259, 397), (1260, 399), (1261, 401), (1262, 403), (1263, 405), (1264, 407), (1265, 409), (1266, 411), (1268, 415), (1270, 419), (1271, 421), (1272, 423), (1273, 425), (1274, 427), (1275, 429), (1276, 431), (3975, 448), (1494, 451), (1495, 453), (1496, 455), (1497, 457), (1498, 459), (1499, 461), (1500, 463), (1501, 465), (1502, 467), (1503, 469), (1504, 471), (1505, 473), (1506, 475), (1507, 477), (1508, 479), (1509, 481), (1510, 483), (1511, 485), (1512, 487), (1513, 489), (1514, 491), (1515, 493), (1518, 499), (1519, 501), (1520, 503), (3978, 522), (1699, 525), (1700, 527), (1701, 529), (1702, 531), (1703, 533), (1704, 535), (1705, 537), (1706, 539), (1707, 541), (1708, 543), (1709, 545), (1710, 547), (1711, 549), (1712, 551), (1713, 553), (1714, 555), (1716, 559), (1717, 561), (1718, 563), (1719, 565), (1720, 567), (1721, 569), (1722, 571), (1723, 573), (4108, 597), (4006, 0)],
  [(3648, 195), (4140, 1863), (4141, 1854), (2509, 1859), (2510, 1861), (2512, 1865), (3647, 0)]
]

def hintsAtPart26 : Array (List (ℕ × ℕ)) := #[
  [(3625, 1871), (3632, 1853), (3633, 1867), (3634, 1869), (4071, 1987), (4125, 1993), (4140, 1863), (4142, 1856), (2790, 1951), (2805, 1953), (2821, 1955), (2836, 1957), (2851, 1959), (2866, 1961), (2881, 1963), (2895, 1965), (2908, 1967), (2921, 1969), (2935, 1971), (2948, 1973), (2956, 1975), (2964, 1977), (2972, 1979), (2984, 1981), (2992, 1983), (3004, 1985), (3021, 1989), (3029, 1991), (3046, 1995), (3054, 2003), (2508, 1855), (2517, 1861), (2519, 1865), (3574, 0)],
  [(4140, 1863), (4142, 1856), (2508, 1855), (2517, 1861), (2519, 1865), (3689, 2015), (3728, 2013), (4128, 1990), (2905, 1967), (4070, 0)],
  [(3300, 2527), (3323, 2529), (3455, 2543), (3474, 2545), (3490, 2547), (3522, 2573), (3773, 0)],
  [(3768, 2531), (3282, 2527), (3308, 2535), (3309, 2537), (3310, 2539), (3311, 2541), (3312, 2543), (3313, 2545), (3314, 2547), (3315, 2549), (3316, 2551), (3317, 2553), (3320, 2559), (3327, 2573), (3719, 0)],
  [(3768, 2531), (3998, 1821), (4020, 1823), (4142, 1856), (4145, 2565), (4146, 2529), (2460, 1801), (2461, 1807), (2462, 1809), (2463, 1811), (2464, 1813), (2465, 1815), (2466, 1817), (2468, 1819), (2508, 1855), (3773, 2526), (3760, 2551), (3284, 2533), (3285, 2535), (3286, 2537), (3287, 2539), (3288, 2541), (3292, 2549), (3294, 2553), (3295, 2555), (3296, 2557), (3297, 2559), (3298, 2561), (3299, 2563), (3301, 2567), (3302, 2569), (3303, 2571), (3534, 0)],
  [(3703, 2583), (4071, 1987), (4125, 1993), (4143, 1997), (4145, 2565), (2760, 1947), (2814, 1983), (2815, 1985), (2817, 1989), (2818, 1991), (2820, 1995), (2822, 2003), (2823, 2005), (2824, 2007), (3567, 0)],
  [(3703, 2583), (4071, 1987), (4125, 1993), (4140, 1863), (4142, 1856), (4143, 1997), (4145, 2565), (4148, 1955), (2508, 1855), (2517, 1861), (2519, 1865), (4144, 1950), (4126, 1947), (2783, 1983), (2784, 1985), (2786, 1989), (2787, 1991), (2792, 2005), (2793, 2007), (3567, 0)],
  [(4143, 1997), (2780, 1947), (2789, 1951), (2804, 1953), (2820, 1955), (2835, 1957), (2850, 1959), (2865, 1961), (2880, 1963), (2894, 1965), (2907, 1967), (3047, 2003), (3048, 2005), (3049, 2007), (3050, 2009), (3051, 2011), (3052, 2013), (3053, 2015), (3571, 0)],
  [(3726, 845), (3830, 1917), (3852, 1919), (3853, 497), (3854, 495), (3867, 439), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3919, 353), (3927, 351), (3930, 513), (3931, 557), (3935, 443), (3938, 1927), (3966, 577), (3967, 583), (3968, 517), (3969, 1889), (3973, 433), (3976, 347), (3995, 701), (3996, 801), (3997, 805), (3999, 279), (4000, 1913), (4001, 413), (4009, 809), (4022, 281), (4023, 1937), (4025, 787), (4031, 1935), (4035, 665), (4036, 657), (4037, 369), (4038, 661), (4039, 289), (4040, 1883), (4041, 1931), (4042, 727), (4097, 1929), (4098, 1893), (4100, 1923), (4104, 813), (4109, 721), (4116, 791), (4121, 1905), (4123, 1907), (4133, 1879), (2164, 731), (2179, 735), (2194, 739), (2210, 749), (2211, 751), (2212, 753), (2213, 755), (2214, 757), (2215, 759), (2216, 761), (2217, 763), (2218, 765), (2219, 767), (2220, 769), (2221, 771), (2222, 775), (2223, 777), (2224, 779), (2225, 781), (2226, 783), (2227, 785), (2229, 789), (3828, 1911), (3882, 1880), (3888, 1891), (4033, 300), (4034, 670), (3816, 1903), (2566, 1887), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2588, 1933), (2591, 1939), (2592, 1941), (2593, 1943), (1025, 303), (1026, 305), (1027, 307), (1028, 309), (1029, 311), (1030, 313), (1031, 315), (1032, 317), (1033, 319), (1034, 321), (1035, 323), (1036, 325), (1037, 327), (1038, 329), (1039, 331), (1040, 333), (1041, 335), (1042, 337), (1043, 339), (1044, 343), (1045, 345), (1047, 349), (1050, 355), (1051, 357), (1052, 359), (2043, 673), (2044, 675), (3901, 249), (3947, 263), (3952, 255), (3957, 231), (4032, 273), (3956, 226), (707, 229), (709, 233), (710, 235), (711, 237), (712, 239), (713, 241), (714, 243), (715, 245), (716, 247), (718, 251), (719, 253), (721, 257), (722, 259), (723, 261), (725, 265), (726, 267), (727, 269), (728, 271), (730, 275), (731, 277), (734, 283), (735, 285), (736, 287), (4021, 417), (4024, 391), (3926, 374), (1249, 377), (1250, 379), (1251, 381), (1252, 383), (1253, 385), (1254, 387), (1255, 389), (1257, 393), (1258, 395), (1259, 397), (1260, 399), (1261, 401), (1262, 403), (1263, 405), (1264, 407), (1265, 409), (1266, 411), (1268, 415), (1270, 419), (1271, 421), (1272, 423), (1273, 425), (1274, 427), (1275, 429), (1276, 431), (3975, 448), (1494, 451), (1495, 453), (1496, 455), (1497, 457), (1498, 459), (1499, 461), (1500, 463), (1501, 465), (1502, 467), (1503, 469), (1504, 471), (1505, 473), (1506, 475), (1507, 477), (1508, 479), (1509, 481), (1510, 483), (1511, 485), (1512, 487), (1513, 489), (1514, 491), (1515, 493), (1518, 499), (1519, 501), (1520, 503), (3978, 522), (1699, 525), (1700, 527), (1701, 529), (1702, 531), (1703, 533), (1704, 535), (1705, 537), (1706, 539), (1707, 541), (1708, 543), (1709, 545), (1710, 547), (1711, 549), (1712, 551), (1713, 553), (1714, 555), (1716, 559), (1717, 561), (1718, 563), (1719, 565), (1720, 567), (1721, 569), (1722, 571), (1723, 573), (4006, 596), (1877, 587), (1898, 591), (1919, 599), (1922, 605), (1923, 607), (1924, 609), (1925, 611), (1926, 613), (1927, 615), (1928, 617), (1929, 619), (1930, 621), (1931, 623), (1932, 625), (1933, 627), (1934, 631), (1935, 633), (1936, 635), (1937, 637), (1938, 639), (1939, 641), (1940, 643), (1941, 645), (1942, 647), (3608, 0)],
  [(3830, 1917), (3852, 1919), (3867, 439), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3927, 351), (3930, 513), (3931, 557), (3935, 443), (3938, 1927), (3966, 577), (3967, 583), (3968, 517), (3969, 1889), (3973, 433), (3976, 347), (3995, 701), (3999, 279), (4000, 1913), (4001, 413), (4022, 281), (4023, 1937), (4025, 787), (4031, 1935), (4035, 665), (4036, 657), (4037, 369), (4038, 661), (4039, 289), (4040, 1883), (4041, 1931), (4042, 727), (4097, 1929), (4098, 1893), (4100, 1923), (4109, 721), (4116, 791), (4121, 1905), (4123, 1907), (4133, 1879), (3828, 1911), (3882, 1880), (3888, 1891), (4033, 300), (4034, 670), (4115, 774), (3816, 1903), (2566, 1887), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2591, 1939), (2592, 1941), (2593, 1943), (1025, 303), (1026, 305), (1027, 307), (1028, 309), (1029, 311), (1030, 313), (1031, 315), (1032, 317), (1033, 319), (1034, 321), (1035, 323), (1036, 325), (1037, 327), (1038, 329), (1039, 331), (1040, 333), (1041, 335), (1042, 337), (1043, 339), (1044, 343), (1045, 345), (1047, 349), (1050, 355), (1051, 357), (1052, 359), (2045, 679), (2046, 681), (2047, 683), (2048, 685), (2049, 687), (2050, 689), (2051, 691), (2052, 693), (2053, 695), (2054, 697), (2055, 699), (2057, 703), (2058, 705), (2059, 707), (2060, 709), (2061, 711), (2062, 713), (2177, 731), (2192, 735), (2207, 739), (3901, 249), (3947, 263), (3952, 255), (3957, 231), (4032, 273), (3956, 226), (707, 229), (709, 233), (710, 235), (711, 237), (712, 239), (713, 241), (714, 243), (715, 245), (716, 247), (718, 251), (719, 253), (721, 257), (722, 259), (723, 261), (725, 265), (726, 267), (727, 269), (728, 271), (730, 275), (731, 277), (734, 283), (735, 285), (736, 287), (4021, 417), (4024, 391), (3926, 374), (1249, 377), (1250, 379), (1251, 381), (1252, 383), (1253, 385), (1254, 387), (1255, 389), (1257, 393), (1258, 395), (1259, 397), (1260, 399), (1261, 401), (1262, 403), (1263, 405), (1264, 407), (1265, 409), (1266, 411), (1268, 415), (1270, 419), (1271, 421), (1272, 423), (1273, 425), (1274, 427), (1275, 429), (1276, 431), (3975, 448), (1494, 451), (1495, 453), (1496, 455), (1497, 457), (1498, 459), (1499, 461), (1500, 463), (1501, 465), (1502, 467), (1503, 469), (1504, 471), (1505, 473), (1506, 475), (1507, 477), (1508, 479), (1509, 481), (1510, 483), (1511, 485), (1512, 487), (1513, 489), (1514, 491), (1515, 493), (1518, 499), (1519, 501), (1520, 503), (3978, 522), (1699, 525), (1700, 527), (1701, 529), (1702, 531), (1703, 533), (1704, 535), (1705, 537), (1706, 539), (1707, 541), (1708, 543), (1709, 545), (1710, 547), (1711, 549), (1712, 551), (1713, 553), (1714, 555), (1716, 559), (1717, 561), (1718, 563), (1719, 565), (1720, 567), (1721, 569), (1722, 571), (1723, 573), (4006, 596), (1877, 587), (1898, 591), (1919, 599), (1920, 601), (1921, 603), (1922, 605), (1940, 643), (1941, 645), (1942, 647), (3607, 0)],
  [(3625, 1871), (3634, 1869), (3715, 1825), (3716, 2041), (3744, 2021), (3758, 2071), (4020, 1823), (4071, 1987), (4116, 791), (4125, 1993), (4142, 1856), (4143, 1997), (4150, 1995), (3102, 2039), (3158, 2085), (3159, 2087), (2508, 1855), (2516, 1859), (2517, 1861), (4144, 2002), (2806, 1953), (2837, 1957), (2852, 1959), (2867, 1961), (2882, 1963), (2896, 1965), (2936, 1971), (2949, 1973), (2957, 1975), (2965, 1977), (2973, 1979), (2985, 1981), (2993, 1983), (3005, 1985), (3022, 1989), (3030, 1991), (3056, 2007), (3057, 2009), (3058, 2011), (3617, 0)],
  [(3703, 2583), (3744, 2021), (3758, 2071), (3765, 2213), (3768, 2531), (3998, 1821), (4020, 1823), (4071, 1987), (4125, 1993), (4140, 1863), (4142, 1856), (4145, 2565), (4146, 2529), (4150, 1995), (3761, 2101), (4153, 2079), (3694, 2117), (2460, 1801), (2461, 1807), (2462, 1809), (2463, 1811), (2464, 1813), (2465, 1815), (2466, 1817), (2468, 1819), (2508, 1855), (2516, 1859), (2517, 1861), (2519, 1865), (3774, 2225), (4144, 2002), (3760, 2551), (3689, 2015), (2806, 1953), (2837, 1957), (2852, 1959), (2867, 1961), (2882, 1963), (2896, 1965), (2909, 1967), (2922, 1969), (2936, 1971), (2949, 1973), (2957, 1975), (2965, 1977), (2973, 1979), (2985, 1981), (2993, 1983), (3005, 1985), (3022, 1989), (3030, 1991), (3695, 2080), (3064, 2017), (3088, 2023), (3093, 2027), (3094, 2029), (3095, 2031), (3096, 2033), (3099, 2035), (3100, 2037), (3103, 2039), (3122, 2047), (3124, 2049), (3126, 2051), (3128, 2053), (3130, 2055), (3132, 2057), (3134, 2059), (3135, 2061), (3137, 2063), (3139, 2065), (3141, 2067), (3145, 2069), (3579, 0)],
  [(3703, 2583), (3744, 2021), (3758, 2071), (3765, 2213), (4071, 1987), (4125, 1993), (4140, 1863), (4142, 1856), (4146, 2529), (4150, 1995), (3761, 2101), (4154, 2076), (3694, 2117), (2508, 1855), (2516, 1859), (2517, 1861), (2519, 1865), (3774, 2225), (4144, 2002), (3154, 2079), (3155, 2081), (3689, 2015), (2806, 1953), (2837, 1957), (2852, 1959), (2867, 1961), (2882, 1963), (2896, 1965), (2909, 1967), (2922, 1969), (2936, 1971), (2949, 1973), (2957, 1975), (2965, 1977), (2973, 1979), (2985, 1981), (2993, 1983), (3005, 1985), (3022, 1989), (3030, 1991), (3695, 0)],
  [(3703, 2583), (3168, 2091), (3203, 2141), (3204, 2151), (3612, 0)],
  [(3703, 2583), (3175, 2091), (3220, 2141), (3221, 2151), (3612, 0)],
  [(3289, 2543), (3290, 2545), (3291, 2547), (3304, 2573), (4147, 0)],
  [(3632, 1853), (3715, 1825), (3768, 2531), (3998, 1821), (4020, 1823), (4142, 1856), (4146, 2529), (4158, 2527), (4147, 2546), (2460, 1801), (2461, 1807), (2462, 1809), (2463, 1811), (2464, 1813), (2465, 1815), (2466, 1817), (2468, 1819), (2508, 1855), (3281, 2525), (3356, 2533), (3375, 2535), (3394, 2537), (3412, 2539), (3429, 2541), (3495, 2575), (3584, 0)],
  [(3176, 2091), (3222, 2141), (3223, 2151), (3224, 2153), (3225, 2157), (3593, 0)],
  [(4150, 1995), (4158, 2527), (3204, 2107), (3213, 2113), (3221, 2121), (3223, 2123), (3239, 2137), (4159, 2544), (3355, 2533), (3374, 2535), (3393, 2537), (3411, 2539), (3428, 2541), (3468, 2553), (3469, 2555), (3470, 2557), (3471, 2559), (3472, 2561), (3473, 2563), (3475, 2567), (3476, 2569), (3477, 2571), (3479, 2577), (3480, 2579), (3483, 2585), (4148, 1955), (4149, 2002), (2791, 1951), (3055, 2005), (4155, 0)],
  [(3703, 2583), (3171, 2091), (3212, 2141), (3612, 0)]
]

def hintsAtPart27 : Array (List (ℕ × ℕ)) := #[
  [(3703, 2583), (3768, 2531), (4146, 2529), (4150, 1995), (4158, 2527), (3761, 2101), (4043, 2155), (4156, 2107), (4157, 2121), (4159, 2544), (4161, 2151), (3692, 2109), (4160, 2123), (3355, 2533), (3374, 2535), (3393, 2537), (3411, 2539), (3428, 2541), (3468, 2553), (3469, 2555), (3470, 2557), (3471, 2559), (3472, 2561), (3473, 2563), (3475, 2567), (3476, 2569), (3477, 2571), (3479, 2577), (3480, 2579), (3483, 2585), (4162, 2113), (4148, 1955), (4149, 2002), (2791, 1951), (3055, 2005), (4155, 2136), (3183, 2091), (3238, 2141), (3611, 0)],
  [(3167, 2091), (3201, 2141), (3202, 2151), (3704, 0)],
  [(4133, 1879), (2224, 745), (2245, 747), (2255, 749), (2295, 775), (4124, 0)],
  [(4133, 1879), (2225, 745), (2246, 747), (2256, 749), (2296, 775), (4124, 0)],
  [(4165, 779), (4166, 781), (2129, 723), (2210, 745), (2253, 775), (2258, 789), (4159, 2544), (4164, 2105), (3481, 2581), (4163, 0)],
  [(4165, 779), (4166, 781), (4159, 2544), (4164, 2105), (4167, 749), (3481, 2581), (4152, 746), (2128, 723), (2243, 775), (4163, 0)],
  [(4140, 1863), (4142, 1856), (4145, 2565), (4146, 2529), (4150, 1995), (4158, 2527), (2314, 797), (2404, 847), (2407, 853), (2408, 861), (4164, 2105), (4148, 1955), (2508, 1855), (2516, 1859), (2517, 1861), (2519, 1865), (4149, 2002), (3774, 2225), (2791, 1951), (2806, 1953), (2837, 1957), (2852, 1959), (2867, 1961), (2882, 1963), (2896, 1965), (2909, 1967), (4053, 0)],
  [(3726, 845), (3830, 1917), (3852, 1919), (3853, 497), (3854, 495), (3867, 439), (3879, 1909), (3899, 1915), (3911, 295), (3913, 1921), (3919, 353), (3927, 351), (3930, 513), (3931, 557), (3935, 443), (3938, 1927), (3966, 577), (3967, 583), (3968, 517), (3969, 1889), (3973, 433), (3976, 347), (3995, 701), (3996, 801), (3997, 805), (3999, 279), (4000, 1913), (4001, 413), (4009, 809), (4022, 281), (4023, 1937), (4025, 787), (4031, 1935), (4035, 665), (4036, 657), (4037, 369), (4038, 661), (4039, 289), (4040, 1883), (4041, 1931), (4042, 727), (4097, 1929), (4098, 1893), (4100, 1923), (4104, 813), (4109, 721), (4116, 791), (4121, 1905), (4123, 1907), (4133, 1879), (4165, 779), (4166, 781), (2165, 731), (2180, 735), (2195, 739), (2231, 749), (2232, 751), (2233, 753), (2234, 755), (2235, 757), (2236, 759), (2237, 761), (2238, 763), (2239, 765), (2240, 767), (2241, 769), (2242, 771), (2243, 775), (2244, 777), (2247, 783), (2248, 785), (2250, 789), (3828, 1911), (3882, 1880), (3888, 1891), (4033, 300), (4034, 670), (3816, 1903), (2566, 1887), (2570, 1895), (2571, 1897), (2572, 1899), (2573, 1901), (2588, 1933), (2591, 1939), (2592, 1941), (2593, 1943), (1025, 303), (1026, 305), (1027, 307), (1028, 309), (1029, 311), (1030, 313), (1031, 315), (1032, 317), (1033, 319), (1034, 321), (1035, 323), (1036, 325), (1037, 327), (1038, 329), (1039, 331), (1040, 333), (1041, 335), (1042, 337), (1043, 339), (1044, 343), (1045, 345), (1047, 349), (1050, 355), (1051, 357), (1052, 359), (2043, 673), (2044, 675), (3901, 249), (3947, 263), (3952, 255), (3957, 231), (4032, 273), (3956, 226), (707, 229), (709, 233), (710, 235), (711, 237), (712, 239), (713, 241), (714, 243), (715, 245), (716, 247), (718, 251), (719, 253), (721, 257), (722, 259), (723, 261), (725, 265), (726, 267), (727, 269), (728, 271), (730, 275), (731, 277), (734, 283), (735, 285), (736, 287), (4021, 417), (4024, 391), (3926, 374), (1249, 377), (1250, 379), (1251, 381), (1252, 383), (1253, 385), (1254, 387), (1255, 389), (1257, 393), (1258, 395), (1259, 397), (1260, 399), (1261, 401), (1262, 403), (1263, 405), (1264, 407), (1265, 409), (1266, 411), (1268, 415), (1270, 419), (1271, 421), (1272, 423), (1273, 425), (1274, 427), (1275, 429), (1276, 431), (3975, 448), (1494, 451), (1495, 453), (1496, 455), (1497, 457), (1498, 459), (1499, 461), (1500, 463), (1501, 465), (1502, 467), (1503, 469), (1504, 471), (1505, 473), (1506, 475), (1507, 477), (1508, 479), (1509, 481), (1510, 483), (1511, 485), (1512, 487), (1513, 489), (1514, 491), (1515, 493), (1518, 499), (1519, 501), (1520, 503), (3978, 522), (1699, 525), (1700, 527), (1701, 529), (1702, 531), (1703, 533), (1704, 535), (1705, 537), (1706, 539), (1707, 541), (1708, 543), (1709, 545), (1710, 547), (1711, 549), (1712, 551), (1713, 553), (1714, 555), (1716, 559), (1717, 561), (1718, 563), (1719, 565), (1720, 567), (1721, 569), (1722, 571), (1723, 573), (4006, 596), (1877, 587), (1898, 591), (1919, 599), (1922, 605), (1923, 607), (1924, 609), (1925, 611), (1926, 613), (1927, 615), (1928, 617), (1929, 619), (1930, 621), (1931, 623), (1932, 625), (1933, 627), (1934, 631), (1935, 633), (1936, 635), (1937, 637), (1938, 639), (1939, 641), (1940, 643), (1941, 645), (1942, 647), (3608, 0)],
  [(3625, 1871), (3634, 1869), (3715, 1825), (3716, 2041), (3744, 2021), (3758, 2071), (4020, 1823), (4071, 1987), (4116, 791), (4125, 1993), (4142, 1856), (4143, 1997), (4150, 1995), (4165, 779), (4166, 781), (3101, 2039), (3143, 2077), (3146, 2085), (3147, 2087), (2508, 1855), (2516, 1859), (2517, 1861), (3617, 0)],
  [(3632, 1853), (3715, 1825), (3716, 2041), (3726, 845), (3744, 2021), (3758, 2071), (3768, 2531), (3996, 801), (3997, 805), (3998, 1821), (4009, 809), (4020, 1823), (4071, 1987), (4125, 1993), (4140, 1863), (4142, 1856), (4145, 2565), (4146, 2529), (4150, 1995), (4158, 2527), (3162, 2095), (3163, 2097), (3164, 2099), (3165, 2101), (3166, 2103), (3167, 2105), (3168, 2107), (3169, 2109), (3170, 2111), (3171, 2113), (3172, 2115), (3173, 2117), (3174, 2119), (3175, 2121), (3176, 2123), (3177, 2125), (3178, 2127), (3179, 2129), (3180, 2131), (3181, 2133), (3182, 2135), (3183, 2137), (3184, 2139), (3185, 2145), (3186, 2151), (3187, 2153), (3188, 2155), (3189, 2157), (3190, 2159), (2460, 1801), (2461, 1807), (2462, 1809), (2463, 1811), (2464, 1813), (2465, 1815), (2466, 1817), (2468, 1819), (2508, 1855), (2516, 1859), (2517, 1861), (2519, 1865), (4168, 2542), (3760, 2551), (3689, 2015), (3728, 2013), (3354, 2533), (3373, 2535), (3392, 2537), (3410, 2539), (3445, 2545), (3446, 2547), (3447, 2549), (3449, 2553), (3450, 2555), (3451, 2557), (3452, 2559), (3453, 2561), (3454, 2563), (3456, 2567), (3457, 2569), (3458, 2571), (3460, 2577), (3461, 2579), (3462, 2581), (3464, 2585), (3465, 2587), (3466, 2589), (3697, 851), (4148, 1955), (4149, 2002), (4054, 1959), (4169, 819), (2791, 1951), (2806, 1953), (2837, 1957), (2867, 1961), (2882, 1963), (2896, 1965), (2909, 1967), (2936, 1971), (2949, 1973), (2957, 1975), (2965, 1977), (2973, 1979), (2985, 1981), (2993, 1983), (3005, 1985), (3022, 1989), (3030, 1991), (3055, 2005), (3056, 2007), (3057, 2009), (3058, 2011), (3717, 797), (4170, 747), (4152, 748), (2129, 723), (2253, 775), (4171, 2069), (3610, 846), (2304, 793), (2328, 799), (2347, 803), (2366, 807), (2385, 811), (2411, 821), (2414, 823), (2418, 825), (2422, 827), (2426, 829), (2430, 831), (3572, 0)],
  [(3726, 845), (3768, 2531), (3996, 801), (3997, 805), (4009, 809), (4146, 2529), (4158, 2527), (2304, 793), (2328, 799), (2347, 803), (2366, 807), (2385, 811), (2404, 819), (2411, 821), (2414, 823), (2443, 839), (2447, 841), (2451, 843), (4159, 2542), (3573, 2550), (3448, 0)],
  [(3162, 2091), (3191, 2141), (3192, 2151), (3704, 0)],
  [(3715, 1825), (3716, 2041), (3726, 845), (3744, 2021), (3758, 2071), (3768, 2531), (3998, 1821), (4020, 1823), (4071, 1987), (4125, 1993), (4133, 1879), (4140, 1863), (4142, 1856), (4145, 2565), (4146, 2529), (4150, 1995), (4158, 2527), (4164, 2105), (4174, 2095), (4151, 745), (4170, 747), (2460, 1801), (2461, 1807), (2462, 1809), (2463, 1811), (2464, 1813), (2465, 1815), (2466, 1817), (2468, 1819), (2508, 1855), (2516, 1859), (2517, 1861), (2519, 1865), (4144, 2002), (4124, 748), (3760, 2551), (3689, 2015), (3728, 2013), (2806, 1953), (2837, 1957), (2867, 1961), (2882, 1963), (2896, 1965), (2909, 1967), (2936, 1971), (2949, 1973), (2957, 1975), (2965, 1977), (2973, 1979), (2985, 1981), (2993, 1983), (3005, 1985), (3022, 1989), (3030, 1991), (3055, 2005), (3056, 2007), (3057, 2009), (3058, 2011), (2129, 723), (2258, 789), (4167, 2542), (4171, 2069), (4172, 2091), (3354, 2533), (3373, 2535), (3392, 2537), (3410, 2539), (3445, 2545), (3446, 2547), (3447, 2549), (3449, 2553), (3450, 2555), (3451, 2557), (3452, 2559), (3453, 2561), (3454, 2563), (3456, 2567), (3457, 2569), (3458, 2571), (3593, 2140), (3697, 851), (3717, 797), (4173, 847), (3702, 0)],
  [(2222, 745), (2243, 747), (2253, 749), (2298, 789), (4152, 0)],
  [(3190, 2091), (3249, 2141), (3252, 2151), (3704, 0)],
  [(3651, 121), (3655, 109), (3657, 131), (3698, 103), (3699, 101), (3763, 115), (4129, 129), (313, 93), (314, 95), (315, 97), (316, 99), (319, 105), (320, 107), (322, 111), (323, 113), (325, 117), (326, 119), (328, 123), (329, 127), (3615, 0)],
  [(3651, 121), (3655, 109), (3657, 131), (3698, 103), (3699, 101), (3763, 115), (4129, 129), (4133, 1879), (4164, 2105), (4174, 2095), (4177, 2159), (3704, 2140), (3193, 2097), (3195, 2099), (3197, 2101), (3199, 2103), (3203, 2107), (3246, 2153), (3247, 2155), (3248, 2157), (4178, 81), (4132, 72), (254, 93), (255, 95), (256, 97), (257, 99), (260, 105), (261, 107), (263, 111), (264, 113), (266, 117), (267, 119), (269, 123), (270, 127), (3615, 0)],
  [(3703, 2583), (4071, 1987), (4125, 1993), (4143, 1997), (4145, 2565), (4146, 2529), (4150, 1995), (4158, 2527), (2760, 1947), (2814, 1983), (2815, 1985), (2817, 1989), (2818, 1991), (2822, 2003), (2823, 2005), (2824, 2007), (2825, 2009), (2826, 2011), (2827, 2013), (4138, 2547), (4139, 2543), (3773, 2544), (3471, 2559), (3472, 2561), (3473, 2563), (3475, 2567), (3476, 2569), (3477, 2571), (3479, 2577), (3480, 2579), (3481, 2581), (3567, 0)],
  [(3703, 2583), (4071, 1987), (4125, 1993), (4140, 1863), (4142, 1856), (4143, 1997), (4145, 2565), (4146, 2529), (4150, 1995), (4158, 2527), (4180, 1955), (2508, 1855), (2517, 1861), (2519, 1865), (4144, 1950), (3728, 2013), (4126, 1947), (2783, 1983), (2784, 1985), (2786, 1989), (2787, 1991), (2792, 2005), (2793, 2007), (2794, 2009), (2795, 2011), (4138, 2547), (4139, 2543), (3773, 2544), (3471, 2559), (3472, 2561), (3473, 2563), (3475, 2567), (3476, 2569), (3477, 2571), (3479, 2577), (3480, 2579), (3481, 2581), (3567, 0)],
  [(3632, 1853), (3715, 1825), (3716, 2041), (3726, 845), (3744, 2021), (3758, 2071), (4071, 1987), (4125, 1993), (4140, 1863), (4142, 1856), (4143, 1997), (4150, 1995), (4176, 775), (4164, 2105), (4174, 2095), (4177, 2159), (4180, 1955), (4181, 2002), (4179, 2090), (2508, 1855), (2516, 1859), (2517, 1861), (2519, 1865), (2791, 1951), (2806, 1953), (2837, 1957), (2852, 1959), (2867, 1961), (2882, 1963), (2896, 1965), (2909, 1967), (2922, 1969), (2936, 1971), (2949, 1973), (2957, 1975), (2965, 1977), (2973, 1979), (2985, 1981), (2993, 1983), (3005, 1985), (3022, 1989), (3030, 1991), (3055, 2005), (3056, 2007), (3057, 2009), (3058, 2011), (3059, 2013), (3060, 2015), (3163, 2097), (3164, 2099), (3165, 2101), (3166, 2103), (3168, 2107), (3169, 2109), (3170, 2111), (3172, 2115), (3173, 2117), (3174, 2119), (3175, 2121), (3176, 2123), (3177, 2125), (3178, 2127), (3179, 2129), (3180, 2131), (3181, 2133), (3182, 2135), (3183, 2137), (3184, 2139), (3185, 2145), (3187, 2153), (3188, 2155), (3189, 2157), (4175, 818), (2314, 797), (2404, 847), (2406, 851), (3610, 2068), (3143, 2077), (3144, 2079), (3145, 2081), (3578, 0)]
]

def hintsAtPart28 : Array (List (ℕ × ℕ)) := #[
  [(3708, 143), (3768, 2531), (4129, 129), (4146, 2529), (4158, 2527), (3388, 2535), (3407, 2537), (3425, 2539), (3442, 2541), (3459, 2543), (3478, 2545), (3494, 2547), (3505, 2549), (3513, 2551), (3516, 2553), (3517, 2555), (3518, 2557), (3519, 2559), (3520, 2561), (3521, 2563), (4137, 80), (325, 117), (326, 119), (329, 127), (3707, 0)],
  [(4133, 1879), (4176, 775), (4151, 745), (4170, 747), (4124, 0)],
  [(4183, 2573), (4159, 2544), (4174, 2095), (4177, 2159), (4182, 2150), (3471, 2559), (3472, 2561), (3473, 2563), (3475, 2567), (3476, 2569), (3477, 2571), (3479, 2577), (3480, 2579), (3481, 2581), (3483, 2585), (3484, 2587), (3485, 2589), (3194, 2097), (3196, 2099), (3200, 2103), (3204, 2107), (3211, 2111), (3213, 2113), (3215, 2115), (3219, 2119), (3221, 2121), (3223, 2123), (3227, 2125), (3229, 2127), (3231, 2129), (3233, 2131), (3235, 2133), (3237, 2135), (3239, 2137), (3250, 2145), (4167, 749), (4184, 818), (2406, 851), (4169, 0)],
  [(3625, 1871), (3634, 1869), (3715, 1825), (3716, 2041), (3726, 845), (3744, 2021), (3758, 2071), (3768, 2531), (4020, 1823), (4071, 1987), (4116, 791), (4125, 1993), (4140, 1863), (4142, 1856), (4143, 1997), (4145, 2565), (4146, 2529), (4150, 1995), (4158, 2527), (4165, 779), (4166, 781), (4176, 775), (4183, 2573), (4185, 2542), (2508, 1855), (2516, 1859), (2517, 1861), (2519, 1865), (4174, 2095), (4177, 2159), (4180, 1955), (4181, 2002), (4182, 2150), (3354, 2533), (3373, 2535), (3392, 2537), (3410, 2539), (3445, 2545), (3446, 2547), (3448, 2551), (3449, 2553), (3450, 2555), (3451, 2557), (3452, 2559), (3453, 2561), (3454, 2563), (3456, 2567), (3457, 2569), (3458, 2571), (3460, 2577), (3461, 2579), (3462, 2581), (3464, 2585), (3465, 2587), (3466, 2589), (3689, 2015), (3728, 2013), (2791, 1951), (2806, 1953), (2837, 1957), (2852, 1959), (2867, 1961), (2882, 1963), (2896, 1965), (2909, 1967), (2922, 1969), (2936, 1971), (2949, 1973), (2957, 1975), (2965, 1977), (2973, 1979), (2985, 1981), (2993, 1983), (3005, 1985), (3022, 1989), (3030, 1991), (3056, 2007), (3057, 2009), (3058, 2011), (3194, 2097), (3196, 2099), (3200, 2103), (3204, 2107), (3211, 2111), (3213, 2113), (3215, 2115), (3219, 2119), (3221, 2121), (3223, 2123), (3227, 2125), (3229, 2127), (3231, 2129), (3233, 2131), (3235, 2133), (3237, 2135), (3239, 2137), (3250, 2145), (3697, 851), (4169, 819), (4151, 745), (4184, 748), (2129, 723), (2258, 789), (4153, 2079), (3578, 2080), (3103, 2039), (3160, 2085), (3161, 2087), (3617, 0)],
  [(3703, 2583), (3744, 2021), (3758, 2071), (3765, 2213), (4071, 1987), (4125, 1993), (4140, 1863), (4142, 1856), (4146, 2529), (4150, 1995), (4158, 2527), (4183, 2573), (4185, 2542), (4186, 2076), (2508, 1855), (2516, 1859), (2517, 1861), (2519, 1865), (3774, 2225), (4164, 2105), (4174, 2095), (4177, 2159), (4180, 1955), (4181, 2002), (4182, 2150), (3464, 2585), (3143, 2069), (3154, 2079), (3155, 2081), (3156, 2083), (3157, 2085), (3689, 2015), (2791, 1951), (2806, 1953), (2837, 1957), (2852, 1959), (2867, 1961), (2882, 1963), (2896, 1965), (2909, 1967), (2922, 1969), (2936, 1971), (2949, 1973), (2957, 1975), (2965, 1977), (2973, 1979), (2985, 1981), (2993, 1983), (3005, 1985), (3022, 1989), (3030, 1991), (3055, 2005), (3194, 2097), (3196, 2099), (3198, 2101), (3200, 2103), (3204, 2107), (3250, 2145), (3693, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 3903 then (if i < 3763 then (if i < 3683 then (if i < 3643 then hintsAtPart0[i-3623]?.getD [] else (if i < 3663 then hintsAtPart1[i-3643]?.getD [] else hintsAtPart2[i-3663]?.getD [])) else (if i < 3723 then (if i < 3703 then hintsAtPart3[i-3683]?.getD [] else hintsAtPart4[i-3703]?.getD []) else (if i < 3743 then hintsAtPart5[i-3723]?.getD [] else hintsAtPart6[i-3743]?.getD []))) else (if i < 3823 then (if i < 3783 then hintsAtPart7[i-3763]?.getD [] else (if i < 3803 then hintsAtPart8[i-3783]?.getD [] else hintsAtPart9[i-3803]?.getD [])) else (if i < 3863 then (if i < 3843 then hintsAtPart10[i-3823]?.getD [] else hintsAtPart11[i-3843]?.getD []) else (if i < 3883 then hintsAtPart12[i-3863]?.getD [] else hintsAtPart13[i-3883]?.getD [])))) else (if i < 4043 then (if i < 3963 then (if i < 3923 then hintsAtPart14[i-3903]?.getD [] else (if i < 3943 then hintsAtPart15[i-3923]?.getD [] else hintsAtPart16[i-3943]?.getD [])) else (if i < 4003 then (if i < 3983 then hintsAtPart17[i-3963]?.getD [] else hintsAtPart18[i-3983]?.getD []) else (if i < 4023 then hintsAtPart19[i-4003]?.getD [] else hintsAtPart20[i-4023]?.getD []))) else (if i < 4123 then (if i < 4083 then (if i < 4063 then hintsAtPart21[i-4043]?.getD [] else hintsAtPart22[i-4063]?.getD []) else (if i < 4103 then hintsAtPart23[i-4083]?.getD [] else hintsAtPart24[i-4103]?.getD [])) else (if i < 4163 then (if i < 4143 then hintsAtPart25[i-4123]?.getD [] else hintsAtPart26[i-4143]?.getD []) else (if i < 4183 then hintsAtPart27[i-4163]?.getD [] else hintsAtPart28[i-4183]?.getD [])))))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (3623+i)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk0 : (List.range' 0 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk16 : (List.range' 16 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk32 : (List.range' 32 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk48 : (List.range' 48 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk64 : (List.range' 64 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk80 : (List.range' 80 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk96 : (List.range' 96 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk112 : (List.range' 112 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk128 : (List.range' 128 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk144 : (List.range' 144 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk160 : (List.range' 160 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk176 : (List.range' 176 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk192 : (List.range' 192 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk208 : (List.range' 208 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk224 : (List.range' 224 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk240 : (List.range' 240 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk256 : (List.range' 256 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk272 : (List.range' 272 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk288 : (List.range' 288 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk304 : (List.range' 304 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk320 : (List.range' 320 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk336 : (List.range' 336 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk352 : (List.range' 352 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk368 : (List.range' 368 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk384 : (List.range' 384 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk400 : (List.range' 400 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk416 : (List.range' 416 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk432 : (List.range' 432 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk448 : (List.range' 448 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk464 : (List.range' 464 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk480 : (List.range' 480 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk496 : (List.range' 496 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk512 : (List.range' 512 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk528 : (List.range' 528 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk544 : (List.range' 544 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk560 : (List.range' 560 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk576 : (List.range' 576 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk592 : (List.range' 592 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk608 : (List.range' 608 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk624 : (List.range' 624 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk640 : (List.range' 640 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk656 : (List.range' 656 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk672 : (List.range' 672 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk688 : (List.range' 688 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk704 : (List.range' 704 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk720 : (List.range' 720 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk736 : (List.range' 736 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk752 : (List.range' 752 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk768 : (List.range' 768 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk784 : (List.range' 784 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk800 : (List.range' 800 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk816 : (List.range' 816 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk832 : (List.range' 832 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk848 : (List.range' 848 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk864 : (List.range' 864 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk880 : (List.range' 880 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk896 : (List.range' 896 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk912 : (List.range' 912 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk928 : (List.range' 928 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk944 : (List.range' 944 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk960 : (List.range' 960 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk976 : (List.range' 976 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk992 : (List.range' 992 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1008 : (List.range' 1008 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1024 : (List.range' 1024 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1040 : (List.range' 1040 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1056 : (List.range' 1056 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1072 : (List.range' 1072 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1088 : (List.range' 1088 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1104 : (List.range' 1104 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1120 : (List.range' 1120 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1136 : (List.range' 1136 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1152 : (List.range' 1152 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1168 : (List.range' 1168 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1184 : (List.range' 1184 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1200 : (List.range' 1200 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1216 : (List.range' 1216 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1232 : (List.range' 1232 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1248 : (List.range' 1248 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1264 : (List.range' 1264 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1280 : (List.range' 1280 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1296 : (List.range' 1296 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1312 : (List.range' 1312 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1328 : (List.range' 1328 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1344 : (List.range' 1344 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1360 : (List.range' 1360 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1376 : (List.range' 1376 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1392 : (List.range' 1392 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1408 : (List.range' 1408 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1424 : (List.range' 1424 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1440 : (List.range' 1440 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1456 : (List.range' 1456 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1472 : (List.range' 1472 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1488 : (List.range' 1488 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1504 : (List.range' 1504 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1520 : (List.range' 1520 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1536 : (List.range' 1536 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1552 : (List.range' 1552 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1568 : (List.range' 1568 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1584 : (List.range' 1584 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1600 : (List.range' 1600 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1616 : (List.range' 1616 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1632 : (List.range' 1632 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1648 : (List.range' 1648 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1664 : (List.range' 1664 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1680 : (List.range' 1680 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1696 : (List.range' 1696 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1712 : (List.range' 1712 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1728 : (List.range' 1728 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1744 : (List.range' 1744 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1760 : (List.range' 1760 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1776 : (List.range' 1776 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1792 : (List.range' 1792 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1808 : (List.range' 1808 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1824 : (List.range' 1824 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1840 : (List.range' 1840 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1856 : (List.range' 1856 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1872 : (List.range' 1872 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1888 : (List.range' 1888 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1904 : (List.range' 1904 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1920 : (List.range' 1920 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1936 : (List.range' 1936 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1952 : (List.range' 1952 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1968 : (List.range' 1968 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1984 : (List.range' 1984 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2000 : (List.range' 2000 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2016 : (List.range' 2016 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2032 : (List.range' 2032 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2048 : (List.range' 2048 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2064 : (List.range' 2064 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2080 : (List.range' 2080 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2096 : (List.range' 2096 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2112 : (List.range' 2112 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2128 : (List.range' 2128 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2144 : (List.range' 2144 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2160 : (List.range' 2160 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2176 : (List.range' 2176 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2192 : (List.range' 2192 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2208 : (List.range' 2208 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2224 : (List.range' 2224 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2240 : (List.range' 2240 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2256 : (List.range' 2256 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2272 : (List.range' 2272 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2288 : (List.range' 2288 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2304 : (List.range' 2304 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2320 : (List.range' 2320 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2336 : (List.range' 2336 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2352 : (List.range' 2352 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2368 : (List.range' 2368 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2384 : (List.range' 2384 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2400 : (List.range' 2400 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2416 : (List.range' 2416 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2432 : (List.range' 2432 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2448 : (List.range' 2448 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2464 : (List.range' 2464 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2480 : (List.range' 2480 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2496 : (List.range' 2496 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2512 : (List.range' 2512 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2528 : (List.range' 2528 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2544 : (List.range' 2544 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2560 : (List.range' 2560 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2576 : (List.range' 2576 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2592 : (List.range' 2592 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2608 : (List.range' 2608 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2624 : (List.range' 2624 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2640 : (List.range' 2640 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2656 : (List.range' 2656 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2672 : (List.range' 2672 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2688 : (List.range' 2688 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2704 : (List.range' 2704 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2720 : (List.range' 2720 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2736 : (List.range' 2736 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2752 : (List.range' 2752 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2768 : (List.range' 2768 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2784 : (List.range' 2784 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2800 : (List.range' 2800 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2816 : (List.range' 2816 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2832 : (List.range' 2832 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2848 : (List.range' 2848 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2864 : (List.range' 2864 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2880 : (List.range' 2880 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2896 : (List.range' 2896 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2912 : (List.range' 2912 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2928 : (List.range' 2928 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2944 : (List.range' 2944 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2960 : (List.range' 2960 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2976 : (List.range' 2976 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2992 : (List.range' 2992 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3008 : (List.range' 3008 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3024 : (List.range' 3024 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3040 : (List.range' 3040 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3056 : (List.range' 3056 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3072 : (List.range' 3072 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3088 : (List.range' 3088 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3104 : (List.range' 3104 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3120 : (List.range' 3120 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3136 : (List.range' 3136 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3152 : (List.range' 3152 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3168 : (List.range' 3168 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3184 : (List.range' 3184 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3200 : (List.range' 3200 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3216 : (List.range' 3216 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3232 : (List.range' 3232 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3248 : (List.range' 3248 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3264 : (List.range' 3264 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3280 : (List.range' 3280 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3296 : (List.range' 3296 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3312 : (List.range' 3312 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3328 : (List.range' 3328 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3344 : (List.range' 3344 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3360 : (List.range' 3360 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3376 : (List.range' 3376 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3392 : (List.range' 3392 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3408 : (List.range' 3408 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3424 : (List.range' 3424 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3440 : (List.range' 3440 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3456 : (List.range' 3456 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3472 : (List.range' 3472 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3488 : (List.range' 3488 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3504 : (List.range' 3504 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3520 : (List.range' 3520 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3536 : (List.range' 3536 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3552 : (List.range' 3552 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3568 : (List.range' 3568 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3584 : (List.range' 3584 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3600 : (List.range' 3600 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk3616 : (List.range' 3616 7).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 3623) : testSeed i = true := by
  have partition : List.range 3623 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 16) ++ (List.range' 624 16) ++ (List.range' 640 16) ++ (List.range' 656 16) ++ (List.range' 672 16) ++ (List.range' 688 16) ++ (List.range' 704 16) ++ (List.range' 720 16) ++ (List.range' 736 16) ++ (List.range' 752 16) ++ (List.range' 768 16) ++ (List.range' 784 16) ++ (List.range' 800 16) ++ (List.range' 816 16) ++ (List.range' 832 16) ++ (List.range' 848 16) ++ (List.range' 864 16) ++ (List.range' 880 16) ++ (List.range' 896 16) ++ (List.range' 912 16) ++ (List.range' 928 16) ++ (List.range' 944 16) ++ (List.range' 960 16) ++ (List.range' 976 16) ++ (List.range' 992 16) ++ (List.range' 1008 16) ++ (List.range' 1024 16) ++ (List.range' 1040 16) ++ (List.range' 1056 16) ++ (List.range' 1072 16) ++ (List.range' 1088 16) ++ (List.range' 1104 16) ++ (List.range' 1120 16) ++ (List.range' 1136 16) ++ (List.range' 1152 16) ++ (List.range' 1168 16) ++ (List.range' 1184 16) ++ (List.range' 1200 16) ++ (List.range' 1216 16) ++ (List.range' 1232 16) ++ (List.range' 1248 16) ++ (List.range' 1264 16) ++ (List.range' 1280 16) ++ (List.range' 1296 16) ++ (List.range' 1312 16) ++ (List.range' 1328 16) ++ (List.range' 1344 16) ++ (List.range' 1360 16) ++ (List.range' 1376 16) ++ (List.range' 1392 16) ++ (List.range' 1408 16) ++ (List.range' 1424 16) ++ (List.range' 1440 16) ++ (List.range' 1456 16) ++ (List.range' 1472 16) ++ (List.range' 1488 16) ++ (List.range' 1504 16) ++ (List.range' 1520 16) ++ (List.range' 1536 16) ++ (List.range' 1552 16) ++ (List.range' 1568 16) ++ (List.range' 1584 16) ++ (List.range' 1600 16) ++ (List.range' 1616 16) ++ (List.range' 1632 16) ++ (List.range' 1648 16) ++ (List.range' 1664 16) ++ (List.range' 1680 16) ++ (List.range' 1696 16) ++ (List.range' 1712 16) ++ (List.range' 1728 16) ++ (List.range' 1744 16) ++ (List.range' 1760 16) ++ (List.range' 1776 16) ++ (List.range' 1792 16) ++ (List.range' 1808 16) ++ (List.range' 1824 16) ++ (List.range' 1840 16) ++ (List.range' 1856 16) ++ (List.range' 1872 16) ++ (List.range' 1888 16) ++ (List.range' 1904 16) ++ (List.range' 1920 16) ++ (List.range' 1936 16) ++ (List.range' 1952 16) ++ (List.range' 1968 16) ++ (List.range' 1984 16) ++ (List.range' 2000 16) ++ (List.range' 2016 16) ++ (List.range' 2032 16) ++ (List.range' 2048 16) ++ (List.range' 2064 16) ++ (List.range' 2080 16) ++ (List.range' 2096 16) ++ (List.range' 2112 16) ++ (List.range' 2128 16) ++ (List.range' 2144 16) ++ (List.range' 2160 16) ++ (List.range' 2176 16) ++ (List.range' 2192 16) ++ (List.range' 2208 16) ++ (List.range' 2224 16) ++ (List.range' 2240 16) ++ (List.range' 2256 16) ++ (List.range' 2272 16) ++ (List.range' 2288 16) ++ (List.range' 2304 16) ++ (List.range' 2320 16) ++ (List.range' 2336 16) ++ (List.range' 2352 16) ++ (List.range' 2368 16) ++ (List.range' 2384 16) ++ (List.range' 2400 16) ++ (List.range' 2416 16) ++ (List.range' 2432 16) ++ (List.range' 2448 16) ++ (List.range' 2464 16) ++ (List.range' 2480 16) ++ (List.range' 2496 16) ++ (List.range' 2512 16) ++ (List.range' 2528 16) ++ (List.range' 2544 16) ++ (List.range' 2560 16) ++ (List.range' 2576 16) ++ (List.range' 2592 16) ++ (List.range' 2608 16) ++ (List.range' 2624 16) ++ (List.range' 2640 16) ++ (List.range' 2656 16) ++ (List.range' 2672 16) ++ (List.range' 2688 16) ++ (List.range' 2704 16) ++ (List.range' 2720 16) ++ (List.range' 2736 16) ++ (List.range' 2752 16) ++ (List.range' 2768 16) ++ (List.range' 2784 16) ++ (List.range' 2800 16) ++ (List.range' 2816 16) ++ (List.range' 2832 16) ++ (List.range' 2848 16) ++ (List.range' 2864 16) ++ (List.range' 2880 16) ++ (List.range' 2896 16) ++ (List.range' 2912 16) ++ (List.range' 2928 16) ++ (List.range' 2944 16) ++ (List.range' 2960 16) ++ (List.range' 2976 16) ++ (List.range' 2992 16) ++ (List.range' 3008 16) ++ (List.range' 3024 16) ++ (List.range' 3040 16) ++ (List.range' 3056 16) ++ (List.range' 3072 16) ++ (List.range' 3088 16) ++ (List.range' 3104 16) ++ (List.range' 3120 16) ++ (List.range' 3136 16) ++ (List.range' 3152 16) ++ (List.range' 3168 16) ++ (List.range' 3184 16) ++ (List.range' 3200 16) ++ (List.range' 3216 16) ++ (List.range' 3232 16) ++ (List.range' 3248 16) ++ (List.range' 3264 16) ++ (List.range' 3280 16) ++ (List.range' 3296 16) ++ (List.range' 3312 16) ++ (List.range' 3328 16) ++ (List.range' 3344 16) ++ (List.range' 3360 16) ++ (List.range' 3376 16) ++ (List.range' 3392 16) ++ (List.range' 3408 16) ++ (List.range' 3424 16) ++ (List.range' 3440 16) ++ (List.range' 3456 16) ++ (List.range' 3472 16) ++ (List.range' 3488 16) ++ (List.range' 3504 16) ++ (List.range' 3520 16) ++ (List.range' 3536 16) ++ (List.range' 3552 16) ++ (List.range' 3568 16) ++ (List.range' 3584 16) ++ (List.range' 3600 16) ++ (List.range' 3616 7) := by decide +kernel
  have all : (List.range 3623).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576, allSeedsChunk592, allSeedsChunk608, allSeedsChunk624, allSeedsChunk640, allSeedsChunk656, allSeedsChunk672, allSeedsChunk688, allSeedsChunk704, allSeedsChunk720, allSeedsChunk736, allSeedsChunk752, allSeedsChunk768, allSeedsChunk784, allSeedsChunk800, allSeedsChunk816, allSeedsChunk832, allSeedsChunk848, allSeedsChunk864, allSeedsChunk880, allSeedsChunk896, allSeedsChunk912, allSeedsChunk928, allSeedsChunk944, allSeedsChunk960, allSeedsChunk976, allSeedsChunk992, allSeedsChunk1008, allSeedsChunk1024, allSeedsChunk1040, allSeedsChunk1056, allSeedsChunk1072, allSeedsChunk1088, allSeedsChunk1104, allSeedsChunk1120, allSeedsChunk1136, allSeedsChunk1152, allSeedsChunk1168, allSeedsChunk1184, allSeedsChunk1200, allSeedsChunk1216, allSeedsChunk1232, allSeedsChunk1248, allSeedsChunk1264, allSeedsChunk1280, allSeedsChunk1296, allSeedsChunk1312, allSeedsChunk1328, allSeedsChunk1344, allSeedsChunk1360, allSeedsChunk1376, allSeedsChunk1392, allSeedsChunk1408, allSeedsChunk1424, allSeedsChunk1440, allSeedsChunk1456, allSeedsChunk1472, allSeedsChunk1488, allSeedsChunk1504, allSeedsChunk1520, allSeedsChunk1536, allSeedsChunk1552, allSeedsChunk1568, allSeedsChunk1584, allSeedsChunk1600, allSeedsChunk1616, allSeedsChunk1632, allSeedsChunk1648, allSeedsChunk1664, allSeedsChunk1680, allSeedsChunk1696, allSeedsChunk1712, allSeedsChunk1728, allSeedsChunk1744, allSeedsChunk1760, allSeedsChunk1776, allSeedsChunk1792, allSeedsChunk1808, allSeedsChunk1824, allSeedsChunk1840, allSeedsChunk1856, allSeedsChunk1872, allSeedsChunk1888, allSeedsChunk1904, allSeedsChunk1920, allSeedsChunk1936, allSeedsChunk1952, allSeedsChunk1968, allSeedsChunk1984, allSeedsChunk2000, allSeedsChunk2016, allSeedsChunk2032, allSeedsChunk2048, allSeedsChunk2064, allSeedsChunk2080, allSeedsChunk2096, allSeedsChunk2112, allSeedsChunk2128, allSeedsChunk2144, allSeedsChunk2160, allSeedsChunk2176, allSeedsChunk2192, allSeedsChunk2208, allSeedsChunk2224, allSeedsChunk2240, allSeedsChunk2256, allSeedsChunk2272, allSeedsChunk2288, allSeedsChunk2304, allSeedsChunk2320, allSeedsChunk2336, allSeedsChunk2352, allSeedsChunk2368, allSeedsChunk2384, allSeedsChunk2400, allSeedsChunk2416, allSeedsChunk2432, allSeedsChunk2448, allSeedsChunk2464, allSeedsChunk2480, allSeedsChunk2496, allSeedsChunk2512, allSeedsChunk2528, allSeedsChunk2544, allSeedsChunk2560, allSeedsChunk2576, allSeedsChunk2592, allSeedsChunk2608, allSeedsChunk2624, allSeedsChunk2640, allSeedsChunk2656, allSeedsChunk2672, allSeedsChunk2688, allSeedsChunk2704, allSeedsChunk2720, allSeedsChunk2736, allSeedsChunk2752, allSeedsChunk2768, allSeedsChunk2784, allSeedsChunk2800, allSeedsChunk2816, allSeedsChunk2832, allSeedsChunk2848, allSeedsChunk2864, allSeedsChunk2880, allSeedsChunk2896, allSeedsChunk2912, allSeedsChunk2928, allSeedsChunk2944, allSeedsChunk2960, allSeedsChunk2976, allSeedsChunk2992, allSeedsChunk3008, allSeedsChunk3024, allSeedsChunk3040, allSeedsChunk3056, allSeedsChunk3072, allSeedsChunk3088, allSeedsChunk3104, allSeedsChunk3120, allSeedsChunk3136, allSeedsChunk3152, allSeedsChunk3168, allSeedsChunk3184, allSeedsChunk3200, allSeedsChunk3216, allSeedsChunk3232, allSeedsChunk3248, allSeedsChunk3264, allSeedsChunk3280, allSeedsChunk3296, allSeedsChunk3312, allSeedsChunk3328, allSeedsChunk3344, allSeedsChunk3360, allSeedsChunk3376, allSeedsChunk3392, allSeedsChunk3408, allSeedsChunk3424, allSeedsChunk3440, allSeedsChunk3456, allSeedsChunk3472, allSeedsChunk3488, allSeedsChunk3504, allSeedsChunk3520, allSeedsChunk3536, allSeedsChunk3552, allSeedsChunk3568, allSeedsChunk3584, allSeedsChunk3600, allSeedsChunk3616]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk0 : (List.range' 0 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk12 : (List.range' 12 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk24 : (List.range' 24 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk36 : (List.range' 36 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk48 : (List.range' 48 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk60 : (List.range' 60 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk72 : (List.range' 72 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk84 : (List.range' 84 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk96 : (List.range' 96 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk108 : (List.range' 108 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk120 : (List.range' 120 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk132 : (List.range' 132 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk144 : (List.range' 144 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk156 : (List.range' 156 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk168 : (List.range' 168 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk180 : (List.range' 180 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk192 : (List.range' 192 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk204 : (List.range' 204 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk216 : (List.range' 216 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk228 : (List.range' 228 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk240 : (List.range' 240 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk252 : (List.range' 252 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk264 : (List.range' 264 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk276 : (List.range' 276 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk288 : (List.range' 288 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk300 : (List.range' 300 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk312 : (List.range' 312 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk324 : (List.range' 324 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk336 : (List.range' 336 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk348 : (List.range' 348 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk360 : (List.range' 360 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk372 : (List.range' 372 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk384 : (List.range' 384 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk396 : (List.range' 396 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk408 : (List.range' 408 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk420 : (List.range' 420 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk432 : (List.range' 432 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk444 : (List.range' 444 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk456 : (List.range' 456 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk468 : (List.range' 468 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk480 : (List.range' 480 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk492 : (List.range' 492 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk504 : (List.range' 504 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk516 : (List.range' 516 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk528 : (List.range' 528 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk540 : (List.range' 540 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk552 : (List.range' 552 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk564 : (List.range' 564 1).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 565) : testRup i = true := by
  have partition : List.range 565 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 12) ++ (List.range' 156 12) ++ (List.range' 168 12) ++ (List.range' 180 12) ++ (List.range' 192 12) ++ (List.range' 204 12) ++ (List.range' 216 12) ++ (List.range' 228 12) ++ (List.range' 240 12) ++ (List.range' 252 12) ++ (List.range' 264 12) ++ (List.range' 276 12) ++ (List.range' 288 12) ++ (List.range' 300 12) ++ (List.range' 312 12) ++ (List.range' 324 12) ++ (List.range' 336 12) ++ (List.range' 348 12) ++ (List.range' 360 12) ++ (List.range' 372 12) ++ (List.range' 384 12) ++ (List.range' 396 12) ++ (List.range' 408 12) ++ (List.range' 420 12) ++ (List.range' 432 12) ++ (List.range' 444 12) ++ (List.range' 456 12) ++ (List.range' 468 12) ++ (List.range' 480 12) ++ (List.range' 492 12) ++ (List.range' 504 12) ++ (List.range' 516 12) ++ (List.range' 528 12) ++ (List.range' 540 12) ++ (List.range' 552 12) ++ (List.range' 564 1) := by decide +kernel
  have all : (List.range 565).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144, allRupChunk156, allRupChunk168, allRupChunk180, allRupChunk192, allRupChunk204, allRupChunk216, allRupChunk228, allRupChunk240, allRupChunk252, allRupChunk264, allRupChunk276, allRupChunk288, allRupChunk300, allRupChunk312, allRupChunk324, allRupChunk336, allRupChunk348, allRupChunk360, allRupChunk372, allRupChunk384, allRupChunk396, allRupChunk408, allRupChunk420, allRupChunk432, allRupChunk444, allRupChunk456, allRupChunk468, allRupChunk480, allRupChunk492, allRupChunk504, allRupChunk516, allRupChunk528, allRupChunk540, allRupChunk552, allRupChunk564]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 3623 4187 allSeeds
  · intro j lo hi
    have check := allRup (j-3623) (by omega)
    have e : 3623+(j-3623) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_31268_aux

theorem PEqualNP.Outside.L_lib_31268 :
    let N : List (List ℕ) := [[1, 3], [2, 26], [0, 27], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [2, 17], [1, 18], [2, 19], [1, 20], [2, 21], [1, 22], [2, 23], [1, 24], [2, 25], [1, 2], [0, 2], [0, 28], [1, 29], [0, 30], [1, 31], [0, 32], [1, 33], [0, 34], [1, 35], [0, 1]]
    ∀ M : List (List ℕ), M.length = 36 →
      (∀ v : ℕ, v < 36 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 36 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 31 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_31268_aux.verified M hM
