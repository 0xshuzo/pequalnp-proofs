import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29378_aux
def base : List (List ℕ) := [[1, 9], [2, 11], [3, 12], [4, 13], [5, 6], [6, 15], [7, 8], [8, 16], [0, 17], [1, 10], [1, 2], [2, 3], [3, 4], [4, 14], [4, 5], [6, 7], [0, 8], [0, 1]]
def n : ℕ := 18
def s : ℕ := 3
def t : ℕ := 6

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
  [5, 7],
  [5, 11],
  [5, 15],
  [5, 17],
  [5, 21],
  [5, 23],
  [5, 27],
  [5, 29],
  [5, 31],
  [5, 33],
  [5, 35],
  [7, 9],
  [7, 13],
  [7, 17],
  [7, 21],
  [7, 25],
  [7, 35],
  [9, 11],
  [9, 15],
  [9, 23]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [9, 27],
  [9, 29],
  [9, 31],
  [9, 33],
  [11, 13],
  [11, 17],
  [11, 21],
  [11, 25],
  [11, 35],
  [13, 15],
  [13, 23],
  [13, 27],
  [13, 29],
  [13, 31],
  [13, 33],
  [15, 17],
  [15, 21],
  [15, 25],
  [15, 35],
  [17, 21]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [17, 23],
  [17, 27],
  [17, 29],
  [17, 31],
  [17, 33],
  [21, 23],
  [21, 27],
  [21, 29],
  [21, 31],
  [21, 33],
  [21, 35],
  [23, 25],
  [23, 35],
  [25, 27],
  [25, 29],
  [25, 31],
  [25, 33],
  [27, 35],
  [29, 35],
  [31, 35]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [33, 35],
  [73, 81],
  [75, 83],
  [75, 99],
  [75, 101],
  [75, 103],
  [81, 83],
  [81, 87],
  [81, 91],
  [81, 93],
  [81, 95],
  [81, 99],
  [81, 101],
  [81, 103],
  [81, 105],
  [83, 89],
  [83, 95],
  [83, 99],
  [83, 101],
  [83, 107]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [89, 99],
  [89, 101],
  [89, 103],
  [95, 99],
  [95, 101],
  [95, 103],
  [99, 103],
  [99, 107],
  [101, 103],
  [101, 107],
  [103, 107],
  [145, 147],
  [145, 161],
  [145, 167],
  [145, 171],
  [145, 173],
  [145, 179],
  [147, 149],
  [147, 159],
  [147, 163]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [147, 165],
  [147, 169],
  [147, 171],
  [147, 175],
  [147, 177],
  [149, 161],
  [149, 167],
  [149, 171],
  [149, 173],
  [149, 179],
  [159, 161],
  [159, 167],
  [159, 171],
  [159, 173],
  [159, 175],
  [159, 179],
  [161, 163],
  [161, 165],
  [161, 169],
  [161, 171]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [161, 173],
  [161, 175],
  [161, 177],
  [161, 179],
  [163, 167],
  [163, 171],
  [163, 173],
  [163, 179],
  [165, 167],
  [165, 171],
  [165, 173],
  [165, 179],
  [167, 169],
  [167, 175],
  [167, 177],
  [169, 171],
  [169, 173],
  [169, 179],
  [171, 173],
  [171, 175]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [171, 177],
  [171, 179],
  [173, 175],
  [173, 177],
  [173, 179],
  [175, 179],
  [177, 179],
  [181, 183],
  [181, 197],
  [181, 203],
  [181, 207],
  [181, 209],
  [181, 215],
  [183, 185],
  [183, 189],
  [183, 195],
  [183, 199],
  [183, 205],
  [183, 213],
  [185, 197]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [185, 203],
  [185, 207],
  [185, 209],
  [185, 215],
  [189, 195],
  [189, 197],
  [189, 203],
  [189, 207],
  [189, 209],
  [189, 213],
  [189, 215],
  [195, 197],
  [195, 203],
  [195, 207],
  [195, 209],
  [195, 215],
  [197, 199],
  [197, 205],
  [197, 213],
  [199, 201]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [199, 203],
  [199, 207],
  [199, 209],
  [199, 215],
  [201, 207],
  [203, 205],
  [203, 213],
  [205, 207],
  [205, 209],
  [205, 215],
  [207, 213],
  [209, 213],
  [213, 215],
  [253, 255],
  [253, 259],
  [253, 263],
  [253, 275],
  [253, 279],
  [253, 281],
  [253, 283]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [253, 287],
  [255, 261],
  [255, 265],
  [255, 271],
  [255, 277],
  [257, 273],
  [257, 279],
  [257, 281],
  [257, 283],
  [257, 287],
  [259, 261],
  [259, 265],
  [259, 271],
  [259, 277],
  [261, 263],
  [261, 275],
  [261, 279],
  [261, 281],
  [261, 283],
  [261, 287]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [263, 265],
  [263, 271],
  [263, 277],
  [265, 275],
  [265, 279],
  [265, 281],
  [265, 283],
  [265, 287],
  [271, 275],
  [271, 279],
  [271, 281],
  [271, 283],
  [271, 287],
  [273, 279],
  [273, 281],
  [273, 283],
  [273, 287],
  [275, 277],
  [277, 279],
  [277, 281]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [277, 283],
  [277, 287],
  [329, 331],
  [329, 335],
  [329, 337],
  [329, 339],
  [329, 341],
  [329, 347],
  [329, 351],
  [329, 353],
  [329, 355],
  [329, 357],
  [329, 359],
  [331, 333],
  [331, 337],
  [331, 341],
  [331, 349],
  [331, 359],
  [333, 335],
  [333, 337]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [333, 339],
  [333, 341],
  [333, 347],
  [333, 351],
  [333, 353],
  [333, 355],
  [333, 357],
  [333, 359],
  [335, 337],
  [335, 341],
  [335, 349],
  [335, 359],
  [337, 339],
  [337, 347],
  [337, 349],
  [337, 351],
  [337, 353],
  [337, 355],
  [337, 357],
  [339, 341]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [339, 349],
  [339, 359],
  [341, 347],
  [341, 349],
  [341, 351],
  [341, 353],
  [341, 355],
  [341, 357],
  [347, 349],
  [347, 359],
  [349, 351],
  [349, 353],
  [349, 355],
  [349, 357],
  [349, 359],
  [351, 359],
  [353, 359],
  [355, 359],
  [357, 359],
  [367, 369]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [367, 373],
  [367, 377],
  [367, 385],
  [367, 395],
  [369, 371],
  [369, 373],
  [369, 375],
  [369, 377],
  [369, 383],
  [369, 385],
  [369, 387],
  [369, 389],
  [369, 391],
  [369, 393],
  [369, 395],
  [371, 373],
  [371, 377],
  [371, 385],
  [371, 395],
  [373, 375]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [373, 383],
  [373, 385],
  [373, 387],
  [373, 389],
  [373, 391],
  [373, 393],
  [375, 377],
  [375, 385],
  [375, 395],
  [377, 383],
  [377, 385],
  [377, 387],
  [377, 389],
  [377, 391],
  [377, 393],
  [383, 385],
  [383, 395],
  [385, 387],
  [385, 389],
  [385, 391]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [385, 393],
  [385, 395],
  [387, 395],
  [389, 395],
  [391, 395],
  [393, 395],
  [397, 405],
  [397, 407],
  [397, 417],
  [397, 421],
  [397, 423],
  [397, 425],
  [397, 427],
  [405, 407],
  [405, 411],
  [405, 415],
  [405, 417],
  [405, 423],
  [405, 425],
  [405, 427]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [405, 429],
  [407, 411],
  [407, 415],
  [407, 417],
  [407, 421],
  [407, 423],
  [407, 425],
  [407, 427],
  [407, 429],
  [411, 417],
  [411, 421],
  [411, 423],
  [411, 425],
  [411, 427],
  [415, 417],
  [415, 421],
  [415, 423],
  [415, 425],
  [415, 427],
  [417, 421]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [417, 423],
  [417, 425],
  [417, 427],
  [417, 429],
  [421, 423],
  [421, 425],
  [421, 427],
  [421, 429],
  [423, 427],
  [423, 429],
  [425, 427],
  [425, 429],
  [427, 429],
  [433, 435],
  [433, 449],
  [433, 455],
  [433, 459],
  [433, 461],
  [433, 467],
  [435, 437]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [435, 443],
  [435, 447],
  [435, 451],
  [435, 453],
  [435, 455],
  [435, 459],
  [435, 461],
  [435, 463],
  [435, 465],
  [437, 449],
  [437, 455],
  [437, 459],
  [437, 461],
  [437, 467],
  [443, 449],
  [443, 455],
  [443, 459],
  [443, 461],
  [443, 467],
  [447, 449]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [447, 455],
  [447, 459],
  [447, 461],
  [447, 467],
  [449, 451],
  [449, 453],
  [449, 459],
  [449, 461],
  [449, 463],
  [449, 465],
  [451, 455],
  [451, 459],
  [451, 461],
  [451, 467],
  [453, 455],
  [453, 459],
  [453, 461],
  [453, 467],
  [455, 459],
  [455, 461]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [455, 463],
  [455, 465],
  [459, 461],
  [459, 463],
  [459, 465],
  [459, 467],
  [461, 463],
  [461, 465],
  [461, 467],
  [463, 467],
  [465, 467],
  [469, 471],
  [469, 479],
  [469, 481],
  [469, 485],
  [469, 491],
  [469, 493],
  [469, 499],
  [469, 503],
  [471, 473]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [471, 475],
  [471, 483],
  [471, 487],
  [471, 489],
  [471, 493],
  [471, 501],
  [473, 479],
  [473, 481],
  [473, 485],
  [473, 491],
  [473, 499],
  [473, 503],
  [475, 479],
  [475, 481],
  [475, 485],
  [475, 499],
  [479, 483],
  [479, 487],
  [479, 489],
  [479, 493]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [479, 501],
  [481, 483],
  [481, 487],
  [481, 489],
  [481, 493],
  [481, 501],
  [483, 485],
  [483, 491],
  [483, 493],
  [483, 499],
  [483, 503],
  [485, 487],
  [485, 489],
  [485, 493],
  [485, 501],
  [487, 491],
  [487, 493],
  [487, 499],
  [487, 503],
  [489, 491]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [489, 493],
  [489, 499],
  [489, 503],
  [491, 493],
  [491, 501],
  [493, 499],
  [493, 501],
  [493, 503],
  [499, 501],
  [501, 503],
  [505, 507],
  [505, 511],
  [505, 521],
  [505, 527],
  [505, 529],
  [505, 531],
  [505, 535],
  [505, 539],
  [507, 509],
  [507, 517]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [507, 519],
  [507, 523],
  [507, 525],
  [507, 529],
  [507, 535],
  [507, 537],
  [509, 511],
  [509, 521],
  [509, 527],
  [509, 529],
  [509, 531],
  [509, 535],
  [509, 539],
  [511, 517],
  [511, 519],
  [511, 523],
  [511, 525],
  [511, 529],
  [511, 535],
  [511, 537]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [517, 521],
  [517, 525],
  [517, 527],
  [517, 529],
  [517, 531],
  [517, 535],
  [517, 539],
  [519, 521],
  [519, 527],
  [519, 529],
  [519, 531],
  [519, 535],
  [519, 539],
  [521, 523],
  [521, 525],
  [521, 529],
  [521, 535],
  [521, 537],
  [523, 527],
  [523, 529]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [523, 531],
  [523, 535],
  [523, 539],
  [525, 527],
  [525, 529],
  [525, 531],
  [525, 535],
  [525, 539],
  [527, 529],
  [527, 535],
  [527, 537],
  [529, 531],
  [529, 535],
  [529, 537],
  [529, 539],
  [531, 535],
  [531, 537],
  [535, 537],
  [535, 539],
  [537, 539]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [541, 545],
  [541, 549],
  [541, 565],
  [541, 573],
  [541, 575],
  [543, 549],
  [543, 565],
  [545, 549],
  [545, 557],
  [545, 559],
  [545, 561],
  [545, 565],
  [545, 573],
  [545, 575],
  [549, 557],
  [549, 559],
  [549, 561],
  [549, 563],
  [549, 565],
  [549, 567]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [549, 569],
  [549, 573],
  [549, 575],
  [557, 561],
  [557, 565],
  [559, 565],
  [559, 573],
  [559, 575],
  [561, 565],
  [561, 573],
  [561, 575],
  [563, 565],
  [565, 567],
  [565, 569],
  [565, 573],
  [565, 575],
  [573, 575],
  [579, 585],
  [579, 589],
  [579, 601]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [581, 585],
  [581, 589],
  [581, 595],
  [581, 597],
  [581, 601],
  [581, 611],
  [583, 585],
  [583, 589],
  [583, 601],
  [585, 587],
  [585, 595],
  [585, 597],
  [585, 599],
  [585, 603],
  [585, 605],
  [585, 607],
  [585, 611],
  [587, 589],
  [587, 601],
  [589, 595]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [589, 597],
  [589, 599],
  [589, 603],
  [589, 605],
  [589, 607],
  [589, 611],
  [595, 597],
  [595, 601],
  [595, 611],
  [597, 601],
  [597, 611],
  [599, 601],
  [601, 603],
  [601, 605],
  [601, 607],
  [601, 611],
  [580, 584, 588, 594, 596, 600],
  [368, 372, 376, 384, 394],
  [328, 332, 336, 340, 348, 358],
  [74, 80, 88, 94, 98, 100, 106, 144, 148, 158, 162, 164, 174, 176]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [74, 80, 88, 94, 106, 144, 148, 158, 162, 164, 170, 172, 174, 176],
  [6, 10, 14, 20, 22, 26, 28, 30, 32, 34, 580, 584, 588, 600],
  [396, 414, 416, 420, 422, 424, 428, 506, 516, 518, 520, 526, 534, 538],
  [504, 508, 516, 518, 522, 524, 528, 534, 536],
  [146, 158, 160, 166, 170, 172, 174, 178, 396, 404, 414, 416, 420, 428],
  [4, 8, 12, 16, 20, 24, 34],
  [4, 6, 8, 10, 20, 22, 24, 26, 28, 34, 180, 194, 196, 212],
  [544, 548, 564, 572, 578, 582, 586, 594, 596, 598, 602, 604, 606, 610],
  [396, 406, 410, 414, 416, 422, 424, 426, 428],
  [182, 188, 196, 202, 214, 396, 406, 410, 414, 416, 420, 422, 424, 428],
  [252, 256, 260, 264, 270, 276, 286, 330, 334, 338, 346, 350, 352, 354],
  [396, 404, 406, 414, 416, 420, 422, 424, 426, 428, 542, 556, 562, 574],
  [366, 368, 370, 376, 382, 384, 386, 388, 390, 394, 540, 558, 560, 572],
  [434, 442, 454, 458, 460, 462, 540, 544, 556, 558, 560, 564, 572, 574],
  [144, 148, 158, 160, 162, 164, 168, 172, 174, 176, 434, 454, 458, 466],
  [144, 148, 158, 162, 164, 168, 170, 172, 174, 176, 434, 448, 454, 466],
  [366, 370, 376, 382, 384, 386, 388, 390, 394, 540, 548, 558, 560, 572],
  [252, 260, 264, 270, 272, 276, 366, 370, 374, 382, 386, 388, 390, 394],
  [396, 410, 414, 416, 422, 428, 470, 478, 480, 484, 490, 492, 498, 502],
  [420, 422, 468, 470, 478, 480, 482, 484, 486, 488, 490, 498, 500, 502]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [468, 472, 478, 480, 482, 486, 488, 492, 498, 500],
  [146, 160, 166, 170, 172, 178, 396, 404, 410, 414, 416, 420, 426, 428],
  [180, 182, 184, 194, 196, 198, 200, 204, 212, 214, 442, 454, 458, 460],
  [182, 194, 196, 202, 212, 214, 396, 404, 406, 414, 416, 420, 422, 424],
  [144, 148, 158, 160, 162, 164, 168, 172, 174, 176, 178, 434, 454, 458],
  [396, 410, 414, 416, 422, 424, 426, 428, 506, 516, 520, 526, 528, 538],
  [80, 82, 98, 100, 102, 540, 542, 544, 556, 558, 560, 562, 572, 574],
  [366, 370, 376, 382, 386, 388, 390, 394, 540, 548, 558, 560, 564, 572],
  [330, 334, 346, 350, 352, 354, 358, 540, 544, 548, 556, 558, 564, 572],
  [328, 330, 332, 334, 346, 348, 350, 352, 354, 540, 556, 558, 572, 574],
  [540, 544, 548, 556, 558, 560, 564, 572],
  [540, 544, 548, 558, 560, 564, 572],
  [404, 406, 420, 422, 424, 426, 540, 542, 556, 558, 560, 562, 572, 574],
  [180, 184, 188, 194, 198, 204, 212, 330, 334, 340, 346, 350, 352, 358],
  [74, 80, 94, 98, 100, 106, 144, 148, 158, 160, 162, 164, 174, 176],
  [6, 10, 16, 22, 26, 28, 34, 180, 184, 188, 194, 200, 204, 212],
  [4, 6, 10, 20, 22, 26, 28, 180, 188, 194, 196, 204, 212, 214],
  [252, 256, 260, 264, 270, 272, 276],
  [366, 368, 370, 382, 384, 386, 388, 390, 540, 556, 558, 560, 572, 574],
  [72, 82, 86, 90, 92, 94, 98, 100, 102, 104, 368, 372, 376, 394]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [372, 376, 382, 384, 394, 432, 442, 446, 450, 452, 458, 460, 462, 464],
  [336, 340, 346, 358, 396, 404, 406, 410, 414, 420, 422, 424, 426, 428],
  [252, 264, 270, 272, 286, 366, 368, 370, 374, 382, 384, 386, 388, 390],
  [80, 94, 98, 144, 146, 148, 158, 160, 162, 164, 172, 174, 176, 178],
  [74, 80, 94, 98, 144, 148, 158, 160, 162, 164, 172, 174, 176, 178],
  [254, 258, 262, 274, 278, 280, 282, 286, 540, 544, 548, 558, 560, 564],
  [330, 334, 338, 346, 350, 352, 354, 356, 580, 584, 588, 594, 600, 610],
  [144, 148, 158, 162, 164, 168, 174, 176, 434, 448, 454, 458, 460, 466],
  [6, 10, 14, 22, 26, 28, 30, 32, 580, 584, 588, 596, 600, 610],
  [366, 370, 374, 382, 386, 388, 390, 392, 584, 588, 594, 596, 600, 610],
  [330, 346, 350, 352, 504, 508, 516, 518, 520, 522, 528, 534, 536, 538],
  [366, 370, 374, 382, 384, 386, 388, 390, 392, 584, 588, 594, 596, 610],
  [146, 160, 166, 170, 174, 178, 396, 404, 410, 414, 416, 420, 424, 428, 468, 472, 474, 482, 486, 488, 492, 500],
  [182, 196, 202, 206, 208, 214, 396, 404, 406, 410, 414, 416, 420, 428, 504, 508, 510, 518, 522, 524, 528, 536],
  [80, 82, 94, 102, 510, 526, 528, 534, 540, 542, 544, 556, 558, 560, 566, 568, 572, 574],
  [442, 454, 458, 462, 510, 526, 530, 534, 540, 542, 544, 556, 558, 560, 564, 568, 572, 574],
  [396, 404, 406, 410, 414, 416, 426, 428, 432, 436, 442, 446, 450, 452, 462, 464, 504, 508, 510, 518, 522, 524, 534, 536],
  [434, 442, 448, 454, 462, 466, 506, 510, 520, 526, 534, 538, 540, 544, 558, 560, 564, 566, 568, 572],
  [367],
  [581, 382, 386, 388, 390, 392, 370, 374]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [331],
  [597, 346, 350, 352, 354, 356, 334, 338],
  [145, 428, 426, 420, 396, 404, 410, 414, 416],
  [177, 428, 426, 420, 396, 404, 410, 414, 416],
  [159, 428, 426, 420, 416, 396, 404, 410, 414],
  [24, 4, 8, 20, 22, 34, 180, 194, 196, 212, 16],
  [4, 34, 22, 180, 188, 194, 196, 204, 212, 214, 8, 20, 16],
  [35, 214, 212, 180, 188, 194, 196, 204],
  [5, 28, 580, 584, 588, 596, 600],
  [31],
  [33],
  [390, 370, 384, 386, 388, 382, 540, 548, 558, 560, 572, 556, 574],
  [391],
  [585, 548, 564, 572, 544],
  [594, 586, 548, 596, 544, 582, 572, 578, 598, 602, 604, 564, 610, 392, 382, 386, 388, 384, 370, 374],
  [13, 26, 596, 600, 22, 584, 580, 588, 610],
  [26, 22, 596, 600, 584, 580, 588, 610, 20, 16, 34, 4, 24],
  [27],
  [371],
  [393]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [25, 580, 584, 596, 600, 588, 610],
  [17, 14, 584, 580, 600, 22, 596, 588, 610],
  [28, 6, 580, 588, 610, 600, 34, 596, 22, 584, 14],
  [29, 16, 580, 588, 610, 600, 34, 584, 596, 12],
  [14, 34, 580, 588, 610, 600, 584, 596, 22],
  [34, 22, 580, 588, 610, 600, 596, 584],
  [22, 580, 584, 588, 596, 600, 610],
  [23],
  [179, 434, 448, 466, 454],
  [426, 414, 404, 416, 420, 396, 428, 542, 556, 562, 574, 178, 170, 166, 160, 146, 172],
  [573, 262, 254, 278, 274, 282, 286, 258, 280],
  [374, 594, 548, 596, 572, 564, 610, 544, 382, 386, 388, 384],
  [375],
  [386, 382, 610, 548, 572, 564, 544, 596, 388, 384],
  [387],
  [383],
  [596, 548, 564, 544, 572, 388, 384],
  [355],
  [337, 597],
  [339]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [341, 597],
  [335],
  [389],
  [572, 564, 352, 348, 332, 346, 328, 596, 350, 544, 384],
  [283],
  [277, 573],
  [281],
  [353],
  [270, 260, 286, 252, 276, 264, 350, 346],
  [545, 350, 328, 348, 332, 346],
  [565, 350, 328, 348, 332, 346],
  [575, 394, 376],
  [540, 558, 376, 394, 572, 350, 348, 332, 346, 328],
  [589, 548, 544, 572, 564],
  [610, 548, 596, 572, 564, 544],
  [548, 572, 596, 564, 544],
  [572, 350, 348, 332, 346, 328, 596],
  [611],
  [271, 544, 560, 564, 540, 548, 558],
  [253, 564, 544, 560, 540, 548, 558]
]

def rowsAtPart39 : Array (List ℕ) := #[
  [279, 350, 346],
  [351],
  [346, 540, 572, 544, 548, 558, 564],
  [347],
  [286, 260, 544, 548, 558, 564, 540],
  [260, 540, 548, 558, 564, 544],
  [540, 558, 548, 544, 564],
  [597, 358],
  [544, 596, 564, 548],
  [545],
  [597],
  [171, 454, 458, 434],
  [149, 172, 178, 170, 174, 160, 158, 396, 404, 414, 416, 420, 428],
  [169, 172, 178, 170, 174, 160, 158, 396, 404, 414, 416, 420, 428],
  [167, 148, 458, 448, 158, 176, 174, 434, 168, 144, 454, 460, 466],
  [172, 174, 458, 448, 434, 454, 460, 466, 426, 428, 160, 404, 396, 416, 420, 410, 414],
  [174, 160, 458, 448, 454, 460, 466, 426, 428, 434, 404, 396, 416, 420, 410, 414],
  [160, 448, 428, 404, 396, 416, 420, 410, 414, 458, 426, 454, 460, 466, 434],
  [463, 460, 428, 404, 396, 416, 420, 410, 414, 458, 426, 434],
  [161, 448, 434, 466, 454]
]

def rowsAtPart40 : Array (List ℕ) := #[
  [99, 510, 558, 572, 526, 528, 534, 540, 542, 556, 574, 560, 566, 568],
  [83, 148, 144, 176, 158, 162, 164, 174],
  [527],
  [511],
  [459, 434, 564, 466, 454, 520, 534, 538, 540, 448, 558, 560, 506, 572],
  [435, 454, 540, 564, 530, 534, 542, 556, 558, 560, 572, 574],
  [520, 538, 534, 564, 434, 459, 540, 558, 560, 572],
  [521],
  [539],
  [397, 420, 560, 542, 572, 556, 558, 540, 562, 574],
  [415, 542, 560, 572, 556, 558, 540, 562, 574],
  [516, 518, 528, 534, 426, 422, 396, 414, 410, 424, 428, 416],
  [368, 376, 90, 92, 72, 82, 86, 100, 94, 102, 104, 98, 394, 572, 540, 558, 560],
  [377, 574, 572, 560, 558, 556, 540],
  [421],
  [562, 416, 406, 424, 396, 426, 422, 428, 560, 572, 556, 558, 540, 542, 574],
  [563],
  [542, 574, 406, 426, 422, 428, 560, 572, 556, 558, 540, 424],
  [543],
  [575]
]

def rowsAtPart41 : Array (List ℕ) := #[
  [99, 94, 170, 172, 158, 148, 144, 162, 164, 174, 176],
  [95, 572, 558, 560, 540, 556],
  [405, 556, 540, 560, 572, 558],
  [417, 556, 540, 560, 572, 558],
  [101, 170, 174, 172, 158, 148, 144, 162, 94, 80, 164, 176],
  [179, 148, 172, 158, 174, 144, 162, 80, 176, 572, 558, 82, 540, 556, 560, 98],
  [100, 164, 98, 80, 148, 158, 144, 162, 174, 176, 572, 558, 82, 540, 556, 560],
  [164, 148, 174, 158, 144, 162, 172, 80, 98, 176, 572, 558, 82, 540, 556, 560],
  [149, 174, 172, 158, 396, 404, 414, 416, 428],
  [368, 90, 82, 98, 86, 92, 102, 104, 72, 100, 572, 540, 558, 560, 556],
  [535, 528, 422, 396, 414, 410, 424, 428, 416, 426],
  [516, 528, 410, 426, 422, 396, 414, 424, 428, 416],
  [529, 424, 422, 414, 396, 428, 416],
  [459, 534, 564],
  [426, 516, 422, 396, 424, 428, 556, 560, 572, 558, 540],
  [177, 170, 416, 172, 158, 174, 178, 396, 160, 414, 404, 428],
  [145, 170, 416, 172, 158, 174, 178, 396, 160, 414, 404, 428],
  [531],
  [561],
  [429, 572, 556, 558, 540]
]

def rowsAtPart42 : Array (List ℕ) := #[
  [171, 80, 98, 174, 160, 158, 148, 172, 94, 74, 178],
  [163, 170, 416, 428, 172, 174, 178, 396, 160, 414, 158, 404],
  [101, 158, 416, 428, 172, 174, 178, 396, 160, 414, 404, 94, 98],
  [165, 170, 416, 428, 172, 174, 178, 396, 160, 414, 158, 404],
  [170, 176, 98, 372, 394, 158, 144, 174, 368, 572, 558, 540, 556, 172, 178, 160],
  [176, 144, 98, 372, 394, 174, 368, 158, 172, 178, 160, 572, 558, 540, 556],
  [81, 394, 368, 376, 372],
  [485, 472, 178, 166, 160, 396, 404, 428, 414, 416, 424, 174, 410, 170, 146],
  [471, 472, 178, 166, 160, 396, 404, 428, 414, 416, 424, 174, 410, 170, 486, 146],
  [481, 166, 178, 174, 160, 396, 404, 428, 414, 416, 424, 410, 170, 146],
  [488, 482, 500, 468, 394, 486, 492, 376, 174, 178, 166, 160, 396, 404, 428, 414, 416, 424, 472, 410, 170, 146],
  [489, 422, 416, 428, 396, 414, 410],
  [483, 422, 416, 428, 396, 414, 410],
  [491, 486, 482, 394, 488, 492, 376, 174, 178, 166, 160, 396, 404, 428, 414, 416, 424, 410, 170, 146],
  [501, 484, 416, 428, 396, 480, 410, 414, 490, 470, 492, 422],
  [472, 486, 416, 428, 396, 410, 414, 470, 492, 394, 422, 376, 174, 178, 166, 160, 404, 424, 170, 146],
  [486, 470, 492, 376, 416, 428, 396, 410, 414, 394, 422, 174, 178, 166, 160, 404, 424, 170, 146],
  [470, 492, 416, 428, 396, 410, 414, 422, 376, 394, 174, 178, 166, 160, 404, 424, 170, 146],
  [471, 166, 178, 160, 396, 404, 428, 414, 416, 424, 174, 410, 170, 146],
  [159, 416, 428, 396, 414, 376, 394, 556, 404]
]

def rowsAtPart43 : Array (List ℕ) := #[
  [29],
  [209, 340, 358],
  [181, 504, 518, 536, 404, 396, 406, 410, 416, 414, 428, 508, 522, 524, 528],
  [504, 508, 522, 518, 528, 536, 214, 196, 208, 202, 182, 404, 396, 406, 410, 416, 414, 428, 206],
  [573],
  [534, 528, 558, 368, 540, 556, 158, 144, 174, 176, 178, 160, 372, 394, 568, 566],
  [407, 516, 558, 540, 556],
  [461, 504, 410, 414, 416, 426, 428, 396, 404, 518, 524, 534, 406, 508, 522, 536],
  [175, 426, 416, 428, 404, 178, 160, 396, 410, 414],
  [443, 460, 428, 396, 416, 404, 414, 410, 160, 426],
  [449, 462, 504, 414, 416, 426, 428, 396, 404, 518, 524, 534, 406, 410, 508, 442, 522, 536],
  [437, 434, 428, 396, 416, 404, 414, 458, 410, 160, 460, 426, 448],
  [467, 462, 504, 414, 416, 426, 428, 396, 404, 518, 524, 534, 406, 410, 436, 508, 442, 522, 536],
  [434, 458, 504, 414, 416, 426, 428, 396, 404, 518, 524, 534, 406, 508, 522, 536, 410, 160, 460, 174],
  [435, 524, 504, 414, 416, 426, 428, 396, 404, 518, 410, 534, 406, 508, 442, 522, 536],
  [522, 504, 410, 414, 416, 426, 428, 396, 404, 518, 534, 406, 508, 536, 160, 460, 174, 196, 214, 208, 202, 182, 206],
  [565, 528, 534, 158, 144, 174, 176, 178, 160],
  [385, 528, 534, 158, 144, 174, 176, 178, 160],
  [434, 384, 442, 458, 460, 564, 428, 404, 396, 416, 410, 414, 426],
  [528, 460, 534, 428, 404, 396, 416, 410, 414, 426, 178, 160]
]

def rowsAtPart44 : Array (List ℕ) := #[
  [460, 534, 414, 416, 426, 428, 396, 404, 410, 406, 160, 196, 214, 208, 202, 182, 206, 178],
  [529, 461, 414, 416, 426, 428, 396, 404, 410, 534, 406],
  [534, 406, 160, 414, 416, 426, 428, 396, 404, 410, 178, 196, 214, 208, 202, 182, 206],
  [406, 426, 214, 208, 202, 182, 404, 396, 410, 416, 414, 428, 206, 160, 196, 178],
  [426, 202, 404, 396, 416, 410, 414, 178, 160, 214, 208, 428, 182, 206, 196],
  [213, 188, 428, 214, 396, 410, 414, 416, 404, 178, 160, 208],
  [189, 208, 396, 404, 414, 416, 410, 178, 160, 214, 428],
  [341],
  [359],
  [215],
  [183],
  [427, 202, 188, 196],
  [10, 6, 212, 180, 188, 194, 204, 184],
  [11, 196, 194, 212, 180],
  [184, 204, 212, 180, 188, 194],
  [337],
  [203],
  [417],
  [549, 415],
  [415]
]

def rowsAtPart45 : Array (List ℕ) := #[
  [197],
  [410, 160, 178, 396, 404, 428],
  [411, 540, 556, 558],
  [161, 558, 556, 80, 540],
  [548],
  [459, 179],
  [460, 426, 434, 160],
  [461, 179],
  [427],
  [443, 161],
  [460, 434],
  [434],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 460 then (if i < 220 then (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 160 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD [])) else (if i < 180 then rowsAtPart8[i-160]?.getD [] else (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD [])))) else (if i < 340 then (if i < 280 then (if i < 240 then rowsAtPart11[i-220]?.getD [] else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD [])) else (if i < 300 then rowsAtPart14[i-280]?.getD [] else (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD []))) else (if i < 400 then (if i < 360 then rowsAtPart17[i-340]?.getD [] else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD [])) else (if i < 420 then rowsAtPart20[i-400]?.getD [] else (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD []))))) else (if i < 680 then (if i < 560 then (if i < 500 then (if i < 480 then rowsAtPart23[i-460]?.getD [] else rowsAtPart24[i-480]?.getD []) else (if i < 520 then rowsAtPart25[i-500]?.getD [] else (if i < 540 then rowsAtPart26[i-520]?.getD [] else rowsAtPart27[i-540]?.getD []))) else (if i < 620 then (if i < 580 then rowsAtPart28[i-560]?.getD [] else (if i < 600 then rowsAtPart29[i-580]?.getD [] else rowsAtPart30[i-600]?.getD [])) else (if i < 640 then rowsAtPart31[i-620]?.getD [] else (if i < 660 then rowsAtPart32[i-640]?.getD [] else rowsAtPart33[i-660]?.getD [])))) else (if i < 800 then (if i < 740 then (if i < 700 then rowsAtPart34[i-680]?.getD [] else (if i < 720 then rowsAtPart35[i-700]?.getD [] else rowsAtPart36[i-720]?.getD [])) else (if i < 760 then rowsAtPart37[i-740]?.getD [] else (if i < 780 then rowsAtPart38[i-760]?.getD [] else rowsAtPart39[i-780]?.getD []))) else (if i < 860 then (if i < 820 then rowsAtPart40[i-800]?.getD [] else (if i < 840 then rowsAtPart41[i-820]?.getD [] else rowsAtPart42[i-840]?.getD [])) else (if i < 880 then rowsAtPart43[i-860]?.getD [] else (if i < 900 then rowsAtPart44[i-880]?.getD [] else rowsAtPart45[i-900]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 3),
  (1, 0, 2, 5),
  (1, 0, 2, 7),
  (1, 0, 2, 8),
  (1, 0, 2, 10),
  (1, 0, 2, 11),
  (1, 0, 2, 13),
  (1, 0, 2, 14),
  (1, 0, 2, 15),
  (1, 0, 2, 16),
  (1, 0, 2, 17),
  (1, 0, 3, 4),
  (1, 0, 3, 6),
  (1, 0, 3, 8),
  (1, 0, 3, 10),
  (1, 0, 3, 12),
  (1, 0, 3, 17),
  (1, 0, 4, 5),
  (1, 0, 4, 7),
  (1, 0, 4, 11)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 4, 13),
  (1, 0, 4, 14),
  (1, 0, 4, 15),
  (1, 0, 4, 16),
  (1, 0, 5, 6),
  (1, 0, 5, 8),
  (1, 0, 5, 10),
  (1, 0, 5, 12),
  (1, 0, 5, 17),
  (1, 0, 6, 7),
  (1, 0, 6, 11),
  (1, 0, 6, 13),
  (1, 0, 6, 14),
  (1, 0, 6, 15),
  (1, 0, 6, 16),
  (1, 0, 7, 8),
  (1, 0, 7, 10),
  (1, 0, 7, 12),
  (1, 0, 7, 17),
  (1, 0, 8, 10)
]

def keysAtPart2 : Array (Key) := #[
  (1, 0, 8, 11),
  (1, 0, 8, 13),
  (1, 0, 8, 14),
  (1, 0, 8, 15),
  (1, 0, 8, 16),
  (1, 0, 10, 11),
  (1, 0, 10, 13),
  (1, 0, 10, 14),
  (1, 0, 10, 15),
  (1, 0, 10, 16),
  (1, 0, 10, 17),
  (1, 0, 11, 12),
  (1, 0, 11, 17),
  (1, 0, 12, 13),
  (1, 0, 12, 14),
  (1, 0, 12, 15),
  (1, 0, 12, 16),
  (1, 0, 13, 17),
  (1, 0, 14, 17),
  (1, 0, 15, 17)
]

def keysAtPart3 : Array (Key) := #[
  (1, 0, 16, 17),
  (1, 2, 0, 4),
  (1, 2, 1, 5),
  (1, 2, 1, 13),
  (1, 2, 1, 14),
  (1, 2, 1, 15),
  (1, 2, 4, 5),
  (1, 2, 4, 7),
  (1, 2, 4, 9),
  (1, 2, 4, 10),
  (1, 2, 4, 11),
  (1, 2, 4, 13),
  (1, 2, 4, 14),
  (1, 2, 4, 15),
  (1, 2, 4, 16),
  (1, 2, 5, 8),
  (1, 2, 5, 11),
  (1, 2, 5, 13),
  (1, 2, 5, 14),
  (1, 2, 5, 17)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 8, 13),
  (1, 2, 8, 14),
  (1, 2, 8, 15),
  (1, 2, 11, 13),
  (1, 2, 11, 14),
  (1, 2, 11, 15),
  (1, 2, 13, 15),
  (1, 2, 13, 17),
  (1, 2, 14, 15),
  (1, 2, 14, 17),
  (1, 2, 15, 17),
  (1, 4, 0, 1),
  (1, 4, 0, 8),
  (1, 4, 0, 11),
  (1, 4, 0, 13),
  (1, 4, 0, 14),
  (1, 4, 0, 17),
  (1, 4, 1, 2),
  (1, 4, 1, 7),
  (1, 4, 1, 9)
]

def keysAtPart5 : Array (Key) := #[
  (1, 4, 1, 10),
  (1, 4, 1, 12),
  (1, 4, 1, 13),
  (1, 4, 1, 15),
  (1, 4, 1, 16),
  (1, 4, 2, 8),
  (1, 4, 2, 11),
  (1, 4, 2, 13),
  (1, 4, 2, 14),
  (1, 4, 2, 17),
  (1, 4, 7, 8),
  (1, 4, 7, 11),
  (1, 4, 7, 13),
  (1, 4, 7, 14),
  (1, 4, 7, 15),
  (1, 4, 7, 17),
  (1, 4, 8, 9),
  (1, 4, 8, 10),
  (1, 4, 8, 12),
  (1, 4, 8, 13)
]

def keysAtPart6 : Array (Key) := #[
  (1, 4, 8, 14),
  (1, 4, 8, 15),
  (1, 4, 8, 16),
  (1, 4, 8, 17),
  (1, 4, 9, 11),
  (1, 4, 9, 13),
  (1, 4, 9, 14),
  (1, 4, 9, 17),
  (1, 4, 10, 11),
  (1, 4, 10, 13),
  (1, 4, 10, 14),
  (1, 4, 10, 17),
  (1, 4, 11, 12),
  (1, 4, 11, 15),
  (1, 4, 11, 16),
  (1, 4, 12, 13),
  (1, 4, 12, 14),
  (1, 4, 12, 17),
  (1, 4, 13, 14),
  (1, 4, 13, 15)
]

def keysAtPart7 : Array (Key) := #[
  (1, 4, 13, 16),
  (1, 4, 13, 17),
  (1, 4, 14, 15),
  (1, 4, 14, 16),
  (1, 4, 14, 17),
  (1, 4, 15, 17),
  (1, 4, 16, 17),
  (1, 5, 0, 1),
  (1, 5, 0, 8),
  (1, 5, 0, 11),
  (1, 5, 0, 13),
  (1, 5, 0, 14),
  (1, 5, 0, 17),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 7),
  (1, 5, 1, 9),
  (1, 5, 1, 12),
  (1, 5, 1, 16),
  (1, 5, 2, 8)
]

def keysAtPart8 : Array (Key) := #[
  (1, 5, 2, 11),
  (1, 5, 2, 13),
  (1, 5, 2, 14),
  (1, 5, 2, 17),
  (1, 5, 4, 7),
  (1, 5, 4, 8),
  (1, 5, 4, 11),
  (1, 5, 4, 13),
  (1, 5, 4, 14),
  (1, 5, 4, 16),
  (1, 5, 4, 17),
  (1, 5, 7, 8),
  (1, 5, 7, 11),
  (1, 5, 7, 13),
  (1, 5, 7, 14),
  (1, 5, 7, 17),
  (1, 5, 8, 9),
  (1, 5, 8, 12),
  (1, 5, 8, 16),
  (1, 5, 9, 10)
]

def keysAtPart9 : Array (Key) := #[
  (1, 5, 9, 11),
  (1, 5, 9, 13),
  (1, 5, 9, 14),
  (1, 5, 9, 17),
  (1, 5, 10, 13),
  (1, 5, 11, 12),
  (1, 5, 11, 16),
  (1, 5, 12, 13),
  (1, 5, 12, 14),
  (1, 5, 12, 17),
  (1, 5, 13, 16),
  (1, 5, 14, 16),
  (1, 5, 16, 17),
  (1, 7, 0, 1),
  (1, 7, 0, 3),
  (1, 7, 0, 5),
  (1, 7, 0, 11),
  (1, 7, 0, 13),
  (1, 7, 0, 14),
  (1, 7, 0, 15)
]

def keysAtPart10 : Array (Key) := #[
  (1, 7, 0, 17),
  (1, 7, 1, 4),
  (1, 7, 1, 6),
  (1, 7, 1, 9),
  (1, 7, 1, 12),
  (1, 7, 2, 10),
  (1, 7, 2, 13),
  (1, 7, 2, 14),
  (1, 7, 2, 15),
  (1, 7, 2, 17),
  (1, 7, 3, 4),
  (1, 7, 3, 6),
  (1, 7, 3, 9),
  (1, 7, 3, 12),
  (1, 7, 4, 5),
  (1, 7, 4, 11),
  (1, 7, 4, 13),
  (1, 7, 4, 14),
  (1, 7, 4, 15),
  (1, 7, 4, 17)
]

def keysAtPart11 : Array (Key) := #[
  (1, 7, 5, 6),
  (1, 7, 5, 9),
  (1, 7, 5, 12),
  (1, 7, 6, 11),
  (1, 7, 6, 13),
  (1, 7, 6, 14),
  (1, 7, 6, 15),
  (1, 7, 6, 17),
  (1, 7, 9, 11),
  (1, 7, 9, 13),
  (1, 7, 9, 14),
  (1, 7, 9, 15),
  (1, 7, 9, 17),
  (1, 7, 10, 13),
  (1, 7, 10, 14),
  (1, 7, 10, 15),
  (1, 7, 10, 17),
  (1, 7, 11, 12),
  (1, 7, 12, 13),
  (1, 7, 12, 14)
]

def keysAtPart12 : Array (Key) := #[
  (1, 7, 12, 15),
  (1, 7, 12, 17),
  (1, 9, 2, 3),
  (1, 9, 2, 5),
  (1, 9, 2, 6),
  (1, 9, 2, 7),
  (1, 9, 2, 8),
  (1, 9, 2, 11),
  (1, 9, 2, 13),
  (1, 9, 2, 14),
  (1, 9, 2, 15),
  (1, 9, 2, 16),
  (1, 9, 2, 17),
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 8),
  (1, 9, 3, 12),
  (1, 9, 3, 17),
  (1, 9, 4, 5),
  (1, 9, 4, 6)
]

def keysAtPart13 : Array (Key) := #[
  (1, 9, 4, 7),
  (1, 9, 4, 8),
  (1, 9, 4, 11),
  (1, 9, 4, 13),
  (1, 9, 4, 14),
  (1, 9, 4, 15),
  (1, 9, 4, 16),
  (1, 9, 4, 17),
  (1, 9, 5, 6),
  (1, 9, 5, 8),
  (1, 9, 5, 12),
  (1, 9, 5, 17),
  (1, 9, 6, 7),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 9, 6, 14),
  (1, 9, 6, 15),
  (1, 9, 6, 16),
  (1, 9, 7, 8)
]

def keysAtPart14 : Array (Key) := #[
  (1, 9, 7, 12),
  (1, 9, 7, 17),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 8, 14),
  (1, 9, 8, 15),
  (1, 9, 8, 16),
  (1, 9, 11, 12),
  (1, 9, 11, 17),
  (1, 9, 12, 13),
  (1, 9, 12, 14),
  (1, 9, 12, 15),
  (1, 9, 12, 16),
  (1, 9, 12, 17),
  (1, 9, 13, 17),
  (1, 9, 14, 17),
  (1, 9, 15, 17),
  (1, 9, 16, 17),
  (1, 10, 3, 4)
]

def keysAtPart15 : Array (Key) := #[
  (1, 10, 3, 6),
  (1, 10, 3, 8),
  (1, 10, 3, 12),
  (1, 10, 3, 17),
  (1, 10, 4, 5),
  (1, 10, 4, 6),
  (1, 10, 4, 7),
  (1, 10, 4, 8),
  (1, 10, 4, 11),
  (1, 10, 4, 12),
  (1, 10, 4, 13),
  (1, 10, 4, 14),
  (1, 10, 4, 15),
  (1, 10, 4, 16),
  (1, 10, 4, 17),
  (1, 10, 5, 6),
  (1, 10, 5, 8),
  (1, 10, 5, 12),
  (1, 10, 5, 17),
  (1, 10, 6, 7)
]

def keysAtPart16 : Array (Key) := #[
  (1, 10, 6, 11),
  (1, 10, 6, 12),
  (1, 10, 6, 13),
  (1, 10, 6, 14),
  (1, 10, 6, 15),
  (1, 10, 6, 16),
  (1, 10, 7, 8),
  (1, 10, 7, 12),
  (1, 10, 7, 17),
  (1, 10, 8, 11),
  (1, 10, 8, 12),
  (1, 10, 8, 13),
  (1, 10, 8, 14),
  (1, 10, 8, 15),
  (1, 10, 8, 16),
  (1, 10, 11, 12),
  (1, 10, 11, 17),
  (1, 10, 12, 13),
  (1, 10, 12, 14),
  (1, 10, 12, 15)
]

def keysAtPart17 : Array (Key) := #[
  (1, 10, 12, 16),
  (1, 10, 12, 17),
  (1, 10, 13, 17),
  (1, 10, 14, 17),
  (1, 10, 15, 17),
  (1, 10, 16, 17),
  (1, 11, 0, 4),
  (1, 11, 0, 5),
  (1, 11, 0, 10),
  (1, 11, 0, 12),
  (1, 11, 0, 13),
  (1, 11, 0, 14),
  (1, 11, 0, 15),
  (1, 11, 4, 5),
  (1, 11, 4, 7),
  (1, 11, 4, 9),
  (1, 11, 4, 10),
  (1, 11, 4, 13),
  (1, 11, 4, 14),
  (1, 11, 4, 15)
]

def keysAtPart18 : Array (Key) := #[
  (1, 11, 4, 16),
  (1, 11, 5, 7),
  (1, 11, 5, 9),
  (1, 11, 5, 10),
  (1, 11, 5, 12),
  (1, 11, 5, 13),
  (1, 11, 5, 14),
  (1, 11, 5, 15),
  (1, 11, 5, 16),
  (1, 11, 7, 10),
  (1, 11, 7, 12),
  (1, 11, 7, 13),
  (1, 11, 7, 14),
  (1, 11, 7, 15),
  (1, 11, 9, 10),
  (1, 11, 9, 12),
  (1, 11, 9, 13),
  (1, 11, 9, 14),
  (1, 11, 9, 15),
  (1, 11, 10, 12)
]

def keysAtPart19 : Array (Key) := #[
  (1, 11, 10, 13),
  (1, 11, 10, 14),
  (1, 11, 10, 15),
  (1, 11, 10, 16),
  (1, 11, 12, 13),
  (1, 11, 12, 14),
  (1, 11, 12, 15),
  (1, 11, 12, 16),
  (1, 11, 13, 15),
  (1, 11, 13, 16),
  (1, 11, 14, 15),
  (1, 11, 14, 16),
  (1, 11, 15, 16),
  (1, 12, 0, 1),
  (1, 12, 0, 8),
  (1, 12, 0, 11),
  (1, 12, 0, 13),
  (1, 12, 0, 14),
  (1, 12, 0, 17),
  (1, 12, 1, 2)
]

def keysAtPart20 : Array (Key) := #[
  (1, 12, 1, 5),
  (1, 12, 1, 7),
  (1, 12, 1, 9),
  (1, 12, 1, 10),
  (1, 12, 1, 11),
  (1, 12, 1, 13),
  (1, 12, 1, 14),
  (1, 12, 1, 15),
  (1, 12, 1, 16),
  (1, 12, 2, 8),
  (1, 12, 2, 11),
  (1, 12, 2, 13),
  (1, 12, 2, 14),
  (1, 12, 2, 17),
  (1, 12, 5, 8),
  (1, 12, 5, 11),
  (1, 12, 5, 13),
  (1, 12, 5, 14),
  (1, 12, 5, 17),
  (1, 12, 7, 8)
]

def keysAtPart21 : Array (Key) := #[
  (1, 12, 7, 11),
  (1, 12, 7, 13),
  (1, 12, 7, 14),
  (1, 12, 7, 17),
  (1, 12, 8, 9),
  (1, 12, 8, 10),
  (1, 12, 8, 13),
  (1, 12, 8, 14),
  (1, 12, 8, 15),
  (1, 12, 8, 16),
  (1, 12, 9, 11),
  (1, 12, 9, 13),
  (1, 12, 9, 14),
  (1, 12, 9, 17),
  (1, 12, 10, 11),
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 10, 17),
  (1, 12, 11, 13),
  (1, 12, 11, 14)
]

def keysAtPart22 : Array (Key) := #[
  (1, 12, 11, 15),
  (1, 12, 11, 16),
  (1, 12, 13, 14),
  (1, 12, 13, 15),
  (1, 12, 13, 16),
  (1, 12, 13, 17),
  (1, 12, 14, 15),
  (1, 12, 14, 16),
  (1, 12, 14, 17),
  (1, 12, 15, 17),
  (1, 12, 16, 17),
  (1, 13, 0, 1),
  (1, 13, 0, 5),
  (1, 13, 0, 6),
  (1, 13, 0, 8),
  (1, 13, 0, 11),
  (1, 13, 0, 12),
  (1, 13, 0, 15),
  (1, 13, 0, 17),
  (1, 13, 1, 2)
]

def keysAtPart23 : Array (Key) := #[
  (1, 13, 1, 3),
  (1, 13, 1, 7),
  (1, 13, 1, 9),
  (1, 13, 1, 10),
  (1, 13, 1, 12),
  (1, 13, 1, 16),
  (1, 13, 2, 5),
  (1, 13, 2, 6),
  (1, 13, 2, 8),
  (1, 13, 2, 11),
  (1, 13, 2, 15),
  (1, 13, 2, 17),
  (1, 13, 3, 5),
  (1, 13, 3, 6),
  (1, 13, 3, 8),
  (1, 13, 3, 15),
  (1, 13, 5, 7),
  (1, 13, 5, 9),
  (1, 13, 5, 10),
  (1, 13, 5, 12)
]

def keysAtPart24 : Array (Key) := #[
  (1, 13, 5, 16),
  (1, 13, 6, 7),
  (1, 13, 6, 9),
  (1, 13, 6, 10),
  (1, 13, 6, 12),
  (1, 13, 6, 16),
  (1, 13, 7, 8),
  (1, 13, 7, 11),
  (1, 13, 7, 12),
  (1, 13, 7, 15),
  (1, 13, 7, 17),
  (1, 13, 8, 9),
  (1, 13, 8, 10),
  (1, 13, 8, 12),
  (1, 13, 8, 16),
  (1, 13, 9, 11),
  (1, 13, 9, 12),
  (1, 13, 9, 15),
  (1, 13, 9, 17),
  (1, 13, 10, 11)
]

def keysAtPart25 : Array (Key) := #[
  (1, 13, 10, 12),
  (1, 13, 10, 15),
  (1, 13, 10, 17),
  (1, 13, 11, 12),
  (1, 13, 11, 16),
  (1, 13, 12, 15),
  (1, 13, 12, 16),
  (1, 13, 12, 17),
  (1, 13, 15, 16),
  (1, 13, 16, 17),
  (1, 14, 0, 1),
  (1, 14, 0, 3),
  (1, 14, 0, 8),
  (1, 14, 0, 11),
  (1, 14, 0, 12),
  (1, 14, 0, 13),
  (1, 14, 0, 15),
  (1, 14, 0, 17),
  (1, 14, 1, 2),
  (1, 14, 1, 6)
]

def keysAtPart26 : Array (Key) := #[
  (1, 14, 1, 7),
  (1, 14, 1, 9),
  (1, 14, 1, 10),
  (1, 14, 1, 12),
  (1, 14, 1, 15),
  (1, 14, 1, 16),
  (1, 14, 2, 3),
  (1, 14, 2, 8),
  (1, 14, 2, 11),
  (1, 14, 2, 12),
  (1, 14, 2, 13),
  (1, 14, 2, 15),
  (1, 14, 2, 17),
  (1, 14, 3, 6),
  (1, 14, 3, 7),
  (1, 14, 3, 9),
  (1, 14, 3, 10),
  (1, 14, 3, 12),
  (1, 14, 3, 15),
  (1, 14, 3, 16)
]

def keysAtPart27 : Array (Key) := #[
  (1, 14, 6, 8),
  (1, 14, 6, 10),
  (1, 14, 6, 11),
  (1, 14, 6, 12),
  (1, 14, 6, 13),
  (1, 14, 6, 15),
  (1, 14, 6, 17),
  (1, 14, 7, 8),
  (1, 14, 7, 11),
  (1, 14, 7, 12),
  (1, 14, 7, 13),
  (1, 14, 7, 15),
  (1, 14, 7, 17),
  (1, 14, 8, 9),
  (1, 14, 8, 10),
  (1, 14, 8, 12),
  (1, 14, 8, 15),
  (1, 14, 8, 16),
  (1, 14, 9, 11),
  (1, 14, 9, 12)
]

def keysAtPart28 : Array (Key) := #[
  (1, 14, 9, 13),
  (1, 14, 9, 15),
  (1, 14, 9, 17),
  (1, 14, 10, 11),
  (1, 14, 10, 12),
  (1, 14, 10, 13),
  (1, 14, 10, 15),
  (1, 14, 10, 17),
  (1, 14, 11, 12),
  (1, 14, 11, 15),
  (1, 14, 11, 16),
  (1, 14, 12, 13),
  (1, 14, 12, 15),
  (1, 14, 12, 16),
  (1, 14, 12, 17),
  (1, 14, 13, 15),
  (1, 14, 13, 16),
  (1, 14, 15, 16),
  (1, 14, 15, 17),
  (1, 14, 16, 17)
]

def keysAtPart29 : Array (Key) := #[
  (1, 15, 0, 2),
  (1, 15, 0, 4),
  (1, 15, 0, 12),
  (1, 15, 0, 16),
  (1, 15, 0, 17),
  (1, 15, 1, 4),
  (1, 15, 1, 12),
  (1, 15, 2, 4),
  (1, 15, 2, 8),
  (1, 15, 2, 9),
  (1, 15, 2, 10),
  (1, 15, 2, 12),
  (1, 15, 2, 16),
  (1, 15, 2, 17),
  (1, 15, 4, 8),
  (1, 15, 4, 9),
  (1, 15, 4, 10),
  (1, 15, 4, 11),
  (1, 15, 4, 12),
  (1, 15, 4, 13)
]

def keysAtPart30 : Array (Key) := #[
  (1, 15, 4, 14),
  (1, 15, 4, 16),
  (1, 15, 4, 17),
  (1, 15, 8, 10),
  (1, 15, 8, 12),
  (1, 15, 9, 12),
  (1, 15, 9, 16),
  (1, 15, 9, 17),
  (1, 15, 10, 12),
  (1, 15, 10, 16),
  (1, 15, 10, 17),
  (1, 15, 11, 12),
  (1, 15, 12, 13),
  (1, 15, 12, 14),
  (1, 15, 12, 16),
  (1, 15, 12, 17),
  (1, 15, 16, 17),
  (1, 16, 1, 4),
  (1, 16, 1, 6),
  (1, 16, 1, 12)
]

def keysAtPart31 : Array (Key) := #[
  (1, 16, 2, 4),
  (1, 16, 2, 6),
  (1, 16, 2, 9),
  (1, 16, 2, 10),
  (1, 16, 2, 12),
  (1, 16, 2, 17),
  (1, 16, 3, 4),
  (1, 16, 3, 6),
  (1, 16, 3, 12),
  (1, 16, 4, 5),
  (1, 16, 4, 9),
  (1, 16, 4, 10),
  (1, 16, 4, 11),
  (1, 16, 4, 13),
  (1, 16, 4, 14),
  (1, 16, 4, 15),
  (1, 16, 4, 17),
  (1, 16, 5, 6),
  (1, 16, 5, 12),
  (1, 16, 6, 9)
]

def keysAtPart32 : Array (Key) := #[
  (1, 16, 6, 10),
  (1, 16, 6, 11),
  (1, 16, 6, 13),
  (1, 16, 6, 14),
  (1, 16, 6, 15),
  (1, 16, 6, 17),
  (1, 16, 9, 10),
  (1, 16, 9, 12),
  (1, 16, 9, 17),
  (1, 16, 10, 12),
  (1, 16, 10, 17),
  (1, 16, 11, 12),
  (1, 16, 12, 13),
  (1, 16, 12, 14),
  (1, 16, 12, 15),
  (1, 16, 12, 17),
  (2, 256170, 0, 0),
  (2, 126633, 0, 0),
  (2, 125609, 0, 0),
  (2, 162074, 0, 0)
]

def keysAtPart33 : Array (Key) := #[
  (2, 137498, 0, 0),
  (2, 257706, 0, 0),
  (2, 95757, 0, 0),
  (2, 157962, 0, 0),
  (2, 71197, 0, 0),
  (2, 125097, 0, 0),
  (2, 163390, 0, 0),
  (2, 192299, 0, 0),
  (2, 124589, 0, 0),
  (2, 95917, 0, 0),
  (2, 60586, 0, 0),
  (2, 128573, 0, 0),
  (2, 194878, 0, 0),
  (2, 59450, 0, 0),
  (2, 141338, 0, 0),
  (2, 133402, 0, 0),
  (2, 194862, 0, 0),
  (2, 190638, 0, 0),
  (2, 75405, 0, 0),
  (2, 12300, 0, 0)
]

def keysAtPart34 : Array (Key) := #[
  (2, 141578, 0, 0),
  (2, 104093, 0, 0),
  (2, 26680, 0, 0),
  (2, 30269, 0, 0),
  (2, 10266, 0, 0),
  (2, 124557, 0, 0),
  (2, 61496, 0, 0),
  (2, 190766, 0, 0),
  (2, 191530, 0, 0),
  (2, 64574, 0, 0),
  (2, 190506, 0, 0),
  (2, 190762, 0, 0),
  (2, 61500, 0, 0),
  (2, 159018, 0, 0),
  (2, 161818, 0, 0),
  (2, 158506, 0, 0),
  (2, 28206, 0, 0),
  (2, 190634, 0, 0),
  (2, 63550, 0, 0),
  (2, 130729, 0, 0)
]

def keysAtPart35 : Array (Key) := #[
  (2, 124601, 0, 0),
  (2, 127677, 0, 0),
  (2, 63678, 0, 0),
  (2, 14360, 0, 0),
  (2, 14362, 0, 0),
  (2, 256298, 0, 0),
  (2, 126122, 0, 0),
  (2, 157978, 0, 0),
  (2, 125610, 0, 0),
  (2, 125102, 0, 0),
  (2, 27658, 0, 0),
  (2, 129198, 0, 0),
  (2, 87709, 0, 0),
  (2, 71357, 0, 0),
  (2, 38968, 0, 0),
  (2, 43064, 0, 0),
  (2, 100029, 0, 0),
  (2, 166202, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 360 then (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))))) else (if i < 260 then (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0))) else (if i < 300 then (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0)))))) else (if i < 540 then (if i < 440 then (if i < 400 then (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0)) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0))) else (if i < 480 then (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0)) else (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else (if i < 520 then keysAtPart25[i-500]?.getD (3,0,0,0) else keysAtPart26[i-520]?.getD (3,0,0,0))))) else (if i < 620 then (if i < 580 then (if i < 560 then keysAtPart27[i-540]?.getD (3,0,0,0) else keysAtPart28[i-560]?.getD (3,0,0,0)) else (if i < 600 then keysAtPart29[i-580]?.getD (3,0,0,0) else keysAtPart30[i-600]?.getD (3,0,0,0))) else (if i < 660 then (if i < 640 then keysAtPart31[i-620]?.getD (3,0,0,0) else keysAtPart32[i-640]?.getD (3,0,0,0)) else (if i < 680 then keysAtPart33[i-660]?.getD (3,0,0,0) else (if i < 700 then keysAtPart34[i-680]?.getD (3,0,0,0) else keysAtPart35[i-700]?.getD (3,0,0,0)))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(299, 369), (300, 373), (301, 377), (302, 385), (303, 395), (657, 0)],
  [(718, 367), (620, 585), (621, 589), (622, 595), (623, 597), (624, 601), (625, 611), (709, 0)],
  [(242, 329), (253, 333), (254, 337), (255, 341), (256, 349), (257, 359), (658, 0)],
  [(720, 331), (623, 581), (631, 585), (640, 589), (646, 595), (649, 601), (650, 611), (706, 0)],
  [(91, 147), (92, 161), (93, 167), (94, 171), (95, 173), (96, 179), (681, 0)],
  [(104, 147), (122, 161), (134, 167), (140, 171), (143, 173), (146, 179), (681, 0)],
  [(98, 147), (110, 161), (111, 167), (112, 171), (113, 173), (115, 179), (681, 0)],
  [(665, 12), (12, 7), (24, 11), (31, 27), (32, 29), (666, 0)],
  [(725, 24), (15, 7), (27, 11), (53, 27), (54, 29), (696, 0)],
  [(10, 5), (16, 7), (28, 11), (50, 21), (52, 23), (57, 27), (58, 29), (696, 0)],
  [(0, 7), (1, 11), (2, 15), (4, 21), (5, 23), (6, 27), (8, 31), (9, 33), (10, 35), (661, 0)],
  [(8, 5), (22, 9), (33, 13), (43, 17), (48, 21), (55, 25), (59, 35), (665, 0)],
  [(9, 5), (23, 9), (34, 13), (44, 17), (49, 21), (56, 25), (60, 35), (665, 0)],
  [(718, 367), (698, 368), (307, 377), (314, 395), (676, 0)],
  [(312, 369), (324, 373), (333, 377), (339, 385), (344, 395), (657, 0)],
  [(617, 579), (626, 583), (629, 587), (630, 595), (631, 597), (632, 599), (633, 603), (634, 605), (635, 607), (636, 611), (667, 0)],
  [(718, 367), (732, 391), (733, 585), (667, 606), (711, 588), (644, 0)],
  [(729, 31), (730, 33), (12, 7), (24, 11), (29, 15), (32, 29), (708, 0)],
  [(729, 31), (730, 33), (735, 13), (665, 8), (11, 7), (17, 11), (18, 15), (21, 29), (661, 0)],
  [(6, 5), (20, 9), (31, 13), (41, 17), (46, 21), (53, 25), (57, 35), (665, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(304, 369), (315, 373), (316, 377), (317, 385), (318, 395), (657, 0)],
  [(313, 369), (325, 373), (334, 377), (340, 385), (345, 395), (657, 0)],
  [(729, 31), (730, 33), (737, 27), (15, 7), (27, 11), (37, 15), (51, 23), (54, 29), (708, 0)],
  [(729, 31), (730, 33), (737, 27), (13, 7), (25, 11), (42, 29), (708, 0)],
  [(729, 31), (730, 33), (737, 27), (728, 5), (740, 25), (741, 17), (708, 10), (736, 20), (26, 0)],
  [(7, 5), (21, 9), (47, 21), (54, 25), (665, 0)],
  [(737, 27), (740, 25), (741, 17), (735, 13), (743, 29), (728, 5), (742, 6), (736, 20), (14, 0)],
  [(737, 27), (740, 25), (744, 14), (735, 13), (2, 5), (18, 9), (35, 17), (36, 21), (665, 0)],
  [(729, 31), (730, 33), (737, 27), (745, 34), (16, 7), (28, 11), (38, 15), (58, 29), (708, 0)],
  [(5, 5), (19, 9), (30, 13), (40, 17), (45, 21), (51, 25), (52, 35), (665, 0)],
  [(96, 145), (109, 149), (115, 159), (127, 163), (131, 165), (137, 169), (141, 171), (144, 173), (145, 175), (146, 177), (675, 0)],
  [(681, 410), (361, 407), (371, 423), (372, 425), (671, 0)],
  [(583, 541), (592, 545), (601, 549), (606, 559), (609, 561), (614, 565), (705, 0)],
  [(718, 367), (732, 391), (738, 371), (739, 393), (733, 585), (711, 588), (618, 579), (627, 583), (637, 587), (641, 599), (642, 603), (643, 605), (734, 0)],
  [(306, 369), (319, 373), (326, 377), (327, 385), (328, 395), (657, 0)],
  [(732, 391), (738, 371), (739, 393), (747, 23), (752, 375), (733, 585), (719, 581), (751, 594), (639, 589), (647, 601), (746, 0)],
  [(310, 369), (322, 373), (331, 377), (337, 385), (342, 395), (657, 0)],
  [(308, 369), (320, 373), (329, 377), (335, 385), (336, 395), (657, 0)],
  [(732, 391), (738, 371), (739, 393), (752, 375), (754, 387), (755, 383), (733, 585), (719, 581), (753, 610), (645, 589), (648, 595), (655, 601), (656, 0)],
  [(250, 329), (265, 333), (277, 337), (286, 341), (292, 349), (297, 359), (658, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(757, 355), (268, 335), (272, 339), (273, 347), (275, 351), (276, 353), (278, 357), (721, 0)],
  [(245, 329), (260, 333), (272, 337), (279, 341), (280, 349), (281, 359), (658, 0)],
  [(757, 355), (759, 339), (269, 335), (282, 347), (284, 351), (285, 353), (287, 357), (721, 0)],
  [(243, 329), (258, 333), (268, 337), (269, 341), (270, 349), (271, 359), (658, 0)],
  [(311, 369), (323, 373), (332, 377), (338, 385), (343, 395), (657, 0)],
  [(720, 331), (757, 355), (761, 335), (762, 389), (756, 548), (581, 541), (594, 557), (595, 559), (602, 575), (689, 0)],
  [(199, 253), (208, 257), (218, 261), (226, 265), (231, 271), (235, 273), (240, 277), (697, 0)],
  [(764, 283), (204, 255), (213, 259), (222, 263), (237, 275), (238, 279), (239, 281), (241, 287), (750, 0)],
  [(198, 253), (207, 257), (217, 261), (225, 265), (230, 271), (234, 273), (239, 277), (697, 0)],
  [(249, 329), (264, 333), (276, 337), (285, 341), (291, 349), (296, 359), (658, 0)],
  [(718, 367), (720, 331), (732, 391), (738, 371), (752, 375), (754, 387), (755, 383), (757, 355), (759, 339), (761, 335), (762, 389), (767, 353), (670, 256), (205, 273), (677, 394), (314, 369), (341, 385), (702, 0)],
  [(720, 331), (757, 355), (761, 335), (767, 353), (580, 541), (588, 557), (589, 559), (592, 573), (593, 575), (689, 0)],
  [(720, 331), (757, 355), (761, 335), (767, 353), (582, 541), (604, 557), (605, 559), (614, 573), (615, 575), (689, 0)],
  [(718, 367), (732, 391), (738, 371), (754, 387), (755, 383), (762, 389), (584, 541), (602, 549), (607, 559), (610, 561), (615, 565), (616, 573), (687, 0)],
  [(718, 367), (720, 331), (732, 391), (738, 371), (754, 387), (755, 383), (757, 355), (761, 335), (762, 389), (767, 353), (771, 575), (770, 565), (689, 556), (594, 549), (603, 561), (687, 0)],
  [(618, 579), (627, 583), (637, 587), (639, 595), (640, 597), (641, 599), (642, 603), (643, 605), (644, 607), (645, 611), (667, 0)],
  [(732, 391), (738, 371), (739, 393), (747, 23), (752, 375), (754, 387), (755, 383), (762, 389), (733, 585), (773, 589), (719, 581), (746, 600), (619, 579), (628, 583), (638, 587), (647, 595), (651, 599), (652, 603), (653, 605), (654, 607), (667, 0)],
  [(732, 391), (738, 371), (739, 393), (752, 375), (754, 387), (755, 383), (762, 389), (733, 585), (773, 589), (774, 610), (719, 581), (648, 595), (655, 601), (656, 0)],
  [(767, 353), (769, 545), (770, 565), (763, 384), (775, 548), (330, 377), (341, 395), (581, 541), (595, 559), (772, 0)],
  [(625, 581), (636, 585), (645, 589), (648, 595), (650, 597), (655, 601), (656, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(764, 283), (766, 281), (203, 255), (212, 259), (221, 263), (228, 275), (229, 279), (232, 287), (705, 0)],
  [(764, 283), (766, 281), (193, 255), (194, 259), (195, 263), (196, 275), (197, 279), (200, 287), (705, 0)],
  [(197, 253), (206, 257), (216, 261), (224, 265), (229, 271), (233, 273), (238, 277), (697, 0)],
  [(248, 329), (263, 333), (275, 337), (284, 341), (290, 349), (295, 359), (658, 0)],
  [(720, 331), (757, 355), (759, 339), (761, 335), (767, 353), (781, 351), (691, 560), (775, 596), (603, 557), (721, 356), (688, 358), (298, 0)],
  [(247, 329), (262, 333), (273, 337), (282, 341), (288, 349), (289, 359), (658, 0)],
  [(764, 283), (766, 281), (781, 351), (783, 347), (780, 279), (782, 572), (609, 561), (765, 277), (778, 271), (779, 253), (768, 264), (202, 255), (211, 259), (220, 263), (223, 275), (705, 0)],
  [(784, 286), (200, 253), (209, 257), (227, 265), (232, 271), (236, 273), (241, 277), (697, 0)],
  [(764, 283), (766, 281), (781, 351), (783, 347), (785, 260), (780, 279), (782, 572), (201, 255), (210, 259), (214, 263), (215, 275), (219, 287), (750, 0)],
  [(757, 355), (759, 339), (761, 335), (767, 353), (781, 351), (783, 347), (758, 337), (760, 341), (721, 356), (251, 329), (266, 333), (293, 349), (658, 0)],
  [(775, 572), (583, 541), (606, 559), (786, 0)],
  [(718, 367), (732, 391), (738, 371), (754, 387), (755, 383), (762, 389), (580, 541), (587, 549), (588, 557), (589, 559), (590, 561), (591, 565), (592, 573), (593, 575), (731, 384), (330, 377), (341, 395), (687, 0)],
  [(757, 355), (759, 339), (761, 335), (767, 353), (781, 351), (783, 347), (787, 358), (721, 356), (298, 0)],
  [(94, 145), (107, 149), (112, 159), (119, 161), (125, 163), (129, 165), (135, 169), (138, 173), (139, 175), (140, 177), (141, 179), (684, 0)],
  [(97, 147), (106, 167), (664, 0)],
  [(101, 147), (132, 167), (664, 0)],
  [(124, 163), (128, 165), (707, 0)],
  [(791, 171), (748, 179), (722, 145), (723, 177), (724, 159), (792, 149), (793, 169), (794, 167), (664, 146), (99, 163), (100, 165), (674, 0)],
  [(722, 145), (723, 177), (724, 159), (795, 172), (108, 149), (126, 163), (130, 165), (136, 169), (707, 0)],
  [(748, 179), (791, 171), (796, 174), (103, 147), (133, 167), (142, 173), (681, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(428, 449), (440, 455), (449, 467), (722, 145), (723, 177), (724, 159), (797, 160), (105, 149), (116, 163), (117, 165), (118, 169), (121, 175), (707, 0)],
  [(92, 145), (105, 149), (110, 159), (116, 163), (117, 165), (118, 169), (119, 171), (120, 173), (121, 175), (122, 177), (675, 0)],
  [(789, 545), (71, 81), (77, 83), (83, 95), (86, 103), (714, 0)],
  [(62, 75), (66, 81), (75, 89), (76, 95), (77, 99), (78, 101), (79, 107), (659, 0)],
  [(513, 505), (528, 509), (542, 517), (548, 519), (558, 523), (563, 525), (568, 529), (569, 535), (570, 537), (663, 0)],
  [(511, 505), (526, 509), (533, 517), (534, 519), (535, 523), (536, 525), (537, 529), (538, 535), (539, 537), (663, 0)],
  [(789, 545), (802, 527), (803, 511), (416, 443), (443, 463), (691, 548), (599, 567), (600, 569), (717, 0)],
  [(789, 545), (802, 527), (803, 511), (400, 443), (405, 459), (407, 463), (690, 548), (715, 568), (600, 0)],
  [(426, 449), (438, 455), (445, 467), (804, 506), (510, 505), (518, 509), (519, 517), (520, 519), (521, 523), (522, 525), (523, 529), (525, 537), (663, 0)],
  [(512, 505), (527, 509), (540, 517), (547, 519), (553, 523), (554, 525), (555, 529), (556, 535), (557, 537), (663, 0)],
  [(517, 505), (532, 509), (546, 517), (552, 519), (562, 523), (567, 525), (574, 529), (578, 535), (579, 537), (663, 0)],
  [(346, 405), (347, 407), (350, 423), (351, 425), (352, 427), (692, 0)],
  [(355, 405), (362, 407), (375, 421), (376, 423), (377, 425), (378, 427), (692, 0)],
  [(720, 331), (767, 353), (781, 351), (783, 347), (802, 527), (807, 521), (808, 539), (685, 506), (510, 505), (518, 509), (521, 523), (525, 537), (710, 0)],
  [(718, 367), (732, 391), (738, 371), (754, 387), (755, 383), (762, 389), (699, 372), (672, 384), (321, 0)],
  [(718, 367), (732, 391), (738, 371), (754, 387), (755, 383), (762, 389), (307, 369), (330, 385), (698, 0)],
  [(349, 397), (364, 407), (370, 411), (375, 415), (379, 417), (384, 423), (385, 425), (386, 427), (387, 429), (668, 0)],
  [(814, 421), (810, 415), (692, 404), (668, 410), (354, 0)],
  [(789, 545), (790, 597), (597, 549), (611, 565), (788, 0)],
  [(814, 421), (816, 563), (692, 404), (809, 397), (356, 417), (815, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(789, 545), (790, 597), (585, 549), (586, 565), (788, 0)],
  [(789, 545), (790, 597), (602, 549), (615, 565), (788, 0)],
  [(63, 75), (71, 81), (80, 89), (87, 107), (660, 0)],
  [(789, 545), (816, 563), (818, 543), (819, 575), (70, 81), (76, 83), (83, 99), (84, 101), (85, 103), (686, 0)],
  [(346, 397), (353, 407), (354, 411), (355, 415), (356, 417), (357, 423), (358, 425), (359, 427), (360, 429), (668, 0)],
  [(814, 421), (816, 563), (818, 543), (819, 575), (356, 405), (363, 407), (380, 423), (381, 425), (382, 427), (692, 0)],
  [(64, 75), (81, 89), (89, 107), (660, 0)],
  [(789, 545), (816, 563), (818, 543), (819, 575), (123, 161), (131, 165), (141, 171), (821, 95), (824, 101), (686, 102), (65, 75), (90, 107), (694, 0)],
  [(789, 545), (816, 563), (818, 543), (819, 575), (821, 95), (686, 102), (65, 75), (82, 89), (90, 107), (659, 0)],
  [(821, 95), (825, 179), (826, 100), (64, 75), (824, 170), (704, 160), (119, 0)],
  [(814, 421), (97, 147), (105, 161), (106, 167), (107, 171), (109, 179), (664, 0)],
  [(718, 367), (732, 391), (738, 371), (754, 387), (755, 383), (762, 389), (819, 575), (821, 95), (698, 384), (813, 377), (341, 395), (812, 0)],
  [(802, 527), (807, 521), (808, 539), (524, 507), (545, 517), (685, 0)],
  [(802, 527), (807, 521), (808, 539), (830, 535), (685, 506), (811, 518), (520, 0)],
  [(802, 527), (807, 521), (808, 539), (814, 421), (523, 507), (543, 517), (549, 519), (572, 535), (662, 0)],
  [(789, 545), (790, 597), (807, 521), (808, 539), (405, 435), (788, 548), (581, 541), (595, 559), (596, 561), (601, 573), (806, 0)],
  [(816, 563), (818, 543), (819, 575), (823, 417), (810, 415), (817, 406), (832, 529), (361, 411), (831, 0)],
  [(814, 421), (104, 147), (134, 167), (664, 0)],
  [(814, 421), (91, 147), (93, 167), (664, 0)],
  [(515, 505), (530, 509), (544, 517), (550, 519), (560, 523), (565, 525), (571, 529), (575, 535), (576, 537), (663, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(789, 545), (790, 597), (596, 549), (608, 565), (788, 0)],
  [(814, 421), (816, 563), (818, 543), (819, 575), (838, 561), (360, 405), (368, 407), (389, 423), (391, 425), (392, 427), (692, 0)],
  [(94, 145), (102, 147), (125, 163), (129, 165), (140, 177), (703, 0)],
  [(814, 421), (99, 147), (124, 167), (664, 0)],
  [(814, 421), (64, 75), (72, 81), (81, 89), (89, 107), (828, 149), (840, 171), (835, 177), (836, 145), (841, 163), (660, 164), (100, 147), (128, 167), (664, 0)],
  [(814, 421), (100, 147), (128, 167), (664, 0)],
  [(814, 421), (816, 563), (818, 543), (819, 575), (838, 561), (839, 429), (809, 397), (810, 415), (813, 377), (821, 95), (822, 405), (823, 417), (792, 149), (841, 163), (842, 101), (843, 165), (801, 83), (826, 80), (61, 73), (67, 87), (68, 91), (69, 93), (73, 103), (74, 105), (699, 0)],
  [(814, 421), (816, 563), (818, 543), (819, 575), (838, 561), (839, 429), (844, 170), (809, 397), (810, 415), (813, 377), (821, 95), (822, 405), (823, 417), (102, 147), (107, 149), (125, 163), (129, 165), (842, 101), (703, 80), (801, 83), (61, 73), (67, 87), (68, 91), (69, 93), (73, 103), (74, 105), (699, 0)],
  [(61, 73), (66, 83), (67, 87), (68, 91), (69, 93), (70, 95), (71, 99), (72, 101), (73, 103), (74, 105), (699, 0)],
  [(814, 421), (454, 469), (474, 475), (486, 483), (491, 487), (492, 489), (493, 493), (494, 501), (712, 0)],
  [(814, 421), (451, 469), (460, 475), (461, 483), (463, 489), (464, 493), (465, 501), (712, 0)],
  [(814, 421), (453, 469), (467, 473), (473, 475), (481, 483), (482, 487), (483, 489), (484, 493), (485, 501), (712, 0)],
  [(814, 421), (849, 481), (712, 474), (472, 479), (475, 499), (680, 0)],
  [(463, 471), (478, 479), (483, 481), (492, 485), (499, 491), (500, 493), (501, 499), (502, 503), (678, 0)],
  [(461, 471), (476, 479), (481, 481), (486, 485), (487, 491), (488, 493), (489, 499), (490, 503), (678, 0)],
  [(455, 469), (469, 473), (504, 501), (850, 0)],
  [(480, 479), (508, 499), (509, 503), (678, 0)],
  [(851, 489), (852, 483), (847, 485), (849, 481), (853, 491), (854, 501), (850, 468), (452, 479), (457, 499), (458, 503), (678, 0)],
  [(851, 489), (852, 483), (849, 481), (855, 472), (853, 491), (466, 479), (468, 485), (470, 499), (471, 503), (678, 0)],
  [(849, 481), (856, 486), (477, 479), (491, 485), (495, 491), (497, 499), (498, 503), (678, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(459, 473), (462, 487), (848, 0)],
  [(814, 421), (816, 563), (818, 543), (819, 575), (98, 147), (110, 161), (111, 167), (112, 171), (113, 173), (114, 175), (115, 179), (749, 426), (373, 411), (388, 423), (390, 425), (851, 489), (852, 483), (849, 481), (858, 471), (857, 492), (456, 469), (479, 479), (493, 485), (496, 487), (503, 491), (505, 499), (506, 501), (507, 503), (679, 0)],
  [(7, 5), (21, 9), (32, 13), (42, 17), (47, 21), (54, 25), (58, 35), (665, 0)],
  [(720, 331), (761, 335), (767, 353), (781, 351), (783, 347), (151, 181), (162, 185), (168, 189), (174, 195), (182, 199), (188, 205), (191, 213), (693, 0)],
  [(803, 511), (814, 421), (147, 183), (148, 197), (149, 203), (150, 207), (151, 209), (152, 215), (713, 0)],
  [(720, 331), (767, 353), (781, 351), (783, 347), (803, 511), (807, 521), (808, 539), (814, 421), (713, 524), (541, 517), (566, 535), (710, 0)],
  [(789, 545), (790, 597), (601, 549), (614, 565), (788, 0)],
  [(789, 545), (802, 527), (803, 511), (818, 543), (819, 575), (838, 561), (864, 573), (800, 99), (813, 377), (821, 95), (845, 172), (846, 81), (108, 149), (126, 163), (130, 165), (801, 83), (714, 102), (826, 100), (88, 0)],
  [(838, 561), (864, 573), (347, 397), (365, 423), (366, 425), (367, 427), (368, 429), (834, 0)],
  [(803, 511), (397, 433), (412, 437), (417, 443), (422, 447), (432, 451), (436, 453), (446, 463), (447, 465), (716, 0)],
  [(814, 421), (103, 147), (133, 167), (139, 171), (142, 173), (681, 0)],
  [(814, 421), (400, 435), (414, 449), (415, 455), (416, 459), (418, 467), (797, 0)],
  [(803, 511), (394, 433), (409, 437), (419, 447), (424, 451), (425, 453), (429, 465), (716, 0)],
  [(814, 421), (410, 455), (413, 467), (797, 0)],
  [(803, 511), (398, 433), (423, 447), (433, 451), (437, 453), (450, 465), (716, 0)],
  [(803, 511), (814, 421), (869, 443), (798, 463), (870, 449), (871, 437), (872, 467), (796, 454), (395, 433), (420, 447), (430, 451), (434, 453), (441, 465), (716, 0)],
  [(803, 511), (393, 433), (399, 437), (401, 447), (402, 451), (403, 453), (407, 463), (408, 465), (716, 0)],
  [(803, 511), (869, 443), (863, 528), (564, 525), (874, 435), (873, 458), (396, 433), (411, 437), (421, 447), (431, 451), (435, 453), (443, 463), (444, 465), (716, 0)],
  [(732, 391), (738, 371), (754, 387), (755, 383), (762, 389), (819, 575), (838, 561), (864, 573), (582, 541), (598, 549), (604, 557), (605, 559), (612, 567), (613, 569), (731, 384), (309, 369), (321, 373), (341, 395), (865, 0)],
  [(777, 611), (789, 545), (790, 597), (864, 573), (309, 369), (321, 373), (341, 395), (876, 565), (774, 548), (581, 541), (594, 557), (595, 559), (599, 567), (600, 569), (865, 0)]
]

def hintsAtPart8 : Array (List (ℕ × ℕ)) := #[
  [(718, 367), (732, 391), (738, 371), (754, 387), (755, 383), (762, 389), (789, 545), (790, 597), (814, 421), (819, 575), (838, 561), (864, 573), (788, 548), (798, 463), (581, 541), (594, 557), (595, 559), (673, 454), (698, 368), (813, 377), (395, 433), (420, 447), (430, 451), (434, 453), (441, 465), (305, 373), (314, 395), (700, 0)],
  [(777, 611), (789, 545), (790, 597), (814, 421), (818, 543), (819, 575), (837, 531), (838, 561), (864, 573), (868, 175), (869, 443), (722, 145), (723, 177), (724, 159), (876, 565), (877, 385), (774, 548), (833, 459), (581, 541), (594, 557), (595, 559), (878, 434), (404, 455), (805, 0)],
  [(868, 175), (879, 528), (514, 505), (529, 509), (549, 519), (559, 523), (573, 537), (875, 0)],
  [(514, 505), (529, 509), (549, 519), (559, 523), (564, 525), (573, 537), (867, 0)],
  [(777, 611), (789, 545), (790, 597), (802, 527), (803, 511), (814, 421), (818, 543), (819, 575), (837, 531), (838, 561), (864, 573), (868, 175), (880, 460), (722, 145), (723, 177), (724, 159), (417, 443), (439, 455), (442, 459), (446, 463), (881, 529), (876, 565), (774, 548), (581, 541), (594, 557), (595, 559), (600, 569), (715, 0)],
  [(803, 511), (814, 421), (882, 534), (516, 505), (531, 509), (551, 519), (561, 523), (566, 525), (572, 529), (577, 537), (713, 0)],
  [(777, 611), (789, 545), (790, 597), (802, 527), (803, 511), (814, 421), (818, 543), (819, 575), (837, 531), (838, 561), (864, 573), (868, 175), (883, 406), (722, 145), (723, 177), (724, 159), (365, 423), (366, 425), (832, 529), (830, 535), (876, 565), (879, 460), (774, 548), (833, 459), (417, 443), (439, 455), (446, 463), (581, 541), (594, 557), (595, 559), (600, 569), (715, 0)],
  [(814, 421), (158, 183), (178, 197), (186, 203), (190, 207), (884, 426), (367, 407), (388, 423), (390, 425), (669, 0)],
  [(814, 421), (154, 183), (164, 195), (165, 197), (166, 203), (167, 207), (169, 213), (884, 426), (367, 407), (388, 423), (390, 425), (683, 0)],
  [(781, 351), (783, 347), (790, 597), (864, 573), (246, 329), (261, 333), (283, 349), (776, 0)],
  [(781, 351), (783, 347), (790, 597), (864, 573), (252, 329), (267, 333), (294, 349), (776, 0)],
  [(720, 331), (761, 335), (767, 353), (781, 351), (783, 347), (887, 341), (888, 359), (152, 181), (163, 185), (170, 189), (175, 195), (183, 199), (189, 205), (192, 213), (693, 0)],
  [(720, 331), (761, 335), (767, 353), (781, 351), (783, 347), (887, 341), (888, 359), (147, 181), (153, 185), (154, 189), (155, 195), (156, 199), (157, 205), (158, 213), (693, 0)],
  [(814, 421), (889, 215), (890, 183), (352, 397), (367, 407), (373, 411), (378, 415), (382, 417), (388, 423), (390, 425), (392, 429), (669, 0)],
  [(720, 331), (737, 27), (747, 23), (761, 335), (767, 353), (781, 351), (783, 347), (860, 29), (887, 341), (888, 359), (889, 215), (693, 198), (176, 197), (179, 201), (727, 35), (695, 16), (3, 5), (39, 21), (696, 0)],
  [(1, 5), (17, 9), (24, 13), (25, 17), (26, 21), (27, 25), (28, 35), (665, 0)],
  [(720, 331), (747, 23), (761, 335), (767, 353), (781, 351), (783, 347), (887, 341), (888, 359), (889, 215), (693, 198), (176, 197), (727, 35), (893, 11), (892, 6), (0, 5), (11, 9), (13, 17), (14, 21), (726, 0)],
  [(781, 351), (783, 347), (790, 597), (864, 573), (244, 329), (259, 333), (274, 349), (776, 0)],
  [(720, 331), (761, 335), (767, 353), (781, 351), (783, 347), (887, 341), (888, 359), (149, 181), (160, 185), (166, 189), (172, 195), (180, 199), (185, 205), (186, 213), (693, 0)],
  [(783, 347), (814, 421), (887, 341), (888, 359), (895, 337), (348, 397), (356, 405), (363, 407), (369, 411), (374, 415), (380, 423), (381, 425), (382, 427), (383, 429), (701, 0)]
]

def hintsAtPart9 : Array (List (ℕ × ℕ)) := #[
  [(816, 563), (818, 543), (819, 575), (838, 561), (864, 573), (581, 541), (594, 557), (595, 559), (810, 0)],
  [(777, 611), (789, 545), (790, 597), (814, 421), (816, 563), (818, 543), (819, 575), (838, 561), (864, 573), (355, 405), (362, 407), (376, 423), (377, 425), (378, 427), (898, 549), (774, 564), (582, 541), (604, 557), (605, 559), (692, 0)],
  [(720, 331), (761, 335), (767, 353), (781, 351), (783, 347), (887, 341), (888, 359), (148, 181), (159, 185), (165, 189), (171, 195), (176, 199), (177, 205), (178, 213), (693, 0)],
  [(887, 341), (888, 359), (889, 215), (890, 183), (896, 203), (897, 417), (899, 415), (900, 197), (861, 209), (886, 189), (885, 213), (891, 427), (884, 206), (150, 181), (161, 185), (173, 195), (187, 205), (894, 0)],
  [(814, 421), (816, 563), (818, 543), (819, 575), (838, 561), (864, 573), (354, 405), (361, 407), (371, 423), (372, 425), (373, 427), (692, 0)],
  [(838, 561), (864, 573), (92, 145), (105, 149), (110, 159), (116, 163), (117, 165), (119, 171), (120, 173), (121, 175), (122, 177), (821, 95), (801, 83), (820, 99), (827, 0)],
  [(732, 391), (738, 371), (754, 387), (755, 383), (762, 389), (789, 545), (790, 597), (814, 421), (816, 563), (818, 543), (819, 575), (838, 561), (864, 573), (897, 417), (899, 415), (788, 564), (582, 541), (604, 557), (605, 559), (731, 384), (809, 397), (813, 377), (821, 95), (822, 405), (839, 429), (902, 411), (309, 369), (321, 373), (341, 395), (846, 81), (859, 159), (903, 161), (901, 178), (96, 145), (109, 149), (127, 163), (131, 165), (141, 171), (144, 173), (145, 175), (146, 177), (801, 83), (820, 99), (825, 0)],
  [(405, 435), (426, 449), (438, 455), (445, 467), (748, 0)],
  [(814, 421), (816, 563), (818, 543), (819, 575), (838, 561), (864, 573), (897, 417), (899, 415), (904, 548), (581, 541), (594, 557), (595, 559), (598, 565), (809, 397), (813, 377), (821, 95), (822, 405), (839, 429), (902, 411), (722, 145), (723, 177), (724, 159), (869, 443), (901, 178), (109, 149), (127, 163), (131, 165), (141, 171), (144, 173), (145, 175), (905, 459), (801, 83), (820, 99), (878, 384), (825, 80), (309, 369), (321, 373), (341, 395), (846, 0)],
  [(406, 435), (427, 449), (439, 455), (448, 467), (748, 0)],
  [(814, 421), (889, 215), (890, 183), (896, 203), (897, 417), (899, 415), (900, 197), (352, 397), (359, 405), (367, 407), (388, 423), (390, 425), (891, 188), (164, 195), (169, 213), (683, 0)],
  [(400, 435), (414, 449), (415, 455), (418, 467), (799, 0)],
  [(814, 421), (816, 563), (818, 543), (819, 575), (838, 561), (864, 573), (897, 417), (899, 415), (904, 548), (908, 427), (581, 541), (594, 557), (595, 559), (598, 565), (906, 160), (809, 397), (821, 95), (822, 405), (839, 429), (902, 411), (92, 145), (105, 149), (110, 159), (116, 163), (117, 165), (118, 169), (119, 171), (120, 173), (121, 175), (122, 177), (903, 80), (909, 443), (801, 83), (820, 99), (61, 73), (67, 87), (68, 91), (69, 93), (72, 101), (73, 103), (74, 105), (829, 368), (309, 385), (878, 458), (426, 449), (438, 455), (445, 467), (675, 0)],
  [(814, 421), (816, 563), (818, 543), (819, 575), (838, 561), (864, 573), (904, 548), (910, 460), (581, 541), (594, 557), (595, 559), (427, 449), (439, 455), (448, 467), (907, 179), (809, 397), (822, 405), (839, 429), (902, 411), (799, 161), (901, 0)],
  [(803, 511), (814, 421), (816, 563), (818, 543), (819, 575), (837, 531), (838, 561), (864, 573), (887, 341), (888, 359), (889, 215), (890, 183), (896, 203), (897, 417), (899, 415), (900, 197), (904, 548), (911, 434), (861, 209), (581, 541), (594, 557), (595, 559), (598, 565), (400, 443), (404, 455), (405, 459), (406, 461), (809, 397), (822, 405), (839, 429), (902, 411), (805, 534), (516, 505), (531, 509), (545, 517), (551, 519), (561, 523), (566, 525), (572, 529), (577, 537), (866, 407), (713, 206), (862, 181), (161, 185), (173, 195), (181, 199), (184, 201), (187, 205), (190, 213), (682, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 818 then (if i < 758 then (if i < 738 then hintsAtPart0[i-718]?.getD [] else hintsAtPart1[i-738]?.getD []) else (if i < 778 then hintsAtPart2[i-758]?.getD [] else (if i < 798 then hintsAtPart3[i-778]?.getD [] else hintsAtPart4[i-798]?.getD []))) else (if i < 858 then (if i < 838 then hintsAtPart5[i-818]?.getD [] else hintsAtPart6[i-838]?.getD []) else (if i < 878 then hintsAtPart7[i-858]?.getD [] else (if i < 898 then hintsAtPart8[i-878]?.getD [] else hintsAtPart9[i-898]?.getD []))))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (718+i)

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
theorem allSeedsChunk704 : (List.range' 704 14).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 718) : testSeed i = true := by
  have partition : List.range 718 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 16) ++ (List.range' 624 16) ++ (List.range' 640 16) ++ (List.range' 656 16) ++ (List.range' 672 16) ++ (List.range' 688 16) ++ (List.range' 704 14) := by decide +kernel
  have all : (List.range 718).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576, allSeedsChunk592, allSeedsChunk608, allSeedsChunk624, allSeedsChunk640, allSeedsChunk656, allSeedsChunk672, allSeedsChunk688, allSeedsChunk704]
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
theorem allRupChunk192 : (List.range' 192 3).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 195) : testRup i = true := by
  have partition : List.range 195 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 12) ++ (List.range' 156 12) ++ (List.range' 168 12) ++ (List.range' 180 12) ++ (List.range' 192 3) := by decide +kernel
  have all : (List.range 195).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144, allRupChunk156, allRupChunk168, allRupChunk180, allRupChunk192]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 718 912 allSeeds
  · intro j lo hi
    have check := allRup (j-718) (by omega)
    have e : 718+(j-718) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29378_aux

theorem PEqualNP.Outside.L_lib_29378 :
    let N : List (List ℕ) := [[1, 9], [2, 11], [3, 12], [4, 13], [5, 6], [6, 15], [7, 8], [8, 16], [0, 17], [1, 10], [1, 2], [2, 3], [3, 4], [4, 14], [4, 5], [6, 7], [0, 8], [0, 1]]
    ∀ M : List (List ℕ), M.length = 18 →
      (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 6 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29378_aux.verified M hM
