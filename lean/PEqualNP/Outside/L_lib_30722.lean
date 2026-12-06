import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30722_aux
def base : List (List ℕ) := [[1, 7], [2, 14], [3, 15], [4, 10], [5, 11], [6, 12], [0, 13], [1, 2], [3, 16], [3, 4, 17], [4, 5], [5, 6], [0, 6], [0, 1], [5, 8], [9, 11], [2, 3], [5, 7]]
def n : ℕ := 18
def s : ℕ := 7
def t : ℕ := 9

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
  [5, 9],
  [5, 13],
  [5, 17],
  [5, 23],
  [5, 27],
  [5, 29],
  [5, 33],
  [7, 23],
  [7, 31],
  [7, 35],
  [9, 13],
  [9, 31],
  [9, 35],
  [11, 23],
  [13, 17],
  [13, 27],
  [13, 29],
  [13, 31],
  [13, 33]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [13, 35],
  [17, 23],
  [17, 27],
  [17, 31],
  [17, 35],
  [21, 23],
  [23, 25],
  [23, 27],
  [23, 29],
  [23, 33],
  [23, 35],
  [27, 29],
  [27, 31],
  [27, 33],
  [27, 35],
  [29, 31],
  [29, 35],
  [31, 33],
  [33, 35],
  [37, 51]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [37, 59],
  [37, 67],
  [37, 69],
  [37, 71],
  [43, 47],
  [43, 51],
  [43, 53],
  [43, 59],
  [43, 67],
  [43, 69],
  [43, 71],
  [45, 51],
  [45, 53],
  [45, 69],
  [45, 71],
  [47, 51],
  [47, 59],
  [47, 67],
  [47, 71],
  [49, 51]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [49, 53],
  [49, 57],
  [49, 69],
  [49, 71],
  [51, 53],
  [51, 55],
  [51, 57],
  [51, 59],
  [51, 61],
  [51, 63],
  [51, 67],
  [51, 69],
  [53, 57],
  [53, 59],
  [53, 61],
  [53, 63],
  [53, 67],
  [53, 69],
  [55, 69],
  [55, 71]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [57, 59],
  [57, 63],
  [57, 67],
  [57, 69],
  [57, 71],
  [59, 61],
  [59, 69],
  [59, 71],
  [61, 67],
  [61, 69],
  [61, 71],
  [63, 69],
  [63, 71],
  [67, 69],
  [67, 71],
  [145, 147],
  [145, 149],
  [145, 157],
  [145, 163],
  [145, 169]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [145, 171],
  [145, 173],
  [145, 175],
  [145, 179],
  [147, 149],
  [147, 159],
  [147, 165],
  [147, 169],
  [147, 175],
  [149, 151],
  [149, 157],
  [149, 163],
  [149, 165],
  [149, 169],
  [149, 171],
  [149, 173],
  [149, 179],
  [151, 175],
  [157, 159],
  [157, 165]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [157, 169],
  [157, 175],
  [157, 179],
  [159, 163],
  [159, 169],
  [159, 171],
  [159, 173],
  [159, 175],
  [159, 179],
  [163, 165],
  [163, 169],
  [165, 169],
  [165, 171],
  [165, 173],
  [165, 175],
  [165, 179],
  [169, 171],
  [169, 173],
  [169, 175],
  [169, 179]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [171, 175],
  [171, 179],
  [173, 175],
  [175, 179],
  [181, 183],
  [181, 187],
  [181, 189],
  [181, 197],
  [181, 199],
  [181, 203],
  [181, 207],
  [181, 209],
  [181, 211],
  [181, 213],
  [181, 215],
  [183, 189],
  [183, 199],
  [183, 203],
  [183, 211],
  [185, 189]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [185, 207],
  [187, 199],
  [187, 203],
  [187, 207],
  [187, 211],
  [189, 195],
  [189, 197],
  [189, 199],
  [189, 203],
  [189, 207],
  [189, 209],
  [189, 211],
  [189, 213],
  [189, 215],
  [195, 199],
  [195, 203],
  [195, 207],
  [195, 209],
  [195, 211],
  [197, 199]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [197, 203],
  [197, 207],
  [197, 211],
  [199, 201],
  [199, 203],
  [199, 209],
  [199, 213],
  [201, 211],
  [203, 207],
  [203, 209],
  [203, 213],
  [203, 215],
  [207, 211],
  [207, 213],
  [209, 211],
  [211, 213],
  [219, 221],
  [219, 223],
  [219, 225],
  [219, 227]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [219, 231],
  [219, 235],
  [219, 237],
  [219, 239],
  [219, 241],
  [219, 247],
  [221, 227],
  [221, 231],
  [221, 241],
  [221, 245],
  [221, 251],
  [223, 231],
  [223, 245],
  [223, 251],
  [225, 245],
  [227, 231],
  [227, 233],
  [227, 239],
  [227, 245],
  [227, 247]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [227, 249],
  [227, 251],
  [231, 233],
  [231, 235],
  [231, 237],
  [231, 241],
  [231, 245],
  [231, 247],
  [231, 249],
  [233, 241],
  [233, 251],
  [235, 245],
  [235, 251],
  [237, 245],
  [237, 251],
  [239, 241],
  [239, 245],
  [239, 251],
  [241, 245],
  [241, 247]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [241, 249],
  [241, 251],
  [245, 247],
  [247, 251],
  [249, 251],
  [361, 363],
  [361, 373],
  [361, 379],
  [361, 383],
  [361, 387],
  [361, 389],
  [361, 391],
  [363, 365],
  [363, 375],
  [363, 385],
  [363, 391],
  [363, 393],
  [363, 395],
  [365, 373],
  [365, 379]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [365, 383],
  [365, 387],
  [365, 389],
  [367, 383],
  [373, 375],
  [373, 385],
  [373, 391],
  [373, 393],
  [373, 395],
  [375, 379],
  [375, 383],
  [375, 387],
  [375, 389],
  [375, 391],
  [379, 385],
  [379, 393],
  [379, 395],
  [383, 385],
  [383, 389],
  [383, 391]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [383, 393],
  [385, 387],
  [385, 389],
  [385, 391],
  [387, 391],
  [387, 393],
  [387, 395],
  [389, 391],
  [389, 393],
  [389, 395],
  [391, 395],
  [397, 405],
  [397, 415],
  [397, 417],
  [397, 423],
  [397, 425],
  [397, 427],
  [397, 431],
  [399, 405],
  [399, 415]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [399, 417],
  [399, 421],
  [399, 423],
  [399, 425],
  [399, 427],
  [399, 431],
  [401, 425],
  [403, 423],
  [403, 425],
  [403, 427],
  [403, 431],
  [405, 411],
  [405, 417],
  [405, 421],
  [405, 423],
  [405, 425],
  [405, 431],
  [411, 415],
  [413, 423],
  [415, 417]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [415, 421],
  [415, 423],
  [415, 425],
  [415, 431],
  [417, 421],
  [417, 423],
  [417, 425],
  [417, 427],
  [417, 431],
  [421, 423],
  [421, 425],
  [421, 427],
  [421, 431],
  [423, 425],
  [423, 429],
  [423, 431],
  [425, 427],
  [425, 429],
  [425, 431],
  [435, 437]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [435, 455],
  [435, 463],
  [437, 439],
  [437, 441],
  [437, 447],
  [437, 449],
  [437, 453],
  [437, 455],
  [437, 459],
  [437, 461],
  [437, 465],
  [437, 467],
  [439, 455],
  [439, 459],
  [439, 463],
  [441, 447],
  [441, 455],
  [441, 459],
  [441, 463],
  [447, 451]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [447, 455],
  [447, 463],
  [447, 467],
  [449, 455],
  [449, 459],
  [449, 463],
  [451, 455],
  [453, 455],
  [453, 459],
  [453, 463],
  [455, 459],
  [455, 461],
  [455, 465],
  [455, 467],
  [459, 463],
  [459, 465],
  [459, 467],
  [461, 463],
  [463, 465],
  [463, 467]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [473, 479],
  [473, 483],
  [473, 493],
  [473, 497],
  [473, 503],
  [475, 479],
  [475, 483],
  [475, 493],
  [475, 497],
  [475, 503],
  [477, 479],
  [477, 483],
  [477, 493],
  [477, 497],
  [477, 503],
  [479, 483],
  [479, 485],
  [479, 489],
  [479, 491],
  [479, 497]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [479, 501],
  [483, 485],
  [483, 487],
  [483, 489],
  [483, 491],
  [483, 493],
  [483, 497],
  [483, 501],
  [485, 493],
  [485, 497],
  [485, 503],
  [487, 497],
  [487, 503],
  [489, 493],
  [489, 497],
  [489, 503],
  [491, 493],
  [491, 497],
  [491, 503],
  [493, 497]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [493, 501],
  [497, 501],
  [497, 503],
  [501, 503],
  [505, 507],
  [505, 509],
  [505, 511],
  [505, 513],
  [505, 523],
  [505, 525],
  [505, 527],
  [505, 529],
  [505, 535],
  [505, 537],
  [507, 509],
  [507, 511],
  [507, 519],
  [507, 525],
  [507, 529],
  [507, 537]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [509, 523],
  [509, 529],
  [509, 539],
  [511, 523],
  [511, 529],
  [511, 537],
  [511, 539],
  [513, 529],
  [513, 539],
  [519, 523],
  [519, 529],
  [523, 525],
  [523, 529],
  [523, 537],
  [523, 539],
  [525, 529],
  [525, 537],
  [525, 539],
  [527, 529],
  [527, 539]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [529, 535],
  [529, 537],
  [529, 539],
  [535, 539],
  [537, 539],
  [577, 585],
  [577, 589],
  [577, 591],
  [577, 595],
  [577, 597],
  [577, 599],
  [577, 603],
  [577, 605],
  [577, 607],
  [577, 611],
  [585, 587],
  [585, 591],
  [585, 597],
  [585, 601],
  [585, 611]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [587, 589],
  [587, 591],
  [587, 593],
  [587, 597],
  [587, 599],
  [587, 603],
  [587, 605],
  [587, 607],
  [589, 591],
  [589, 597],
  [589, 601],
  [589, 611],
  [591, 593],
  [591, 595],
  [591, 597],
  [591, 599],
  [591, 601],
  [591, 603],
  [591, 605],
  [591, 607]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [593, 597],
  [593, 601],
  [595, 611],
  [597, 599],
  [597, 601],
  [597, 603],
  [597, 605],
  [597, 607],
  [599, 601],
  [599, 611],
  [601, 603],
  [601, 605],
  [601, 607],
  [603, 611],
  [605, 611],
  [607, 611],
  [613, 617],
  [613, 635],
  [613, 637],
  [613, 643]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [615, 617],
  [617, 619],
  [617, 621],
  [617, 625],
  [617, 633],
  [617, 635],
  [617, 637],
  [617, 639],
  [617, 641],
  [619, 635],
  [619, 637],
  [619, 643],
  [621, 635],
  [621, 637],
  [621, 643],
  [633, 637],
  [635, 637],
  [637, 643],
  [6, 8, 12, 16, 22, 26, 28, 32],
  [4, 12, 22, 26, 30, 34]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [478, 482, 492, 496, 502],
  [362, 372, 378, 382, 384, 386, 388, 390],
  [146, 156, 162, 168, 170, 172, 174, 178],
  [396, 398, 402, 404, 414, 416, 420, 422, 424],
  [360, 364, 374, 382, 384, 390, 392, 394],
  [144, 148, 158, 164, 168, 174, 178],
  [436, 438, 440, 446, 448, 452, 454, 462, 464],
  [434, 438, 440, 446, 448, 452, 454, 458, 460, 464],
  [436, 446, 454, 458, 462],
  [144, 146, 150, 156, 158, 164, 168, 170, 172, 178],
  [146, 156, 162, 170, 172, 174, 178],
  [50, 52, 58, 66, 68, 70, 396, 398, 402, 404, 414, 416, 420, 422],
  [34, 36, 42, 44, 46, 48, 52, 54, 56, 58, 60, 62, 66, 68],
  [36, 42, 46, 50, 52, 56, 60, 68, 70],
  [180, 184, 186, 188, 194, 196, 202, 210, 212],
  [474, 476, 478, 484, 486, 488, 492, 496, 500],
  [48, 50, 52, 58, 62, 66, 68, 70, 474, 476, 478, 486, 488, 492],
  [504, 508, 510, 518, 524, 528, 536, 538],
  [4, 6, 10, 16, 20, 26, 28, 32, 34, 180, 188, 198, 202, 210],
  [4, 6, 10, 16, 20, 24, 26, 28, 32, 34, 440, 450, 454, 462]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [396, 398, 410, 416, 420, 422, 424, 430],
  [398, 414, 416, 422, 424, 426, 430],
  [180, 182, 186, 188, 194, 196, 200, 202, 206, 208, 212],
  [414, 416, 420, 422, 424, 426, 430, 472, 474, 476, 482, 484, 490, 500],
  [434, 446, 448, 458, 460, 464, 584, 586, 594, 596, 598, 600, 606, 610],
  [16, 26, 28, 32, 34, 576, 584, 586, 588, 594, 596, 598, 600, 606],
  [4, 12, 16, 22, 28, 30, 32, 34, 222, 224, 226, 234, 236, 240],
  [218, 220, 230, 232, 238, 244, 246, 248, 250, 402, 404, 414, 416, 420],
  [218, 226, 230, 240, 244, 250],
  [218, 222, 226, 232, 234, 236, 240, 244, 248],
  [576, 586, 590, 596, 600, 610],
  [4, 8, 16, 22, 26, 28, 30, 32, 34, 396, 402, 414, 416, 420],
  [396, 398, 414, 420, 422, 424, 426, 430],
  [362, 372, 378, 382, 386, 388, 390],
  [360, 362, 372, 374, 382, 384, 386, 388, 394],
  [220, 230, 238, 246, 398, 402, 404, 412, 414, 416, 420, 424, 428, 430],
  [36, 42, 44, 50, 52, 56, 58, 398, 414, 420, 422, 426, 428, 430, 576, 584, 590, 592, 596, 598, 604],
  [44, 48, 50, 58, 62, 66, 68, 474, 478, 484, 486, 488, 492, 502, 504, 506, 510, 522, 524, 528, 538],
  [434, 446, 458, 460, 466, 508, 510, 512, 522, 524, 526, 528, 534, 536],
  [180, 182, 184, 194, 196, 202, 206, 208, 210, 212, 214]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [400, 414, 420, 422, 426, 430, 474, 476, 482, 484, 488, 490, 496, 500],
  [42, 44, 48, 52, 54, 58, 62, 66, 478, 482, 488, 492, 500, 502, 584, 588, 592, 594, 598, 602, 604, 606],
  [148, 158, 168, 174, 434, 438, 440, 448, 450, 452, 458, 460, 464, 466, 616, 634, 636, 642],
  [144, 148, 158, 164, 174, 182, 186, 188, 196, 198, 206, 208, 212, 214, 612, 616, 632, 634, 642],
  [612, 614, 618, 620, 624, 632, 634, 636, 638, 640],
  [360, 364, 366, 374, 384, 576, 584, 586, 590, 600, 612, 616, 618, 620, 636],
  [182, 188, 198, 202, 206, 208, 210, 504, 508, 510, 518, 524, 536, 538],
  [180, 182, 194, 206, 208, 214, 508, 510, 512, 522, 524, 526, 534, 536],
  [42, 44, 48, 50, 56, 58, 62, 66, 478, 484, 486, 492, 500, 502, 504, 506, 522, 528, 536, 538, 584, 588, 590, 596, 598, 602, 604, 606],
  [363, 374, 382, 384, 390, 392, 394],
  [374, 378, 384, 390, 392, 394, 382, 386, 388],
  [378, 382, 384, 386, 388, 390, 392, 394],
  [382, 384, 390, 392, 394, 386, 388],
  [159],
  [174, 178, 168, 156, 146, 170, 172],
  [178, 172, 146, 168, 170, 156],
  [467],
  [251, 230, 398, 402, 404, 412, 414, 416, 420, 424, 428, 430],
  [247],
  [405]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [426, 422, 420, 398, 424, 414, 430],
  [422, 424, 398, 414, 420, 430],
  [241, 402, 420, 416, 414],
  [227, 230, 398, 414, 420, 424, 430],
  [221],
  [398, 430, 414, 416, 420, 424, 230],
  [473],
  [491],
  [483],
  [430, 424, 414, 420, 422, 416, 474, 484, 476, 500],
  [424, 422, 420, 416, 414, 474, 484, 476, 500],
  [422, 416, 420, 414, 488, 484, 474, 476, 500, 496],
  [416, 414, 420, 488, 484, 474, 476, 500, 496],
  [414, 420, 496, 488, 484, 474, 476, 500],
  [420, 496, 488, 484, 474, 476, 500],
  [421],
  [477],
  [475],
  [485],
  [492, 478, 496]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [493],
  [496],
  [231],
  [244, 218, 226, 240],
  [35],
  [29],
  [5],
  [12, 22, 26],
  [425, 22, 26],
  [416, 414, 22, 26],
  [414, 22, 26],
  [22, 26],
  [415],
  [424, 416],
  [188, 198, 180, 194, 196, 200, 202, 212, 26, 6, 32, 10, 16, 20, 186],
  [213, 26, 6, 32, 10, 16, 20],
  [391],
  [389],
  [382, 394, 374, 384, 360, 392],
  [447, 26]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [245, 12, 16, 32, 22, 30],
  [226, 240, 16, 32, 22, 30, 12],
  [416, 248, 244, 238, 232, 250, 218],
  [227],
  [424],
  [437],
  [458, 448, 454, 446],
  [448, 454, 446],
  [454, 446],
  [365],
  [382, 394, 374, 384, 392],
  [393],
  [375],
  [382, 384],
  [27],
  [42, 66, 46, 56, 50, 48, 44, 62, 60, 504, 506, 522, 528, 536, 538, 584, 588, 590, 596, 598, 602, 604, 606],
  [66, 50, 48, 62, 46, 56, 44, 60, 504, 506, 522, 528, 536, 538, 584, 588, 590, 596, 598, 602, 604, 606],
  [50, 56, 46, 60, 48, 62, 44, 504, 506, 522, 528, 536, 538, 584, 588, 590, 596, 598, 602, 604, 606],
  [56, 46, 44, 48, 60, 62, 504, 506, 522, 528, 536, 538, 584, 588, 590, 596, 598, 602, 604, 606],
  [57]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [59],
  [70, 50, 52, 68],
  [50, 52, 68],
  [52, 68],
  [589],
  [586, 600, 610, 596, 590],
  [539],
  [505, 510, 508, 522, 524, 528, 536],
  [603],
  [605],
  [61, 506, 62, 44, 528, 536, 504, 522, 590, 596, 48, 584, 598, 606],
  [506, 44, 62, 48, 528, 536, 504, 522, 590, 596, 584, 598, 606],
  [507],
  [599],
  [45],
  [523],
  [607],
  [586, 596, 600, 590],
  [528, 504, 62, 50, 66, 48, 68, 590, 596, 584],
  [203, 508, 536, 534, 526, 512, 510, 524]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [207],
  [198, 188, 180, 194, 202],
  [199],
  [202, 194, 180],
  [529, 203],
  [53, 50, 536, 504, 584, 528, 590, 596],
  [50, 584, 536, 504, 528, 590, 596],
  [584, 596, 536, 504, 590, 528],
  [596, 590, 536, 504, 528],
  [51],
  [52, 584, 592, 62, 48, 594],
  [179, 632, 208, 634, 186, 196, 188, 182, 214, 612, 616, 642],
  [149],
  [171],
  [145],
  [157],
  [165],
  [168, 178],
  [178],
  [384, 620, 600, 586, 584, 612, 576, 590, 616, 618, 636]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [385],
  [619],
  [528, 536, 590, 596, 62, 48, 584],
  [536, 182, 208, 188, 590, 596, 62, 48, 584],
  [537, 596, 590, 62, 48, 68, 66, 584],
  [209],
  [188, 48, 536, 590, 596, 62, 202, 584],
  [189],
  [180, 202],
  [68, 48, 590, 62, 596, 537, 584],
  [593],
  [48, 62, 584, 66, 590, 596, 202],
  [49],
  [585],
  [68, 590, 596],
  [590, 596],
  [596],
  [612, 636, 196, 182, 214, 616, 186],
  [636, 616, 196, 182, 214, 186],
  [616, 186, 196, 182, 214]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [617],
  [621],
  [636],
  [187],
  [181],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 360 then (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])))) else (if i < 260 then (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD [])) else (if i < 300 then (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []) else (if i < 320 then rowsAtPart15[i-300]?.getD [] else (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []))))) else (if i < 540 then (if i < 440 then (if i < 400 then (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD []) else (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD [])) else (if i < 480 then (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []) else (if i < 500 then rowsAtPart24[i-480]?.getD [] else (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD [])))) else (if i < 640 then (if i < 580 then (if i < 560 then rowsAtPart27[i-540]?.getD [] else rowsAtPart28[i-560]?.getD []) else (if i < 600 then rowsAtPart29[i-580]?.getD [] else (if i < 620 then rowsAtPart30[i-600]?.getD [] else rowsAtPart31[i-620]?.getD []))) else (if i < 680 then (if i < 660 then rowsAtPart32[i-640]?.getD [] else rowsAtPart33[i-660]?.getD []) else (if i < 700 then rowsAtPart34[i-680]?.getD [] else (if i < 720 then rowsAtPart35[i-700]?.getD [] else rowsAtPart36[i-720]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 3),
  (1, 0, 2, 4),
  (1, 0, 2, 6),
  (1, 0, 2, 8),
  (1, 0, 2, 11),
  (1, 0, 2, 13),
  (1, 0, 2, 14),
  (1, 0, 2, 16),
  (1, 0, 3, 11),
  (1, 0, 3, 15),
  (1, 0, 3, 17),
  (1, 0, 4, 6),
  (1, 0, 4, 15),
  (1, 0, 4, 17),
  (1, 0, 5, 11),
  (1, 0, 6, 8),
  (1, 0, 6, 13),
  (1, 0, 6, 14),
  (1, 0, 6, 15),
  (1, 0, 6, 16)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 6, 17),
  (1, 0, 8, 11),
  (1, 0, 8, 13),
  (1, 0, 8, 15),
  (1, 0, 8, 17),
  (1, 0, 10, 11),
  (1, 0, 11, 12),
  (1, 0, 11, 13),
  (1, 0, 11, 14),
  (1, 0, 11, 16),
  (1, 0, 11, 17),
  (1, 0, 13, 14),
  (1, 0, 13, 15),
  (1, 0, 13, 16),
  (1, 0, 13, 17),
  (1, 0, 14, 15),
  (1, 0, 14, 17),
  (1, 0, 15, 16),
  (1, 0, 16, 17),
  (1, 1, 0, 7)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 0, 11),
  (1, 1, 0, 15),
  (1, 1, 0, 16),
  (1, 1, 0, 17),
  (1, 1, 3, 5),
  (1, 1, 3, 7),
  (1, 1, 3, 8),
  (1, 1, 3, 11),
  (1, 1, 3, 15),
  (1, 1, 3, 16),
  (1, 1, 3, 17),
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 4, 16),
  (1, 1, 4, 17),
  (1, 1, 5, 7),
  (1, 1, 5, 11),
  (1, 1, 5, 15),
  (1, 1, 5, 17),
  (1, 1, 6, 7)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 6, 8),
  (1, 1, 6, 10),
  (1, 1, 6, 16),
  (1, 1, 6, 17),
  (1, 1, 7, 8),
  (1, 1, 7, 9),
  (1, 1, 7, 10),
  (1, 1, 7, 11),
  (1, 1, 7, 12),
  (1, 1, 7, 13),
  (1, 1, 7, 15),
  (1, 1, 7, 16),
  (1, 1, 8, 10),
  (1, 1, 8, 11),
  (1, 1, 8, 12),
  (1, 1, 8, 13),
  (1, 1, 8, 15),
  (1, 1, 8, 16),
  (1, 1, 9, 16),
  (1, 1, 9, 17)
]

def keysAtPart4 : Array (Key) := #[
  (1, 1, 10, 11),
  (1, 1, 10, 13),
  (1, 1, 10, 15),
  (1, 1, 10, 16),
  (1, 1, 10, 17),
  (1, 1, 11, 12),
  (1, 1, 11, 16),
  (1, 1, 11, 17),
  (1, 1, 12, 15),
  (1, 1, 12, 16),
  (1, 1, 12, 17),
  (1, 1, 13, 16),
  (1, 1, 13, 17),
  (1, 1, 15, 16),
  (1, 1, 15, 17),
  (1, 4, 0, 1),
  (1, 4, 0, 2),
  (1, 4, 0, 6),
  (1, 4, 0, 9),
  (1, 4, 0, 12)
]

def keysAtPart5 : Array (Key) := #[
  (1, 4, 0, 13),
  (1, 4, 0, 14),
  (1, 4, 0, 15),
  (1, 4, 0, 17),
  (1, 4, 1, 2),
  (1, 4, 1, 7),
  (1, 4, 1, 10),
  (1, 4, 1, 12),
  (1, 4, 1, 15),
  (1, 4, 2, 3),
  (1, 4, 2, 6),
  (1, 4, 2, 9),
  (1, 4, 2, 10),
  (1, 4, 2, 12),
  (1, 4, 2, 13),
  (1, 4, 2, 14),
  (1, 4, 2, 17),
  (1, 4, 3, 15),
  (1, 4, 6, 7),
  (1, 4, 6, 10)
]

def keysAtPart6 : Array (Key) := #[
  (1, 4, 6, 12),
  (1, 4, 6, 15),
  (1, 4, 6, 17),
  (1, 4, 7, 9),
  (1, 4, 7, 12),
  (1, 4, 7, 13),
  (1, 4, 7, 14),
  (1, 4, 7, 15),
  (1, 4, 7, 17),
  (1, 4, 9, 10),
  (1, 4, 9, 12),
  (1, 4, 10, 12),
  (1, 4, 10, 13),
  (1, 4, 10, 14),
  (1, 4, 10, 15),
  (1, 4, 10, 17),
  (1, 4, 12, 13),
  (1, 4, 12, 14),
  (1, 4, 12, 15),
  (1, 4, 12, 17)
]

def keysAtPart7 : Array (Key) := #[
  (1, 4, 13, 15),
  (1, 4, 13, 17),
  (1, 4, 14, 15),
  (1, 4, 15, 17),
  (1, 5, 0, 1),
  (1, 5, 0, 3),
  (1, 5, 0, 4),
  (1, 5, 0, 8),
  (1, 5, 0, 9),
  (1, 5, 0, 11),
  (1, 5, 0, 13),
  (1, 5, 0, 14),
  (1, 5, 0, 15),
  (1, 5, 0, 16),
  (1, 5, 0, 17),
  (1, 5, 1, 4),
  (1, 5, 1, 9),
  (1, 5, 1, 11),
  (1, 5, 1, 15),
  (1, 5, 2, 4)
]

def keysAtPart8 : Array (Key) := #[
  (1, 5, 2, 13),
  (1, 5, 3, 9),
  (1, 5, 3, 11),
  (1, 5, 3, 13),
  (1, 5, 3, 15),
  (1, 5, 4, 7),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 11),
  (1, 5, 4, 13),
  (1, 5, 4, 14),
  (1, 5, 4, 15),
  (1, 5, 4, 16),
  (1, 5, 4, 17),
  (1, 5, 7, 9),
  (1, 5, 7, 11),
  (1, 5, 7, 13),
  (1, 5, 7, 14),
  (1, 5, 7, 15),
  (1, 5, 8, 9)
]

def keysAtPart9 : Array (Key) := #[
  (1, 5, 8, 11),
  (1, 5, 8, 13),
  (1, 5, 8, 15),
  (1, 5, 9, 10),
  (1, 5, 9, 11),
  (1, 5, 9, 14),
  (1, 5, 9, 16),
  (1, 5, 10, 15),
  (1, 5, 11, 13),
  (1, 5, 11, 14),
  (1, 5, 11, 16),
  (1, 5, 11, 17),
  (1, 5, 13, 15),
  (1, 5, 13, 16),
  (1, 5, 14, 15),
  (1, 5, 15, 16),
  (1, 6, 1, 2),
  (1, 6, 1, 3),
  (1, 6, 1, 4),
  (1, 6, 1, 5)
]

def keysAtPart10 : Array (Key) := #[
  (1, 6, 1, 7),
  (1, 6, 1, 9),
  (1, 6, 1, 10),
  (1, 6, 1, 11),
  (1, 6, 1, 12),
  (1, 6, 1, 15),
  (1, 6, 2, 5),
  (1, 6, 2, 7),
  (1, 6, 2, 12),
  (1, 6, 2, 14),
  (1, 6, 2, 17),
  (1, 6, 3, 7),
  (1, 6, 3, 14),
  (1, 6, 3, 17),
  (1, 6, 4, 14),
  (1, 6, 5, 7),
  (1, 6, 5, 8),
  (1, 6, 5, 11),
  (1, 6, 5, 14),
  (1, 6, 5, 15)
]

def keysAtPart11 : Array (Key) := #[
  (1, 6, 5, 16),
  (1, 6, 5, 17),
  (1, 6, 7, 8),
  (1, 6, 7, 9),
  (1, 6, 7, 10),
  (1, 6, 7, 12),
  (1, 6, 7, 14),
  (1, 6, 7, 15),
  (1, 6, 7, 16),
  (1, 6, 8, 12),
  (1, 6, 8, 17),
  (1, 6, 9, 14),
  (1, 6, 9, 17),
  (1, 6, 10, 14),
  (1, 6, 10, 17),
  (1, 6, 11, 12),
  (1, 6, 11, 14),
  (1, 6, 11, 17),
  (1, 6, 12, 14),
  (1, 6, 12, 15)
]

def keysAtPart12 : Array (Key) := #[
  (1, 6, 12, 16),
  (1, 6, 12, 17),
  (1, 6, 14, 15),
  (1, 6, 15, 17),
  (1, 6, 16, 17),
  (1, 10, 0, 1),
  (1, 10, 0, 6),
  (1, 10, 0, 9),
  (1, 10, 0, 11),
  (1, 10, 0, 13),
  (1, 10, 0, 14),
  (1, 10, 0, 15),
  (1, 10, 1, 2),
  (1, 10, 1, 7),
  (1, 10, 1, 12),
  (1, 10, 1, 15),
  (1, 10, 1, 16),
  (1, 10, 1, 17),
  (1, 10, 2, 6),
  (1, 10, 2, 9)
]

def keysAtPart13 : Array (Key) := #[
  (1, 10, 2, 11),
  (1, 10, 2, 13),
  (1, 10, 2, 14),
  (1, 10, 3, 11),
  (1, 10, 6, 7),
  (1, 10, 6, 12),
  (1, 10, 6, 15),
  (1, 10, 6, 16),
  (1, 10, 6, 17),
  (1, 10, 7, 9),
  (1, 10, 7, 11),
  (1, 10, 7, 13),
  (1, 10, 7, 14),
  (1, 10, 7, 15),
  (1, 10, 9, 12),
  (1, 10, 9, 16),
  (1, 10, 9, 17),
  (1, 10, 11, 12),
  (1, 10, 11, 14),
  (1, 10, 11, 15)
]

def keysAtPart14 : Array (Key) := #[
  (1, 10, 11, 16),
  (1, 10, 12, 13),
  (1, 10, 12, 14),
  (1, 10, 12, 15),
  (1, 10, 13, 15),
  (1, 10, 13, 16),
  (1, 10, 13, 17),
  (1, 10, 14, 15),
  (1, 10, 14, 16),
  (1, 10, 14, 17),
  (1, 10, 15, 17),
  (1, 11, 0, 4),
  (1, 11, 0, 9),
  (1, 11, 0, 10),
  (1, 11, 0, 13),
  (1, 11, 0, 14),
  (1, 11, 0, 15),
  (1, 11, 0, 17),
  (1, 11, 1, 4),
  (1, 11, 1, 9)
]

def keysAtPart15 : Array (Key) := #[
  (1, 11, 1, 10),
  (1, 11, 1, 12),
  (1, 11, 1, 13),
  (1, 11, 1, 14),
  (1, 11, 1, 15),
  (1, 11, 1, 17),
  (1, 11, 2, 14),
  (1, 11, 3, 13),
  (1, 11, 3, 14),
  (1, 11, 3, 15),
  (1, 11, 3, 17),
  (1, 11, 4, 7),
  (1, 11, 4, 10),
  (1, 11, 4, 12),
  (1, 11, 4, 13),
  (1, 11, 4, 14),
  (1, 11, 4, 17),
  (1, 11, 7, 9),
  (1, 11, 8, 13),
  (1, 11, 9, 10)
]

def keysAtPart16 : Array (Key) := #[
  (1, 11, 9, 12),
  (1, 11, 9, 13),
  (1, 11, 9, 14),
  (1, 11, 9, 17),
  (1, 11, 10, 12),
  (1, 11, 10, 13),
  (1, 11, 10, 14),
  (1, 11, 10, 15),
  (1, 11, 10, 17),
  (1, 11, 12, 13),
  (1, 11, 12, 14),
  (1, 11, 12, 15),
  (1, 11, 12, 17),
  (1, 11, 13, 14),
  (1, 11, 13, 16),
  (1, 11, 13, 17),
  (1, 11, 14, 15),
  (1, 11, 14, 16),
  (1, 11, 14, 17),
  (1, 12, 1, 2)
]

def keysAtPart17 : Array (Key) := #[
  (1, 12, 1, 11),
  (1, 12, 1, 15),
  (1, 12, 2, 3),
  (1, 12, 2, 4),
  (1, 12, 2, 7),
  (1, 12, 2, 8),
  (1, 12, 2, 10),
  (1, 12, 2, 11),
  (1, 12, 2, 13),
  (1, 12, 2, 14),
  (1, 12, 2, 16),
  (1, 12, 2, 17),
  (1, 12, 3, 11),
  (1, 12, 3, 13),
  (1, 12, 3, 15),
  (1, 12, 4, 7),
  (1, 12, 4, 11),
  (1, 12, 4, 13),
  (1, 12, 4, 15),
  (1, 12, 7, 9)
]

def keysAtPart18 : Array (Key) := #[
  (1, 12, 7, 11),
  (1, 12, 7, 15),
  (1, 12, 7, 17),
  (1, 12, 8, 11),
  (1, 12, 8, 13),
  (1, 12, 8, 15),
  (1, 12, 9, 11),
  (1, 12, 10, 11),
  (1, 12, 10, 13),
  (1, 12, 10, 15),
  (1, 12, 11, 13),
  (1, 12, 11, 14),
  (1, 12, 11, 16),
  (1, 12, 11, 17),
  (1, 12, 13, 15),
  (1, 12, 13, 16),
  (1, 12, 13, 17),
  (1, 12, 14, 15),
  (1, 12, 15, 16),
  (1, 12, 15, 17)
]

def keysAtPart19 : Array (Key) := #[
  (1, 13, 2, 5),
  (1, 13, 2, 7),
  (1, 13, 2, 12),
  (1, 13, 2, 14),
  (1, 13, 2, 17),
  (1, 13, 3, 5),
  (1, 13, 3, 7),
  (1, 13, 3, 12),
  (1, 13, 3, 14),
  (1, 13, 3, 17),
  (1, 13, 4, 5),
  (1, 13, 4, 7),
  (1, 13, 4, 12),
  (1, 13, 4, 14),
  (1, 13, 4, 17),
  (1, 13, 5, 7),
  (1, 13, 5, 8),
  (1, 13, 5, 10),
  (1, 13, 5, 11),
  (1, 13, 5, 14)
]

def keysAtPart20 : Array (Key) := #[
  (1, 13, 5, 16),
  (1, 13, 7, 8),
  (1, 13, 7, 9),
  (1, 13, 7, 10),
  (1, 13, 7, 11),
  (1, 13, 7, 12),
  (1, 13, 7, 14),
  (1, 13, 7, 16),
  (1, 13, 8, 12),
  (1, 13, 8, 14),
  (1, 13, 8, 17),
  (1, 13, 9, 14),
  (1, 13, 9, 17),
  (1, 13, 10, 12),
  (1, 13, 10, 14),
  (1, 13, 10, 17),
  (1, 13, 11, 12),
  (1, 13, 11, 14),
  (1, 13, 11, 17),
  (1, 13, 12, 14)
]

def keysAtPart21 : Array (Key) := #[
  (1, 13, 12, 16),
  (1, 13, 14, 16),
  (1, 13, 14, 17),
  (1, 13, 16, 17),
  (1, 14, 0, 1),
  (1, 14, 0, 2),
  (1, 14, 0, 3),
  (1, 14, 0, 4),
  (1, 14, 0, 9),
  (1, 14, 0, 10),
  (1, 14, 0, 11),
  (1, 14, 0, 12),
  (1, 14, 0, 15),
  (1, 14, 0, 16),
  (1, 14, 1, 2),
  (1, 14, 1, 3),
  (1, 14, 1, 7),
  (1, 14, 1, 10),
  (1, 14, 1, 12),
  (1, 14, 1, 16)
]

def keysAtPart22 : Array (Key) := #[
  (1, 14, 2, 9),
  (1, 14, 2, 12),
  (1, 14, 2, 17),
  (1, 14, 3, 9),
  (1, 14, 3, 12),
  (1, 14, 3, 16),
  (1, 14, 3, 17),
  (1, 14, 4, 12),
  (1, 14, 4, 17),
  (1, 14, 7, 9),
  (1, 14, 7, 12),
  (1, 14, 9, 10),
  (1, 14, 9, 12),
  (1, 14, 9, 16),
  (1, 14, 9, 17),
  (1, 14, 10, 12),
  (1, 14, 10, 16),
  (1, 14, 10, 17),
  (1, 14, 11, 12),
  (1, 14, 11, 17)
]

def keysAtPart23 : Array (Key) := #[
  (1, 14, 12, 15),
  (1, 14, 12, 16),
  (1, 14, 12, 17),
  (1, 14, 15, 17),
  (1, 14, 16, 17),
  (1, 16, 0, 4),
  (1, 16, 0, 6),
  (1, 16, 0, 7),
  (1, 16, 0, 9),
  (1, 16, 0, 10),
  (1, 16, 0, 11),
  (1, 16, 0, 13),
  (1, 16, 0, 14),
  (1, 16, 0, 15),
  (1, 16, 0, 17),
  (1, 16, 4, 5),
  (1, 16, 4, 7),
  (1, 16, 4, 10),
  (1, 16, 4, 12),
  (1, 16, 4, 17)
]

def keysAtPart24 : Array (Key) := #[
  (1, 16, 5, 6),
  (1, 16, 5, 7),
  (1, 16, 5, 8),
  (1, 16, 5, 10),
  (1, 16, 5, 11),
  (1, 16, 5, 13),
  (1, 16, 5, 14),
  (1, 16, 5, 15),
  (1, 16, 6, 7),
  (1, 16, 6, 10),
  (1, 16, 6, 12),
  (1, 16, 6, 17),
  (1, 16, 7, 8),
  (1, 16, 7, 9),
  (1, 16, 7, 10),
  (1, 16, 7, 11),
  (1, 16, 7, 12),
  (1, 16, 7, 13),
  (1, 16, 7, 14),
  (1, 16, 7, 15)
]

def keysAtPart25 : Array (Key) := #[
  (1, 16, 8, 10),
  (1, 16, 8, 12),
  (1, 16, 9, 17),
  (1, 16, 10, 11),
  (1, 16, 10, 12),
  (1, 16, 10, 13),
  (1, 16, 10, 14),
  (1, 16, 10, 15),
  (1, 16, 11, 12),
  (1, 16, 11, 17),
  (1, 16, 12, 13),
  (1, 16, 12, 14),
  (1, 16, 12, 15),
  (1, 16, 13, 17),
  (1, 16, 14, 17),
  (1, 16, 15, 17),
  (1, 17, 0, 2),
  (1, 17, 0, 11),
  (1, 17, 0, 12),
  (1, 17, 0, 15)
]

def keysAtPart26 : Array (Key) := #[
  (1, 17, 1, 2),
  (1, 17, 2, 3),
  (1, 17, 2, 4),
  (1, 17, 2, 6),
  (1, 17, 2, 10),
  (1, 17, 2, 11),
  (1, 17, 2, 12),
  (1, 17, 2, 13),
  (1, 17, 2, 14),
  (1, 17, 3, 11),
  (1, 17, 3, 12),
  (1, 17, 3, 15),
  (1, 17, 4, 11),
  (1, 17, 4, 12),
  (1, 17, 4, 15),
  (1, 17, 10, 12),
  (1, 17, 11, 12),
  (1, 17, 12, 15),
  (2, 92634, 0, 0),
  (2, 174278, 0, 0)
]

def keysAtPart27 : Array (Key) := #[
  (2, 151715, 0, 0),
  (2, 198029, 0, 0),
  (2, 66973, 0, 0),
  (2, 231812, 0, 0),
  (2, 235701, 0, 0),
  (2, 171173, 0, 0),
  (2, 101853, 0, 0),
  (2, 93659, 0, 0),
  (2, 43205, 0, 0),
  (2, 163051, 0, 0),
  (2, 71069, 0, 0),
  (2, 248196, 0, 0),
  (2, 131202, 0, 0),
  (2, 218541, 0, 0),
  (2, 104925, 0, 0),
  (2, 174276, 0, 0),
  (2, 256452, 0, 0),
  (2, 202157, 0, 0),
  (2, 222638, 0, 0),
  (2, 226734, 0, 0)
]

def keysAtPart28 : Array (Key) := #[
  (2, 160995, 0, 0),
  (2, 72093, 0, 0),
  (2, 97755, 0, 0),
  (2, 67999, 0, 0),
  (2, 90563, 0, 0),
  (2, 221570, 0, 0),
  (2, 248262, 0, 0),
  (2, 256391, 0, 0),
  (2, 159907, 0, 0),
  (2, 166100, 0, 0),
  (2, 136365, 0, 0),
  (2, 256406, 0, 0),
  (2, 69020, 0, 0),
  (2, 202125, 0, 0),
  (2, 162035, 0, 0),
  (2, 43141, 0, 0),
  (2, 19869, 0, 0),
  (2, 125140, 0, 0),
  (2, 155843, 0, 0),
  (2, 260551, 0, 0)
]

def keysAtPart29 : Array (Key) := #[
  (2, 85403, 0, 0),
  (2, 201891, 0, 0),
  (2, 39076, 0, 0),
  (2, 36005, 0, 0),
  (2, 31995, 0, 0),
  (2, 4285, 0, 0),
  (2, 198061, 0, 0),
  (2, 159939, 0, 0),
  (2, 60636, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 300 then (if i < 140 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 100 then (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)) else (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)))) else (if i < 220 then (if i < 180 then (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0)) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))) else (if i < 260 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0)) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0))))) else (if i < 440 then (if i < 360 then (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0))) else (if i < 400 then (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0)) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0)))) else (if i < 520 then (if i < 480 then (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0)) else (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else keysAtPart25[i-500]?.getD (3,0,0,0))) else (if i < 560 then (if i < 540 then keysAtPart26[i-520]?.getD (3,0,0,0) else keysAtPart27[i-540]?.getD (3,0,0,0)) else (if i < 580 then keysAtPart28[i-560]?.getD (3,0,0,0) else keysAtPart29[i-580]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(245, 361), (252, 365), (544, 0)],
  [(589, 363), (541, 372), (246, 361), (258, 365), (544, 0)],
  [(590, 374), (253, 363), (264, 373), (541, 0)],
  [(591, 378), (247, 361), (259, 365), (269, 375), (544, 0)],
  [(105, 147), (118, 157), (123, 163), (124, 169), (125, 171), (126, 173), (127, 175), (128, 179), (542, 0)],
  [(593, 159), (542, 162), (98, 145), (111, 149), (129, 165), (545, 0)],
  [(593, 159), (594, 174), (102, 145), (117, 151), (134, 165), (549, 0)],
  [(351, 437), (362, 447), (373, 455), (376, 459), (379, 463), (548, 0)],
  [(210, 221), (237, 239), (243, 247), (575, 0)],
  [(205, 219), (219, 227), (227, 231), (239, 241), (242, 245), (243, 251), (568, 0)],
  [(291, 397), (298, 399), (311, 411), (312, 417), (313, 421), (314, 423), (315, 425), (316, 431), (560, 0)],
  [(561, 416), (572, 396), (293, 0)],
  [(599, 405), (600, 426), (296, 397), (309, 403), (327, 417), (543, 0)],
  [(598, 247), (599, 405), (204, 219), (208, 221), (225, 231), (229, 233), (235, 239), (238, 245), (240, 249), (241, 251), (567, 0)],
  [(598, 247), (599, 405), (199, 219), (206, 221), (216, 233), (217, 239), (218, 245), (220, 249), (221, 251), (601, 422), (307, 403), (325, 417), (567, 0)],
  [(196, 219), (206, 227), (207, 231), (208, 241), (209, 245), (210, 251), (568, 0)],
  [(598, 247), (599, 405), (604, 221), (601, 422), (603, 227), (307, 403), (318, 413), (334, 429), (602, 241), (575, 238), (597, 251), (203, 219), (236, 245), (568, 0)],
  [(380, 479), (381, 483), (382, 493), (383, 497), (384, 503), (540, 0)],
  [(398, 479), (404, 483), (416, 493), (417, 497), (418, 503), (540, 0)],
  [(386, 475), (391, 477), (395, 479), (401, 485), (402, 487), (403, 489), (405, 493), (406, 497), (407, 501), (555, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(606, 473), (607, 491), (608, 483), (601, 398), (563, 426), (304, 0)],
  [(599, 405), (609, 430), (297, 397), (305, 399), (310, 403), (543, 0)],
  [(607, 491), (608, 483), (610, 424), (306, 401), (336, 427), (338, 431), (580, 0)],
  [(611, 422), (302, 399), (307, 403), (333, 425), (335, 431), (602, 241), (605, 230), (200, 219), (211, 223), (215, 227), (222, 233), (223, 235), (224, 237), (226, 245), (228, 249), (569, 0)],
  [(612, 416), (300, 399), (325, 423), (326, 425), (328, 431), (601, 0)],
  [(613, 414), (292, 397), (299, 399), (317, 411), (319, 417), (321, 423), (322, 425), (323, 431), (560, 0)],
  [(301, 399), (320, 415), (324, 417), (329, 423), (330, 425), (331, 427), (332, 431), (561, 0)],
  [(608, 483), (390, 479), (392, 493), (393, 497), (394, 503), (540, 0)],
  [(608, 483), (385, 479), (387, 493), (388, 497), (389, 503), (540, 0)],
  [(608, 483), (396, 479), (408, 493), (409, 497), (410, 503), (540, 0)],
  [(608, 483), (616, 477), (617, 475), (618, 485), (540, 502), (412, 487), (415, 489), (423, 501), (555, 0)],
  [(615, 421), (616, 477), (617, 475), (618, 485), (413, 489), (419, 497), (420, 501), (614, 0)],
  [(615, 421), (616, 477), (617, 475), (618, 485), (620, 493), (619, 478), (397, 489), (400, 501), (614, 0)],
  [(200, 219), (211, 223), (215, 227), (222, 233), (223, 235), (224, 237), (225, 241), (226, 245), (228, 249), (569, 0)],
  [(622, 231), (568, 250), (213, 223), (230, 233), (232, 235), (234, 237), (244, 249), (569, 0)],
  [(10, 7), (13, 9), (20, 13), (24, 17), (30, 23), (34, 27), (36, 29), (38, 33), (538, 0)],
  [(624, 35), (6, 5), (17, 13), (28, 23), (31, 27), (35, 31), (539, 0)],
  [(625, 29), (0, 7), (1, 9), (2, 13), (3, 17), (4, 23), (5, 27), (7, 33), (538, 0)],
  [(624, 35), (625, 29), (626, 5), (539, 30), (9, 7), (12, 9), (23, 17), (37, 33), (538, 0)],
  [(615, 421), (624, 35), (625, 29), (626, 5), (295, 397), (308, 403), (322, 415), (326, 417), (627, 12), (11, 9), (15, 17), (18, 31), (19, 33), (571, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(615, 421), (616, 477), (617, 475), (618, 485), (621, 496), (624, 35), (625, 29), (626, 5), (627, 12), (628, 425), (421, 501), (11, 9), (15, 17), (18, 31), (19, 33), (610, 422), (294, 397), (307, 403), (571, 0)],
  [(615, 421), (628, 425), (629, 416), (300, 399), (325, 423), (328, 431), (601, 0)],
  [(615, 421), (628, 425), (630, 414), (292, 397), (299, 399), (317, 411), (319, 417), (321, 423), (323, 431), (560, 0)],
  [(615, 421), (292, 397), (299, 399), (317, 411), (319, 417), (321, 423), (322, 425), (323, 431), (560, 0)],
  [(615, 421), (616, 477), (617, 475), (618, 485), (621, 496), (622, 231), (632, 415), (421, 501), (610, 422), (302, 399), (335, 431), (605, 0)],
  [(624, 35), (625, 29), (626, 5), (558, 210), (158, 183), (192, 207), (194, 209), (562, 0)],
  [(624, 35), (625, 29), (626, 5), (153, 181), (172, 189), (186, 199), (190, 203), (195, 211), (558, 0)],
  [(251, 361), (255, 363), (266, 373), (273, 375), (279, 383), (283, 385), (284, 387), (287, 389), (290, 395), (574, 0)],
  [(636, 391), (250, 361), (262, 365), (272, 375), (278, 383), (282, 385), (288, 393), (289, 395), (544, 0)],
  [(636, 391), (637, 389), (544, 364), (592, 386), (261, 0)],
  [(624, 35), (625, 29), (626, 5), (355, 441), (359, 451), (360, 455), (361, 463), (631, 22), (8, 7), (14, 11), (21, 17), (25, 21), (26, 25), (29, 33), (559, 0)],
  [(624, 35), (625, 29), (626, 5), (212, 223), (214, 225), (218, 227), (231, 235), (233, 237), (238, 241), (566, 0)],
  [(624, 35), (625, 29), (626, 5), (640, 245), (623, 218), (197, 223), (198, 225), (201, 235), (202, 237), (566, 0)],
  [(598, 247), (599, 405), (604, 221), (615, 421), (622, 231), (632, 415), (633, 424), (567, 402), (308, 0)],
  [(615, 421), (632, 415), (199, 219), (216, 233), (217, 239), (218, 245), (220, 249), (221, 251), (642, 416), (300, 399), (325, 423), (326, 425), (328, 431), (601, 0)],
  [(615, 421), (632, 415), (633, 416), (300, 399), (325, 423), (328, 431), (601, 0)],
  [(339, 435), (342, 439), (343, 441), (344, 447), (345, 449), (346, 453), (347, 455), (348, 459), (349, 461), (350, 465), (547, 0)],
  [(645, 437), (548, 462), (341, 435), (354, 439), (358, 441), (369, 453), (377, 461), (378, 465), (547, 0)],
  [(645, 437), (646, 458), (353, 439), (357, 441), (368, 453), (374, 463), (375, 465), (546, 0)],
  [(645, 437), (647, 448), (364, 459), (365, 463), (548, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(636, 391), (637, 389), (252, 363), (258, 373), (259, 379), (260, 383), (261, 387), (573, 0)],
  [(636, 391), (637, 389), (638, 360), (592, 386), (249, 0)],
  [(636, 391), (637, 389), (256, 363), (267, 373), (275, 379), (280, 383), (285, 387), (573, 0)],
  [(636, 391), (637, 389), (253, 363), (264, 373), (269, 379), (270, 383), (271, 387), (573, 0)],
  [(636, 391), (637, 389), (651, 393), (652, 375), (650, 394), (257, 363), (268, 373), (276, 379), (286, 387), (541, 0)],
  [(615, 421), (632, 415), (643, 227), (644, 424), (16, 13), (22, 17), (27, 23), (32, 31), (33, 33), (308, 403), (326, 417), (641, 240), (602, 0)],
  [(618, 485), (620, 493), (621, 496), (399, 479), (411, 487), (421, 501), (422, 503), (588, 58), (40, 37), (73, 53), (86, 69), (87, 71), (553, 0)],
  [(599, 405), (615, 421), (632, 415), (644, 424), (655, 42), (295, 397), (303, 399), (308, 403), (326, 417), (333, 423), (46, 53), (47, 59), (49, 69), (50, 71), (551, 0)],
  [(656, 66), (41, 37), (48, 43), (76, 53), (93, 69), (94, 71), (553, 0)],
  [(624, 35), (657, 50), (39, 37), (45, 43), (64, 53), (65, 55), (67, 59), (70, 67), (71, 69), (552, 0)],
  [(616, 477), (617, 475), (620, 493), (621, 496), (61, 49), (66, 51), (72, 53), (80, 59), (81, 63), (82, 67), (83, 69), (84, 71), (399, 479), (411, 487), (414, 489), (556, 0)],
  [(659, 57), (40, 37), (47, 43), (56, 47), (67, 51), (73, 53), (85, 61), (86, 69), (87, 71), (553, 0)],
  [(599, 405), (615, 421), (632, 415), (644, 424), (659, 57), (660, 59), (295, 397), (303, 399), (308, 403), (326, 417), (333, 423), (551, 66), (41, 37), (48, 43), (57, 47), (88, 61), (553, 0)],
  [(624, 35), (659, 57), (660, 59), (661, 70), (43, 37), (50, 43), (54, 45), (58, 47), (63, 49), (79, 55), (90, 61), (92, 63), (94, 67), (552, 0)],
  [(624, 35), (659, 57), (660, 59), (662, 50), (39, 37), (45, 43), (51, 45), (55, 47), (59, 49), (65, 55), (68, 61), (69, 63), (70, 67), (552, 0)],
  [(466, 577), (480, 587), (488, 591), (489, 597), (490, 601), (491, 611), (570, 0)],
  [(654, 27), (570, 576), (639, 447), (465, 585), (468, 595), (470, 599), (473, 607), (648, 454), (340, 435), (363, 449), (370, 459), (371, 461), (372, 465), (564, 0)],
  [(596, 467), (654, 27), (442, 509), (446, 511), (448, 513), (454, 523), (457, 525), (459, 527), (462, 529), (463, 535), (464, 537), (639, 447), (648, 454), (340, 435), (370, 459), (371, 461), (578, 0)],
  [(596, 467), (654, 27), (427, 513), (430, 527), (432, 535), (639, 447), (648, 454), (340, 435), (370, 459), (371, 461), (578, 0)],
  [(471, 577), (485, 587), (497, 591), (505, 597), (510, 601), (513, 611), (570, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(472, 577), (486, 587), (498, 591), (506, 597), (511, 601), (514, 611), (570, 0)],
  [(68, 51), (74, 53), (89, 69), (662, 0)],
  [(618, 485), (620, 493), (621, 496), (659, 57), (660, 59), (664, 589), (666, 539), (668, 603), (669, 605), (670, 61), (399, 479), (411, 487), (421, 501), (422, 503), (658, 46), (44, 43), (55, 51), (57, 67), (588, 0)],
  [(666, 539), (424, 505), (434, 509), (435, 511), (436, 519), (437, 525), (438, 529), (439, 537), (557, 0)],
  [(470, 577), (484, 587), (495, 591), (503, 597), (508, 601), (509, 611), (570, 0)],
  [(51, 51), (52, 53), (53, 69), (662, 0)],
  [(666, 539), (428, 505), (440, 509), (443, 511), (449, 519), (451, 525), (452, 529), (453, 537), (557, 0)],
  [(473, 577), (487, 587), (499, 591), (507, 597), (512, 601), (515, 611), (570, 0)],
  [(624, 35), (625, 29), (644, 424), (654, 27), (664, 589), (673, 599), (676, 607), (665, 610), (628, 22), (474, 577), (479, 585), (502, 595), (21, 17), (29, 33), (565, 0)],
  [(617, 475), (618, 485), (620, 493), (621, 496), (660, 59), (666, 539), (672, 507), (673, 599), (674, 45), (675, 523), (676, 607), (399, 479), (411, 487), (414, 489), (422, 503), (671, 536), (445, 511), (456, 525), (577, 0)],
  [(675, 523), (149, 181), (157, 183), (175, 195), (188, 207), (189, 209), (191, 215), (587, 0)],
  [(150, 181), (160, 185), (163, 187), (169, 189), (176, 195), (181, 197), (188, 203), (192, 211), (193, 213), (554, 0)],
  [(624, 35), (625, 29), (626, 5), (644, 424), (654, 27), (628, 22), (8, 7), (14, 11), (21, 17), (25, 21), (29, 33), (558, 210), (635, 213), (164, 187), (182, 197), (187, 201), (634, 0)],
  [(680, 207), (148, 181), (156, 183), (161, 187), (167, 189), (174, 195), (179, 197), (183, 201), (184, 203), (185, 209), (186, 213), (562, 0)],
  [(680, 207), (682, 199), (681, 188), (155, 183), (159, 185), (166, 197), (170, 209), (171, 211), (172, 213), (173, 215), (579, 0)],
  [(441, 509), (444, 511), (447, 513), (455, 525), (458, 527), (460, 535), (461, 537), (679, 0)],
  [(672, 507), (673, 599), (674, 45), (675, 523), (676, 607), (60, 49), (75, 63), (671, 0)],
  [(672, 507), (673, 599), (674, 45), (675, 523), (676, 607), (685, 53), (662, 68), (62, 49), (91, 63), (671, 0)],
  [(672, 507), (673, 599), (674, 45), (675, 523), (676, 607), (686, 50), (59, 49), (69, 63), (671, 0)],
  [(687, 584), (475, 587), (478, 601), (677, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(64, 53), (71, 69), (663, 0)],
  [(608, 483), (620, 493), (621, 496), (660, 59), (664, 589), (668, 603), (669, 605), (673, 599), (674, 45), (676, 607), (663, 68), (399, 479), (414, 489), (421, 501), (422, 503), (49, 43), (78, 55), (93, 67), (581, 0)],
  [(593, 159), (644, 424), (654, 27), (680, 207), (682, 199), (103, 145), (116, 149), (135, 165), (143, 175), (628, 22), (583, 212), (8, 7), (14, 11), (21, 17), (25, 21), (29, 33), (635, 0)],
  [(593, 159), (96, 145), (104, 147), (109, 151), (110, 157), (112, 165), (113, 169), (114, 171), (115, 173), (116, 179), (549, 0)],
  [(593, 159), (692, 149), (100, 145), (132, 165), (136, 169), (140, 175), (141, 179), (545, 0)],
  [(693, 171), (95, 147), (97, 157), (99, 169), (101, 173), (103, 179), (595, 0)],
  [(593, 159), (692, 149), (694, 145), (119, 165), (120, 169), (121, 175), (122, 179), (545, 0)],
  [(693, 171), (695, 157), (106, 147), (131, 169), (133, 173), (135, 179), (595, 0)],
  [(593, 159), (692, 149), (693, 171), (694, 145), (695, 157), (696, 165), (545, 174), (108, 147), (142, 173), (595, 0)],
  [(693, 171), (695, 157), (697, 168), (107, 147), (130, 163), (137, 173), (138, 175), (550, 0)],
  [(649, 365), (652, 375), (653, 382), (248, 361), (263, 367), (585, 0)],
  [(636, 391), (637, 389), (254, 363), (265, 373), (274, 379), (277, 383), (281, 387), (573, 0)],
  [(593, 159), (596, 467), (654, 27), (692, 149), (698, 178), (521, 617), (529, 635), (530, 637), (531, 643), (639, 447), (139, 169), (143, 175), (648, 454), (340, 435), (352, 439), (356, 441), (363, 449), (366, 451), (367, 453), (370, 459), (371, 461), (372, 465), (582, 0)],
  [(675, 523), (688, 504), (425, 509), (426, 511), (429, 525), (667, 0)],
  [(666, 539), (680, 207), (682, 199), (702, 528), (431, 505), (441, 509), (444, 511), (450, 519), (455, 525), (684, 203), (586, 210), (152, 181), (178, 195), (681, 0)],
  [(689, 51), (433, 505), (461, 529), (678, 0)],
  [(682, 199), (151, 181), (170, 189), (177, 195), (189, 203), (681, 0)],
  [(624, 35), (625, 29), (626, 5), (644, 424), (654, 27), (682, 199), (705, 209), (628, 22), (703, 182), (8, 7), (14, 11), (21, 17), (25, 21), (29, 33), (144, 181), (158, 211), (558, 0)],
  [(146, 181), (165, 195), (168, 203), (683, 0)],
  [(624, 35), (625, 29), (626, 5), (644, 424), (654, 27), (682, 199), (707, 189), (683, 194), (628, 22), (178, 211), (8, 7), (14, 11), (21, 17), (25, 21), (29, 33), (558, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(663, 52), (704, 66), (76, 0)],
  [(482, 587), (492, 591), (500, 597), (501, 601), (677, 0)],
  [(615, 421), (632, 415), (644, 424), (659, 57), (660, 59), (669, 605), (673, 599), (674, 45), (689, 51), (707, 189), (710, 593), (303, 399), (333, 423), (336, 427), (337, 429), (338, 431), (706, 536), (704, 68), (42, 37), (49, 43), (77, 53), (576, 576), (690, 594), (468, 0)],
  [(689, 51), (60, 53), (62, 69), (662, 0)],
  [(475, 587), (476, 591), (477, 597), (478, 601), (677, 0)],
  [(705, 209), (707, 189), (712, 49), (713, 585), (663, 52), (75, 63), (76, 67), (709, 537), (711, 202), (703, 182), (157, 0)],
  [(615, 421), (632, 415), (644, 424), (659, 57), (660, 59), (669, 605), (673, 599), (674, 45), (689, 51), (710, 593), (712, 49), (713, 585), (714, 68), (303, 399), (333, 423), (336, 427), (337, 429), (338, 431), (42, 37), (49, 43), (77, 53), (91, 63), (576, 576), (690, 594), (468, 0)],
  [(624, 35), (625, 29), (644, 424), (654, 27), (664, 589), (673, 599), (676, 607), (713, 585), (715, 590), (628, 22), (467, 577), (481, 587), (493, 595), (496, 601), (21, 17), (29, 33), (565, 0)],
  [(593, 159), (596, 467), (654, 27), (692, 149), (698, 178), (700, 385), (701, 619), (713, 585), (716, 596), (639, 447), (139, 169), (143, 175), (469, 577), (483, 587), (494, 591), (504, 601), (648, 454), (699, 620), (340, 435), (352, 439), (356, 441), (363, 449), (366, 451), (367, 453), (370, 459), (371, 461), (372, 465), (532, 635), (534, 643), (582, 0)],
  [(593, 159), (596, 467), (654, 27), (692, 149), (698, 178), (717, 612), (639, 447), (139, 169), (143, 175), (517, 635), (519, 643), (648, 454), (340, 435), (352, 439), (356, 441), (363, 449), (366, 451), (367, 453), (370, 459), (371, 461), (372, 465), (582, 0)],
  [(698, 178), (705, 209), (707, 189), (718, 636), (518, 613), (535, 633), (536, 635), (537, 643), (691, 0)],
  [(701, 619), (516, 613), (520, 615), (522, 621), (523, 625), (524, 633), (525, 635), (526, 637), (527, 639), (528, 641), (584, 0)],
  [(593, 159), (596, 467), (654, 27), (692, 149), (698, 178), (720, 617), (532, 635), (533, 637), (534, 643), (639, 447), (139, 169), (143, 175), (648, 454), (340, 435), (352, 439), (356, 441), (363, 449), (366, 451), (367, 453), (370, 459), (371, 461), (372, 465), (582, 0)],
  [(593, 159), (596, 467), (654, 27), (692, 149), (698, 178), (700, 385), (701, 619), (713, 585), (716, 596), (720, 617), (721, 621), (639, 447), (139, 169), (143, 175), (469, 577), (483, 587), (494, 591), (504, 601), (648, 454), (699, 612), (340, 435), (352, 439), (356, 441), (363, 449), (366, 451), (367, 453), (370, 459), (371, 461), (372, 465), (517, 635), (519, 643), (582, 0)],
  [(145, 181), (162, 203), (708, 0)],
  [(720, 617), (723, 187), (144, 183), (147, 197), (154, 215), (719, 0)],
  [(698, 178), (705, 209), (707, 189), (720, 617), (722, 636), (723, 187), (724, 181), (518, 613), (535, 633), (536, 635), (537, 643), (708, 202), (157, 183), (180, 197), (191, 215), (691, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 649 then (if i < 609 then hintsAtPart0[i-589]?.getD [] else (if i < 629 then hintsAtPart1[i-609]?.getD [] else hintsAtPart2[i-629]?.getD [])) else (if i < 689 then (if i < 669 then hintsAtPart3[i-649]?.getD [] else hintsAtPart4[i-669]?.getD []) else (if i < 709 then hintsAtPart5[i-689]?.getD [] else hintsAtPart6[i-709]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (589+i)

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
theorem allSeedsChunk576 : (List.range' 576 13).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 589) : testSeed i = true := by
  have partition : List.range 589 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 13) := by decide +kernel
  have all : (List.range 589).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576]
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
theorem allRupChunk132 : (List.range' 132 5).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 137) : testRup i = true := by
  have partition : List.range 137 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 5) := by decide +kernel
  have all : (List.range 137).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 589 725 allSeeds
  · intro j lo hi
    have check := allRup (j-589) (by omega)
    have e : 589+(j-589) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30722_aux

theorem PEqualNP.Outside.L_lib_30722 :
    let N : List (List ℕ) := [[1, 7], [2, 14], [3, 15], [4, 10], [5, 11], [6, 12], [0, 13], [1, 2], [3, 16], [3, 4, 17], [4, 5], [5, 6], [0, 6], [0, 1], [5, 8], [9, 11], [2, 3], [5, 7]]
    ∀ M : List (List ℕ), M.length = 18 →
      (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 9 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30722_aux.verified M hM
