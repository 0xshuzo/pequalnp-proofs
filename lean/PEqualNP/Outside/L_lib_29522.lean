import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29522_aux
def base : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 15], [16, 17], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [9, 10], [0, 10, 17], [0, 10]]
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
  [73, 75],
  [73, 93],
  [75, 83],
  [75, 87],
  [75, 91],
  [75, 95],
  [75, 97],
  [75, 99],
  [75, 107],
  [83, 89],
  [83, 93],
  [83, 95],
  [83, 99],
  [83, 101],
  [83, 103],
  [83, 105],
  [87, 93],
  [91, 93],
  [93, 95],
  [93, 97]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [93, 99],
  [93, 107],
  [97, 99],
  [97, 101],
  [99, 101],
  [99, 105],
  [101, 103],
  [101, 107],
  [103, 105],
  [145, 147],
  [145, 161],
  [145, 165],
  [145, 173],
  [145, 175],
  [147, 149],
  [147, 159],
  [147, 163],
  [147, 167],
  [147, 169],
  [147, 179]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [149, 161],
  [149, 165],
  [149, 173],
  [149, 175],
  [159, 161],
  [159, 165],
  [159, 173],
  [159, 175],
  [159, 179],
  [161, 163],
  [161, 167],
  [161, 169],
  [161, 179],
  [163, 165],
  [163, 173],
  [163, 175],
  [165, 167],
  [165, 169],
  [165, 171],
  [165, 177]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [165, 179],
  [167, 173],
  [167, 175],
  [167, 179],
  [169, 173],
  [169, 175],
  [171, 175],
  [173, 179],
  [175, 179],
  [177, 179],
  [181, 185],
  [181, 189],
  [181, 197],
  [181, 199],
  [181, 205],
  [181, 209],
  [181, 211],
  [181, 215],
  [183, 185],
  [183, 189]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [185, 189],
  [185, 197],
  [185, 199],
  [185, 201],
  [185, 203],
  [185, 205],
  [185, 209],
  [185, 211],
  [185, 213],
  [185, 215],
  [189, 197],
  [189, 199],
  [189, 201],
  [189, 203],
  [189, 205],
  [189, 207],
  [189, 209],
  [189, 211],
  [189, 213],
  [189, 215]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [197, 203],
  [197, 205],
  [197, 209],
  [197, 213],
  [199, 203],
  [199, 205],
  [199, 209],
  [199, 213],
  [203, 205],
  [203, 215],
  [205, 215],
  [209, 215],
  [213, 215],
  [253, 255],
  [253, 257],
  [253, 259],
  [253, 261],
  [253, 263],
  [253, 265],
  [253, 273]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [253, 275],
  [253, 277],
  [253, 279],
  [253, 281],
  [253, 283],
  [253, 285],
  [253, 287],
  [255, 257],
  [255, 261],
  [255, 265],
  [257, 259],
  [257, 263],
  [257, 273],
  [257, 275],
  [257, 277],
  [257, 279],
  [257, 281],
  [257, 283],
  [257, 285],
  [257, 287]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [259, 261],
  [259, 265],
  [261, 263],
  [261, 273],
  [261, 275],
  [261, 277],
  [261, 279],
  [261, 281],
  [261, 283],
  [261, 285],
  [261, 287],
  [263, 265],
  [265, 273],
  [265, 275],
  [265, 277],
  [265, 279],
  [265, 281],
  [265, 283],
  [265, 285],
  [265, 287]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [273, 277],
  [273, 287],
  [275, 277],
  [275, 287],
  [277, 283],
  [277, 285],
  [277, 287],
  [283, 287],
  [285, 287],
  [439, 441],
  [439, 445],
  [439, 449],
  [439, 453],
  [439, 463],
  [441, 443],
  [441, 445],
  [441, 449],
  [441, 453],
  [441, 455],
  [441, 459]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [441, 461],
  [441, 463],
  [441, 465],
  [441, 467],
  [443, 445],
  [443, 449],
  [443, 453],
  [443, 463],
  [445, 455],
  [445, 459],
  [445, 461],
  [445, 465],
  [449, 455],
  [449, 459],
  [449, 461],
  [449, 465],
  [453, 455],
  [453, 459],
  [453, 461],
  [455, 461]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [455, 463],
  [459, 461],
  [459, 463],
  [461, 463],
  [463, 465],
  [505, 513],
  [505, 515],
  [505, 529],
  [505, 531],
  [513, 515],
  [513, 519],
  [513, 523],
  [513, 527],
  [515, 519],
  [515, 523],
  [515, 527],
  [515, 529],
  [515, 531],
  [515, 537],
  [515, 539]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [519, 529],
  [519, 531],
  [523, 529],
  [523, 531],
  [527, 529],
  [527, 531],
  [529, 537],
  [531, 537],
  [537, 539],
  [615, 617],
  [615, 621],
  [615, 625],
  [615, 629],
  [615, 635],
  [615, 643],
  [617, 619],
  [617, 623],
  [617, 625],
  [617, 627],
  [617, 635]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [617, 637],
  [617, 639],
  [617, 641],
  [617, 643],
  [619, 621],
  [619, 625],
  [619, 629],
  [619, 643],
  [621, 623],
  [621, 625],
  [621, 627],
  [621, 635],
  [621, 637],
  [621, 639],
  [621, 641],
  [621, 643],
  [623, 625],
  [623, 629],
  [623, 643],
  [625, 635]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [625, 637],
  [625, 639],
  [625, 641],
  [625, 645],
  [627, 629],
  [629, 635],
  [629, 637],
  [629, 639],
  [629, 641],
  [635, 637],
  [635, 641],
  [635, 643],
  [635, 645],
  [637, 643],
  [639, 643],
  [641, 643],
  [643, 645],
  [440, 444, 448, 452, 454, 460, 462],
  [616, 620, 624, 628, 634, 636, 640, 642],
  [252, 256, 260, 264, 274, 276, 282, 284]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [74, 92, 94, 100, 102, 104, 144, 148, 158, 160, 162, 168, 170, 178],
  [74, 92, 100, 104, 144, 148, 158, 160, 162, 166, 168, 170, 174, 178],
  [74, 92, 98, 100, 102, 144, 148, 158, 160, 162, 166, 168, 176, 178],
  [72, 82, 86, 90, 94, 96, 98, 106, 444, 448, 452, 460, 462, 464],
  [256, 260, 264, 280, 284, 286, 614, 618, 622, 626, 634, 636, 638, 642],
  [616, 620, 624, 628, 634, 636, 642],
  [184, 188, 204, 252, 254, 258, 262, 272, 274, 278, 280, 282, 284, 286],
  [180, 184, 188, 196, 198, 202, 214],
  [252, 256, 260, 264, 272, 274, 282, 284, 286],
  [616, 620, 624, 628, 636, 642, 644],
  [74, 92, 96, 98, 102, 106, 144, 148, 158, 160, 162, 166, 172, 176],
  [144, 158, 160, 162, 168, 174, 178, 438, 440, 452, 454, 458, 460, 464],
  [82, 98, 180, 182, 184, 196, 198, 200, 202, 204, 208, 210, 212, 214],
  [180, 196, 198, 200, 204, 210, 212, 214, 438, 440, 442, 454, 458, 460],
  [180, 184, 188, 196, 198, 204, 214],
  [440, 444, 448, 452, 460, 462],
  [440, 444, 448, 452, 454, 458, 462],
  [180, 184, 188, 202, 212, 254, 258, 262, 272, 276, 278, 280, 282, 286],
  [180, 188, 196, 198, 204, 210, 212, 438, 442, 452, 454, 458, 460, 466],
  [74, 88, 92, 94, 98, 100, 102, 104, 144, 148, 158, 162, 168, 178]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [252, 256, 260, 264, 276, 286],
  [196, 198, 210, 214, 614, 616, 618, 620, 622, 634, 636, 638, 640, 644],
  [616, 620, 624, 628, 634, 642],
  [504, 514, 518, 522, 526, 530, 538],
  [504, 514, 518, 522, 526, 536],
  [180, 182, 196, 198, 200, 202, 208, 210, 212, 214, 512, 514, 528, 530],
  [146, 158, 160, 164, 166, 172, 174, 176, 504, 512, 522, 528, 530, 538],
  [74, 82, 96, 100, 180, 184, 196, 198, 200, 202, 206, 210, 212, 214],
  [146, 160, 164, 172, 174, 504, 512, 518, 522, 526, 528, 530, 536, 538],
  [286, 252, 264, 272, 274, 256, 260],
  [252, 256, 264, 274, 260, 272],
  [161, 168, 94, 100, 74, 102, 104, 98, 88, 92],
  [179, 160, 504, 518, 522, 526, 530, 536, 538],
  [175, 160, 92, 74, 104, 102, 100, 94, 178, 168, 170],
  [100, 92, 176, 74, 166, 160, 148, 144, 158, 168, 162, 178, 170, 174],
  [92, 74, 160, 148, 158, 144, 162, 166, 172, 176, 168, 178, 170, 174],
  [463, 458, 160, 168, 174, 162, 178, 144, 452, 438, 454, 460, 158],
  [464, 458, 90, 94, 96, 98, 82, 72, 106, 452, 460, 158, 160, 168, 174, 162, 178, 144, 438, 454, 86],
  [458, 454, 452, 460, 90, 94, 96, 98, 82, 72, 106, 158, 160, 168, 174, 162, 178, 144, 438, 86],
  [454, 438, 460, 90, 94, 96, 98, 82, 72, 106, 158, 160, 168, 174, 162, 178, 144, 452, 86]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [455],
  [617, 618, 280, 260, 256, 614, 286, 284, 264, 634, 636, 642],
  [618, 634, 280, 260, 256, 614, 286, 284, 264, 636, 642, 624, 628, 640],
  [634, 624, 628, 636, 640, 642, 280, 260, 256, 614, 286, 284, 264],
  [624, 642, 636, 628, 640, 280, 260, 256, 614, 286, 284, 264],
  [625, 614, 214, 210, 196, 198, 636, 640],
  [642, 618, 280, 260, 256, 614, 286, 284, 264, 634, 636, 624, 640],
  [618, 620, 214, 614, 196, 198, 616, 210, 634, 636, 640, 280, 260, 256, 286, 284, 264],
  [619, 634, 636, 640, 624, 280, 260, 256, 614, 286, 284, 264],
  [634, 616, 614, 196, 198, 214, 210, 636, 640, 280, 260, 256, 286, 284, 264],
  [635, 624, 636, 640, 280, 260, 256, 614, 286, 284, 264],
  [614, 636, 260, 256, 286, 284, 264, 280, 640, 196, 198, 214, 210],
  [636, 640, 256, 286, 284, 264, 280, 260, 196, 198, 214, 210],
  [637],
  [188, 184, 196, 198, 180, 214],
  [523, 530, 198, 196, 202, 208, 210, 212, 214, 182, 200, 180],
  [449, 440, 198, 204, 210, 212, 214, 200, 196, 180, 460],
  [440, 452, 198, 204, 210, 212, 214, 200, 196, 460, 462, 180],
  [99, 184, 196, 198, 180, 210, 214],
  [529]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [504, 518, 526, 514, 522, 530],
  [209],
  [189, 512, 196, 180, 214, 198, 514, 530],
  [512, 514, 196, 180, 214, 198, 530],
  [514, 530, 196, 180, 214, 198],
  [167, 536, 504, 538, 530, 518, 522, 526, 512],
  [441, 188, 198, 180, 210, 196, 204, 212],
  [438, 460, 198, 204, 210, 212, 214, 200, 196, 440, 180, 144, 96, 82, 98, 94, 90, 106, 158, 160, 168, 174, 162, 178, 72, 86],
  [460, 204, 90, 94, 96, 98, 82, 72, 106, 198, 86, 210, 212, 214, 200, 196, 440, 180, 144, 158, 160, 168, 174, 162, 178],
  [188, 90, 94, 96, 98, 82, 72, 106, 198, 86, 214, 196, 180, 144, 158, 160, 168, 174, 162, 178],
  [93, 98, 180, 196, 198, 214, 144, 158, 160, 168, 174, 162, 178],
  [98, 144, 196, 198, 214, 180, 158, 160, 168, 174, 162, 178, 148, 166, 172, 176, 170],
  [174, 160, 172, 196, 198, 214, 180, 146, 530],
  [83, 148, 162, 144, 168, 158, 178],
  [461],
  [452, 214, 180, 188, 196, 198],
  [214, 188, 180, 196, 198],
  [257, 188, 204, 184],
  [277],
  [261, 274, 204, 252, 188, 272, 184]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [274, 252, 204, 188, 272, 184],
  [275, 180, 188, 184, 212, 202],
  [272, 180, 188, 184, 212, 202, 204],
  [180, 196, 184, 204, 188, 198],
  [273],
  [205],
  [185],
  [199],
  [180, 188],
  [641],
  [253, 210, 196, 214],
  [188],
  [531],
  [168, 144, 162, 158, 178],
  [169],
  [147],
  [173],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])))) else (if i < 280 then (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []))) else (if i < 320 then (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD []) else (if i < 340 then rowsAtPart16[i-320]?.getD [] else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 2, 0, 1),
  (1, 2, 0, 10),
  (1, 2, 1, 5),
  (1, 2, 1, 7),
  (1, 2, 1, 9),
  (1, 2, 1, 11),
  (1, 2, 1, 12),
  (1, 2, 1, 13),
  (1, 2, 1, 17),
  (1, 2, 5, 8),
  (1, 2, 5, 10),
  (1, 2, 5, 11),
  (1, 2, 5, 13),
  (1, 2, 5, 14),
  (1, 2, 5, 15),
  (1, 2, 5, 16),
  (1, 2, 7, 10),
  (1, 2, 9, 10),
  (1, 2, 10, 11),
  (1, 2, 10, 12)
]

def keysAtPart1 : Array (Key) := #[
  (1, 2, 10, 13),
  (1, 2, 10, 17),
  (1, 2, 12, 13),
  (1, 2, 12, 14),
  (1, 2, 13, 14),
  (1, 2, 13, 16),
  (1, 2, 14, 15),
  (1, 2, 14, 17),
  (1, 2, 15, 16),
  (1, 4, 0, 1),
  (1, 4, 0, 8),
  (1, 4, 0, 10),
  (1, 4, 0, 14),
  (1, 4, 0, 15),
  (1, 4, 1, 2),
  (1, 4, 1, 7),
  (1, 4, 1, 9),
  (1, 4, 1, 11),
  (1, 4, 1, 12),
  (1, 4, 1, 17)
]

def keysAtPart2 : Array (Key) := #[
  (1, 4, 2, 8),
  (1, 4, 2, 10),
  (1, 4, 2, 14),
  (1, 4, 2, 15),
  (1, 4, 7, 8),
  (1, 4, 7, 10),
  (1, 4, 7, 14),
  (1, 4, 7, 15),
  (1, 4, 7, 17),
  (1, 4, 8, 9),
  (1, 4, 8, 11),
  (1, 4, 8, 12),
  (1, 4, 8, 17),
  (1, 4, 9, 10),
  (1, 4, 9, 14),
  (1, 4, 9, 15),
  (1, 4, 10, 11),
  (1, 4, 10, 12),
  (1, 4, 10, 13),
  (1, 4, 10, 16)
]

def keysAtPart3 : Array (Key) := #[
  (1, 4, 10, 17),
  (1, 4, 11, 14),
  (1, 4, 11, 15),
  (1, 4, 11, 17),
  (1, 4, 12, 14),
  (1, 4, 12, 15),
  (1, 4, 13, 15),
  (1, 4, 14, 17),
  (1, 4, 15, 17),
  (1, 4, 16, 17),
  (1, 5, 0, 2),
  (1, 5, 0, 4),
  (1, 5, 0, 8),
  (1, 5, 0, 9),
  (1, 5, 0, 12),
  (1, 5, 0, 14),
  (1, 5, 0, 15),
  (1, 5, 0, 17),
  (1, 5, 1, 2),
  (1, 5, 1, 4)
]

def keysAtPart4 : Array (Key) := #[
  (1, 5, 2, 4),
  (1, 5, 2, 8),
  (1, 5, 2, 9),
  (1, 5, 2, 10),
  (1, 5, 2, 11),
  (1, 5, 2, 12),
  (1, 5, 2, 14),
  (1, 5, 2, 15),
  (1, 5, 2, 16),
  (1, 5, 2, 17),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 4, 11),
  (1, 5, 4, 12),
  (1, 5, 4, 13),
  (1, 5, 4, 14),
  (1, 5, 4, 15),
  (1, 5, 4, 16),
  (1, 5, 4, 17)
]

def keysAtPart5 : Array (Key) := #[
  (1, 5, 8, 11),
  (1, 5, 8, 12),
  (1, 5, 8, 14),
  (1, 5, 8, 16),
  (1, 5, 9, 11),
  (1, 5, 9, 12),
  (1, 5, 9, 14),
  (1, 5, 9, 16),
  (1, 5, 11, 12),
  (1, 5, 11, 17),
  (1, 5, 12, 17),
  (1, 5, 14, 17),
  (1, 5, 16, 17),
  (1, 7, 0, 1),
  (1, 7, 0, 2),
  (1, 7, 0, 3),
  (1, 7, 0, 4),
  (1, 7, 0, 5),
  (1, 7, 0, 6),
  (1, 7, 0, 10)
]

def keysAtPart6 : Array (Key) := #[
  (1, 7, 0, 11),
  (1, 7, 0, 12),
  (1, 7, 0, 13),
  (1, 7, 0, 14),
  (1, 7, 0, 15),
  (1, 7, 0, 16),
  (1, 7, 0, 17),
  (1, 7, 1, 2),
  (1, 7, 1, 4),
  (1, 7, 1, 6),
  (1, 7, 2, 3),
  (1, 7, 2, 5),
  (1, 7, 2, 10),
  (1, 7, 2, 11),
  (1, 7, 2, 12),
  (1, 7, 2, 13),
  (1, 7, 2, 14),
  (1, 7, 2, 15),
  (1, 7, 2, 16),
  (1, 7, 2, 17)
]

def keysAtPart7 : Array (Key) := #[
  (1, 7, 3, 4),
  (1, 7, 3, 6),
  (1, 7, 4, 5),
  (1, 7, 4, 10),
  (1, 7, 4, 11),
  (1, 7, 4, 12),
  (1, 7, 4, 13),
  (1, 7, 4, 14),
  (1, 7, 4, 15),
  (1, 7, 4, 16),
  (1, 7, 4, 17),
  (1, 7, 5, 6),
  (1, 7, 6, 10),
  (1, 7, 6, 11),
  (1, 7, 6, 12),
  (1, 7, 6, 13),
  (1, 7, 6, 14),
  (1, 7, 6, 15),
  (1, 7, 6, 16),
  (1, 7, 6, 17)
]

def keysAtPart8 : Array (Key) := #[
  (1, 7, 10, 12),
  (1, 7, 10, 17),
  (1, 7, 11, 12),
  (1, 7, 11, 17),
  (1, 7, 12, 15),
  (1, 7, 12, 16),
  (1, 7, 12, 17),
  (1, 7, 15, 17),
  (1, 7, 16, 17),
  (1, 12, 3, 4),
  (1, 12, 3, 6),
  (1, 12, 3, 8),
  (1, 12, 3, 10),
  (1, 12, 3, 15),
  (1, 12, 4, 5),
  (1, 12, 4, 6),
  (1, 12, 4, 8),
  (1, 12, 4, 10),
  (1, 12, 4, 11),
  (1, 12, 4, 13)
]

def keysAtPart9 : Array (Key) := #[
  (1, 12, 4, 14),
  (1, 12, 4, 15),
  (1, 12, 4, 16),
  (1, 12, 4, 17),
  (1, 12, 5, 6),
  (1, 12, 5, 8),
  (1, 12, 5, 10),
  (1, 12, 5, 15),
  (1, 12, 6, 11),
  (1, 12, 6, 13),
  (1, 12, 6, 14),
  (1, 12, 6, 16),
  (1, 12, 8, 11),
  (1, 12, 8, 13),
  (1, 12, 8, 14),
  (1, 12, 8, 16),
  (1, 12, 10, 11),
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 11, 14)
]

def keysAtPart10 : Array (Key) := #[
  (1, 12, 11, 15),
  (1, 12, 13, 14),
  (1, 12, 13, 15),
  (1, 12, 14, 15),
  (1, 12, 15, 16),
  (1, 14, 0, 4),
  (1, 14, 0, 5),
  (1, 14, 0, 12),
  (1, 14, 0, 13),
  (1, 14, 4, 5),
  (1, 14, 4, 7),
  (1, 14, 4, 9),
  (1, 14, 4, 11),
  (1, 14, 5, 7),
  (1, 14, 5, 9),
  (1, 14, 5, 11),
  (1, 14, 5, 12),
  (1, 14, 5, 13),
  (1, 14, 5, 16),
  (1, 14, 5, 17)
]

def keysAtPart11 : Array (Key) := #[
  (1, 14, 7, 12),
  (1, 14, 7, 13),
  (1, 14, 9, 12),
  (1, 14, 9, 13),
  (1, 14, 11, 12),
  (1, 14, 11, 13),
  (1, 14, 12, 16),
  (1, 14, 13, 16),
  (1, 14, 16, 17),
  (1, 17, 1, 2),
  (1, 17, 1, 4),
  (1, 17, 1, 6),
  (1, 17, 1, 8),
  (1, 17, 1, 11),
  (1, 17, 1, 15),
  (1, 17, 2, 3),
  (1, 17, 2, 5),
  (1, 17, 2, 6),
  (1, 17, 2, 7),
  (1, 17, 2, 11)
]

def keysAtPart12 : Array (Key) := #[
  (1, 17, 2, 12),
  (1, 17, 2, 13),
  (1, 17, 2, 14),
  (1, 17, 2, 15),
  (1, 17, 3, 4),
  (1, 17, 3, 6),
  (1, 17, 3, 8),
  (1, 17, 3, 15),
  (1, 17, 4, 5),
  (1, 17, 4, 6),
  (1, 17, 4, 7),
  (1, 17, 4, 11),
  (1, 17, 4, 12),
  (1, 17, 4, 13),
  (1, 17, 4, 14),
  (1, 17, 4, 15),
  (1, 17, 5, 6),
  (1, 17, 5, 8),
  (1, 17, 5, 15),
  (1, 17, 6, 11)
]

def keysAtPart13 : Array (Key) := #[
  (1, 17, 6, 12),
  (1, 17, 6, 13),
  (1, 17, 6, 14),
  (1, 17, 6, 16),
  (1, 17, 7, 8),
  (1, 17, 8, 11),
  (1, 17, 8, 12),
  (1, 17, 8, 13),
  (1, 17, 8, 14),
  (1, 17, 11, 12),
  (1, 17, 11, 14),
  (1, 17, 11, 15),
  (1, 17, 11, 16),
  (1, 17, 12, 15),
  (1, 17, 13, 15),
  (1, 17, 14, 15),
  (1, 17, 15, 16),
  (2, 209577, 0, 0),
  (2, 205482, 0, 0),
  (2, 156842, 0, 0)
]

def keysAtPart14 : Array (Key) := #[
  (2, 117786, 0, 0),
  (2, 82970, 0, 0),
  (2, 58394, 0, 0),
  (2, 146105, 0, 0),
  (2, 48299, 0, 0),
  (2, 221866, 0, 0),
  (2, 257835, 0, 0),
  (2, 128042, 0, 0),
  (2, 28842, 0, 0),
  (2, 158378, 0, 0),
  (2, 177178, 0, 0),
  (2, 93214, 0, 0),
  (2, 8248, 0, 0),
  (2, 26686, 0, 0),
  (2, 125994, 0, 0),
  (2, 211625, 0, 0),
  (2, 217769, 0, 0),
  (2, 194346, 0, 0),
  (2, 158766, 0, 0),
  (2, 126234, 0, 0)
]

def keysAtPart15 : Array (Key) := #[
  (2, 126122, 0, 0),
  (2, 97343, 0, 0),
  (2, 225962, 0, 0),
  (2, 141997, 0, 0),
  (2, 68269, 0, 0),
  (2, 12348, 0, 0),
  (2, 143901, 0, 0),
  (2, 20538, 0, 0),
  (2, 211613, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0)))) else (if i < 240 then (if i < 200 then (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0)) else (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0))) else (if i < 280 then (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0)) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(300, 276), (164, 283), (165, 285), (288, 0)],
  [(309, 286), (166, 277), (167, 283), (168, 285), (279, 0)],
  [(30, 145), (40, 149), (44, 159), (49, 163), (52, 179), (299, 0)],
  [(39, 147), (48, 159), (60, 165), (63, 167), (67, 173), (68, 175), (69, 177), (304, 514), (209, 513), (216, 529), (306, 0)],
  [(33, 145), (43, 149), (47, 159), (55, 163), (280, 0)],
  [(281, 104), (25, 99), (28, 103), (282, 0)],
  [(314, 100), (23, 97), (24, 99), (26, 103), (27, 107), (290, 0)],
  [(181, 441), (204, 465), (291, 0)],
  [(291, 440), (316, 463), (175, 445), (176, 449), (283, 0)],
  [(316, 463), (317, 464), (182, 441), (191, 445), (195, 449), (277, 0)],
  [(318, 458), (179, 441), (189, 445), (193, 449), (202, 463), (277, 0)],
  [(178, 441), (188, 445), (192, 449), (196, 453), (199, 461), (200, 463), (295, 0)],
  [(236, 623), (238, 627), (241, 639), (284, 0)],
  [(321, 617), (278, 620), (248, 623), (250, 627), (253, 639), (284, 0)],
  [(322, 618), (235, 617), (244, 621), (278, 0)],
  [(323, 634), (239, 617), (251, 621), (272, 645), (289, 0)],
  [(237, 617), (245, 619), (249, 621), (256, 623), (259, 635), (261, 639), (263, 645), (301, 0)],
  [(322, 628), (257, 623), (264, 627), (267, 639), (284, 0)],
  [(325, 625), (326, 642), (258, 623), (274, 639), (276, 645), (301, 0)],
  [(235, 617), (244, 621), (246, 629), (247, 643), (278, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(325, 625), (328, 619), (326, 642), (327, 620), (255, 0)],
  [(265, 629), (271, 643), (324, 0)],
  [(325, 625), (330, 635), (328, 619), (329, 616), (326, 642), (243, 0)],
  [(331, 614), (229, 617), (230, 621), (231, 625), (232, 629), (233, 635), (234, 643), (278, 0)],
  [(240, 617), (252, 621), (260, 625), (266, 629), (269, 635), (273, 643), (302, 0)],
  [(287, 202), (294, 204), (108, 0)],
  [(211, 513), (214, 515), (222, 529), (305, 0)],
  [(320, 455), (171, 439), (185, 443), (193, 459), (293, 0)],
  [(320, 455), (336, 449), (277, 444), (170, 439), (184, 443), (189, 459), (293, 0)],
  [(7, 75), (12, 83), (22, 97), (24, 101), (334, 188), (92, 201), (93, 203), (95, 207), (98, 213), (307, 0)],
  [(207, 505), (216, 515), (220, 519), (222, 523), (224, 527), (226, 537), (304, 0)],
  [(304, 536), (303, 538), (228, 0)],
  [(75, 181), (86, 185), (96, 189), (102, 197), (106, 199), (111, 215), (334, 0)],
  [(339, 529), (341, 209), (79, 183), (92, 201), (93, 203), (97, 211), (98, 213), (305, 0)],
  [(339, 529), (341, 209), (342, 189), (334, 184), (78, 183), (83, 201), (84, 203), (87, 211), (88, 213), (305, 0)],
  [(343, 512), (205, 505), (210, 519), (211, 523), (212, 527), (340, 0)],
  [(339, 529), (37, 147), (50, 161), (56, 165), (61, 173), (62, 175), (308, 0)],
  [(320, 455), (169, 439), (174, 443), (177, 453), (179, 459), (180, 461), (183, 467), (298, 0)],
  [(320, 455), (319, 452), (186, 443), (197, 459), (293, 0)],
  [(320, 455), (336, 449), (347, 438), (170, 445), (172, 453), (173, 463), (277, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(320, 455), (334, 184), (83, 201), (85, 205), (87, 211), (88, 213), (346, 441), (348, 460), (190, 445), (194, 449), (198, 453), (201, 459), (203, 463), (296, 0)],
  [(341, 209), (1, 73), (10, 83), (16, 87), (17, 91), (18, 95), (19, 97), (21, 107), (349, 188), (79, 183), (80, 185), (92, 201), (93, 203), (94, 205), (97, 211), (98, 213), (292, 0)],
  [(341, 209), (350, 93), (315, 74), (0, 73), (2, 83), (3, 87), (4, 91), (5, 95), (6, 97), (8, 107), (349, 188), (79, 183), (80, 185), (92, 201), (93, 203), (94, 205), (97, 211), (98, 213), (292, 0)],
  [(339, 529), (344, 514), (206, 505), (209, 513), (213, 519), (214, 523), (215, 527), (218, 537), (219, 539), (308, 164), (312, 179), (345, 167), (31, 145), (41, 149), (45, 159), (53, 163), (57, 169), (58, 171), (59, 177), (351, 98), (7, 75), (20, 93), (315, 0)],
  [(2, 75), (9, 89), (10, 93), (11, 95), (12, 99), (13, 101), (14, 103), (15, 105), (299, 0)],
  [(320, 455), (180, 441), (190, 445), (194, 449), (198, 453), (201, 459), (203, 463), (296, 0)],
  [(320, 455), (354, 461), (334, 184), (83, 201), (85, 205), (87, 211), (88, 213), (346, 441), (337, 462), (173, 439), (187, 443), (202, 459), (293, 0)],
  [(320, 455), (354, 461), (334, 184), (355, 452), (83, 201), (85, 205), (87, 211), (88, 213), (172, 439), (177, 441), (186, 443), (197, 459), (293, 0)],
  [(114, 253), (127, 255), (130, 259), (131, 263), (132, 273), (133, 275), (135, 279), (136, 281), (137, 283), (138, 285), (139, 287), (286, 0)],
  [(121, 253), (134, 257), (145, 261), (154, 265), (160, 273), (162, 275), (310, 0)],
  [(128, 255), (140, 259), (142, 263), (146, 279), (147, 281), (148, 283), (149, 285), (150, 287), (286, 0)],
  [(357, 257), (359, 261), (310, 264), (129, 255), (141, 259), (151, 263), (155, 279), (156, 281), (157, 283), (158, 285), (159, 287), (286, 0)],
  [(358, 277), (120, 253), (133, 257), (144, 261), (153, 265), (163, 287), (300, 0)],
  [(358, 277), (361, 275), (360, 252), (113, 255), (115, 259), (117, 263), (122, 279), (123, 281), (124, 283), (126, 287), (297, 0)],
  [(358, 277), (357, 257), (294, 214), (109, 203), (112, 213), (362, 272), (119, 253), (143, 261), (152, 265), (161, 287), (300, 0)],
  [(358, 277), (119, 253), (132, 257), (143, 261), (152, 265), (161, 287), (300, 0)],
  [(74, 181), (85, 185), (94, 189), (101, 197), (105, 199), (110, 215), (334, 0)],
  [(70, 181), (80, 189), (81, 197), (82, 199), (89, 215), (356, 0)],
  [(364, 273), (365, 205), (366, 185), (73, 181), (91, 189), (104, 203), (107, 213), (362, 0)],
  [(364, 273), (365, 205), (366, 185), (367, 199), (363, 196), (100, 203), (103, 213), (362, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(333, 637), (242, 617), (254, 621), (262, 625), (268, 629), (270, 635), (275, 643), (285, 0)],
  [(333, 637), (367, 199), (369, 641), (114, 257), (116, 261), (118, 265), (123, 281), (125, 285), (126, 287), (332, 0)],
  [(358, 277), (364, 273), (365, 205), (366, 185), (368, 180), (357, 257), (72, 197), (76, 211), (77, 215), (370, 253), (360, 274), (144, 261), (153, 265), (163, 287), (300, 0)],
  [(208, 505), (217, 515), (221, 519), (223, 523), (225, 527), (227, 537), (304, 0)],
  [(339, 529), (341, 209), (365, 205), (366, 185), (367, 199), (371, 188), (372, 531), (71, 181), (79, 183), (90, 197), (92, 201), (93, 203), (97, 211), (98, 213), (99, 215), (335, 523), (338, 99), (344, 514), (292, 82), (206, 505), (209, 513), (213, 519), (215, 527), (218, 537), (219, 539), (2, 75), (9, 89), (10, 93), (11, 95), (13, 101), (14, 103), (15, 105), (353, 148), (311, 161), (34, 147), (41, 165), (42, 173), (43, 175), (308, 0)],
  [(367, 199), (371, 188), (372, 531), (38, 147), (51, 161), (64, 173), (65, 175), (71, 181), (90, 197), (99, 215), (352, 0)],
  [(374, 169), (29, 145), (35, 159), (36, 163), (39, 179), (373, 0)],
  [(374, 169), (32, 145), (46, 159), (54, 163), (67, 179), (373, 0)],
  [(341, 209), (365, 205), (366, 185), (367, 199), (371, 188), (372, 531), (374, 169), (375, 147), (376, 173), (71, 181), (79, 183), (90, 197), (92, 201), (93, 203), (97, 211), (98, 213), (99, 215), (335, 523), (338, 99), (344, 514), (292, 82), (206, 505), (213, 519), (215, 527), (218, 537), (219, 539), (2, 75), (9, 89), (10, 93), (11, 95), (13, 101), (14, 103), (15, 105), (311, 161), (312, 179), (352, 174), (66, 171), (313, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 349 then (if i < 329 then hintsAtPart0[i-309]?.getD [] else hintsAtPart1[i-329]?.getD []) else (if i < 369 then hintsAtPart2[i-349]?.getD [] else hintsAtPart3[i-369]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (309+i)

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
theorem allSeedsChunk304 : (List.range' 304 5).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 309) : testSeed i = true := by
  have partition : List.range 309 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 5) := by decide +kernel
  have all : (List.range 309).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304]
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
theorem allRupChunk60 : (List.range' 60 9).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 69) : testRup i = true := by
  have partition : List.range 69 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 9) := by decide +kernel
  have all : (List.range 69).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 309 377 allSeeds
  · intro j lo hi
    have check := allRup (j-309) (by omega)
    have e : 309+(j-309) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29522_aux

theorem PEqualNP.Outside.L_lib_29522 :
    let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 15], [16, 17], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [9, 10], [0, 10, 17], [0, 10]]
    ∀ M : List (List ℕ), M.length = 18 →
      (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 6 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29522_aux.verified M hM
