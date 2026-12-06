import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29967_aux
def base : List (List ℕ) := [[1, 7], [4, 10], [3, 5], [5, 11], [2, 3], [0, 6], [0, 13], [1, 8], [4, 9], [1, 4], [2, 4], [5, 12], [5, 6], [0, 1]]
def n : ℕ := 14
def s : ℕ := 4
def t : ℕ := 12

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
  [5, 19],
  [5, 23],
  [5, 27],
  [7, 13],
  [7, 21],
  [9, 13],
  [9, 21],
  [9, 23],
  [9, 25],
  [9, 27],
  [11, 13],
  [11, 23],
  [13, 17],
  [13, 19],
  [13, 21],
  [17, 21]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [17, 25],
  [17, 27],
  [19, 21],
  [19, 25],
  [19, 27],
  [21, 23],
  [21, 27],
  [23, 25],
  [29, 35],
  [29, 45],
  [29, 51],
  [29, 55],
  [33, 35],
  [33, 43],
  [33, 45],
  [33, 47],
  [33, 51],
  [33, 55],
  [35, 43],
  [35, 45]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [35, 47],
  [35, 55],
  [39, 51],
  [39, 55],
  [41, 45],
  [43, 51],
  [43, 55],
  [45, 51],
  [45, 55],
  [47, 51],
  [47, 55],
  [57, 59],
  [57, 65],
  [57, 69],
  [57, 71],
  [57, 73],
  [57, 75],
  [57, 79],
  [57, 81],
  [57, 83]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [59, 65],
  [59, 71],
  [59, 73],
  [65, 69],
  [65, 71],
  [65, 73],
  [65, 75],
  [65, 77],
  [65, 79],
  [65, 81],
  [65, 83],
  [69, 71],
  [69, 73],
  [71, 73],
  [71, 75],
  [71, 79],
  [71, 81],
  [71, 83],
  [73, 75],
  [73, 77]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [73, 79],
  [73, 81],
  [73, 83],
  [143, 147],
  [143, 149],
  [143, 155],
  [143, 157],
  [143, 159],
  [143, 163],
  [143, 165],
  [145, 147],
  [145, 149],
  [145, 155],
  [145, 157],
  [145, 159],
  [145, 163],
  [145, 165],
  [145, 167],
  [147, 149],
  [147, 155]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [147, 157],
  [147, 159],
  [147, 161],
  [147, 167],
  [149, 161],
  [149, 163],
  [149, 165],
  [149, 167],
  [155, 157],
  [155, 159],
  [155, 161],
  [155, 163],
  [155, 165],
  [155, 167],
  [157, 161],
  [157, 163],
  [157, 165],
  [157, 167],
  [159, 161],
  [159, 163]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [159, 165],
  [159, 167],
  [161, 163],
  [161, 165],
  [163, 167],
  [165, 167],
  [201, 203],
  [201, 205],
  [201, 209],
  [201, 215],
  [201, 219],
  [201, 223],
  [203, 217],
  [205, 209],
  [205, 215],
  [205, 217],
  [205, 221],
  [205, 223],
  [209, 215],
  [209, 217]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [215, 217],
  [215, 223],
  [217, 219],
  [217, 223],
  [253, 257],
  [253, 265],
  [253, 269],
  [253, 273],
  [253, 279],
  [257, 259],
  [257, 263],
  [257, 265],
  [257, 273],
  [257, 275],
  [257, 279],
  [259, 263],
  [259, 265],
  [259, 269],
  [259, 273],
  [259, 279]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [263, 265],
  [263, 269],
  [263, 273],
  [263, 275],
  [263, 279],
  [265, 269],
  [265, 273],
  [265, 275],
  [269, 273],
  [269, 275],
  [269, 279],
  [273, 275],
  [273, 279],
  [275, 279],
  [281, 287],
  [281, 293],
  [281, 297],
  [281, 299],
  [281, 303],
  [281, 307]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [283, 297],
  [287, 291],
  [287, 295],
  [287, 297],
  [287, 299],
  [291, 293],
  [291, 295],
  [291, 297],
  [291, 299],
  [291, 303],
  [291, 307],
  [293, 295],
  [293, 297],
  [295, 299],
  [295, 303],
  [295, 307],
  [297, 299],
  [297, 303],
  [297, 307],
  [299, 303]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [309, 311],
  [309, 313],
  [309, 321],
  [309, 329],
  [309, 335],
  [311, 313],
  [311, 321],
  [311, 323],
  [311, 325],
  [311, 327],
  [311, 329],
  [311, 335],
  [313, 321],
  [313, 323],
  [313, 325],
  [313, 327],
  [313, 329],
  [313, 335],
  [321, 323],
  [321, 325]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [321, 327],
  [321, 329],
  [321, 335],
  [323, 329],
  [323, 335],
  [325, 329],
  [325, 335],
  [327, 329],
  [327, 335],
  [329, 335],
  [369, 373],
  [369, 375],
  [369, 379],
  [369, 381],
  [369, 383],
  [369, 385],
  [369, 389],
  [371, 385],
  [373, 375],
  [373, 385]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [373, 389],
  [375, 379],
  [375, 381],
  [375, 383],
  [375, 385],
  [377, 385],
  [379, 385],
  [379, 389],
  [381, 385],
  [381, 389],
  [383, 385],
  [383, 389],
  [385, 389],
  [310, 312, 320, 328, 334],
  [64, 72, 74, 142, 144, 154, 160, 162, 164, 166],
  [56, 64, 70, 72],
  [32, 34, 50, 308, 310, 320, 322, 324, 326, 334],
  [28, 32, 34, 38, 42, 44, 46],
  [56, 58, 68, 70, 74, 76, 78, 80, 82, 296],
  [28, 32, 42, 44, 46, 58, 68, 78, 80, 82]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [4, 12, 20, 22, 24, 26, 56, 64, 72, 74],
  [4, 12, 20, 24, 26, 56, 64, 72, 74, 78],
  [4, 8, 16, 18, 20, 56, 68, 78, 80, 82],
  [146, 154, 156, 158, 162, 164, 256, 262, 272, 278],
  [256, 258, 272, 274, 308, 320, 322, 324, 326, 334],
  [78, 80, 142, 144, 148, 154, 156, 158, 160, 166],
  [280, 290, 294, 296, 298],
  [146, 148, 154, 156, 158, 162, 310, 312, 328, 334],
  [146, 148, 154, 156, 158, 162, 166, 310, 312, 328],
  [56, 58, 68, 76, 78, 80, 82, 294, 296, 298],
  [68, 78, 80, 82, 368, 372, 378, 380, 382, 384],
  [258, 272, 274, 278, 308, 312, 320, 322, 324, 326],
  [4, 6, 8, 10, 16, 18, 20, 26, 162, 164],
  [56, 68, 70, 78, 80, 82, 200, 204, 214, 216],
  [56, 64, 70, 78, 200, 208, 214, 216, 220, 222],
  [258, 274, 278, 308, 312, 320, 322, 324, 326, 328],
  [34, 42, 44, 46, 50, 308, 310, 312, 320, 334],
  [286, 302, 308, 310, 320, 322, 324, 326, 328, 334],
  [56, 58, 68, 70, 72, 74, 76, 78, 80, 82],
  [4, 12, 16, 18, 20, 24, 26, 56, 64, 78]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [202, 204, 208, 214, 218, 222, 308, 312, 322, 328],
  [64, 70, 72, 74, 78, 142, 144, 160, 164, 166],
  [56, 70, 74, 78, 80, 200, 204, 208, 216, 222, 256, 264, 268, 272, 278],
  [280, 286, 290, 294, 296, 302],
  [252, 256, 258, 262, 280, 282, 286, 290, 368, 370, 372, 374],
  [286, 292, 302, 306, 308, 310, 322, 324, 326, 328, 374, 378, 380, 382, 384, 388],
  [6, 8, 12, 16, 18, 22, 26, 308, 312, 328],
  [34, 44, 50, 54, 308, 310, 312, 320, 322, 326, 368, 374, 376, 378, 382, 388],
  [308, 310, 312, 328, 368, 374, 384, 388],
  [258, 264, 272, 274, 278, 308, 312, 322, 324, 326],
  [32, 34, 40, 50, 54, 308, 310, 322, 324, 326, 374, 378, 380, 382, 388],
  [287],
  [296, 294, 280, 290],
  [323],
  [303],
  [310, 320, 328, 334],
  [273, 308, 328, 312, 320, 324, 326],
  [65],
  [291, 56, 68, 78, 80, 82, 58, 76],
  [9, 56, 72]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [13, 26, 4, 20, 8, 162, 164],
  [26, 20, 4, 162, 164, 72, 56],
  [20, 4, 56, 162, 164, 72],
  [328, 308, 6, 12, 22, 18, 16, 26, 8],
  [309],
  [56, 72, 24, 26, 18, 4, 12, 16, 20],
  [165, 78, 80],
  [57, 10, 8, 16, 18, 26, 6, 4, 20],
  [6, 12, 18, 26, 16, 8, 328],
  [147, 78, 80],
  [81],
  [205, 70, 78, 56],
  [299],
  [275, 162, 164, 158, 154, 146, 156],
  [50, 46, 44, 34, 310, 312, 320, 334, 324, 326],
  [46, 34, 58, 68, 78, 82, 44, 310, 312, 320, 334, 324, 326],
  [45, 310, 320, 324, 326, 334],
  [34, 32, 310, 320, 324, 326, 334],
  [311, 273],
  [313]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [217, 328],
  [21, 328],
  [72, 56, 162, 328, 164],
  [5, 328],
  [214, 56, 328, 82, 68, 70, 78],
  [157, 72, 70, 78, 74],
  [155, 72, 70, 78, 74],
  [325],
  [145, 310, 328],
  [269, 326],
  [373, 310, 328],
  [388, 384, 326, 310, 292, 306, 374, 328],
  [384, 374, 68, 82, 326, 310, 292, 306, 78, 328],
  [374, 326, 282, 262, 290, 252, 258, 256, 68, 82, 280, 310, 292, 306, 78, 328],
  [375, 78, 68, 82],
  [253, 216, 74, 56, 78, 70, 222, 200, 208],
  [263, 216, 74, 56, 78, 70, 222, 200, 208],
  [265, 320, 326, 334],
  [257, 320, 326],
  [34, 310, 320, 334, 326, 58, 78, 82, 68]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [329, 58, 68, 78, 82],
  [256, 326, 56, 78, 70, 282, 290, 328, 310, 68, 82, 280, 74, 292, 306],
  [326, 310, 78, 70, 282, 290, 328, 56, 68, 82, 280, 74, 292, 306],
  [310, 328, 78, 70, 282, 290, 56, 68, 82, 280, 74, 292, 306],
  [73],
  [163, 78],
  [159, 70, 78, 74],
  [78, 272, 326, 334, 320, 328],
  [79],
  [327],
  [307],
  [35, 58, 68, 82],
  [29, 368, 374, 310, 320, 388, 382, 376, 378],
  [55, 58, 68, 82],
  [385, 50, 54, 32, 310, 34, 40],
  [293],
  [59],
  [68, 82, 384, 374, 310],
  [69],
  [83]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [311],
  [44, 320],
  [45],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])))) else (if i < 280 then (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []))) else (if i < 320 then (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD []) else (if i < 340 then rowsAtPart16[i-320]?.getD [] else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 3),
  (1, 0, 2, 4),
  (1, 0, 2, 6),
  (1, 0, 2, 8),
  (1, 0, 2, 9),
  (1, 0, 2, 11),
  (1, 0, 2, 13),
  (1, 0, 3, 6),
  (1, 0, 3, 10),
  (1, 0, 4, 6),
  (1, 0, 4, 10),
  (1, 0, 4, 11),
  (1, 0, 4, 12),
  (1, 0, 4, 13),
  (1, 0, 5, 6),
  (1, 0, 5, 11),
  (1, 0, 6, 8),
  (1, 0, 6, 9),
  (1, 0, 6, 10),
  (1, 0, 8, 10)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 8, 12),
  (1, 0, 8, 13),
  (1, 0, 9, 10),
  (1, 0, 9, 12),
  (1, 0, 9, 13),
  (1, 0, 10, 11),
  (1, 0, 10, 13),
  (1, 0, 11, 12),
  (1, 1, 0, 3),
  (1, 1, 0, 8),
  (1, 1, 0, 11),
  (1, 1, 0, 13),
  (1, 1, 2, 3),
  (1, 1, 2, 7),
  (1, 1, 2, 8),
  (1, 1, 2, 9),
  (1, 1, 2, 11),
  (1, 1, 2, 13),
  (1, 1, 3, 7),
  (1, 1, 3, 8)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 3, 9),
  (1, 1, 3, 13),
  (1, 1, 5, 11),
  (1, 1, 5, 13),
  (1, 1, 6, 8),
  (1, 1, 7, 11),
  (1, 1, 7, 13),
  (1, 1, 8, 11),
  (1, 1, 8, 13),
  (1, 1, 9, 11),
  (1, 1, 9, 13),
  (1, 2, 0, 1),
  (1, 2, 0, 4),
  (1, 2, 0, 6),
  (1, 2, 0, 7),
  (1, 2, 0, 8),
  (1, 2, 0, 9),
  (1, 2, 0, 11),
  (1, 2, 0, 12),
  (1, 2, 0, 13)
]

def keysAtPart3 : Array (Key) := #[
  (1, 2, 1, 4),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 4, 6),
  (1, 2, 4, 7),
  (1, 2, 4, 8),
  (1, 2, 4, 9),
  (1, 2, 4, 10),
  (1, 2, 4, 11),
  (1, 2, 4, 12),
  (1, 2, 4, 13),
  (1, 2, 6, 7),
  (1, 2, 6, 8),
  (1, 2, 7, 8),
  (1, 2, 7, 9),
  (1, 2, 7, 11),
  (1, 2, 7, 12),
  (1, 2, 7, 13),
  (1, 2, 8, 9),
  (1, 2, 8, 10)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 8, 11),
  (1, 2, 8, 12),
  (1, 2, 8, 13),
  (1, 5, 1, 3),
  (1, 5, 1, 4),
  (1, 5, 1, 7),
  (1, 5, 1, 8),
  (1, 5, 1, 9),
  (1, 5, 1, 11),
  (1, 5, 1, 12),
  (1, 5, 2, 3),
  (1, 5, 2, 4),
  (1, 5, 2, 7),
  (1, 5, 2, 8),
  (1, 5, 2, 9),
  (1, 5, 2, 11),
  (1, 5, 2, 12),
  (1, 5, 2, 13),
  (1, 5, 3, 4),
  (1, 5, 3, 7)
]

def keysAtPart5 : Array (Key) := #[
  (1, 5, 3, 8),
  (1, 5, 3, 9),
  (1, 5, 3, 10),
  (1, 5, 3, 13),
  (1, 5, 4, 10),
  (1, 5, 4, 11),
  (1, 5, 4, 12),
  (1, 5, 4, 13),
  (1, 5, 7, 8),
  (1, 5, 7, 9),
  (1, 5, 7, 10),
  (1, 5, 7, 11),
  (1, 5, 7, 12),
  (1, 5, 7, 13),
  (1, 5, 8, 10),
  (1, 5, 8, 11),
  (1, 5, 8, 12),
  (1, 5, 8, 13),
  (1, 5, 9, 10),
  (1, 5, 9, 11)
]

def keysAtPart6 : Array (Key) := #[
  (1, 5, 9, 12),
  (1, 5, 9, 13),
  (1, 5, 10, 11),
  (1, 5, 10, 12),
  (1, 5, 11, 13),
  (1, 5, 12, 13),
  (1, 7, 2, 3),
  (1, 7, 2, 4),
  (1, 7, 2, 6),
  (1, 7, 2, 9),
  (1, 7, 2, 11),
  (1, 7, 2, 13),
  (1, 7, 3, 10),
  (1, 7, 4, 6),
  (1, 7, 4, 9),
  (1, 7, 4, 10),
  (1, 7, 4, 12),
  (1, 7, 4, 13),
  (1, 7, 6, 9),
  (1, 7, 6, 10)
]

def keysAtPart7 : Array (Key) := #[
  (1, 7, 9, 10),
  (1, 7, 9, 13),
  (1, 7, 10, 11),
  (1, 7, 10, 13),
  (1, 9, 0, 2),
  (1, 9, 0, 6),
  (1, 9, 0, 8),
  (1, 9, 0, 10),
  (1, 9, 0, 13),
  (1, 9, 2, 3),
  (1, 9, 2, 5),
  (1, 9, 2, 6),
  (1, 9, 2, 10),
  (1, 9, 2, 11),
  (1, 9, 2, 13),
  (1, 9, 3, 5),
  (1, 9, 3, 6),
  (1, 9, 3, 8),
  (1, 9, 3, 10),
  (1, 9, 3, 13)
]

def keysAtPart8 : Array (Key) := #[
  (1, 9, 5, 6),
  (1, 9, 5, 8),
  (1, 9, 5, 10),
  (1, 9, 5, 11),
  (1, 9, 5, 13),
  (1, 9, 6, 8),
  (1, 9, 6, 10),
  (1, 9, 6, 11),
  (1, 9, 8, 10),
  (1, 9, 8, 11),
  (1, 9, 8, 13),
  (1, 9, 10, 11),
  (1, 9, 10, 13),
  (1, 9, 11, 13),
  (1, 10, 0, 3),
  (1, 10, 0, 6),
  (1, 10, 0, 8),
  (1, 10, 0, 9),
  (1, 10, 0, 11),
  (1, 10, 0, 13)
]

def keysAtPart9 : Array (Key) := #[
  (1, 10, 1, 8),
  (1, 10, 3, 5),
  (1, 10, 3, 7),
  (1, 10, 3, 8),
  (1, 10, 3, 9),
  (1, 10, 5, 6),
  (1, 10, 5, 7),
  (1, 10, 5, 8),
  (1, 10, 5, 9),
  (1, 10, 5, 11),
  (1, 10, 5, 13),
  (1, 10, 6, 7),
  (1, 10, 6, 8),
  (1, 10, 7, 9),
  (1, 10, 7, 11),
  (1, 10, 7, 13),
  (1, 10, 8, 9),
  (1, 10, 8, 11),
  (1, 10, 8, 13),
  (1, 10, 9, 11)
]

def keysAtPart10 : Array (Key) := #[
  (1, 11, 0, 1),
  (1, 11, 0, 2),
  (1, 11, 0, 6),
  (1, 11, 0, 10),
  (1, 11, 0, 13),
  (1, 11, 1, 2),
  (1, 11, 1, 6),
  (1, 11, 1, 7),
  (1, 11, 1, 8),
  (1, 11, 1, 9),
  (1, 11, 1, 10),
  (1, 11, 1, 13),
  (1, 11, 2, 6),
  (1, 11, 2, 7),
  (1, 11, 2, 8),
  (1, 11, 2, 9),
  (1, 11, 2, 10),
  (1, 11, 2, 13),
  (1, 11, 6, 7),
  (1, 11, 6, 8)
]

def keysAtPart11 : Array (Key) := #[
  (1, 11, 6, 9),
  (1, 11, 6, 10),
  (1, 11, 6, 13),
  (1, 11, 7, 10),
  (1, 11, 7, 13),
  (1, 11, 8, 10),
  (1, 11, 8, 13),
  (1, 11, 9, 10),
  (1, 11, 9, 13),
  (1, 11, 10, 13),
  (1, 13, 2, 4),
  (1, 13, 2, 5),
  (1, 13, 2, 7),
  (1, 13, 2, 8),
  (1, 13, 2, 9),
  (1, 13, 2, 10),
  (1, 13, 2, 12),
  (1, 13, 3, 10),
  (1, 13, 4, 5),
  (1, 13, 4, 10)
]

def keysAtPart12 : Array (Key) := #[
  (1, 13, 4, 12),
  (1, 13, 5, 7),
  (1, 13, 5, 8),
  (1, 13, 5, 9),
  (1, 13, 5, 10),
  (1, 13, 6, 10),
  (1, 13, 7, 10),
  (1, 13, 7, 12),
  (1, 13, 8, 10),
  (1, 13, 8, 12),
  (1, 13, 9, 10),
  (1, 13, 9, 12),
  (1, 13, 10, 12),
  (2, 2969, 0, 0),
  (2, 824, 0, 0),
  (2, 441, 0, 0),
  (2, 3100, 0, 0),
  (2, 1981, 0, 0),
  (2, 276, 0, 0),
  (2, 1941, 0, 0)
]

def keysAtPart13 : Array (Key) := #[
  (2, 825, 0, 0),
  (2, 2873, 0, 0),
  (2, 1942, 0, 0),
  (2, 9270, 0, 0),
  (2, 3102, 0, 0),
  (2, 10199, 0, 0),
  (2, 949, 0, 0),
  (2, 3033, 0, 0),
  (2, 11225, 0, 0),
  (2, 916, 0, 0),
  (2, 1943, 0, 0),
  (2, 11290, 0, 0),
  (2, 10174, 0, 0),
  (2, 1814, 0, 0),
  (2, 2233, 0, 0),
  (2, 10266, 0, 0),
  (2, 3992, 0, 0),
  (2, 2076, 0, 0),
  (2, 20, 0, 0),
  (2, 2105, 0, 0)
]

def keysAtPart14 : Array (Key) := #[
  (2, 11098, 0, 0),
  (2, 3000, 0, 0),
  (2, 9558, 0, 0),
  (2, 2493, 0, 0),
  (2, 63, 0, 0),
  (2, 10332, 0, 0),
  (2, 11226, 0, 0),
  (2, 11544, 0, 0),
  (2, 11224, 0, 0),
  (2, 11354, 0, 0),
  (2, 11356, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 140 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 100 then (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)) else (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)))) else (if i < 220 then (if i < 180 then (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0)) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))) else (if i < 260 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0)) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(174, 281), (181, 291), (182, 295), (183, 297), (184, 299), (266, 0)],
  [(291, 287), (266, 298), (283, 302), (199, 0)],
  [(207, 311), (213, 313), (218, 321), (223, 329), (224, 335), (253, 0)],
  [(178, 281), (189, 291), (194, 295), (197, 297), (292, 0)],
  [(291, 287), (293, 323), (294, 303), (253, 312), (201, 309), (214, 325), (215, 327), (277, 0)],
  [(293, 323), (158, 259), (171, 275), (172, 279), (275, 0)],
  [(52, 57), (60, 59), (63, 69), (64, 71), (65, 73), (66, 75), (67, 77), (68, 79), (69, 81), (70, 83), (278, 0)],
  [(186, 295), (187, 297), (188, 299), (269, 0)],
  [(297, 65), (1, 5), (9, 13), (10, 21), (11, 23), (12, 25), (13, 27), (255, 70), (260, 74), (74, 0)],
  [(7, 7), (14, 11), (16, 17), (17, 19), (272, 0)],
  [(297, 65), (299, 9), (255, 70), (300, 13), (71, 69), (74, 75), (75, 79), (76, 81), (77, 83), (261, 24), (20, 17), (23, 19), (262, 0)],
  [(297, 65), (299, 9), (301, 26), (255, 70), (21, 17), (24, 19), (71, 69), (75, 79), (76, 81), (77, 83), (262, 0)],
  [(286, 312), (205, 311), (212, 321), (217, 335), (295, 0)],
  [(200, 311), (201, 313), (202, 321), (203, 329), (204, 335), (253, 0)],
  [(297, 65), (255, 70), (279, 78), (75, 0)],
  [(89, 143), (96, 145), (106, 149), (112, 155), (116, 157), (120, 159), (123, 161), (125, 167), (265, 0)],
  [(57, 79), (58, 81), (306, 165), (272, 162), (88, 143), (95, 145), (105, 149), (111, 155), (115, 157), (119, 159), (122, 161), (124, 167), (265, 0)],
  [(297, 65), (304, 309), (303, 22), (5, 5), (15, 11), (25, 21), (27, 25), (307, 57), (279, 78), (305, 72), (80, 0)],
  [(83, 143), (90, 145), (98, 149), (99, 155), (100, 157), (101, 159), (102, 161), (103, 167), (265, 0)],
  [(297, 65), (58, 57), (76, 71), (81, 73), (255, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(297, 65), (127, 201), (133, 209), (134, 215), (135, 217), (136, 221), (137, 223), (274, 0)],
  [(291, 287), (294, 303), (177, 281), (188, 291), (193, 295), (196, 297), (283, 0)],
  [(153, 257), (163, 263), (171, 273), (173, 279), (263, 0)],
  [(293, 323), (304, 309), (256, 32), (276, 42), (33, 0)],
  [(310, 81), (314, 50), (30, 29), (36, 33), (45, 43), (259, 0)],
  [(293, 323), (304, 309), (34, 33), (39, 35), (47, 51), (256, 0)],
  [(293, 323), (304, 309), (316, 45), (256, 50), (30, 29), (42, 39), (45, 43), (49, 47), (257, 0)],
  [(304, 309), (205, 313), (206, 321), (208, 325), (209, 327), (210, 329), (296, 0)],
  [(291, 287), (293, 323), (294, 303), (304, 309), (205, 311), (212, 321), (214, 325), (215, 327), (216, 329), (217, 335), (277, 0)],
  [(293, 323), (304, 309), (319, 313), (132, 203), (135, 205), (139, 209), (140, 215), (142, 219), (143, 223), (280, 0)],
  [(8, 7), (10, 9), (18, 13), (19, 17), (22, 19), (26, 27), (308, 0)],
  [(299, 9), (321, 21), (302, 4), (0, 7), (2, 13), (3, 17), (4, 19), (6, 27), (308, 0)],
  [(0, 7), (1, 9), (2, 13), (3, 17), (4, 19), (6, 27), (308, 0)],
  [(293, 323), (304, 309), (310, 81), (319, 313), (320, 217), (311, 205), (273, 200), (126, 203), (128, 209), (130, 219), (131, 223), (280, 0)],
  [(297, 65), (86, 143), (93, 145), (108, 155), (114, 161), (115, 163), (116, 165), (117, 167), (254, 0)],
  [(297, 65), (85, 143), (92, 145), (110, 161), (112, 165), (113, 167), (281, 0)],
  [(319, 313), (208, 311), (219, 321), (225, 329), (226, 335), (253, 0)],
  [(319, 313), (90, 147), (91, 149), (92, 155), (93, 157), (94, 159), (95, 163), (97, 167), (268, 0)],
  [(293, 323), (304, 309), (319, 313), (327, 325), (157, 259), (165, 265), (168, 273), (169, 275), (170, 279), (289, 0)],
  [(304, 309), (319, 313), (230, 369), (238, 375), (239, 385), (240, 389), (288, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(291, 287), (293, 323), (294, 303), (304, 309), (319, 313), (327, 325), (288, 368), (232, 379), (233, 381), (234, 383), (285, 0)],
  [(310, 81), (330, 373), (331, 388), (236, 369), (247, 379), (249, 381), (251, 383), (270, 0)],
  [(291, 287), (330, 373), (332, 384), (235, 369), (237, 371), (284, 0)],
  [(310, 81), (231, 369), (238, 373), (241, 379), (242, 381), (243, 383), (244, 385), (270, 0)],
  [(310, 81), (144, 257), (145, 265), (146, 269), (147, 273), (148, 279), (311, 205), (282, 0)],
  [(310, 81), (150, 257), (160, 265), (161, 269), (162, 273), (164, 279), (311, 205), (282, 0)],
  [(293, 323), (304, 309), (327, 325), (151, 257), (156, 259), (166, 273), (167, 275), (264, 0)],
  [(293, 323), (304, 309), (319, 313), (327, 325), (149, 259), (152, 273), (153, 275), (154, 279), (271, 0)],
  [(319, 313), (327, 325), (316, 45), (317, 32), (315, 46), (35, 0)],
  [(310, 81), (327, 325), (210, 311), (221, 321), (227, 327), (229, 335), (316, 45), (339, 34), (28, 29), (32, 33), (38, 43), (40, 47), (259, 0)],
  [(310, 81), (329, 269), (311, 205), (320, 217), (324, 214), (334, 375), (129, 201), (138, 209), (141, 223), (335, 253), (336, 263), (333, 258), (156, 265), (158, 273), (159, 279), (282, 0)],
  [(293, 323), (304, 309), (319, 313), (327, 325), (341, 256), (149, 259), (151, 265), (152, 273), (153, 275), (154, 279), (289, 0)],
  [(319, 313), (342, 326), (220, 321), (228, 335), (253, 0)],
  [(293, 323), (304, 309), (310, 81), (327, 325), (55, 57), (62, 59), (72, 69), (73, 71), (78, 75), (79, 77), (80, 79), (82, 83), (311, 205), (258, 296), (298, 291), (340, 329), (176, 281), (180, 283), (192, 293), (198, 307), (320, 217), (324, 214), (343, 310), (129, 201), (138, 209), (141, 223), (206, 321), (209, 327), (211, 335), (318, 273), (329, 269), (338, 257), (337, 265), (282, 278), (159, 259), (173, 275), (264, 0)],
  [(310, 81), (88, 143), (95, 145), (105, 149), (111, 155), (115, 157), (119, 159), (122, 161), (124, 167), (265, 0)],
  [(297, 65), (344, 73), (87, 143), (94, 145), (109, 155), (118, 161), (119, 163), (120, 165), (121, 167), (254, 0)],
  [(293, 323), (304, 309), (310, 81), (327, 325), (344, 73), (345, 163), (338, 257), (321, 21), (323, 5), (306, 165), (309, 147), (302, 56), (54, 71), (56, 75), (325, 157), (326, 155), (346, 159), (313, 275), (264, 258), (155, 263), (159, 279), (263, 0)],
  [(297, 65), (344, 73), (57, 57), (75, 71), (255, 0)],
  [(319, 313), (209, 311), (220, 321), (227, 329), (228, 335), (253, 0)],
  [(312, 299), (179, 281), (190, 291), (195, 295), (198, 297), (266, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(310, 81), (348, 79), (28, 29), (32, 33), (38, 43), (39, 45), (40, 47), (259, 0)],
  [(293, 323), (304, 309), (319, 313), (349, 327), (28, 35), (29, 45), (30, 51), (31, 55), (287, 0)],
  [(31, 29), (37, 33), (41, 35), (43, 39), (46, 43), (48, 45), (50, 47), (257, 0)],
  [(293, 323), (304, 309), (327, 325), (349, 327), (244, 375), (246, 379), (248, 381), (250, 383), (252, 389), (290, 0)],
  [(312, 299), (175, 281), (185, 291), (191, 295), (192, 297), (266, 0)],
  [(297, 65), (344, 73), (51, 57), (61, 71), (255, 0)],
  [(348, 79), (349, 327), (350, 307), (355, 293), (356, 59), (332, 328), (340, 0)],
  [(297, 65), (344, 73), (53, 57), (71, 71), (255, 0)],
  [(297, 65), (344, 73), (59, 57), (77, 71), (255, 0)],
  [(348, 79), (349, 327), (206, 321), (210, 329), (211, 335), (318, 273), (347, 0)],
  [(293, 323), (304, 309), (319, 313), (348, 79), (349, 327), (356, 59), (358, 69), (359, 83), (360, 311), (334, 375), (351, 35), (353, 55), (357, 384), (235, 369), (245, 377), (246, 379), (250, 383), (252, 389), (287, 50), (352, 29), (36, 33), (42, 39), (45, 43), (49, 47), (257, 0)],
  [(348, 79), (358, 69), (359, 83), (360, 311), (34, 33), (39, 35), (44, 41), (47, 51), (48, 55), (334, 375), (354, 385), (357, 0)],
  [(297, 65), (310, 81), (319, 313), (344, 73), (348, 79), (356, 59), (358, 69), (359, 83), (360, 311), (362, 45), (306, 165), (309, 147), (345, 163), (340, 329), (361, 320), (322, 56), (328, 145), (222, 335), (54, 71), (56, 75), (325, 157), (326, 155), (346, 159), (267, 148), (84, 143), (104, 161), (107, 167), (254, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 331 then (if i < 311 then hintsAtPart0[i-291]?.getD [] else hintsAtPart1[i-311]?.getD []) else (if i < 351 then hintsAtPart2[i-331]?.getD [] else hintsAtPart3[i-351]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (291+i)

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
theorem allSeedsChunk288 : (List.range' 288 3).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 291) : testSeed i = true := by
  have partition : List.range 291 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 3) := by decide +kernel
  have all : (List.range 291).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288]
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
theorem allRupChunk72 : (List.range' 72 1).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 73) : testRup i = true := by
  have partition : List.range 73 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 1) := by decide +kernel
  have all : (List.range 73).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 291 363 allSeeds
  · intro j lo hi
    have check := allRup (j-291) (by omega)
    have e : 291+(j-291) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29967_aux

theorem PEqualNP.Outside.L_lib_29967 :
    let N : List (List ℕ) := [[1, 7], [4, 10], [3, 5], [5, 11], [2, 3], [0, 6], [0, 13], [1, 8], [4, 9], [1, 4], [2, 4], [5, 12], [5, 6], [0, 1]]
    ∀ M : List (List ℕ), M.length = 14 →
      (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 12 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29967_aux.verified M hM
