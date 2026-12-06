import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29286_aux
def base : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [4, 15], [5, 6], [16, 17], [7, 8], [8, 18], [19, 20], [10, 21], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5], [6, 7, 17], [6, 7], [8, 9], [9, 10, 20], [9, 10], [0, 10]]
def n : ℕ := 22
def s : ℕ := 0
def t : ℕ := 17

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
  [45, 51],
  [45, 53],
  [45, 55],
  [45, 57],
  [45, 59],
  [45, 61],
  [45, 63],
  [45, 65],
  [45, 67],
  [45, 69],
  [45, 73],
  [45, 75],
  [45, 77],
  [45, 79],
  [45, 81],
  [45, 83],
  [45, 85],
  [45, 87],
  [51, 53],
  [51, 55]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [51, 57],
  [51, 61],
  [51, 65],
  [51, 67],
  [51, 73],
  [51, 79],
  [51, 85],
  [51, 87],
  [53, 55],
  [53, 59],
  [53, 63],
  [53, 67],
  [53, 75],
  [53, 77],
  [53, 81],
  [53, 87],
  [55, 57],
  [55, 59],
  [55, 61],
  [55, 65]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [55, 67],
  [55, 73],
  [55, 75],
  [55, 79],
  [55, 85],
  [55, 87],
  [57, 59],
  [57, 63],
  [57, 67],
  [57, 75],
  [57, 77],
  [57, 81],
  [57, 87],
  [59, 61],
  [59, 65],
  [59, 67],
  [59, 73],
  [59, 79],
  [59, 85],
  [61, 63]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [61, 67],
  [61, 75],
  [61, 77],
  [61, 81],
  [61, 87],
  [63, 65],
  [63, 67],
  [63, 73],
  [63, 79],
  [63, 85],
  [65, 67],
  [65, 75],
  [65, 77],
  [65, 81],
  [65, 87],
  [67, 69],
  [67, 73],
  [67, 75],
  [67, 77],
  [67, 79]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [67, 81],
  [67, 83],
  [67, 85],
  [67, 87],
  [73, 75],
  [73, 77],
  [73, 81],
  [73, 87],
  [75, 79],
  [75, 85],
  [75, 87],
  [77, 79],
  [77, 85],
  [79, 81],
  [79, 87],
  [81, 85],
  [85, 87],
  [133, 135],
  [133, 145],
  [133, 149]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [133, 153],
  [133, 159],
  [133, 167],
  [133, 173],
  [135, 137],
  [135, 143],
  [135, 147],
  [135, 151],
  [135, 155],
  [135, 161],
  [135, 165],
  [135, 169],
  [135, 175],
  [137, 145],
  [137, 149],
  [137, 153],
  [137, 159],
  [137, 167],
  [137, 173],
  [143, 145]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [143, 147],
  [143, 149],
  [143, 153],
  [143, 155],
  [143, 159],
  [143, 161],
  [143, 167],
  [143, 171],
  [143, 173],
  [143, 175],
  [145, 147],
  [145, 151],
  [145, 155],
  [145, 161],
  [145, 165],
  [145, 169],
  [145, 175],
  [147, 149],
  [147, 159],
  [147, 167]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [147, 173],
  [149, 151],
  [149, 155],
  [149, 161],
  [149, 165],
  [149, 169],
  [149, 175],
  [151, 153],
  [151, 159],
  [151, 167],
  [151, 173],
  [153, 165],
  [153, 169],
  [155, 159],
  [155, 167],
  [155, 173],
  [159, 161],
  [159, 165],
  [159, 169],
  [159, 175]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [161, 167],
  [161, 173],
  [165, 167],
  [165, 173],
  [167, 169],
  [167, 175],
  [169, 173],
  [173, 175],
  [265, 271],
  [265, 275],
  [265, 295],
  [265, 299],
  [267, 271],
  [267, 275],
  [267, 283],
  [267, 285],
  [267, 295],
  [267, 297],
  [267, 299],
  [267, 301]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [267, 303],
  [267, 305],
  [267, 307],
  [269, 275],
  [269, 295],
  [269, 299],
  [271, 275],
  [271, 283],
  [271, 285],
  [271, 287],
  [271, 289],
  [271, 291],
  [271, 295],
  [271, 297],
  [271, 299],
  [271, 301],
  [271, 303],
  [271, 305],
  [271, 307],
  [275, 283]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [275, 285],
  [275, 287],
  [275, 289],
  [275, 291],
  [275, 293],
  [275, 295],
  [275, 297],
  [275, 299],
  [275, 301],
  [275, 303],
  [275, 305],
  [275, 307],
  [283, 285],
  [283, 289],
  [283, 291],
  [283, 295],
  [283, 297],
  [283, 299],
  [283, 301],
  [283, 305]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [285, 287],
  [285, 291],
  [285, 295],
  [285, 299],
  [285, 301],
  [285, 303],
  [285, 305],
  [287, 289],
  [287, 295],
  [287, 299],
  [287, 301],
  [289, 295],
  [289, 297],
  [289, 299],
  [289, 303],
  [289, 305],
  [289, 307],
  [291, 295],
  [291, 297],
  [291, 299]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [291, 301],
  [291, 303],
  [291, 305],
  [291, 307],
  [293, 295],
  [293, 299],
  [295, 297],
  [295, 301],
  [295, 303],
  [295, 305],
  [295, 307],
  [297, 299],
  [297, 301],
  [297, 303],
  [299, 301],
  [299, 303],
  [299, 305],
  [299, 307],
  [301, 303],
  [301, 305]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [303, 305],
  [445, 447],
  [445, 451],
  [445, 455],
  [445, 459],
  [445, 471],
  [445, 473],
  [445, 477],
  [445, 481],
  [445, 483],
  [447, 449],
  [447, 451],
  [447, 453],
  [447, 455],
  [447, 459],
  [447, 463],
  [447, 465],
  [447, 467],
  [447, 469],
  [447, 471]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [447, 473],
  [447, 477],
  [447, 479],
  [447, 483],
  [449, 451],
  [449, 455],
  [449, 459],
  [449, 471],
  [449, 473],
  [449, 477],
  [449, 481],
  [449, 483],
  [451, 453],
  [451, 455],
  [451, 457],
  [451, 459],
  [451, 463],
  [451, 465],
  [451, 467],
  [451, 469]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [451, 471],
  [451, 477],
  [451, 479],
  [451, 481],
  [451, 483],
  [453, 455],
  [453, 459],
  [453, 471],
  [453, 473],
  [453, 477],
  [453, 481],
  [453, 483],
  [455, 457],
  [455, 463],
  [455, 465],
  [455, 467],
  [455, 469],
  [455, 471],
  [455, 479],
  [455, 481]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [457, 459],
  [457, 473],
  [457, 477],
  [459, 463],
  [459, 465],
  [459, 467],
  [459, 469],
  [459, 471],
  [459, 473],
  [459, 479],
  [459, 481],
  [459, 483],
  [463, 465],
  [463, 471],
  [463, 473],
  [463, 477],
  [463, 479],
  [463, 483],
  [465, 467],
  [465, 471]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [465, 473],
  [465, 477],
  [465, 481],
  [465, 483],
  [467, 471],
  [467, 473],
  [467, 477],
  [467, 479],
  [467, 483],
  [469, 471],
  [469, 473],
  [469, 477],
  [469, 481],
  [469, 483],
  [471, 473],
  [471, 477],
  [471, 479],
  [471, 483],
  [473, 477],
  [473, 479]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [473, 481],
  [473, 483],
  [477, 479],
  [477, 481],
  [477, 483],
  [479, 481],
  [479, 483],
  [573, 581],
  [573, 583],
  [573, 585],
  [573, 587],
  [573, 589],
  [573, 591],
  [573, 593],
  [573, 595],
  [573, 597],
  [573, 601],
  [573, 603],
  [573, 605],
  [573, 607]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [573, 609],
  [573, 611],
  [573, 613],
  [573, 615],
  [581, 583],
  [581, 587],
  [581, 591],
  [581, 595],
  [581, 597],
  [581, 603],
  [581, 605],
  [581, 609],
  [581, 611],
  [581, 615],
  [583, 585],
  [583, 589],
  [583, 591],
  [583, 593],
  [583, 595],
  [583, 601]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [583, 603],
  [583, 607],
  [583, 609],
  [583, 613],
  [585, 587],
  [585, 591],
  [585, 597],
  [585, 603],
  [585, 605],
  [585, 609],
  [585, 615],
  [587, 589],
  [587, 591],
  [587, 593],
  [587, 595],
  [587, 601],
  [587, 603],
  [587, 607],
  [587, 609],
  [587, 613]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [587, 615],
  [589, 591],
  [589, 597],
  [589, 603],
  [589, 605],
  [589, 609],
  [589, 615],
  [591, 593],
  [591, 595],
  [591, 597],
  [591, 601],
  [591, 603],
  [591, 607],
  [591, 613],
  [591, 615],
  [593, 597],
  [593, 603],
  [593, 605],
  [593, 609],
  [593, 615]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [595, 597],
  [595, 601],
  [595, 603],
  [595, 605],
  [595, 609],
  [595, 615],
  [597, 601],
  [597, 603],
  [597, 607],
  [597, 613],
  [601, 603],
  [601, 605],
  [601, 609],
  [601, 611],
  [601, 615],
  [603, 605],
  [603, 607],
  [603, 609],
  [603, 613],
  [603, 615]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [605, 607],
  [605, 609],
  [605, 613],
  [607, 609],
  [607, 615],
  [609, 613],
  [613, 615],
  [661, 673],
  [661, 677],
  [661, 681],
  [661, 695],
  [661, 701],
  [665, 673],
  [665, 677],
  [665, 695],
  [665, 701],
  [673, 675],
  [673, 679],
  [673, 683],
  [673, 685]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [673, 689],
  [673, 693],
  [673, 697],
  [673, 699],
  [673, 703],
  [675, 677],
  [675, 695],
  [675, 701],
  [677, 679],
  [677, 683],
  [677, 685],
  [677, 689],
  [677, 693],
  [677, 697],
  [677, 699],
  [677, 703],
  [679, 695],
  [679, 701],
  [681, 703],
  [683, 695]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [683, 701],
  [685, 695],
  [685, 701],
  [689, 695],
  [689, 701],
  [693, 695],
  [693, 701],
  [695, 697],
  [695, 699],
  [695, 703],
  [697, 701],
  [699, 701],
  [701, 703],
  [881, 883],
  [881, 887],
  [881, 891],
  [881, 895],
  [881, 907],
  [881, 911],
  [881, 915]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [881, 917],
  [883, 885],
  [883, 889],
  [883, 891],
  [883, 893],
  [883, 895],
  [883, 905],
  [883, 909],
  [883, 913],
  [883, 915],
  [883, 917],
  [883, 919],
  [883, 923],
  [885, 887],
  [885, 891],
  [885, 895],
  [885, 907],
  [885, 911],
  [885, 915],
  [885, 917]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [887, 889],
  [887, 891],
  [887, 893],
  [887, 895],
  [887, 905],
  [887, 909],
  [887, 913],
  [887, 915],
  [887, 917],
  [887, 919],
  [887, 923],
  [889, 891],
  [889, 895],
  [889, 907],
  [889, 911],
  [889, 915],
  [889, 917],
  [891, 893],
  [891, 895],
  [891, 903]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [891, 905],
  [891, 907],
  [891, 909],
  [891, 911],
  [891, 913],
  [891, 915],
  [891, 917],
  [891, 919],
  [891, 923],
  [893, 895],
  [893, 907],
  [893, 911],
  [893, 915],
  [893, 917],
  [895, 903],
  [895, 905],
  [895, 907],
  [895, 909],
  [895, 911],
  [895, 913]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [895, 919],
  [895, 923],
  [903, 915],
  [903, 917],
  [905, 907],
  [905, 911],
  [905, 915],
  [905, 917],
  [907, 909],
  [907, 913],
  [907, 915],
  [907, 917],
  [907, 919],
  [907, 923],
  [909, 911],
  [909, 915],
  [909, 917],
  [911, 913],
  [911, 915],
  [911, 917]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [911, 919],
  [911, 923],
  [913, 915],
  [913, 917],
  [915, 919],
  [915, 923],
  [917, 919],
  [917, 923],
  [266, 270, 274, 284, 288, 290, 294, 296, 298, 300, 304],
  [882, 886, 890, 894, 904, 906, 910, 912, 914, 916, 918],
  [446, 450, 454, 458, 462, 466, 470, 472, 476, 480, 482],
  [50, 52, 56, 72, 74, 78, 264, 266, 274, 282, 284, 286, 288, 296, 300, 302, 304, 306],
  [132, 136, 142, 146, 150, 154, 160, 164, 168, 170, 174],
  [266, 270, 274, 284, 288, 290, 294, 298, 300, 302],
  [660, 664, 674, 678, 682, 684, 688, 692, 696, 698, 702],
  [144, 166, 264, 266, 268, 270, 274, 282, 284, 286, 288, 290, 292, 296, 300, 302, 304, 306],
  [44, 50, 54, 58, 62, 66, 74, 76, 80, 86],
  [52, 56, 60, 64, 66, 72, 78, 84, 446, 450, 454, 458, 464, 470, 472, 476, 478, 482],
  [50, 52, 54, 56, 58, 60, 62, 64, 68, 72, 74, 76, 78, 80, 82, 84, 86, 462],
  [464, 466, 580, 582, 584, 586, 588, 590, 592, 594, 600, 602, 604, 606, 608, 610, 612, 614]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [142, 144, 166, 264, 266, 268, 270, 282, 284, 286, 288, 290, 292, 296, 300, 302, 304, 306],
  [132, 136, 142, 146, 150, 154, 160, 164, 168, 174],
  [44, 50, 52, 54, 58, 62, 68, 72, 74, 76, 80, 82, 86],
  [270, 274, 282, 284, 294, 296, 298, 300, 302, 304, 444, 448, 452, 462, 464, 466, 468, 482],
  [274, 282, 284, 294, 298, 300, 302, 304, 444, 446, 448, 452, 462, 464, 466, 468, 472, 482],
  [882, 886, 890, 894, 906, 910, 914, 916],
  [450, 454, 458, 464, 466, 470, 472, 476, 478, 482, 580, 584, 588, 592, 594, 600, 606, 612],
  [572, 582, 586, 590, 594, 596, 602, 604, 608, 610, 614],
  [572, 580, 582, 586, 590, 596, 600, 602, 604, 608, 614],
  [444, 446, 462, 464, 466, 468, 470, 482, 672, 674, 676, 678, 680, 692, 694, 696, 698, 700],
  [134, 144, 148, 152, 154, 158, 160, 166, 170, 172, 572, 582, 586, 590, 596, 604, 608, 614],
  [266, 270, 274, 284, 286, 290, 294, 296, 298, 302, 304],
  [298, 300, 304, 880, 882, 884, 886, 888, 890, 892, 902, 904, 906, 908, 910, 912, 918, 922],
  [458, 462, 464, 466, 476, 478, 482, 580, 582, 584, 586, 588, 592, 600, 602, 604, 606, 612],
  [444, 446, 448, 450, 452, 456, 462, 464, 466, 468, 470, 472, 478, 480, 482, 894, 914, 916],
  [274, 282, 284, 296, 298, 300, 302, 304, 306, 444, 446, 448, 452, 462, 464, 466, 468, 470],
  [274, 298, 300, 304, 880, 882, 884, 886, 888, 892, 902, 904, 906, 908, 910, 912, 918, 922],
  [450, 454, 458, 462, 464, 466, 472, 476, 478, 482, 580, 584, 588, 592, 600, 602, 606, 612],
  [446, 454, 458, 462, 464, 466, 470, 472, 476, 478, 482, 664, 672, 676, 680, 688, 694, 700],
  [266, 270, 274, 286, 290, 294, 298, 300, 304, 880, 884, 888, 892, 904, 908, 912, 918, 922]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [672, 676, 694, 700, 880, 882, 884, 886, 894, 902, 904, 906, 908, 910, 912, 916, 918, 922],
  [282, 284, 298, 300, 302, 304, 306, 444, 446, 448, 450, 452, 462, 464, 466, 468, 470, 472],
  [444, 446, 448, 452, 456, 462, 464, 466, 468, 470, 478, 480, 482, 890, 894, 912, 914, 916],
  [135, 150, 146, 142, 154, 160, 164, 168, 170, 174],
  [150, 152, 146, 154, 160, 164, 168, 170, 174, 144, 142, 158, 166, 172, 572, 582, 586, 590, 596, 604, 608, 614],
  [152, 154, 144, 158, 160, 166, 170, 172, 572, 582, 586, 590, 596, 604, 608, 614, 146, 164, 168, 174, 142],
  [154, 158, 146, 160, 164, 168, 170, 174, 144, 142, 166, 172, 572, 582, 586, 590, 596, 604, 608, 614],
  [73],
  [53],
  [605, 450, 464, 454, 470, 472, 476, 478, 482, 458, 466],
  [87, 446, 482, 450, 454, 458, 464, 470, 472, 476, 478],
  [61, 86, 50, 58, 66, 74, 44],
  [77, 446, 482, 450, 478, 454, 458, 464, 470, 472, 476],
  [65],
  [597, 584, 466, 458, 464, 472, 476, 478, 482, 450, 454, 470],
  [615, 584, 466, 458, 464, 472, 476, 478, 482, 450, 454, 470, 588],
  [591, 584, 466, 458, 464, 472, 476, 478, 482, 450, 454, 470, 588, 592],
  [159],
  [601],
  [173]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [143, 586, 572, 154, 608, 604, 596, 614, 590, 582, 160],
  [135],
  [169, 166, 154, 572, 170, 608, 160, 144, 604, 596, 614, 590, 582, 586],
  [166, 608, 154, 572, 170, 160, 144, 604, 596, 614, 590, 582, 586, 146, 174],
  [45, 66, 446, 450, 454, 458, 464, 470, 472, 476, 478, 482],
  [67, 462],
  [283],
  [275, 270, 144, 266, 290, 142, 284, 288, 166, 300, 302],
  [449, 446, 466, 462, 450, 470, 472],
  [482, 476, 450, 78, 60, 454, 446, 464, 470, 472, 56, 458, 84, 466, 462],
  [483, 446, 302, 284, 300, 306, 304, 298, 450, 466, 462, 464, 470, 472],
  [477, 446, 302, 284, 300, 306, 304, 298, 450, 466, 462, 464, 470, 472],
  [453, 482, 78, 60, 450, 446, 464, 470, 472, 56, 476, 84, 466, 462],
  [459, 446, 302, 284, 300, 306, 304, 298, 450, 466, 462, 464, 452, 470, 472],
  [446, 306, 302, 284, 300, 466, 304, 298, 450, 462, 464, 470, 472, 78, 60, 56, 84],
  [298, 302, 56, 86, 284, 300, 44, 304, 446, 466, 450, 462, 464, 470, 472, 78, 60, 84],
  [597, 586, 476, 458, 478, 482, 464, 466, 584, 582, 602, 462, 604],
  [591, 586, 476, 458, 478, 482, 464, 466, 584, 582, 602, 588, 462, 604, 592],
  [917, 300, 304, 274, 298],
  [915, 298, 274, 294, 266, 304, 290, 286, 270, 300]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [305],
  [145],
  [167],
  [295, 290, 284, 266, 300, 274, 270],
  [445, 470, 480, 462, 466, 472, 482],
  [451, 444, 300, 294, 274, 298, 270, 302, 466, 284, 462, 464, 296, 468, 482],
  [453, 470, 294, 274, 298, 270, 302, 466, 462, 464, 296, 468, 482, 480, 284, 300, 472],
  [470, 480, 462, 472, 284, 300, 294, 274, 298, 270, 302, 464, 296, 468, 482, 466],
  [471, 468, 300, 294, 274, 298, 270, 302, 466, 462, 464, 296, 284, 482],
  [468, 472, 300, 294, 274, 298, 270, 302, 466, 462, 464, 296, 482, 284],
  [472, 482, 462, 466, 300, 294, 274, 298, 270, 302, 464, 296, 284],
  [482, 466, 300, 294, 274, 298, 270, 302, 284, 462, 464, 296],
  [466, 462, 284, 300, 306, 298, 302, 464, 294, 274, 270, 296],
  [465],
  [81, 478, 446, 458, 454, 476, 450, 482, 470, 472],
  [59, 478, 446, 458, 454, 450, 482, 470, 472, 476],
  [85],
  [79, 44, 66, 80, 58, 86, 76, 54],
  [478, 76, 58, 86, 66, 54, 446, 454, 60, 450, 482, 470, 472, 476, 458],
  [479, 454, 470, 450, 446, 472, 482, 476, 458]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [454, 476, 54, 446, 450, 482, 470, 472, 66, 458],
  [302, 296, 284, 300, 274, 270, 462, 466, 56, 446, 86, 450, 44, 470, 472, 78, 60],
  [296, 270, 284, 294, 274, 300, 462, 466, 56, 446, 86, 450, 44, 470, 472, 78, 60],
  [270, 284, 274, 300, 294, 462, 466, 56, 446, 86, 450, 44, 470, 472, 78, 60],
  [284, 274, 78, 50, 74, 56, 300, 294, 462, 466, 446, 86, 450, 44, 470, 472, 60],
  [274, 300, 294, 462, 450, 452, 444, 448, 466, 468, 470, 472, 478, 480, 482, 446, 456, 78, 50, 74, 56, 86, 44, 60],
  [300, 294, 452, 448, 444, 468, 462, 446, 450, 470, 472, 466, 478, 480, 482, 456, 78, 50, 74, 56, 86, 44, 60],
  [294, 78, 448, 444, 468, 462, 446, 450, 470, 472, 466, 478, 480, 482, 456, 452, 50, 74, 56, 86, 44, 60],
  [295],
  [462, 56, 446, 78, 60, 450, 470, 472, 300, 274, 284, 270, 86, 44],
  [56, 270, 86, 446, 78, 60, 450, 470, 472, 300, 274, 284, 44],
  [57],
  [463, 54, 446, 450, 66, 470, 472],
  [54, 302, 446, 450, 470, 472, 284, 66, 300, 298, 86, 44, 78, 60],
  [78, 60, 284, 274, 446, 450, 470, 472, 66, 86, 44, 300],
  [79],
  [61],
  [455, 482, 462, 446, 450, 470, 472, 300, 50, 74, 86, 44],
  [457, 482, 446, 450, 54, 470, 472, 66, 454],
  [477, 456, 462, 446, 450, 470, 472, 482, 50, 74, 86, 44]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [912, 904, 918, 274, 286, 290, 298, 266, 270, 300, 888, 880, 884, 908, 922],
  [913],
  [907, 286, 290, 298, 266, 270, 300, 274],
  [923],
  [67],
  [463],
  [458, 476, 50, 450, 74, 470, 472, 58, 482, 454, 446],
  [459, 50, 450, 482, 470, 472, 446, 300, 74, 86, 44],
  [55, 300, 450, 470, 472, 482, 446],
  [285, 274, 300, 450, 482, 456, 448, 466, 468, 470, 472, 478, 480, 444, 446, 452],
  [299],
  [303, 290, 274, 284, 270, 266, 300],
  [290, 266, 274, 284, 270, 300, 466, 472, 482],
  [267, 270, 472, 274, 300, 482, 284, 466],
  [270, 466, 284, 300, 274, 472, 482],
  [466, 284, 300, 470, 472, 446, 450, 274, 482],
  [467, 478, 450, 470, 472, 482, 446],
  [45],
  [455, 452, 450, 482, 274, 466, 285, 470, 472, 478, 446, 300],
  [479]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [476, 454, 450, 482, 274, 470, 472, 446, 300],
  [454, 274, 450, 482, 300, 470, 472, 446],
  [274, 300, 482, 470, 472, 446, 450],
  [300, 446, 472, 470, 450, 482],
  [301],
  [87, 296, 274, 284, 286, 288, 264, 302, 266, 306],
  [895, 884, 888, 880, 892, 904, 906, 908, 918],
  [149],
  [581],
  [608, 586, 604, 466, 590, 582, 602, 614, 596],
  [459],
  [477],
  [609, 584, 472, 482, 450, 594, 470],
  [588, 592, 472, 614, 482, 450, 596, 602, 572, 582, 608, 470, 584],
  [589, 608, 466, 604, 582, 602, 614, 596],
  [584, 594, 602, 614, 596, 472, 482, 450, 572, 470, 582],
  [585, 466],
  [582, 614, 472, 482, 450, 602, 470, 608, 590],
  [583, 470, 482, 450, 472],
  [588, 590, 472, 482, 450, 608, 470]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [589, 466],
  [591, 470, 482, 450, 472],
  [470, 450, 482, 472],
  [609, 466, 482],
  [586, 614, 582, 602, 604, 590, 466, 482],
  [614, 604, 602, 472, 482, 450, 592, 590, 582],
  [604, 590, 582, 602, 592, 472, 450, 482],
  [605, 450, 482, 472],
  [582, 586, 482, 602, 592, 472, 450],
  [583, 450, 482, 472],
  [592, 602, 482, 472, 450],
  [602, 450, 472, 482],
  [275, 142],
  [895],
  [473, 916, 890, 914],
  [447],
  [915],
  [470, 916, 482, 890],
  [917],
  [573, 466]
]

def rowsAtPart39 : Array (List ℕ) := #[
  [291, 466, 472, 450, 470],
  [303],
  [266, 270, 284, 274, 290],
  [467],
  [270, 274, 284, 290],
  [470, 472, 284, 274, 306, 86, 296],
  [472, 274, 284, 306, 86, 296],
  [274, 290, 284],
  [695],
  [473, 672, 676, 678, 680, 692, 674, 696, 698, 700],
  [284, 483, 470, 472],
  [274, 284],
  [673],
  [470, 472, 664, 676, 680, 688, 700, 284],
  [703, 664, 688, 284, 678, 692, 674, 696, 698],
  [664, 682, 284, 678, 692, 674, 696, 698, 684, 688],
  [471, 160, 170, 154, 146, 174],
  [483, 284],
  [699, 880, 882, 884, 886, 902, 904, 906, 908, 910, 918],
  [701, 284]
]

def rowsAtPart40 : Array (List ℕ) := #[
  [284],
  [909],
  [885],
  [891],
  [889],
  [887],
  [905],
  [911],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 400 then (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 140 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []) else (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])))) else (if i < 300 then (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []))) else (if i < 340 then (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD []) else (if i < 360 then rowsAtPart17[i-340]?.getD [] else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD []))))) else (if i < 600 then (if i < 500 then (if i < 440 then (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD []) else (if i < 460 then rowsAtPart22[i-440]?.getD [] else (if i < 480 then rowsAtPart23[i-460]?.getD [] else rowsAtPart24[i-480]?.getD []))) else (if i < 540 then (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD []) else (if i < 560 then rowsAtPart27[i-540]?.getD [] else (if i < 580 then rowsAtPart28[i-560]?.getD [] else rowsAtPart29[i-580]?.getD [])))) else (if i < 700 then (if i < 640 then (if i < 620 then rowsAtPart30[i-600]?.getD [] else rowsAtPart31[i-620]?.getD []) else (if i < 660 then rowsAtPart32[i-640]?.getD [] else (if i < 680 then rowsAtPart33[i-660]?.getD [] else rowsAtPart34[i-680]?.getD []))) else (if i < 760 then (if i < 720 then rowsAtPart35[i-700]?.getD [] else (if i < 740 then rowsAtPart36[i-720]?.getD [] else rowsAtPart37[i-740]?.getD [])) else (if i < 780 then rowsAtPart38[i-760]?.getD [] else (if i < 800 then rowsAtPart39[i-780]?.getD [] else rowsAtPart40[i-800]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 0, 3),
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 6),
  (1, 1, 0, 7),
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 0, 10),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 14),
  (1, 1, 0, 15),
  (1, 1, 0, 16),
  (1, 1, 0, 17),
  (1, 1, 0, 18),
  (1, 1, 0, 19),
  (1, 1, 0, 20),
  (1, 1, 0, 21),
  (1, 1, 3, 4),
  (1, 1, 3, 5)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 3, 6),
  (1, 1, 3, 8),
  (1, 1, 3, 10),
  (1, 1, 3, 11),
  (1, 1, 3, 14),
  (1, 1, 3, 17),
  (1, 1, 3, 20),
  (1, 1, 3, 21),
  (1, 1, 4, 5),
  (1, 1, 4, 7),
  (1, 1, 4, 9),
  (1, 1, 4, 11),
  (1, 1, 4, 15),
  (1, 1, 4, 16),
  (1, 1, 4, 18),
  (1, 1, 4, 21),
  (1, 1, 5, 6),
  (1, 1, 5, 7),
  (1, 1, 5, 8),
  (1, 1, 5, 10)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 5, 11),
  (1, 1, 5, 14),
  (1, 1, 5, 15),
  (1, 1, 5, 17),
  (1, 1, 5, 20),
  (1, 1, 5, 21),
  (1, 1, 6, 7),
  (1, 1, 6, 9),
  (1, 1, 6, 11),
  (1, 1, 6, 15),
  (1, 1, 6, 16),
  (1, 1, 6, 18),
  (1, 1, 6, 21),
  (1, 1, 7, 8),
  (1, 1, 7, 10),
  (1, 1, 7, 11),
  (1, 1, 7, 14),
  (1, 1, 7, 17),
  (1, 1, 7, 20),
  (1, 1, 8, 9)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 8, 11),
  (1, 1, 8, 15),
  (1, 1, 8, 16),
  (1, 1, 8, 18),
  (1, 1, 8, 21),
  (1, 1, 9, 10),
  (1, 1, 9, 11),
  (1, 1, 9, 14),
  (1, 1, 9, 17),
  (1, 1, 9, 20),
  (1, 1, 10, 11),
  (1, 1, 10, 15),
  (1, 1, 10, 16),
  (1, 1, 10, 18),
  (1, 1, 10, 21),
  (1, 1, 11, 12),
  (1, 1, 11, 14),
  (1, 1, 11, 15),
  (1, 1, 11, 16),
  (1, 1, 11, 17)
]

def keysAtPart4 : Array (Key) := #[
  (1, 1, 11, 18),
  (1, 1, 11, 19),
  (1, 1, 11, 20),
  (1, 1, 11, 21),
  (1, 1, 14, 15),
  (1, 1, 14, 16),
  (1, 1, 14, 18),
  (1, 1, 14, 21),
  (1, 1, 15, 17),
  (1, 1, 15, 20),
  (1, 1, 15, 21),
  (1, 1, 16, 17),
  (1, 1, 16, 20),
  (1, 1, 17, 18),
  (1, 1, 17, 21),
  (1, 1, 18, 20),
  (1, 1, 20, 21),
  (1, 3, 0, 1),
  (1, 3, 0, 6),
  (1, 3, 0, 8)
]

def keysAtPart5 : Array (Key) := #[
  (1, 3, 0, 10),
  (1, 3, 0, 13),
  (1, 3, 0, 17),
  (1, 3, 0, 20),
  (1, 3, 1, 2),
  (1, 3, 1, 5),
  (1, 3, 1, 7),
  (1, 3, 1, 9),
  (1, 3, 1, 11),
  (1, 3, 1, 14),
  (1, 3, 1, 16),
  (1, 3, 1, 18),
  (1, 3, 1, 21),
  (1, 3, 2, 6),
  (1, 3, 2, 8),
  (1, 3, 2, 10),
  (1, 3, 2, 13),
  (1, 3, 2, 17),
  (1, 3, 2, 20),
  (1, 3, 5, 6)
]

def keysAtPart6 : Array (Key) := #[
  (1, 3, 5, 7),
  (1, 3, 5, 8),
  (1, 3, 5, 10),
  (1, 3, 5, 11),
  (1, 3, 5, 13),
  (1, 3, 5, 14),
  (1, 3, 5, 17),
  (1, 3, 5, 19),
  (1, 3, 5, 20),
  (1, 3, 5, 21),
  (1, 3, 6, 7),
  (1, 3, 6, 9),
  (1, 3, 6, 11),
  (1, 3, 6, 14),
  (1, 3, 6, 16),
  (1, 3, 6, 18),
  (1, 3, 6, 21),
  (1, 3, 7, 8),
  (1, 3, 7, 13),
  (1, 3, 7, 17)
]

def keysAtPart7 : Array (Key) := #[
  (1, 3, 7, 20),
  (1, 3, 8, 9),
  (1, 3, 8, 11),
  (1, 3, 8, 14),
  (1, 3, 8, 16),
  (1, 3, 8, 18),
  (1, 3, 8, 21),
  (1, 3, 9, 10),
  (1, 3, 9, 13),
  (1, 3, 9, 17),
  (1, 3, 9, 20),
  (1, 3, 10, 16),
  (1, 3, 10, 18),
  (1, 3, 11, 13),
  (1, 3, 11, 17),
  (1, 3, 11, 20),
  (1, 3, 13, 14),
  (1, 3, 13, 16),
  (1, 3, 13, 18),
  (1, 3, 13, 21)
]

def keysAtPart8 : Array (Key) := #[
  (1, 3, 14, 17),
  (1, 3, 14, 20),
  (1, 3, 16, 17),
  (1, 3, 16, 20),
  (1, 3, 17, 18),
  (1, 3, 17, 21),
  (1, 3, 18, 20),
  (1, 3, 20, 21),
  (1, 6, 0, 3),
  (1, 6, 0, 5),
  (1, 6, 0, 15),
  (1, 6, 0, 17),
  (1, 6, 1, 3),
  (1, 6, 1, 5),
  (1, 6, 1, 9),
  (1, 6, 1, 10),
  (1, 6, 1, 15),
  (1, 6, 1, 16),
  (1, 6, 1, 17),
  (1, 6, 1, 18)
]

def keysAtPart9 : Array (Key) := #[
  (1, 6, 1, 19),
  (1, 6, 1, 20),
  (1, 6, 1, 21),
  (1, 6, 2, 5),
  (1, 6, 2, 15),
  (1, 6, 2, 17),
  (1, 6, 3, 5),
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 3, 11),
  (1, 6, 3, 12),
  (1, 6, 3, 13),
  (1, 6, 3, 15),
  (1, 6, 3, 16),
  (1, 6, 3, 17),
  (1, 6, 3, 18),
  (1, 6, 3, 19),
  (1, 6, 3, 20),
  (1, 6, 3, 21),
  (1, 6, 5, 9)
]

def keysAtPart10 : Array (Key) := #[
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 5, 14),
  (1, 6, 5, 15),
  (1, 6, 5, 16),
  (1, 6, 5, 17),
  (1, 6, 5, 18),
  (1, 6, 5, 19),
  (1, 6, 5, 20),
  (1, 6, 5, 21),
  (1, 6, 9, 10),
  (1, 6, 9, 12),
  (1, 6, 9, 13),
  (1, 6, 9, 15),
  (1, 6, 9, 16),
  (1, 6, 9, 17),
  (1, 6, 9, 18),
  (1, 6, 9, 20)
]

def keysAtPart11 : Array (Key) := #[
  (1, 6, 10, 11),
  (1, 6, 10, 13),
  (1, 6, 10, 15),
  (1, 6, 10, 17),
  (1, 6, 10, 18),
  (1, 6, 10, 19),
  (1, 6, 10, 20),
  (1, 6, 11, 12),
  (1, 6, 11, 15),
  (1, 6, 11, 17),
  (1, 6, 11, 18),
  (1, 6, 12, 15),
  (1, 6, 12, 16),
  (1, 6, 12, 17),
  (1, 6, 12, 19),
  (1, 6, 12, 20),
  (1, 6, 12, 21),
  (1, 6, 13, 15),
  (1, 6, 13, 16),
  (1, 6, 13, 17)
]

def keysAtPart12 : Array (Key) := #[
  (1, 6, 13, 18),
  (1, 6, 13, 19),
  (1, 6, 13, 20),
  (1, 6, 13, 21),
  (1, 6, 14, 15),
  (1, 6, 14, 17),
  (1, 6, 15, 16),
  (1, 6, 15, 18),
  (1, 6, 15, 19),
  (1, 6, 15, 20),
  (1, 6, 15, 21),
  (1, 6, 16, 17),
  (1, 6, 16, 18),
  (1, 6, 16, 19),
  (1, 6, 17, 18),
  (1, 6, 17, 19),
  (1, 6, 17, 20),
  (1, 6, 17, 21),
  (1, 6, 18, 19),
  (1, 6, 18, 20)
]

def keysAtPart13 : Array (Key) := #[
  (1, 6, 19, 20),
  (1, 10, 2, 3),
  (1, 10, 2, 5),
  (1, 10, 2, 7),
  (1, 10, 2, 9),
  (1, 10, 2, 15),
  (1, 10, 2, 16),
  (1, 10, 2, 18),
  (1, 10, 2, 20),
  (1, 10, 2, 21),
  (1, 10, 3, 4),
  (1, 10, 3, 5),
  (1, 10, 3, 6),
  (1, 10, 3, 7),
  (1, 10, 3, 9),
  (1, 10, 3, 11),
  (1, 10, 3, 12),
  (1, 10, 3, 13),
  (1, 10, 3, 14),
  (1, 10, 3, 15)
]

def keysAtPart14 : Array (Key) := #[
  (1, 10, 3, 16),
  (1, 10, 3, 18),
  (1, 10, 3, 19),
  (1, 10, 3, 21),
  (1, 10, 4, 5),
  (1, 10, 4, 7),
  (1, 10, 4, 9),
  (1, 10, 4, 15),
  (1, 10, 4, 16),
  (1, 10, 4, 18),
  (1, 10, 4, 20),
  (1, 10, 4, 21),
  (1, 10, 5, 6),
  (1, 10, 5, 7),
  (1, 10, 5, 8),
  (1, 10, 5, 9),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 5, 14)
]

def keysAtPart15 : Array (Key) := #[
  (1, 10, 5, 15),
  (1, 10, 5, 18),
  (1, 10, 5, 19),
  (1, 10, 5, 20),
  (1, 10, 5, 21),
  (1, 10, 6, 7),
  (1, 10, 6, 9),
  (1, 10, 6, 15),
  (1, 10, 6, 16),
  (1, 10, 6, 18),
  (1, 10, 6, 20),
  (1, 10, 6, 21),
  (1, 10, 7, 8),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 7, 14),
  (1, 10, 7, 15),
  (1, 10, 7, 19),
  (1, 10, 7, 20)
]

def keysAtPart16 : Array (Key) := #[
  (1, 10, 8, 9),
  (1, 10, 8, 16),
  (1, 10, 8, 18),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 9, 14),
  (1, 10, 9, 15),
  (1, 10, 9, 16),
  (1, 10, 9, 19),
  (1, 10, 9, 20),
  (1, 10, 9, 21),
  (1, 10, 11, 12),
  (1, 10, 11, 15),
  (1, 10, 11, 16),
  (1, 10, 11, 18),
  (1, 10, 11, 19),
  (1, 10, 11, 21),
  (1, 10, 12, 13),
  (1, 10, 12, 15)
]

def keysAtPart17 : Array (Key) := #[
  (1, 10, 12, 16),
  (1, 10, 12, 18),
  (1, 10, 12, 20),
  (1, 10, 12, 21),
  (1, 10, 13, 15),
  (1, 10, 13, 16),
  (1, 10, 13, 18),
  (1, 10, 13, 19),
  (1, 10, 13, 21),
  (1, 10, 14, 15),
  (1, 10, 14, 16),
  (1, 10, 14, 18),
  (1, 10, 14, 20),
  (1, 10, 14, 21),
  (1, 10, 15, 16),
  (1, 10, 15, 18),
  (1, 10, 15, 19),
  (1, 10, 15, 21),
  (1, 10, 16, 18),
  (1, 10, 16, 19)
]

def keysAtPart18 : Array (Key) := #[
  (1, 10, 16, 20),
  (1, 10, 16, 21),
  (1, 10, 18, 19),
  (1, 10, 18, 20),
  (1, 10, 18, 21),
  (1, 10, 19, 20),
  (1, 10, 19, 21),
  (1, 13, 0, 4),
  (1, 13, 0, 5),
  (1, 13, 0, 6),
  (1, 13, 0, 7),
  (1, 13, 0, 8),
  (1, 13, 0, 9),
  (1, 13, 0, 10),
  (1, 13, 0, 11),
  (1, 13, 0, 12),
  (1, 13, 0, 14),
  (1, 13, 0, 15),
  (1, 13, 0, 16),
  (1, 13, 0, 17)
]

def keysAtPart19 : Array (Key) := #[
  (1, 13, 0, 18),
  (1, 13, 0, 19),
  (1, 13, 0, 20),
  (1, 13, 0, 21),
  (1, 13, 4, 5),
  (1, 13, 4, 7),
  (1, 13, 4, 9),
  (1, 13, 4, 11),
  (1, 13, 4, 12),
  (1, 13, 4, 15),
  (1, 13, 4, 16),
  (1, 13, 4, 18),
  (1, 13, 4, 19),
  (1, 13, 4, 21),
  (1, 13, 5, 6),
  (1, 13, 5, 8),
  (1, 13, 5, 9),
  (1, 13, 5, 10),
  (1, 13, 5, 11),
  (1, 13, 5, 14)
]

def keysAtPart20 : Array (Key) := #[
  (1, 13, 5, 15),
  (1, 13, 5, 17),
  (1, 13, 5, 18),
  (1, 13, 5, 20),
  (1, 13, 6, 7),
  (1, 13, 6, 9),
  (1, 13, 6, 12),
  (1, 13, 6, 15),
  (1, 13, 6, 16),
  (1, 13, 6, 18),
  (1, 13, 6, 21),
  (1, 13, 7, 8),
  (1, 13, 7, 9),
  (1, 13, 7, 10),
  (1, 13, 7, 11),
  (1, 13, 7, 14),
  (1, 13, 7, 15),
  (1, 13, 7, 17),
  (1, 13, 7, 18),
  (1, 13, 7, 20)
]

def keysAtPart21 : Array (Key) := #[
  (1, 13, 7, 21),
  (1, 13, 8, 9),
  (1, 13, 8, 12),
  (1, 13, 8, 15),
  (1, 13, 8, 16),
  (1, 13, 8, 18),
  (1, 13, 8, 21),
  (1, 13, 9, 10),
  (1, 13, 9, 11),
  (1, 13, 9, 12),
  (1, 13, 9, 14),
  (1, 13, 9, 15),
  (1, 13, 9, 17),
  (1, 13, 9, 20),
  (1, 13, 9, 21),
  (1, 13, 10, 12),
  (1, 13, 10, 15),
  (1, 13, 10, 16),
  (1, 13, 10, 18),
  (1, 13, 10, 21)
]

def keysAtPart22 : Array (Key) := #[
  (1, 13, 11, 12),
  (1, 13, 11, 14),
  (1, 13, 11, 15),
  (1, 13, 11, 16),
  (1, 13, 11, 18),
  (1, 13, 11, 21),
  (1, 13, 12, 14),
  (1, 13, 12, 15),
  (1, 13, 12, 17),
  (1, 13, 12, 20),
  (1, 13, 14, 15),
  (1, 13, 14, 16),
  (1, 13, 14, 18),
  (1, 13, 14, 19),
  (1, 13, 14, 21),
  (1, 13, 15, 16),
  (1, 13, 15, 17),
  (1, 13, 15, 18),
  (1, 13, 15, 20),
  (1, 13, 15, 21)
]

def keysAtPart23 : Array (Key) := #[
  (1, 13, 16, 17),
  (1, 13, 16, 18),
  (1, 13, 16, 20),
  (1, 13, 17, 18),
  (1, 13, 17, 21),
  (1, 13, 18, 20),
  (1, 13, 20, 21),
  (1, 15, 0, 6),
  (1, 15, 0, 8),
  (1, 15, 0, 10),
  (1, 15, 0, 17),
  (1, 15, 0, 20),
  (1, 15, 2, 6),
  (1, 15, 2, 8),
  (1, 15, 2, 17),
  (1, 15, 2, 20),
  (1, 15, 6, 7),
  (1, 15, 6, 9),
  (1, 15, 6, 11),
  (1, 15, 6, 12)
]

def keysAtPart24 : Array (Key) := #[
  (1, 15, 6, 14),
  (1, 15, 6, 16),
  (1, 15, 6, 18),
  (1, 15, 6, 19),
  (1, 15, 6, 21),
  (1, 15, 7, 8),
  (1, 15, 7, 17),
  (1, 15, 7, 20),
  (1, 15, 8, 9),
  (1, 15, 8, 11),
  (1, 15, 8, 12),
  (1, 15, 8, 14),
  (1, 15, 8, 16),
  (1, 15, 8, 18),
  (1, 15, 8, 19),
  (1, 15, 8, 21),
  (1, 15, 9, 17),
  (1, 15, 9, 20),
  (1, 15, 10, 21),
  (1, 15, 11, 17)
]

def keysAtPart25 : Array (Key) := #[
  (1, 15, 11, 20),
  (1, 15, 12, 17),
  (1, 15, 12, 20),
  (1, 15, 14, 17),
  (1, 15, 14, 20),
  (1, 15, 16, 17),
  (1, 15, 16, 20),
  (1, 15, 17, 18),
  (1, 15, 17, 19),
  (1, 15, 17, 21),
  (1, 15, 18, 20),
  (1, 15, 19, 20),
  (1, 15, 20, 21),
  (1, 20, 0, 1),
  (1, 20, 0, 3),
  (1, 20, 0, 5),
  (1, 20, 0, 7),
  (1, 20, 0, 13),
  (1, 20, 0, 15),
  (1, 20, 0, 17)
]

def keysAtPart26 : Array (Key) := #[
  (1, 20, 0, 18),
  (1, 20, 1, 2),
  (1, 20, 1, 4),
  (1, 20, 1, 5),
  (1, 20, 1, 6),
  (1, 20, 1, 7),
  (1, 20, 1, 12),
  (1, 20, 1, 14),
  (1, 20, 1, 16),
  (1, 20, 1, 17),
  (1, 20, 1, 18),
  (1, 20, 1, 19),
  (1, 20, 1, 21),
  (1, 20, 2, 3),
  (1, 20, 2, 5),
  (1, 20, 2, 7),
  (1, 20, 2, 13),
  (1, 20, 2, 15),
  (1, 20, 2, 17),
  (1, 20, 2, 18)
]

def keysAtPart27 : Array (Key) := #[
  (1, 20, 3, 4),
  (1, 20, 3, 5),
  (1, 20, 3, 6),
  (1, 20, 3, 7),
  (1, 20, 3, 12),
  (1, 20, 3, 14),
  (1, 20, 3, 16),
  (1, 20, 3, 17),
  (1, 20, 3, 18),
  (1, 20, 3, 19),
  (1, 20, 3, 21),
  (1, 20, 4, 5),
  (1, 20, 4, 7),
  (1, 20, 4, 13),
  (1, 20, 4, 15),
  (1, 20, 4, 17),
  (1, 20, 4, 18),
  (1, 20, 5, 6),
  (1, 20, 5, 7),
  (1, 20, 5, 11)
]

def keysAtPart28 : Array (Key) := #[
  (1, 20, 5, 12),
  (1, 20, 5, 13),
  (1, 20, 5, 14),
  (1, 20, 5, 15),
  (1, 20, 5, 16),
  (1, 20, 5, 17),
  (1, 20, 5, 18),
  (1, 20, 5, 19),
  (1, 20, 5, 21),
  (1, 20, 6, 7),
  (1, 20, 6, 13),
  (1, 20, 6, 15),
  (1, 20, 6, 17),
  (1, 20, 6, 18),
  (1, 20, 7, 11),
  (1, 20, 7, 12),
  (1, 20, 7, 13),
  (1, 20, 7, 14),
  (1, 20, 7, 15),
  (1, 20, 7, 16)
]

def keysAtPart29 : Array (Key) := #[
  (1, 20, 7, 19),
  (1, 20, 7, 21),
  (1, 20, 11, 17),
  (1, 20, 11, 18),
  (1, 20, 12, 13),
  (1, 20, 12, 15),
  (1, 20, 12, 17),
  (1, 20, 12, 18),
  (1, 20, 13, 14),
  (1, 20, 13, 16),
  (1, 20, 13, 17),
  (1, 20, 13, 18),
  (1, 20, 13, 19),
  (1, 20, 13, 21),
  (1, 20, 14, 15),
  (1, 20, 14, 17),
  (1, 20, 14, 18),
  (1, 20, 15, 16),
  (1, 20, 15, 17),
  (1, 20, 15, 18)
]

def keysAtPart30 : Array (Key) := #[
  (1, 20, 15, 19),
  (1, 20, 15, 21),
  (1, 20, 16, 17),
  (1, 20, 16, 18),
  (1, 20, 17, 19),
  (1, 20, 17, 21),
  (1, 20, 18, 19),
  (1, 20, 18, 21),
  (2, 2640469, 0, 0),
  (2, 3164501, 0, 0),
  (2, 3517099, 0, 0),
  (2, 4005795, 0, 0),
  (2, 3001013, 0, 0),
  (2, 3230293, 0, 0),
  (2, 2972341, 0, 0),
  (2, 4030383, 0, 0),
  (2, 2468525, 0, 0),
  (2, 2986667, 0, 0),
  (2, 2051, 0, 0),
  (2, 12291, 0, 0)
]

def keysAtPart31 : Array (Key) := #[
  (2, 4030351, 0, 0),
  (2, 2476725, 0, 0),
  (2, 3011261, 0, 0),
  (2, 2127959, 0, 0),
  (2, 2193503, 0, 0),
  (2, 3758421, 0, 0),
  (2, 2994851, 0, 0),
  (2, 2988717, 0, 0),
  (2, 2478781, 0, 0),
  (2, 2160655, 0, 0),
  (2, 2429613, 0, 0),
  (2, 2380373, 0, 0),
  (2, 2752127, 0, 0),
  (2, 2898435, 0, 0),
  (2, 3799423, 0, 0),
  (2, 63583, 0, 0),
  (2, 2752095, 0, 0),
  (2, 2964131, 0, 0),
  (2, 2996875, 0, 0),
  (2, 2709077, 0, 0)
]

def keysAtPart32 : Array (Key) := #[
  (2, 3014287, 0, 0),
  (2, 129151, 0, 0),
  (2, 3733855, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 320 then (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0)))) else (if i < 240 then (if i < 200 then (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0)) else (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0))) else (if i < 280 then (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0)) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0))))) else (if i < 480 then (if i < 400 then (if i < 360 then (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0)) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0))) else (if i < 440 then (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0)) else (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0)))) else (if i < 560 then (if i < 520 then (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else keysAtPart25[i-500]?.getD (3,0,0,0)) else (if i < 540 then keysAtPart26[i-520]?.getD (3,0,0,0) else keysAtPart27[i-540]?.getD (3,0,0,0))) else (if i < 600 then (if i < 580 then keysAtPart28[i-560]?.getD (3,0,0,0) else keysAtPart29[i-580]?.getD (3,0,0,0)) else (if i < 620 then keysAtPart30[i-600]?.getD (3,0,0,0) else (if i < 640 then keysAtPart31[i-620]?.getD (3,0,0,0) else keysAtPart32[i-640]?.getD (3,0,0,0)))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(97, 133), (104, 137), (612, 0)],
  [(643, 135), (630, 148), (99, 133), (114, 137), (612, 0)],
  [(644, 150), (107, 135), (141, 149), (630, 0)],
  [(645, 152), (100, 133), (115, 137), (147, 151), (612, 0)],
  [(10, 45), (24, 51), (41, 55), (56, 59), (67, 63), (76, 67), (84, 75), (85, 77), (86, 81), (87, 87), (616, 0)],
  [(1, 45), (18, 51), (28, 55), (29, 59), (30, 63), (31, 67), (32, 75), (33, 77), (34, 81), (35, 87), (616, 0)],
  [(390, 581), (408, 585), (424, 589), (437, 593), (443, 595), (451, 601), (460, 607), (462, 613), (626, 0)],
  [(647, 73), (648, 53), (52, 57), (64, 61), (74, 65), (83, 67), (94, 79), (96, 85), (617, 0)],
  [(38, 55), (59, 63), (62, 77), (63, 81), (616, 0)],
  [(647, 73), (648, 53), (50, 57), (62, 61), (72, 65), (78, 67), (91, 79), (92, 85), (617, 0)],
  [(7, 45), (22, 51), (39, 55), (54, 59), (65, 63), (70, 67), (71, 75), (72, 77), (73, 81), (74, 87), (616, 0)],
  [(388, 581), (422, 589), (435, 593), (440, 595), (446, 601), (448, 607), (449, 613), (626, 0)],
  [(393, 581), (439, 593), (445, 595), (454, 601), (464, 607), (466, 613), (626, 0)],
  [(386, 581), (428, 595), (430, 601), (432, 607), (433, 613), (626, 0)],
  [(101, 133), (116, 137), (124, 143), (138, 147), (148, 151), (153, 155), (156, 161), (157, 165), (158, 169), (159, 175), (621, 0)],
  [(376, 573), (399, 583), (415, 587), (430, 591), (441, 595), (446, 597), (450, 603), (451, 605), (452, 609), (453, 611), (454, 615), (627, 0)],
  [(103, 133), (118, 137), (128, 143), (140, 147), (150, 151), (155, 155), (161, 161), (163, 165), (166, 169), (167, 175), (621, 0)],
  [(657, 159), (659, 173), (105, 135), (119, 145), (121, 149), (122, 153), (126, 167), (127, 171), (630, 0)],
  [(97, 133), (104, 137), (105, 143), (106, 147), (107, 151), (108, 155), (109, 161), (110, 165), (111, 169), (112, 175), (621, 0)],
  [(657, 159), (659, 173), (661, 135), (145, 149), (152, 153), (630, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(657, 159), (659, 173), (661, 135), (660, 143), (662, 169), (646, 164), (144, 149), (151, 153), (630, 0)],
  [(647, 73), (648, 53), (653, 65), (3, 57), (5, 61), (13, 79), (16, 85), (617, 0)],
  [(647, 73), (648, 53), (8, 45), (23, 51), (40, 55), (55, 59), (66, 63), (75, 69), (77, 75), (78, 77), (80, 81), (81, 83), (83, 87), (622, 0)],
  [(174, 267), (187, 271), (199, 275), (212, 285), (213, 289), (214, 291), (215, 295), (216, 297), (217, 299), (218, 301), (219, 305), (608, 0)],
  [(666, 283), (169, 265), (183, 269), (201, 287), (204, 293), (206, 297), (210, 305), (211, 307), (620, 0)],
  [(285, 455), (286, 459), (289, 477), (290, 481), (291, 483), (610, 0)],
  [(647, 73), (648, 53), (653, 65), (610, 480), (665, 67), (365, 479), (617, 0)],
  [(666, 283), (269, 445), (291, 449), (311, 453), (353, 469), (641, 0)],
  [(666, 283), (267, 445), (289, 449), (309, 453), (351, 469), (641, 0)],
  [(305, 455), (306, 459), (669, 0)],
  [(666, 283), (264, 445), (286, 449), (326, 469), (641, 0)],
  [(666, 283), (668, 449), (670, 483), (671, 477), (672, 453), (673, 459), (669, 454), (263, 445), (316, 469), (641, 0)],
  [(674, 306), (182, 267), (198, 271), (211, 275), (236, 289), (243, 291), (250, 295), (613, 0)],
  [(658, 601), (388, 581), (422, 589), (435, 593), (448, 607), (449, 613), (633, 0)],
  [(658, 601), (386, 581), (432, 607), (433, 613), (633, 0)],
  [(520, 881), (530, 883), (539, 885), (548, 887), (556, 889), (566, 891), (573, 893), (583, 903), (587, 905), (591, 907), (596, 909), (599, 911), (603, 913), (606, 919), (607, 923), (632, 0)],
  [(519, 881), (529, 883), (538, 885), (547, 887), (555, 889), (565, 891), (572, 893), (582, 903), (586, 905), (590, 907), (595, 909), (598, 911), (602, 913), (604, 919), (605, 923), (632, 0)],
  [(181, 267), (197, 271), (210, 275), (226, 285), (235, 289), (242, 291), (249, 295), (256, 299), (259, 301), (260, 303), (613, 0)],
  [(98, 133), (113, 137), (119, 143), (130, 147), (131, 151), (132, 155), (133, 161), (134, 165), (135, 169), (136, 175), (621, 0)],
  [(102, 133), (117, 137), (126, 143), (139, 147), (149, 151), (154, 155), (160, 161), (162, 165), (164, 169), (165, 175), (621, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(666, 283), (680, 305), (681, 145), (682, 167), (170, 265), (184, 269), (228, 287), (231, 289), (244, 293), (246, 297), (248, 303), (250, 307), (615, 0)],
  [(261, 447), (262, 451), (263, 455), (264, 459), (267, 477), (610, 0)],
  [(666, 283), (680, 305), (284, 449), (292, 453), (623, 0)],
  [(272, 447), (292, 451), (305, 455), (306, 459), (309, 477), (610, 0)],
  [(666, 283), (680, 305), (684, 445), (686, 453), (685, 451), (623, 448), (270, 447), (668, 0)],
  [(666, 283), (680, 305), (265, 445), (287, 449), (307, 453), (623, 0)],
  [(666, 283), (680, 305), (688, 471), (687, 480), (268, 445), (290, 449), (310, 453), (623, 0)],
  [(689, 468), (278, 447), (299, 451), (316, 455), (326, 459), (349, 471), (351, 477), (352, 481), (610, 0)],
  [(666, 283), (680, 305), (690, 472), (266, 445), (288, 449), (308, 453), (350, 469), (623, 0)],
  [(666, 283), (680, 305), (691, 482), (269, 445), (283, 447), (291, 449), (311, 453), (353, 469), (357, 471), (635, 0)],
  [(276, 447), (297, 451), (314, 455), (324, 459), (332, 463), (338, 467), (339, 471), (340, 473), (341, 477), (342, 481), (343, 483), (610, 0)],
  [(647, 73), (648, 53), (653, 65), (693, 465), (51, 57), (63, 61), (80, 67), (93, 79), (95, 85), (617, 0)],
  [(647, 73), (648, 53), (653, 65), (693, 465), (46, 57), (53, 61), (55, 67), (57, 79), (58, 85), (617, 0)],
  [(16, 45), (26, 51), (44, 55), (58, 59), (69, 63), (82, 67), (89, 75), (92, 77), (95, 81), (96, 87), (616, 0)],
  [(25, 51), (68, 63), (88, 75), (616, 0)],
  [(647, 73), (648, 53), (653, 65), (693, 465), (696, 85), (694, 81), (664, 45), (697, 79), (617, 56), (20, 51), (47, 63), (49, 75), (616, 0)],
  [(336, 463), (347, 467), (365, 481), (610, 0)],
  [(693, 465), (699, 479), (650, 87), (652, 77), (664, 45), (695, 59), (698, 60), (21, 51), (61, 75), (651, 0)],
  [(666, 283), (680, 305), (681, 145), (682, 167), (693, 465), (696, 85), (675, 298), (171, 265), (178, 267), (185, 269), (229, 287), (233, 289), (239, 291), (245, 293), (257, 307), (615, 0)],
  [(680, 305), (701, 302), (180, 267), (234, 289), (241, 291), (255, 299), (608, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(702, 296), (177, 267), (232, 289), (238, 291), (251, 299), (253, 303), (613, 0)],
  [(680, 305), (693, 465), (696, 85), (703, 270), (194, 299), (196, 303), (675, 0)],
  [(680, 305), (693, 465), (704, 284), (175, 267), (188, 271), (220, 287), (221, 291), (223, 299), (678, 917), (679, 915), (634, 894), (516, 881), (525, 883), (535, 885), (543, 887), (552, 889), (558, 891), (569, 893), (574, 903), (575, 905), (576, 907), (577, 909), (578, 911), (579, 913), (580, 919), (581, 923), (632, 0)],
  [(680, 305), (693, 465), (696, 85), (705, 274), (200, 285), (207, 299), (209, 303), (675, 0)],
  [(680, 305), (706, 300), (179, 267), (195, 271), (208, 275), (224, 285), (230, 287), (240, 291), (252, 297), (254, 299), (258, 303), (631, 0)],
  [(176, 267), (192, 271), (205, 275), (222, 285), (237, 291), (247, 301), (683, 0)],
  [(647, 73), (648, 53), (653, 65), (693, 465), (696, 85), (708, 295), (665, 67), (703, 466), (315, 455), (325, 459), (346, 477), (347, 479), (348, 483), (617, 0)],
  [(647, 73), (648, 53), (653, 65), (693, 465), (696, 85), (709, 462), (313, 455), (323, 459), (335, 477), (336, 479), (337, 483), (617, 66), (652, 77), (694, 81), (695, 59), (23, 51), (40, 55), (66, 63), (75, 69), (77, 75), (81, 83), (622, 0)],
  [(3, 45), (20, 51), (36, 55), (46, 59), (47, 63), (48, 67), (49, 75), (50, 77), (51, 81), (52, 87), (616, 0)],
  [(313, 455), (323, 459), (335, 477), (337, 483), (700, 0)],
  [(680, 305), (693, 465), (696, 85), (711, 57), (712, 463), (675, 466), (315, 455), (325, 459), (346, 477), (348, 483), (700, 0)],
  [(647, 73), (648, 53), (666, 283), (680, 305), (711, 57), (710, 270), (168, 265), (172, 267), (189, 287), (190, 289), (193, 297), (194, 299), (196, 303), (198, 307), (713, 54), (19, 51), (42, 75), (611, 0)],
  [(13, 45), (25, 51), (43, 55), (57, 59), (68, 63), (79, 67), (88, 75), (91, 77), (93, 81), (94, 87), (616, 0)],
  [(5, 45), (21, 51), (53, 59), (60, 67), (61, 75), (64, 87), (651, 0)],
  [(708, 295), (711, 57), (715, 79), (716, 61), (263, 445), (285, 449), (305, 453), (312, 457), (315, 467), (316, 469), (318, 479), (319, 481), (706, 0)],
  [(320, 459), (322, 477), (700, 0)],
  [(708, 295), (711, 57), (715, 79), (716, 61), (267, 445), (289, 449), (309, 453), (346, 467), (351, 469), (362, 479), (363, 481), (707, 0)],
  [(680, 305), (708, 295), (678, 917), (639, 892), (679, 915), (524, 883), (542, 887), (557, 891), (569, 895), (570, 907), (571, 911), (609, 0)],
  [(528, 883), (546, 887), (564, 891), (579, 895), (589, 907), (597, 911), (602, 915), (603, 917), (625, 0)],
  [(680, 305), (708, 295), (721, 913), (517, 881), (536, 885), (553, 889), (570, 893), (584, 905), (588, 909), (592, 919), (593, 923), (639, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(532, 883), (550, 887), (568, 891), (581, 895), (593, 907), (601, 911), (605, 915), (607, 917), (625, 0)],
  [(647, 73), (648, 53), (8, 45), (23, 51), (40, 55), (55, 59), (66, 63), (75, 69), (77, 75), (78, 77), (80, 81), (81, 83), (83, 87), (622, 0)],
  [(647, 73), (648, 53), (653, 65), (693, 465), (696, 85), (711, 57), (715, 79), (716, 61), (724, 67), (275, 447), (296, 451), (313, 455), (323, 459), (333, 471), (334, 473), (335, 477), (336, 479), (337, 483), (617, 0)],
  [(647, 73), (648, 53), (653, 65), (693, 465), (696, 85), (711, 57), (715, 79), (716, 61), (724, 67), (699, 479), (617, 0)],
  [(708, 295), (711, 57), (715, 79), (716, 61), (725, 463), (264, 445), (286, 449), (306, 453), (320, 457), (325, 467), (326, 469), (329, 479), (330, 481), (706, 0)],
  [(725, 463), (2, 45), (19, 51), (37, 59), (42, 75), (45, 87), (717, 455), (727, 459), (726, 476), (322, 457), (719, 0)],
  [(680, 305), (693, 465), (708, 295), (721, 913), (723, 923), (725, 463), (175, 267), (188, 271), (220, 287), (221, 291), (223, 299), (678, 917), (679, 915), (634, 894), (516, 881), (535, 885), (552, 889), (569, 893), (575, 905), (577, 909), (580, 919), (639, 0)],
  [(666, 283), (680, 305), (681, 145), (682, 167), (171, 265), (178, 267), (185, 269), (194, 271), (207, 275), (223, 285), (229, 287), (233, 289), (239, 291), (245, 293), (251, 297), (254, 301), (255, 303), (257, 307), (615, 0)],
  [(680, 305), (708, 295), (730, 299), (234, 289), (253, 297), (608, 0)],
  [(693, 465), (708, 295), (725, 463), (730, 299), (731, 303), (613, 288), (690, 296), (232, 0)],
  [(693, 465), (708, 295), (725, 463), (730, 299), (177, 297), (180, 303), (690, 0)],
  [(693, 465), (708, 295), (725, 463), (730, 299), (733, 267), (732, 290), (238, 297), (241, 303), (690, 0)],
  [(680, 305), (693, 465), (696, 85), (711, 57), (715, 79), (716, 61), (725, 463), (730, 299), (734, 270), (196, 303), (198, 307), (674, 0)],
  [(647, 73), (648, 53), (653, 65), (693, 465), (696, 85), (711, 57), (715, 79), (716, 61), (724, 67), (315, 455), (325, 459), (346, 477), (617, 0)],
  [(647, 73), (648, 53), (653, 65), (696, 85), (711, 57), (715, 79), (716, 61), (725, 463), (0, 51), (2, 55), (4, 59), (6, 63), (9, 69), (11, 75), (12, 77), (14, 81), (15, 83), (17, 87), (618, 0)],
  [(263, 445), (285, 449), (312, 457), (316, 469), (319, 481), (729, 0)],
  [(693, 465), (696, 85), (711, 57), (715, 79), (716, 61), (725, 463), (282, 447), (302, 451), (318, 455), (329, 459), (347, 467), (356, 471), (359, 473), (362, 477), (366, 483), (669, 0)],
  [(647, 73), (648, 53), (653, 65), (693, 465), (696, 85), (711, 57), (715, 79), (716, 61), (724, 67), (739, 479), (728, 55), (617, 458), (736, 467), (718, 457), (264, 445), (286, 449), (306, 453), (326, 469), (330, 481), (735, 284), (729, 0)],
  [(724, 67), (739, 479), (728, 55), (740, 476), (736, 467), (718, 457), (267, 445), (289, 449), (309, 453), (351, 469), (363, 481), (735, 284), (729, 0)],
  [(739, 479), (741, 454), (736, 467), (305, 453), (735, 284), (738, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(680, 305), (693, 465), (696, 85), (711, 57), (715, 79), (716, 61), (725, 463), (730, 299), (739, 479), (742, 274), (736, 467), (200, 285), (209, 303), (211, 307), (674, 0)],
  [(680, 305), (708, 295), (730, 299), (179, 267), (195, 271), (208, 275), (224, 285), (230, 287), (240, 291), (252, 297), (258, 303), (631, 0)],
  [(647, 73), (648, 53), (666, 283), (680, 305), (711, 57), (715, 79), (744, 301), (27, 51), (90, 75), (611, 0)],
  [(680, 305), (721, 913), (723, 923), (730, 299), (744, 301), (525, 883), (543, 887), (558, 891), (574, 903), (578, 911), (632, 0)],
  [(99, 133), (114, 137), (121, 143), (137, 147), (141, 151), (142, 155), (143, 161), (144, 165), (145, 169), (146, 175), (621, 0)],
  [(367, 573), (384, 583), (385, 587), (386, 591), (387, 595), (388, 597), (389, 603), (390, 605), (391, 609), (392, 611), (393, 615), (627, 0)],
  [(658, 601), (693, 465), (748, 581), (628, 572), (369, 585), (371, 589), (373, 593), (374, 595), (379, 607), (381, 611), (382, 613), (619, 0)],
  [(744, 301), (274, 447), (295, 451), (327, 471), (328, 473), (331, 483), (743, 0)],
  [(744, 301), (281, 447), (301, 451), (355, 471), (358, 473), (364, 483), (743, 0)],
  [(658, 601), (693, 465), (725, 463), (739, 479), (744, 301), (748, 581), (750, 459), (751, 477), (402, 583), (418, 587), (425, 589), (438, 593), (457, 603), (461, 605), (463, 607), (465, 613), (743, 446), (633, 466), (277, 0)],
  [(658, 601), (693, 465), (739, 479), (744, 301), (748, 581), (750, 459), (751, 477), (743, 446), (273, 455), (277, 467), (649, 605), (656, 591), (628, 586), (414, 595), (417, 607), (419, 613), (626, 0)],
  [(658, 601), (748, 581), (371, 573), (411, 587), (421, 591), (628, 0)],
  [(658, 601), (693, 465), (739, 479), (744, 301), (748, 581), (750, 459), (751, 477), (752, 609), (743, 446), (273, 455), (277, 467), (649, 605), (754, 589), (753, 592), (413, 587), (427, 591), (628, 0)],
  [(658, 601), (748, 581), (369, 573), (394, 583), (404, 587), (405, 591), (406, 597), (407, 603), (408, 605), (409, 609), (410, 615), (628, 0)],
  [(693, 465), (739, 479), (744, 301), (750, 459), (751, 477), (743, 446), (273, 455), (277, 467), (649, 605), (756, 585), (654, 597), (749, 586), (754, 589), (370, 573), (413, 593), (753, 0)],
  [(658, 601), (693, 465), (739, 479), (744, 301), (748, 581), (750, 459), (751, 477), (394, 585), (395, 589), (397, 593), (398, 595), (401, 607), (403, 613), (743, 446), (273, 455), (277, 467), (626, 0)],
  [(658, 601), (693, 465), (739, 479), (744, 301), (748, 581), (750, 459), (751, 477), (758, 583), (743, 446), (273, 455), (277, 467), (756, 585), (655, 615), (757, 602), (436, 593), (442, 595), (456, 607), (458, 613), (626, 0)],
  [(658, 601), (748, 581), (371, 573), (395, 583), (411, 587), (421, 591), (422, 597), (423, 603), (424, 605), (425, 609), (426, 615), (628, 0)],
  [(372, 573), (396, 583), (405, 585), (428, 595), (429, 597), (431, 603), (434, 615), (755, 0)],
  [(744, 301), (761, 591), (743, 446), (277, 467), (756, 585), (760, 589), (759, 608), (444, 595), (752, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(658, 601), (693, 465), (725, 463), (739, 479), (748, 581), (750, 459), (751, 477), (402, 583), (409, 585), (418, 587), (425, 589), (438, 593), (457, 603), (461, 605), (463, 607), (465, 613), (633, 0)],
  [(693, 465), (725, 463), (739, 479), (750, 459), (751, 477), (756, 585), (763, 609), (676, 597), (749, 0)],
  [(658, 601), (693, 465), (725, 463), (739, 479), (748, 581), (750, 459), (751, 477), (762, 470), (317, 455), (344, 467), (756, 585), (760, 589), (764, 586), (417, 607), (419, 613), (637, 0)],
  [(658, 601), (693, 465), (725, 463), (739, 479), (748, 581), (750, 459), (751, 477), (762, 470), (765, 614), (344, 467), (410, 585), (420, 587), (426, 589), (464, 607), (466, 613), (633, 0)],
  [(658, 601), (693, 465), (725, 463), (739, 479), (748, 581), (750, 459), (751, 477), (408, 585), (424, 589), (437, 593), (455, 603), (460, 607), (462, 613), (762, 470), (317, 455), (344, 467), (637, 0)],
  [(693, 465), (725, 463), (739, 479), (750, 459), (751, 477), (762, 470), (767, 605), (344, 467), (766, 590), (756, 585), (760, 589), (677, 0)],
  [(658, 601), (693, 465), (725, 463), (739, 479), (748, 581), (750, 459), (751, 477), (394, 585), (395, 589), (397, 593), (400, 603), (401, 607), (403, 613), (758, 470), (317, 455), (344, 467), (637, 0)],
  [(767, 605), (769, 583), (766, 590), (768, 586), (412, 0)],
  [(762, 470), (767, 605), (769, 583), (770, 592), (344, 467), (413, 587), (427, 591), (439, 615), (764, 0)],
  [(681, 145), (682, 167), (744, 301), (173, 267), (186, 271), (200, 285), (202, 289), (203, 291), (209, 303), (667, 0)],
  [(516, 881), (535, 885), (552, 889), (569, 893), (575, 905), (576, 907), (577, 909), (580, 919), (746, 0)],
  [(693, 465), (721, 913), (725, 463), (739, 479), (773, 895), (266, 445), (280, 447), (288, 449), (308, 453), (321, 457), (345, 467), (350, 469), (354, 471), (360, 481), (361, 483), (642, 0)],
  [(271, 451), (279, 471), (280, 473), (283, 483), (762, 0)],
  [(680, 305), (721, 913), (723, 923), (730, 299), (744, 301), (519, 881), (529, 883), (538, 885), (547, 887), (555, 889), (565, 891), (572, 893), (582, 903), (586, 905), (590, 907), (595, 909), (598, 911), (604, 919), (632, 0)],
  [(693, 465), (721, 913), (725, 463), (739, 479), (744, 301), (773, 895), (775, 447), (776, 915), (774, 473), (743, 450), (262, 445), (284, 449), (292, 453), (294, 457), (298, 467), (299, 469), (303, 481), (642, 0)],
  [(680, 305), (721, 913), (723, 923), (730, 299), (744, 301), (520, 881), (530, 883), (539, 885), (548, 887), (556, 889), (566, 891), (573, 893), (583, 903), (587, 905), (591, 907), (596, 909), (599, 911), (606, 919), (632, 0)],
  [(368, 583), (370, 587), (372, 591), (375, 597), (377, 603), (378, 605), (380, 609), (383, 615), (749, 0)],
  [(680, 305), (693, 465), (696, 85), (711, 57), (715, 79), (716, 61), (725, 463), (730, 299), (744, 301), (775, 447), (221, 285), (241, 303), (243, 307), (674, 0)],
  [(744, 301), (180, 267), (196, 271), (209, 275), (225, 285), (241, 291), (731, 0)],
  [(680, 305), (708, 295), (730, 299), (744, 301), (781, 303), (613, 288), (227, 287), (232, 297), (631, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(647, 73), (648, 53), (653, 65), (693, 465), (696, 85), (711, 57), (715, 79), (716, 61), (724, 67), (739, 479), (750, 459), (751, 477), (775, 447), (298, 451), (315, 455), (344, 471), (345, 473), (348, 483), (617, 0)],
  [(693, 465), (708, 295), (725, 463), (730, 299), (744, 301), (781, 303), (783, 467), (782, 266), (177, 297), (182, 307), (692, 0)],
  [(666, 283), (680, 305), (693, 465), (715, 79), (716, 61), (724, 67), (725, 463), (730, 299), (737, 45), (744, 301), (775, 447), (781, 303), (783, 467), (714, 450), (262, 445), (284, 449), (292, 453), (299, 469), (635, 0)],
  [(666, 283), (680, 305), (693, 465), (708, 295), (725, 463), (730, 299), (744, 301), (775, 447), (781, 303), (783, 467), (785, 470), (265, 445), (287, 449), (307, 453), (349, 469), (357, 483), (624, 0)],
  [(666, 283), (680, 305), (693, 465), (725, 463), (730, 299), (744, 301), (775, 447), (781, 303), (783, 467), (784, 270), (168, 265), (172, 267), (189, 287), (190, 289), (193, 297), (198, 307), (745, 87), (786, 472), (266, 445), (288, 449), (308, 453), (350, 469), (354, 471), (635, 0)],
  [(470, 661), (474, 665), (486, 675), (496, 679), (499, 683), (501, 685), (503, 689), (505, 693), (507, 697), (508, 699), (509, 703), (614, 0)],
  [(693, 465), (725, 463), (775, 447), (783, 467), (788, 695), (266, 445), (350, 469), (354, 471), (361, 483), (629, 0)],
  [(680, 305), (693, 465), (725, 463), (730, 299), (744, 301), (775, 447), (781, 303), (783, 467), (304, 451), (670, 306), (780, 291), (211, 275), (787, 0)],
  [(693, 465), (708, 295), (725, 463), (730, 299), (744, 301), (781, 303), (783, 467), (787, 290), (191, 271), (238, 297), (243, 307), (692, 0)],
  [(467, 661), (472, 665), (476, 675), (477, 679), (478, 683), (479, 685), (480, 689), (481, 693), (482, 697), (483, 699), (484, 703), (614, 0)],
  [(693, 465), (725, 463), (739, 479), (744, 301), (750, 459), (751, 477), (775, 447), (783, 467), (788, 695), (792, 673), (790, 483), (638, 454), (743, 450), (293, 0)],
  [(657, 159), (659, 173), (661, 135), (681, 145), (682, 167), (747, 149), (783, 467), (792, 673), (495, 677), (498, 681), (512, 701), (791, 274), (779, 573), (789, 473), (772, 142), (793, 470), (122, 153), (123, 155), (125, 161), (127, 171), (300, 451), (357, 483), (763, 609), (767, 605), (769, 583), (771, 602), (416, 587), (431, 591), (447, 597), (459, 615), (630, 0)],
  [(657, 159), (659, 173), (661, 135), (681, 145), (682, 167), (747, 149), (783, 467), (792, 673), (791, 274), (794, 703), (779, 573), (772, 142), (614, 660), (122, 153), (123, 155), (125, 161), (127, 171), (468, 677), (469, 681), (471, 701), (789, 473), (793, 470), (300, 451), (357, 483), (763, 609), (767, 605), (769, 583), (771, 602), (416, 587), (431, 591), (447, 597), (459, 615), (630, 0)],
  [(681, 145), (682, 167), (783, 467), (300, 451), (354, 473), (357, 483), (779, 573), (763, 609), (767, 605), (769, 583), (771, 602), (416, 587), (431, 591), (447, 597), (459, 615), (663, 0)],
  [(357, 471), (361, 473), (790, 0)],
  [(721, 913), (723, 923), (773, 895), (778, 917), (788, 695), (792, 673), (494, 677), (511, 701), (640, 0)],
  [(475, 665), (487, 675), (497, 679), (500, 683), (502, 685), (504, 689), (506, 693), (510, 697), (511, 699), (795, 0)],
  [(721, 913), (723, 923), (773, 895), (778, 917), (788, 695), (792, 673), (791, 274), (797, 483), (799, 701), (772, 142), (120, 147), (123, 155), (125, 161), (127, 171), (129, 175), (796, 471), (777, 890), (515, 881), (523, 883), (534, 885), (541, 887), (559, 903), (560, 905), (561, 907), (562, 909), (563, 911), (567, 919), (640, 676), (798, 699), (473, 665), (485, 675), (488, 679), (489, 683), (490, 685), (491, 689), (492, 693), (493, 697), (795, 0)],
  [(773, 895), (776, 915), (778, 917), (527, 883), (545, 887), (562, 891), (588, 907), (594, 911), (625, 0)],
  [(773, 895), (776, 915), (778, 917), (521, 883), (533, 887), (534, 891), (536, 907), (537, 911), (625, 0)]
]

def hintsAtPart8 : Array (List (ℕ × ℕ)) := #[
  [(680, 305), (721, 913), (723, 923), (730, 299), (744, 301), (800, 284), (801, 909), (802, 885), (515, 881), (523, 883), (541, 887), (551, 889), (557, 893), (559, 903), (560, 905), (561, 907), (563, 911), (567, 919), (200, 275), (636, 0)],
  [(773, 895), (776, 915), (778, 917), (803, 891), (522, 883), (540, 887), (553, 907), (554, 911), (625, 0)],
  [(680, 305), (708, 295), (721, 913), (723, 923), (730, 299), (744, 301), (800, 284), (801, 909), (802, 885), (804, 889), (514, 881), (542, 893), (544, 905), (549, 919), (175, 267), (188, 271), (200, 275), (220, 287), (221, 291), (639, 0)],
  [(773, 895), (776, 915), (778, 917), (803, 891), (805, 887), (526, 883), (584, 907), (585, 911), (625, 0)],
  [(680, 305), (708, 295), (721, 913), (723, 923), (730, 299), (744, 301), (800, 284), (801, 909), (802, 885), (804, 889), (806, 905), (518, 881), (571, 893), (600, 919), (175, 267), (188, 271), (200, 275), (220, 287), (221, 291), (639, 0)],
  [(721, 913), (723, 923), (730, 299), (744, 301), (773, 895), (776, 915), (778, 917), (800, 284), (801, 909), (802, 885), (803, 891), (804, 889), (805, 887), (806, 905), (807, 911), (175, 267), (188, 271), (200, 275), (220, 287), (221, 291), (722, 907), (625, 882), (513, 881), (531, 919), (720, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 723 then (if i < 683 then (if i < 663 then hintsAtPart0[i-643]?.getD [] else hintsAtPart1[i-663]?.getD []) else (if i < 703 then hintsAtPart2[i-683]?.getD [] else hintsAtPart3[i-703]?.getD [])) else (if i < 763 then (if i < 743 then hintsAtPart4[i-723]?.getD [] else hintsAtPart5[i-743]?.getD []) else (if i < 783 then hintsAtPart6[i-763]?.getD [] else (if i < 803 then hintsAtPart7[i-783]?.getD [] else hintsAtPart8[i-803]?.getD []))))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (643+i)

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
theorem allSeedsChunk640 : (List.range' 640 3).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 643) : testSeed i = true := by
  have partition : List.range 643 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 16) ++ (List.range' 624 16) ++ (List.range' 640 3) := by decide +kernel
  have all : (List.range 643).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576, allSeedsChunk592, allSeedsChunk608, allSeedsChunk624, allSeedsChunk640]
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
theorem allRupChunk156 : (List.range' 156 10).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 166) : testRup i = true := by
  have partition : List.range 166 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 12) ++ (List.range' 156 10) := by decide +kernel
  have all : (List.range 166).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144, allRupChunk156]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 643 808 allSeeds
  · intro j lo hi
    have check := allRup (j-643) (by omega)
    have e : 643+(j-643) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29286_aux

theorem PEqualNP.Outside.L_lib_29286 :
    let N : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [4, 15], [5, 6], [16, 17], [7, 8], [8, 18], [19, 20], [10, 21], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5], [6, 7, 17], [6, 7], [8, 9], [9, 10, 20], [9, 10], [0, 10]]
    ∀ M : List (List ℕ), M.length = 22 →
      (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 17 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29286_aux.verified M hM
