import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29910_aux
def base : List (List ℕ) := [[1, 7], [2, 3], [3, 4], [4, 10], [5, 12], [0, 6], [0, 13], [1, 8], [2, 9], [1, 2], [4, 11], [4, 5], [5, 6], [0, 14], [0, 1]]
def n : ℕ := 15
def s : ℕ := 4
def t : ℕ := 8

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
  [5, 11],
  [5, 19],
  [5, 21],
  [5, 23],
  [5, 25],
  [5, 27],
  [5, 29],
  [7, 9],
  [7, 13],
  [7, 17],
  [7, 19],
  [7, 25],
  [7, 27],
  [7, 29],
  [9, 11],
  [9, 17],
  [9, 19],
  [9, 21]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [9, 23],
  [11, 13],
  [11, 17],
  [11, 19],
  [11, 25],
  [11, 27],
  [11, 29],
  [13, 17],
  [13, 21],
  [13, 23],
  [17, 21],
  [17, 23],
  [17, 25],
  [17, 27],
  [17, 29],
  [19, 21],
  [19, 23],
  [19, 25],
  [19, 27],
  [19, 29]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [21, 25],
  [21, 27],
  [21, 29],
  [23, 25],
  [23, 27],
  [23, 29],
  [25, 27],
  [25, 29],
  [31, 39],
  [31, 41],
  [31, 43],
  [31, 45],
  [31, 47],
  [31, 49],
  [31, 51],
  [31, 53],
  [31, 55],
  [31, 57],
  [31, 59],
  [39, 41]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [39, 45],
  [39, 47],
  [39, 49],
  [39, 51],
  [39, 53],
  [41, 43],
  [41, 45],
  [41, 47],
  [41, 49],
  [41, 51],
  [41, 53],
  [41, 55],
  [41, 57],
  [41, 59],
  [43, 45],
  [43, 47],
  [43, 49],
  [43, 51],
  [43, 53],
  [45, 47]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [45, 49],
  [45, 51],
  [45, 53],
  [45, 55],
  [45, 57],
  [45, 59],
  [47, 49],
  [47, 51],
  [47, 53],
  [47, 55],
  [47, 57],
  [47, 59],
  [49, 51],
  [49, 53],
  [49, 55],
  [51, 53],
  [51, 55],
  [51, 57],
  [51, 59],
  [53, 55]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [53, 57],
  [53, 59],
  [61, 63],
  [61, 73],
  [61, 85],
  [61, 87],
  [61, 89],
  [63, 71],
  [63, 73],
  [63, 75],
  [63, 79],
  [63, 81],
  [63, 83],
  [63, 85],
  [63, 87],
  [63, 89],
  [71, 73],
  [71, 85],
  [71, 87],
  [71, 89]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [73, 75],
  [73, 79],
  [73, 81],
  [73, 83],
  [73, 85],
  [73, 87],
  [73, 89],
  [75, 85],
  [75, 87],
  [75, 89],
  [79, 85],
  [79, 87],
  [79, 89],
  [81, 85],
  [81, 87],
  [81, 89],
  [83, 85],
  [83, 87],
  [83, 89],
  [85, 87]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [85, 89],
  [87, 89],
  [91, 93],
  [91, 103],
  [91, 115],
  [91, 117],
  [91, 119],
  [93, 95],
  [93, 101],
  [93, 105],
  [93, 113],
  [95, 103],
  [95, 115],
  [95, 117],
  [95, 119],
  [101, 103],
  [101, 115],
  [101, 117],
  [101, 119],
  [103, 105]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [103, 113],
  [105, 115],
  [105, 117],
  [105, 119],
  [113, 115],
  [113, 117],
  [113, 119],
  [153, 155],
  [153, 157],
  [153, 159],
  [153, 165],
  [153, 167],
  [153, 169],
  [153, 175],
  [153, 177],
  [153, 179],
  [155, 157],
  [155, 159],
  [155, 165],
  [155, 167]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [155, 169],
  [155, 171],
  [155, 173],
  [155, 175],
  [155, 177],
  [155, 179],
  [157, 165],
  [157, 167],
  [157, 169],
  [157, 175],
  [157, 177],
  [157, 179],
  [159, 165],
  [159, 167],
  [159, 169],
  [159, 175],
  [159, 177],
  [159, 179],
  [165, 167],
  [165, 169]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [165, 175],
  [165, 177],
  [165, 179],
  [167, 169],
  [167, 175],
  [167, 177],
  [167, 179],
  [169, 175],
  [169, 179],
  [171, 175],
  [173, 175],
  [175, 177],
  [175, 179],
  [183, 185],
  [183, 189],
  [183, 195],
  [183, 197],
  [183, 205],
  [185, 187],
  [185, 191]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [185, 199],
  [185, 201],
  [185, 203],
  [185, 209],
  [187, 189],
  [187, 195],
  [187, 197],
  [187, 205],
  [189, 191],
  [189, 195],
  [189, 197],
  [189, 199],
  [189, 201],
  [189, 203],
  [189, 209],
  [191, 195],
  [191, 197],
  [191, 205],
  [195, 201],
  [195, 203]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [195, 205],
  [195, 209],
  [197, 201],
  [197, 203],
  [197, 205],
  [197, 209],
  [199, 205],
  [201, 205],
  [203, 205],
  [205, 209],
  [215, 217],
  [215, 221],
  [215, 223],
  [215, 229],
  [215, 231],
  [215, 233],
  [215, 235],
  [215, 237],
  [215, 239],
  [217, 223]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [217, 229],
  [217, 235],
  [217, 237],
  [217, 239],
  [221, 223],
  [221, 229],
  [221, 235],
  [221, 237],
  [221, 239],
  [223, 229],
  [223, 231],
  [223, 233],
  [229, 231],
  [229, 233],
  [229, 235],
  [229, 237],
  [229, 239],
  [231, 235],
  [231, 237],
  [231, 239]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [233, 235],
  [233, 237],
  [233, 239],
  [271, 279],
  [271, 283],
  [271, 295],
  [271, 297],
  [271, 299],
  [277, 279],
  [277, 283],
  [277, 295],
  [277, 297],
  [277, 299],
  [279, 281],
  [279, 283],
  [279, 285],
  [279, 287],
  [279, 291],
  [279, 293],
  [279, 295]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [279, 297],
  [279, 299],
  [281, 283],
  [281, 295],
  [281, 297],
  [281, 299],
  [283, 285],
  [283, 287],
  [283, 291],
  [283, 293],
  [283, 295],
  [285, 295],
  [285, 297],
  [285, 299],
  [287, 295],
  [287, 297],
  [287, 299],
  [291, 295],
  [291, 297],
  [291, 299]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [293, 295],
  [293, 297],
  [293, 299],
  [295, 297],
  [295, 299],
  [301, 303],
  [301, 311],
  [301, 313],
  [301, 325],
  [301, 327],
  [301, 329],
  [303, 305],
  [303, 311],
  [303, 313],
  [303, 315],
  [303, 325],
  [305, 313],
  [305, 325],
  [305, 327],
  [305, 329]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [311, 313],
  [311, 315],
  [311, 325],
  [311, 327],
  [311, 329],
  [313, 315],
  [313, 329],
  [315, 325],
  [315, 327],
  [315, 329],
  [325, 329],
  [331, 333],
  [331, 335],
  [331, 343],
  [331, 355],
  [331, 357],
  [331, 359],
  [333, 335],
  [333, 345],
  [333, 355]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [335, 337],
  [335, 343],
  [335, 349],
  [335, 355],
  [335, 357],
  [335, 359],
  [337, 355],
  [343, 345],
  [343, 355],
  [345, 355],
  [345, 357],
  [345, 359],
  [355, 357],
  [355, 359],
  [361, 363],
  [361, 367],
  [361, 369],
  [361, 381],
  [361, 383],
  [361, 387]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [363, 367],
  [363, 369],
  [363, 379],
  [363, 381],
  [363, 383],
  [363, 387],
  [363, 389],
  [367, 375],
  [367, 377],
  [367, 379],
  [367, 381],
  [367, 383],
  [367, 387],
  [367, 389],
  [369, 375],
  [369, 377],
  [369, 379],
  [369, 381],
  [369, 383],
  [369, 387]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [369, 389],
  [377, 387],
  [379, 387],
  [381, 387],
  [381, 389],
  [383, 387],
  [383, 389],
  [387, 389],
  [393, 395],
  [393, 405],
  [393, 407],
  [393, 409],
  [393, 415],
  [395, 397],
  [395, 401],
  [395, 405],
  [395, 407],
  [395, 409],
  [395, 411],
  [395, 413]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [397, 405],
  [397, 407],
  [397, 409],
  [397, 415],
  [399, 405],
  [399, 407],
  [399, 409],
  [401, 405],
  [401, 407],
  [401, 409],
  [401, 415],
  [405, 411],
  [405, 413],
  [407, 411],
  [407, 413],
  [409, 411],
  [409, 413],
  [411, 415],
  [413, 415],
  [425, 427]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [425, 431],
  [425, 435],
  [425, 437],
  [425, 439],
  [425, 441],
  [425, 443],
  [427, 431],
  [427, 435],
  [427, 437],
  [427, 439],
  [427, 441],
  [427, 443],
  [429, 431],
  [429, 435],
  [429, 437],
  [429, 441],
  [429, 443],
  [431, 433],
  [431, 435],
  [431, 437]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [431, 439],
  [431, 441],
  [431, 443],
  [431, 445],
  [431, 447],
  [433, 441],
  [433, 443],
  [435, 437],
  [435, 439],
  [435, 441],
  [435, 443],
  [435, 445],
  [437, 439],
  [437, 441],
  [437, 443],
  [437, 445],
  [439, 441],
  [439, 443],
  [439, 445],
  [441, 445]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [441, 447],
  [443, 445],
  [443, 447],
  [62, 72, 84, 86, 88],
  [426, 430, 434, 436, 438, 440, 442],
  [278, 282, 294, 296, 298],
  [6, 10, 16, 18, 20, 22, 26, 28, 154, 158, 174],
  [40, 44, 46, 48, 50, 52, 152, 158, 174, 176, 178],
  [4, 6, 10, 16, 18, 20, 22, 158, 174, 176, 178],
  [62, 70, 80, 82, 84, 88, 154, 164, 166, 168, 176],
  [38, 42, 54, 56, 58, 430, 434, 436, 438, 440, 442],
  [30, 40, 44, 46, 48, 50, 52],
  [182, 186, 190, 194, 196, 198, 200, 202, 208],
  [62, 70, 78, 80, 82, 86, 88, 154, 164, 166, 174],
  [8, 12, 24, 26, 28, 30, 40, 46, 48, 50, 52],
  [4, 12, 16, 18, 24, 26, 28, 60, 70, 80, 82],
  [30, 40, 44, 46, 48, 50, 302, 312, 324, 326, 328],
  [152, 156, 164, 166, 168, 170, 174, 176, 178, 304, 310],
  [60, 70, 74, 80, 82, 214, 222, 228, 234, 236, 238],
  [62, 70, 72, 80, 82, 86, 88, 362, 366, 368, 380, 382, 386, 388]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [360, 362, 366, 374, 376, 378, 380, 382, 386, 388],
  [30, 40, 44, 46, 48, 52, 92, 102, 114, 116, 118],
  [60, 62, 70, 74, 78, 80, 82, 426, 428, 430, 434, 438, 440, 442],
  [6, 8, 10, 20, 22, 26, 28, 62, 70, 74, 80, 82, 86, 88, 154, 166, 168, 174],
  [90, 94, 100, 104, 112, 216, 222, 228, 234, 236, 238],
  [154, 158, 164, 174, 176, 178, 216, 220, 228, 230, 232],
  [392, 396, 400, 404, 406, 408, 410, 412],
  [70, 80, 82, 84, 152, 154, 164, 166, 168, 176, 178],
  [152, 156, 164, 166, 168, 170, 172, 176, 178, 334, 354],
  [38, 42, 50, 52, 54, 56, 58, 430, 434, 436, 438],
  [152, 156, 164, 166, 168, 170, 172, 174, 176, 178, 334],
  [30, 40, 44, 46, 50, 52],
  [4, 16, 60, 70, 72, 78, 80, 82, 84, 86, 88, 284, 286],
  [164, 166, 168, 176, 178, 276, 278, 280, 290, 292, 294],
  [60, 62, 70, 80, 82, 88, 392, 396, 398, 400, 410, 412],
  [60, 62, 70, 80, 82, 86, 88, 182, 186, 188, 190, 200, 202, 208],
  [70, 72, 80, 82, 84, 86, 88, 424, 434, 436, 438],
  [158, 164, 168, 174, 176, 178, 214, 216, 220, 230, 232, 276, 280, 286, 290, 292],
  [62, 70, 78, 80, 82, 84, 154, 164, 166, 176, 178],
  [270, 276, 278, 280, 290, 292, 424, 426, 428, 430, 440, 442]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [270, 276, 280, 284, 286, 290, 292, 424, 426, 430, 434, 436, 440, 442],
  [152, 154, 156, 164, 166, 170, 172, 176, 178, 270, 276, 282, 284, 286, 290, 292, 296, 298, 348, 354],
  [60, 62, 70, 78, 80, 82, 426, 428, 430, 438, 440, 442],
  [60, 70, 74, 78, 80, 82, 214, 222, 234, 236, 238, 282, 286, 294, 296, 298],
  [62, 70, 72, 78, 80, 82, 88, 184, 194, 196, 204, 362, 366, 368, 378, 380, 382, 388],
  [60, 62, 70, 72, 86, 88, 330, 332, 336, 342, 356, 358, 360, 362, 366, 368, 386, 388],
  [6, 8, 10, 20, 22, 24, 28, 62, 70, 74, 80, 82, 84, 88, 154, 166, 168, 176],
  [30, 44, 46, 48, 50, 52, 332, 342, 354, 356, 358],
  [38, 40, 50, 52, 54, 152, 164, 166, 168, 176, 178],
  [38, 54, 360, 362, 374, 376, 378, 380, 382, 386, 388],
  [70, 72, 80, 82, 86, 366, 368, 380, 382, 386, 392, 394, 404, 406, 408, 414],
  [62, 70, 72, 80, 82, 86, 362, 366, 368, 380, 382, 386, 394, 404, 406, 408, 414],
  [70, 72, 80, 82, 86, 88, 366, 368, 380, 382, 386, 388, 424, 434, 436, 438, 444],
  [60, 62, 72, 84, 86, 152, 156, 158, 174, 176, 426, 428, 432, 444, 446],
  [30, 38, 40, 42, 44, 50, 52, 54, 56, 58, 228],
  [216, 228, 230, 236, 238, 300, 304, 310, 312, 314, 324],
  [216, 222, 228, 230, 236, 238, 300, 304, 310, 314, 324],
  [30, 44, 46, 48, 50, 302, 310, 312, 324, 326, 328],
  [154, 158, 164, 174, 216, 220, 228, 230, 232, 236, 238],
  [60, 70, 72, 74, 80, 82, 84, 86, 88, 214, 228]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [60, 62, 72, 74, 84, 152, 156, 158, 164, 174, 426, 428, 432, 434, 444],
  [216, 222, 228, 230, 232, 236, 238, 330, 334, 344, 354],
  [216, 222, 228, 230, 232, 234, 236, 238, 330, 334, 344],
  [216, 222, 228, 230, 234, 236, 238, 300, 304, 310, 314],
  [81],
  [189],
  [293],
  [47, 438, 436, 434, 430],
  [55],
  [41, 438, 52, 430, 434, 436, 50],
  [43],
  [31, 438, 52, 430, 434, 436, 50],
  [438, 436, 52, 430, 434, 50, 46, 40],
  [277],
  [271],
  [439, 284, 290, 286, 280],
  [434, 436, 430, 438, 50, 52],
  [435, 290, 280, 278],
  [281],
  [291]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [25, 8, 62, 70, 74, 82, 86, 88, 154, 166, 168, 174],
  [9, 176, 178, 158, 174],
  [6, 22, 20, 10, 158, 174, 176, 178, 24, 62, 70, 74, 82, 84, 88, 154, 166, 168],
  [7, 60, 82, 70],
  [21, 28, 16, 24, 18, 4, 60, 70, 82],
  [13, 20, 4, 16, 18, 6, 158, 174, 176, 178],
  [28, 18, 16, 4, 158, 174, 176, 178, 24, 60, 70, 82],
  [18, 16, 4, 158, 174, 176, 178, 24, 60, 70, 82],
  [19, 6, 8, 24, 62, 70, 74, 82, 84, 88, 154, 166, 168, 176],
  [11, 18, 158, 174, 176, 178, 24, 60, 70, 82],
  [23, 18, 158, 174, 176, 178, 24, 60, 70, 82],
  [73, 24, 70, 82, 158, 174, 176, 178, 62, 74, 88, 154, 166, 168],
  [17, 10, 8, 22, 6, 62, 70, 74, 82, 86, 88, 154, 166, 168, 174],
  [18, 74, 158, 174, 176, 178, 70, 82, 62, 154, 86, 88, 166, 168],
  [74, 70, 62, 82, 86, 88, 154, 166, 168, 174, 158, 176, 178],
  [75],
  [79],
  [233, 60, 82, 70],
  [61],
  [217, 70, 82]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [71],
  [231, 82],
  [83],
  [154, 166, 88, 62, 86, 174],
  [175, 84, 62],
  [221],
  [85, 174, 166, 154],
  [10, 4, 174, 176, 178, 62, 22, 88, 20, 154, 16, 166],
  [11, 158, 174, 176, 178],
  [24, 178, 174, 176, 166, 62, 88, 154],
  [178, 176, 174, 62, 88, 154, 166],
  [176, 88, 166, 62, 154, 174],
  [287],
  [431, 434, 84, 72, 156, 158, 174, 152, 164, 62],
  [215, 164, 174, 158, 154],
  [229, 298, 282, 294, 296],
  [62, 431, 166, 174, 156, 158, 152, 164, 154],
  [431, 166, 154, 174, 156, 158, 152, 164],
  [425],
  [63, 438, 434, 436]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [443, 426, 72, 84, 156, 158, 152, 164, 62, 434],
  [426, 156, 84, 72, 158, 152, 164, 434, 430, 436, 438],
  [53, 442, 430, 434, 436, 438, 440],
  [427],
  [157, 84, 62],
  [153, 84, 62],
  [164, 84, 72, 434, 430, 436, 438],
  [84, 72, 428, 432, 444, 446, 434, 430, 436, 438],
  [165, 86, 62, 88],
  [361, 366, 86, 88, 72, 62, 380, 382, 388],
  [386, 366, 376, 378, 380, 388, 382, 434, 88, 86, 72, 436, 438, 444],
  [195, 86, 88, 62],
  [205, 186, 86, 88, 182, 62, 190, 208],
  [201, 204, 88, 72, 194, 62, 362, 366, 368, 378, 380, 382, 388],
  [186, 182, 88, 72, 362, 366, 368, 378, 380, 382, 388, 86, 62, 190, 208],
  [187, 368, 88, 72, 194, 362, 366, 62, 378, 380, 382, 388],
  [197, 368, 72, 362, 366, 88, 378, 380, 382, 388, 86, 62, 208],
  [204, 196, 194, 208, 62, 88, 72, 362, 366, 368, 378, 380, 382, 388],
  [388, 376, 88, 208, 72, 362, 366, 378, 380, 382, 86, 434, 436, 438, 444],
  [205, 86, 88, 62]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [285],
  [167, 214],
  [380, 382, 444, 366, 388, 386, 434, 88, 86, 378, 436, 72],
  [381, 386, 86, 88, 342, 72, 356, 330, 358, 332, 388, 366, 62, 336],
  [368, 386, 86, 88, 342, 72, 356, 330, 358, 332, 388, 366, 62, 336, 434, 444, 436],
  [39],
  [367],
  [167],
  [362, 382, 360, 380, 388, 386, 72, 88, 86, 62],
  [435, 62],
  [445, 62],
  [382, 386, 88, 86, 436, 388, 72, 380, 62],
  [337, 164, 170, 168, 172, 176, 178, 156, 152],
  [355, 386, 88, 86, 336, 436, 72, 388, 368, 62],
  [386, 388, 88, 86, 436, 72, 62, 170, 168, 172, 176, 178, 156, 152, 380],
  [388, 380, 88, 62, 72, 362, 86, 436, 170, 168, 172, 176, 178, 156, 152],
  [279, 354, 152, 170, 172, 176, 178, 156, 164, 154, 348],
  [354, 164, 154, 175],
  [215, 334, 344, 330],
  [404, 406, 408, 410, 62, 86, 72, 380, 382, 362, 368, 386, 394]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [407, 62, 88],
  [383, 62, 88, 86, 72, 336, 342, 356, 332, 330, 358],
  [381, 342, 88, 86, 72, 356, 330, 358, 332, 336, 62],
  [394, 408, 382, 62, 86, 72, 380, 362, 404, 368, 386, 406, 392],
  [395, 62, 88],
  [409, 62, 88],
  [405, 62, 88],
  [437, 62],
  [388, 62, 88, 72, 380, 86, 170, 168, 172, 176, 178, 156, 152],
  [62, 86, 88, 154],
  [175, 84],
  [279, 229],
  [152, 178, 164, 154, 176, 63],
  [178, 176, 164, 154, 63],
  [179, 86, 88],
  [278, 63],
  [164, 215, 154, 178, 63],
  [355, 215],
  [16, 22, 154, 86, 88],
  [325, 228, 234, 236, 238, 222]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [103, 222, 228, 234, 236, 238],
  [51, 114, 102, 118, 92, 116],
  [17, 30, 40, 50, 24, 8, 46, 52],
  [16, 86, 154, 88],
  [40, 30, 50, 52, 228, 17, 24, 8],
  [345, 48, 52, 50, 46, 30, 44],
  [343, 215],
  [335, 48, 52, 50, 46, 30, 44],
  [30, 46, 50, 52, 215, 344, 228, 17, 24, 8],
  [46, 50, 158, 52, 152, 174, 176, 178, 215, 344, 228, 17, 24],
  [50, 52, 228, 17, 24, 158, 152, 174, 176, 178, 215, 344],
  [117, 222, 228, 234, 236, 238],
  [119, 222, 238, 236, 228, 234],
  [93, 222, 238, 236, 234, 228],
  [115, 222, 238, 236, 234, 228],
  [49, 17, 8, 24],
  [45, 17, 8, 24],
  [46, 52, 48, 44, 50, 345, 158, 152, 174, 176, 178],
  [52, 228, 17, 24, 158, 152, 174, 176, 178, 215],
  [311, 30, 50, 44, 46, 40, 48]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [303, 228, 236, 238, 222],
  [315, 44, 50, 46, 30, 48],
  [329, 228, 236, 238, 222],
  [301, 44, 50, 46, 30, 48],
  [86, 88, 154],
  [88, 154],
  [164, 158, 154],
  [443, 158, 62, 84, 86, 72, 176],
  [441, 158, 62, 84, 86, 72, 176],
  [159],
  [62, 156, 84, 72, 152, 86, 176],
  [31, 168, 152, 178, 164, 176],
  [52, 342, 50, 332, 354, 358, 356, 168, 152, 164, 176, 178],
  [157],
  [164],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 340 then (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD []))) else (if i < 240 then (if i < 200 then (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD []) else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD [])) else (if i < 280 then (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []) else (if i < 300 then rowsAtPart14[i-280]?.getD [] else (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD []))))) else (if i < 520 then (if i < 420 then (if i < 380 then (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []) else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD [])) else (if i < 460 then (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD []) else (if i < 480 then rowsAtPart23[i-460]?.getD [] else (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD [])))) else (if i < 600 then (if i < 560 then (if i < 540 then rowsAtPart26[i-520]?.getD [] else rowsAtPart27[i-540]?.getD []) else (if i < 580 then rowsAtPart28[i-560]?.getD [] else rowsAtPart29[i-580]?.getD [])) else (if i < 640 then (if i < 620 then rowsAtPart30[i-600]?.getD [] else rowsAtPart31[i-620]?.getD []) else (if i < 660 then rowsAtPart32[i-640]?.getD [] else (if i < 680 then rowsAtPart33[i-660]?.getD [] else rowsAtPart34[i-680]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 3),
  (1, 0, 2, 4),
  (1, 0, 2, 5),
  (1, 0, 2, 9),
  (1, 0, 2, 10),
  (1, 0, 2, 11),
  (1, 0, 2, 12),
  (1, 0, 2, 13),
  (1, 0, 2, 14),
  (1, 0, 3, 4),
  (1, 0, 3, 6),
  (1, 0, 3, 8),
  (1, 0, 3, 9),
  (1, 0, 3, 12),
  (1, 0, 3, 13),
  (1, 0, 3, 14),
  (1, 0, 4, 5),
  (1, 0, 4, 8),
  (1, 0, 4, 9),
  (1, 0, 4, 10)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 4, 11),
  (1, 0, 5, 6),
  (1, 0, 5, 8),
  (1, 0, 5, 9),
  (1, 0, 5, 12),
  (1, 0, 5, 13),
  (1, 0, 5, 14),
  (1, 0, 6, 8),
  (1, 0, 6, 10),
  (1, 0, 6, 11),
  (1, 0, 8, 10),
  (1, 0, 8, 11),
  (1, 0, 8, 12),
  (1, 0, 8, 13),
  (1, 0, 8, 14),
  (1, 0, 9, 10),
  (1, 0, 9, 11),
  (1, 0, 9, 12),
  (1, 0, 9, 13),
  (1, 0, 9, 14)
]

def keysAtPart2 : Array (Key) := #[
  (1, 0, 10, 12),
  (1, 0, 10, 13),
  (1, 0, 10, 14),
  (1, 0, 11, 12),
  (1, 0, 11, 13),
  (1, 0, 11, 14),
  (1, 0, 12, 13),
  (1, 0, 12, 14),
  (1, 1, 0, 4),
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
  (1, 1, 4, 5)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 4, 9),
  (1, 1, 4, 10),
  (1, 1, 4, 11),
  (1, 1, 5, 6),
  (1, 1, 5, 7),
  (1, 1, 5, 8),
  (1, 1, 5, 9),
  (1, 1, 5, 10),
  (1, 1, 5, 11),
  (1, 1, 5, 12),
  (1, 1, 5, 13),
  (1, 1, 5, 14),
  (1, 1, 6, 7),
  (1, 1, 6, 8),
  (1, 1, 6, 9),
  (1, 1, 6, 10),
  (1, 1, 6, 11),
  (1, 1, 7, 8)
]

def keysAtPart4 : Array (Key) := #[
  (1, 1, 7, 9),
  (1, 1, 7, 10),
  (1, 1, 7, 11),
  (1, 1, 7, 12),
  (1, 1, 7, 13),
  (1, 1, 7, 14),
  (1, 1, 8, 9),
  (1, 1, 8, 10),
  (1, 1, 8, 11),
  (1, 1, 8, 12),
  (1, 1, 8, 13),
  (1, 1, 8, 14),
  (1, 1, 9, 10),
  (1, 1, 9, 11),
  (1, 1, 9, 12),
  (1, 1, 10, 11),
  (1, 1, 10, 12),
  (1, 1, 10, 13),
  (1, 1, 10, 14),
  (1, 1, 11, 12)
]

def keysAtPart5 : Array (Key) := #[
  (1, 1, 11, 13),
  (1, 1, 11, 14),
  (1, 2, 0, 1),
  (1, 2, 0, 6),
  (1, 2, 0, 12),
  (1, 2, 0, 13),
  (1, 2, 0, 14),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 9),
  (1, 2, 1, 10),
  (1, 2, 1, 11),
  (1, 2, 1, 12),
  (1, 2, 1, 13),
  (1, 2, 1, 14),
  (1, 2, 5, 6),
  (1, 2, 5, 12),
  (1, 2, 5, 13),
  (1, 2, 5, 14)
]

def keysAtPart6 : Array (Key) := #[
  (1, 2, 6, 7),
  (1, 2, 6, 9),
  (1, 2, 6, 10),
  (1, 2, 6, 11),
  (1, 2, 6, 12),
  (1, 2, 6, 13),
  (1, 2, 6, 14),
  (1, 2, 7, 12),
  (1, 2, 7, 13),
  (1, 2, 7, 14),
  (1, 2, 9, 12),
  (1, 2, 9, 13),
  (1, 2, 9, 14),
  (1, 2, 10, 12),
  (1, 2, 10, 13),
  (1, 2, 10, 14),
  (1, 2, 11, 12),
  (1, 2, 11, 13),
  (1, 2, 11, 14),
  (1, 2, 12, 13)
]

def keysAtPart7 : Array (Key) := #[
  (1, 2, 12, 14),
  (1, 2, 13, 14),
  (1, 3, 0, 1),
  (1, 3, 0, 6),
  (1, 3, 0, 12),
  (1, 3, 0, 13),
  (1, 3, 0, 14),
  (1, 3, 1, 2),
  (1, 3, 1, 5),
  (1, 3, 1, 7),
  (1, 3, 1, 11),
  (1, 3, 2, 6),
  (1, 3, 2, 12),
  (1, 3, 2, 13),
  (1, 3, 2, 14),
  (1, 3, 5, 6),
  (1, 3, 5, 12),
  (1, 3, 5, 13),
  (1, 3, 5, 14),
  (1, 3, 6, 7)
]

def keysAtPart8 : Array (Key) := #[
  (1, 3, 6, 11),
  (1, 3, 7, 12),
  (1, 3, 7, 13),
  (1, 3, 7, 14),
  (1, 3, 11, 12),
  (1, 3, 11, 13),
  (1, 3, 11, 14),
  (1, 5, 1, 2),
  (1, 5, 1, 3),
  (1, 5, 1, 4),
  (1, 5, 1, 7),
  (1, 5, 1, 8),
  (1, 5, 1, 9),
  (1, 5, 1, 12),
  (1, 5, 1, 13),
  (1, 5, 1, 14),
  (1, 5, 2, 3),
  (1, 5, 2, 4),
  (1, 5, 2, 7),
  (1, 5, 2, 8)
]

def keysAtPart9 : Array (Key) := #[
  (1, 5, 2, 9),
  (1, 5, 2, 10),
  (1, 5, 2, 11),
  (1, 5, 2, 12),
  (1, 5, 2, 13),
  (1, 5, 2, 14),
  (1, 5, 3, 7),
  (1, 5, 3, 8),
  (1, 5, 3, 9),
  (1, 5, 3, 12),
  (1, 5, 3, 13),
  (1, 5, 3, 14),
  (1, 5, 4, 7),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 12),
  (1, 5, 4, 13),
  (1, 5, 4, 14),
  (1, 5, 7, 8),
  (1, 5, 7, 9)
]

def keysAtPart10 : Array (Key) := #[
  (1, 5, 7, 12),
  (1, 5, 7, 13),
  (1, 5, 7, 14),
  (1, 5, 8, 9),
  (1, 5, 8, 12),
  (1, 5, 8, 13),
  (1, 5, 8, 14),
  (1, 5, 9, 12),
  (1, 5, 9, 14),
  (1, 5, 10, 12),
  (1, 5, 11, 12),
  (1, 5, 12, 13),
  (1, 5, 12, 14),
  (1, 6, 1, 2),
  (1, 6, 1, 4),
  (1, 6, 1, 7),
  (1, 6, 1, 8),
  (1, 6, 1, 12),
  (1, 6, 2, 3),
  (1, 6, 2, 5)
]

def keysAtPart11 : Array (Key) := #[
  (1, 6, 2, 9),
  (1, 6, 2, 10),
  (1, 6, 2, 11),
  (1, 6, 2, 14),
  (1, 6, 3, 4),
  (1, 6, 3, 7),
  (1, 6, 3, 8),
  (1, 6, 3, 12),
  (1, 6, 4, 5),
  (1, 6, 4, 7),
  (1, 6, 4, 8),
  (1, 6, 4, 9),
  (1, 6, 4, 10),
  (1, 6, 4, 11),
  (1, 6, 4, 14),
  (1, 6, 5, 7),
  (1, 6, 5, 8),
  (1, 6, 5, 12),
  (1, 6, 7, 10),
  (1, 6, 7, 11)
]

def keysAtPart12 : Array (Key) := #[
  (1, 6, 7, 12),
  (1, 6, 7, 14),
  (1, 6, 8, 10),
  (1, 6, 8, 11),
  (1, 6, 8, 12),
  (1, 6, 8, 14),
  (1, 6, 9, 12),
  (1, 6, 10, 12),
  (1, 6, 11, 12),
  (1, 6, 12, 14),
  (1, 7, 2, 3),
  (1, 7, 2, 5),
  (1, 7, 2, 6),
  (1, 7, 2, 9),
  (1, 7, 2, 10),
  (1, 7, 2, 11),
  (1, 7, 2, 12),
  (1, 7, 2, 13),
  (1, 7, 2, 14),
  (1, 7, 3, 6)
]

def keysAtPart13 : Array (Key) := #[
  (1, 7, 3, 9),
  (1, 7, 3, 12),
  (1, 7, 3, 13),
  (1, 7, 3, 14),
  (1, 7, 5, 6),
  (1, 7, 5, 9),
  (1, 7, 5, 12),
  (1, 7, 5, 13),
  (1, 7, 5, 14),
  (1, 7, 6, 9),
  (1, 7, 6, 10),
  (1, 7, 6, 11),
  (1, 7, 9, 10),
  (1, 7, 9, 11),
  (1, 7, 9, 12),
  (1, 7, 9, 13),
  (1, 7, 9, 14),
  (1, 7, 10, 12),
  (1, 7, 10, 13),
  (1, 7, 10, 14)
]

def keysAtPart14 : Array (Key) := #[
  (1, 7, 11, 12),
  (1, 7, 11, 13),
  (1, 7, 11, 14),
  (1, 9, 0, 4),
  (1, 9, 0, 6),
  (1, 9, 0, 12),
  (1, 9, 0, 13),
  (1, 9, 0, 14),
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 12),
  (1, 9, 3, 13),
  (1, 9, 3, 14),
  (1, 9, 4, 5),
  (1, 9, 4, 6),
  (1, 9, 4, 7),
  (1, 9, 4, 8),
  (1, 9, 4, 10),
  (1, 9, 4, 11),
  (1, 9, 4, 12)
]

def keysAtPart15 : Array (Key) := #[
  (1, 9, 4, 13),
  (1, 9, 4, 14),
  (1, 9, 5, 6),
  (1, 9, 5, 12),
  (1, 9, 5, 13),
  (1, 9, 5, 14),
  (1, 9, 6, 7),
  (1, 9, 6, 8),
  (1, 9, 6, 10),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 7, 12),
  (1, 9, 7, 13),
  (1, 9, 7, 14),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 8, 14),
  (1, 9, 10, 12),
  (1, 9, 10, 13),
  (1, 9, 10, 14)
]

def keysAtPart16 : Array (Key) := #[
  (1, 9, 11, 12),
  (1, 9, 11, 13),
  (1, 9, 11, 14),
  (1, 9, 12, 13),
  (1, 9, 12, 14),
  (1, 10, 0, 1),
  (1, 10, 0, 5),
  (1, 10, 0, 6),
  (1, 10, 0, 12),
  (1, 10, 0, 13),
  (1, 10, 0, 14),
  (1, 10, 1, 2),
  (1, 10, 1, 5),
  (1, 10, 1, 6),
  (1, 10, 1, 7),
  (1, 10, 1, 12),
  (1, 10, 2, 6),
  (1, 10, 2, 12),
  (1, 10, 2, 13),
  (1, 10, 2, 14)
]

def keysAtPart17 : Array (Key) := #[
  (1, 10, 5, 6),
  (1, 10, 5, 7),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 5, 14),
  (1, 10, 6, 7),
  (1, 10, 6, 14),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 7, 14),
  (1, 10, 12, 14),
  (1, 11, 0, 1),
  (1, 11, 0, 2),
  (1, 11, 0, 6),
  (1, 11, 0, 12),
  (1, 11, 0, 13),
  (1, 11, 0, 14),
  (1, 11, 1, 2),
  (1, 11, 1, 7),
  (1, 11, 1, 12)
]

def keysAtPart18 : Array (Key) := #[
  (1, 11, 2, 3),
  (1, 11, 2, 6),
  (1, 11, 2, 9),
  (1, 11, 2, 12),
  (1, 11, 2, 13),
  (1, 11, 2, 14),
  (1, 11, 3, 12),
  (1, 11, 6, 7),
  (1, 11, 6, 12),
  (1, 11, 7, 12),
  (1, 11, 7, 13),
  (1, 11, 7, 14),
  (1, 11, 12, 13),
  (1, 11, 12, 14),
  (1, 12, 0, 1),
  (1, 12, 0, 3),
  (1, 12, 0, 4),
  (1, 12, 0, 10),
  (1, 12, 0, 11),
  (1, 12, 0, 13)
]

def keysAtPart19 : Array (Key) := #[
  (1, 12, 1, 3),
  (1, 12, 1, 4),
  (1, 12, 1, 9),
  (1, 12, 1, 10),
  (1, 12, 1, 11),
  (1, 12, 1, 13),
  (1, 12, 1, 14),
  (1, 12, 3, 7),
  (1, 12, 3, 8),
  (1, 12, 3, 9),
  (1, 12, 3, 10),
  (1, 12, 3, 11),
  (1, 12, 3, 13),
  (1, 12, 3, 14),
  (1, 12, 4, 7),
  (1, 12, 4, 8),
  (1, 12, 4, 9),
  (1, 12, 4, 10),
  (1, 12, 4, 11),
  (1, 12, 4, 13)
]

def keysAtPart20 : Array (Key) := #[
  (1, 12, 4, 14),
  (1, 12, 8, 13),
  (1, 12, 9, 13),
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 11, 13),
  (1, 12, 11, 14),
  (1, 12, 13, 14),
  (1, 13, 1, 2),
  (1, 13, 1, 7),
  (1, 13, 1, 8),
  (1, 13, 1, 9),
  (1, 13, 1, 12),
  (1, 13, 2, 3),
  (1, 13, 2, 5),
  (1, 13, 2, 7),
  (1, 13, 2, 8),
  (1, 13, 2, 9),
  (1, 13, 2, 10),
  (1, 13, 2, 11)
]

def keysAtPart21 : Array (Key) := #[
  (1, 13, 3, 7),
  (1, 13, 3, 8),
  (1, 13, 3, 9),
  (1, 13, 3, 12),
  (1, 13, 4, 7),
  (1, 13, 4, 8),
  (1, 13, 4, 9),
  (1, 13, 5, 7),
  (1, 13, 5, 8),
  (1, 13, 5, 9),
  (1, 13, 5, 12),
  (1, 13, 7, 10),
  (1, 13, 7, 11),
  (1, 13, 8, 10),
  (1, 13, 8, 11),
  (1, 13, 9, 10),
  (1, 13, 9, 11),
  (1, 13, 10, 12),
  (1, 13, 11, 12),
  (1, 14, 2, 3)
]

def keysAtPart22 : Array (Key) := #[
  (1, 14, 2, 5),
  (1, 14, 2, 7),
  (1, 14, 2, 8),
  (1, 14, 2, 9),
  (1, 14, 2, 10),
  (1, 14, 2, 11),
  (1, 14, 3, 5),
  (1, 14, 3, 7),
  (1, 14, 3, 8),
  (1, 14, 3, 9),
  (1, 14, 3, 10),
  (1, 14, 3, 11),
  (1, 14, 4, 5),
  (1, 14, 4, 7),
  (1, 14, 4, 8),
  (1, 14, 4, 10),
  (1, 14, 4, 11),
  (1, 14, 5, 6),
  (1, 14, 5, 7),
  (1, 14, 5, 8)
]

def keysAtPart23 : Array (Key) := #[
  (1, 14, 5, 9),
  (1, 14, 5, 10),
  (1, 14, 5, 11),
  (1, 14, 5, 12),
  (1, 14, 5, 13),
  (1, 14, 6, 10),
  (1, 14, 6, 11),
  (1, 14, 7, 8),
  (1, 14, 7, 9),
  (1, 14, 7, 10),
  (1, 14, 7, 11),
  (1, 14, 7, 12),
  (1, 14, 8, 9),
  (1, 14, 8, 10),
  (1, 14, 8, 11),
  (1, 14, 8, 12),
  (1, 14, 9, 10),
  (1, 14, 9, 11),
  (1, 14, 9, 12),
  (1, 14, 10, 12)
]

def keysAtPart24 : Array (Key) := #[
  (1, 14, 10, 13),
  (1, 14, 11, 12),
  (1, 14, 11, 13),
  (2, 28762, 0, 0),
  (2, 28756, 0, 0),
  (2, 28758, 0, 0),
  (2, 4181, 0, 0),
  (2, 28755, 0, 0),
  (2, 28753, 0, 0),
  (2, 23610, 0, 0),
  (2, 28764, 0, 0),
  (2, 28754, 0, 0),
  (2, 4180, 0, 0),
  (2, 28218, 0, 0),
  (2, 28882, 0, 0),
  (2, 3129, 0, 0),
  (2, 30802, 0, 0),
  (2, 2100, 0, 0),
  (2, 3257, 0, 0),
  (2, 27770, 0, 0)
]

def keysAtPart25 : Array (Key) := #[
  (2, 4116, 0, 0),
  (2, 29778, 0, 0),
  (2, 3771, 0, 0),
  (2, 27834, 0, 0),
  (2, 3253, 0, 0),
  (2, 28885, 0, 0),
  (2, 12372, 0, 0),
  (2, 7224, 0, 0),
  (2, 4148, 0, 0),
  (2, 31836, 0, 0),
  (2, 52, 0, 0),
  (2, 29266, 0, 0),
  (2, 32377, 0, 0),
  (2, 7230, 0, 0),
  (2, 19515, 0, 0),
  (2, 27707, 0, 0),
  (2, 31864, 0, 0),
  (2, 29393, 0, 0),
  (2, 7738, 0, 0),
  (2, 3135, 0, 0)
]

def keysAtPart26 : Array (Key) := #[
  (2, 29264, 0, 0),
  (2, 4656, 0, 0),
  (2, 3643, 0, 0),
  (2, 3769, 0, 0),
  (2, 20090, 0, 0),
  (2, 24699, 0, 0),
  (2, 23738, 0, 0),
  (2, 28786, 0, 0),
  (2, 7228, 0, 0),
  (2, 4124, 0, 0),
  (2, 11384, 0, 0),
  (2, 11386, 0, 0),
  (2, 27768, 0, 0),
  (2, 12379, 0, 0),
  (2, 31997, 0, 0),
  (2, 6389, 0, 0),
  (2, 6325, 0, 0),
  (2, 30834, 0, 0),
  (2, 4309, 0, 0),
  (2, 31993, 0, 0)
]

def keysAtPart27 : Array (Key) := #[
  (2, 4315, 0, 0),
  (2, 4277, 0, 0),
  (2, 181, 0, 0),
  (2, 2229, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 280 then (if i < 140 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 100 then (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)) else (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)))) else (if i < 200 then (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))) else (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0))))) else (if i < 420 then (if i < 340 then (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0))) else (if i < 380 then (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0)) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0)))) else (if i < 480 then (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0))) else (if i < 520 then (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else keysAtPart25[i-500]?.getD (3,0,0,0)) else (if i < 540 then keysAtPart26[i-520]?.getD (3,0,0,0) else keysAtPart27[i-540]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(111, 63), (122, 73), (133, 85), (134, 87), (135, 89), (483, 0)],
  [(214, 183), (224, 187), (228, 191), (229, 195), (230, 197), (231, 199), (232, 201), (233, 203), (234, 209), (492, 0)],
  [(298, 279), (309, 283), (320, 295), (321, 297), (322, 299), (485, 0)],
  [(61, 39), (75, 43), (87, 51), (88, 53), (89, 55), (90, 57), (91, 59), (509, 0)],
  [(56, 31), (71, 41), (83, 45), (89, 47), (94, 49), (96, 51), (99, 53), (491, 0)],
  [(548, 55), (59, 39), (65, 43), (72, 57), (73, 59), (509, 0)],
  [(50, 31), (65, 41), (74, 45), (75, 47), (76, 49), (77, 51), (78, 53), (491, 0)],
  [(548, 55), (550, 43), (48, 39), (57, 57), (58, 59), (509, 0)],
  [(548, 55), (550, 43), (551, 31), (511, 44), (60, 39), (84, 57), (85, 59), (509, 0)],
  [(288, 279), (289, 283), (290, 295), (291, 297), (292, 299), (485, 0)],
  [(283, 279), (284, 283), (285, 295), (286, 297), (287, 299), (485, 0)],
  [(546, 293), (553, 277), (554, 271), (443, 425), (449, 427), (460, 431), (468, 435), (472, 437), (476, 441), (477, 443), (520, 0)],
  [(547, 47), (549, 41), (552, 0)],
  [(546, 293), (553, 277), (554, 271), (441, 425), (447, 427), (453, 429), (458, 431), (469, 441), (470, 443), (519, 0)],
  [(293, 279), (302, 283), (303, 295), (304, 297), (305, 299), (485, 0)],
  [(297, 279), (308, 283), (317, 295), (318, 297), (319, 299), (485, 0)],
  [(544, 81), (13, 7), (24, 11), (40, 21), (43, 23), (46, 27), (47, 29), (503, 0)],
  [(1, 5), (9, 7), (16, 11), (17, 17), (18, 19), (19, 21), (20, 23), (488, 0)],
  [(544, 81), (561, 9), (526, 28), (8, 5), (34, 17), (39, 19), (488, 0)],
  [(544, 81), (0, 5), (10, 13), (11, 17), (12, 19), (13, 25), (14, 27), (15, 29), (495, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(544, 81), (28, 13), (41, 27), (495, 0)],
  [(21, 11), (29, 23), (488, 0)],
  [(544, 81), (563, 7), (564, 21), (565, 13), (495, 26), (25, 11), (44, 23), (488, 0)],
  [(563, 7), (566, 28), (26, 11), (42, 21), (45, 23), (488, 0)],
  [(544, 81), (23, 11), (35, 21), (36, 23), (39, 29), (526, 0)],
  [(2, 5), (22, 17), (567, 0)],
  [(5, 5), (31, 17), (567, 0)],
  [(103, 61), (124, 85), (561, 9), (563, 7), (568, 19), (569, 11), (570, 23), (562, 20), (4, 5), (30, 17), (567, 0)],
  [(544, 81), (30, 21), (33, 27), (34, 29), (503, 0)],
  [(561, 9), (560, 25), (571, 73), (483, 84), (104, 61), (563, 7), (569, 11), (570, 23), (572, 17), (567, 4), (4, 21), (7, 27), (8, 29), (486, 0)],
  [(544, 81), (561, 9), (573, 18), (12, 7), (23, 11), (35, 21), (36, 23), (38, 27), (39, 29), (503, 0)],
  [(109, 63), (120, 73), (127, 85), (128, 87), (129, 89), (483, 0)],
  [(110, 63), (121, 73), (130, 85), (131, 87), (132, 89), (483, 0)],
  [(544, 81), (575, 75), (255, 215), (271, 223), (273, 229), (280, 235), (281, 237), (282, 239), (498, 0)],
  [(102, 63), (103, 73), (104, 85), (105, 87), (106, 89), (483, 0)],
  [(544, 81), (575, 75), (578, 61), (250, 215), (259, 223), (260, 229), (261, 235), (262, 237), (263, 239), (498, 0)],
  [(107, 63), (116, 73), (117, 85), (118, 87), (119, 89), (483, 0)],
  [(544, 81), (575, 75), (578, 61), (580, 71), (254, 215), (270, 223), (272, 229), (277, 235), (278, 237), (279, 239), (498, 0)],
  [(112, 63), (123, 73), (136, 85), (137, 87), (138, 89), (483, 0)],
  [(544, 81), (575, 75), (576, 79), (580, 71), (582, 83), (493, 164), (192, 159), (199, 169), (201, 177), (202, 179), (574, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(544, 81), (580, 71), (582, 83), (173, 153), (183, 155), (200, 165), (204, 167), (207, 169), (211, 177), (212, 179), (507, 0)],
  [(544, 81), (575, 75), (578, 61), (580, 71), (582, 83), (251, 215), (264, 223), (265, 229), (266, 235), (267, 237), (268, 239), (498, 0)],
  [(113, 63), (139, 87), (140, 89), (583, 0)],
  [(544, 81), (575, 75), (576, 79), (578, 61), (580, 71), (582, 83), (586, 85), (563, 7), (518, 164), (192, 159), (199, 169), (488, 18), (562, 24), (37, 0)],
  [(578, 61), (580, 71), (582, 83), (2, 5), (22, 17), (23, 19), (24, 25), (567, 0)],
  [(544, 81), (575, 75), (576, 79), (578, 61), (580, 71), (582, 83), (586, 85), (563, 7), (518, 164), (192, 159), (199, 169), (561, 9), (588, 11), (568, 19), (570, 23), (562, 20), (4, 5), (30, 17), (567, 0)],
  [(589, 24), (6, 5), (24, 11), (32, 17), (40, 21), (43, 23), (587, 0)],
  [(544, 81), (580, 71), (582, 83), (586, 85), (590, 178), (202, 165), (208, 169), (489, 0)],
  [(296, 279), (307, 283), (314, 295), (315, 297), (316, 299), (485, 0)],
  [(575, 75), (578, 61), (446, 427), (452, 429), (457, 433), (463, 445), (540, 0)],
  [(585, 221), (250, 217), (253, 229), (254, 231), (255, 233), (257, 237), (258, 239), (538, 0)],
  [(544, 81), (575, 75), (576, 79), (578, 61), (580, 71), (582, 83), (592, 287), (253, 215), (269, 223), (274, 235), (275, 237), (276, 239), (523, 0)],
  [(544, 81), (575, 75), (576, 79), (578, 61), (580, 71), (582, 83), (446, 427), (452, 429), (457, 433), (458, 435), (463, 445), (586, 85), (540, 72), (125, 87), (126, 89), (493, 0)],
  [(544, 81), (580, 71), (582, 83), (440, 425), (458, 435), (459, 437), (460, 439), (586, 85), (596, 62), (108, 73), (114, 87), (115, 89), (516, 0)],
  [(439, 427), (440, 431), (441, 435), (442, 437), (443, 439), (444, 441), (445, 443), (484, 0)],
  [(544, 81), (580, 71), (582, 83), (598, 425), (108, 73), (113, 85), (114, 87), (115, 89), (516, 0)],
  [(575, 75), (578, 61), (456, 429), (466, 433), (481, 445), (584, 175), (540, 0)],
  [(575, 75), (578, 61), (599, 63), (584, 175), (600, 443), (484, 440), (455, 429), (465, 433), (479, 445), (540, 0)],
  [(548, 55), (550, 43), (64, 39), (100, 57), (101, 59), (490, 0)],
  [(548, 55), (550, 43), (446, 431), (447, 435), (448, 437), (449, 439), (450, 441), (451, 443), (602, 53), (556, 50), (63, 39), (97, 57), (98, 59), (490, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(544, 81), (580, 71), (582, 83), (168, 153), (176, 155), (186, 165), (187, 167), (188, 169), (190, 177), (191, 179), (507, 0)],
  [(544, 81), (576, 79), (580, 71), (582, 83), (167, 155), (170, 165), (171, 167), (174, 177), (175, 179), (518, 0)],
  [(544, 81), (580, 71), (582, 83), (603, 427), (599, 63), (604, 157), (605, 153), (601, 158), (177, 155), (193, 167), (194, 169), (196, 177), (197, 179), (507, 0)],
  [(578, 61), (603, 427), (599, 63), (606, 164), (584, 175), (604, 157), (605, 153), (178, 155), (192, 159), (198, 167), (201, 177), (533, 86), (591, 88), (141, 0)],
  [(178, 155), (198, 167), (200, 175), (583, 0)],
  [(544, 81), (580, 71), (582, 83), (374, 363), (376, 369), (379, 387), (499, 0)],
  [(544, 81), (580, 71), (582, 83), (598, 425), (599, 63), (532, 368), (609, 361), (381, 363), (394, 375), (500, 0)],
  [(544, 81), (545, 189), (578, 61), (580, 71), (582, 83), (215, 183), (225, 187), (235, 191), (238, 201), (239, 203), (241, 209), (515, 0)],
  [(240, 195), (244, 197), (246, 199), (247, 201), (248, 203), (492, 0)],
  [(544, 81), (576, 79), (580, 71), (582, 83), (221, 185), (242, 197), (524, 0)],
  [(544, 81), (545, 189), (576, 79), (578, 61), (580, 71), (582, 83), (611, 195), (612, 205), (613, 201), (515, 202), (222, 185), (243, 197), (524, 0)],
  [(544, 81), (576, 79), (580, 71), (582, 83), (218, 185), (226, 197), (227, 205), (524, 0)],
  [(216, 183), (226, 187), (236, 191), (614, 0)],
  [(544, 81), (576, 79), (580, 71), (582, 83), (613, 201), (615, 187), (524, 184), (213, 183), (219, 191), (220, 199), (222, 203), (492, 0)],
  [(599, 63), (610, 386), (611, 195), (399, 369), (615, 187), (616, 197), (617, 204), (217, 183), (237, 191), (612, 0)],
  [(217, 183), (227, 187), (237, 191), (249, 209), (612, 0)],
  [(295, 279), (306, 283), (311, 295), (312, 297), (313, 299), (485, 0)],
  [(546, 293), (553, 277), (558, 281), (559, 291), (578, 61), (580, 71), (582, 83), (585, 221), (592, 287), (193, 159), (198, 165), (203, 169), (204, 175), (205, 177), (206, 179), (577, 233), (579, 217), (581, 231), (517, 0)],
  [(544, 81), (558, 281), (559, 291), (580, 71), (582, 83), (592, 287), (598, 425), (620, 285), (555, 439), (532, 368), (610, 376), (395, 0)],
  [(578, 61), (580, 71), (377, 361), (383, 363), (397, 369), (525, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(544, 81), (558, 281), (559, 291), (578, 61), (580, 71), (582, 83), (592, 287), (598, 425), (620, 285), (623, 381), (555, 439), (532, 382), (378, 361), (384, 363), (525, 0)],
  [(48, 31), (59, 41), (60, 45), (61, 47), (62, 49), (63, 51), (64, 53), (491, 0)],
  [(548, 55), (625, 39), (375, 361), (380, 363), (387, 375), (388, 377), (389, 379), (390, 381), (391, 383), (392, 387), (393, 389), (529, 0)],
  [(179, 155), (193, 159), (198, 165), (204, 175), (621, 214), (594, 0)],
  [(544, 81), (580, 71), (582, 83), (626, 367), (499, 368), (394, 375), (395, 377), (396, 379), (500, 0)],
  [(544, 81), (576, 79), (578, 61), (580, 71), (582, 83), (603, 427), (453, 429), (458, 431), (468, 439), (469, 441), (470, 443), (522, 0)],
  [(603, 427), (463, 431), (471, 435), (475, 437), (478, 439), (479, 441), (481, 443), (484, 0)],
  [(626, 367), (629, 435), (630, 445), (609, 361), (622, 378), (628, 362), (382, 0)],
  [(627, 167), (360, 335), (366, 355), (508, 0)],
  [(626, 367), (354, 331), (359, 333), (368, 343), (372, 357), (373, 359), (629, 435), (630, 445), (624, 0)],
  [(578, 61), (580, 71), (626, 367), (627, 167), (608, 165), (631, 382), (632, 337), (378, 361), (384, 363), (398, 369), (633, 355), (508, 334), (352, 331), (357, 333), (361, 343), (364, 357), (365, 359), (525, 0)],
  [(544, 81), (558, 281), (559, 291), (576, 79), (580, 71), (582, 83), (592, 287), (620, 285), (626, 367), (629, 435), (630, 445), (611, 195), (619, 205), (634, 386), (555, 439), (399, 369), (401, 377), (402, 379), (405, 383), (618, 208), (223, 185), (245, 197), (524, 0)],
  [(546, 293), (553, 277), (554, 271), (559, 291), (592, 287), (620, 285), (627, 167), (294, 283), (300, 297), (301, 299), (521, 0)],
  [(546, 293), (553, 277), (554, 271), (558, 281), (559, 291), (592, 287), (620, 285), (627, 167), (173, 153), (189, 157), (207, 169), (209, 171), (210, 173), (211, 177), (212, 179), (508, 334), (362, 349), (636, 279), (513, 294), (310, 283), (323, 297), (324, 299), (521, 0)],
  [(250, 217), (252, 223), (253, 229), (254, 231), (255, 233), (256, 235), (257, 237), (258, 239), (542, 0)],
  [(544, 81), (580, 71), (582, 83), (626, 367), (531, 414), (412, 393), (423, 397), (430, 401), (438, 413), (506, 0)],
  [(544, 81), (578, 61), (580, 71), (582, 83), (410, 393), (421, 397), (425, 399), (428, 401), (433, 411), (434, 413), (514, 0)],
  [(578, 61), (580, 71), (626, 367), (378, 361), (384, 363), (398, 369), (405, 387), (406, 389), (525, 0)],
  [(578, 61), (580, 71), (626, 367), (377, 361), (383, 363), (397, 369), (403, 387), (404, 389), (525, 0)],
  [(544, 81), (580, 71), (582, 83), (626, 367), (639, 410), (530, 414), (437, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(408, 393), (413, 397), (414, 401), (415, 405), (416, 407), (417, 409), (418, 411), (419, 413), (506, 0)],
  [(544, 81), (578, 61), (580, 71), (582, 83), (411, 393), (422, 397), (426, 399), (429, 401), (435, 411), (436, 413), (514, 0)],
  [(544, 81), (578, 61), (580, 71), (582, 83), (409, 393), (420, 397), (424, 399), (427, 401), (431, 411), (432, 413), (514, 0)],
  [(544, 81), (575, 75), (576, 79), (578, 61), (580, 71), (582, 83), (603, 427), (454, 429), (459, 431), (467, 435), (472, 439), (473, 441), (474, 443), (502, 0)],
  [(647, 437), (634, 386), (635, 362), (385, 0)],
  [(544, 81), (580, 71), (582, 83), (626, 367), (627, 167), (608, 165), (640, 407), (644, 395), (645, 409), (646, 405), (583, 174), (173, 153), (189, 157), (207, 169), (209, 171), (210, 173), (211, 177), (212, 179), (584, 84), (637, 354), (632, 337), (124, 73), (354, 331), (359, 333), (368, 343), (372, 357), (373, 359), (641, 383), (642, 381), (648, 388), (386, 363), (400, 369), (407, 387), (531, 414), (643, 392), (412, 0)],
  [(544, 81), (580, 71), (582, 83), (627, 167), (173, 153), (183, 155), (200, 165), (207, 169), (211, 177), (212, 179), (507, 0)],
  [(294, 283), (299, 295), (300, 297), (301, 299), (595, 0)],
  [(544, 81), (546, 293), (553, 277), (554, 271), (558, 281), (559, 291), (578, 61), (580, 71), (582, 83), (585, 221), (592, 287), (598, 425), (603, 427), (620, 285), (627, 167), (108, 73), (113, 85), (114, 87), (115, 89), (577, 233), (579, 217), (581, 231), (555, 439), (507, 168), (650, 175), (188, 157), (194, 159), (505, 228), (597, 431), (651, 279), (557, 435), (516, 436), (454, 429), (473, 441), (474, 443), (519, 0)],
  [(546, 293), (553, 277), (558, 281), (559, 291), (578, 61), (580, 71), (582, 83), (585, 221), (592, 287), (113, 85), (652, 152), (577, 233), (579, 217), (581, 231), (650, 175), (169, 159), (172, 169), (594, 215), (517, 0)],
  [(544, 81), (546, 293), (553, 277), (554, 271), (558, 281), (559, 291), (575, 75), (578, 61), (580, 71), (582, 83), (592, 287), (598, 425), (603, 427), (620, 285), (627, 167), (175, 153), (185, 155), (191, 157), (197, 159), (202, 165), (212, 175), (555, 439), (649, 62), (586, 85), (594, 215), (597, 431), (108, 73), (539, 228), (651, 279), (557, 435), (516, 436), (454, 429), (473, 441), (474, 443), (519, 0)],
  [(544, 81), (546, 293), (553, 277), (554, 271), (558, 281), (559, 291), (580, 71), (582, 83), (592, 287), (598, 425), (603, 427), (620, 285), (108, 73), (113, 85), (114, 87), (115, 89), (557, 435), (555, 439), (516, 436), (454, 429), (459, 431), (473, 441), (474, 443), (519, 0)],
  [(585, 221), (250, 217), (253, 229), (254, 231), (255, 233), (257, 237), (258, 239), (113, 85), (653, 176), (650, 175), (196, 159), (538, 0)],
  [(354, 331), (363, 335), (369, 345), (638, 0)],
  [(544, 81), (575, 75), (576, 79), (578, 61), (580, 71), (582, 83), (592, 287), (620, 285), (649, 62), (654, 179), (563, 7), (108, 73), (113, 85), (655, 278), (512, 4), (650, 175), (651, 229), (2, 11), (3, 19), (4, 21), (7, 27), (8, 29), (539, 214), (486, 158), (656, 164), (192, 0)],
  [(580, 71), (582, 83), (328, 301), (337, 305), (342, 311), (347, 315), (579, 217), (581, 231), (543, 0)],
  [(580, 71), (582, 83), (143, 91), (151, 95), (155, 101), (159, 105), (160, 113), (579, 217), (504, 0)],
  [(54, 31), (69, 41), (81, 45), (87, 47), (92, 49), (95, 53), (501, 0)],
  [(27, 13), (33, 27), (34, 29), (511, 44), (494, 48), (80, 0)],
  [(544, 81), (576, 79), (578, 61), (580, 71), (582, 83), (592, 287), (620, 285), (649, 62), (658, 22), (108, 73), (113, 85), (5, 5), (512, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(548, 55), (550, 43), (625, 39), (662, 46), (79, 45), (90, 57), (91, 59), (534, 0)],
  [(358, 333), (367, 343), (369, 355), (370, 357), (371, 359), (527, 0)],
  [(353, 331), (361, 335), (367, 345), (638, 0)],
  [(357, 333), (361, 343), (363, 355), (364, 357), (365, 359), (527, 0)],
  [(250, 217), (252, 223), (254, 231), (255, 233), (257, 237), (258, 239), (657, 355), (666, 343), (662, 40), (66, 45), (68, 49), (667, 335), (541, 330), (351, 333), (355, 357), (356, 359), (527, 0)],
  [(561, 9), (668, 30), (49, 41), (51, 45), (53, 49), (487, 0)],
  [(17, 9), (669, 46), (52, 31), (67, 41), (664, 0)],
  [(580, 71), (582, 83), (145, 91), (153, 95), (157, 101), (162, 105), (165, 113), (579, 217), (504, 0)],
  [(580, 71), (582, 83), (146, 91), (154, 95), (158, 101), (163, 105), (166, 113), (579, 217), (504, 0)],
  [(580, 71), (582, 83), (142, 91), (147, 95), (148, 101), (149, 105), (150, 113), (579, 217), (504, 0)],
  [(580, 71), (582, 83), (144, 91), (152, 95), (156, 101), (161, 105), (164, 113), (579, 217), (504, 0)],
  [(53, 31), (68, 41), (80, 45), (86, 47), (92, 51), (93, 53), (511, 0)],
  [(51, 31), (66, 41), (79, 47), (81, 51), (82, 53), (662, 0)],
  [(665, 30), (487, 40), (49, 0)],
  [(17, 9), (252, 223), (256, 235), (257, 237), (258, 239), (675, 49), (676, 45), (660, 103), (671, 117), (672, 119), (673, 93), (674, 115), (661, 51), (670, 344), (677, 46), (52, 31), (67, 41), (664, 0)],
  [(332, 303), (340, 313), (342, 325), (343, 327), (344, 329), (496, 0)],
  [(580, 71), (582, 83), (325, 301), (331, 305), (332, 311), (333, 313), (334, 315), (335, 325), (579, 217), (581, 231), (535, 0)],
  [(334, 303), (341, 311), (345, 313), (347, 325), (348, 327), (349, 329), (537, 0)],
  [(580, 71), (582, 83), (330, 301), (339, 305), (344, 311), (346, 313), (349, 315), (350, 325), (579, 217), (581, 231), (535, 0)],
  [(325, 303), (326, 311), (327, 313), (328, 325), (329, 327), (330, 329), (537, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(544, 81), (575, 75), (578, 61), (580, 71), (582, 83), (654, 179), (649, 62), (663, 16), (579, 217), (581, 231), (108, 73), (113, 85), (655, 278), (17, 9), (32, 25), (650, 175), (651, 229), (675, 49), (676, 45), (539, 214), (252, 223), (256, 235), (257, 237), (258, 239), (656, 164), (659, 325), (660, 103), (671, 117), (672, 119), (673, 93), (674, 115), (680, 303), (682, 329), (170, 153), (192, 159), (201, 177), (661, 51), (678, 52), (55, 31), (70, 41), (88, 47), (679, 311), (681, 315), (683, 301), (536, 304), (336, 313), (338, 327), (496, 0)],
  [(558, 281), (559, 291), (592, 287), (603, 427), (620, 285), (627, 167), (684, 86), (555, 439), (114, 63), (125, 73), (139, 85), (629, 435), (647, 437), (584, 175), (604, 157), (605, 153), (591, 176), (196, 159), (201, 165), (593, 431), (601, 0)],
  [(558, 281), (559, 291), (592, 287), (620, 285), (685, 88), (555, 439), (115, 63), (126, 73), (140, 85), (629, 435), (647, 437), (584, 175), (604, 157), (605, 153), (606, 430), (593, 0)],
  [(456, 429), (462, 431), (466, 433), (470, 435), (474, 437), (477, 439), (481, 445), (482, 447), (607, 0)],
  [(455, 429), (461, 431), (465, 433), (469, 435), (473, 437), (476, 439), (479, 445), (480, 447), (607, 0)],
  [(544, 81), (580, 71), (582, 83), (627, 167), (169, 153), (177, 155), (192, 165), (194, 169), (195, 175), (196, 177), (197, 179), (586, 85), (507, 0)],
  [(558, 281), (559, 291), (578, 61), (592, 287), (603, 427), (620, 285), (689, 159), (629, 435), (630, 445), (647, 437), (584, 175), (555, 439), (687, 443), (688, 441), (484, 430), (452, 429), (457, 433), (464, 447), (533, 0)],
  [(548, 55), (625, 39), (627, 167), (49, 41), (54, 51), (55, 53), (528, 0)],
  [(548, 55), (625, 39), (627, 167), (691, 31), (528, 40), (66, 45), (67, 47), (68, 49), (527, 0)],
  [(689, 159), (176, 155), (186, 165), (686, 0)],
  [(546, 293), (553, 277), (558, 281), (559, 291), (578, 61), (580, 71), (582, 83), (585, 221), (592, 287), (627, 167), (689, 159), (693, 157), (577, 233), (579, 217), (581, 231), (686, 154), (167, 153), (180, 169), (181, 171), (182, 173), (183, 175), (184, 177), (185, 179), (510, 334), (517, 214), (691, 31), (357, 333), (361, 343), (363, 355), (364, 357), (365, 359), (252, 223), (253, 229), (256, 235), (257, 237), (258, 239), (659, 325), (660, 103), (671, 117), (672, 119), (673, 93), (674, 115), (680, 303), (682, 329), (661, 51), (692, 52), (70, 41), (82, 45), (88, 47), (93, 49), (679, 311), (497, 304), (336, 313), (338, 327), (496, 0)],
  [(627, 167), (693, 157), (694, 164), (170, 153), (178, 155), (200, 175), (201, 177), (685, 88), (586, 85), (115, 63), (126, 73), (141, 87), (690, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 624 then (if i < 584 then (if i < 564 then hintsAtPart0[i-544]?.getD [] else hintsAtPart1[i-564]?.getD []) else (if i < 604 then hintsAtPart2[i-584]?.getD [] else hintsAtPart3[i-604]?.getD [])) else (if i < 664 then (if i < 644 then hintsAtPart4[i-624]?.getD [] else hintsAtPart5[i-644]?.getD []) else (if i < 684 then hintsAtPart6[i-664]?.getD [] else hintsAtPart7[i-684]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (544+i)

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
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 544) : testSeed i = true := by
  have partition : List.range 544 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) := by decide +kernel
  have all : (List.range 544).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528]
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
theorem allRupChunk144 : (List.range' 144 8).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 152) : testRup i = true := by
  have partition : List.range 152 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 8) := by decide +kernel
  have all : (List.range 152).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 544 695 allSeeds
  · intro j lo hi
    have check := allRup (j-544) (by omega)
    have e : 544+(j-544) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29910_aux

theorem PEqualNP.Outside.L_lib_29910 :
    let N : List (List ℕ) := [[1, 7], [2, 3], [3, 4], [4, 10], [5, 12], [0, 6], [0, 13], [1, 8], [2, 9], [1, 2], [4, 11], [4, 5], [5, 6], [0, 14], [0, 1]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 8 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29910_aux.verified M hM
