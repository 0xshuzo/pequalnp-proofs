import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29956_aux
def base : List (List ℕ) := [[1, 7], [2, 9], [3, 11], [5, 12], [0, 6], [4, 6], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [3, 5], [5, 13], [4, 5]]
def n : ℕ := 14
def s : ℕ := 5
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
  [5, 17],
  [5, 19],
  [5, 21],
  [5, 25],
  [5, 27],
  [7, 13],
  [7, 17],
  [7, 19],
  [7, 23],
  [9, 13],
  [9, 17],
  [9, 19],
  [9, 23],
  [11, 17],
  [11, 21],
  [13, 17],
  [13, 19]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [13, 21],
  [13, 25],
  [13, 27],
  [17, 19],
  [17, 21],
  [17, 23],
  [17, 25],
  [17, 27],
  [19, 21],
  [19, 23],
  [19, 25],
  [19, 27],
  [21, 23],
  [23, 25],
  [23, 27],
  [29, 35],
  [29, 37],
  [29, 39],
  [29, 43],
  [29, 45]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [29, 49],
  [29, 51],
  [29, 53],
  [29, 55],
  [35, 39],
  [35, 41],
  [35, 43],
  [35, 45],
  [35, 49],
  [35, 51],
  [37, 39],
  [37, 41],
  [37, 43],
  [37, 45],
  [37, 49],
  [37, 51],
  [39, 43],
  [39, 45],
  [39, 49],
  [39, 53]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [39, 55],
  [41, 45],
  [41, 49],
  [41, 53],
  [41, 55],
  [43, 45],
  [43, 49],
  [43, 51],
  [43, 53],
  [43, 55],
  [45, 49],
  [45, 51],
  [45, 53],
  [45, 55],
  [49, 51],
  [49, 53],
  [49, 55],
  [51, 53],
  [51, 55],
  [85, 87]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [85, 97],
  [85, 103],
  [85, 105],
  [85, 107],
  [87, 89],
  [87, 93],
  [87, 99],
  [87, 103],
  [87, 107],
  [87, 111],
  [89, 97],
  [89, 103],
  [89, 105],
  [93, 97],
  [93, 103],
  [93, 105],
  [93, 107],
  [93, 111],
  [97, 99],
  [97, 103]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [97, 107],
  [97, 111],
  [99, 103],
  [99, 105],
  [103, 105],
  [103, 107],
  [103, 111],
  [105, 107],
  [105, 111],
  [107, 111],
  [115, 117],
  [115, 123],
  [115, 127],
  [115, 129],
  [115, 131],
  [115, 135],
  [117, 119],
  [117, 123],
  [117, 127],
  [117, 129]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [117, 131],
  [117, 133],
  [117, 137],
  [117, 139],
  [119, 131],
  [119, 135],
  [123, 127],
  [123, 129],
  [123, 131],
  [123, 133],
  [127, 129],
  [127, 131],
  [127, 133],
  [127, 135],
  [129, 131],
  [129, 135],
  [131, 133],
  [131, 135],
  [133, 135],
  [135, 137]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [135, 139],
  [173, 175],
  [173, 177],
  [173, 183],
  [173, 185],
  [173, 187],
  [173, 189],
  [173, 193],
  [173, 195],
  [175, 177],
  [175, 183],
  [175, 185],
  [175, 187],
  [175, 189],
  [175, 191],
  [177, 183],
  [177, 185],
  [177, 187],
  [177, 189],
  [177, 191]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [179, 183],
  [179, 185],
  [183, 187],
  [183, 189],
  [183, 195],
  [185, 187],
  [185, 189],
  [185, 195],
  [187, 189],
  [187, 193],
  [187, 195],
  [189, 193],
  [189, 195],
  [191, 193],
  [191, 195],
  [201, 203],
  [201, 205],
  [201, 209],
  [201, 215],
  [201, 217]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [201, 219],
  [201, 221],
  [201, 223],
  [203, 209],
  [203, 215],
  [203, 219],
  [205, 209],
  [205, 215],
  [205, 219],
  [209, 215],
  [209, 217],
  [209, 219],
  [209, 221],
  [209, 223],
  [215, 217],
  [215, 219],
  [215, 221],
  [215, 223],
  [217, 219],
  [217, 221]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [219, 221],
  [219, 223],
  [253, 265],
  [253, 269],
  [253, 275],
  [259, 265],
  [259, 269],
  [259, 275],
  [261, 265],
  [261, 269],
  [261, 275],
  [263, 269],
  [265, 267],
  [265, 269],
  [265, 277],
  [265, 279],
  [267, 269],
  [267, 275],
  [269, 275],
  [269, 277]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [269, 279],
  [275, 277],
  [275, 279],
  [281, 289],
  [281, 291],
  [281, 295],
  [281, 297],
  [281, 299],
  [281, 303],
  [281, 305],
  [281, 307],
  [289, 291],
  [289, 293],
  [289, 295],
  [289, 297],
  [289, 299],
  [289, 303],
  [289, 305],
  [289, 307],
  [291, 295]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [291, 297],
  [293, 295],
  [293, 297],
  [293, 307],
  [295, 297],
  [295, 299],
  [295, 303],
  [295, 305],
  [295, 307],
  [297, 299],
  [297, 303],
  [297, 305],
  [297, 307],
  [299, 305],
  [299, 307],
  [303, 305],
  [303, 307],
  [305, 307],
  [309, 311],
  [309, 321]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [309, 327],
  [309, 329],
  [311, 317],
  [311, 321],
  [311, 323],
  [311, 327],
  [311, 329],
  [311, 333],
  [311, 335],
  [317, 321],
  [317, 327],
  [317, 329],
  [321, 323],
  [321, 327],
  [321, 329],
  [321, 333],
  [321, 335],
  [323, 327],
  [323, 329],
  [327, 329]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [327, 333],
  [327, 335],
  [329, 333],
  [329, 335],
  [337, 339],
  [337, 345],
  [337, 349],
  [337, 355],
  [337, 357],
  [337, 359],
  [339, 341],
  [339, 345],
  [339, 349],
  [339, 351],
  [339, 355],
  [339, 359],
  [341, 349],
  [341, 355],
  [341, 357],
  [345, 349]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [345, 355],
  [345, 357],
  [349, 351],
  [349, 355],
  [349, 357],
  [349, 359],
  [351, 355],
  [351, 357],
  [355, 357],
  [355, 359],
  [357, 359],
  [365, 367],
  [365, 369],
  [365, 377],
  [365, 383],
  [365, 385],
  [365, 387],
  [367, 369],
  [367, 377],
  [367, 379]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [367, 383],
  [367, 387],
  [369, 377],
  [369, 383],
  [369, 385],
  [377, 379],
  [377, 383],
  [377, 385],
  [377, 387],
  [379, 383],
  [379, 385],
  [383, 385],
  [383, 387],
  [385, 387],
  [174, 176, 182, 184, 186, 188, 192, 194],
  [310, 316, 320, 326, 328, 332, 334],
  [6, 8, 16, 18, 20, 24, 26, 116, 122, 134],
  [34, 36, 42, 44, 48, 50, 52, 54, 114, 122],
  [114, 118, 126, 128, 130, 132, 136, 138, 368, 386],
  [114, 118, 126, 128, 130, 132, 136, 340, 344, 358]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [88, 92, 106, 110, 114, 118, 126, 128, 130, 132],
  [28, 34, 36, 42, 44, 48, 52, 54],
  [10, 12, 22, 28, 34, 36, 44, 48, 52, 54],
  [12, 16, 28, 34, 36, 38, 48, 50, 52, 54],
  [114, 126, 128, 130, 132, 288, 290, 302, 304, 306],
  [200, 208, 214, 216, 218, 308, 316, 322, 332, 334],
  [310, 320, 326, 328],
  [122, 126, 134, 200, 202, 204, 214, 216, 220, 222],
  [86, 96, 102, 104, 106, 110, 280, 288, 294, 296],
  [176, 182, 184, 186, 188, 290, 292, 302, 304, 306],
  [174, 176, 182, 184, 186, 192, 194, 262, 264, 274],
  [252, 258, 260, 266, 268, 276, 278],
  [280, 288, 294, 296, 304, 306],
  [84, 88, 92, 98, 106, 110, 202, 208, 214, 216],
  [116, 122, 126, 134, 202, 204, 214, 216, 220, 222],
  [202, 208, 214, 216, 220, 336, 340, 344, 350, 358],
  [16, 18, 252, 258, 260, 262, 264, 274, 276, 278],
  [114, 126, 128, 130, 258, 260, 262, 274, 276, 278],
  [114, 116, 126, 128, 130, 132, 134, 316, 332, 334],
  [38, 40, 50, 174, 176, 182, 184, 188, 192, 194]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [280, 288, 294, 296, 302, 304, 338, 348, 354, 356],
  [6, 8, 10, 18, 20, 24, 26, 116, 128, 134, 310, 316, 322, 326, 328, 332, 334],
  [172, 182, 184, 186, 188, 190, 316, 320, 332, 334],
  [4, 16, 18, 20, 22, 308, 316, 320, 332, 334],
  [114, 116, 126, 128, 134, 316, 326, 328, 332, 334],
  [4, 16, 18, 22, 308, 316, 320, 328, 332, 334],
  [200, 218, 308, 316, 320, 322, 326, 328, 332, 334],
  [208, 214, 216, 280, 288, 290, 294, 302, 304, 306],
  [10, 12, 18, 20, 22, 280, 288, 296, 304, 306],
  [42, 44, 48, 50, 308, 310, 316, 320, 332, 334],
  [268, 274, 308, 310, 316, 320, 322, 326, 332, 334],
  [214, 252, 258, 260, 262, 264, 266, 274, 276, 278],
  [6, 8, 16, 20, 24, 26, 28, 38, 40, 50, 116, 122, 130, 134],
  [36, 38, 50, 52, 54, 88, 92, 102, 106, 110, 114, 118, 126, 128, 132],
  [6, 16, 20, 24, 26, 28, 36, 38, 40, 50, 364, 368, 376, 382, 386],
  [16, 20, 28, 34, 36, 38, 40, 50, 52, 54, 280, 288, 290, 292, 298, 302, 304, 306],
  [294, 296, 302, 304, 336, 338, 344, 348, 354, 356],
  [34, 36, 38, 50, 52, 54, 114, 126, 128, 132, 288, 290, 298, 302, 304, 306],
  [34, 42, 44, 52, 294, 296, 298, 304, 336, 338, 344, 348, 356, 358],
  [34, 42, 44, 84, 86, 92, 96, 104, 106, 110, 294, 296, 298]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [84, 86, 92, 96, 102, 104, 110, 294, 296, 302],
  [176, 178, 186, 188, 194, 292, 294, 296, 302, 304, 336, 338, 344, 354, 356],
  [280, 294, 296, 302, 304, 306, 366, 376, 382, 384],
  [4, 12, 16, 22, 308, 316, 326, 328, 332, 334],
  [86, 96, 102, 104, 280, 288, 294, 296, 302, 306],
  [28, 36, 38, 40, 42, 50, 54, 202, 216, 220, 336, 340, 344, 348, 350, 354, 358],
  [200, 208, 214, 218, 308, 316, 322, 328, 332, 334],
  [280, 294, 296, 304, 338, 344, 348, 354, 356, 358],
  [114, 116, 126, 128, 130, 134, 316, 328, 332, 334],
  [114, 122, 126, 130, 132, 134, 288, 296, 304, 306],
  [28, 42, 44, 50, 310, 316, 320, 328, 332, 334],
  [114, 122, 130, 132, 134, 288, 294, 296, 304, 306],
  [202, 214, 216, 220, 222, 364, 368, 376, 378, 386],
  [202, 208, 214, 216, 220, 222, 364, 368, 378, 386],
  [28, 34, 36, 38, 40, 42, 48, 50, 52, 54],
  [200, 208, 218, 308, 316, 322, 326, 328, 332, 334],
  [28, 36, 38, 42, 50, 52, 54, 84, 88, 92, 98, 102, 106, 110, 202, 208, 216],
  [28, 34, 36, 38, 42, 50, 52, 54, 208, 216, 280, 288, 290, 294, 298, 302, 304, 306],
  [294, 296, 302, 304, 306, 364, 366, 376, 382, 384],
  [28, 38, 40, 42, 50, 116, 122, 126, 130, 134, 202, 204, 216, 220, 222]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [28, 36, 38, 40, 42, 50, 202, 216, 220, 222, 364, 368, 376, 378, 382, 386],
  [34, 42, 44, 50, 52, 54, 294, 296, 298, 302, 304, 306, 364, 366, 376, 384],
  [176, 178, 186, 188, 292, 294, 296, 302, 304, 306, 364, 366, 382, 384],
  [182, 184, 186, 188, 190, 316, 320, 332, 334, 290, 292, 302, 304, 306],
  [131, 134, 316, 326, 328, 332, 334],
  [117, 132, 128, 130, 114, 126, 368, 386],
  [317],
  [311, 116, 130, 128, 114, 132, 134, 126],
  [333],
  [97, 106, 114, 118, 126, 128, 130, 132],
  [111, 306, 280, 288, 294, 296, 302],
  [103, 106, 110, 114, 118, 126, 128, 130, 132],
  [89, 306, 302, 280, 288, 294, 296],
  [106, 96, 280, 288, 294, 296, 302, 306, 114, 118, 126, 128, 130, 132],
  [96, 280, 288, 294, 296, 302, 306, 114, 118, 126, 128, 130, 132],
  [97, 118, 114, 126, 128, 130, 132],
  [296, 294, 288, 302, 306, 114, 118, 126, 128, 130, 132, 134, 122],
  [297, 288, 130, 128, 114, 132, 306, 302, 126],
  [288, 302, 306, 114, 118, 126, 128, 130, 132, 134, 122],
  [175, 304, 306, 302, 290, 292]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [383, 117, 130, 114, 126, 132, 128],
  [387, 296, 304, 306, 294, 302],
  [306, 302, 128, 130, 114, 126, 132, 117, 134],
  [337, 296, 304, 280, 294],
  [339, 344, 128, 130, 114, 132, 118, 136, 126],
  [358, 344, 304, 280, 294, 296, 126, 128, 130, 114, 132, 118, 136],
  [344, 302, 304, 296, 294, 280, 126, 128, 130, 114, 132, 118, 136],
  [302, 117, 128, 130, 114, 132, 126, 134],
  [303],
  [134, 132, 130, 128, 114, 126],
  [132, 128, 294, 296, 280, 126, 130, 114, 304],
  [369, 306, 304, 294, 296],
  [328, 310, 126, 130, 128, 114, 134, 116],
  [182, 184, 186, 188, 320, 334, 290, 292, 304, 306],
  [183, 188, 306, 292, 294, 296, 364, 186, 304, 366, 382, 384],
  [188, 186, 306, 292, 294, 296, 364, 304, 366, 382, 384, 320, 334, 290],
  [275, 134, 130, 114, 122],
  [269, 128, 130, 126, 114],
  [335, 128, 130, 126, 114, 134, 116],
  [329, 268, 274]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [195, 188, 320, 184, 182, 186, 334],
  [173],
  [320, 188, 186, 184, 182, 334],
  [345, 280, 294, 296, 288, 304],
  [217, 308, 334, 322, 328],
  [126, 122, 134, 216, 202, 130, 214, 204, 220, 222],
  [357, 208, 202, 214, 220, 216],
  [87, 208, 202, 216, 214],
  [99, 296, 306, 280, 288, 294],
  [105, 208, 202, 216, 214],
  [349, 208, 202, 214, 220, 216],
  [377, 208, 202, 222, 214, 216, 220],
  [364, 306, 304, 294, 296, 208, 202, 214, 216, 220, 222],
  [306, 296, 280, 294, 304, 208, 202, 214, 216, 220, 222],
  [297, 280, 294, 208, 304, 214, 216],
  [93, 280, 294, 296, 288],
  [103, 110, 202, 92, 106, 208, 214, 216],
  [110, 106, 202, 208, 214, 216, 296, 288, 294, 280],
  [355, 208, 202, 214, 220, 216],
  [288, 102, 202, 214, 220, 216, 294, 280, 296, 208, 96]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [289, 280, 294, 296, 208, 202, 214, 216, 220, 222],
  [280, 296, 214, 220, 216, 294, 202, 208, 106, 222],
  [25, 308, 334, 326, 328],
  [17, 116, 334, 128, 134, 310, 322, 326, 328],
  [9, 308, 334, 326, 328],
  [21, 328, 334, 308, 326],
  [116, 134, 8, 18, 10, 20, 6, 26, 24, 310, 322, 326, 328, 334, 16],
  [134, 18, 8, 10, 20, 6, 26, 24, 310, 322, 326, 328, 334, 16],
  [304, 280, 22, 12, 10, 18, 296, 20, 126, 128, 132, 130, 114],
  [280, 296, 114, 126, 118, 128, 130, 132, 22, 12, 10, 18, 20],
  [281, 114, 130, 126, 128, 132],
  [12, 16, 310, 322, 326, 328, 334, 22, 308],
  [297, 130, 114, 128, 132, 126],
  [306, 288, 130, 126, 128, 132, 114, 118],
  [307, 126, 128, 132, 130, 114],
  [135],
  [114, 126, 130, 128],
  [186, 184, 174, 182, 262, 274, 264, 320, 334],
  [365, 294, 304, 306, 280, 296],
  [17, 36, 52, 54, 28, 44, 48, 34]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [43, 122, 116],
  [13, 122, 116],
  [335],
  [5, 122, 116],
  [123],
  [117],
  [23],
  [320, 20, 18, 16],
  [321, 16],
  [328, 18, 16],
  [29, 308, 310, 320],
  [275, 10, 18],
  [18, 16],
  [184, 182, 174, 50, 40, 38, 262, 274, 264, 320],
  [376, 364, 50, 34, 52, 54, 296, 304, 306, 44, 294, 298, 16, 28, 38, 40, 36],
  [185, 364, 304, 306, 294, 296, 292, 382, 384, 366],
  [294, 304, 296, 306, 50, 40, 38, 262, 274, 264, 34, 52, 54, 44, 16, 28, 36, 280],
  [304, 280, 28, 34, 36, 40, 50, 52, 38, 54, 16, 306, 296, 262, 274, 264, 44],
  [106, 96, 34, 110, 92, 44, 294, 296, 298, 54, 50, 52, 36, 38, 88, 114, 118, 126, 128, 132],
  [96, 92, 110, 294, 296, 34, 44, 298, 54, 50, 52, 36, 38, 88, 114, 118, 126, 128, 132]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [280, 306, 50, 52, 36, 38, 296, 34, 44, 54, 28, 40, 16, 262, 274, 264],
  [306, 296, 50, 34, 52, 36, 38, 54, 44, 28, 40, 16, 262, 274, 264],
  [339, 348, 202, 216, 50, 40, 54, 220, 36, 38, 336, 344, 28, 358],
  [348, 358, 202, 216, 50, 40, 54, 220, 36, 38, 336, 344, 28, 44, 52, 294, 296, 298, 304, 34],
  [349, 176, 186, 188, 296, 304, 294, 178, 292, 194],
  [183, 296, 304, 294, 336, 292, 344, 202, 216, 50, 40, 54, 220, 36, 38, 28, 44, 52, 298, 34],
  [348, 288, 294, 280, 304, 296, 202, 216, 50, 40, 54, 220, 36, 38, 28, 44, 52, 298, 34],
  [186, 188, 349, 296, 304, 294, 292, 182, 320],
  [187, 50, 320, 40, 38, 262, 274, 264],
  [296, 349, 40, 38, 262, 274, 264, 50, 202, 216, 54, 220, 36, 28, 44, 52, 34, 16],
  [297, 34, 28, 16, 36, 40, 50, 52, 38, 54],
  [50, 44, 216, 220, 202, 262, 274, 264, 16, 308, 310],
  [44, 216, 220, 202, 262, 274, 264, 16, 308, 310],
  [269, 308, 16, 310],
  [275],
  [265],
  [328, 320, 28, 44, 50, 131],
  [16, 44, 28, 50, 40, 38],
  [269, 214],
  [221, 308, 322]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [39],
  [323, 50, 28, 44],
  [203, 308, 322, 328],
  [219, 126, 322, 308],
  [205, 308, 322, 328],
  [310, 220, 28, 50, 40, 328, 44],
  [295, 20, 18, 10],
  [309, 50, 28, 44],
  [280, 304, 320, 262, 296, 54, 34, 36, 52, 28, 288, 202, 216, 44],
  [130, 304, 288, 306, 296, 294, 28, 222, 204, 50, 40, 216, 202, 220],
  [304, 296, 34, 52, 36, 288, 54, 28, 222, 204, 216, 202, 320, 262, 44],
  [97, 92, 50, 36, 52, 54, 28, 98, 88, 110, 202, 208, 216],
  [102, 106, 294, 296, 288, 280, 28, 50, 36, 52, 54, 306, 202, 208, 216],
  [106, 296, 34, 44, 298, 288, 280, 28, 36, 52, 54, 306, 202, 208, 216],
  [296, 288, 34, 44, 28, 36, 52, 54, 202, 208, 216, 222, 204, 320, 262],
  [288, 208, 28, 216, 52, 54, 34, 36, 44, 202, 222, 204, 320, 262],
  [107, 296, 294],
  [379, 376, 50, 34, 52, 54, 306, 296, 304, 364, 294, 298, 44],
  [376, 306, 34, 52, 54, 44, 296, 304, 364, 298, 28, 36, 216, 202, 222],
  [329, 34, 52, 54, 44, 28, 36]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [215, 322, 308, 328, 326],
  [223, 322, 308, 328, 326],
  [296, 208, 222, 294, 28, 204, 50, 40, 216, 202, 220, 214, 130],
  [208, 214, 294, 216, 222, 28, 204, 50, 40, 202, 220, 130],
  [209, 50, 28, 40, 44],
  [214, 50, 28, 40, 44],
  [328, 50, 28, 40, 44],
  [35],
  [44, 50, 320, 310, 308],
  [50, 320, 310, 308],
  [329],
  [51],
  [44, 28],
  [28],
  [321],
  [310],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 280 then (if i < 140 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []))) else (if i < 200 then (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])) else (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD [])))) else (if i < 420 then (if i < 340 then (if i < 300 then rowsAtPart14[i-280]?.getD [] else (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD [])) else (if i < 380 then (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []) else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD []))) else (if i < 480 then (if i < 440 then rowsAtPart21[i-420]?.getD [] else (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD [])) else (if i < 520 then (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD []) else (if i < 540 then rowsAtPart26[i-520]?.getD [] else rowsAtPart27[i-540]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 3),
  (1, 0, 2, 4),
  (1, 0, 2, 5),
  (1, 0, 2, 8),
  (1, 0, 2, 9),
  (1, 0, 2, 10),
  (1, 0, 2, 12),
  (1, 0, 2, 13),
  (1, 0, 3, 6),
  (1, 0, 3, 8),
  (1, 0, 3, 9),
  (1, 0, 3, 11),
  (1, 0, 4, 6),
  (1, 0, 4, 8),
  (1, 0, 4, 9),
  (1, 0, 4, 11),
  (1, 0, 5, 8),
  (1, 0, 5, 10),
  (1, 0, 6, 8),
  (1, 0, 6, 9)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 6, 10),
  (1, 0, 6, 12),
  (1, 0, 6, 13),
  (1, 0, 8, 9),
  (1, 0, 8, 10),
  (1, 0, 8, 11),
  (1, 0, 8, 12),
  (1, 0, 8, 13),
  (1, 0, 9, 10),
  (1, 0, 9, 11),
  (1, 0, 9, 12),
  (1, 0, 9, 13),
  (1, 0, 10, 11),
  (1, 0, 11, 12),
  (1, 0, 11, 13),
  (1, 1, 0, 3),
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 7),
  (1, 1, 0, 8)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 0, 10),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 13),
  (1, 1, 3, 5),
  (1, 1, 3, 6),
  (1, 1, 3, 7),
  (1, 1, 3, 8),
  (1, 1, 3, 10),
  (1, 1, 3, 11),
  (1, 1, 4, 5),
  (1, 1, 4, 6),
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 4, 10),
  (1, 1, 4, 11),
  (1, 1, 5, 7),
  (1, 1, 5, 8),
  (1, 1, 5, 10),
  (1, 1, 5, 12)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 5, 13),
  (1, 1, 6, 8),
  (1, 1, 6, 10),
  (1, 1, 6, 12),
  (1, 1, 6, 13),
  (1, 1, 7, 8),
  (1, 1, 7, 10),
  (1, 1, 7, 11),
  (1, 1, 7, 12),
  (1, 1, 7, 13),
  (1, 1, 8, 10),
  (1, 1, 8, 11),
  (1, 1, 8, 12),
  (1, 1, 8, 13),
  (1, 1, 10, 11),
  (1, 1, 10, 12),
  (1, 1, 10, 13),
  (1, 1, 11, 12),
  (1, 1, 11, 13),
  (1, 3, 0, 1)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 0, 6),
  (1, 3, 0, 9),
  (1, 3, 0, 10),
  (1, 3, 0, 11),
  (1, 3, 1, 2),
  (1, 3, 1, 4),
  (1, 3, 1, 7),
  (1, 3, 1, 9),
  (1, 3, 1, 11),
  (1, 3, 1, 13),
  (1, 3, 2, 6),
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 4, 6),
  (1, 3, 4, 9),
  (1, 3, 4, 10),
  (1, 3, 4, 11),
  (1, 3, 4, 13),
  (1, 3, 6, 7),
  (1, 3, 6, 9)
]

def keysAtPart5 : Array (Key) := #[
  (1, 3, 6, 11),
  (1, 3, 6, 13),
  (1, 3, 7, 9),
  (1, 3, 7, 10),
  (1, 3, 9, 10),
  (1, 3, 9, 11),
  (1, 3, 9, 13),
  (1, 3, 10, 11),
  (1, 3, 10, 13),
  (1, 3, 11, 13),
  (1, 4, 1, 2),
  (1, 4, 1, 5),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 9),
  (1, 4, 1, 11),
  (1, 4, 2, 3),
  (1, 4, 2, 5),
  (1, 4, 2, 7),
  (1, 4, 2, 8)
]

def keysAtPart6 : Array (Key) := #[
  (1, 4, 2, 9),
  (1, 4, 2, 10),
  (1, 4, 2, 12),
  (1, 4, 2, 13),
  (1, 4, 3, 9),
  (1, 4, 3, 11),
  (1, 4, 5, 7),
  (1, 4, 5, 8),
  (1, 4, 5, 9),
  (1, 4, 5, 10),
  (1, 4, 7, 8),
  (1, 4, 7, 9),
  (1, 4, 7, 10),
  (1, 4, 7, 11),
  (1, 4, 8, 9),
  (1, 4, 8, 11),
  (1, 4, 9, 10),
  (1, 4, 9, 11),
  (1, 4, 10, 11),
  (1, 4, 11, 12)
]

def keysAtPart7 : Array (Key) := #[
  (1, 4, 11, 13),
  (1, 6, 2, 3),
  (1, 6, 2, 4),
  (1, 6, 2, 7),
  (1, 6, 2, 8),
  (1, 6, 2, 9),
  (1, 6, 2, 10),
  (1, 6, 2, 12),
  (1, 6, 2, 13),
  (1, 6, 3, 4),
  (1, 6, 3, 7),
  (1, 6, 3, 8),
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 3, 11),
  (1, 6, 4, 7),
  (1, 6, 4, 8),
  (1, 6, 4, 9),
  (1, 6, 4, 10),
  (1, 6, 4, 11)
]

def keysAtPart8 : Array (Key) := #[
  (1, 6, 5, 7),
  (1, 6, 5, 8),
  (1, 6, 7, 9),
  (1, 6, 7, 10),
  (1, 6, 7, 13),
  (1, 6, 8, 9),
  (1, 6, 8, 10),
  (1, 6, 8, 13),
  (1, 6, 9, 10),
  (1, 6, 9, 12),
  (1, 6, 9, 13),
  (1, 6, 10, 12),
  (1, 6, 10, 13),
  (1, 6, 11, 12),
  (1, 6, 11, 13),
  (1, 7, 2, 3),
  (1, 7, 2, 4),
  (1, 7, 2, 6),
  (1, 7, 2, 9),
  (1, 7, 2, 10)
]

def keysAtPart9 : Array (Key) := #[
  (1, 7, 2, 11),
  (1, 7, 2, 12),
  (1, 7, 2, 13),
  (1, 7, 3, 6),
  (1, 7, 3, 9),
  (1, 7, 3, 11),
  (1, 7, 4, 6),
  (1, 7, 4, 9),
  (1, 7, 4, 11),
  (1, 7, 6, 9),
  (1, 7, 6, 10),
  (1, 7, 6, 11),
  (1, 7, 6, 12),
  (1, 7, 6, 13),
  (1, 7, 9, 10),
  (1, 7, 9, 11),
  (1, 7, 9, 12),
  (1, 7, 9, 13),
  (1, 7, 10, 11),
  (1, 7, 10, 12)
]

def keysAtPart10 : Array (Key) := #[
  (1, 7, 11, 12),
  (1, 7, 11, 13),
  (1, 9, 0, 6),
  (1, 9, 0, 8),
  (1, 9, 0, 11),
  (1, 9, 3, 6),
  (1, 9, 3, 8),
  (1, 9, 3, 11),
  (1, 9, 4, 6),
  (1, 9, 4, 8),
  (1, 9, 4, 11),
  (1, 9, 5, 8),
  (1, 9, 6, 7),
  (1, 9, 6, 8),
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 9, 7, 8),
  (1, 9, 7, 11),
  (1, 9, 8, 11),
  (1, 9, 8, 12)
]

def keysAtPart11 : Array (Key) := #[
  (1, 9, 8, 13),
  (1, 9, 11, 12),
  (1, 9, 11, 13),
  (1, 10, 0, 4),
  (1, 10, 0, 5),
  (1, 10, 0, 7),
  (1, 10, 0, 8),
  (1, 10, 0, 9),
  (1, 10, 0, 11),
  (1, 10, 0, 12),
  (1, 10, 0, 13),
  (1, 10, 4, 5),
  (1, 10, 4, 6),
  (1, 10, 4, 7),
  (1, 10, 4, 8),
  (1, 10, 4, 9),
  (1, 10, 4, 11),
  (1, 10, 4, 12),
  (1, 10, 4, 13),
  (1, 10, 5, 7)
]

def keysAtPart12 : Array (Key) := #[
  (1, 10, 5, 8),
  (1, 10, 6, 7),
  (1, 10, 6, 8),
  (1, 10, 6, 13),
  (1, 10, 7, 8),
  (1, 10, 7, 9),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 8, 9),
  (1, 10, 8, 11),
  (1, 10, 8, 12),
  (1, 10, 8, 13),
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 11, 12),
  (1, 10, 11, 13),
  (1, 10, 12, 13),
  (1, 11, 0, 1),
  (1, 11, 0, 6)
]

def keysAtPart13 : Array (Key) := #[
  (1, 11, 0, 9),
  (1, 11, 0, 10),
  (1, 11, 1, 4),
  (1, 11, 1, 6),
  (1, 11, 1, 7),
  (1, 11, 1, 9),
  (1, 11, 1, 10),
  (1, 11, 1, 12),
  (1, 11, 1, 13),
  (1, 11, 4, 6),
  (1, 11, 4, 9),
  (1, 11, 4, 10),
  (1, 11, 6, 7),
  (1, 11, 6, 9),
  (1, 11, 6, 10),
  (1, 11, 6, 12),
  (1, 11, 6, 13),
  (1, 11, 7, 9),
  (1, 11, 7, 10),
  (1, 11, 9, 10)
]

def keysAtPart14 : Array (Key) := #[
  (1, 11, 9, 12),
  (1, 11, 9, 13),
  (1, 11, 10, 12),
  (1, 11, 10, 13),
  (1, 12, 0, 1),
  (1, 12, 0, 4),
  (1, 12, 0, 6),
  (1, 12, 0, 9),
  (1, 12, 0, 10),
  (1, 12, 0, 11),
  (1, 12, 1, 2),
  (1, 12, 1, 4),
  (1, 12, 1, 6),
  (1, 12, 1, 7),
  (1, 12, 1, 9),
  (1, 12, 1, 11),
  (1, 12, 2, 6),
  (1, 12, 2, 9),
  (1, 12, 2, 10),
  (1, 12, 4, 6)
]

def keysAtPart15 : Array (Key) := #[
  (1, 12, 4, 9),
  (1, 12, 4, 10),
  (1, 12, 6, 7),
  (1, 12, 6, 9),
  (1, 12, 6, 10),
  (1, 12, 6, 11),
  (1, 12, 7, 9),
  (1, 12, 7, 10),
  (1, 12, 9, 10),
  (1, 12, 9, 11),
  (1, 12, 10, 11),
  (1, 13, 0, 1),
  (1, 13, 0, 2),
  (1, 13, 0, 6),
  (1, 13, 0, 9),
  (1, 13, 0, 10),
  (1, 13, 0, 11),
  (1, 13, 1, 2),
  (1, 13, 1, 6),
  (1, 13, 1, 7)
]

def keysAtPart16 : Array (Key) := #[
  (1, 13, 1, 9),
  (1, 13, 1, 11),
  (1, 13, 2, 6),
  (1, 13, 2, 9),
  (1, 13, 2, 10),
  (1, 13, 6, 7),
  (1, 13, 6, 9),
  (1, 13, 6, 10),
  (1, 13, 6, 11),
  (1, 13, 7, 9),
  (1, 13, 7, 10),
  (1, 13, 9, 10),
  (1, 13, 9, 11),
  (1, 13, 10, 11),
  (2, 2148, 0, 0),
  (2, 13946, 0, 0),
  (2, 2149, 0, 0),
  (2, 99, 0, 0),
  (2, 2100, 0, 0),
  (2, 10292, 0, 0)
]

def keysAtPart17 : Array (Key) := #[
  (2, 14388, 0, 0),
  (2, 2146, 0, 0),
  (2, 2274, 0, 0),
  (2, 15933, 0, 0),
  (2, 14396, 0, 0),
  (2, 12473, 0, 0),
  (2, 1642, 0, 0),
  (2, 2273, 0, 0),
  (2, 15970, 0, 0),
  (2, 14444, 0, 0),
  (2, 3172, 0, 0),
  (2, 2658, 0, 0),
  (2, 3682, 0, 0),
  (2, 14517, 0, 0),
  (2, 2277, 0, 0),
  (2, 10421, 0, 0),
  (2, 15485, 0, 0),
  (2, 15420, 0, 0),
  (2, 12344, 0, 0),
  (2, 2660, 0, 0)
]

def keysAtPart18 : Array (Key) := #[
  (2, 9826, 0, 0),
  (2, 14010, 0, 0),
  (2, 12408, 0, 0),
  (2, 12409, 0, 0),
  (2, 13880, 0, 0),
  (2, 13433, 0, 0),
  (2, 14073, 0, 0),
  (2, 14525, 0, 0),
  (2, 3810, 0, 0),
  (2, 12411, 0, 0),
  (2, 13051, 0, 0),
  (2, 15613, 0, 0),
  (2, 2661, 0, 0),
  (2, 14900, 0, 0),
  (2, 2677, 0, 0),
  (2, 14973, 0, 0),
  (2, 9843, 0, 0),
  (2, 14908, 0, 0),
  (2, 11379, 0, 0),
  (2, 15475, 0, 0)
]

def keysAtPart19 : Array (Key) := #[
  (2, 13939, 0, 0),
  (2, 9779, 0, 0),
  (2, 1650, 0, 0),
  (2, 13881, 0, 0),
  (2, 5730, 0, 0),
  (2, 10997, 0, 0),
  (2, 13497, 0, 0),
  (2, 11890, 0, 0),
  (2, 13368, 0, 0),
  (2, 3811, 0, 0),
  (2, 13434, 0, 0),
  (2, 3683, 0, 0),
  (2, 2293, 0, 0),
  (2, 2229, 0, 0),
  (2, 16125, 0, 0),
  (2, 14009, 0, 0),
  (2, 15029, 0, 0),
  (2, 15037, 0, 0),
  (2, 1651, 0, 0),
  (2, 2789, 0, 0)
]

def keysAtPart20 : Array (Key) := #[
  (2, 2805, 0, 0),
  (2, 1139, 0, 0),
  (2, 1587, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 140 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))))) else (if i < 300 then (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))) else (if i < 360 then (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0))) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(362, 172), (349, 176), (142, 0)],
  [(114, 115), (120, 117), (131, 127), (134, 129), (364, 0)],
  [(116, 119), (122, 137), (123, 139), (338, 0)],
  [(262, 311), (269, 321), (270, 327), (271, 329), (346, 0)],
  [(406, 317), (267, 333), (268, 335), (358, 0)],
  [(267, 311), (275, 321), (280, 327), (282, 329), (346, 0)],
  [(90, 89), (93, 93), (101, 111), (340, 0)],
  [(89, 87), (101, 97), (106, 103), (108, 105), (384, 0)],
  [(91, 89), (94, 93), (340, 0)],
  [(84, 87), (90, 97), (91, 103), (92, 105), (384, 0)],
  [(410, 111), (412, 89), (411, 103), (340, 92), (85, 87), (95, 105), (348, 0)],
  [(410, 111), (413, 106), (83, 85), (88, 87), (96, 93), (105, 103), (107, 105), (380, 0)],
  [(100, 107), (409, 0)],
  [(415, 97), (389, 304), (414, 280), (229, 0)],
  [(240, 291), (251, 305), (344, 0)],
  [(417, 297), (389, 304), (416, 294), (247, 0)],
  [(149, 177), (150, 183), (151, 185), (152, 187), (153, 189), (349, 0)],
  [(323, 369), (332, 387), (405, 0)],
  [(316, 365), (321, 367), (328, 377), (332, 383), (333, 385), (398, 0)],
  [(116, 119), (117, 123), (122, 137), (123, 139), (420, 383), (418, 288), (223, 281), (233, 295), (234, 297), (237, 305), (421, 387), (338, 368), (317, 367), (322, 377), (324, 385), (382, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(284, 339), (285, 345), (286, 349), (287, 355), (288, 357), (289, 359), (387, 0)],
  [(290, 341), (295, 359), (339, 0)],
  [(339, 340), (424, 339), (296, 349), (297, 355), (298, 357), (387, 0)],
  [(423, 337), (424, 339), (425, 358), (305, 349), (309, 355), (310, 357), (376, 0)],
  [(116, 119), (122, 137), (422, 306), (230, 281), (238, 289), (248, 295), (252, 297), (257, 305), (426, 344), (291, 339), (299, 349), (300, 355), (301, 357), (360, 0)],
  [(228, 281), (236, 289), (246, 295), (250, 297), (255, 305), (256, 307), (352, 0)],
  [(406, 317), (408, 333), (428, 303), (427, 117), (358, 334), (407, 311), (276, 321), (281, 327), (283, 329), (346, 0)],
  [(428, 303), (429, 134), (125, 119), (139, 137), (140, 139), (426, 344), (291, 339), (299, 349), (300, 355), (301, 357), (360, 288), (238, 307), (421, 387), (338, 368), (317, 367), (322, 377), (323, 383), (324, 385), (382, 0)],
  [(428, 303), (312, 365), (317, 367), (322, 377), (323, 383), (324, 385), (398, 0)],
  [(406, 317), (408, 333), (388, 334), (276, 321), (281, 327), (346, 0)],
  [(406, 317), (408, 333), (428, 303), (349, 176), (403, 190), (159, 0)],
  [(428, 303), (155, 177), (160, 179), (402, 0)],
  [(428, 303), (434, 183), (433, 184), (156, 177), (161, 179), (402, 0)],
  [(204, 253), (207, 259), (210, 261), (217, 267), (218, 269), (221, 277), (222, 279), (351, 0)],
  [(206, 259), (209, 261), (211, 263), (218, 275), (219, 277), (220, 279), (357, 0)],
  [(268, 311), (283, 329), (432, 0)],
  [(406, 317), (408, 333), (261, 309), (266, 311), (274, 321), (278, 323), (279, 327), (283, 335), (370, 0)],
  [(406, 317), (408, 333), (148, 173), (174, 191), (362, 0)],
  [(141, 175), (142, 177), (143, 183), (144, 185), (145, 187), (146, 189), (147, 193), (148, 195), (334, 0)],
  [(406, 317), (408, 333), (441, 173), (440, 195), (362, 190), (154, 175), (159, 177), (173, 193), (334, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(428, 303), (291, 339), (299, 349), (300, 355), (301, 357), (360, 0)],
  [(406, 317), (408, 333), (179, 201), (190, 209), (194, 215), (198, 219), (386, 0)],
  [(428, 303), (354, 116), (110, 115), (119, 129), (121, 133), (427, 0)],
  [(288, 337), (298, 341), (301, 345), (307, 351), (310, 359), (355, 0)],
  [(79, 85), (84, 89), (85, 93), (86, 99), (88, 107), (89, 111), (353, 0)],
  [(428, 303), (86, 87), (98, 97), (102, 103), (103, 105), (384, 0)],
  [(82, 85), (92, 89), (95, 93), (103, 99), (107, 107), (108, 111), (353, 0)],
  [(286, 337), (296, 341), (299, 345), (302, 351), (305, 359), (355, 0)],
  [(313, 365), (322, 369), (325, 379), (328, 387), (393, 0)],
  [(428, 303), (431, 369), (451, 377), (421, 387), (392, 378), (319, 367), (329, 383), (330, 385), (398, 0)],
  [(428, 303), (451, 377), (452, 364), (311, 367), (314, 383), (315, 385), (382, 0)],
  [(428, 303), (234, 289), (240, 291), (252, 307), (367, 0)],
  [(85, 87), (93, 97), (94, 103), (95, 105), (96, 107), (97, 111), (348, 0)],
  [(81, 85), (91, 89), (102, 99), (353, 0)],
  [(447, 87), (449, 105), (455, 93), (456, 103), (348, 96), (80, 85), (90, 89), (98, 99), (353, 0)],
  [(287, 337), (297, 341), (300, 345), (306, 351), (309, 359), (355, 0)],
  [(428, 303), (446, 357), (447, 87), (449, 105), (450, 349), (458, 355), (384, 306), (257, 305), (360, 338), (423, 337), (443, 345), (290, 341), (293, 351), (295, 359), (355, 0)],
  [(237, 305), (238, 307), (453, 0)],
  [(460, 289), (457, 110), (101, 97), (106, 103), (459, 0)],
  [(406, 317), (408, 333), (6, 5), (21, 13), (26, 17), (33, 23), (383, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(406, 317), (408, 333), (9, 7), (13, 9), (16, 11), (23, 19), (24, 21), (26, 25), (27, 27), (361, 0)],
  [(406, 317), (408, 333), (1, 5), (12, 13), (13, 17), (15, 23), (383, 0)],
  [(406, 317), (408, 333), (5, 5), (20, 13), (24, 17), (32, 23), (383, 0)],
  [(406, 317), (408, 333), (336, 122), (361, 128), (127, 0)],
  [(406, 317), (408, 333), (428, 303), (466, 116), (404, 131), (110, 115), (118, 127), (119, 129), (121, 133), (427, 0)],
  [(430, 294), (233, 289), (248, 307), (368, 0)],
  [(428, 303), (415, 97), (468, 304), (237, 289), (247, 295), (257, 307), (414, 0)],
  [(428, 303), (223, 289), (224, 291), (229, 305), (230, 307), (344, 0)],
  [(406, 317), (408, 333), (428, 303), (462, 25), (464, 9), (465, 21), (383, 4), (0, 7), (2, 11), (4, 19), (7, 27), (467, 134), (115, 115), (125, 119), (133, 127), (135, 129), (137, 131), (138, 133), (470, 281), (469, 296), (234, 289), (252, 307), (417, 0)],
  [(428, 303), (234, 289), (252, 307), (417, 0)],
  [(428, 303), (470, 281), (472, 297), (415, 97), (414, 294), (239, 291), (247, 305), (344, 0)],
  [(230, 281), (248, 295), (252, 297), (257, 305), (430, 0)],
  [(115, 115), (125, 119), (133, 127), (135, 129), (137, 131), (138, 133), (470, 281), (472, 297), (474, 307), (473, 288), (233, 295), (237, 305), (430, 0)],
  [(406, 317), (408, 333), (475, 135), (437, 269), (429, 132), (121, 117), (129, 123), (438, 335), (436, 275), (388, 328), (439, 0)],
  [(442, 188), (158, 177), (171, 193), (172, 195), (350, 0)],
  [(428, 303), (311, 367), (313, 377), (314, 383), (315, 385), (382, 0)],
  [(16, 11), (18, 13), (25, 23), (342, 0)],
  [(475, 135), (38, 29), (46, 35), (52, 37), (56, 39), (65, 45), (66, 49), (67, 51), (68, 53), (69, 55), (479, 17), (343, 12), (8, 7), (12, 9), (19, 19), (20, 21), (21, 25), (22, 27), (336, 0)],
  [(475, 135), (8, 7), (12, 9), (18, 17), (19, 19), (20, 21), (21, 25), (22, 27), (336, 0)],
  [(268, 311), (276, 321), (281, 327), (283, 329), (346, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(475, 135), (0, 7), (1, 9), (3, 17), (4, 19), (5, 21), (6, 25), (7, 27), (336, 0)],
  [(111, 115), (126, 127), (127, 129), (128, 131), (476, 0)],
  [(110, 115), (118, 127), (119, 129), (120, 131), (476, 0)],
  [(475, 135), (484, 123), (485, 117), (11, 7), (15, 9), (25, 17), (29, 19), (32, 21), (33, 25), (34, 27), (336, 0)],
  [(406, 317), (408, 333), (482, 335), (484, 123), (485, 117), (486, 23), (483, 5), (363, 308), (258, 311), (260, 327), (261, 329), (335, 0)],
  [(482, 335), (484, 123), (485, 117), (486, 23), (259, 309), (263, 311), (272, 323), (273, 327), (274, 329), (481, 13), (471, 0)],
  [(406, 317), (408, 333), (482, 335), (484, 123), (485, 117), (486, 23), (488, 321), (483, 5), (365, 308), (258, 311), (260, 327), (335, 0)],
  [(406, 317), (408, 333), (482, 335), (38, 43), (39, 45), (40, 49), (41, 51), (369, 0)],
  [(204, 253), (207, 259), (210, 261), (217, 267), (218, 269), (221, 277), (222, 279), (351, 0)],
  [(406, 317), (408, 333), (482, 335), (488, 321), (489, 328), (487, 20), (261, 309), (266, 311), (278, 323), (279, 327), (17, 11), (491, 275), (370, 268), (203, 253), (206, 259), (209, 261), (211, 263), (213, 265), (219, 277), (220, 279), (356, 0)],
  [(482, 335), (477, 186), (157, 177), (168, 189), (169, 193), (170, 195), (359, 0)],
  [(428, 303), (484, 123), (485, 117), (431, 369), (492, 18), (421, 387), (480, 43), (10, 7), (28, 21), (30, 25), (31, 27), (374, 382), (320, 367), (331, 385), (401, 0)],
  [(428, 303), (156, 177), (161, 179), (165, 187), (166, 189), (402, 0)],
  [(428, 303), (488, 321), (352, 288), (478, 365), (231, 291), (232, 293), (235, 299), (419, 175), (494, 376), (318, 367), (326, 383), (327, 385), (495, 185), (493, 182), (155, 177), (160, 179), (162, 187), (163, 189), (402, 0)],
  [(428, 303), (492, 18), (496, 294), (28, 21), (233, 289), (239, 291), (241, 293), (245, 299), (375, 0)],
  [(484, 123), (485, 117), (373, 102), (480, 43), (81, 85), (87, 87), (104, 105), (379, 0)],
  [(428, 303), (498, 106), (83, 85), (88, 87), (105, 103), (107, 105), (380, 0)],
  [(428, 303), (475, 135), (484, 123), (485, 117), (492, 18), (497, 304), (10, 7), (14, 9), (28, 21), (30, 25), (31, 27), (237, 289), (247, 295), (253, 299), (372, 130), (410, 111), (412, 89), (455, 93), (114, 115), (124, 119), (131, 127), (134, 129), (136, 133), (499, 96), (99, 103), (100, 107), (373, 0)],
  [(428, 303), (475, 135), (484, 123), (485, 117), (492, 18), (500, 280), (10, 7), (14, 9), (28, 21), (30, 25), (31, 27), (223, 289), (224, 291), (227, 299), (229, 305), (372, 130), (114, 115), (131, 127), (134, 129), (136, 133), (377, 0)],
  [(484, 123), (485, 117), (290, 341), (293, 351), (294, 355), (480, 43), (385, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(484, 123), (485, 117), (502, 339), (480, 43), (378, 356), (298, 341), (307, 351), (308, 355), (385, 0)],
  [(428, 303), (286, 337), (292, 339), (299, 345), (303, 355), (304, 357), (381, 0)],
  [(428, 303), (155, 177), (160, 179), (162, 187), (163, 189), (164, 195), (504, 349), (503, 358), (295, 339), (309, 355), (310, 357), (376, 0)],
  [(428, 303), (423, 337), (443, 345), (503, 358), (295, 339), (309, 355), (310, 357), (360, 0)],
  [(428, 303), (482, 335), (286, 337), (292, 339), (299, 345), (303, 355), (304, 357), (442, 184), (156, 177), (161, 179), (167, 195), (381, 0)],
  [(152, 175), (162, 183), (165, 185), (493, 0)],
  [(482, 335), (286, 337), (299, 345), (488, 321), (501, 306), (508, 187), (243, 293), (248, 295), (254, 299), (257, 305), (505, 183), (507, 188), (153, 175), (166, 185), (477, 0)],
  [(428, 303), (226, 281), (234, 289), (240, 291), (242, 293), (249, 299), (251, 305), (252, 307), (492, 18), (375, 20), (28, 0)],
  [(406, 317), (408, 333), (482, 335), (484, 123), (485, 117), (488, 321), (480, 43), (490, 29), (369, 48), (48, 35), (54, 37), (58, 39), (62, 41), (75, 53), (76, 55), (510, 297), (501, 306), (509, 349), (230, 281), (238, 289), (248, 295), (254, 299), (257, 305), (506, 0)],
  [(484, 123), (485, 117), (488, 321), (511, 50), (480, 43), (490, 29), (49, 35), (55, 37), (74, 49), (77, 53), (78, 55), (341, 0)],
  [(484, 123), (485, 117), (203, 253), (206, 259), (209, 261), (211, 263), (213, 265), (216, 267), (218, 275), (219, 277), (220, 279), (488, 321), (481, 13), (371, 214), (490, 29), (184, 203), (194, 217), (196, 221), (512, 44), (47, 35), (53, 37), (57, 39), (70, 49), (71, 51), (72, 53), (73, 55), (343, 0)],
  [(204, 253), (207, 259), (210, 261), (217, 267), (218, 269), (221, 277), (222, 279), (351, 0)],
  [(202, 253), (205, 259), (208, 261), (212, 267), (213, 269), (214, 277), (215, 279), (351, 0)],
  [(406, 317), (408, 333), (475, 135), (482, 335), (484, 123), (485, 117), (404, 326), (480, 43), (265, 311), (390, 0)],
  [(475, 135), (484, 123), (485, 117), (514, 275), (488, 321), (492, 18), (10, 7), (14, 9), (28, 21), (30, 25), (31, 27), (372, 130), (516, 328), (261, 309), (266, 311), (439, 268), (513, 0)],
  [(514, 275), (515, 265), (203, 253), (206, 259), (209, 261), (211, 263), (216, 267), (219, 277), (220, 279), (371, 0)],
  [(406, 317), (408, 333), (482, 335), (181, 201), (192, 209), (196, 215), (199, 217), (200, 219), (345, 0)],
  [(37, 29), (44, 35), (50, 37), (56, 43), (57, 45), (58, 49), (59, 53), (60, 55), (341, 0)],
  [(406, 317), (408, 333), (482, 335), (264, 311), (272, 321), (277, 327), (278, 329), (335, 0)],
  [(406, 317), (408, 333), (482, 335), (175, 201), (183, 209), (184, 215), (185, 219), (386, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(475, 135), (484, 123), (180, 201), (185, 203), (188, 205), (195, 215), (198, 217), (200, 221), (201, 223), (347, 0)],
  [(406, 317), (408, 333), (482, 335), (176, 201), (186, 209), (187, 215), (188, 219), (386, 0)],
  [(406, 317), (408, 333), (475, 135), (482, 335), (484, 123), (485, 117), (520, 39), (521, 323), (480, 43), (517, 16), (390, 320), (9, 7), (13, 9), (16, 11), (23, 19), (24, 21), (26, 25), (27, 27), (259, 309), (273, 327), (444, 217), (522, 203), (524, 205), (361, 128), (404, 131), (130, 127), (399, 222), (523, 219), (182, 201), (193, 209), (395, 0)],
  [(484, 123), (485, 117), (486, 23), (225, 281), (233, 289), (244, 297), (247, 305), (248, 307), (481, 13), (368, 0)],
  [(406, 317), (408, 333), (482, 335), (258, 311), (259, 321), (260, 327), (261, 329), (335, 0)],
  [(482, 335), (484, 123), (485, 117), (486, 23), (514, 275), (515, 265), (520, 39), (480, 43), (481, 13), (341, 48), (62, 41), (74, 51), (508, 187), (517, 16), (521, 323), (527, 309), (16, 11), (23, 19), (24, 21), (519, 221), (368, 306), (526, 295), (243, 293), (254, 299), (423, 337), (443, 345), (506, 348), (505, 183), (507, 188), (153, 175), (166, 185), (477, 0)],
  [(475, 135), (484, 123), (485, 117), (520, 39), (480, 43), (399, 126), (112, 115), (132, 133), (391, 0)],
  [(428, 303), (484, 123), (485, 117), (520, 39), (528, 280), (480, 43), (224, 291), (225, 295), (227, 299), (230, 307), (341, 48), (62, 41), (74, 51), (521, 323), (527, 309), (519, 221), (529, 130), (114, 115), (131, 127), (134, 129), (136, 133), (377, 0)],
  [(484, 123), (485, 117), (520, 39), (80, 85), (99, 103), (100, 107), (480, 43), (396, 0)],
  [(428, 303), (484, 123), (485, 117), (520, 39), (455, 93), (448, 99), (410, 111), (412, 89), (480, 43), (531, 97), (396, 84), (79, 87), (82, 105), (348, 0)],
  [(428, 303), (484, 123), (485, 117), (520, 39), (480, 43), (341, 48), (62, 41), (74, 51), (517, 16), (16, 11), (23, 19), (24, 21), (526, 295), (410, 111), (412, 89), (448, 99), (455, 93), (532, 102), (531, 97), (81, 85), (87, 87), (104, 105), (379, 0)],
  [(428, 303), (530, 304), (229, 281), (247, 295), (253, 299), (257, 307), (455, 93), (410, 111), (533, 106), (83, 85), (88, 87), (100, 97), (105, 103), (107, 105), (380, 0)],
  [(428, 303), (484, 123), (485, 117), (520, 39), (534, 296), (480, 43), (226, 281), (240, 291), (244, 295), (249, 299), (251, 305), (252, 307), (341, 48), (397, 50), (74, 0)],
  [(428, 303), (83, 85), (88, 87), (96, 93), (100, 97), (105, 103), (107, 105), (109, 111), (380, 0)],
  [(428, 303), (319, 367), (329, 383), (330, 385), (398, 0)],
  [(428, 303), (484, 123), (485, 117), (520, 39), (480, 43), (341, 48), (62, 41), (74, 51), (517, 16), (521, 323), (527, 309), (16, 11), (23, 19), (24, 21), (519, 221), (526, 295), (421, 387), (431, 369), (537, 379), (400, 382), (320, 367), (331, 385), (401, 0)],
  [(428, 303), (482, 335), (484, 123), (485, 117), (514, 275), (515, 265), (520, 39), (261, 309), (266, 311), (274, 321), (480, 43), (439, 268), (341, 48), (211, 263), (513, 16), (518, 214), (62, 41), (74, 51), (16, 11), (23, 19), (24, 21), (184, 203), (187, 205), (189, 209), (194, 217), (197, 223), (508, 187), (526, 295), (535, 288), (223, 281), (231, 291), (232, 293), (234, 297), (235, 299), (237, 305), (238, 307), (419, 175), (478, 365), (538, 376), (318, 367), (326, 383), (327, 385), (435, 188), (495, 185), (163, 183), (477, 0)],
  [(406, 317), (408, 333), (482, 335), (178, 201), (189, 209), (195, 219), (395, 0)],
  [(406, 317), (408, 333), (482, 335), (182, 201), (193, 209), (201, 219), (395, 0)],
  [(475, 135), (484, 123), (536, 107), (445, 126), (461, 280), (112, 115), (132, 133), (223, 289), (229, 305), (230, 307), (391, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(542, 296), (226, 281), (251, 305), (454, 0)],
  [(406, 317), (408, 333), (482, 335), (514, 275), (177, 201), (189, 215), (191, 219), (192, 221), (521, 323), (527, 309), (518, 269), (439, 329), (525, 310), (263, 321), (265, 327), (366, 0)],
  [(482, 335), (514, 275), (520, 39), (518, 269), (521, 323), (527, 309), (544, 209), (517, 16), (439, 329), (519, 221), (16, 11), (23, 19), (24, 21), (444, 217), (522, 203), (524, 205), (525, 310), (526, 295), (263, 321), (265, 327), (516, 131), (541, 223), (543, 0)],
  [(521, 323), (527, 309), (545, 214), (519, 221), (540, 326), (525, 310), (265, 0)],
  [(406, 317), (408, 333), (482, 335), (35, 29), (45, 41), (46, 43), (47, 45), (48, 49), (49, 51), (527, 309), (546, 328), (266, 311), (274, 321), (369, 0)],
  [(406, 317), (408, 333), (482, 335), (484, 123), (485, 117), (547, 35), (490, 29), (480, 43), (369, 48), (390, 328), (54, 37), (75, 53), (76, 55), (539, 0)],
  [(484, 123), (485, 117), (520, 39), (547, 35), (490, 29), (548, 44), (480, 43), (53, 37), (61, 41), (70, 49), (72, 53), (73, 55), (394, 0)],
  [(484, 123), (485, 117), (547, 35), (261, 309), (266, 311), (274, 321), (480, 43), (490, 29), (549, 50), (55, 37), (71, 45), (74, 49), (77, 53), (78, 55), (341, 0)],
  [(547, 35), (41, 29), (55, 37), (67, 43), (71, 45), (74, 49), (77, 53), (78, 55), (341, 0)],
  [(484, 123), (485, 117), (547, 35), (550, 329), (551, 51), (480, 43), (546, 40), (51, 37), (62, 49), (63, 53), (64, 55), (341, 0)],
  [(484, 123), (485, 117), (520, 39), (547, 35), (551, 51), (552, 44), (480, 43), (53, 37), (61, 41), (70, 49), (72, 53), (73, 55), (394, 0)],
  [(475, 135), (482, 335), (484, 123), (485, 117), (547, 35), (550, 329), (551, 51), (553, 28), (263, 311), (272, 323), (273, 327), (488, 16), (480, 43), (36, 37), (39, 45), (40, 49), (42, 53), (43, 55), (463, 128), (337, 114), (113, 0)],
  [(406, 317), (408, 333), (482, 335), (550, 329), (553, 28), (554, 321), (335, 326), (490, 308), (260, 0)],
  [(475, 135), (482, 335), (484, 123), (485, 117), (547, 35), (550, 329), (551, 51), (553, 28), (555, 310), (480, 43), (36, 37), (39, 45), (40, 49), (42, 53), (43, 55), (258, 309), (264, 323), (265, 327), (337, 114), (444, 217), (519, 221), (522, 203), (524, 205), (540, 215), (541, 223), (112, 127), (354, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 483 then (if i < 443 then (if i < 423 then hintsAtPart0[i-403]?.getD [] else hintsAtPart1[i-423]?.getD []) else (if i < 463 then hintsAtPart2[i-443]?.getD [] else hintsAtPart3[i-463]?.getD [])) else (if i < 523 then (if i < 503 then hintsAtPart4[i-483]?.getD [] else hintsAtPart5[i-503]?.getD []) else (if i < 543 then hintsAtPart6[i-523]?.getD [] else hintsAtPart7[i-543]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (403+i)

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
theorem allSeedsChunk400 : (List.range' 400 3).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 403) : testSeed i = true := by
  have partition : List.range 403 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 3) := by decide +kernel
  have all : (List.range 403).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400]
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
theorem allRupChunk144 : (List.range' 144 10).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 154) : testRup i = true := by
  have partition : List.range 154 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 10) := by decide +kernel
  have all : (List.range 154).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 403 556 allSeeds
  · intro j lo hi
    have check := allRup (j-403) (by omega)
    have e : 403+(j-403) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29956_aux

theorem PEqualNP.Outside.L_lib_29956 :
    let N : List (List ℕ) := [[1, 7], [2, 9], [3, 11], [5, 12], [0, 6], [4, 6], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [3, 5], [5, 13], [4, 5]]
    ∀ M : List (List ℕ), M.length = 14 →
      (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 8 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29956_aux.verified M hM
