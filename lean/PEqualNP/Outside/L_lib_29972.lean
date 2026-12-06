import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29972_aux
def base : List (List ℕ) := [[1, 4], [2, 10], [3, 5], [5, 11], [1, 8], [6, 7], [0, 7], [0, 13], [2, 9], [1, 2], [2, 3], [5, 12], [5, 6], [0, 1]]
def n : ℕ := 14
def s : ℕ := 4
def t : ℕ := 13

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
  [5, 17],
  [5, 19],
  [5, 21],
  [7, 17],
  [7, 19],
  [7, 21],
  [11, 17],
  [11, 19],
  [11, 21],
  [13, 17],
  [13, 19],
  [13, 21],
  [15, 17],
  [15, 19],
  [15, 21],
  [17, 21],
  [17, 23],
  [17, 25],
  [19, 21],
  [19, 23]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [19, 25],
  [21, 23],
  [21, 25],
  [29, 35],
  [29, 37],
  [29, 43],
  [29, 45],
  [29, 47],
  [29, 51],
  [29, 53],
  [29, 55],
  [35, 37],
  [35, 39],
  [35, 41],
  [35, 43],
  [35, 45],
  [35, 47],
  [35, 53],
  [35, 55],
  [37, 39]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [37, 41],
  [37, 43],
  [37, 47],
  [37, 51],
  [37, 53],
  [37, 55],
  [39, 45],
  [39, 53],
  [41, 43],
  [41, 45],
  [41, 47],
  [41, 51],
  [41, 53],
  [41, 55],
  [43, 45],
  [43, 51],
  [43, 53],
  [45, 51],
  [45, 53],
  [45, 55]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [47, 51],
  [47, 53],
  [51, 53],
  [53, 55],
  [57, 59],
  [57, 77],
  [57, 83],
  [59, 65],
  [59, 69],
  [59, 71],
  [59, 73],
  [59, 75],
  [59, 77],
  [59, 79],
  [59, 81],
  [59, 83],
  [65, 71],
  [65, 77],
  [65, 83],
  [69, 77]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [69, 83],
  [71, 75],
  [71, 77],
  [71, 79],
  [71, 81],
  [71, 83],
  [73, 77],
  [73, 83],
  [75, 77],
  [75, 83],
  [77, 79],
  [77, 81],
  [79, 83],
  [81, 83],
  [85, 87],
  [85, 99],
  [85, 105],
  [85, 111],
  [87, 89],
  [87, 93]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [87, 97],
  [87, 99],
  [87, 101],
  [87, 103],
  [87, 109],
  [89, 99],
  [89, 105],
  [89, 111],
  [93, 99],
  [93, 105],
  [93, 111],
  [97, 99],
  [97, 105],
  [97, 111],
  [99, 101],
  [99, 103],
  [99, 105],
  [99, 109],
  [99, 111],
  [101, 105]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [101, 111],
  [103, 105],
  [103, 111],
  [105, 109],
  [109, 111],
  [141, 143],
  [141, 147],
  [141, 159],
  [141, 161],
  [141, 163],
  [141, 165],
  [141, 167],
  [143, 145],
  [143, 149],
  [143, 157],
  [143, 161],
  [143, 165],
  [143, 167],
  [145, 147],
  [145, 159]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [145, 161],
  [145, 163],
  [145, 165],
  [145, 167],
  [147, 149],
  [147, 157],
  [147, 161],
  [147, 167],
  [149, 159],
  [149, 161],
  [149, 163],
  [149, 165],
  [149, 167],
  [157, 159],
  [157, 161],
  [157, 163],
  [157, 165],
  [157, 167],
  [159, 161],
  [159, 167]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [161, 163],
  [161, 165],
  [163, 167],
  [165, 167],
  [171, 173],
  [171, 177],
  [171, 179],
  [171, 185],
  [173, 175],
  [173, 189],
  [173, 191],
  [173, 193],
  [173, 195],
  [175, 177],
  [175, 179],
  [175, 185],
  [177, 189],
  [177, 191],
  [177, 193],
  [177, 195]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [179, 189],
  [179, 191],
  [179, 193],
  [179, 195],
  [185, 189],
  [185, 191],
  [185, 193],
  [185, 195],
  [199, 201],
  [199, 207],
  [199, 213],
  [199, 215],
  [199, 217],
  [201, 203],
  [201, 209],
  [201, 217],
  [201, 219],
  [201, 221],
  [203, 207],
  [203, 213]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [203, 215],
  [203, 217],
  [207, 209],
  [207, 219],
  [207, 221],
  [209, 213],
  [209, 215],
  [209, 217],
  [213, 217],
  [213, 219],
  [213, 221],
  [215, 217],
  [215, 219],
  [215, 221],
  [217, 219],
  [217, 221],
  [259, 279],
  [261, 279],
  [263, 273],
  [263, 275]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [263, 279],
  [265, 279],
  [267, 273],
  [267, 275],
  [267, 279],
  [273, 279],
  [275, 279],
  [277, 279],
  [281, 289],
  [281, 297],
  [281, 299],
  [281, 303],
  [281, 305],
  [289, 291],
  [289, 293],
  [289, 295],
  [289, 297],
  [289, 299],
  [289, 303],
  [289, 305]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [289, 307],
  [291, 297],
  [291, 299],
  [293, 297],
  [293, 299],
  [293, 303],
  [293, 305],
  [295, 297],
  [297, 303],
  [297, 305],
  [297, 307],
  [299, 303],
  [299, 305],
  [303, 305],
  [309, 311],
  [309, 317],
  [309, 327],
  [311, 313],
  [311, 317],
  [311, 321]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [311, 323],
  [311, 325],
  [313, 317],
  [313, 323],
  [313, 327],
  [313, 329],
  [313, 335],
  [317, 321],
  [317, 323],
  [317, 327],
  [317, 329],
  [317, 335],
  [321, 323],
  [321, 327],
  [321, 329],
  [321, 335],
  [323, 325],
  [323, 327],
  [325, 327],
  [325, 329]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [325, 335],
  [337, 339],
  [337, 341],
  [337, 345],
  [337, 351],
  [337, 353],
  [337, 355],
  [339, 341],
  [339, 345],
  [339, 353],
  [341, 351],
  [341, 357],
  [341, 363],
  [345, 351],
  [345, 357],
  [345, 363],
  [351, 353],
  [353, 357],
  [353, 363],
  [142, 146, 158, 160, 162, 164, 166]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [172, 176, 178, 184],
  [28, 34, 36, 40, 44, 50, 52],
  [84, 88, 92, 96, 98, 100, 102, 108],
  [170, 174, 188, 190, 194, 312, 316, 320, 324, 326],
  [170, 174, 188, 190, 192, 194, 340, 344, 352, 354],
  [336, 340, 344, 352],
  [262, 266, 278],
  [20, 280, 290, 292, 294, 296, 298, 302, 304, 306],
  [16, 18, 28, 34, 38, 40, 42, 50, 52, 54],
  [28, 34, 38, 40, 42, 44, 46, 50, 52, 54],
  [58, 74, 76, 78, 80, 82, 140, 144, 148, 156],
  [28, 34, 36, 40, 44, 46, 52, 86, 98, 110],
  [84, 88, 92, 96, 100, 102, 108],
  [140, 142, 146, 160, 162, 164, 166],
  [198, 202, 208, 216, 218, 220],
  [4, 6, 10, 12, 14, 20, 22, 24, 212, 214, 258, 260, 262, 264, 266, 272, 274, 276],
  [56, 64, 68, 70, 72, 74, 78, 80, 272, 278],
  [58, 70, 76, 82],
  [16, 18, 20, 280, 290, 292, 294, 302, 304, 306],
  [34, 36, 44, 46, 50, 308, 310, 320, 322, 334]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [280, 288, 292, 296, 298, 302, 310, 322, 328, 334],
  [34, 36, 44, 46, 50, 52, 336, 338, 350, 362],
  [86, 98, 104, 110, 280, 288, 292, 296, 298, 304],
  [308, 312, 316, 320, 322, 324],
  [6, 16, 18, 22, 28, 38, 40, 42, 52, 54, 308, 312, 320, 322, 328, 334],
  [6, 12, 14, 16, 18, 22, 24, 28, 38, 54, 142, 146, 148, 156, 158, 162, 164, 200, 206, 216],
  [6, 10, 16, 18, 22, 28, 40, 42, 52, 54, 58, 64, 72, 74, 78, 140, 144, 160, 164, 166],
  [4, 16, 18, 56, 68, 70, 76, 78, 80, 82],
  [288, 296, 298, 302, 304, 336, 338, 350, 356, 362],
  [280, 288, 290, 292, 296, 302, 304],
  [6, 10, 16, 18, 22, 24, 28, 40, 42, 54, 58, 64, 72, 74, 78, 80, 140, 144, 160, 166],
  [36, 38, 42, 44, 46, 198, 202, 208, 218, 220],
  [179, 188, 190, 194, 312, 316, 320, 324, 326],
  [189],
  [324, 320, 316, 312, 170, 194, 174, 190],
  [337, 192, 170, 194, 174, 190],
  [79],
  [213],
  [215],
  [19, 276, 258, 260, 262, 264, 266, 272, 274]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [82, 80, 272, 68, 76, 4, 74, 140, 144, 148, 156],
  [351],
  [195],
  [275],
  [173, 337],
  [193],
  [177, 337],
  [337, 178],
  [262, 266, 4, 6, 22, 24, 20, 12, 14, 10, 272],
  [83, 278, 272],
  [65],
  [59, 278, 272],
  [278, 272, 70, 82],
  [297, 20, 18, 16],
  [280, 290, 296, 292, 20, 302, 304],
  [353, 298, 296, 304, 302, 288],
  [339],
  [345, 288, 304, 296, 302, 298, 336],
  [288, 298, 304, 296, 302, 336],
  [43]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [98, 96, 36, 34, 28, 40, 52, 44, 86],
  [96, 86, 34, 28, 40, 52, 44, 36],
  [86, 44, 34, 28, 40, 52, 36],
  [87],
  [279, 12, 24, 4, 22, 6, 20, 10, 14],
  [157],
  [278, 272, 144, 148, 140],
  [273],
  [141],
  [145],
  [149],
  [71],
  [337],
  [55],
  [17],
  [45],
  [34, 52, 40, 28],
  [74, 58, 164, 6, 22, 160, 10, 40, 4, 52, 28, 166],
  [58, 10, 6, 22, 160, 164, 40, 4, 52, 28, 166],
  [289, 20]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [304, 302, 20],
  [105],
  [111],
  [363],
  [29],
  [99],
  [47],
  [37],
  [52, 34],
  [59, 4],
  [311],
  [322, 308, 320, 34],
  [173, 312, 320, 316, 324],
  [190, 170, 326, 324, 320, 316, 312],
  [191],
  [327],
  [171],
  [304, 20],
  [20, 322, 328, 334],
  [317]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [221, 146, 22, 6, 24, 14, 38, 142, 12, 164, 158, 162],
  [201, 38],
  [142, 146, 162, 164, 24, 22, 6, 14, 38, 206, 12, 216],
  [143, 40, 4, 22, 6, 10, 52],
  [216, 146, 22, 6, 14, 38, 142, 12, 164, 24, 162, 158],
  [167, 38, 22, 6, 14, 24, 12],
  [164, 38, 22, 6, 14, 12, 24, 4, 40, 10, 52],
  [217, 38],
  [77, 160, 6, 166, 22, 40, 10, 24],
  [35, 6, 22, 10, 24, 14, 12, 4],
  [160, 58, 6, 166, 22, 40, 10, 24],
  [21],
  [329],
  [313],
  [321],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 140 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []) else (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])))) else (if i < 300 then (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []))) else (if i < 360 then (if i < 320 then rowsAtPart15[i-300]?.getD [] else (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD [])) else (if i < 380 then rowsAtPart18[i-360]?.getD [] else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 8),
  (1, 0, 2, 9),
  (1, 0, 2, 10),
  (1, 0, 3, 8),
  (1, 0, 3, 9),
  (1, 0, 3, 10),
  (1, 0, 5, 8),
  (1, 0, 5, 9),
  (1, 0, 5, 10),
  (1, 0, 6, 8),
  (1, 0, 6, 9),
  (1, 0, 6, 10),
  (1, 0, 7, 8),
  (1, 0, 7, 9),
  (1, 0, 7, 10),
  (1, 0, 8, 10),
  (1, 0, 8, 11),
  (1, 0, 8, 12),
  (1, 0, 9, 10),
  (1, 0, 9, 11)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 9, 12),
  (1, 0, 10, 11),
  (1, 0, 10, 12),
  (1, 1, 0, 3),
  (1, 1, 0, 4),
  (1, 1, 0, 7),
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 13),
  (1, 1, 3, 4),
  (1, 1, 3, 5),
  (1, 1, 3, 6),
  (1, 1, 3, 7),
  (1, 1, 3, 8),
  (1, 1, 3, 9),
  (1, 1, 3, 12),
  (1, 1, 3, 13),
  (1, 1, 4, 5)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 4, 6),
  (1, 1, 4, 7),
  (1, 1, 4, 9),
  (1, 1, 4, 11),
  (1, 1, 4, 12),
  (1, 1, 4, 13),
  (1, 1, 5, 8),
  (1, 1, 5, 12),
  (1, 1, 6, 7),
  (1, 1, 6, 8),
  (1, 1, 6, 9),
  (1, 1, 6, 11),
  (1, 1, 6, 12),
  (1, 1, 6, 13),
  (1, 1, 7, 8),
  (1, 1, 7, 11),
  (1, 1, 7, 12),
  (1, 1, 8, 11),
  (1, 1, 8, 12),
  (1, 1, 8, 13)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 9, 11),
  (1, 1, 9, 12),
  (1, 1, 11, 12),
  (1, 1, 12, 13),
  (1, 2, 0, 1),
  (1, 2, 0, 10),
  (1, 2, 0, 13),
  (1, 2, 1, 4),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 10),
  (1, 2, 1, 11),
  (1, 2, 1, 12),
  (1, 2, 1, 13),
  (1, 2, 4, 7),
  (1, 2, 4, 10),
  (1, 2, 4, 13),
  (1, 2, 6, 10)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 6, 13),
  (1, 2, 7, 9),
  (1, 2, 7, 10),
  (1, 2, 7, 11),
  (1, 2, 7, 12),
  (1, 2, 7, 13),
  (1, 2, 8, 10),
  (1, 2, 8, 13),
  (1, 2, 9, 10),
  (1, 2, 9, 13),
  (1, 2, 10, 11),
  (1, 2, 10, 12),
  (1, 2, 11, 13),
  (1, 2, 12, 13),
  (1, 3, 0, 1),
  (1, 3, 0, 7),
  (1, 3, 0, 10),
  (1, 3, 0, 13),
  (1, 3, 1, 2),
  (1, 3, 1, 4)
]

def keysAtPart5 : Array (Key) := #[
  (1, 3, 1, 6),
  (1, 3, 1, 7),
  (1, 3, 1, 8),
  (1, 3, 1, 9),
  (1, 3, 1, 12),
  (1, 3, 2, 7),
  (1, 3, 2, 10),
  (1, 3, 2, 13),
  (1, 3, 4, 7),
  (1, 3, 4, 10),
  (1, 3, 4, 13),
  (1, 3, 6, 7),
  (1, 3, 6, 10),
  (1, 3, 6, 13),
  (1, 3, 7, 8),
  (1, 3, 7, 9),
  (1, 3, 7, 10),
  (1, 3, 7, 12),
  (1, 3, 7, 13),
  (1, 3, 8, 10)
]

def keysAtPart6 : Array (Key) := #[
  (1, 3, 8, 13),
  (1, 3, 9, 10),
  (1, 3, 9, 13),
  (1, 3, 10, 12),
  (1, 3, 12, 13),
  (1, 5, 0, 1),
  (1, 5, 0, 3),
  (1, 5, 0, 9),
  (1, 5, 0, 10),
  (1, 5, 0, 11),
  (1, 5, 0, 12),
  (1, 5, 0, 13),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 8),
  (1, 5, 1, 10),
  (1, 5, 1, 12),
  (1, 5, 1, 13),
  (1, 5, 2, 3),
  (1, 5, 2, 9)
]

def keysAtPart7 : Array (Key) := #[
  (1, 5, 2, 10),
  (1, 5, 2, 11),
  (1, 5, 2, 12),
  (1, 5, 2, 13),
  (1, 5, 3, 4),
  (1, 5, 3, 8),
  (1, 5, 3, 10),
  (1, 5, 3, 13),
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 4, 11),
  (1, 5, 4, 12),
  (1, 5, 4, 13),
  (1, 5, 8, 9),
  (1, 5, 8, 10),
  (1, 5, 8, 11),
  (1, 5, 8, 12),
  (1, 5, 8, 13),
  (1, 5, 9, 10),
  (1, 5, 9, 13)
]

def keysAtPart8 : Array (Key) := #[
  (1, 5, 10, 11),
  (1, 5, 10, 12),
  (1, 5, 11, 13),
  (1, 5, 12, 13),
  (1, 6, 1, 2),
  (1, 6, 1, 4),
  (1, 6, 1, 5),
  (1, 6, 1, 8),
  (1, 6, 2, 3),
  (1, 6, 2, 10),
  (1, 6, 2, 11),
  (1, 6, 2, 12),
  (1, 6, 2, 13),
  (1, 6, 3, 4),
  (1, 6, 3, 5),
  (1, 6, 3, 8),
  (1, 6, 4, 10),
  (1, 6, 4, 11),
  (1, 6, 4, 12),
  (1, 6, 4, 13)
]

def keysAtPart9 : Array (Key) := #[
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 8, 10),
  (1, 6, 8, 11),
  (1, 6, 8, 12),
  (1, 6, 8, 13),
  (1, 7, 1, 2),
  (1, 7, 1, 5),
  (1, 7, 1, 8),
  (1, 7, 1, 9),
  (1, 7, 1, 10),
  (1, 7, 2, 3),
  (1, 7, 2, 6),
  (1, 7, 2, 10),
  (1, 7, 2, 11),
  (1, 7, 2, 12),
  (1, 7, 3, 5),
  (1, 7, 3, 8)
]

def keysAtPart10 : Array (Key) := #[
  (1, 7, 3, 9),
  (1, 7, 3, 10),
  (1, 7, 5, 6),
  (1, 7, 5, 11),
  (1, 7, 5, 12),
  (1, 7, 6, 8),
  (1, 7, 6, 9),
  (1, 7, 6, 10),
  (1, 7, 8, 10),
  (1, 7, 8, 11),
  (1, 7, 8, 12),
  (1, 7, 9, 10),
  (1, 7, 9, 11),
  (1, 7, 9, 12),
  (1, 7, 10, 11),
  (1, 7, 10, 12),
  (1, 9, 3, 13),
  (1, 9, 4, 13),
  (1, 9, 5, 10),
  (1, 9, 5, 11)
]

def keysAtPart11 : Array (Key) := #[
  (1, 9, 5, 13),
  (1, 9, 6, 13),
  (1, 9, 7, 10),
  (1, 9, 7, 11),
  (1, 9, 7, 13),
  (1, 9, 10, 13),
  (1, 9, 11, 13),
  (1, 9, 12, 13),
  (1, 10, 0, 4),
  (1, 10, 0, 8),
  (1, 10, 0, 9),
  (1, 10, 0, 11),
  (1, 10, 0, 12),
  (1, 10, 4, 5),
  (1, 10, 4, 6),
  (1, 10, 4, 7),
  (1, 10, 4, 8),
  (1, 10, 4, 9),
  (1, 10, 4, 11),
  (1, 10, 4, 12)
]

def keysAtPart12 : Array (Key) := #[
  (1, 10, 4, 13),
  (1, 10, 5, 8),
  (1, 10, 5, 9),
  (1, 10, 6, 8),
  (1, 10, 6, 9),
  (1, 10, 6, 11),
  (1, 10, 6, 12),
  (1, 10, 7, 8),
  (1, 10, 8, 11),
  (1, 10, 8, 12),
  (1, 10, 8, 13),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 11, 12),
  (1, 11, 0, 1),
  (1, 11, 0, 4),
  (1, 11, 0, 9),
  (1, 11, 1, 2),
  (1, 11, 1, 4),
  (1, 11, 1, 6)
]

def keysAtPart13 : Array (Key) := #[
  (1, 11, 1, 7),
  (1, 11, 1, 8),
  (1, 11, 2, 4),
  (1, 11, 2, 7),
  (1, 11, 2, 9),
  (1, 11, 2, 10),
  (1, 11, 2, 13),
  (1, 11, 4, 6),
  (1, 11, 4, 7),
  (1, 11, 4, 9),
  (1, 11, 4, 10),
  (1, 11, 4, 13),
  (1, 11, 6, 7),
  (1, 11, 6, 9),
  (1, 11, 6, 10),
  (1, 11, 6, 13),
  (1, 11, 7, 8),
  (1, 11, 7, 9),
  (1, 11, 8, 9),
  (1, 11, 8, 10)
]

def keysAtPart14 : Array (Key) := #[
  (1, 11, 8, 13),
  (1, 12, 0, 1),
  (1, 12, 0, 2),
  (1, 12, 0, 4),
  (1, 12, 0, 7),
  (1, 12, 0, 8),
  (1, 12, 0, 9),
  (1, 12, 1, 2),
  (1, 12, 1, 4),
  (1, 12, 1, 8),
  (1, 12, 2, 7),
  (1, 12, 2, 10),
  (1, 12, 2, 13),
  (1, 12, 4, 7),
  (1, 12, 4, 10),
  (1, 12, 4, 13),
  (1, 12, 7, 8),
  (1, 12, 8, 10),
  (1, 12, 8, 13),
  (2, 309, 0, 0)
]

def keysAtPart15 : Array (Key) := #[
  (2, 437, 0, 0),
  (2, 7517, 0, 0),
  (2, 7157, 0, 0),
  (2, 4980, 0, 0),
  (2, 884, 0, 0),
  (2, 373, 0, 0),
  (2, 8025, 0, 0),
  (2, 1042, 0, 0),
  (2, 786, 0, 0),
  (2, 18, 0, 0),
  (2, 469, 0, 0),
  (2, 5981, 0, 0),
  (2, 7029, 0, 0),
  (2, 820, 0, 0),
  (2, 948, 0, 0),
  (2, 7422, 0, 0),
  (2, 7161, 0, 0),
  (2, 6997, 0, 0),
  (2, 1810, 0, 0),
  (2, 3868, 0, 0)
]

def keysAtPart16 : Array (Key) := #[
  (2, 2909, 0, 0),
  (2, 7964, 0, 0),
  (2, 4957, 0, 0),
  (2, 4597, 0, 0),
  (2, 2842, 0, 0),
  (2, 7130, 0, 0),
  (2, 2874, 0, 0),
  (2, 790, 0, 0),
  (2, 6940, 0, 0),
  (2, 6525, 0, 0),
  (2, 6970, 0, 0),
  (2, 1972, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0)))) else (if i < 240 then (if i < 200 then (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0)) else (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0))) else (if i < 280 then (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0)) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(166, 171), (174, 175), (303, 0)],
  [(169, 173), (176, 177), (180, 179), (184, 185), (300, 0)],
  [(333, 189), (303, 326), (256, 309), (277, 323), (323, 0)],
  [(333, 189), (282, 341), (283, 345), (285, 353), (286, 355), (304, 0)],
  [(73, 59), (83, 71), (90, 77), (92, 83), (317, 0)],
  [(190, 199), (199, 203), (205, 209), (208, 217), (209, 219), (210, 221), (314, 0)],
  [(191, 199), (200, 203), (206, 209), (211, 217), (212, 219), (213, 221), (314, 0)],
  [(337, 213), (338, 215), (1, 5), (4, 7), (7, 11), (10, 13), (13, 15), (18, 21), (19, 23), (20, 25), (315, 0)],
  [(336, 79), (337, 213), (338, 215), (310, 58), (64, 57), (67, 65), (69, 71), (70, 73), (316, 278), (216, 259), (217, 261), (220, 263), (221, 265), (224, 267), (226, 275), (227, 277), (339, 19), (327, 16), (3, 7), (6, 11), (9, 13), (12, 15), (15, 21), (16, 23), (17, 25), (315, 0)],
  [(284, 337), (290, 341), (293, 345), (296, 353), (305, 0)],
  [(172, 173), (179, 177), (183, 179), (187, 185), (300, 0)],
  [(219, 263), (223, 267), (226, 279), (306, 0)],
  [(342, 195), (164, 171), (168, 175), (170, 191), (171, 193), (335, 0)],
  [(171, 173), (178, 177), (182, 179), (186, 185), (300, 0)],
  [(342, 195), (345, 193), (165, 171), (173, 175), (177, 191), (335, 0)],
  [(333, 189), (342, 195), (345, 193), (282, 341), (283, 345), (285, 353), (286, 355), (344, 173), (346, 177), (300, 184), (167, 171), (175, 175), (185, 191), (304, 0)],
  [(337, 213), (338, 215), (343, 275), (306, 278), (216, 259), (217, 261), (221, 265), (227, 277), (315, 0)],
  [(336, 79), (66, 57), (78, 65), (80, 69), (85, 71), (87, 73), (89, 75), (93, 81), (316, 0)],
  [(67, 59), (76, 71), (77, 77), (78, 83), (317, 0)],
  [(336, 79), (350, 65), (64, 57), (68, 69), (69, 71), (70, 73), (71, 75), (74, 81), (316, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(336, 79), (350, 65), (351, 59), (317, 76), (65, 57), (79, 69), (86, 73), (88, 75), (91, 81), (316, 0)],
  [(229, 281), (241, 291), (243, 293), (247, 295), (248, 303), (249, 305), (250, 307), (318, 0)],
  [(329, 288), (235, 295), (237, 299), (240, 307), (307, 0)],
  [(341, 351), (285, 337), (289, 339), (297, 357), (298, 363), (328, 0)],
  [(281, 337), (287, 341), (288, 345), (289, 353), (305, 0)],
  [(341, 351), (356, 339), (294, 357), (295, 363), (328, 0)],
  [(341, 351), (356, 339), (355, 353), (357, 345), (305, 340), (291, 357), (292, 363), (328, 0)],
  [(25, 29), (34, 35), (41, 37), (48, 41), (54, 45), (55, 51), (56, 53), (301, 0)],
  [(301, 50), (60, 47), (311, 110), (97, 85), (107, 89), (110, 93), (120, 101), (122, 103), (124, 109), (302, 0)],
  [(360, 98), (95, 85), (105, 89), (108, 93), (114, 101), (115, 103), (117, 109), (312, 0)],
  [(301, 50), (361, 96), (60, 47), (111, 99), (113, 111), (311, 0)],
  [(94, 85), (98, 89), (99, 93), (100, 97), (101, 99), (102, 101), (103, 103), (104, 109), (302, 0)],
  [(220, 263), (224, 267), (225, 273), (348, 0)],
  [(134, 143), (145, 147), (153, 159), (154, 161), (155, 163), (156, 165), (157, 167), (299, 0)],
  [(336, 79), (365, 157), (349, 83), (351, 59), (352, 70), (81, 75), (82, 77), (84, 81), (310, 0)],
  [(218, 263), (222, 267), (225, 279), (306, 0)],
  [(125, 143), (126, 147), (127, 159), (128, 161), (129, 163), (130, 165), (131, 167), (299, 0)],
  [(132, 143), (138, 147), (139, 159), (140, 161), (141, 163), (142, 165), (143, 167), (299, 0)],
  [(133, 143), (144, 147), (148, 159), (149, 161), (150, 163), (151, 165), (152, 167), (299, 0)],
  [(336, 79), (365, 157), (368, 141), (369, 145), (370, 149), (69, 59), (81, 75), (82, 77), (84, 81), (85, 83), (310, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(333, 189), (342, 195), (345, 193), (282, 341), (283, 345), (285, 353), (286, 355), (347, 178), (166, 171), (174, 175), (181, 191), (304, 0)],
  [(363, 87), (30, 29), (38, 35), (45, 37), (53, 41), (59, 45), (63, 53), (362, 0)],
  [(367, 273), (368, 141), (369, 145), (370, 149), (0, 5), (3, 7), (6, 11), (9, 13), (12, 15), (15, 21), (16, 23), (17, 25), (366, 278), (364, 0)],
  [(343, 275), (359, 43), (367, 273), (368, 141), (369, 145), (370, 149), (373, 55), (374, 17), (26, 29), (35, 35), (46, 39), (49, 41), (57, 51), (58, 53), (366, 278), (308, 18), (216, 259), (217, 261), (220, 263), (221, 265), (224, 267), (227, 277), (339, 0)],
  [(359, 43), (363, 87), (373, 55), (375, 45), (362, 36), (39, 39), (42, 47), (43, 51), (309, 0)],
  [(336, 79), (343, 275), (350, 65), (359, 43), (367, 273), (368, 141), (369, 145), (370, 149), (371, 71), (373, 55), (374, 17), (366, 278), (216, 259), (217, 261), (220, 263), (221, 265), (224, 267), (227, 277), (339, 19), (326, 72), (86, 77), (87, 83), (317, 0)],
  [(371, 71), (377, 74), (88, 77), (89, 83), (317, 0)],
  [(228, 281), (233, 291), (234, 293), (236, 297), (238, 303), (239, 305), (354, 0)],
  [(343, 275), (367, 273), (368, 141), (369, 145), (370, 149), (372, 337), (374, 17), (379, 289), (366, 278), (216, 259), (217, 261), (220, 263), (221, 265), (224, 267), (227, 277), (339, 19), (353, 297), (358, 298), (230, 281), (242, 291), (244, 293), (329, 0)],
  [(96, 85), (106, 89), (109, 93), (112, 97), (116, 99), (119, 101), (121, 103), (123, 109), (302, 0)],
  [(97, 85), (107, 89), (110, 93), (113, 97), (118, 99), (120, 101), (122, 103), (124, 109), (302, 0)],
  [(372, 337), (292, 341), (295, 345), (298, 353), (305, 0)],
  [(341, 351), (356, 339), (372, 337), (375, 45), (383, 363), (23, 35), (24, 37), (27, 47), (28, 51), (29, 53), (321, 0)],
  [(95, 85), (105, 89), (108, 93), (111, 97), (114, 101), (115, 103), (117, 109), (312, 0)],
  [(363, 87), (375, 45), (384, 29), (36, 35), (42, 37), (50, 41), (61, 53), (362, 0)],
  [(384, 29), (31, 35), (40, 41), (44, 53), (376, 0)],
  [(341, 351), (356, 339), (372, 337), (375, 45), (383, 363), (384, 29), (386, 47), (387, 37), (376, 40), (321, 50), (51, 0)],
  [(365, 157), (367, 273), (368, 141), (369, 145), (370, 149), (68, 69), (71, 75), (72, 77), (74, 81), (75, 83), (340, 0)],
  [(254, 309), (257, 313), (258, 317), (259, 321), (260, 323), (261, 325), (323, 0)],
  [(375, 45), (386, 47), (387, 37), (390, 311), (388, 52), (62, 51), (319, 334), (266, 313), (271, 317), (280, 325), (323, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(342, 195), (164, 171), (168, 175), (170, 191), (334, 0)],
  [(333, 189), (342, 195), (392, 173), (303, 174), (332, 179), (173, 177), (175, 185), (300, 0)],
  [(170, 173), (177, 177), (181, 179), (185, 185), (300, 0)],
  [(256, 309), (264, 313), (269, 317), (273, 321), (277, 323), (278, 325), (323, 0)],
  [(164, 173), (165, 177), (166, 179), (167, 185), (300, 0)],
  [(363, 87), (381, 105), (382, 111), (385, 99), (379, 289), (380, 302), (231, 281), (245, 293), (248, 297), (251, 299), (322, 0)],
  [(390, 311), (379, 289), (397, 304), (232, 281), (246, 293), (249, 297), (252, 299), (253, 303), (320, 0)],
  [(359, 43), (373, 55), (374, 17), (384, 29), (255, 309), (262, 313), (267, 321), (268, 323), (270, 329), (271, 335), (391, 34), (398, 20), (32, 39), (33, 41), (37, 53), (5, 7), (18, 19), (21, 23), (324, 0)],
  [(343, 275), (365, 157), (367, 273), (368, 141), (369, 145), (370, 149), (373, 55), (374, 17), (384, 29), (197, 201), (204, 207), (215, 217), (366, 278), (325, 18), (216, 259), (217, 261), (220, 263), (221, 265), (224, 267), (227, 277), (339, 0)],
  [(188, 199), (193, 203), (194, 209), (195, 217), (196, 219), (197, 221), (314, 0)],
  [(343, 275), (365, 157), (367, 273), (368, 141), (369, 145), (370, 149), (373, 55), (374, 17), (384, 29), (401, 201), (366, 278), (216, 259), (217, 261), (220, 263), (221, 265), (224, 267), (227, 277), (339, 19), (325, 158), (158, 161), (159, 167), (313, 0)],
  [(384, 29), (135, 161), (136, 165), (137, 167), (389, 59), (378, 0)],
  [(402, 206), (400, 221), (189, 199), (198, 203), (202, 209), (203, 219), (314, 0)],
  [(359, 43), (375, 45), (386, 47), (387, 37), (137, 143), (147, 147), (159, 159), (162, 163), (163, 165), (400, 221), (404, 216), (192, 199), (201, 203), (207, 209), (214, 219), (331, 0)],
  [(359, 43), (375, 45), (384, 29), (386, 47), (387, 37), (405, 167), (389, 59), (403, 143), (378, 160), (146, 147), (158, 159), (160, 163), (400, 221), (404, 216), (192, 199), (201, 203), (207, 209), (214, 219), (331, 0)],
  [(359, 43), (375, 45), (386, 47), (387, 37), (192, 199), (201, 203), (207, 209), (214, 219), (215, 221), (331, 0)],
  [(336, 79), (343, 275), (350, 65), (359, 43), (367, 273), (368, 141), (369, 145), (370, 149), (373, 55), (374, 17), (384, 29), (72, 59), (86, 73), (88, 75), (91, 81), (366, 278), (330, 18), (216, 259), (217, 261), (220, 263), (221, 265), (224, 267), (227, 277), (339, 0)],
  [(336, 79), (343, 275), (350, 65), (359, 43), (367, 273), (368, 141), (369, 145), (370, 149), (371, 71), (373, 55), (374, 17), (384, 29), (32, 39), (33, 41), (37, 53), (389, 59), (366, 278), (405, 167), (406, 164), (216, 259), (217, 261), (220, 263), (221, 265), (224, 267), (227, 277), (161, 161), (339, 19), (408, 77), (317, 82), (87, 73), (89, 75), (93, 81), (330, 0)],
  [(336, 79), (343, 275), (350, 65), (359, 43), (367, 273), (368, 141), (369, 145), (370, 149), (371, 71), (373, 55), (374, 17), (384, 29), (408, 77), (366, 278), (317, 82), (216, 259), (217, 261), (220, 263), (221, 265), (224, 267), (227, 277), (87, 73), (89, 75), (93, 81), (339, 19), (330, 0)],
  [(2, 5), (5, 7), (8, 11), (11, 13), (14, 15), (21, 23), (22, 25), (389, 59), (409, 35), (388, 52), (47, 39), (52, 41), (405, 167), (407, 217), (410, 160), (135, 143), (146, 147), (158, 159), (160, 163), (161, 165), (404, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(394, 191), (395, 327), (396, 171), (399, 317), (265, 313), (274, 321), (279, 325), (393, 0)],
  [(411, 21), (412, 329), (263, 323), (266, 335), (398, 0)],
  [(411, 21), (412, 329), (272, 323), (275, 335), (398, 0)],
  [(390, 311), (394, 191), (395, 327), (396, 171), (399, 317), (411, 21), (412, 329), (413, 313), (414, 321), (379, 289), (397, 304), (393, 324), (232, 281), (246, 293), (249, 297), (252, 299), (253, 303), (276, 323), (280, 335), (320, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 372 then (if i < 352 then hintsAtPart0[i-332]?.getD [] else hintsAtPart1[i-352]?.getD []) else (if i < 392 then hintsAtPart2[i-372]?.getD [] else (if i < 412 then hintsAtPart3[i-392]?.getD [] else hintsAtPart4[i-412]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (332+i)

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
theorem allSeedsChunk320 : (List.range' 320 12).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 332) : testSeed i = true := by
  have partition : List.range 332 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 12) := by decide +kernel
  have all : (List.range 332).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320]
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
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 84) : testRup i = true := by
  have partition : List.range 84 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) := by decide +kernel
  have all : (List.range 84).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 332 415 allSeeds
  · intro j lo hi
    have check := allRup (j-332) (by omega)
    have e : 332+(j-332) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29972_aux

theorem PEqualNP.Outside.L_lib_29972 :
    let N : List (List ℕ) := [[1, 4], [2, 10], [3, 5], [5, 11], [1, 8], [6, 7], [0, 7], [0, 13], [2, 9], [1, 2], [2, 3], [5, 12], [5, 6], [0, 1]]
    ∀ M : List (List ℕ), M.length = 14 →
      (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 13 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29972_aux.verified M hM
