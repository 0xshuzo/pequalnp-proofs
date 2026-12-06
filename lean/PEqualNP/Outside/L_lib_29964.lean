import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29964_aux
def base : List (List ℕ) := [[1, 2], [2, 9], [3, 12], [4, 6], [5, 6], [0, 10], [5, 13], [1, 8], [0, 1], [2, 11], [0, 7], [2, 3], [3, 4], [0, 5]]
def n : ℕ := 14
def s : ℕ := 5
def t : ℕ := 10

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
  [7, 9],
  [7, 11],
  [7, 17],
  [7, 19],
  [7, 23],
  [9, 15],
  [9, 19],
  [9, 21],
  [9, 23],
  [9, 25],
  [11, 15],
  [11, 17],
  [11, 19],
  [11, 21],
  [11, 23],
  [11, 25],
  [13, 19],
  [13, 23],
  [15, 19],
  [15, 23]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [15, 25],
  [17, 25],
  [19, 21],
  [19, 25],
  [19, 27],
  [21, 23],
  [21, 25],
  [23, 25],
  [23, 27],
  [29, 37],
  [29, 39],
  [29, 43],
  [29, 45],
  [29, 53],
  [35, 37],
  [35, 39],
  [35, 43],
  [35, 45],
  [35, 53],
  [37, 41]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [37, 49],
  [37, 51],
  [37, 55],
  [39, 41],
  [39, 49],
  [39, 51],
  [39, 55],
  [41, 43],
  [41, 45],
  [41, 53],
  [43, 51],
  [43, 55],
  [45, 51],
  [45, 55],
  [49, 53],
  [51, 53],
  [53, 55],
  [57, 59],
  [57, 65],
  [57, 71]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [57, 73],
  [57, 75],
  [57, 77],
  [57, 79],
  [59, 67],
  [59, 69],
  [59, 83],
  [65, 67],
  [65, 69],
  [65, 71],
  [65, 73],
  [65, 77],
  [65, 79],
  [65, 83],
  [67, 69],
  [67, 71],
  [67, 73],
  [67, 75],
  [67, 77],
  [67, 79]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [69, 71],
  [69, 73],
  [69, 75],
  [69, 77],
  [69, 79],
  [71, 79],
  [71, 83],
  [73, 83],
  [75, 83],
  [77, 79],
  [77, 83],
  [79, 83],
  [85, 87],
  [85, 89],
  [85, 95],
  [85, 99],
  [85, 101],
  [85, 105],
  [85, 109],
  [85, 111]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [87, 89],
  [87, 95],
  [87, 109],
  [87, 111],
  [89, 95],
  [89, 99],
  [89, 101],
  [89, 103],
  [89, 105],
  [89, 107],
  [89, 111],
  [95, 99],
  [95, 101],
  [95, 103],
  [95, 105],
  [95, 109],
  [95, 111],
  [99, 109],
  [99, 111],
  [101, 109]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [101, 111],
  [103, 109],
  [105, 109],
  [105, 111],
  [107, 109],
  [109, 111],
  [113, 115],
  [113, 119],
  [113, 127],
  [113, 129],
  [113, 131],
  [113, 135],
  [115, 117],
  [115, 119],
  [115, 127],
  [115, 129],
  [115, 137],
  [115, 139],
  [117, 119],
  [117, 127]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [117, 129],
  [117, 131],
  [117, 135],
  [119, 129],
  [119, 131],
  [119, 135],
  [119, 137],
  [119, 139],
  [127, 129],
  [127, 131],
  [127, 135],
  [127, 137],
  [127, 139],
  [129, 131],
  [129, 135],
  [129, 137],
  [129, 139],
  [131, 137],
  [131, 139],
  [135, 137]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [135, 139],
  [143, 145],
  [143, 147],
  [143, 149],
  [143, 153],
  [143, 155],
  [143, 157],
  [143, 159],
  [143, 163],
  [143, 165],
  [143, 167],
  [145, 147],
  [145, 153],
  [145, 155],
  [145, 157],
  [145, 159],
  [145, 163],
  [145, 167],
  [147, 149],
  [147, 155]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [147, 157],
  [147, 159],
  [147, 163],
  [147, 165],
  [147, 167],
  [149, 153],
  [149, 155],
  [149, 157],
  [149, 159],
  [149, 163],
  [149, 167],
  [153, 155],
  [153, 157],
  [153, 159],
  [153, 163],
  [153, 165],
  [153, 167],
  [155, 157],
  [155, 159],
  [155, 163]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [155, 165],
  [155, 167],
  [157, 159],
  [157, 163],
  [157, 165],
  [157, 167],
  [159, 163],
  [159, 165],
  [159, 167],
  [163, 165],
  [163, 167],
  [165, 167],
  [169, 175],
  [169, 183],
  [169, 185],
  [169, 187],
  [169, 191],
  [173, 175],
  [173, 183],
  [173, 185]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [173, 187],
  [173, 191],
  [175, 177],
  [175, 193],
  [177, 183],
  [177, 185],
  [177, 187],
  [177, 191],
  [183, 193],
  [185, 193],
  [187, 193],
  [191, 193],
  [229, 231],
  [229, 235],
  [229, 237],
  [229, 245],
  [229, 251],
  [231, 233],
  [231, 235],
  [231, 237]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [231, 243],
  [231, 245],
  [231, 247],
  [231, 249],
  [231, 251],
  [233, 235],
  [233, 245],
  [233, 251],
  [235, 237],
  [235, 245],
  [235, 249],
  [237, 243],
  [237, 245],
  [237, 247],
  [237, 249],
  [237, 251],
  [243, 245],
  [243, 247],
  [243, 251],
  [245, 247]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [245, 249],
  [245, 251],
  [247, 251],
  [249, 251],
  [253, 261],
  [253, 263],
  [253, 267],
  [253, 269],
  [253, 277],
  [259, 261],
  [259, 263],
  [259, 267],
  [259, 269],
  [259, 277],
  [261, 265],
  [261, 269],
  [261, 273],
  [261, 279],
  [263, 265],
  [263, 269]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [263, 273],
  [263, 279],
  [265, 267],
  [265, 269],
  [265, 277],
  [267, 279],
  [269, 277],
  [269, 279],
  [273, 277],
  [277, 279],
  [309, 311],
  [309, 317],
  [309, 323],
  [309, 325],
  [309, 329],
  [309, 333],
  [311, 335],
  [317, 321],
  [317, 325],
  [317, 329]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [317, 333],
  [317, 335],
  [319, 323],
  [319, 325],
  [319, 329],
  [319, 333],
  [321, 323],
  [321, 325],
  [321, 329],
  [321, 333],
  [321, 335],
  [323, 335],
  [325, 333],
  [325, 335],
  [329, 333],
  [329, 335],
  [333, 335],
  [337, 339],
  [337, 351],
  [337, 353]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [337, 355],
  [337, 357],
  [337, 359],
  [339, 341],
  [339, 347],
  [339, 349],
  [339, 353],
  [339, 363],
  [341, 351],
  [341, 353],
  [341, 355],
  [341, 357],
  [341, 359],
  [347, 351],
  [347, 353],
  [347, 355],
  [347, 357],
  [347, 359],
  [349, 351],
  [349, 353]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [349, 355],
  [349, 357],
  [349, 359],
  [351, 353],
  [351, 363],
  [353, 355],
  [353, 357],
  [353, 359],
  [353, 363],
  [355, 363],
  [357, 363],
  [359, 363],
  [367, 369],
  [367, 373],
  [367, 389],
  [369, 371],
  [369, 381],
  [369, 383],
  [369, 387],
  [371, 373]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [371, 389],
  [373, 381],
  [373, 383],
  [373, 387],
  [381, 389],
  [383, 389],
  [387, 389],
  [368, 372, 388],
  [142, 146, 152, 154, 156, 158, 162, 166],
  [14, 16, 18, 20, 56, 64, 66, 68, 78, 82],
  [114, 118, 126, 130, 134, 138, 144, 148, 156, 164],
  [114, 118, 126, 130, 134, 144, 148, 156, 164, 166],
  [142, 144, 154, 156, 158, 164, 346, 348, 358, 362],
  [142, 144, 146, 148, 152, 154, 156, 158, 162, 164],
  [112, 116, 136, 138, 338, 350, 352, 354, 356, 358],
  [142, 144, 152, 154, 156, 158, 162, 164, 166, 346],
  [308, 316, 318, 320, 332, 334],
  [84, 86, 88, 98, 100, 102, 104, 108, 110, 142, 144, 148, 152, 154, 156, 158, 164, 166],
  [84, 88, 94, 108, 110],
  [8, 14, 16, 18, 20, 22, 56, 66, 68, 82, 112, 118, 136, 138]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [58, 64, 66, 70, 72, 74, 78, 144, 152, 166],
  [142, 144, 154, 156, 158, 162, 164, 346, 348, 362],
  [8, 10, 18, 22, 24, 146, 152, 154, 156, 166],
  [6, 8, 14, 16, 18, 20, 22, 24, 112, 138],
  [8, 10, 18, 22, 56, 68, 70, 72, 76, 82, 146, 152, 154, 156, 164, 166],
  [14, 16, 18, 20, 22, 56, 64, 66, 68, 82],
  [84, 86, 88, 98, 100, 104, 108, 142, 144, 148, 152, 154, 156, 164, 174, 186, 190],
  [6, 14, 20, 24, 84, 94, 100, 102, 106, 110, 310, 322, 328, 332],
  [168, 172, 176, 192],
  [28, 34, 36, 38, 40, 50, 52, 54],
  [252, 258, 260, 262, 264, 276, 278],
  [8, 10, 18, 24, 146, 152, 154, 156, 162, 166],
  [14, 18, 20, 22, 24, 336, 346, 348, 352, 362],
  [94, 102, 106, 110, 142, 144, 146, 154, 156, 164, 308, 310, 322, 324, 328, 332],
  [88, 98, 100, 104, 108, 110, 230, 234, 242, 246, 366, 370, 382, 386],
  [58, 64, 70, 72, 74, 76, 78, 112, 116, 138],
  [8, 10, 24, 146, 152, 154, 156, 158, 162, 166],
  [8, 12, 14, 20, 24, 26, 86, 88, 98, 104, 108, 110, 370, 380, 382, 386],
  [36, 38, 42, 44, 52, 142, 146, 152, 162, 166, 230, 236, 244, 246, 250],
  [228, 230, 232, 234, 236, 242, 246, 248, 250]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [142, 146, 152, 158, 166, 230, 236, 242, 244, 250, 260, 262, 266, 268, 276],
  [112, 114, 130, 134, 138, 234, 236, 242, 246, 250, 316, 322, 324, 328, 332],
  [144, 146, 152, 156, 166, 308, 320, 324, 328, 334],
  [144, 146, 152, 164, 166, 308, 320, 328, 332, 334],
  [118, 126, 128, 138, 142, 144, 148, 158, 162, 164, 228, 232, 242, 244, 246, 248],
  [28, 34, 40, 48, 50, 54, 144, 146, 152, 158, 162, 166],
  [142, 144, 146, 148, 152, 158, 162, 164, 182, 184, 228, 230, 232, 236, 242, 244, 246, 248],
  [94, 98, 100, 108, 142, 144, 146, 158, 162, 166, 228, 230, 242, 244, 246, 250],
  [86, 94, 98, 100, 102, 106, 144, 146, 164, 166, 308, 328, 332, 334],
  [94, 98, 100, 110, 142, 144, 146, 158, 162, 164, 228, 230, 242, 244, 246, 248],
  [114, 118, 126, 128, 130, 134, 144, 148, 164, 166],
  [308, 316, 318, 320, 334, 336, 340, 346, 348, 362],
  [112, 116, 128, 136, 138, 338, 350, 354, 356, 358],
  [144, 146, 152, 162, 166, 252, 258, 264, 272, 278],
  [183],
  [185],
  [77, 18, 20, 14, 16],
  [71, 18, 20, 14, 16],
  [69, 166, 144, 152],
  [73, 16, 14, 20, 18, 64, 68, 78, 66]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [16, 18, 14, 20, 78, 64, 66, 58, 144, 152, 166],
  [113, 144, 148, 164, 166],
  [337, 128, 112, 138, 136, 116],
  [351, 308, 320, 318, 334, 316, 324],
  [363, 128, 112, 138, 116, 136],
  [357, 18, 14, 20, 22, 24],
  [317, 152, 164, 166, 144, 146],
  [117, 166, 164, 144, 148],
  [137, 166, 164, 144, 148],
  [22, 348, 116, 136, 128, 138, 20, 14, 18, 346, 24, 112],
  [347, 138, 116, 136, 112, 128],
  [139, 166, 164, 144, 148],
  [349, 128, 116, 136, 138, 112],
  [64, 66, 14, 20, 18, 78, 16, 144, 152, 166],
  [66, 78, 20, 8, 18, 22, 16, 118, 112, 136, 138, 14, 144, 152, 166],
  [78, 118, 116, 138, 20, 8, 18, 22, 16, 112, 136, 14, 144, 152, 166],
  [79, 18, 20, 22, 14, 16],
  [64, 78, 112, 116, 138, 14, 20, 18, 16, 144, 152, 166],
  [37, 50, 28, 144, 146, 152, 158, 162, 166],
  [55, 36, 142, 146, 152, 162, 166, 230, 236, 244, 246, 250]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [52, 44, 38, 50, 28, 36, 142, 146, 152, 162, 166, 230, 236, 244, 246, 250],
  [53, 54, 28, 50, 144, 146, 152, 158, 162, 166],
  [51, 236, 146, 152, 162, 166, 230, 142, 244, 246, 250],
  [251, 230, 142, 162, 164, 144, 146, 148, 152, 158, 242],
  [37, 50, 144, 146, 152, 158, 162, 166],
  [269],
  [260, 262, 276, 158, 166, 146, 152, 142, 230, 250, 242, 244, 236],
  [261, 146, 162, 166, 144, 152],
  [252, 278, 264, 258, 152, 162, 166, 144, 146],
  [108, 100, 228, 246, 142, 144, 146, 158, 162, 166, 230, 94, 242, 244, 250],
  [100, 94, 246, 142, 144, 146, 158, 162, 164, 242, 230, 244, 228, 248, 166, 250],
  [94, 246, 142, 144, 146, 158, 162, 164, 242, 230, 244, 228, 248, 166, 250],
  [389, 104, 108, 88, 98, 230, 234, 242, 246, 100, 110],
  [387],
  [105],
  [373, 234, 88, 230, 98, 242, 246, 100, 110, 108],
  [234, 246, 88, 230, 98, 242, 108, 100, 110, 388],
  [163, 10, 8, 18, 146, 152, 24, 22, 166],
  [235, 158, 162, 142, 164, 144, 146, 148, 152, 230, 242, 246],
  [234, 98, 230, 246, 242, 108, 100, 110, 88]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [99],
  [245, 228, 246, 234, 242, 250, 230],
  [14, 20, 24, 136, 138, 18, 22, 116, 112, 8, 16, 144, 152, 166],
  [325, 332, 164, 166, 144, 146, 152, 328],
  [332, 328, 164, 166, 144, 146, 152, 234, 246, 138, 236, 242, 112, 134, 250, 130, 114],
  [328, 134, 144, 166, 146, 156, 164, 234, 246, 138, 236, 242, 112, 152, 250, 130, 114],
  [329],
  [165],
  [145],
  [263, 162, 152, 166, 146],
  [115, 228, 142, 162, 242, 232, 158, 138, 148, 244, 246, 248],
  [237, 250, 246, 234, 142, 146, 162, 158, 166, 242],
  [277, 162, 152, 166, 146],
  [230, 246, 242, 158, 166, 146, 152, 142, 162, 148],
  [127, 246, 146, 156, 166, 138, 234, 242, 112, 152, 250, 236, 114],
  [135, 228, 142, 162, 242, 232, 248, 158, 246, 148, 244],
  [246, 242, 142, 162, 158, 166, 146, 156, 152],
  [242, 142, 166, 146, 152, 158, 162, 156],
  [34, 40, 54, 28, 50, 146, 152, 158, 162, 166, 52],
  [35, 52, 236, 36, 142, 146, 152, 162, 166, 230, 246, 244, 250]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [28, 38, 52, 36, 142, 146, 152, 162, 166, 230, 236, 244, 246, 250],
  [38, 52, 236, 36, 142, 146, 152, 162, 166, 230, 246, 244, 250],
  [52, 236, 152, 158, 162, 166, 146, 142, 230, 246, 244, 250],
  [142, 162, 152, 158, 146, 166, 156],
  [53, 50, 146, 152, 158, 162, 166],
  [8, 16, 24, 156, 146, 152, 158, 162, 166],
  [9, 128, 136, 138, 116, 112],
  [24, 8, 156, 146, 152, 158, 162, 166],
  [115, 162, 166, 156, 146, 158, 152],
  [8, 162, 152, 146, 166, 158, 156],
  [162, 158, 166, 152, 146, 156],
  [129, 154, 156, 148, 142, 158],
  [22, 18, 24, 16, 8, 163, 146, 152, 166],
  [95, 110, 154, 142, 108, 152, 156, 148, 158, 166],
  [308, 320, 154, 110, 142, 146, 94, 102, 106, 332, 166, 152, 156],
  [369, 86, 110, 26, 20, 24, 8, 108, 14, 12, 88],
  [381],
  [23, 382, 14, 20, 24, 8, 108, 86, 110, 88, 370],
  [373, 10, 14, 20, 24, 8, 108, 86, 88, 163, 146, 152, 110, 166],
  [10, 86, 14, 20, 24, 8, 108, 110, 88, 163, 146, 152, 166, 368]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [11, 24, 8, 163, 146, 152, 166],
  [88, 108, 24, 8, 14, 110, 20, 163, 146, 152, 166, 26, 12, 94],
  [309, 94, 110, 24, 20, 6, 14, 106, 100, 102, 84],
  [332, 94, 110, 142, 146, 154, 102, 106, 308, 166, 152, 156, 100, 86],
  [108, 20, 142, 146, 166, 152, 156, 24, 110, 6, 14, 8, 26, 12, 158],
  [19, 24, 142, 146, 166, 152, 156, 110, 8, 158],
  [24, 158, 142, 146, 166, 152, 156, 8, 110],
  [158, 110, 8, 152, 146, 166, 142, 156],
  [25, 154, 156, 8, 152, 146, 166, 112, 116, 138],
  [18, 14, 24, 8, 112, 20, 138, 156, 154, 146, 152, 162, 166],
  [333, 146, 166, 156, 152],
  [191],
  [149],
  [187],
  [111, 100, 174, 154, 152, 88, 142, 86, 156],
  [20, 14, 24, 152, 166, 94, 110, 309, 106, 100, 102, 84],
  [21, 24, 154, 146, 152, 162, 156, 166],
  [25, 154, 156, 152, 146, 166],
  [163, 8, 154, 152, 156, 146, 166, 174],
  [111, 142, 154, 152, 174, 156]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [84, 14, 146, 154, 166, 152, 156, 100, 86, 20, 142, 174, 88],
  [373, 14, 110, 20, 24, 8, 26, 88, 12, 86, 108],
  [14, 86, 88, 8, 146, 154, 166, 152, 156, 100, 174],
  [15, 8, 154, 146, 152, 156, 162, 166],
  [101],
  [175],
  [87],
  [143],
  [155],
  [8, 88, 152, 156, 162, 166, 146],
  [129, 166, 156],
  [146, 166, 152, 156],
  [166, 156, 152],
  [156, 152],
  [341, 112, 136, 138, 116],
  [230, 242, 152],
  [242, 332, 152],
  [243, 152],
  [363, 112, 136, 138, 116],
  [355, 320, 316, 308, 318, 334]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [337, 116, 112, 136, 138],
  [359, 320, 316, 308, 318, 334],
  [349, 116, 112, 136, 138],
  [152],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 280 then (if i < 140 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []))) else (if i < 200 then (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])) else (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD [])))) else (if i < 420 then (if i < 340 then (if i < 300 then rowsAtPart14[i-280]?.getD [] else (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD [])) else (if i < 380 then (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []) else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD []))) else (if i < 480 then (if i < 440 then rowsAtPart21[i-420]?.getD [] else (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD [])) else (if i < 520 then (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD []) else (if i < 540 then rowsAtPart26[i-520]?.getD [] else rowsAtPart27[i-540]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 3, 4),
  (1, 0, 3, 5),
  (1, 0, 3, 8),
  (1, 0, 3, 9),
  (1, 0, 3, 11),
  (1, 0, 4, 7),
  (1, 0, 4, 9),
  (1, 0, 4, 10),
  (1, 0, 4, 11),
  (1, 0, 4, 12),
  (1, 0, 5, 7),
  (1, 0, 5, 8),
  (1, 0, 5, 9),
  (1, 0, 5, 10),
  (1, 0, 5, 11),
  (1, 0, 5, 12),
  (1, 0, 6, 9),
  (1, 0, 6, 11),
  (1, 0, 7, 9),
  (1, 0, 7, 11)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 7, 12),
  (1, 0, 8, 12),
  (1, 0, 9, 10),
  (1, 0, 9, 12),
  (1, 0, 9, 13),
  (1, 0, 10, 11),
  (1, 0, 10, 12),
  (1, 0, 11, 12),
  (1, 0, 11, 13),
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 7),
  (1, 1, 0, 8),
  (1, 1, 0, 12),
  (1, 1, 3, 4),
  (1, 1, 3, 5),
  (1, 1, 3, 7),
  (1, 1, 3, 8),
  (1, 1, 3, 12),
  (1, 1, 4, 6)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 4, 10),
  (1, 1, 4, 11),
  (1, 1, 4, 13),
  (1, 1, 5, 6),
  (1, 1, 5, 10),
  (1, 1, 5, 11),
  (1, 1, 5, 13),
  (1, 1, 6, 7),
  (1, 1, 6, 8),
  (1, 1, 6, 12),
  (1, 1, 7, 11),
  (1, 1, 7, 13),
  (1, 1, 8, 11),
  (1, 1, 8, 13),
  (1, 1, 10, 12),
  (1, 1, 11, 12),
  (1, 1, 12, 13),
  (1, 2, 0, 1),
  (1, 2, 0, 4),
  (1, 2, 0, 7)
]

def keysAtPart3 : Array (Key) := #[
  (1, 2, 0, 8),
  (1, 2, 0, 9),
  (1, 2, 0, 10),
  (1, 2, 0, 11),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 13),
  (1, 2, 4, 5),
  (1, 2, 4, 6),
  (1, 2, 4, 7),
  (1, 2, 4, 8),
  (1, 2, 4, 10),
  (1, 2, 4, 11),
  (1, 2, 4, 13),
  (1, 2, 5, 6),
  (1, 2, 5, 7),
  (1, 2, 5, 8),
  (1, 2, 5, 9),
  (1, 2, 5, 10),
  (1, 2, 5, 11)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 6, 7),
  (1, 2, 6, 8),
  (1, 2, 6, 9),
  (1, 2, 6, 10),
  (1, 2, 6, 11),
  (1, 2, 7, 11),
  (1, 2, 7, 13),
  (1, 2, 8, 13),
  (1, 2, 9, 13),
  (1, 2, 10, 11),
  (1, 2, 10, 13),
  (1, 2, 11, 13),
  (1, 3, 0, 1),
  (1, 3, 0, 2),
  (1, 3, 0, 5),
  (1, 3, 0, 7),
  (1, 3, 0, 8),
  (1, 3, 0, 10),
  (1, 3, 0, 12),
  (1, 3, 0, 13)
]

def keysAtPart5 : Array (Key) := #[
  (1, 3, 1, 2),
  (1, 3, 1, 5),
  (1, 3, 1, 12),
  (1, 3, 1, 13),
  (1, 3, 2, 5),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 11),
  (1, 3, 2, 13),
  (1, 3, 5, 7),
  (1, 3, 5, 8),
  (1, 3, 5, 9),
  (1, 3, 5, 10),
  (1, 3, 5, 12),
  (1, 3, 5, 13),
  (1, 3, 7, 12),
  (1, 3, 7, 13),
  (1, 3, 8, 12)
]

def keysAtPart6 : Array (Key) := #[
  (1, 3, 8, 13),
  (1, 3, 9, 12),
  (1, 3, 10, 12),
  (1, 3, 10, 13),
  (1, 3, 11, 12),
  (1, 3, 12, 13),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 7),
  (1, 4, 0, 8),
  (1, 4, 0, 9),
  (1, 4, 0, 11),
  (1, 4, 1, 2),
  (1, 4, 1, 3),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 12),
  (1, 4, 1, 13),
  (1, 4, 2, 3),
  (1, 4, 2, 7)
]

def keysAtPart7 : Array (Key) := #[
  (1, 4, 2, 8),
  (1, 4, 2, 9),
  (1, 4, 2, 11),
  (1, 4, 3, 8),
  (1, 4, 3, 9),
  (1, 4, 3, 11),
  (1, 4, 3, 12),
  (1, 4, 3, 13),
  (1, 4, 7, 8),
  (1, 4, 7, 9),
  (1, 4, 7, 11),
  (1, 4, 7, 12),
  (1, 4, 7, 13),
  (1, 4, 8, 9),
  (1, 4, 8, 11),
  (1, 4, 8, 12),
  (1, 4, 8, 13),
  (1, 4, 9, 12),
  (1, 4, 9, 13),
  (1, 4, 11, 12)
]

def keysAtPart8 : Array (Key) := #[
  (1, 4, 11, 13),
  (1, 5, 1, 2),
  (1, 5, 1, 3),
  (1, 5, 1, 4),
  (1, 5, 1, 6),
  (1, 5, 1, 7),
  (1, 5, 1, 8),
  (1, 5, 1, 9),
  (1, 5, 1, 11),
  (1, 5, 1, 12),
  (1, 5, 1, 13),
  (1, 5, 2, 3),
  (1, 5, 2, 6),
  (1, 5, 2, 7),
  (1, 5, 2, 8),
  (1, 5, 2, 9),
  (1, 5, 2, 11),
  (1, 5, 2, 13),
  (1, 5, 3, 4),
  (1, 5, 3, 7)
]

def keysAtPart9 : Array (Key) := #[
  (1, 5, 3, 8),
  (1, 5, 3, 9),
  (1, 5, 3, 11),
  (1, 5, 3, 12),
  (1, 5, 3, 13),
  (1, 5, 4, 6),
  (1, 5, 4, 7),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 11),
  (1, 5, 4, 13),
  (1, 5, 6, 7),
  (1, 5, 6, 8),
  (1, 5, 6, 9),
  (1, 5, 6, 11),
  (1, 5, 6, 12),
  (1, 5, 6, 13),
  (1, 5, 7, 8),
  (1, 5, 7, 9),
  (1, 5, 7, 11)
]

def keysAtPart10 : Array (Key) := #[
  (1, 5, 7, 12),
  (1, 5, 7, 13),
  (1, 5, 8, 9),
  (1, 5, 8, 11),
  (1, 5, 8, 12),
  (1, 5, 8, 13),
  (1, 5, 9, 11),
  (1, 5, 9, 12),
  (1, 5, 9, 13),
  (1, 5, 11, 12),
  (1, 5, 11, 13),
  (1, 5, 12, 13),
  (1, 6, 0, 3),
  (1, 6, 0, 7),
  (1, 6, 0, 8),
  (1, 6, 0, 9),
  (1, 6, 0, 11),
  (1, 6, 2, 3),
  (1, 6, 2, 7),
  (1, 6, 2, 8)
]

def keysAtPart11 : Array (Key) := #[
  (1, 6, 2, 9),
  (1, 6, 2, 11),
  (1, 6, 3, 4),
  (1, 6, 3, 12),
  (1, 6, 4, 7),
  (1, 6, 4, 8),
  (1, 6, 4, 9),
  (1, 6, 4, 11),
  (1, 6, 7, 12),
  (1, 6, 8, 12),
  (1, 6, 9, 12),
  (1, 6, 11, 12),
  (1, 8, 2, 3),
  (1, 8, 2, 5),
  (1, 8, 2, 6),
  (1, 8, 2, 10),
  (1, 8, 2, 13),
  (1, 8, 3, 4),
  (1, 8, 3, 5),
  (1, 8, 3, 6)
]

def keysAtPart12 : Array (Key) := #[
  (1, 8, 3, 9),
  (1, 8, 3, 10),
  (1, 8, 3, 11),
  (1, 8, 3, 12),
  (1, 8, 3, 13),
  (1, 8, 4, 5),
  (1, 8, 4, 10),
  (1, 8, 4, 13),
  (1, 8, 5, 6),
  (1, 8, 5, 10),
  (1, 8, 5, 12),
  (1, 8, 6, 9),
  (1, 8, 6, 10),
  (1, 8, 6, 11),
  (1, 8, 6, 12),
  (1, 8, 6, 13),
  (1, 8, 9, 10),
  (1, 8, 9, 11),
  (1, 8, 9, 13),
  (1, 8, 10, 11)
]

def keysAtPart13 : Array (Key) := #[
  (1, 8, 10, 12),
  (1, 8, 10, 13),
  (1, 8, 11, 13),
  (1, 8, 12, 13),
  (1, 9, 0, 4),
  (1, 9, 0, 5),
  (1, 9, 0, 7),
  (1, 9, 0, 8),
  (1, 9, 0, 12),
  (1, 9, 3, 4),
  (1, 9, 3, 5),
  (1, 9, 3, 7),
  (1, 9, 3, 8),
  (1, 9, 3, 12),
  (1, 9, 4, 6),
  (1, 9, 4, 8),
  (1, 9, 4, 10),
  (1, 9, 4, 13),
  (1, 9, 5, 6),
  (1, 9, 5, 8)
]

def keysAtPart14 : Array (Key) := #[
  (1, 9, 5, 10),
  (1, 9, 5, 13),
  (1, 9, 6, 7),
  (1, 9, 6, 8),
  (1, 9, 6, 12),
  (1, 9, 7, 13),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 10, 12),
  (1, 9, 12, 13),
  (1, 11, 0, 1),
  (1, 11, 0, 4),
  (1, 11, 0, 7),
  (1, 11, 0, 8),
  (1, 11, 0, 10),
  (1, 11, 0, 12),
  (1, 11, 1, 13),
  (1, 11, 4, 6),
  (1, 11, 4, 8),
  (1, 11, 4, 10)
]

def keysAtPart15 : Array (Key) := #[
  (1, 11, 4, 12),
  (1, 11, 4, 13),
  (1, 11, 5, 7),
  (1, 11, 5, 8),
  (1, 11, 5, 10),
  (1, 11, 5, 12),
  (1, 11, 6, 7),
  (1, 11, 6, 8),
  (1, 11, 6, 10),
  (1, 11, 6, 12),
  (1, 11, 6, 13),
  (1, 11, 7, 13),
  (1, 11, 8, 12),
  (1, 11, 8, 13),
  (1, 11, 10, 12),
  (1, 11, 10, 13),
  (1, 11, 12, 13),
  (1, 12, 0, 1),
  (1, 12, 0, 7),
  (1, 12, 0, 8)
]

def keysAtPart16 : Array (Key) := #[
  (1, 12, 0, 9),
  (1, 12, 0, 10),
  (1, 12, 0, 11),
  (1, 12, 1, 2),
  (1, 12, 1, 5),
  (1, 12, 1, 6),
  (1, 12, 1, 8),
  (1, 12, 1, 13),
  (1, 12, 2, 7),
  (1, 12, 2, 8),
  (1, 12, 2, 9),
  (1, 12, 2, 10),
  (1, 12, 2, 11),
  (1, 12, 5, 7),
  (1, 12, 5, 8),
  (1, 12, 5, 9),
  (1, 12, 5, 10),
  (1, 12, 5, 11),
  (1, 12, 6, 7),
  (1, 12, 6, 8)
]

def keysAtPart17 : Array (Key) := #[
  (1, 12, 6, 9),
  (1, 12, 6, 10),
  (1, 12, 6, 11),
  (1, 12, 7, 8),
  (1, 12, 7, 13),
  (1, 12, 8, 9),
  (1, 12, 8, 10),
  (1, 12, 8, 11),
  (1, 12, 8, 13),
  (1, 12, 9, 13),
  (1, 12, 10, 13),
  (1, 12, 11, 13),
  (1, 13, 1, 2),
  (1, 13, 1, 4),
  (1, 13, 1, 12),
  (1, 13, 2, 3),
  (1, 13, 2, 8),
  (1, 13, 2, 9),
  (1, 13, 2, 11),
  (1, 13, 3, 4)
]

def keysAtPart18 : Array (Key) := #[
  (1, 13, 3, 12),
  (1, 13, 4, 8),
  (1, 13, 4, 9),
  (1, 13, 4, 11),
  (1, 13, 8, 12),
  (1, 13, 9, 12),
  (1, 13, 11, 12),
  (2, 4149, 0, 0),
  (2, 4148, 0, 0),
  (2, 14457, 0, 0),
  (2, 10986, 0, 0),
  (2, 2794, 0, 0),
  (2, 10360, 0, 0),
  (2, 8224, 0, 0),
  (2, 12389, 0, 0),
  (2, 56, 0, 0),
  (2, 12413, 0, 0),
  (2, 2088, 0, 0),
  (2, 12405, 0, 0),
  (2, 12393, 0, 0)
]

def keysAtPart19 : Array (Key) := #[
  (2, 7098, 0, 0),
  (2, 8312, 0, 0),
  (2, 6710, 0, 0),
  (2, 8289, 0, 0),
  (2, 2614, 0, 0),
  (2, 12409, 0, 0),
  (2, 10792, 0, 0),
  (2, 11121, 0, 0),
  (2, 12341, 0, 0),
  (2, 14973, 0, 0),
  (2, 14461, 0, 0),
  (2, 4662, 0, 0),
  (2, 8569, 0, 0),
  (2, 10864, 0, 0),
  (2, 2603, 0, 0),
  (2, 8293, 0, 0),
  (2, 4150, 0, 0),
  (2, 2857, 0, 0),
  (2, 5044, 0, 0),
  (2, 14975, 0, 0)
]

def keysAtPart20 : Array (Key) := #[
  (2, 6580, 0, 0),
  (2, 10851, 0, 0),
  (2, 6834, 0, 0),
  (2, 2994, 0, 0),
  (2, 8680, 0, 0),
  (2, 4530, 0, 0),
  (2, 8608, 0, 0),
  (2, 4592, 0, 0),
  (2, 3058, 0, 0),
  (2, 8688, 0, 0),
  (2, 3050, 0, 0),
  (2, 8317, 0, 0),
  (2, 12645, 0, 0),
  (2, 5042, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 140 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))))) else (if i < 300 then (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))) else (if i < 360 then (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0))) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(213, 169), (218, 173), (224, 177), (228, 193), (388, 0)],
  [(214, 169), (219, 173), (225, 177), (229, 193), (388, 0)],
  [(62, 57), (71, 65), (78, 67), (83, 69), (89, 79), (90, 83), (369, 0)],
  [(59, 57), (69, 65), (75, 67), (80, 69), (85, 79), (86, 83), (369, 0)],
  [(65, 59), (68, 65), (74, 67), (80, 71), (81, 73), (82, 75), (84, 79), (380, 0)],
  [(60, 57), (87, 83), (369, 0)],
  [(417, 71), (418, 69), (419, 73), (380, 74), (61, 57), (88, 83), (369, 0)],
  [(126, 115), (127, 119), (128, 127), (129, 129), (130, 131), (131, 135), (410, 0)],
  [(317, 339), (318, 351), (319, 353), (320, 355), (321, 357), (322, 359), (374, 0)],
  [(318, 337), (328, 341), (333, 347), (338, 349), (344, 363), (411, 0)],
  [(327, 339), (344, 351), (348, 353), (349, 355), (350, 357), (351, 359), (374, 0)],
  [(321, 337), (336, 347), (341, 349), (346, 353), (350, 363), (392, 0)],
  [(291, 309), (297, 321), (299, 329), (300, 333), (301, 335), (403, 0)],
  [(132, 115), (138, 119), (139, 127), (140, 129), (141, 131), (142, 135), (410, 0)],
  [(136, 115), (146, 119), (151, 127), (155, 129), (157, 131), (159, 135), (410, 0)],
  [(425, 357), (422, 337), (424, 363), (392, 352), (326, 339), (343, 351), (345, 355), (347, 359), (412, 0)],
  [(324, 339), (333, 351), (334, 353), (335, 355), (336, 357), (337, 359), (374, 0)],
  [(137, 115), (147, 119), (152, 127), (156, 129), (158, 131), (160, 135), (410, 0)],
  [(325, 339), (338, 351), (339, 353), (340, 355), (341, 357), (342, 359), (374, 0)],
  [(418, 69), (420, 58), (57, 57), (66, 83), (369, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(418, 69), (433, 64), (58, 57), (73, 83), (379, 0)],
  [(416, 77), (417, 71), (434, 66), (64, 59), (67, 65), (76, 73), (77, 75), (395, 0)],
  [(63, 57), (72, 65), (79, 67), (84, 69), (91, 83), (385, 0)],
  [(416, 77), (417, 71), (433, 66), (64, 59), (76, 73), (77, 75), (395, 0)],
  [(34, 35), (39, 41), (40, 49), (42, 55), (405, 0)],
  [(46, 39), (51, 43), (53, 45), (56, 53), (398, 0)],
  [(398, 42), (439, 55), (36, 35), (47, 41), (389, 0)],
  [(38, 35), (49, 41), (54, 49), (405, 0)],
  [(41, 37), (45, 39), (50, 43), (52, 45), (55, 53), (398, 0)],
  [(414, 183), (415, 185), (236, 229), (247, 233), (255, 237), (261, 245), (262, 247), (263, 249), (406, 0)],
  [(29, 29), (438, 0)],
  [(267, 253), (272, 259), (275, 261), (279, 263), (283, 265), (286, 277), (287, 279), (390, 0)],
  [(445, 269), (400, 266), (266, 253), (271, 259), (282, 265), (285, 279), (390, 0)],
  [(264, 253), (269, 259), (274, 265), (276, 273), (277, 279), (413, 0)],
  [(413, 272), (447, 261), (280, 263), (288, 277), (390, 0)],
  [(407, 98), (95, 85), (105, 89), (118, 111), (378, 0)],
  [(449, 108), (117, 99), (125, 111), (409, 0)],
  [(450, 100), (96, 85), (106, 89), (119, 109), (120, 111), (378, 0)],
  [(354, 367), (360, 371), (365, 383), (366, 387), (394, 0)],
  [(358, 369), (363, 373), (366, 389), (367, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(97, 85), (108, 89), (114, 95), (122, 109), (123, 111), (378, 0)],
  [(453, 387), (454, 105), (353, 367), (359, 371), (362, 383), (394, 0)],
  [(453, 387), (454, 105), (455, 373), (367, 368), (352, 367), (355, 371), (357, 383), (394, 0)],
  [(199, 155), (203, 157), (382, 0)],
  [(414, 183), (415, 185), (233, 229), (245, 233), (248, 237), (249, 245), (250, 249), (406, 0)],
  [(454, 105), (456, 388), (452, 0)],
  [(95, 85), (105, 89), (111, 95), (117, 109), (118, 111), (378, 0)],
  [(246, 233), (252, 237), (260, 249), (399, 0)],
  [(436, 79), (435, 118), (143, 129), (430, 347), (432, 349), (429, 0)],
  [(293, 309), (298, 317), (303, 319), (307, 321), (313, 335), (376, 0)],
  [(426, 317), (463, 325), (401, 322), (292, 309), (302, 319), (306, 321), (311, 335), (376, 0)],
  [(464, 332), (295, 309), (309, 321), (312, 325), (316, 335), (402, 0)],
  [(294, 309), (299, 317), (304, 319), (308, 321), (314, 333), (315, 335), (376, 0)],
  [(169, 143), (183, 147), (195, 153), (200, 155), (204, 157), (207, 159), (209, 163), (211, 167), (368, 0)],
  [(161, 143), (171, 147), (172, 153), (173, 155), (174, 157), (175, 159), (176, 163), (177, 167), (368, 0)],
  [(468, 145), (265, 253), (270, 259), (278, 265), (281, 279), (448, 0)],
  [(467, 165), (468, 145), (133, 119), (134, 127), (135, 129), (404, 0)],
  [(460, 99), (467, 165), (468, 145), (234, 229), (239, 231), (252, 245), (254, 249), (451, 94), (104, 89), (112, 101), (115, 109), (116, 111), (459, 0)],
  [(468, 145), (268, 253), (273, 259), (284, 265), (289, 279), (448, 0)],
  [(467, 165), (468, 145), (469, 263), (472, 277), (443, 251), (447, 261), (458, 235), (471, 237), (446, 244), (235, 229), (461, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(466, 329), (467, 165), (468, 145), (149, 131), (150, 135), (465, 0)],
  [(467, 165), (468, 145), (145, 119), (150, 127), (154, 129), (160, 139), (404, 0)],
  [(466, 329), (467, 165), (468, 145), (368, 154), (186, 149), (421, 113), (431, 139), (473, 230), (232, 229), (237, 233), (238, 235), (239, 237), (241, 245), (243, 249), (244, 251), (470, 115), (475, 135), (474, 127), (465, 130), (144, 119), (153, 129), (404, 0)],
  [(468, 145), (469, 263), (472, 277), (476, 246), (447, 261), (242, 231), (253, 237), (259, 245), (262, 251), (446, 0)],
  [(468, 145), (405, 48), (438, 37), (44, 39), (389, 0)],
  [(35, 39), (36, 43), (37, 45), (398, 0)],
  [(439, 55), (442, 51), (479, 35), (440, 44), (389, 40), (48, 0)],
  [(480, 28), (31, 43), (32, 45), (398, 0)],
  [(468, 145), (442, 51), (444, 37), (439, 55), (479, 35), (481, 38), (30, 29), (43, 41), (478, 0)],
  [(468, 145), (477, 242), (240, 231), (251, 237), (256, 245), (257, 247), (258, 251), (442, 51), (482, 52), (33, 29), (56, 55), (441, 0)],
  [(468, 145), (33, 29), (56, 55), (441, 0)],
  [(467, 165), (468, 145), (483, 142), (163, 149), (165, 155), (421, 113), (431, 139), (396, 10), (1, 7), (10, 15), (12, 19), (13, 21), (14, 23), (383, 0)],
  [(5, 15), (6, 19), (7, 21), (8, 23), (9, 25), (430, 347), (432, 349), (429, 0)],
  [(483, 142), (485, 16), (165, 155), (11, 11), (396, 0)],
  [(468, 145), (126, 113), (132, 117), (133, 119), (135, 129), (136, 137), (137, 139), (486, 9), (487, 24), (20, 15), (21, 17), (23, 19), (26, 21), (27, 23), (435, 78), (436, 0)],
  [(467, 165), (468, 145), (483, 142), (487, 24), (418, 69), (163, 149), (165, 155), (15, 11), (20, 15), (21, 17), (23, 19), (26, 21), (27, 23), (421, 113), (427, 117), (431, 139), (416, 77), (417, 71), (436, 79), (437, 64), (58, 57), (70, 73), (73, 83), (384, 0)],
  [(467, 165), (468, 145), (483, 142), (488, 115), (489, 8), (163, 149), (421, 113), (427, 117), (428, 137), (431, 139), (486, 128), (143, 119), (148, 127), (153, 131), (154, 135), (370, 0)],
  [(467, 165), (468, 145), (135, 115), (143, 119), (148, 127), (153, 131), (154, 135), (156, 139), (370, 0)],
  [(467, 165), (468, 145), (189, 149), (457, 10), (421, 113), (431, 139), (1, 7), (10, 15), (13, 21), (383, 0)],
  [(454, 105), (460, 99), (467, 165), (468, 145), (94, 85), (101, 87), (104, 89), (112, 101), (113, 103), (377, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(466, 329), (467, 165), (468, 145), (403, 334), (463, 325), (296, 311), (311, 323), (393, 0)],
  [(453, 387), (454, 105), (460, 99), (355, 371), (356, 381), (357, 383), (397, 0)],
  [(356, 369), (361, 373), (364, 389), (367, 0)],
  [(453, 387), (454, 105), (460, 99), (496, 381), (17, 13), (28, 27), (397, 0)],
  [(453, 387), (454, 105), (460, 99), (496, 381), (359, 371), (362, 383), (199, 155), (203, 157), (497, 23), (382, 18), (16, 13), (24, 27), (397, 0)],
  [(453, 387), (454, 105), (460, 99), (496, 381), (199, 155), (203, 157), (498, 373), (367, 388), (360, 371), (365, 383), (497, 23), (382, 18), (16, 13), (24, 27), (397, 0)],
  [(11, 17), (12, 19), (14, 23), (492, 0)],
  [(500, 11), (378, 84), (92, 87), (495, 369), (499, 0)],
  [(466, 329), (290, 311), (292, 323), (295, 333), (387, 0)],
  [(460, 99), (466, 329), (467, 165), (468, 145), (494, 320), (408, 334), (310, 0)],
  [(467, 165), (468, 145), (483, 162), (426, 317), (189, 149), (199, 155), (421, 113), (427, 117), (428, 137), (431, 139), (491, 129), (493, 95), (422, 337), (424, 363), (430, 347), (432, 349), (501, 88), (372, 358), (93, 85), (100, 87), (106, 101), (107, 103), (109, 107), (332, 341), (502, 309), (503, 332), (305, 319), (309, 321), (316, 335), (411, 0)],
  [(466, 329), (468, 145), (3, 7), (16, 13), (18, 15), (22, 21), (24, 27), (483, 162), (504, 108), (199, 155), (98, 85), (102, 87), (115, 95), (119, 101), (121, 103), (124, 107), (502, 309), (503, 332), (309, 321), (312, 325), (316, 335), (402, 0)],
  [(467, 165), (468, 145), (483, 162), (505, 19), (426, 317), (189, 149), (199, 155), (500, 11), (421, 113), (427, 117), (428, 137), (431, 139), (491, 129), (382, 22), (422, 337), (424, 363), (430, 347), (432, 349), (4, 7), (17, 13), (19, 15), (25, 21), (28, 27), (372, 358), (504, 108), (332, 341), (98, 85), (102, 87), (115, 95), (119, 101), (121, 103), (124, 107), (502, 309), (503, 332), (305, 319), (309, 321), (316, 335), (411, 0)],
  [(467, 165), (468, 145), (483, 162), (506, 24), (418, 69), (189, 149), (199, 155), (15, 11), (20, 15), (21, 17), (23, 19), (26, 21), (27, 23), (421, 113), (427, 117), (431, 139), (416, 77), (417, 71), (436, 79), (437, 64), (58, 57), (70, 73), (73, 83), (384, 0)],
  [(467, 165), (468, 145), (15, 11), (20, 15), (21, 17), (23, 19), (26, 21), (27, 23), (418, 69), (416, 77), (417, 71), (436, 79), (437, 64), (58, 57), (70, 73), (73, 83), (384, 0)],
  [(391, 10), (1, 7), (11, 17), (14, 23), (383, 0)],
  [(466, 329), (468, 145), (295, 309), (309, 321), (312, 325), (316, 335), (402, 0)],
  [(216, 169), (221, 173), (227, 177), (231, 193), (388, 0)],
  [(163, 143), (178, 147), (185, 153), (186, 155), (187, 157), (188, 159), (189, 163), (190, 167), (368, 0)],
  [(215, 169), (220, 173), (226, 177), (230, 193), (388, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(454, 105), (460, 99), (467, 165), (468, 145), (511, 191), (512, 149), (513, 187), (99, 85), (125, 109), (386, 0)],
  [(467, 165), (468, 145), (512, 149), (502, 6), (421, 113), (427, 117), (428, 137), (431, 139), (0, 9), (2, 17), (3, 19), (4, 23), (462, 0)],
  [(7, 9), (13, 11), (22, 19), (391, 0)],
  [(467, 165), (468, 145), (512, 149), (9, 9), (421, 113), (427, 117), (431, 139), (508, 0)],
  [(168, 143), (206, 159), (507, 110), (103, 87), (110, 89), (120, 101), (514, 0)],
  [(103, 87), (110, 89), (120, 101), (514, 0)],
  [(454, 105), (460, 99), (467, 165), (468, 145), (511, 191), (512, 149), (513, 187), (510, 333), (517, 25), (519, 111), (386, 108), (115, 95), (121, 103), (124, 107), (503, 308), (515, 0)],
  [(453, 387), (454, 105), (460, 99), (496, 381), (359, 371), (362, 383), (397, 0)],
  [(453, 387), (454, 105), (460, 99), (467, 165), (468, 145), (496, 381), (512, 149), (517, 25), (518, 163), (421, 113), (431, 139), (487, 158), (516, 21), (167, 143), (509, 18), (514, 111), (520, 84), (16, 13), (24, 27), (98, 109), (495, 369), (521, 373), (367, 388), (360, 371), (365, 383), (397, 0)],
  [(10, 11), (18, 19), (20, 25), (391, 0)],
  [(96, 85), (106, 89), (112, 95), (119, 109), (120, 111), (378, 0)],
  [(212, 169), (217, 173), (222, 177), (223, 193), (388, 0)],
  [(92, 85), (100, 89), (101, 95), (102, 109), (103, 111), (378, 0)],
  [(162, 147), (164, 153), (166, 157), (167, 159), (168, 163), (170, 167), (490, 0)],
  [(527, 143), (179, 147), (191, 153), (197, 157), (198, 159), (199, 163), (201, 167), (483, 0)],
  [(524, 101), (525, 175), (526, 87), (528, 155), (522, 14), (523, 0)],
  [(467, 165), (468, 145), (512, 149), (135, 115), (143, 119), (148, 127), (153, 131), (154, 135), (371, 0)],
  [(467, 165), (468, 145), (512, 149), (524, 101), (525, 175), (526, 87), (527, 143), (528, 155), (510, 333), (530, 129), (421, 113), (427, 117), (428, 137), (431, 139), (517, 25), (519, 111), (486, 9), (518, 163), (516, 21), (523, 15), (529, 88), (93, 85), (104, 95), (107, 103), (109, 107), (503, 308), (515, 0)],
  [(467, 165), (468, 145), (512, 149), (527, 143), (528, 155), (530, 129), (531, 146), (421, 113), (427, 117), (428, 137), (431, 139), (181, 159), (182, 163), (430, 347), (375, 0)],
  [(467, 165), (468, 145), (512, 149), (527, 143), (528, 155), (532, 166), (184, 147), (208, 159), (210, 163), (373, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(323, 339), (328, 351), (329, 353), (330, 355), (331, 357), (332, 359), (374, 0)],
  [(467, 165), (468, 145), (512, 149), (527, 143), (533, 156), (180, 147), (202, 159), (203, 163), (205, 167), (443, 251), (447, 261), (469, 263), (472, 277), (473, 246), (253, 237), (259, 245), (446, 0)],
  [(466, 329), (467, 165), (468, 145), (512, 149), (527, 143), (533, 156), (535, 230), (180, 147), (202, 159), (203, 163), (205, 167), (232, 229), (237, 233), (238, 235), (239, 237), (241, 245), (242, 247), (243, 249), (244, 251), (421, 113), (431, 139), (475, 135), (470, 115), (464, 130), (144, 119), (149, 127), (153, 129), (404, 0)],
  [(527, 143), (240, 231), (251, 237), (256, 245), (257, 247), (258, 251), (533, 156), (180, 147), (202, 159), (203, 163), (205, 167), (442, 51), (482, 52), (484, 0)],
  [(327, 339), (344, 351), (348, 353), (349, 355), (350, 357), (351, 359), (374, 0)],
  [(320, 337), (330, 341), (335, 347), (340, 349), (349, 363), (411, 0)],
  [(317, 339), (318, 351), (319, 353), (320, 355), (321, 357), (322, 359), (374, 0)],
  [(322, 337), (332, 341), (337, 347), (342, 349), (351, 363), (411, 0)],
  [(325, 339), (338, 351), (339, 353), (340, 355), (341, 357), (342, 359), (374, 0)],
  [(467, 165), (468, 145), (512, 149), (533, 156), (537, 243), (180, 147), (205, 167), (536, 332), (421, 113), (426, 317), (427, 117), (428, 137), (431, 139), (295, 309), (305, 319), (309, 321), (312, 325), (316, 335), (534, 341), (538, 363), (540, 337), (542, 349), (423, 351), (539, 355), (541, 359), (411, 346), (324, 339), (334, 353), (336, 357), (374, 0)],
  [(467, 165), (468, 145), (512, 149), (527, 143), (528, 155), (543, 152), (192, 157), (193, 159), (194, 163), (196, 167), (491, 129), (421, 113), (427, 117), (428, 137), (431, 139), (424, 363), (430, 347), (432, 349), (381, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 474 then (if i < 434 then hintsAtPart0[i-414]?.getD [] else (if i < 454 then hintsAtPart1[i-434]?.getD [] else hintsAtPart2[i-454]?.getD [])) else (if i < 514 then (if i < 494 then hintsAtPart3[i-474]?.getD [] else hintsAtPart4[i-494]?.getD []) else (if i < 534 then hintsAtPart5[i-514]?.getD [] else hintsAtPart6[i-534]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (414+i)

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
theorem allSeedsChunk400 : (List.range' 400 14).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 414) : testSeed i = true := by
  have partition : List.range 414 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 14) := by decide +kernel
  have all : (List.range 414).all testSeed = true := by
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
theorem allRupChunk120 : (List.range' 120 11).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 131) : testRup i = true := by
  have partition : List.range 131 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 11) := by decide +kernel
  have all : (List.range 131).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 414 544 allSeeds
  · intro j lo hi
    have check := allRup (j-414) (by omega)
    have e : 414+(j-414) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29964_aux

theorem PEqualNP.Outside.L_lib_29964 :
    let N : List (List ℕ) := [[1, 2], [2, 9], [3, 12], [4, 6], [5, 6], [0, 10], [5, 13], [1, 8], [0, 1], [2, 11], [0, 7], [2, 3], [3, 4], [0, 5]]
    ∀ M : List (List ℕ), M.length = 14 →
      (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 10 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29964_aux.verified M hM
