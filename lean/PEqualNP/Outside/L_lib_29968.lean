import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29968_aux
def base : List (List ℕ) := [[1, 10], [2, 3], [3, 4], [4, 12], [6, 11], [0, 7], [0, 5], [0, 8], [1, 9], [0, 1], [1, 2], [5, 6], [4, 13], [4, 6]]
def n : ℕ := 14
def s : ℕ := 5
def t : ℕ := 11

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
  [5, 13],
  [5, 15],
  [5, 17],
  [5, 19],
  [5, 23],
  [5, 25],
  [5, 27],
  [7, 9],
  [7, 11],
  [7, 15],
  [7, 17],
  [7, 19],
  [7, 25],
  [9, 11],
  [9, 13],
  [9, 15],
  [9, 17]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [9, 23],
  [9, 25],
  [9, 27],
  [11, 23],
  [13, 15],
  [13, 17],
  [13, 19],
  [15, 23],
  [15, 25],
  [15, 27],
  [17, 23],
  [17, 25],
  [17, 27],
  [19, 23],
  [19, 25],
  [19, 27],
  [23, 25],
  [29, 37],
  [29, 39],
  [29, 41]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [29, 43],
  [29, 45],
  [29, 47],
  [29, 51],
  [29, 53],
  [29, 55],
  [37, 39],
  [37, 47],
  [37, 49],
  [39, 41],
  [39, 49],
  [39, 51],
  [39, 53],
  [39, 55],
  [41, 47],
  [41, 49],
  [41, 53],
  [41, 55],
  [43, 49],
  [45, 49]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [47, 49],
  [47, 51],
  [47, 53],
  [47, 55],
  [49, 51],
  [49, 53],
  [49, 55],
  [53, 55],
  [57, 59],
  [57, 71],
  [57, 73],
  [57, 79],
  [57, 83],
  [59, 69],
  [59, 71],
  [59, 73],
  [59, 75],
  [59, 77],
  [59, 79],
  [59, 81]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [59, 83],
  [67, 75],
  [67, 79],
  [67, 81],
  [67, 83],
  [69, 71],
  [69, 73],
  [69, 79],
  [69, 81],
  [69, 83],
  [71, 75],
  [71, 77],
  [71, 79],
  [71, 81],
  [71, 83],
  [73, 75],
  [73, 77],
  [73, 79],
  [73, 81],
  [73, 83]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [75, 79],
  [75, 81],
  [75, 83],
  [77, 79],
  [77, 83],
  [79, 81],
  [79, 83],
  [85, 87],
  [85, 99],
  [85, 101],
  [85, 103],
  [85, 107],
  [87, 89],
  [87, 95],
  [87, 97],
  [87, 105],
  [87, 111],
  [89, 99],
  [89, 101],
  [89, 103]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [89, 107],
  [95, 99],
  [95, 101],
  [95, 103],
  [95, 107],
  [97, 99],
  [97, 101],
  [97, 103],
  [97, 107],
  [99, 105],
  [99, 111],
  [101, 105],
  [101, 111],
  [103, 105],
  [103, 111],
  [105, 107],
  [107, 111],
  [113, 115],
  [113, 117],
  [113, 119]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [113, 127],
  [113, 129],
  [113, 131],
  [113, 133],
  [113, 137],
  [113, 139],
  [115, 117],
  [115, 133],
  [117, 119],
  [117, 127],
  [117, 129],
  [117, 131],
  [117, 133],
  [117, 137],
  [117, 139],
  [119, 133],
  [119, 137],
  [119, 139],
  [127, 133],
  [129, 133]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [131, 133],
  [133, 137],
  [133, 139],
  [171, 173],
  [171, 177],
  [171, 183],
  [171, 185],
  [171, 187],
  [171, 189],
  [171, 193],
  [171, 195],
  [173, 175],
  [173, 177],
  [173, 183],
  [173, 185],
  [173, 187],
  [173, 189],
  [173, 193],
  [173, 195],
  [175, 177]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [175, 183],
  [175, 185],
  [175, 187],
  [175, 189],
  [177, 183],
  [177, 185],
  [177, 187],
  [177, 189],
  [177, 193],
  [177, 195],
  [183, 185],
  [183, 187],
  [183, 189],
  [183, 193],
  [183, 195],
  [185, 187],
  [185, 189],
  [185, 193],
  [185, 195],
  [187, 189]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [187, 193],
  [187, 195],
  [189, 193],
  [189, 195],
  [257, 259],
  [257, 263],
  [257, 265],
  [257, 277],
  [257, 279],
  [259, 263],
  [259, 273],
  [261, 263],
  [263, 265],
  [263, 273],
  [263, 275],
  [263, 277],
  [263, 279],
  [265, 273],
  [273, 277],
  [273, 279]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [281, 287],
  [281, 289],
  [281, 295],
  [281, 297],
  [281, 303],
  [281, 305],
  [287, 289],
  [287, 291],
  [287, 295],
  [287, 297],
  [287, 303],
  [289, 291],
  [289, 295],
  [289, 297],
  [289, 305],
  [289, 307],
  [291, 293],
  [291, 295],
  [291, 297],
  [291, 299]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [291, 303],
  [291, 305],
  [291, 307],
  [293, 295],
  [293, 297],
  [295, 297],
  [295, 299],
  [295, 303],
  [295, 305],
  [295, 307],
  [297, 303],
  [297, 305],
  [297, 307],
  [303, 305],
  [303, 307],
  [309, 311],
  [309, 315],
  [309, 323],
  [309, 325],
  [309, 333]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [309, 335],
  [311, 313],
  [311, 315],
  [311, 317],
  [311, 323],
  [311, 325],
  [311, 327],
  [311, 329],
  [311, 333],
  [311, 335],
  [313, 315],
  [313, 323],
  [313, 325],
  [313, 333],
  [313, 335],
  [315, 317],
  [315, 323],
  [315, 325],
  [315, 327],
  [315, 329]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [315, 333],
  [315, 335],
  [317, 323],
  [317, 325],
  [317, 333],
  [317, 335],
  [323, 325],
  [323, 327],
  [323, 329],
  [323, 333],
  [323, 335],
  [325, 327],
  [325, 329],
  [325, 333],
  [325, 335],
  [327, 333],
  [327, 335],
  [329, 333],
  [329, 335],
  [333, 335]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [337, 339],
  [337, 351],
  [337, 353],
  [337, 355],
  [337, 359],
  [339, 341],
  [339, 349],
  [339, 357],
  [339, 359],
  [341, 351],
  [341, 353],
  [341, 355],
  [341, 359],
  [347, 359],
  [349, 351],
  [349, 353],
  [349, 355],
  [349, 359],
  [351, 357],
  [353, 357]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [355, 357],
  [357, 359],
  [365, 367],
  [365, 369],
  [365, 371],
  [365, 375],
  [365, 379],
  [365, 381],
  [365, 383],
  [365, 385],
  [365, 387],
  [367, 369],
  [367, 385],
  [369, 371],
  [369, 375],
  [369, 379],
  [369, 381],
  [369, 383],
  [369, 385],
  [369, 387]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [371, 385],
  [375, 385],
  [375, 387],
  [379, 385],
  [379, 387],
  [381, 385],
  [383, 385],
  [383, 387],
  [385, 387],
  [310, 314, 322, 324, 332, 334],
  [58, 68, 78, 80, 82, 172, 182, 184, 186, 188],
  [114, 118, 128, 136, 138, 172, 176, 182, 186, 188],
  [288, 302, 308, 314, 322, 324, 326, 328, 332, 334],
  [56, 68, 74, 76, 78, 80, 82, 290, 294, 296],
  [58, 66, 70, 72, 74, 112, 116, 132, 136, 138],
  [58, 66, 70, 72, 74, 80, 82, 112, 116, 132],
  [58, 78, 308, 312, 322, 324, 326, 328, 332, 334],
  [258, 262, 264, 276, 278, 308, 310, 314, 332, 334],
  [58, 70, 72, 74, 78, 308, 312, 328, 332, 334],
  [182, 188, 286, 288, 292, 296, 298, 302, 304, 306]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [4, 6, 8, 14, 16, 18, 22, 308, 332, 334],
  [4, 10, 14, 16, 18, 56, 68, 78, 80, 82],
  [4, 8, 10, 14, 16, 18, 112, 118, 136, 138],
  [114, 118, 128, 130, 136, 138, 172, 176, 182, 188],
  [68, 78, 80, 82, 170, 172, 182, 184, 186, 188],
  [182, 184, 186, 188, 286, 288, 292, 302, 304, 306],
  [170, 172, 174, 182, 184, 186, 188, 192, 194, 386],
  [308, 312, 316, 322, 328, 364, 368, 374, 378, 384],
  [58, 72, 78, 80, 308, 312, 322, 326, 328, 334],
  [58, 70, 72, 78, 80, 308, 312, 326, 328, 334],
  [170, 174, 182, 184, 186, 192, 194, 368, 384, 386],
  [286, 288, 294, 296, 302, 304, 308, 326, 328, 334],
  [6, 12, 14, 16, 22, 24, 26, 114, 118, 126, 128, 132, 136, 138, 172, 176, 186],
  [4, 6, 8, 12, 22, 24, 26, 182, 184, 186],
  [114, 118, 126, 128, 136, 138, 172, 176, 186, 188],
  [28, 36, 40, 48, 50, 52, 54],
  [58, 68, 72, 74, 78, 80, 82, 172, 182, 188],
  [256, 258, 260, 264, 272, 274, 276, 278],
  [4, 6, 10, 14, 16, 24, 26, 364, 382, 386],
  [364, 368, 384, 386]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [112, 130, 132, 138, 286, 288, 290, 294, 296, 304],
  [286, 290, 294, 296, 304, 306, 364, 382, 384, 386],
  [56, 58, 66, 70, 72, 74, 116, 132, 136, 138, 170, 174, 176, 182, 184, 186],
  [78, 80, 82, 308, 310, 312, 322, 324, 326, 328],
  [112, 118, 130, 132, 136, 138, 288, 290, 294, 296],
  [56, 58, 66, 68, 70, 72, 74, 76, 308, 310, 314, 316, 322, 324, 326, 328, 364, 366, 370, 374, 378, 380, 382, 384],
  [336, 340, 348, 356, 358],
  [6, 8, 10, 14, 16, 18, 58, 66, 70, 72, 74, 76, 112, 116, 136, 138],
  [170, 174, 182, 184, 186, 188, 192, 194, 368, 386],
  [6, 10, 14, 16, 24, 26, 364, 368, 382, 386],
  [58, 66, 68, 70, 72, 310, 314, 316, 322, 324, 366, 370, 374, 378, 380],
  [308, 312, 316, 326, 328, 364, 368, 374, 382, 384],
  [308, 312, 316, 328, 334, 336, 340, 346, 348, 356],
  [84, 88, 94, 96, 104, 110, 308, 312, 316, 328, 332, 334],
  [68, 70, 72, 74, 78, 80, 82, 170, 172, 188, 256, 262, 272],
  [4, 10, 14, 16, 56, 68, 74, 78, 80, 82],
  [28, 38, 40, 46, 48, 52, 54, 308, 312, 314, 326, 328, 332, 334],
  [28, 38, 48, 52, 54, 172, 174, 188, 192, 194, 366, 378, 380, 382, 386],
  [36, 40, 42, 44, 46, 50, 52, 54, 170, 188, 262, 272],
  [28, 38, 40, 48, 54, 86, 98, 100, 102, 106, 308, 312, 314, 328, 334]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [6, 8, 12, 22, 24, 26, 58, 68, 76, 78, 80, 82, 172, 182, 184, 186],
  [28, 38, 40, 48, 52, 308, 312, 314, 328, 332, 338, 350, 352, 354, 358],
  [68, 70, 72, 74, 76, 78, 80, 82, 170, 172, 256, 262, 280, 290],
  [78, 290, 294, 296, 308, 312, 322, 324, 326, 328, 332, 334],
  [183, 126, 128, 136, 138, 114, 118],
  [189, 368, 384, 386],
  [73, 68, 78, 170, 172, 182, 184, 186, 188],
  [117, 136, 176, 188, 138, 128, 182, 172],
  [133, 136, 176, 188, 138, 128, 182, 172],
  [335, 322, 72, 66, 70, 68, 58, 324, 366, 370, 374, 378, 380],
  [322, 324, 72, 66, 70, 68, 58, 366, 370, 374, 378, 380, 78, 74, 312, 332, 308],
  [323, 308, 58, 70, 72, 74, 312, 332, 78],
  [308, 312, 58, 70, 72, 74, 78, 332, 66, 68, 366, 370, 374, 378, 380],
  [309],
  [329],
  [315, 78, 58, 324, 322, 332, 334],
  [78, 58, 334, 324, 322, 332],
  [387, 312, 322, 316],
  [137, 80, 82, 58, 74, 72, 66, 70],
  [185, 126, 136, 114, 138, 128, 118]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [128, 138, 172, 176, 188, 186, 80, 82, 58, 74, 72, 66, 70, 182],
  [138, 182, 172, 176, 188, 186, 58, 72, 79],
  [139, 80, 82, 58, 74, 72, 66, 70],
  [176, 172, 132, 116, 58, 74, 72, 56, 66, 186, 70, 80, 82],
  [317],
  [322, 387],
  [387],
  [172, 186, 182, 188, 184, 132, 116, 58, 74, 72, 56, 66, 70, 80, 82],
  [186, 74, 132, 116, 58, 70, 72, 138, 56, 66, 188, 80, 82],
  [74, 66, 138, 132, 116, 58, 70, 72, 188, 334, 312, 332],
  [75, 326, 334, 312],
  [116, 132, 176, 70, 58, 74, 72, 182, 334, 312, 332],
  [25, 334, 332],
  [6, 16, 114, 118, 132, 136, 138, 172, 176, 182, 184, 186, 4, 14, 8, 22, 332, 334],
  [16, 22, 14, 8, 112, 118, 136, 138, 114, 132, 172, 176, 182, 184, 186, 4, 332, 334],
  [22, 8, 118, 132, 136, 138, 172, 176, 182, 184, 186, 14, 114, 112, 4, 332, 334],
  [8, 14, 4, 112, 118, 136, 138, 132, 172, 176, 182, 184, 186, 114, 332, 334],
  [14, 4, 118, 126, 128, 132, 136, 138, 172, 176, 186, 114, 112, 182, 184, 332, 334],
  [15, 114, 186, 118, 132, 136, 138, 172, 176, 182, 184],
  [132, 70, 176, 186, 182, 184, 332, 334, 172, 58, 74, 72, 312]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [5, 116, 138, 58, 66, 70, 72, 74, 76, 112, 136],
  [8, 22, 4, 6, 182, 184, 186, 14, 16, 332, 334],
  [368, 10, 14, 6, 16, 24, 26, 189],
  [9, 16, 4, 14, 24, 6, 189],
  [16, 6, 14, 116, 58, 66, 70, 72, 74, 76, 112, 136, 138, 332, 334, 189],
  [6, 14, 116, 58, 66, 70, 72, 74, 76, 112, 136, 138, 332, 334, 189],
  [14, 112, 118, 136, 138, 116, 58, 66, 70, 72, 74, 76, 332, 334, 189],
  [70, 72, 58, 74, 332, 334, 189, 312],
  [15, 78, 186, 58, 68, 76, 80, 82, 172, 182, 184],
  [17, 22, 8, 24, 6, 58, 68, 76, 78, 80, 82, 172, 182, 184, 186],
  [22, 8, 78, 6, 58, 68, 76, 80, 82, 172, 182, 184, 186, 332, 334],
  [23, 78, 82, 56, 68, 74, 80],
  [11, 78, 334, 58, 68, 76, 80, 82, 172, 182, 184, 186, 332],
  [6, 78, 189, 22, 58, 68, 76, 80, 82, 332, 334],
  [71, 189, 334, 332],
  [73, 4, 14, 16, 10],
  [7, 189, 332, 334, 74, 312],
  [263],
  [281, 326, 334],
  [326, 256, 78, 72, 68, 80, 82, 170, 172, 70, 74, 76, 334]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [327],
  [296, 294, 188, 74, 80, 68, 82, 56, 76, 78, 182],
  [297, 186, 188, 182, 184],
  [171, 172, 80, 68, 82, 76, 78, 72, 74],
  [133, 176, 186, 188, 172],
  [52, 54, 46, 40, 312, 314, 332, 334, 42, 44, 36, 170, 188, 272],
  [54, 46, 86, 98, 100, 102, 106, 312, 314, 334, 40, 332, 42, 44, 36, 170, 188, 272],
  [55, 40, 312, 314, 332, 338, 350, 352, 354, 358],
  [339],
  [341, 358, 332, 40, 55, 312, 314],
  [337, 354, 332, 40, 55, 312, 314, 358],
  [359, 334, 312],
  [357, 354, 332, 40, 55, 312, 314, 358],
  [354, 336, 332, 40, 55, 312, 358, 314],
  [336, 334, 312, 332, 40, 55, 314],
  [334, 312, 40, 55, 332, 314],
  [295, 184, 188, 182, 186],
  [304, 286, 188, 296, 288, 182, 132, 130, 294, 138, 112],
  [369, 72, 314, 322, 58, 310, 74, 70, 56, 68, 76, 324, 66],
  [73, 182, 188, 294, 296]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [83, 74, 322, 369, 310, 72, 314, 68, 324],
  [74, 68, 322, 369, 310, 72, 314, 324, 312, 78],
  [68, 78, 72, 310, 324, 314, 369, 312, 322],
  [313],
  [177, 368],
  [173, 368],
  [133, 182, 176, 188, 172],
  [182, 176, 172, 136, 138, 334, 332, 58, 72, 66, 70],
  [368, 136, 138, 334, 332, 58, 72, 66, 70],
  [172, 176, 136, 138, 334, 332, 58, 72, 66, 70],
  [289, 364, 382, 384],
  [369, 322, 314, 324, 332, 334],
  [303, 78, 334, 324, 322, 332],
  [78, 322, 324, 334, 332, 314],
  [322, 332, 334, 324, 314],
  [9, 10, 382, 4, 16, 364, 14, 24],
  [10, 14, 382, 4, 16, 364, 24, 138, 118, 112, 136],
  [14, 16, 182, 184, 186, 4, 332, 334, 382, 364, 138, 118, 112, 136],
  [15, 186, 184, 182],
  [186, 4, 182, 184, 332, 334, 382, 364, 138, 118, 112, 136]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [187, 58, 136, 334, 332, 138, 72, 66, 70],
  [185, 79, 138],
  [113, 58, 332, 334, 70, 72, 66],
  [119, 58, 332, 334, 70, 72, 66],
  [116, 184, 136, 138, 332, 334, 58, 72, 66, 70, 76],
  [79, 136, 138, 334, 332],
  [72, 58, 182, 188, 78, 334, 332],
  [273, 310, 314, 332, 334],
  [79, 138, 334, 332],
  [72, 78, 182, 188, 334, 332, 310, 172, 314],
  [257, 310, 314, 334, 332],
  [47],
  [381],
  [385, 382, 54, 52, 172, 188, 174, 192, 194, 48, 38, 28],
  [382, 194, 54, 52, 172, 188, 174, 192, 28, 48, 38, 364],
  [383],
  [39],
  [78, 58, 72, 310, 314, 322, 324, 364, 334],
  [334, 72, 58, 78, 364, 182, 188],
  [335, 78, 369, 72]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [78, 296, 294, 182, 188, 364, 369],
  [333, 366, 370, 66, 72, 70, 58, 68, 374, 378],
  [173, 364],
  [79, 335, 364],
  [71, 322, 310, 324],
  [83, 370, 335, 378, 366, 374],
  [72, 335, 364],
  [335, 364],
  [73, 322, 324, 334],
  [58, 78, 322, 324, 364, 310],
  [78, 322, 310, 324, 364],
  [322, 324, 310, 364],
  [79, 332, 334],
  [332, 310, 322, 324, 334],
  [365, 68, 72, 70, 58, 78, 66, 74],
  [81, 324],
  [324, 72, 78, 58, 70],
  [72, 78, 70, 58],
  [101, 332, 334],
  [87, 332, 334]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [99, 332, 334],
  [103, 332, 334],
  [315],
  [365, 82, 58, 68, 80, 42, 334, 272, 40, 332, 44, 36, 106],
  [188, 82, 58, 68, 80, 42, 334, 272, 40, 332, 44, 36, 106],
  [73, 58, 80, 332, 334, 42, 272, 40, 44, 36, 106],
  [58, 42, 334, 40, 332, 44, 36, 106, 324],
  [171, 72, 78, 80, 82, 76, 68, 74],
  [29, 324, 334, 332, 106],
  [72, 82, 256, 170, 70, 172, 68, 78, 334, 324],
  [82, 68, 189, 332, 334, 324],
  [83],
  [49, 272, 170, 188, 332, 334],
  [107, 332, 334],
  [40, 334, 48, 28, 332],
  [334, 72, 58, 78],
  [72, 78, 58],
  [335, 80, 78],
  [183, 54, 52, 48, 28],
  [195, 73, 78]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [193, 80, 68, 78],
  [333, 80, 78],
  [324, 40, 334, 58, 188, 332, 73],
  [49, 272, 80, 68, 334, 58, 188, 332],
  [40, 188, 334, 58, 332, 73],
  [174, 172, 192, 41, 188, 194],
  [172, 188, 78, 58],
  [173],
  [59, 182, 188],
  [335, 79],
  [79],
  [333],
  [188, 182],
  [189, 324],
  [324],
  [188],
  [59],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 280 then (if i < 140 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []))) else (if i < 200 then (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])) else (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD [])))) else (if i < 420 then (if i < 340 then (if i < 300 then rowsAtPart14[i-280]?.getD [] else (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD [])) else (if i < 380 then (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []) else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD []))) else (if i < 500 then (if i < 460 then (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD []) else (if i < 480 then rowsAtPart23[i-460]?.getD [] else rowsAtPart24[i-480]?.getD [])) else (if i < 540 then (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD []) else (if i < 560 then rowsAtPart27[i-540]?.getD [] else rowsAtPart28[i-560]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 3),
  (1, 0, 2, 4),
  (1, 0, 2, 5),
  (1, 0, 2, 6),
  (1, 0, 2, 7),
  (1, 0, 2, 8),
  (1, 0, 2, 9),
  (1, 0, 2, 11),
  (1, 0, 2, 12),
  (1, 0, 2, 13),
  (1, 0, 3, 4),
  (1, 0, 3, 5),
  (1, 0, 3, 7),
  (1, 0, 3, 8),
  (1, 0, 3, 9),
  (1, 0, 3, 12),
  (1, 0, 4, 5),
  (1, 0, 4, 6),
  (1, 0, 4, 7),
  (1, 0, 4, 8)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 4, 11),
  (1, 0, 4, 12),
  (1, 0, 4, 13),
  (1, 0, 5, 11),
  (1, 0, 6, 7),
  (1, 0, 6, 8),
  (1, 0, 6, 9),
  (1, 0, 7, 11),
  (1, 0, 7, 12),
  (1, 0, 7, 13),
  (1, 0, 8, 11),
  (1, 0, 8, 12),
  (1, 0, 8, 13),
  (1, 0, 9, 11),
  (1, 0, 9, 12),
  (1, 0, 9, 13),
  (1, 0, 11, 12),
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 6)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 0, 7),
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 13),
  (1, 1, 4, 5),
  (1, 1, 4, 9),
  (1, 1, 4, 10),
  (1, 1, 5, 6),
  (1, 1, 5, 10),
  (1, 1, 5, 11),
  (1, 1, 5, 12),
  (1, 1, 5, 13),
  (1, 1, 6, 9),
  (1, 1, 6, 10),
  (1, 1, 6, 12),
  (1, 1, 6, 13),
  (1, 1, 7, 10),
  (1, 1, 8, 10)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 9, 10),
  (1, 1, 9, 11),
  (1, 1, 9, 12),
  (1, 1, 9, 13),
  (1, 1, 10, 11),
  (1, 1, 10, 12),
  (1, 1, 10, 13),
  (1, 1, 12, 13),
  (1, 2, 0, 1),
  (1, 2, 0, 7),
  (1, 2, 0, 8),
  (1, 2, 0, 11),
  (1, 2, 0, 13),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 10),
  (1, 2, 1, 11),
  (1, 2, 1, 12)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 1, 13),
  (1, 2, 5, 9),
  (1, 2, 5, 11),
  (1, 2, 5, 12),
  (1, 2, 5, 13),
  (1, 2, 6, 7),
  (1, 2, 6, 8),
  (1, 2, 6, 11),
  (1, 2, 6, 12),
  (1, 2, 6, 13),
  (1, 2, 7, 9),
  (1, 2, 7, 10),
  (1, 2, 7, 11),
  (1, 2, 7, 12),
  (1, 2, 7, 13),
  (1, 2, 8, 9),
  (1, 2, 8, 10),
  (1, 2, 8, 11),
  (1, 2, 8, 12),
  (1, 2, 8, 13)
]

def keysAtPart5 : Array (Key) := #[
  (1, 2, 9, 11),
  (1, 2, 9, 12),
  (1, 2, 9, 13),
  (1, 2, 10, 11),
  (1, 2, 10, 13),
  (1, 2, 11, 12),
  (1, 2, 11, 13),
  (1, 3, 0, 1),
  (1, 3, 0, 7),
  (1, 3, 0, 8),
  (1, 3, 0, 9),
  (1, 3, 0, 11),
  (1, 3, 1, 2),
  (1, 3, 1, 5),
  (1, 3, 1, 6),
  (1, 3, 1, 10),
  (1, 3, 1, 13),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 2, 9)
]

def keysAtPart6 : Array (Key) := #[
  (1, 3, 2, 11),
  (1, 3, 5, 7),
  (1, 3, 5, 8),
  (1, 3, 5, 9),
  (1, 3, 5, 11),
  (1, 3, 6, 7),
  (1, 3, 6, 8),
  (1, 3, 6, 9),
  (1, 3, 6, 11),
  (1, 3, 7, 10),
  (1, 3, 7, 13),
  (1, 3, 8, 10),
  (1, 3, 8, 13),
  (1, 3, 9, 10),
  (1, 3, 9, 13),
  (1, 3, 10, 11),
  (1, 3, 11, 13),
  (1, 4, 0, 1),
  (1, 4, 0, 2),
  (1, 4, 0, 3)
]

def keysAtPart7 : Array (Key) := #[
  (1, 4, 0, 7),
  (1, 4, 0, 8),
  (1, 4, 0, 9),
  (1, 4, 0, 10),
  (1, 4, 0, 12),
  (1, 4, 0, 13),
  (1, 4, 1, 2),
  (1, 4, 1, 10),
  (1, 4, 2, 3),
  (1, 4, 2, 7),
  (1, 4, 2, 8),
  (1, 4, 2, 9),
  (1, 4, 2, 10),
  (1, 4, 2, 12),
  (1, 4, 2, 13),
  (1, 4, 3, 10),
  (1, 4, 3, 12),
  (1, 4, 3, 13),
  (1, 4, 7, 10),
  (1, 4, 8, 10)
]

def keysAtPart8 : Array (Key) := #[
  (1, 4, 9, 10),
  (1, 4, 10, 12),
  (1, 4, 10, 13),
  (1, 6, 1, 2),
  (1, 6, 1, 4),
  (1, 6, 1, 7),
  (1, 6, 1, 8),
  (1, 6, 1, 9),
  (1, 6, 1, 10),
  (1, 6, 1, 12),
  (1, 6, 1, 13),
  (1, 6, 2, 3),
  (1, 6, 2, 4),
  (1, 6, 2, 7),
  (1, 6, 2, 8),
  (1, 6, 2, 9),
  (1, 6, 2, 10),
  (1, 6, 2, 12),
  (1, 6, 2, 13),
  (1, 6, 3, 4)
]

def keysAtPart9 : Array (Key) := #[
  (1, 6, 3, 7),
  (1, 6, 3, 8),
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 4, 7),
  (1, 6, 4, 8),
  (1, 6, 4, 9),
  (1, 6, 4, 10),
  (1, 6, 4, 12),
  (1, 6, 4, 13),
  (1, 6, 7, 8),
  (1, 6, 7, 9),
  (1, 6, 7, 10),
  (1, 6, 7, 12),
  (1, 6, 7, 13),
  (1, 6, 8, 9),
  (1, 6, 8, 10),
  (1, 6, 8, 12),
  (1, 6, 8, 13),
  (1, 6, 9, 10)
]

def keysAtPart10 : Array (Key) := #[
  (1, 6, 9, 12),
  (1, 6, 9, 13),
  (1, 6, 10, 12),
  (1, 6, 10, 13),
  (1, 9, 2, 3),
  (1, 9, 2, 5),
  (1, 9, 2, 6),
  (1, 9, 2, 12),
  (1, 9, 2, 13),
  (1, 9, 3, 5),
  (1, 9, 3, 10),
  (1, 9, 4, 5),
  (1, 9, 5, 6),
  (1, 9, 5, 10),
  (1, 9, 5, 11),
  (1, 9, 5, 12),
  (1, 9, 5, 13),
  (1, 9, 6, 10),
  (1, 9, 10, 12),
  (1, 9, 10, 13)
]

def keysAtPart11 : Array (Key) := #[
  (1, 10, 0, 3),
  (1, 10, 0, 4),
  (1, 10, 0, 7),
  (1, 10, 0, 8),
  (1, 10, 0, 11),
  (1, 10, 0, 12),
  (1, 10, 3, 4),
  (1, 10, 3, 5),
  (1, 10, 3, 7),
  (1, 10, 3, 8),
  (1, 10, 3, 11),
  (1, 10, 4, 5),
  (1, 10, 4, 7),
  (1, 10, 4, 8),
  (1, 10, 4, 12),
  (1, 10, 4, 13),
  (1, 10, 5, 6),
  (1, 10, 5, 7),
  (1, 10, 5, 8),
  (1, 10, 5, 9)
]

def keysAtPart12 : Array (Key) := #[
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 6, 7),
  (1, 10, 6, 8),
  (1, 10, 7, 8),
  (1, 10, 7, 9),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 8, 11),
  (1, 10, 8, 12),
  (1, 10, 8, 13),
  (1, 10, 11, 12),
  (1, 10, 11, 13),
  (1, 11, 0, 1),
  (1, 11, 0, 3),
  (1, 11, 0, 7),
  (1, 11, 0, 8),
  (1, 11, 0, 12)
]

def keysAtPart13 : Array (Key) := #[
  (1, 11, 0, 13),
  (1, 11, 1, 2),
  (1, 11, 1, 3),
  (1, 11, 1, 4),
  (1, 11, 1, 7),
  (1, 11, 1, 8),
  (1, 11, 1, 9),
  (1, 11, 1, 10),
  (1, 11, 1, 12),
  (1, 11, 1, 13),
  (1, 11, 2, 3),
  (1, 11, 2, 7),
  (1, 11, 2, 8),
  (1, 11, 2, 12),
  (1, 11, 2, 13),
  (1, 11, 3, 4),
  (1, 11, 3, 7),
  (1, 11, 3, 8),
  (1, 11, 3, 9),
  (1, 11, 3, 10)
]

def keysAtPart14 : Array (Key) := #[
  (1, 11, 3, 12),
  (1, 11, 3, 13),
  (1, 11, 4, 7),
  (1, 11, 4, 8),
  (1, 11, 4, 12),
  (1, 11, 4, 13),
  (1, 11, 7, 8),
  (1, 11, 7, 9),
  (1, 11, 7, 10),
  (1, 11, 7, 12),
  (1, 11, 7, 13),
  (1, 11, 8, 9),
  (1, 11, 8, 10),
  (1, 11, 8, 12),
  (1, 11, 8, 13),
  (1, 11, 9, 12),
  (1, 11, 9, 13),
  (1, 11, 10, 12),
  (1, 11, 10, 13),
  (1, 11, 12, 13)
]

def keysAtPart15 : Array (Key) := #[
  (1, 12, 0, 1),
  (1, 12, 0, 7),
  (1, 12, 0, 8),
  (1, 12, 0, 9),
  (1, 12, 0, 11),
  (1, 12, 1, 2),
  (1, 12, 1, 6),
  (1, 12, 1, 10),
  (1, 12, 1, 11),
  (1, 12, 2, 7),
  (1, 12, 2, 8),
  (1, 12, 2, 9),
  (1, 12, 2, 11),
  (1, 12, 5, 11),
  (1, 12, 6, 7),
  (1, 12, 6, 8),
  (1, 12, 6, 9),
  (1, 12, 6, 11),
  (1, 12, 7, 10),
  (1, 12, 8, 10)
]

def keysAtPart16 : Array (Key) := #[
  (1, 12, 9, 10),
  (1, 12, 10, 11),
  (1, 13, 0, 1),
  (1, 13, 0, 2),
  (1, 13, 0, 3),
  (1, 13, 0, 5),
  (1, 13, 0, 7),
  (1, 13, 0, 8),
  (1, 13, 0, 9),
  (1, 13, 0, 10),
  (1, 13, 0, 11),
  (1, 13, 1, 2),
  (1, 13, 1, 10),
  (1, 13, 2, 3),
  (1, 13, 2, 5),
  (1, 13, 2, 7),
  (1, 13, 2, 8),
  (1, 13, 2, 9),
  (1, 13, 2, 10),
  (1, 13, 2, 11)
]

def keysAtPart17 : Array (Key) := #[
  (1, 13, 3, 10),
  (1, 13, 5, 10),
  (1, 13, 5, 11),
  (1, 13, 7, 10),
  (1, 13, 7, 11),
  (1, 13, 8, 10),
  (1, 13, 9, 10),
  (1, 13, 9, 11),
  (1, 13, 10, 11),
  (2, 12778, 0, 0),
  (2, 1957, 0, 0),
  (2, 1717, 0, 0),
  (2, 14313, 0, 0),
  (2, 422, 0, 0),
  (2, 954, 0, 0),
  (2, 13242, 0, 0),
  (2, 14309, 0, 0),
  (2, 12395, 0, 0),
  (2, 13413, 0, 0),
  (2, 1185, 0, 0)
]

def keysAtPart18 : Array (Key) := #[
  (2, 12385, 0, 0),
  (2, 1958, 0, 0),
  (2, 1974, 0, 0),
  (2, 1205, 0, 0),
  (2, 1959, 0, 0),
  (2, 1953, 0, 0),
  (2, 14255, 0, 0),
  (2, 1269, 0, 0),
  (2, 9957, 0, 0),
  (2, 9829, 0, 0),
  (2, 13227, 0, 0),
  (2, 9825, 0, 0),
  (2, 565, 0, 0),
  (2, 929, 0, 0),
  (2, 1589, 0, 0),
  (2, 930, 0, 0),
  (2, 1189, 0, 0),
  (2, 928, 0, 0),
  (2, 13742, 0, 0),
  (2, 13226, 0, 0)
]

def keysAtPart19 : Array (Key) := #[
  (2, 4542, 0, 0),
  (2, 12718, 0, 0),
  (2, 955, 0, 0),
  (2, 2023, 0, 0),
  (2, 438, 0, 0),
  (2, 2043, 0, 0),
  (2, 5034, 0, 0),
  (2, 1978, 0, 0),
  (2, 14251, 0, 0),
  (2, 13738, 0, 0),
  (2, 506, 0, 0),
  (2, 1653, 0, 0),
  (2, 9333, 0, 0),
  (2, 13429, 0, 0),
  (2, 1063, 0, 0),
  (2, 1446, 0, 0),
  (2, 13933, 0, 0),
  (2, 13357, 0, 0),
  (2, 1059, 0, 0),
  (2, 9325, 0, 0)
]

def keysAtPart20 : Array (Key) := #[
  (2, 933, 0, 0),
  (2, 5229, 0, 0),
  (2, 39, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 140 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))))) else (if i < 300 then (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))) else (if i < 360 then (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0))) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(356, 58), (68, 57), (73, 69), (76, 75), (77, 77), (79, 81), (80, 83), (353, 0)],
  [(173, 173), (184, 177), (191, 187), (192, 189), (374, 0)],
  [(168, 171), (183, 175), (192, 183), (196, 185), (199, 187), (202, 193), (203, 195), (370, 0)],
  [(75, 59), (98, 81), (99, 83), (350, 0)],
  [(146, 115), (148, 119), (151, 131), (363, 0)],
  [(147, 115), (155, 119), (160, 131), (363, 0)],
  [(269, 311), (281, 315), (285, 317), (390, 0)],
  [(409, 335), (358, 328), (267, 311), (279, 315), (349, 0)],
  [(288, 329), (290, 335), (358, 0)],
  [(411, 323), (410, 324), (292, 329), (294, 335), (358, 0)],
  [(255, 311), (256, 315), (257, 323), (258, 325), (259, 333), (260, 335), (349, 0)],
  [(267, 311), (279, 315), (288, 323), (292, 325), (297, 333), (298, 335), (349, 0)],
  [(413, 309), (414, 329), (270, 313), (278, 327), (356, 0)],
  [(413, 309), (414, 329), (415, 315), (349, 310), (261, 313), (266, 327), (356, 0)],
  [(413, 309), (414, 329), (330, 365), (339, 369), (342, 375), (344, 379), (348, 385), (367, 0)],
  [(144, 113), (153, 117), (161, 133), (355, 0)],
  [(174, 173), (185, 177), (190, 183), (195, 187), (196, 189), (351, 0)],
  [(418, 137), (407, 117), (408, 133), (354, 112), (137, 115), (139, 119), (351, 0)],
  [(82, 67), (92, 71), (100, 75), (105, 81), (106, 83), (418, 137), (420, 128), (141, 113), (150, 117), (159, 133), (354, 0)],
  [(145, 113), (154, 117), (162, 133), (355, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(355, 112), (418, 137), (422, 139), (137, 115), (139, 119), (140, 127), (141, 129), (374, 188), (404, 183), (419, 185), (168, 171), (183, 175), (382, 0)],
  [(263, 311), (275, 315), (282, 323), (283, 325), (284, 333), (285, 335), (349, 0)],
  [(424, 317), (417, 312), (261, 311), (270, 315), (272, 325), (273, 333), (274, 335), (349, 0)],
  [(413, 309), (414, 329), (424, 317), (330, 365), (339, 369), (342, 375), (347, 383), (348, 385), (425, 322), (271, 313), (287, 327), (391, 0)],
  [(426, 387), (423, 176), (164, 171), (179, 175), (188, 193), (189, 195), (366, 0)],
  [(355, 112), (418, 137), (137, 115), (139, 119), (140, 127), (141, 129), (404, 183), (419, 185), (427, 172), (163, 171), (171, 175), (172, 177), (382, 0)],
  [(413, 309), (414, 329), (358, 78), (71, 57), (105, 81), (106, 83), (355, 112), (418, 137), (428, 186), (137, 115), (139, 119), (141, 129), (142, 131), (175, 173), (186, 177), (191, 183), (363, 0)],
  [(413, 309), (414, 329), (76, 59), (90, 71), (95, 73), (100, 79), (101, 81), (369, 0)],
  [(413, 309), (414, 329), (358, 78), (71, 57), (82, 67), (105, 81), (106, 83), (422, 139), (429, 188), (176, 173), (199, 187), (423, 0)],
  [(413, 309), (8, 5), (15, 7), (21, 9), (28, 15), (31, 17), (34, 19), (36, 23), (360, 0)],
  [(413, 309), (432, 25), (360, 18), (26, 13), (35, 27), (373, 0)],
  [(433, 6), (11, 11), (14, 19), (362, 0)],
  [(432, 25), (434, 16), (13, 7), (25, 13), (32, 27), (373, 0)],
  [(435, 22), (23, 11), (30, 17), (33, 19), (362, 0)],
  [(432, 25), (436, 8), (10, 7), (17, 13), (19, 17), (20, 23), (22, 27), (372, 0)],
  [(4, 5), (12, 7), (18, 9), (24, 13), (27, 23), (28, 25), (29, 27), (373, 0)],
  [(432, 25), (431, 116), (138, 113), (146, 115), (148, 119), (149, 127), (150, 129), (153, 137), (154, 139), (438, 15), (437, 4), (0, 7), (3, 13), (5, 17), (7, 23), (9, 27), (372, 0)],
  [(0, 7), (1, 9), (2, 11), (4, 15), (5, 17), (6, 19), (387, 0)],
  [(413, 309), (432, 25), (360, 18), (26, 13), (35, 27), (373, 0)],
  [(426, 387), (405, 384), (329, 365), (346, 383), (389, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(426, 387), (16, 11), (22, 27), (442, 368), (323, 365), (337, 383), (378, 0)],
  [(354, 132), (440, 5), (432, 25), (192, 183), (196, 185), (199, 187), (155, 119), (443, 9), (441, 22), (23, 11), (33, 19), (362, 0)],
  [(440, 5), (432, 25), (192, 183), (196, 185), (199, 187), (444, 16), (19, 9), (25, 13), (30, 23), (32, 27), (373, 0)],
  [(440, 5), (445, 6), (10, 9), (11, 11), (13, 17), (14, 19), (362, 0)],
  [(413, 309), (414, 329), (432, 25), (176, 173), (187, 177), (192, 183), (196, 185), (199, 187), (358, 78), (439, 132), (82, 67), (103, 77), (143, 113), (152, 117), (155, 119), (161, 137), (162, 139), (440, 5), (446, 14), (12, 7), (18, 9), (24, 13), (27, 23), (29, 27), (373, 0)],
  [(4, 5), (12, 7), (18, 9), (24, 13), (27, 23), (28, 25), (29, 27), (373, 0)],
  [(5, 5), (25, 13), (32, 27), (373, 0)],
  [(448, 15), (432, 25), (449, 17), (441, 4), (3, 13), (9, 27), (400, 0)],
  [(7, 5), (23, 11), (27, 15), (30, 17), (395, 0)],
  [(11, 7), (16, 9), (23, 23), (450, 0)],
  [(176, 173), (192, 183), (196, 185), (199, 187), (432, 25), (448, 15), (450, 8), (1, 5), (19, 17), (443, 0)],
  [(69, 57), (74, 59), (85, 69), (90, 75), (91, 77), (92, 79), (93, 81), (94, 83), (176, 173), (192, 183), (196, 185), (199, 187), (451, 23), (448, 15), (452, 11), (453, 6), (0, 5), (13, 17), (395, 0)],
  [(70, 57), (86, 69), (95, 75), (97, 79), (98, 81), (99, 83), (395, 0)],
  [(0, 5), (11, 11), (12, 15), (13, 17), (14, 19), (454, 71), (455, 73), (447, 58), (68, 57), (73, 69), (78, 79), (79, 81), (80, 83), (361, 0)],
  [(205, 257), (209, 259), (211, 261), (212, 265), (213, 273), (214, 275), (215, 277), (216, 279), (377, 0)],
  [(413, 309), (414, 329), (220, 287), (221, 289), (222, 295), (223, 297), (224, 303), (225, 305), (371, 0)],
  [(413, 309), (414, 329), (457, 263), (458, 281), (402, 290), (227, 287), (231, 289), (237, 295), (238, 297), (240, 303), (241, 305), (371, 0)],
  [(266, 311), (278, 315), (287, 323), (291, 325), (295, 333), (296, 335), (349, 0)],
  [(353, 290), (227, 287), (231, 289), (236, 293), (239, 299), (240, 303), (241, 305), (242, 307), (359, 0)],
  [(229, 287), (233, 289), (244, 293), (250, 303), (251, 305), (252, 307), (365, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(165, 183), (166, 185), (167, 187), (168, 189), (350, 58), (462, 297), (68, 57), (461, 294), (228, 287), (232, 289), (243, 293), (246, 299), (247, 303), (248, 305), (249, 307), (359, 0)],
  [(147, 115), (155, 119), (158, 127), (159, 129), (161, 137), (162, 139), (374, 0)],
  [(413, 309), (414, 329), (457, 263), (460, 327), (398, 50), (43, 29), (51, 39), (64, 49), (396, 0)],
  [(413, 309), (414, 329), (465, 52), (44, 29), (52, 39), (65, 49), (399, 0)],
  [(413, 309), (414, 329), (45, 29), (53, 39), (66, 49), (67, 53), (401, 0)],
  [(300, 337), (305, 341), (306, 349), (307, 357), (308, 359), (386, 0)],
  [(468, 339), (309, 351), (310, 353), (311, 355), (467, 0)],
  [(468, 339), (301, 351), (302, 353), (467, 0)],
  [(413, 309), (414, 329), (424, 317), (304, 337), (312, 341), (313, 347), (317, 349), (321, 357), (392, 0)],
  [(468, 339), (318, 351), (319, 353), (467, 0)],
  [(413, 309), (414, 329), (468, 339), (45, 29), (53, 39), (66, 49), (67, 53), (469, 341), (472, 357), (386, 348), (314, 351), (315, 353), (401, 0)],
  [(471, 359), (469, 341), (473, 354), (316, 349), (320, 357), (386, 0)],
  [(471, 359), (474, 336), (303, 355), (470, 0)],
  [(228, 287), (232, 289), (243, 293), (245, 297), (246, 299), (247, 303), (248, 305), (249, 307), (359, 0)],
  [(380, 290), (236, 293), (239, 299), (240, 303), (242, 307), (359, 0)],
  [(424, 317), (331, 367), (333, 371), (334, 375), (335, 379), (336, 381), (390, 0)],
  [(70, 57), (86, 69), (95, 75), (96, 77), (97, 79), (98, 81), (99, 83), (461, 0)],
  [(72, 57), (80, 59), (84, 67), (94, 71), (104, 77), (478, 0)],
  [(413, 309), (414, 329), (424, 317), (460, 327), (331, 367), (333, 371), (334, 375), (335, 379), (336, 381), (480, 83), (383, 80), (79, 59), (83, 67), (93, 71), (390, 0)],
  [(424, 317), (331, 367), (333, 371), (334, 375), (335, 379), (336, 381), (481, 74), (76, 59), (81, 67), (90, 71), (390, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(261, 311), (270, 315), (271, 323), (272, 325), (273, 333), (274, 335), (349, 0)],
  [(426, 387), (164, 171), (172, 173), (179, 175), (184, 183), (185, 185), (186, 187), (187, 189), (188, 193), (189, 195), (366, 0)],
  [(426, 387), (163, 171), (171, 175), (173, 183), (174, 185), (175, 187), (176, 189), (177, 193), (178, 195), (388, 0)],
  [(147, 115), (155, 119), (159, 129), (160, 131), (161, 137), (162, 139), (363, 0)],
  [(460, 327), (483, 313), (430, 75), (447, 189), (486, 133), (429, 116), (150, 129), (407, 0)],
  [(413, 309), (414, 329), (460, 327), (483, 313), (484, 177), (485, 173), (430, 75), (487, 182), (358, 78), (447, 189), (191, 187), (71, 57), (105, 81), (106, 83), (464, 133), (423, 116), (146, 115), (148, 119), (149, 127), (150, 129), (374, 0)],
  [(460, 327), (483, 313), (487, 182), (430, 75), (191, 187), (192, 189), (464, 133), (429, 116), (146, 115), (148, 119), (149, 127), (150, 129), (374, 0)],
  [(426, 387), (226, 287), (231, 291), (232, 295), (233, 297), (234, 305), (235, 307), (381, 0)],
  [(413, 309), (414, 329), (426, 387), (460, 327), (323, 365), (337, 383), (338, 385), (490, 289), (352, 302), (230, 287), (240, 291), (247, 295), (250, 297), (253, 305), (254, 307), (381, 0)],
  [(413, 309), (414, 329), (460, 327), (483, 313), (240, 291), (247, 295), (250, 297), (403, 0)],
  [(413, 309), (414, 329), (460, 327), (483, 313), (416, 58), (492, 303), (430, 75), (68, 57), (73, 69), (77, 77), (79, 81), (80, 83), (352, 288), (231, 291), (232, 295), (233, 297), (353, 0)],
  [(460, 327), (483, 313), (491, 369), (493, 78), (430, 75), (78, 59), (82, 67), (92, 71), (97, 73), (105, 81), (106, 83), (418, 137), (422, 139), (488, 0)],
  [(426, 387), (10, 7), (22, 27), (378, 0)],
  [(426, 387), (495, 9), (362, 18), (14, 7), (35, 27), (378, 0)],
  [(432, 25), (496, 10), (11, 7), (16, 9), (23, 23), (441, 0)],
  [(4, 5), (12, 7), (18, 9), (24, 13), (27, 23), (28, 25), (29, 27), (373, 0)],
  [(498, 15), (432, 25), (497, 16), (13, 7), (19, 9), (25, 13), (30, 23), (32, 27), (373, 0)],
  [(175, 173), (186, 177), (489, 0)],
  [(174, 173), (185, 177), (190, 183), (195, 187), (196, 189), (78, 59), (97, 73), (421, 0)],
  [(460, 327), (483, 313), (138, 117), (143, 133), (145, 139), (430, 75), (429, 188), (447, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(460, 327), (483, 313), (139, 113), (148, 117), (155, 133), (156, 137), (157, 139), (430, 75), (354, 0)],
  [(460, 327), (483, 313), (488, 368), (500, 187), (502, 113), (503, 119), (430, 75), (323, 365), (337, 383), (354, 132), (440, 5), (147, 115), (158, 127), (159, 129), (499, 182), (404, 0)],
  [(483, 313), (78, 59), (82, 67), (92, 71), (97, 73), (100, 75), (103, 77), (501, 185), (488, 368), (500, 187), (502, 113), (503, 119), (447, 189), (504, 116), (323, 365), (337, 383), (338, 385), (146, 115), (149, 127), (150, 129), (151, 131), (152, 133), (490, 289), (404, 183), (462, 297), (476, 295), (384, 290), (227, 287), (241, 305), (477, 0)],
  [(413, 309), (414, 329), (460, 327), (483, 313), (430, 75), (358, 70), (69, 57), (85, 69), (91, 77), (93, 81), (94, 83), (376, 172), (174, 185), (175, 187), (462, 297), (476, 295), (461, 0)],
  [(413, 309), (457, 263), (210, 259), (217, 265), (218, 277), (219, 279), (357, 0)],
  [(78, 59), (82, 67), (92, 71), (97, 73), (100, 75), (105, 81), (106, 83), (505, 136), (418, 0)],
  [(413, 309), (457, 263), (460, 327), (483, 313), (506, 58), (507, 273), (430, 75), (73, 69), (74, 71), (77, 77), (79, 81), (80, 83), (463, 171), (394, 256), (204, 259), (206, 265), (207, 277), (208, 279), (357, 0)],
  [(413, 309), (457, 263), (204, 259), (206, 265), (207, 277), (208, 279), (357, 0)],
  [(42, 29), (47, 37), (54, 41), (60, 49), (61, 51), (62, 53), (63, 55), (375, 0)],
  [(426, 387), (327, 365), (336, 369), (345, 385), (379, 0)],
  [(426, 387), (512, 381), (332, 367), (343, 379), (397, 0)],
  [(426, 387), (512, 381), (513, 385), (379, 368), (331, 367), (335, 379), (397, 0)],
  [(426, 387), (328, 365), (337, 369), (346, 385), (379, 0)],
  [(38, 29), (46, 37), (49, 41), (50, 49), (51, 51), (52, 53), (53, 55), (375, 0)],
  [(413, 309), (414, 329), (424, 317), (426, 387), (460, 327), (483, 313), (512, 381), (368, 80), (430, 75), (83, 67), (88, 69), (93, 71), (481, 369), (379, 384), (332, 367), (340, 371), (341, 375), (343, 379), (390, 0)],
  [(506, 332), (268, 311), (280, 315), (289, 323), (293, 325), (517, 0)],
  [(413, 309), (414, 329), (460, 327), (483, 313), (269, 311), (281, 315), (290, 323), (294, 325), (482, 68), (88, 81), (89, 83), (383, 0)],
  [(460, 327), (483, 313), (479, 73), (519, 335), (430, 75), (518, 58), (68, 57), (73, 69), (77, 77), (79, 81), (80, 83), (461, 0)],
  [(424, 317), (512, 381), (268, 311), (280, 315), (289, 323), (293, 325), (390, 0)],
  [(413, 309), (414, 329), (424, 317), (460, 327), (512, 381), (515, 383), (173, 183), (174, 185), (175, 187), (176, 189), (485, 368), (462, 297), (476, 295), (331, 367), (333, 371), (334, 375), (335, 379), (338, 385), (479, 73), (520, 78), (71, 57), (78, 59), (82, 67), (87, 69), (92, 71), (100, 75), (103, 77), (105, 81), (106, 83), (521, 333), (418, 137), (422, 139), (505, 334), (269, 311), (281, 315), (290, 323), (294, 325), (385, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(424, 317), (426, 387), (512, 381), (71, 57), (78, 59), (82, 67), (87, 69), (92, 71), (97, 73), (100, 75), (103, 77), (269, 311), (281, 315), (290, 323), (294, 325), (478, 369), (379, 384), (332, 367), (340, 371), (341, 375), (343, 379), (390, 0)],
  [(413, 309), (414, 329), (460, 327), (483, 313), (92, 79), (93, 81), (94, 83), (383, 0)],
  [(413, 309), (483, 313), (512, 381), (80, 59), (84, 67), (89, 69), (94, 71), (99, 73), (102, 75), (106, 79), (299, 333), (412, 0)],
  [(413, 309), (414, 329), (424, 317), (426, 387), (460, 327), (483, 313), (512, 381), (269, 311), (281, 315), (290, 323), (294, 325), (523, 79), (524, 71), (519, 369), (379, 384), (332, 367), (340, 371), (341, 375), (343, 379), (525, 83), (383, 80), (79, 59), (83, 67), (88, 69), (390, 0)],
  [(413, 309), (414, 329), (460, 327), (483, 313), (269, 311), (290, 323), (294, 325), (523, 79), (526, 72), (98, 81), (99, 83), (383, 0)],
  [(413, 309), (414, 329), (460, 327), (483, 313), (75, 59), (97, 79), (98, 81), (99, 83), (356, 332), (383, 310), (268, 0)],
  [(413, 309), (414, 329), (460, 327), (483, 313), (527, 335), (356, 332), (528, 73), (280, 315), (517, 0)],
  [(413, 309), (414, 329), (460, 327), (483, 313), (529, 58), (79, 81), (80, 83), (383, 0)],
  [(424, 317), (426, 387), (460, 327), (483, 313), (512, 381), (524, 71), (527, 335), (530, 78), (430, 75), (528, 73), (71, 57), (78, 59), (82, 67), (87, 69), (103, 77), (105, 81), (106, 83), (418, 137), (422, 139), (505, 332), (280, 315), (478, 369), (379, 384), (332, 367), (340, 371), (341, 375), (343, 379), (390, 0)],
  [(78, 59), (82, 67), (92, 71), (97, 73), (100, 75), (105, 81), (106, 83), (508, 138), (422, 0)],
  [(413, 309), (414, 329), (460, 327), (483, 313), (532, 79), (356, 58), (79, 81), (80, 83), (383, 0)],
  [(413, 309), (483, 313), (512, 381), (322, 367), (324, 371), (325, 375), (326, 379), (412, 332), (521, 0)],
  [(413, 309), (414, 329), (483, 313), (79, 59), (83, 67), (88, 69), (93, 71), (98, 73), (101, 75), (105, 79), (534, 365), (526, 335), (358, 332), (268, 311), (289, 323), (529, 0)],
  [(413, 309), (414, 329), (460, 327), (483, 313), (535, 81), (369, 334), (269, 311), (290, 323), (526, 364), (383, 82), (322, 367), (324, 371), (325, 375), (326, 379), (525, 0)],
  [(413, 309), (414, 329), (460, 327), (483, 313), (536, 324), (293, 333), (294, 335), (358, 74), (430, 0)],
  [(413, 309), (414, 329), (424, 317), (483, 313), (109, 85), (118, 89), (122, 95), (126, 97), (131, 105), (132, 111), (393, 0)],
  [(413, 309), (414, 329), (424, 317), (483, 313), (107, 85), (112, 89), (113, 95), (114, 97), (115, 105), (116, 111), (393, 0)],
  [(413, 309), (414, 329), (424, 317), (483, 313), (108, 85), (117, 89), (121, 95), (125, 97), (129, 105), (130, 111), (393, 0)],
  [(413, 309), (414, 329), (424, 317), (483, 313), (110, 85), (119, 89), (123, 95), (127, 97), (133, 105), (134, 111), (393, 0)],
  [(262, 311), (276, 323), (277, 325), (280, 333), (281, 335), (533, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(426, 387), (483, 313), (511, 47), (542, 315), (323, 369), (329, 385), (532, 79), (538, 101), (539, 87), (540, 99), (541, 103), (475, 55), (485, 173), (405, 189), (466, 170), (165, 183), (166, 185), (167, 187), (350, 0)],
  [(483, 313), (511, 47), (542, 315), (532, 79), (538, 101), (539, 87), (540, 99), (541, 103), (543, 365), (475, 55), (522, 173), (466, 170), (165, 183), (166, 185), (167, 187), (350, 0)],
  [(483, 313), (70, 57), (86, 69), (95, 75), (96, 77), (97, 79), (99, 83), (451, 23), (544, 188), (453, 6), (456, 0)],
  [(413, 309), (414, 329), (460, 327), (483, 313), (542, 315), (532, 79), (535, 81), (430, 75), (494, 322), (264, 311), (507, 273), (545, 73), (358, 70), (85, 69), (94, 83), (454, 189), (544, 0)],
  [(163, 173), (463, 0)],
  [(457, 263), (460, 327), (483, 313), (511, 47), (542, 315), (37, 37), (39, 41), (40, 43), (41, 45), (43, 51), (44, 53), (45, 55), (535, 81), (532, 79), (430, 75), (494, 322), (546, 58), (264, 311), (73, 69), (74, 71), (75, 73), (77, 77), (80, 83), (507, 273), (510, 257), (547, 171), (398, 188), (459, 172), (176, 0)],
  [(460, 327), (483, 313), (537, 58), (535, 81), (430, 75), (77, 77), (459, 0)],
  [(460, 327), (483, 313), (542, 315), (168, 171), (176, 173), (454, 71), (532, 79), (535, 81), (430, 75), (494, 322), (456, 7), (264, 311), (510, 257), (549, 72), (70, 57), (75, 59), (96, 77), (451, 23), (453, 0)],
  [(80, 59), (94, 71), (99, 73), (106, 79), (537, 0)],
  [(457, 263), (511, 47), (48, 37), (55, 41), (58, 43), (59, 45), (64, 51), (65, 53), (66, 55), (398, 0)],
  [(413, 309), (414, 329), (424, 317), (483, 313), (111, 85), (120, 89), (124, 95), (128, 97), (135, 105), (136, 111), (393, 0)],
  [(413, 309), (414, 329), (483, 313), (516, 39), (542, 315), (538, 101), (539, 87), (540, 99), (541, 103), (553, 107), (475, 55), (399, 0)],
  [(413, 309), (414, 329), (426, 387), (460, 327), (483, 313), (512, 381), (515, 383), (516, 39), (542, 315), (551, 83), (537, 70), (430, 75), (85, 69), (91, 77), (93, 81), (368, 322), (547, 171), (264, 311), (286, 325), (289, 333), (454, 189), (507, 273), (553, 107), (506, 182), (552, 49), (548, 29), (173, 173), (180, 175), (193, 193), (194, 195), (554, 40), (56, 53), (57, 55), (514, 364), (322, 367), (326, 379), (397, 0)],
  [(413, 309), (414, 329), (460, 327), (483, 313), (551, 83), (537, 70), (555, 334), (93, 81), (269, 311), (290, 323), (294, 325), (383, 0)],
  [(413, 309), (414, 329), (460, 327), (483, 313), (551, 83), (269, 311), (290, 323), (294, 325), (383, 0)],
  [(426, 387), (512, 381), (515, 383), (516, 39), (173, 173), (180, 175), (192, 189), (193, 193), (194, 195), (514, 364), (322, 367), (326, 379), (397, 0)],
  [(170, 171), (178, 173), (194, 183), (198, 185), (201, 187), (203, 189), (86, 69), (406, 0)],
  [(551, 83), (169, 171), (177, 173), (193, 183), (197, 185), (200, 187), (202, 189), (364, 0)],
  [(413, 309), (414, 329), (460, 327), (483, 313), (551, 83), (268, 311), (289, 323), (293, 325), (383, 0)],
  [(413, 309), (414, 329), (483, 313), (516, 39), (542, 315), (551, 83), (535, 81), (538, 101), (539, 87), (540, 99), (541, 103), (553, 107), (86, 69), (528, 322), (475, 55), (548, 29), (264, 311), (399, 48), (507, 273), (48, 37), (58, 43), (59, 45), (544, 0)]
]

def hintsAtPart8 : Array (List (ℕ × ℕ)) := #[
  [(551, 83), (48, 37), (55, 41), (58, 43), (59, 45), (553, 107), (544, 0)],
  [(413, 309), (414, 329), (483, 313), (516, 39), (542, 315), (551, 83), (538, 101), (539, 87), (540, 99), (541, 103), (553, 107), (86, 69), (98, 81), (562, 324), (475, 55), (265, 311), (507, 273), (563, 49), (399, 28), (37, 37), (40, 43), (41, 45), (544, 0)],
  [(426, 387), (512, 381), (515, 383), (516, 39), (39, 29), (55, 49), (56, 53), (57, 55), (514, 364), (322, 367), (326, 379), (397, 0)],
  [(551, 83), (556, 72), (86, 69), (98, 81), (559, 195), (557, 335), (560, 193), (561, 333), (564, 40), (39, 29), (55, 49), (56, 53), (57, 55), (565, 174), (558, 183), (181, 185), (182, 187), (350, 0)],
  [(485, 368), (522, 364), (323, 0)],
  [(542, 315), (567, 173), (75, 73), (78, 79), (79, 81), (557, 335), (561, 333), (509, 310), (264, 323), (265, 325), (493, 0)],
  [(424, 317), (512, 381), (542, 315), (269, 311), (290, 323), (294, 325), (527, 364), (78, 59), (82, 67), (87, 69), (92, 71), (97, 73), (322, 367), (324, 371), (325, 375), (326, 379), (390, 0)],
  [(424, 317), (512, 381), (542, 315), (78, 59), (82, 67), (87, 69), (92, 71), (97, 73), (569, 335), (532, 332), (268, 311), (289, 323), (293, 325), (531, 364), (322, 367), (324, 371), (325, 375), (326, 379), (390, 0)],
  [(570, 79), (293, 325), (561, 80), (535, 0)],
  [(567, 173), (570, 79), (568, 59), (566, 0)],
  [(413, 309), (414, 329), (460, 327), (483, 313), (551, 83), (570, 79), (571, 333), (535, 81), (557, 335), (430, 75), (454, 71), (550, 68), (73, 59), (86, 73), (358, 0)],
  [(460, 327), (483, 313), (542, 315), (551, 83), (567, 173), (570, 79), (571, 333), (535, 81), (573, 189), (557, 335), (566, 58), (572, 182), (430, 75), (493, 322), (73, 69), (74, 71), (75, 73), (77, 77), (165, 171), (264, 311), (459, 256), (510, 0)],
  [(460, 327), (542, 315), (551, 83), (567, 173), (570, 79), (571, 333), (574, 324), (572, 182), (566, 58), (265, 311), (294, 335), (165, 171), (73, 69), (74, 71), (75, 73), (76, 75), (77, 77), (79, 81), (510, 257), (459, 0)],
  [(460, 327), (542, 315), (551, 83), (567, 173), (570, 79), (571, 333), (574, 324), (575, 188), (73, 69), (74, 71), (75, 73), (76, 75), (77, 77), (79, 81), (265, 311), (294, 335), (168, 171), (510, 257), (459, 0)],
  [(460, 327), (483, 313), (551, 83), (570, 79), (571, 333), (574, 324), (575, 188), (576, 59), (294, 335), (556, 72), (430, 75), (70, 57), (86, 69), (96, 77), (98, 81), (456, 7), (451, 23), (453, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 483 then (if i < 443 then (if i < 423 then hintsAtPart0[i-403]?.getD [] else hintsAtPart1[i-423]?.getD []) else (if i < 463 then hintsAtPart2[i-443]?.getD [] else hintsAtPart3[i-463]?.getD [])) else (if i < 523 then (if i < 503 then hintsAtPart4[i-483]?.getD [] else hintsAtPart5[i-503]?.getD []) else (if i < 543 then hintsAtPart6[i-523]?.getD [] else (if i < 563 then hintsAtPart7[i-543]?.getD [] else hintsAtPart8[i-563]?.getD []))))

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
theorem allRupChunk144 : (List.range' 144 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk156 : (List.range' 156 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk168 : (List.range' 168 7).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 175) : testRup i = true := by
  have partition : List.range 175 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 12) ++ (List.range' 156 12) ++ (List.range' 168 7) := by decide +kernel
  have all : (List.range 175).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144, allRupChunk156, allRupChunk168]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 403 577 allSeeds
  · intro j lo hi
    have check := allRup (j-403) (by omega)
    have e : 403+(j-403) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29968_aux

theorem PEqualNP.Outside.L_lib_29968 :
    let N : List (List ℕ) := [[1, 10], [2, 3], [3, 4], [4, 12], [6, 11], [0, 7], [0, 5], [0, 8], [1, 9], [0, 1], [1, 2], [5, 6], [4, 13], [4, 6]]
    ∀ M : List (List ℕ), M.length = 14 →
      (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 11 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29968_aux.verified M hM
