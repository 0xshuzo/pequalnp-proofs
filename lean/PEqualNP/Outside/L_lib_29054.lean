import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29054_aux
def base : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 11], [5, 12], [0, 6], [0, 13], [1, 8], [2, 9], [1, 2], [2, 3], [4, 5], [5, 6], [0, 1]]
def n : ℕ := 14
def s : ℕ := 3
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
  [5, 7],
  [5, 11],
  [5, 21],
  [5, 23],
  [7, 9],
  [7, 13],
  [7, 17],
  [7, 19],
  [7, 21],
  [7, 25],
  [7, 27],
  [9, 11],
  [9, 21],
  [9, 23],
  [11, 13],
  [11, 17],
  [11, 19],
  [11, 21],
  [11, 25],
  [11, 27]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [13, 21],
  [13, 23],
  [17, 21],
  [17, 23],
  [19, 21],
  [19, 23],
  [21, 23],
  [21, 25],
  [21, 27],
  [23, 25],
  [23, 27],
  [29, 37],
  [29, 41],
  [29, 43],
  [29, 45],
  [29, 47],
  [29, 53],
  [29, 55],
  [37, 39],
  [37, 41]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [37, 43],
  [37, 45],
  [37, 47],
  [37, 51],
  [37, 53],
  [37, 55],
  [39, 41],
  [39, 43],
  [39, 45],
  [39, 47],
  [39, 53],
  [39, 55],
  [41, 43],
  [41, 45],
  [41, 47],
  [41, 51],
  [41, 53],
  [43, 45],
  [43, 47],
  [43, 51]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [43, 53],
  [43, 55],
  [45, 51],
  [45, 53],
  [45, 55],
  [47, 51],
  [47, 53],
  [47, 55],
  [51, 53],
  [51, 55],
  [53, 55],
  [57, 59],
  [57, 69],
  [57, 79],
  [57, 81],
  [57, 83],
  [59, 67],
  [59, 69],
  [59, 71],
  [59, 73]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [59, 75],
  [59, 79],
  [59, 81],
  [67, 69],
  [67, 79],
  [67, 81],
  [67, 83],
  [69, 71],
  [69, 73],
  [69, 75],
  [69, 79],
  [69, 81],
  [71, 79],
  [71, 81],
  [71, 83],
  [73, 79],
  [73, 81],
  [73, 83],
  [75, 79],
  [75, 81]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [75, 83],
  [79, 81],
  [79, 83],
  [81, 83],
  [113, 115],
  [113, 119],
  [113, 125],
  [113, 131],
  [113, 133],
  [113, 135],
  [113, 139],
  [115, 117],
  [115, 119],
  [115, 125],
  [115, 127],
  [115, 129],
  [115, 131],
  [115, 133],
  [115, 135],
  [115, 139]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [117, 119],
  [117, 125],
  [117, 135],
  [117, 139],
  [119, 125],
  [119, 127],
  [119, 129],
  [119, 131],
  [119, 133],
  [119, 135],
  [119, 139],
  [125, 127],
  [125, 129],
  [125, 131],
  [125, 133],
  [125, 135],
  [125, 139],
  [127, 131],
  [127, 133],
  [127, 135]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [127, 139],
  [129, 131],
  [129, 133],
  [129, 135],
  [129, 139],
  [131, 133],
  [131, 135],
  [131, 139],
  [133, 135],
  [133, 139],
  [135, 139],
  [143, 145],
  [143, 147],
  [143, 149],
  [143, 157],
  [143, 159],
  [143, 165],
  [145, 155],
  [145, 157],
  [145, 159]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [145, 161],
  [145, 163],
  [145, 167],
  [147, 155],
  [147, 157],
  [147, 159],
  [147, 161],
  [147, 163],
  [147, 167],
  [149, 155],
  [149, 157],
  [149, 159],
  [149, 161],
  [149, 163],
  [149, 167],
  [155, 157],
  [155, 159],
  [155, 163],
  [155, 165],
  [155, 167]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [157, 159],
  [157, 161],
  [157, 163],
  [157, 165],
  [157, 167],
  [159, 161],
  [159, 163],
  [159, 165],
  [159, 167],
  [161, 165],
  [163, 165],
  [165, 167],
  [171, 173],
  [171, 175],
  [171, 177],
  [171, 179],
  [171, 183],
  [171, 185],
  [171, 187],
  [171, 189]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [171, 191],
  [171, 193],
  [173, 179],
  [173, 189],
  [173, 191],
  [175, 179],
  [175, 189],
  [175, 191],
  [177, 179],
  [177, 189],
  [177, 191],
  [179, 183],
  [179, 185],
  [179, 187],
  [179, 189],
  [179, 193],
  [183, 189],
  [183, 191],
  [185, 189],
  [185, 191]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [187, 189],
  [187, 191],
  [189, 191],
  [189, 193],
  [191, 193],
  [201, 207],
  [201, 215],
  [201, 217],
  [201, 219],
  [203, 217],
  [205, 207],
  [205, 217],
  [205, 219],
  [207, 209],
  [207, 215],
  [207, 217],
  [207, 221],
  [207, 223],
  [209, 217],
  [209, 219]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [215, 217],
  [215, 219],
  [215, 223],
  [217, 219],
  [217, 221],
  [217, 223],
  [219, 221],
  [219, 223],
  [253, 261],
  [253, 265],
  [253, 277],
  [253, 279],
  [259, 261],
  [259, 265],
  [259, 273],
  [259, 277],
  [259, 279],
  [261, 263],
  [261, 265],
  [261, 269]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [261, 273],
  [261, 275],
  [261, 277],
  [261, 279],
  [263, 265],
  [263, 273],
  [263, 277],
  [263, 279],
  [265, 269],
  [265, 273],
  [265, 275],
  [265, 277],
  [265, 279],
  [269, 277],
  [273, 275],
  [273, 277],
  [273, 279],
  [275, 277],
  [275, 279],
  [277, 279]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [281, 283],
  [281, 289],
  [281, 291],
  [281, 293],
  [281, 295],
  [281, 297],
  [281, 299],
  [281, 303],
  [281, 305],
  [281, 307],
  [283, 291],
  [283, 295],
  [283, 297],
  [283, 303],
  [289, 291],
  [289, 295],
  [289, 297],
  [289, 303],
  [291, 293],
  [291, 295]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [291, 297],
  [291, 299],
  [291, 303],
  [291, 305],
  [291, 307],
  [293, 295],
  [293, 297],
  [293, 303],
  [295, 297],
  [295, 299],
  [295, 303],
  [295, 305],
  [295, 307],
  [297, 299],
  [297, 303],
  [297, 305],
  [297, 307],
  [299, 303],
  [303, 305],
  [303, 307]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [309, 313],
  [309, 315],
  [309, 321],
  [309, 323],
  [309, 325],
  [309, 333],
  [309, 335],
  [311, 315],
  [311, 325],
  [313, 315],
  [313, 321],
  [313, 323],
  [313, 325],
  [313, 327],
  [313, 333],
  [313, 335],
  [315, 321],
  [315, 323],
  [315, 325],
  [315, 327]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [315, 329],
  [315, 333],
  [315, 335],
  [321, 323],
  [321, 325],
  [323, 325],
  [323, 327],
  [323, 333],
  [323, 335],
  [325, 329],
  [325, 333],
  [325, 335],
  [337, 339],
  [337, 343],
  [337, 355],
  [337, 357],
  [337, 359],
  [337, 363],
  [339, 343],
  [339, 351]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [339, 353],
  [339, 355],
  [339, 359],
  [339, 363],
  [341, 359],
  [343, 351],
  [343, 353],
  [343, 357],
  [343, 359],
  [343, 363],
  [345, 357],
  [345, 359],
  [351, 355],
  [351, 357],
  [351, 359],
  [351, 363],
  [353, 357],
  [353, 359],
  [353, 363],
  [355, 357]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [355, 359],
  [355, 363],
  [357, 359],
  [357, 363],
  [359, 363],
  [369, 375],
  [369, 379],
  [369, 381],
  [369, 383],
  [369, 385],
  [369, 387],
  [371, 379],
  [371, 381],
  [371, 383],
  [371, 385],
  [373, 375],
  [373, 379],
  [373, 381],
  [373, 383],
  [373, 385]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [373, 387],
  [375, 377],
  [375, 379],
  [375, 381],
  [375, 383],
  [375, 385],
  [375, 387],
  [375, 389],
  [377, 387],
  [379, 385],
  [379, 387],
  [381, 385],
  [381, 387],
  [383, 385],
  [383, 387],
  [385, 387],
  [385, 389],
  [387, 389],
  [200, 204, 208, 214, 216, 220, 222],
  [260, 264, 272, 276, 278]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [36, 40, 42, 44, 46, 52, 54, 370, 374, 386],
  [28, 38, 42, 44, 46, 58, 68, 78, 80, 82],
  [288, 292, 294, 296, 298, 302, 304, 306, 374, 384],
  [280, 290, 294, 296, 302],
  [36, 40, 44, 46, 52, 54, 370, 374, 378, 386],
  [78, 112, 114, 116, 124, 126, 128, 130, 132, 138],
  [342, 358, 362, 368, 372, 378, 380, 382, 384, 388],
  [288, 290, 292, 296, 298, 302, 304, 306, 378, 384],
  [170, 172, 176, 182, 184, 186, 188, 192, 342, 358],
  [78, 80, 336, 338, 340, 350, 352, 354, 356, 362],
  [170, 178, 188, 288, 292, 294, 296, 298, 302, 304],
  [288, 302, 304, 336, 338, 350, 352, 354, 356, 362],
  [56, 66, 70, 72, 74, 78, 264, 272, 276, 278],
  [288, 292, 302, 304, 306, 374, 378, 380, 382, 384],
  [42, 44, 46, 52, 56, 58, 66, 68, 78, 82, 336, 338, 342, 344, 358, 362],
  [170, 182, 188, 288, 290, 292, 296, 298, 302, 304],
  [260, 272, 276, 336, 342, 350, 352, 354, 358, 362],
  [288, 296, 298, 302, 304, 336, 338, 350, 356, 362],
  [252, 258, 262, 274, 280, 282, 290, 302, 368, 370, 374, 386],
  [174, 178, 182, 184, 186, 190, 260, 264, 272, 276]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [56, 66, 68, 70, 72, 74, 78, 80, 272, 278],
  [56, 66, 70, 72, 74, 78, 80, 264, 272, 278],
  [112, 118, 126, 128, 130, 134, 260, 264, 272, 278],
  [36, 52, 336, 338, 342, 350, 352, 354, 358, 362],
  [36, 40, 52, 54, 370, 374, 378, 380, 382, 386],
  [36, 42, 44, 46, 112, 114, 118, 124, 134, 138],
  [112, 118, 124, 126, 128, 130, 134, 138, 260, 272],
  [288, 290, 292, 302, 304, 306, 378, 380, 382, 384],
  [28, 38, 42, 44, 46, 50, 58, 68, 80, 82],
  [288, 292, 304, 306, 374, 378, 380, 382, 384, 386],
  [170, 178, 188, 190, 288, 292, 294, 296, 298, 304],
  [144, 146, 148, 154, 156, 158, 164, 280, 288, 292, 294, 296, 298, 304],
  [112, 114, 124, 130, 132, 138, 288, 294, 296, 302],
  [112, 114, 124, 126, 132, 138, 288, 296, 298, 302],
  [260, 272, 276, 278, 336, 342, 350, 352, 354, 358],
  [114, 124, 132, 134, 138, 280, 288, 294, 296, 298],
  [288, 292, 294, 296, 298, 304, 306, 374, 384, 386],
  [28, 36, 42, 44, 114, 118, 124, 130, 134, 138],
  [28, 36, 42, 44, 52, 338, 342, 354, 358, 362],
  [258, 260, 264, 276, 278, 282, 288, 292, 304, 306]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [36, 40, 42, 44, 46, 54, 112, 114, 118, 134, 370, 374, 386, 388],
  [40, 42, 44, 46, 52, 54, 56, 58, 66, 78, 370, 372, 374, 386],
  [144, 146, 148, 154, 156, 164, 166, 280, 288, 292, 294, 296, 304, 306],
  [308, 310, 312, 320, 322, 324, 326, 328, 332, 334],
  [56, 66, 68, 70, 72, 74, 80, 82, 272, 274, 308, 314, 320, 322, 324, 326, 332, 334],
  [172, 174, 176, 182, 184, 186, 192, 280, 288, 294, 296, 298, 304, 306, 338, 356, 358],
  [4, 8, 12, 16, 18, 20, 24, 26],
  [280, 288, 290, 294, 296, 308, 312, 314, 322, 324],
  [28, 36, 42, 44, 46, 54, 114, 118, 124, 134, 172, 176, 182, 184, 186, 188],
  [28, 38, 42, 44, 50, 58, 68, 74, 80, 82],
  [142, 144, 148, 160, 164, 252, 260, 264, 272, 276, 368, 372, 376, 384, 388],
  [142, 158, 160, 162, 164, 166, 288, 290, 294, 296, 312, 314, 322, 324],
  [252, 260, 262, 272, 276, 308, 310, 312, 328, 332, 368, 372, 374, 384, 388],
  [28, 38, 42, 44, 46, 52, 58, 68, 78, 82, 112, 116, 126, 128, 130, 132],
  [4, 6, 8, 12, 16, 18, 24, 26, 282, 288, 292, 294, 296, 298, 304, 306],
  [10, 20, 22, 144, 146, 148, 156, 158, 164, 166, 280, 288, 292, 296, 298, 304, 306],
  [56, 66, 68, 70, 72, 74, 82, 272, 274, 276, 308, 314, 320, 322, 324, 326, 334, 336, 342, 344, 350, 352, 354, 362],
  [36, 40, 112, 114, 118, 126, 128, 130, 134, 138, 170, 174, 178, 182, 184, 186, 190, 192],
  [114, 124, 130, 132, 134, 172, 174, 176, 182, 184, 280, 288, 294, 296, 306],
  [56, 68, 70, 74, 80, 146, 148, 154, 158, 164, 200, 206, 216, 218, 222, 262, 268, 272, 274, 278]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [214, 216, 218, 280, 288, 290, 292, 294, 304, 306, 308, 312, 314, 320, 322, 332, 334],
  [200, 202, 204, 208, 214, 220, 222, 282, 288, 292, 296, 298, 304, 306],
  [142, 154, 160, 162, 166, 288, 290, 296, 298, 304, 312, 314, 324, 326, 332],
  [288, 290, 292, 304, 306, 312, 314, 320, 332, 334, 378, 380, 382, 384, 386],
  [142, 154, 156, 158, 160, 162, 166, 288, 290, 304, 312, 314, 332],
  [305],
  [299],
  [293],
  [29, 386, 378, 374, 370],
  [289],
  [374, 52, 36, 40, 54, 296, 302, 294, 306],
  [375, 306, 302, 290, 296],
  [39, 374, 306, 296, 302, 294],
  [47, 374, 306, 296, 302, 294],
  [57, 44, 28, 42, 50, 38, 46],
  [171, 260, 276, 264, 272],
  [182, 184, 260, 264, 272, 276, 290, 296, 302],
  [183, 294, 302, 296],
  [80, 68, 278, 56, 272, 28, 44, 42, 50, 38, 46, 264, 58],
  [81, 278, 276, 264, 272]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [71, 28, 42, 44, 38, 46],
  [115, 260, 272],
  [362, 354, 338, 302, 28, 36, 52, 42, 44, 358],
  [355, 302, 296],
  [69, 264, 278, 272],
  [29, 342, 354, 338, 350, 352, 336, 358, 362],
  [279, 350, 336, 362, 354, 352, 342, 358],
  [59, 278, 272],
  [265, 350, 336, 362, 354, 352, 342, 358],
  [52, 342, 338, 336, 344, 358, 362, 272, 354, 350, 352],
  [125, 192, 36, 40, 190, 186, 170, 174, 178, 182, 184],
  [130, 112, 124, 126, 128, 78, 260, 264, 118, 272, 278],
  [112, 128, 126, 296, 302, 124, 78, 260, 264, 118, 272, 278],
  [113, 28, 36, 42, 44],
  [124, 118, 302, 78, 260, 264, 296, 272, 278, 28, 36, 42, 44, 130, 138],
  [118, 138, 264, 130, 272, 278, 302, 78, 296, 28, 36, 42, 44, 260],
  [138, 130, 78, 264, 272, 278, 302, 296, 28, 36, 42, 44, 260],
  [130, 260, 272, 278, 78, 264, 302, 296, 28, 36, 42, 44],
  [350, 338, 302, 296, 272, 336, 362],
  [131, 302, 296]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [385, 252, 282, 280, 258, 290, 302, 262, 274],
  [277, 280, 282, 290, 302, 296, 306],
  [295, 272, 278, 264],
  [307],
  [273, 282],
  [51, 374, 296, 302, 294],
  [55, 80, 272, 264, 278],
  [43, 374, 294, 296, 302],
  [45, 374, 294, 296, 302],
  [290, 264, 278, 302, 296, 294],
  [139, 52, 68, 28, 58, 46, 38, 44, 82, 42, 78],
  [125, 260, 264, 272, 278],
  [359, 272, 296, 302],
  [185, 294, 296, 302],
  [170, 188, 296, 302, 294],
  [132, 362, 302, 296, 294, 44, 358, 36, 28, 42, 134, 114, 124, 188],
  [279, 171],
  [135, 296, 302],
  [264, 272, 290, 296, 302, 294],
  [363, 276, 278, 272, 260]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [68, 80, 278, 272, 38, 28, 46, 50, 42, 44],
  [69, 374, 372, 370, 42, 46, 44, 386, 40, 52, 54],
  [265, 290, 282, 280, 302, 296],
  [295],
  [189, 260, 272, 264, 276],
  [37, 66, 372, 370, 42, 46, 44, 56, 374, 78, 58, 386],
  [135, 52, 78, 28, 58, 82, 46, 44, 38, 42, 112, 68],
  [51, 386, 374, 378, 382, 370, 380],
  [39, 386, 374, 378, 382, 370, 380],
  [79, 42, 38, 44, 28, 50],
  [125, 82, 78, 28, 68, 58, 46, 44, 38, 42, 112, 52],
  [358, 338, 280, 184, 192, 172, 174, 296, 176, 186, 182, 170, 188],
  [187, 296],
  [191, 358, 280, 296],
  [358, 170, 296, 280, 188],
  [43, 370, 374, 378, 380, 382, 386],
  [45, 370, 374, 378, 380, 382, 386],
  [386, 44, 79, 374, 296],
  [321, 280, 296, 290],
  [7]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [283],
  [147, 314, 312, 332, 290],
  [149, 156, 312, 314, 160, 290, 332],
  [166, 164, 156, 154, 280, 296, 312, 314, 160, 290, 162, 142, 332],
  [164, 162, 154, 156, 296, 312, 314, 160, 290, 280, 142, 332],
  [162, 142, 156, 154, 314, 160, 290, 312, 332, 296, 280],
  [163, 280, 296],
  [314, 332, 154, 156, 164, 158, 148, 296, 312, 290, 160, 280],
  [333, 280, 296, 290],
  [160, 158, 156, 154, 164, 296, 312, 290, 314, 280],
  [158, 164, 156, 154, 280, 296, 312, 290, 314],
  [159, 154, 156, 290, 312, 314, 296, 280],
  [154, 156, 290, 312, 314, 296, 280],
  [23, 296],
  [11, 296],
  [21, 296],
  [145, 314, 312, 290, 296, 280],
  [275],
  [79, 324, 320, 308, 322, 314, 326, 332, 334],
  [359, 80, 78]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [171, 338, 280, 358, 356, 296],
  [357, 384, 372, 388, 378, 380, 382, 368],
  [339, 384, 372, 388, 378, 380, 382, 368],
  [373, 296],
  [374, 184, 338, 358, 192, 172, 174, 296, 176, 182, 384],
  [189, 338, 358, 296, 384],
  [188, 170, 296, 358],
  [281, 278, 264],
  [375, 339],
  [339, 384, 296],
  [384, 358, 296],
  [36, 188, 302, 362, 358, 114, 296, 338],
  [37, 278, 370, 372, 374, 386],
  [281, 338, 358],
  [338, 356, 358, 296],
  [80, 36, 374, 378, 386, 370, 380, 382, 278, 264],
  [47, 374, 382, 378, 386, 370, 380],
  [115, 52, 82, 78, 58, 46, 28, 42, 38, 44, 68],
  [52, 82, 78, 58, 46, 28, 42, 38, 44, 68, 36],
  [114, 134, 124, 112, 374, 386, 44, 370, 42, 46, 54, 78, 36, 40, 388]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [261, 81],
  [124, 114, 78, 112, 374, 386, 44, 370, 42, 46, 54, 36, 40, 388],
  [81, 36, 386, 44, 370, 42, 46, 374, 388, 38, 28],
  [279, 358, 296],
  [339, 276, 260],
  [358, 296],
  [313, 79],
  [157, 314, 312, 324, 322, 296],
  [167, 312, 296],
  [314, 156, 296, 312],
  [315],
  [373],
  [369, 302, 290],
  [386, 252, 384, 290, 280, 302, 374, 262, 258],
  [387, 302, 290],
  [259],
  [263],
  [302, 290, 252, 188, 170],
  [312, 368, 260, 276, 264, 376, 384, 388, 290],
  [313, 359, 276]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [375, 290, 276, 264, 260],
  [384, 290, 276, 264, 260],
  [290, 276, 264, 260],
  [291],
  [296, 302],
  [252, 302],
  [253],
  [335],
  [375, 312],
  [324, 308, 312],
  [309],
  [207],
  [219],
  [135, 78, 278, 264, 260],
  [312, 216, 214],
  [133, 78, 278, 264, 260],
  [313],
  [264, 124, 278, 78],
  [386, 278, 81],
  [278, 78]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [78],
  [279],
  [214],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 320 then (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD []))) else (if i < 240 then (if i < 200 then (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD []) else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD [])) else (if i < 280 then (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []) else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD [])))) else (if i < 480 then (if i < 400 then (if i < 360 then (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []) else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD [])) else (if i < 440 then (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD []) else (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []))) else (if i < 560 then (if i < 520 then (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD []) else (if i < 540 then rowsAtPart26[i-520]?.getD [] else rowsAtPart27[i-540]?.getD [])) else (if i < 600 then (if i < 580 then rowsAtPart28[i-560]?.getD [] else rowsAtPart29[i-580]?.getD []) else (if i < 620 then rowsAtPart30[i-600]?.getD [] else (if i < 640 then rowsAtPart31[i-620]?.getD [] else rowsAtPart32[i-640]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 3),
  (1, 0, 2, 5),
  (1, 0, 2, 10),
  (1, 0, 2, 11),
  (1, 0, 3, 4),
  (1, 0, 3, 6),
  (1, 0, 3, 8),
  (1, 0, 3, 9),
  (1, 0, 3, 10),
  (1, 0, 3, 12),
  (1, 0, 3, 13),
  (1, 0, 4, 5),
  (1, 0, 4, 10),
  (1, 0, 4, 11),
  (1, 0, 5, 6),
  (1, 0, 5, 8),
  (1, 0, 5, 9),
  (1, 0, 5, 10),
  (1, 0, 5, 12),
  (1, 0, 5, 13)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 6, 10),
  (1, 0, 6, 11),
  (1, 0, 8, 10),
  (1, 0, 8, 11),
  (1, 0, 9, 10),
  (1, 0, 9, 11),
  (1, 0, 10, 11),
  (1, 0, 10, 12),
  (1, 0, 10, 13),
  (1, 0, 11, 12),
  (1, 0, 11, 13),
  (1, 1, 0, 4),
  (1, 1, 0, 6),
  (1, 1, 0, 7),
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 0, 12),
  (1, 1, 0, 13),
  (1, 1, 4, 5),
  (1, 1, 4, 6)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 4, 9),
  (1, 1, 4, 11),
  (1, 1, 4, 12),
  (1, 1, 4, 13),
  (1, 1, 5, 6),
  (1, 1, 5, 7),
  (1, 1, 5, 8),
  (1, 1, 5, 9),
  (1, 1, 5, 12),
  (1, 1, 5, 13),
  (1, 1, 6, 7),
  (1, 1, 6, 8),
  (1, 1, 6, 9),
  (1, 1, 6, 11),
  (1, 1, 6, 12),
  (1, 1, 7, 8),
  (1, 1, 7, 9),
  (1, 1, 7, 11)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 7, 12),
  (1, 1, 7, 13),
  (1, 1, 8, 11),
  (1, 1, 8, 12),
  (1, 1, 8, 13),
  (1, 1, 9, 11),
  (1, 1, 9, 12),
  (1, 1, 9, 13),
  (1, 1, 11, 12),
  (1, 1, 11, 13),
  (1, 1, 12, 13),
  (1, 2, 0, 1),
  (1, 2, 0, 6),
  (1, 2, 0, 11),
  (1, 2, 0, 12),
  (1, 2, 0, 13),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 8)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 1, 9),
  (1, 2, 1, 11),
  (1, 2, 1, 12),
  (1, 2, 5, 6),
  (1, 2, 5, 11),
  (1, 2, 5, 12),
  (1, 2, 5, 13),
  (1, 2, 6, 7),
  (1, 2, 6, 8),
  (1, 2, 6, 9),
  (1, 2, 6, 11),
  (1, 2, 6, 12),
  (1, 2, 7, 11),
  (1, 2, 7, 12),
  (1, 2, 7, 13),
  (1, 2, 8, 11),
  (1, 2, 8, 12),
  (1, 2, 8, 13),
  (1, 2, 9, 11),
  (1, 2, 9, 12)
]

def keysAtPart5 : Array (Key) := #[
  (1, 2, 9, 13),
  (1, 2, 11, 12),
  (1, 2, 11, 13),
  (1, 2, 12, 13),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 6),
  (1, 4, 0, 9),
  (1, 4, 0, 10),
  (1, 4, 0, 11),
  (1, 4, 0, 13),
  (1, 4, 1, 2),
  (1, 4, 1, 3),
  (1, 4, 1, 6),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 9),
  (1, 4, 1, 10),
  (1, 4, 1, 11),
  (1, 4, 1, 13)
]

def keysAtPart6 : Array (Key) := #[
  (1, 4, 2, 3),
  (1, 4, 2, 6),
  (1, 4, 2, 11),
  (1, 4, 2, 13),
  (1, 4, 3, 6),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 9),
  (1, 4, 3, 10),
  (1, 4, 3, 11),
  (1, 4, 3, 13),
  (1, 4, 6, 7),
  (1, 4, 6, 8),
  (1, 4, 6, 9),
  (1, 4, 6, 10),
  (1, 4, 6, 11),
  (1, 4, 6, 13),
  (1, 4, 7, 9),
  (1, 4, 7, 10),
  (1, 4, 7, 11)
]

def keysAtPart7 : Array (Key) := #[
  (1, 4, 7, 13),
  (1, 4, 8, 9),
  (1, 4, 8, 10),
  (1, 4, 8, 11),
  (1, 4, 8, 13),
  (1, 4, 9, 10),
  (1, 4, 9, 11),
  (1, 4, 9, 13),
  (1, 4, 10, 11),
  (1, 4, 10, 13),
  (1, 4, 11, 13),
  (1, 5, 1, 2),
  (1, 5, 1, 3),
  (1, 5, 1, 4),
  (1, 5, 1, 8),
  (1, 5, 1, 9),
  (1, 5, 1, 12),
  (1, 5, 2, 7),
  (1, 5, 2, 8),
  (1, 5, 2, 9)
]

def keysAtPart8 : Array (Key) := #[
  (1, 5, 2, 10),
  (1, 5, 2, 11),
  (1, 5, 2, 13),
  (1, 5, 3, 7),
  (1, 5, 3, 8),
  (1, 5, 3, 9),
  (1, 5, 3, 10),
  (1, 5, 3, 11),
  (1, 5, 3, 13),
  (1, 5, 4, 7),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 4, 11),
  (1, 5, 4, 13),
  (1, 5, 7, 8),
  (1, 5, 7, 9),
  (1, 5, 7, 11),
  (1, 5, 7, 12),
  (1, 5, 7, 13)
]

def keysAtPart9 : Array (Key) := #[
  (1, 5, 8, 9),
  (1, 5, 8, 10),
  (1, 5, 8, 11),
  (1, 5, 8, 12),
  (1, 5, 8, 13),
  (1, 5, 9, 10),
  (1, 5, 9, 11),
  (1, 5, 9, 12),
  (1, 5, 9, 13),
  (1, 5, 10, 12),
  (1, 5, 11, 12),
  (1, 5, 12, 13),
  (1, 6, 1, 2),
  (1, 6, 1, 3),
  (1, 6, 1, 4),
  (1, 6, 1, 5),
  (1, 6, 1, 7),
  (1, 6, 1, 8),
  (1, 6, 1, 9),
  (1, 6, 1, 10)
]

def keysAtPart10 : Array (Key) := #[
  (1, 6, 1, 11),
  (1, 6, 1, 12),
  (1, 6, 2, 5),
  (1, 6, 2, 10),
  (1, 6, 2, 11),
  (1, 6, 3, 5),
  (1, 6, 3, 10),
  (1, 6, 3, 11),
  (1, 6, 4, 5),
  (1, 6, 4, 10),
  (1, 6, 4, 11),
  (1, 6, 5, 7),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 12),
  (1, 6, 7, 10),
  (1, 6, 7, 11),
  (1, 6, 8, 10),
  (1, 6, 8, 11)
]

def keysAtPart11 : Array (Key) := #[
  (1, 6, 9, 10),
  (1, 6, 9, 11),
  (1, 6, 10, 11),
  (1, 6, 10, 12),
  (1, 6, 11, 12),
  (1, 7, 2, 5),
  (1, 7, 2, 9),
  (1, 7, 2, 10),
  (1, 7, 2, 11),
  (1, 7, 3, 10),
  (1, 7, 4, 5),
  (1, 7, 4, 10),
  (1, 7, 4, 11),
  (1, 7, 5, 6),
  (1, 7, 5, 9),
  (1, 7, 5, 10),
  (1, 7, 5, 12),
  (1, 7, 5, 13),
  (1, 7, 6, 10),
  (1, 7, 6, 11)
]

def keysAtPart12 : Array (Key) := #[
  (1, 7, 9, 10),
  (1, 7, 9, 11),
  (1, 7, 9, 13),
  (1, 7, 10, 11),
  (1, 7, 10, 12),
  (1, 7, 10, 13),
  (1, 7, 11, 12),
  (1, 7, 11, 13),
  (1, 9, 0, 4),
  (1, 9, 0, 6),
  (1, 9, 0, 12),
  (1, 9, 0, 13),
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 10),
  (1, 9, 3, 12),
  (1, 9, 3, 13),
  (1, 9, 4, 5),
  (1, 9, 4, 6),
  (1, 9, 4, 8)
]

def keysAtPart13 : Array (Key) := #[
  (1, 9, 4, 10),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 4, 13),
  (1, 9, 5, 6),
  (1, 9, 5, 10),
  (1, 9, 5, 12),
  (1, 9, 5, 13),
  (1, 9, 6, 8),
  (1, 9, 6, 10),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 9, 8, 12),
  (1, 9, 10, 11),
  (1, 9, 10, 12),
  (1, 9, 10, 13),
  (1, 9, 11, 12),
  (1, 9, 11, 13),
  (1, 9, 12, 13)
]

def keysAtPart14 : Array (Key) := #[
  (1, 10, 0, 1),
  (1, 10, 0, 4),
  (1, 10, 0, 5),
  (1, 10, 0, 6),
  (1, 10, 0, 7),
  (1, 10, 0, 8),
  (1, 10, 0, 9),
  (1, 10, 0, 11),
  (1, 10, 0, 12),
  (1, 10, 0, 13),
  (1, 10, 1, 5),
  (1, 10, 1, 7),
  (1, 10, 1, 8),
  (1, 10, 1, 11),
  (1, 10, 4, 5),
  (1, 10, 4, 7),
  (1, 10, 4, 8),
  (1, 10, 4, 11),
  (1, 10, 5, 6),
  (1, 10, 5, 7)
]

def keysAtPart15 : Array (Key) := #[
  (1, 10, 5, 8),
  (1, 10, 5, 9),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 6, 7),
  (1, 10, 6, 8),
  (1, 10, 6, 11),
  (1, 10, 7, 8),
  (1, 10, 7, 9),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 8, 9),
  (1, 10, 8, 11),
  (1, 10, 8, 12),
  (1, 10, 8, 13),
  (1, 10, 9, 11),
  (1, 10, 11, 12),
  (1, 10, 11, 13)
]

def keysAtPart16 : Array (Key) := #[
  (1, 11, 0, 2),
  (1, 11, 0, 3),
  (1, 11, 0, 6),
  (1, 11, 0, 7),
  (1, 11, 0, 8),
  (1, 11, 0, 12),
  (1, 11, 0, 13),
  (1, 11, 1, 3),
  (1, 11, 1, 8),
  (1, 11, 2, 3),
  (1, 11, 2, 6),
  (1, 11, 2, 7),
  (1, 11, 2, 8),
  (1, 11, 2, 9),
  (1, 11, 2, 12),
  (1, 11, 2, 13),
  (1, 11, 3, 6),
  (1, 11, 3, 7),
  (1, 11, 3, 8),
  (1, 11, 3, 9)
]

def keysAtPart17 : Array (Key) := #[
  (1, 11, 3, 10),
  (1, 11, 3, 12),
  (1, 11, 3, 13),
  (1, 11, 6, 7),
  (1, 11, 6, 8),
  (1, 11, 7, 8),
  (1, 11, 7, 9),
  (1, 11, 7, 12),
  (1, 11, 7, 13),
  (1, 11, 8, 10),
  (1, 11, 8, 12),
  (1, 11, 8, 13),
  (1, 12, 0, 1),
  (1, 12, 0, 3),
  (1, 12, 0, 9),
  (1, 12, 0, 10),
  (1, 12, 0, 11),
  (1, 12, 0, 13),
  (1, 12, 1, 3),
  (1, 12, 1, 7)
]

def keysAtPart18 : Array (Key) := #[
  (1, 12, 1, 8),
  (1, 12, 1, 9),
  (1, 12, 1, 11),
  (1, 12, 1, 13),
  (1, 12, 2, 11),
  (1, 12, 3, 7),
  (1, 12, 3, 8),
  (1, 12, 3, 10),
  (1, 12, 3, 11),
  (1, 12, 3, 13),
  (1, 12, 4, 10),
  (1, 12, 4, 11),
  (1, 12, 7, 9),
  (1, 12, 7, 10),
  (1, 12, 7, 11),
  (1, 12, 7, 13),
  (1, 12, 8, 10),
  (1, 12, 8, 11),
  (1, 12, 8, 13),
  (1, 12, 9, 10)
]

def keysAtPart19 : Array (Key) := #[
  (1, 12, 9, 11),
  (1, 12, 9, 13),
  (1, 12, 10, 11),
  (1, 12, 10, 13),
  (1, 12, 11, 13),
  (1, 13, 2, 5),
  (1, 13, 2, 7),
  (1, 13, 2, 8),
  (1, 13, 2, 9),
  (1, 13, 2, 10),
  (1, 13, 2, 11),
  (1, 13, 3, 7),
  (1, 13, 3, 8),
  (1, 13, 3, 9),
  (1, 13, 3, 10),
  (1, 13, 4, 5),
  (1, 13, 4, 7),
  (1, 13, 4, 8),
  (1, 13, 4, 9),
  (1, 13, 4, 10)
]

def keysAtPart20 : Array (Key) := #[
  (1, 13, 4, 11),
  (1, 13, 5, 6),
  (1, 13, 5, 7),
  (1, 13, 5, 8),
  (1, 13, 5, 9),
  (1, 13, 5, 10),
  (1, 13, 5, 11),
  (1, 13, 5, 12),
  (1, 13, 6, 11),
  (1, 13, 7, 10),
  (1, 13, 7, 11),
  (1, 13, 8, 10),
  (1, 13, 8, 11),
  (1, 13, 9, 10),
  (1, 13, 9, 11),
  (1, 13, 10, 11),
  (1, 13, 10, 12),
  (1, 13, 11, 12),
  (2, 2217, 0, 0),
  (2, 2985, 0, 0)
]

def keysAtPart21 : Array (Key) := #[
  (2, 2091, 0, 0),
  (2, 14426, 0, 0),
  (2, 15324, 0, 0),
  (2, 2477, 0, 0),
  (2, 2219, 0, 0),
  (2, 2072, 0, 0),
  (2, 10344, 0, 0),
  (2, 15228, 0, 0),
  (2, 2152, 0, 0),
  (2, 6168, 0, 0),
  (2, 7132, 0, 0),
  (2, 6172, 0, 0),
  (2, 3001, 0, 0),
  (2, 14428, 0, 0),
  (2, 10363, 0, 0),
  (2, 7036, 0, 0),
  (2, 11241, 0, 0),
  (2, 6940, 0, 0),
  (2, 2095, 0, 0),
  (2, 11177, 0, 0)
]

def keysAtPart22 : Array (Key) := #[
  (2, 7161, 0, 0),
  (2, 7097, 0, 0),
  (2, 7081, 0, 0),
  (2, 11243, 0, 0),
  (2, 2987, 0, 0),
  (2, 14443, 0, 0),
  (2, 15337, 0, 0),
  (2, 14460, 0, 0),
  (2, 12378, 0, 0),
  (2, 12380, 0, 0),
  (2, 5084, 0, 0),
  (2, 5085, 0, 0),
  (2, 2460, 0, 0),
  (2, 2844, 0, 0),
  (2, 3049, 0, 0),
  (2, 925, 0, 0),
  (2, 13276, 0, 0),
  (2, 14954, 0, 0),
  (2, 10858, 0, 0),
  (2, 12382, 0, 0)
]

def keysAtPart23 : Array (Key) := #[
  (2, 6187, 0, 0),
  (2, 2107, 0, 0),
  (2, 12765, 0, 0),
  (2, 2056, 0, 0),
  (2, 13305, 0, 0),
  (2, 13213, 0, 0),
  (2, 2089, 0, 0),
  (2, 445, 0, 0),
  (2, 6250, 0, 0),
  (2, 12890, 0, 0),
  (2, 11176, 0, 0),
  (2, 444, 0, 0),
  (2, 11208, 0, 0),
  (2, 10330, 0, 0),
  (2, 13278, 0, 0),
  (2, 13149, 0, 0),
  (2, 9209, 0, 0),
  (2, 15275, 0, 0),
  (2, 8605, 0, 0),
  (2, 4825, 0, 0)
]

def keysAtPart24 : Array (Key) := #[
  (2, 12541, 0, 0),
  (2, 13150, 0, 0),
  (2, 4924, 0, 0),
  (2, 12412, 0, 0),
  (2, 4156, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 240 then (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0))))) else (if i < 360 then (if i < 300 then (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0))) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0)))) else (if i < 420 then (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0))) else (if i < 460 then (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else keysAtPart22[i-440]?.getD (3,0,0,0)) else (if i < 480 then keysAtPart23[i-460]?.getD (3,0,0,0) else keysAtPart24[i-480]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(288, 281), (303, 291), (311, 295), (315, 297), (318, 303), (423, 0)],
  [(286, 281), (301, 291), (309, 295), (313, 297), (317, 303), (423, 0)],
  [(283, 281), (298, 291), (305, 295), (306, 297), (307, 303), (423, 0)],
  [(31, 37), (32, 41), (33, 43), (34, 45), (35, 47), (36, 53), (37, 55), (420, 0)],
  [(281, 281), (294, 291), (295, 295), (296, 297), (297, 303), (423, 0)],
  [(485, 305), (486, 299), (487, 293), (489, 289), (422, 384), (394, 371), (409, 379), (411, 381), (413, 383), (415, 387), (444, 0)],
  [(485, 305), (486, 299), (487, 293), (489, 289), (402, 379), (405, 385), (427, 0)],
  [(38, 37), (46, 41), (50, 53), (51, 55), (490, 0)],
  [(42, 37), (54, 41), (66, 53), (67, 55), (490, 0)],
  [(71, 59), (72, 69), (73, 79), (74, 81), (75, 83), (421, 0)],
  [(193, 175), (195, 179), (196, 183), (197, 185), (198, 187), (200, 191), (439, 0)],
  [(485, 305), (486, 299), (487, 293), (489, 289), (495, 171), (435, 188), (206, 175), (214, 179), (220, 187), (222, 191), (439, 0)],
  [(485, 305), (486, 299), (487, 293), (489, 289), (196, 171), (211, 179), (216, 189), (430, 0)],
  [(448, 82), (86, 67), (94, 71), (97, 73), (100, 75), (102, 79), (440, 0)],
  [(74, 57), (85, 67), (93, 71), (96, 73), (99, 75), (101, 79), (432, 0)],
  [(78, 59), (87, 69), (92, 79), (93, 81), (94, 83), (421, 0)],
  [(104, 113), (112, 119), (113, 125), (114, 127), (115, 129), (116, 131), (118, 135), (119, 139), (446, 0)],
  [(485, 305), (489, 289), (458, 342), (353, 337), (365, 351), (366, 353), (367, 357), (431, 0)],
  [(485, 305), (486, 299), (489, 289), (354, 337), (361, 339), (372, 351), (379, 357), (381, 363), (437, 0)],
  [(72, 57), (83, 67), (87, 71), (88, 73), (89, 75), (90, 79), (91, 81), (441, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(31, 37), (36, 53), (443, 0)],
  [(263, 261), (276, 273), (279, 277), (436, 0)],
  [(71, 57), (76, 67), (77, 69), (78, 71), (79, 73), (80, 75), (81, 79), (82, 81), (440, 0)],
  [(258, 261), (269, 273), (271, 277), (436, 0)],
  [(443, 36), (505, 29), (506, 279), (508, 265), (38, 39), (40, 43), (41, 45), (42, 47), (43, 51), (507, 59), (504, 69), (494, 57), (498, 80), (85, 67), (101, 79), (103, 83), (434, 0)],
  [(106, 113), (113, 115), (124, 119), (131, 127), (132, 129), (133, 131), (135, 135), (136, 139), (477, 0)],
  [(501, 115), (442, 134), (122, 117), (148, 133), (150, 139), (425, 0)],
  [(486, 299), (489, 289), (501, 115), (511, 130), (145, 133), (147, 139), (453, 0)],
  [(104, 115), (105, 119), (106, 125), (107, 131), (109, 135), (110, 139), (457, 0)],
  [(486, 299), (489, 289), (501, 115), (513, 113), (457, 134), (139, 127), (148, 133), (453, 0)],
  [(513, 113), (514, 124), (131, 127), (132, 129), (135, 135), (442, 0)],
  [(486, 299), (489, 289), (513, 113), (501, 115), (515, 118), (124, 125), (125, 127), (128, 133), (453, 0)],
  [(513, 113), (516, 138), (130, 119), (136, 125), (140, 127), (144, 129), (511, 0)],
  [(485, 305), (486, 299), (489, 289), (503, 355), (437, 356), (367, 343), (370, 345), (376, 353), (382, 359), (505, 29), (506, 279), (508, 265), (509, 52), (507, 59), (504, 69), (44, 37), (50, 39), (60, 43), (63, 45), (66, 47), (68, 51), (513, 113), (494, 57), (498, 80), (101, 79), (499, 276), (262, 261), (517, 130), (127, 119), (133, 125), (137, 127), (141, 129), (512, 0)],
  [(486, 299), (489, 289), (107, 113), (116, 115), (133, 125), (137, 127), (145, 133), (147, 139), (453, 0)],
  [(389, 369), (394, 371), (405, 375), (415, 387), (438, 0)],
  [(485, 305), (486, 299), (487, 293), (489, 289), (250, 253), (255, 259), (266, 263), (277, 275), (491, 375), (520, 385), (427, 378), (386, 369), (391, 371), (410, 387), (438, 0)],
  [(485, 305), (486, 299), (487, 293), (489, 289), (284, 281), (291, 283), (299, 291), (308, 297), (310, 303), (312, 307), (491, 375), (521, 277), (419, 260), (248, 253), (252, 259), (257, 263), (261, 275), (520, 385), (427, 378), (386, 369), (391, 371), (410, 387), (438, 0)],
  [(289, 281), (304, 291), (312, 295), (316, 297), (319, 303), (423, 0)],
  [(485, 305), (487, 293), (489, 289), (523, 307), (254, 259), (260, 261), (269, 265), (275, 277), (276, 279), (459, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(523, 307), (43, 37), (55, 41), (68, 53), (69, 55), (490, 0)],
  [(37, 29), (51, 39), (61, 43), (64, 45), (67, 47), (69, 51), (504, 69), (507, 59), (494, 57), (498, 0)],
  [(523, 307), (40, 37), (52, 41), (60, 53), (61, 55), (490, 0)],
  [(523, 307), (41, 37), (53, 41), (63, 53), (64, 55), (490, 0)],
  [(485, 305), (486, 299), (487, 293), (489, 289), (523, 307), (519, 131), (423, 280), (491, 375), (280, 283), (422, 384), (492, 39), (493, 47), (525, 51), (527, 43), (528, 45), (524, 273), (394, 371), (399, 373), (409, 379), (415, 387), (504, 69), (507, 59), (488, 29), (494, 57), (498, 80), (85, 67), (101, 79), (499, 276), (262, 261), (517, 36), (39, 41), (44, 53), (45, 55), (461, 0)],
  [(110, 113), (123, 117), (140, 127), (144, 129), (147, 131), (149, 133), (473, 0)],
  [(106, 113), (124, 119), (131, 127), (132, 129), (133, 131), (135, 135), (442, 0)],
  [(356, 337), (362, 339), (374, 351), (384, 363), (518, 0)],
  [(485, 305), (486, 299), (487, 293), (489, 289), (197, 171), (212, 179), (218, 189), (430, 0)],
  [(485, 305), (486, 299), (487, 293), (489, 289), (523, 307), (497, 183), (533, 185), (430, 178), (435, 290), (202, 173), (205, 175), (208, 177), (213, 187), (215, 193), (282, 281), (290, 283), (524, 273), (532, 359), (428, 342), (358, 339), (367, 357), (465, 0)],
  [(489, 289), (523, 307), (503, 355), (519, 131), (497, 183), (533, 185), (513, 113), (534, 170), (452, 138), (192, 173), (193, 175), (194, 177), (198, 187), (130, 119), (478, 280), (282, 291), (491, 375), (493, 47), (468, 54), (70, 53), (502, 338), (352, 337), (358, 343), (359, 351), (360, 353), (506, 279), (508, 265), (529, 0)],
  [(263, 261), (272, 265), (276, 273), (279, 277), (495, 0)],
  [(486, 299), (489, 289), (109, 113), (118, 115), (135, 125), (139, 127), (148, 133), (150, 139), (453, 0)],
  [(497, 183), (529, 278), (533, 185), (263, 261), (279, 277), (496, 0)],
  [(357, 337), (369, 343), (375, 351), (378, 353), (381, 355), (384, 359), (454, 0)],
  [(507, 59), (494, 57), (500, 71), (448, 82), (86, 67), (97, 73), (100, 75), (102, 79), (440, 0)],
  [(72, 57), (77, 59), (83, 67), (90, 79), (461, 0)],
  [(485, 305), (486, 299), (487, 293), (489, 289), (523, 307), (249, 253), (253, 259), (264, 263), (270, 275), (491, 375), (520, 385), (427, 378), (386, 369), (391, 371), (410, 387), (438, 0)],
  [(485, 305), (486, 299), (487, 293), (489, 289), (523, 307), (284, 281), (291, 283), (299, 291), (308, 297), (310, 303), (524, 273), (491, 375), (542, 265), (522, 278), (251, 253), (256, 259), (267, 263), (278, 275), (520, 385), (427, 378), (386, 369), (391, 371), (410, 387), (438, 0)],
  [(206, 175), (214, 179), (216, 183), (218, 185), (220, 187), (222, 191), (439, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(39, 41), (44, 53), (45, 55), (461, 0)],
  [(122, 117), (139, 127), (143, 129), (146, 131), (148, 133), (473, 0)],
  [(43, 37), (55, 41), (59, 43), (62, 45), (65, 47), (68, 53), (69, 55), (420, 0)],
  [(38, 37), (46, 41), (47, 43), (48, 45), (49, 47), (50, 53), (51, 55), (420, 0)],
  [(81, 59), (90, 69), (98, 75), (101, 81), (102, 83), (469, 0)],
  [(121, 117), (131, 127), (132, 129), (133, 131), (134, 133), (473, 0)],
  [(485, 305), (486, 299), (489, 289), (523, 307), (543, 295), (428, 342), (465, 356), (367, 0)],
  [(485, 305), (486, 299), (487, 293), (489, 289), (543, 295), (198, 171), (213, 179), (220, 189), (221, 191), (450, 0)],
  [(200, 171), (204, 173), (207, 175), (210, 177), (217, 183), (219, 185), (221, 187), (222, 189), (224, 193), (428, 342), (551, 338), (358, 0)],
  [(485, 305), (486, 299), (487, 293), (489, 289), (543, 295), (552, 187), (553, 191), (450, 178), (202, 173), (205, 175), (208, 177), (211, 183), (212, 185), (215, 193), (428, 342), (551, 338), (358, 0)],
  [(40, 37), (52, 41), (57, 45), (58, 47), (60, 53), (61, 55), (424, 0)],
  [(41, 37), (53, 41), (63, 53), (64, 55), (444, 0)],
  [(485, 305), (486, 299), (487, 293), (489, 289), (523, 307), (543, 295), (81, 59), (90, 69), (98, 75), (101, 81), (102, 83), (456, 384), (394, 371), (409, 379), (411, 381), (413, 383), (488, 29), (547, 51), (548, 39), (555, 43), (469, 0)],
  [(489, 289), (543, 295), (322, 309), (330, 313), (336, 315), (343, 323), (344, 325), (467, 0)],
  [(0, 5), (4, 9), (5, 13), (6, 17), (7, 19), (8, 21), (9, 25), (10, 27), (466, 0)],
  [(543, 295), (280, 281), (290, 291), (292, 297), (293, 303), (423, 0)],
  [(485, 305), (489, 289), (152, 143), (163, 155), (164, 157), (165, 159), (166, 161), (167, 163), (168, 167), (484, 0)],
  [(485, 305), (489, 289), (153, 143), (169, 155), (171, 159), (173, 163), (174, 167), (484, 0)],
  [(485, 305), (487, 293), (489, 289), (523, 307), (543, 295), (561, 147), (562, 149), (484, 158), (462, 144), (159, 0)],
  [(485, 305), (486, 299), (487, 293), (489, 289), (543, 295), (561, 147), (562, 149), (563, 166), (162, 145), (188, 159), (451, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(485, 305), (489, 289), (564, 164), (187, 159), (191, 167), (484, 0)],
  [(485, 305), (486, 299), (487, 293), (489, 289), (543, 295), (161, 145), (167, 147), (173, 149), (177, 155), (182, 157), (186, 159), (190, 165), (451, 0)],
  [(485, 305), (486, 299), (487, 293), (489, 289), (543, 295), (561, 147), (566, 163), (451, 144), (564, 142), (151, 0)],
  [(489, 289), (543, 295), (325, 309), (334, 313), (341, 315), (347, 323), (350, 325), (467, 0)],
  [(568, 333), (562, 149), (567, 0)],
  [(485, 305), (486, 299), (487, 293), (489, 289), (543, 295), (568, 333), (569, 160), (561, 147), (160, 145), (172, 149), (451, 0)],
  [(155, 143), (185, 161), (186, 163), (568, 333), (565, 0)],
  [(566, 163), (568, 333), (571, 159), (570, 164), (156, 143), (189, 161), (565, 0)],
  [(3, 5), (13, 9), (21, 13), (23, 17), (25, 19), (26, 21), (29, 25), (30, 27), (466, 0)],
  [(1, 5), (11, 9), (14, 13), (15, 17), (16, 19), (17, 21), (18, 25), (19, 27), (466, 0)],
  [(485, 305), (486, 299), (487, 293), (489, 289), (523, 307), (543, 295), (559, 7), (560, 283), (2, 5), (12, 9), (20, 13), (22, 17), (24, 19), (27, 25), (28, 27), (474, 0)],
  [(157, 155), (158, 157), (572, 0)],
  [(261, 261), (270, 265), (274, 273), (277, 277), (278, 279), (419, 0)],
  [(560, 283), (577, 275), (73, 57), (84, 67), (90, 69), (92, 71), (95, 73), (98, 75), (101, 81), (102, 83), (524, 273), (464, 0)],
  [(356, 337), (362, 339), (364, 341), (374, 351), (377, 353), (380, 355), (382, 357), (384, 363), (429, 0)],
  [(485, 305), (486, 299), (489, 289), (523, 307), (543, 295), (192, 173), (193, 175), (194, 177), (196, 183), (197, 185), (198, 187), (201, 193), (465, 0)],
  [(367, 343), (382, 359), (383, 363), (426, 0)],
  [(358, 343), (362, 359), (363, 363), (426, 0)],
  [(485, 305), (487, 293), (489, 289), (523, 307), (395, 375), (396, 379), (397, 381), (398, 383), (399, 385), (400, 387), (449, 0)],
  [(485, 305), (486, 299), (487, 293), (489, 289), (523, 307), (543, 295), (552, 187), (583, 373), (422, 302), (456, 386), (287, 281), (390, 369), (410, 379), (412, 381), (414, 383), (417, 389), (465, 356), (581, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(485, 305), (486, 299), (487, 293), (489, 289), (523, 307), (543, 295), (203, 173), (206, 175), (209, 177), (216, 183), (218, 185), (220, 187), (223, 193), (583, 373), (584, 374), (385, 369), (402, 379), (403, 381), (404, 383), (407, 389), (581, 357), (465, 280), (282, 291), (287, 303), (427, 0)],
  [(543, 295), (554, 280), (534, 302), (287, 0)],
  [(543, 295), (282, 291), (285, 297), (287, 303), (529, 0)],
  [(385, 369), (395, 373), (402, 379), (403, 381), (404, 383), (405, 385), (407, 389), (582, 0)],
  [(485, 305), (486, 299), (487, 293), (489, 289), (523, 307), (543, 295), (358, 343), (362, 359), (363, 363), (588, 375), (583, 373), (456, 386), (390, 369), (410, 379), (412, 381), (414, 383), (417, 389), (426, 0)],
  [(485, 305), (486, 299), (487, 293), (489, 289), (523, 307), (543, 295), (552, 187), (583, 373), (589, 339), (585, 189), (586, 170), (192, 173), (193, 175), (194, 177), (196, 183), (197, 185), (201, 193), (584, 374), (385, 369), (402, 379), (403, 381), (404, 383), (407, 389), (581, 357), (465, 280), (282, 291), (287, 303), (427, 0)],
  [(523, 307), (543, 295), (503, 355), (537, 135), (590, 384), (394, 371), (405, 375), (409, 379), (415, 387), (416, 389), (493, 47), (527, 43), (528, 45), (488, 29), (502, 52), (513, 113), (56, 41), (70, 55), (460, 118), (124, 125), (128, 133), (535, 0)],
  [(560, 283), (31, 29), (38, 39), (39, 41), (40, 43), (41, 45), (42, 47), (43, 51), (44, 53), (45, 55), (524, 273), (494, 57), (549, 79), (541, 69), (507, 59), (540, 80), (461, 66), (85, 0)],
  [(523, 307), (543, 295), (560, 283), (282, 291), (285, 297), (287, 303), (524, 273), (552, 187), (583, 373), (590, 384), (491, 375), (497, 183), (503, 355), (519, 131), (533, 185), (537, 135), (538, 264), (394, 371), (409, 379), (415, 387), (416, 389), (493, 47), (527, 43), (528, 45), (258, 261), (271, 277), (272, 279), (488, 29), (557, 79), (501, 115), (539, 363), (592, 37), (502, 52), (513, 113), (591, 188), (56, 41), (70, 55), (199, 171), (206, 175), (214, 179), (222, 191), (223, 193), (460, 118), (510, 125), (120, 117), (125, 127), (126, 129), (128, 133), (130, 139), (425, 0)],
  [(485, 305), (486, 299), (489, 289), (523, 307), (543, 295), (593, 281), (552, 187), (580, 171), (554, 188), (203, 173), (206, 175), (209, 177), (216, 183), (218, 185), (223, 193), (465, 0)],
  [(560, 283), (488, 29), (547, 51), (548, 39), (555, 43), (556, 45), (524, 273), (504, 69), (526, 55), (540, 46), (54, 41), (66, 53), (444, 0)],
  [(42, 37), (54, 41), (66, 53), (67, 55), (444, 0)],
  [(104, 113), (111, 117), (114, 127), (115, 129), (116, 131), (117, 133), (473, 0)],
  [(530, 139), (597, 115), (513, 113), (546, 135), (550, 125), (445, 118), (120, 117), (125, 127), (126, 129), (127, 131), (128, 133), (425, 0)],
  [(460, 118), (120, 117), (125, 127), (126, 129), (127, 131), (128, 133), (130, 139), (425, 0)],
  [(258, 265), (260, 273), (262, 277), (263, 279), (499, 0)],
  [(599, 134), (122, 117), (139, 127), (143, 129), (146, 131), (148, 133), (150, 139), (425, 0)],
  [(560, 283), (82, 59), (91, 69), (101, 79), (103, 83), (600, 261), (513, 113), (524, 273), (598, 52), (501, 115), (56, 41), (70, 55), (601, 124), (124, 119), (135, 135), (460, 0)],
  [(263, 261), (272, 265), (276, 273), (279, 277), (536, 171), (544, 189), (586, 0)],
  [(560, 283), (352, 337), (358, 343), (359, 351), (360, 353), (361, 355), (362, 359), (363, 363), (524, 273), (436, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(560, 283), (583, 373), (590, 384), (603, 279), (524, 273), (394, 371), (405, 375), (409, 379), (411, 381), (413, 383), (415, 387), (416, 389), (488, 29), (548, 39), (555, 43), (556, 45), (592, 37), (596, 47), (602, 81), (595, 264), (258, 261), (271, 277), (539, 363), (604, 339), (594, 356), (355, 337), (367, 343), (373, 351), (376, 353), (379, 355), (436, 0)],
  [(320, 309), (329, 315), (330, 321), (331, 323), (332, 325), (333, 327), (334, 333), (335, 335), (578, 0)],
  [(489, 289), (543, 295), (560, 283), (154, 143), (180, 159), (181, 161), (182, 163), (183, 165), (184, 167), (605, 358), (524, 273), (471, 290), (532, 302), (302, 0)],
  [(485, 305), (486, 299), (487, 293), (489, 289), (543, 295), (560, 283), (162, 145), (168, 147), (174, 149), (179, 155), (184, 157), (188, 159), (191, 165), (605, 358), (524, 273), (451, 280), (532, 302), (287, 0)],
  [(485, 305), (486, 299), (487, 293), (489, 289), (523, 307), (560, 283), (573, 23), (574, 11), (575, 21), (605, 358), (608, 167), (524, 273), (532, 302), (287, 281), (302, 291), (568, 333), (572, 154), (576, 145), (561, 147), (169, 149), (176, 159), (178, 165), (475, 0)],
  [(321, 309), (327, 311), (329, 313), (336, 321), (337, 323), (338, 325), (339, 327), (340, 329), (341, 333), (342, 335), (463, 0)],
  [(485, 305), (487, 293), (489, 289), (523, 307), (395, 375), (396, 379), (397, 381), (398, 383), (399, 385), (400, 387), (449, 0)],
  [(485, 305), (487, 293), (489, 289), (523, 307), (385, 375), (386, 379), (387, 381), (388, 383), (389, 385), (433, 0)],
  [(485, 305), (487, 293), (489, 289), (523, 307), (560, 283), (577, 275), (612, 369), (438, 370), (391, 379), (392, 381), (393, 383), (433, 0)],
  [(485, 305), (487, 293), (489, 289), (523, 307), (406, 375), (410, 379), (412, 381), (414, 383), (415, 385), (433, 0)],
  [(252, 261), (253, 265), (254, 273), (255, 277), (256, 279), (419, 0)],
  [(257, 261), (264, 265), (265, 273), (266, 277), (267, 279), (419, 0)],
  [(485, 305), (487, 293), (489, 289), (523, 307), (543, 295), (560, 283), (577, 275), (615, 259), (616, 263), (614, 387), (534, 296), (285, 281), (520, 385), (613, 374), (402, 379), (403, 381), (404, 383), (447, 0)],
  [(485, 305), (487, 293), (489, 289), (523, 307), (560, 283), (610, 315), (611, 373), (615, 259), (524, 273), (459, 278), (495, 171), (544, 189), (251, 253), (617, 302), (287, 281), (314, 297), (576, 145), (609, 156), (154, 143), (170, 149), (181, 161), (183, 165), (470, 0)],
  [(560, 283), (577, 275), (610, 315), (320, 309), (330, 321), (331, 323), (332, 325), (333, 327), (335, 335), (606, 79), (356, 337), (368, 343), (371, 345), (374, 351), (377, 353), (380, 355), (384, 363), (524, 273), (579, 80), (74, 57), (85, 67), (91, 69), (93, 71), (96, 73), (99, 75), (103, 83), (476, 0)],
  [(485, 305), (487, 293), (489, 289), (523, 307), (560, 283), (385, 369), (401, 377), (402, 379), (403, 381), (404, 383), (405, 385), (407, 389), (524, 273), (447, 302), (618, 312), (495, 171), (544, 189), (287, 281), (314, 297), (619, 359), (554, 0)],
  [(485, 305), (486, 299), (487, 293), (489, 289), (523, 307), (543, 295), (560, 283), (615, 259), (620, 375), (524, 273), (459, 278), (495, 171), (544, 189), (251, 253), (617, 302), (287, 281), (314, 297), (456, 386), (554, 358), (390, 369), (408, 377), (417, 389), (619, 313), (618, 0)],
  [(485, 305), (487, 293), (489, 289), (523, 307), (560, 283), (611, 373), (615, 259), (620, 375), (621, 384), (524, 273), (459, 278), (394, 371), (409, 379), (411, 381), (413, 383), (415, 387), (416, 389), (495, 171), (544, 189), (251, 253), (488, 29), (547, 51), (548, 39), (555, 43), (556, 45), (596, 47), (617, 302), (549, 79), (494, 57), (287, 281), (314, 297), (554, 358), (579, 80), (82, 59), (85, 67), (602, 36), (545, 0)],
  [(560, 283), (300, 297), (302, 303), (524, 273), (605, 358), (532, 0)],
  [(560, 283), (605, 358), (524, 273), (532, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(485, 305), (487, 293), (489, 289), (523, 307), (560, 283), (577, 275), (615, 259), (616, 263), (623, 291), (624, 296), (614, 387), (285, 281), (520, 385), (613, 374), (402, 379), (403, 381), (404, 383), (447, 0)],
  [(623, 291), (248, 261), (249, 265), (250, 277), (622, 0)],
  [(489, 289), (543, 295), (610, 315), (623, 291), (626, 253), (326, 309), (335, 313), (348, 323), (351, 325), (625, 302), (287, 281), (314, 297), (467, 0)],
  [(485, 305), (487, 293), (489, 289), (523, 307), (610, 315), (623, 291), (626, 253), (627, 335), (402, 379), (403, 381), (404, 383), (405, 385), (406, 387), (625, 302), (287, 281), (314, 297), (558, 321), (568, 333), (483, 0)],
  [(485, 305), (486, 299), (489, 289), (543, 295), (610, 315), (623, 291), (626, 253), (625, 302), (287, 281), (314, 297), (467, 322), (566, 163), (568, 333), (608, 167), (609, 156), (346, 327), (154, 143), (175, 155), (181, 161), (482, 0)],
  [(610, 315), (626, 253), (320, 313), (323, 323), (324, 325), (625, 302), (314, 297), (607, 157), (609, 0)],
  [(225, 201), (230, 205), (233, 209), (234, 215), (235, 217), (236, 221), (237, 223), (418, 0)],
  [(228, 201), (232, 205), (239, 209), (241, 215), (243, 217), (246, 221), (247, 223), (418, 0)],
  [(560, 283), (109, 113), (129, 119), (135, 125), (139, 127), (143, 129), (146, 131), (524, 273), (511, 0)],
  [(485, 305), (487, 293), (489, 289), (523, 307), (543, 295), (610, 315), (623, 291), (626, 253), (627, 335), (630, 309), (632, 219), (625, 302), (629, 324), (287, 281), (344, 321), (345, 323), (350, 333), (480, 0)],
  [(560, 283), (108, 113), (128, 119), (134, 125), (138, 127), (142, 129), (145, 131), (524, 273), (511, 0)],
  [(486, 299), (489, 289), (543, 295), (560, 283), (626, 253), (606, 79), (524, 273), (625, 302), (287, 281), (314, 297), (605, 358), (579, 80), (619, 276), (600, 261), (271, 265), (279, 279), (501, 115), (531, 125), (633, 135), (635, 133), (455, 138), (110, 113), (130, 119), (140, 127), (144, 129), (147, 131), (442, 0)],
  [(486, 299), (489, 289), (543, 295), (560, 283), (626, 253), (587, 281), (524, 273), (625, 302), (314, 297), (605, 358), (579, 80), (600, 261), (501, 115), (633, 135), (635, 133), (455, 138), (110, 113), (130, 119), (140, 127), (144, 129), (147, 131), (442, 0)],
  [(485, 305), (486, 299), (487, 293), (489, 289), (523, 307), (543, 295), (611, 373), (626, 253), (636, 313), (625, 302), (628, 375), (314, 297), (456, 384), (394, 371), (409, 379), (411, 381), (413, 383), (416, 389), (592, 37), (488, 29), (548, 39), (555, 43), (556, 45), (596, 47), (602, 0)],
  [(560, 283), (611, 373), (616, 263), (626, 253), (630, 309), (636, 313), (524, 273), (625, 302), (628, 375), (629, 324), (314, 297), (328, 311), (349, 329), (350, 333), (605, 358), (579, 80), (600, 261), (638, 386), (390, 369), (415, 385), (417, 389), (472, 276), (271, 265), (531, 125), (637, 0)],
  [(623, 291), (639, 278), (263, 261), (272, 265), (279, 277), (622, 0)],
  [(623, 291), (263, 261), (272, 265), (279, 277), (622, 0)],
  [(485, 305), (486, 299), (487, 293), (489, 289), (523, 307), (560, 283), (626, 253), (636, 313), (625, 302), (634, 216), (314, 297), (227, 201), (229, 203), (231, 205), (238, 209), (244, 221), (245, 223), (481, 0)],
  [(560, 283), (577, 275), (610, 315), (616, 263), (623, 291), (626, 253), (630, 309), (631, 207), (632, 219), (636, 313), (640, 78), (641, 279), (642, 214), (524, 273), (625, 302), (629, 324), (73, 57), (90, 69), (92, 71), (98, 75), (101, 81), (226, 201), (240, 217), (242, 223), (314, 297), (350, 333), (609, 156), (561, 147), (170, 149), (175, 155), (180, 159), (183, 165), (479, 268), (259, 261), (268, 265), (273, 277), (419, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 565 then (if i < 525 then (if i < 505 then hintsAtPart0[i-485]?.getD [] else hintsAtPart1[i-505]?.getD []) else (if i < 545 then hintsAtPart2[i-525]?.getD [] else hintsAtPart3[i-545]?.getD [])) else (if i < 605 then (if i < 585 then hintsAtPart4[i-565]?.getD [] else hintsAtPart5[i-585]?.getD []) else (if i < 625 then hintsAtPart6[i-605]?.getD [] else hintsAtPart7[i-625]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (485+i)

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
theorem allSeedsChunk480 : (List.range' 480 5).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 485) : testSeed i = true := by
  have partition : List.range 485 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 5) := by decide +kernel
  have all : (List.range 485).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480]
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
theorem allRupChunk156 : (List.range' 156 3).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 159) : testRup i = true := by
  have partition : List.range 159 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 12) ++ (List.range' 156 3) := by decide +kernel
  have all : (List.range 159).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144, allRupChunk156]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 485 643 allSeeds
  · intro j lo hi
    have check := allRup (j-485) (by omega)
    have e : 485+(j-485) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29054_aux

theorem PEqualNP.Outside.L_lib_29054 :
    let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 11], [5, 12], [0, 6], [0, 13], [1, 8], [2, 9], [1, 2], [2, 3], [4, 5], [5, 6], [0, 1]]
    ∀ M : List (List ℕ), M.length = 14 →
      (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 10 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29054_aux.verified M hM
