import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29946_aux
def base : List (List ℕ) := [[1, 7], [2, 9], [3, 10], [4, 5], [5, 11], [6, 12], [0, 1], [1, 8], [1, 2], [2, 3], [3, 4], [5, 6], [6, 13], [0, 6]]
def n : ℕ := 14
def s : ℕ := 3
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
  [5, 19],
  [5, 23],
  [5, 25],
  [5, 27],
  [7, 9],
  [7, 13],
  [7, 17],
  [7, 21],
  [7, 23],
  [9, 11],
  [9, 13],
  [9, 17],
  [9, 19],
  [9, 23],
  [9, 25],
  [9, 27]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [11, 13],
  [11, 17],
  [11, 21],
  [11, 23],
  [13, 17],
  [13, 19],
  [13, 21],
  [13, 25],
  [13, 27],
  [17, 19],
  [17, 23],
  [17, 25],
  [17, 27],
  [19, 21],
  [19, 23],
  [21, 23],
  [21, 25],
  [21, 27],
  [23, 25],
  [23, 27]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [29, 37],
  [29, 41],
  [29, 49],
  [29, 51],
  [35, 37],
  [35, 41],
  [35, 49],
  [35, 51],
  [37, 39],
  [37, 43],
  [37, 45],
  [37, 51],
  [37, 55],
  [39, 49],
  [39, 53],
  [39, 55],
  [41, 43],
  [41, 45],
  [41, 55],
  [43, 49]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [43, 51],
  [45, 49],
  [45, 51],
  [49, 51],
  [49, 55],
  [51, 55],
  [57, 59],
  [57, 65],
  [57, 67],
  [57, 69],
  [57, 75],
  [57, 81],
  [59, 65],
  [59, 67],
  [59, 71],
  [59, 73],
  [59, 81],
  [59, 83],
  [65, 67],
  [65, 69]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [65, 71],
  [65, 73],
  [65, 75],
  [65, 81],
  [65, 83],
  [67, 69],
  [67, 71],
  [67, 73],
  [67, 75],
  [67, 81],
  [67, 83],
  [69, 71],
  [69, 73],
  [69, 81],
  [69, 83],
  [71, 75],
  [71, 81],
  [73, 75],
  [73, 81],
  [75, 81]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [75, 83],
  [81, 83],
  [113, 115],
  [113, 117],
  [113, 125],
  [113, 129],
  [113, 131],
  [113, 137],
  [113, 139],
  [115, 117],
  [115, 125],
  [115, 127],
  [115, 129],
  [115, 131],
  [115, 133],
  [115, 137],
  [115, 139],
  [117, 125],
  [117, 127],
  [117, 131]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [117, 137],
  [117, 139],
  [125, 127],
  [125, 129],
  [125, 133],
  [125, 137],
  [125, 139],
  [127, 129],
  [127, 131],
  [127, 137],
  [127, 139],
  [129, 131],
  [129, 137],
  [129, 139],
  [131, 133],
  [131, 137],
  [131, 139],
  [133, 137],
  [137, 139],
  [141, 143]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [141, 145],
  [141, 147],
  [141, 149],
  [141, 159],
  [141, 161],
  [141, 163],
  [141, 167],
  [143, 145],
  [143, 147],
  [143, 149],
  [143, 155],
  [143, 157],
  [143, 161],
  [143, 163],
  [143, 167],
  [145, 147],
  [145, 155],
  [145, 157],
  [145, 159],
  [145, 163]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [145, 167],
  [147, 149],
  [147, 155],
  [147, 157],
  [147, 159],
  [147, 161],
  [147, 163],
  [147, 167],
  [149, 155],
  [149, 157],
  [149, 159],
  [149, 163],
  [149, 167],
  [155, 161],
  [155, 163],
  [155, 167],
  [157, 159],
  [157, 161],
  [157, 163],
  [157, 167]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [159, 161],
  [159, 163],
  [159, 167],
  [161, 163],
  [161, 167],
  [163, 167],
  [173, 179],
  [173, 193],
  [173, 195],
  [175, 179],
  [175, 183],
  [175, 185],
  [175, 187],
  [175, 191],
  [175, 193],
  [177, 179],
  [177, 193],
  [177, 195],
  [179, 183],
  [179, 185]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [179, 187],
  [179, 189],
  [179, 193],
  [179, 195],
  [183, 187],
  [183, 193],
  [183, 195],
  [185, 187],
  [185, 193],
  [185, 195],
  [187, 193],
  [187, 195],
  [189, 193],
  [189, 195],
  [191, 195],
  [193, 195],
  [201, 203],
  [201, 207],
  [201, 209],
  [201, 215]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [201, 219],
  [201, 221],
  [201, 223],
  [203, 205],
  [203, 209],
  [203, 217],
  [203, 219],
  [205, 207],
  [205, 209],
  [205, 215],
  [205, 217],
  [205, 219],
  [205, 221],
  [205, 223],
  [207, 209],
  [207, 217],
  [207, 219],
  [209, 215],
  [209, 217],
  [209, 221]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [209, 223],
  [215, 217],
  [215, 219],
  [217, 219],
  [217, 221],
  [217, 223],
  [219, 221],
  [219, 223],
  [231, 237],
  [231, 247],
  [233, 235],
  [233, 237],
  [233, 243],
  [233, 245],
  [233, 247],
  [233, 249],
  [235, 237],
  [235, 245],
  [235, 247],
  [237, 243]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [237, 245],
  [237, 247],
  [237, 249],
  [237, 251],
  [243, 245],
  [243, 247],
  [245, 247],
  [245, 249],
  [245, 251],
  [247, 249],
  [247, 251],
  [253, 261],
  [253, 263],
  [253, 265],
  [253, 267],
  [253, 269],
  [253, 273],
  [253, 277],
  [253, 279],
  [261, 263]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [261, 267],
  [261, 269],
  [261, 277],
  [261, 279],
  [263, 265],
  [263, 267],
  [263, 269],
  [263, 273],
  [263, 277],
  [263, 279],
  [265, 267],
  [265, 269],
  [267, 269],
  [267, 273],
  [267, 277],
  [267, 279],
  [269, 273],
  [269, 277],
  [269, 279],
  [273, 277]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [273, 279],
  [277, 279],
  [281, 283],
  [281, 293],
  [281, 299],
  [281, 305],
  [283, 291],
  [283, 295],
  [283, 297],
  [283, 305],
  [283, 307],
  [291, 293],
  [291, 299],
  [291, 305],
  [293, 295],
  [293, 297],
  [293, 305],
  [293, 307],
  [295, 299],
  [295, 305]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [297, 299],
  [297, 305],
  [299, 305],
  [299, 307],
  [305, 307],
  [337, 339],
  [337, 341],
  [337, 343],
  [337, 345],
  [337, 351],
  [337, 353],
  [337, 355],
  [337, 357],
  [337, 359],
  [339, 341],
  [339, 345],
  [339, 351],
  [339, 353],
  [339, 357],
  [339, 359]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [341, 351],
  [341, 355],
  [341, 359],
  [343, 359],
  [345, 351],
  [345, 355],
  [345, 359],
  [351, 353],
  [351, 355],
  [351, 357],
  [351, 359],
  [353, 355],
  [353, 359],
  [355, 357],
  [355, 359],
  [357, 359],
  [367, 369],
  [367, 373],
  [367, 379],
  [367, 381]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [367, 385],
  [367, 387],
  [369, 373],
  [369, 379],
  [369, 381],
  [369, 383],
  [369, 387],
  [371, 387],
  [373, 379],
  [373, 381],
  [373, 383],
  [373, 387],
  [379, 381],
  [379, 383],
  [379, 385],
  [379, 387],
  [381, 383],
  [381, 385],
  [381, 387],
  [383, 385]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [383, 387],
  [385, 387],
  [387, 389],
  [200, 204, 208, 216, 218],
  [232, 236, 244, 246],
  [368, 372, 378, 380, 384, 386],
  [174, 178, 186, 192, 194],
  [162, 166, 172, 174, 176, 178, 182, 184, 186, 188],
  [140, 142, 144, 146, 148, 154, 156, 158, 160, 166],
  [144, 148, 156, 160, 162, 174, 178, 182, 186, 194],
  [124, 136, 138, 172, 174, 176, 182, 184, 186, 188],
  [174, 178, 186, 192, 340, 344, 350, 352, 356, 358],
  [236, 242, 244, 246, 280, 290, 294, 296, 304, 306],
  [28, 34, 38, 42, 44, 54, 142, 148, 160, 162],
  [28, 34, 36, 42, 44, 48, 54, 114, 124, 136],
  [58, 64, 68, 74, 112, 116, 126, 128, 136, 138],
  [112, 126, 128, 136, 138, 230, 232, 236, 242, 244],
  [112, 116, 126, 128, 132, 136, 138, 282, 292, 298],
  [56, 66, 70, 72, 74, 80, 82, 232, 236, 246],
  [4, 8, 12, 16, 18, 20, 22]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [260, 262, 266, 268, 272, 276, 336, 338, 354, 358],
  [252, 262, 266, 268, 276, 278],
  [252, 260, 262, 266, 268, 272, 276, 338, 354, 358],
  [230, 232, 234, 242, 244, 248, 250, 378, 380, 386],
  [6, 10, 18, 24, 26, 368, 372, 380, 384, 386],
  [36, 40, 48, 50, 174, 178, 182, 184, 192, 194],
  [56, 64, 66, 70, 72, 80, 82, 236, 242, 246],
  [6, 10, 16, 18, 24, 26, 368, 372, 384, 386],
  [208, 214, 218, 252, 260, 262, 266, 272, 276, 278],
  [136, 336, 338, 340, 342, 344, 350, 352, 354, 356],
  [112, 124, 126, 136, 138, 200, 202, 204, 214, 216],
  [112, 114, 124, 130, 136, 138, 260, 266, 268, 272],
  [112, 114, 116, 124, 126, 128, 132, 136, 138, 298],
  [56, 64, 66, 70, 80, 82, 200, 208, 214, 218],
  [112, 124, 126, 128, 136, 138, 230, 232, 242, 244],
  [112, 114, 124, 126, 130, 136, 138, 260, 268, 272],
  [12, 16, 18, 22, 252, 260, 262, 272, 276, 278],
  [8, 12, 18, 22, 252, 262, 268, 272, 276, 278],
  [4, 8, 12, 16, 20, 22],
  [136, 138, 366, 368, 370, 372, 378, 380, 382, 384]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [260, 262, 266, 268, 272, 276, 278, 366, 382, 386],
  [200, 202, 206, 214, 216, 220, 222, 372, 378, 386],
  [56, 66, 70, 74, 80, 82, 200, 204, 208, 218],
  [336, 340, 344, 350, 352, 356, 358],
  [202, 206, 214, 220, 222, 368, 372, 378, 384, 386],
  [58, 64, 68, 74, 80, 112, 116, 126, 128, 138, 142, 146, 148, 158, 160],
  [140, 142, 144, 148, 154, 156, 158, 160, 162, 166],
  [6, 10, 18, 140, 144, 148, 156, 160, 162, 166],
  [142, 158, 162, 166, 252, 260, 262, 266, 268, 272],
  [124, 172, 174, 176, 182, 184, 186, 188, 192, 194],
  [28, 34, 36, 42, 44, 48, 52, 54, 114, 124],
  [28, 34, 36, 38, 42, 44, 48, 142, 162, 166],
  [114, 124, 130, 252, 260, 266, 268, 272, 276, 278],
  [112, 116, 126, 128, 132, 138, 142, 146, 148, 158, 282, 292, 298, 304],
  [142, 144, 160, 162, 236, 244, 246, 248, 280, 290, 294, 296, 298, 306],
  [56, 64, 66, 70, 72, 74, 82, 142, 144, 162, 236, 246, 248],
  [142, 148, 158, 160, 162, 252, 262, 266, 268, 278],
  [6, 10, 18, 24, 336, 340, 344, 352, 356, 358],
  [200, 202, 204, 206, 214, 216, 220, 336, 350, 358],
  [260, 262, 268, 272, 276, 336, 338, 350, 354, 358]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [56, 64, 70, 72, 80, 82, 114, 116, 124, 130, 234, 236, 242, 246],
  [64, 66, 80, 82, 366, 368, 378, 380, 382, 386],
  [4, 6, 10, 16, 18, 24, 26, 372, 384, 386],
  [4, 6, 8, 10, 16, 18, 20, 24, 26, 386],
  [200, 202, 204, 206, 214, 216, 220, 222, 378, 386],
  [56, 64, 66, 70, 72, 74, 142, 144, 162, 166, 236, 246, 248, 250],
  [112, 126, 128, 142, 144, 146, 148, 158, 160, 166, 230, 232, 236, 242, 244, 248, 250],
  [58, 64, 66, 74, 140, 144, 154, 156, 162, 166],
  [112, 114, 126, 128, 130, 144, 146, 148, 160, 166, 178, 182, 184, 186, 190, 260, 264, 272, 276, 278],
  [140, 142, 154, 156, 158, 162, 166, 260, 262, 272],
  [56, 66, 70, 82, 142, 144, 148, 156, 158, 162, 200, 204, 208, 214, 218, 220],
  [112, 114, 130, 136, 178, 186, 190, 192, 260, 264, 266, 268, 272, 278, 340, 342, 344, 350, 352, 356],
  [138, 140, 142, 144, 146, 148, 154, 156, 158, 160, 366, 368, 370, 372, 378, 380, 382, 384, 388],
  [112, 114, 126, 128, 130, 136, 178, 182, 184, 186, 190, 192, 260, 264, 272, 278, 340, 342, 344, 356],
  [262, 266, 268, 272, 276, 278, 366, 382, 386],
  [183],
  [162, 186, 178, 174, 194],
  [163],
  [378, 202, 220, 222, 206, 214, 386, 234, 242, 244, 248, 250, 230, 232],
  [23, 368, 372, 380, 384, 386]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [19],
  [13, 368, 386, 372, 384],
  [27],
  [9, 384, 386, 372],
  [4, 384, 372, 16, 386, 22, 12],
  [384, 372, 368, 16, 386, 22, 12],
  [244, 242, 378, 234, 380, 230, 232, 386, 128, 136, 138, 112, 126],
  [57, 138, 136, 112, 116, 126, 128],
  [245, 80, 72, 74, 66, 70, 82, 56],
  [283, 244, 246, 236, 242],
  [307, 126, 128, 132, 136, 138, 112, 116],
  [299, 246, 244, 236, 242],
  [246, 242, 236, 244, 126, 128, 132, 136, 138, 112, 116],
  [242, 244, 378, 380, 386, 128, 136, 138, 112, 126, 236, 132, 116],
  [244, 236, 378, 380, 386, 128, 136, 138, 112, 126, 132, 116],
  [83, 138, 112, 116, 126, 128, 136],
  [64, 58, 366, 368, 380, 382, 386, 378, 74, 112, 116, 126, 128, 136, 138],
  [65, 245],
  [59, 236, 246, 242],
  [236, 246, 366, 368, 380, 382, 386, 378, 112, 116, 126, 128, 136, 138, 132]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [237, 128, 380, 386, 378, 136, 138, 112, 126],
  [125, 366, 368, 380, 382, 386, 378],
  [75, 236, 246, 242],
  [179, 138, 124, 136],
  [186, 174, 138, 136, 124],
  [263, 114, 124, 130],
  [273],
  [117, 112, 136, 138, 266, 124, 268, 260],
  [115, 112, 58, 74, 68, 64, 116, 136, 138],
  [112, 58, 64, 74, 68, 136, 138, 124, 266, 268, 260],
  [145, 260, 262],
  [235],
  [67, 242, 124, 64, 114, 116, 130, 236, 246],
  [143, 66, 64, 74, 58],
  [367],
  [249],
  [81, 144, 250, 74, 66, 142, 166, 236, 246, 64],
  [7],
  [23, 386],
  [20, 8, 16, 4, 386]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [383],
  [253, 386],
  [16, 260, 386, 262, 276, 278],
  [247, 378, 380, 386],
  [232, 244, 378, 380, 386],
  [140, 156, 10, 144, 166, 64, 74, 58, 66],
  [201, 214, 252, 260, 262, 266, 276, 278],
  [209, 372, 378, 386],
  [215],
  [266, 278, 262, 276, 386, 218, 208],
  [278, 276, 262, 386, 218, 208],
  [159, 10],
  [166, 10, 252, 268, 266, 262, 260],
  [131, 58, 266, 268, 64, 74, 260, 68],
  [116, 236, 112, 124, 130, 67, 64, 242, 246],
  [117, 260, 266, 268],
  [81, 236, 246, 144, 142],
  [138, 58, 64, 74, 142, 112, 146, 80, 68, 148, 158, 160, 268, 266, 124, 260],
  [11, 386],
  [339]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [262, 142, 266, 268, 252, 358, 260, 354, 10],
  [115, 244, 136, 246, 112, 236, 116],
  [243],
  [236, 246, 115],
  [237, 136, 124, 128, 138, 112, 126],
  [115],
  [69, 246, 236],
  [387, 138, 136],
  [355],
  [237, 380, 378, 386],
  [246, 80, 116, 138, 112, 64, 142, 146, 128, 126, 148, 158, 160, 236],
  [201, 244, 378, 386, 232, 250, 230],
  [219, 244, 378, 386, 232, 250, 230],
  [59, 218, 208, 200],
  [75, 218, 208, 200],
  [80, 236, 64, 138, 268, 112, 142, 148, 160, 146, 266, 124, 260, 378, 386, 128, 126, 208],
  [220, 244, 378, 386, 232, 250, 230, 208, 66, 70, 56, 144, 156, 142, 148, 82],
  [236, 64, 378, 386, 144, 156, 142, 148, 208, 138, 268, 112, 160, 146, 266, 124, 260, 128, 126],
  [221],
  [217, 232, 386, 244, 378, 250, 230]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [232, 244, 386, 378, 208, 200, 218, 246],
  [260, 64, 74, 68, 58, 124, 145],
  [269, 386, 208, 218],
  [117, 268, 260],
  [167, 236, 138, 112, 64, 116, 142, 128, 126, 80, 158, 246],
  [267, 386, 208, 218],
  [236, 64, 112, 167, 116, 128, 126, 138, 158, 246, 144],
  [379],
  [237, 386],
  [129, 268, 260],
  [125, 126, 128, 112, 138, 236, 116, 246],
  [136, 126, 138, 236, 112, 246, 268, 260, 266],
  [200, 56, 386, 80, 372, 218, 74, 70, 82, 66],
  [65, 200, 386, 372, 218],
  [124, 64, 236, 246, 252, 268, 266, 260, 10],
  [219, 372, 386],
  [261],
  [297, 148, 138, 112, 116, 126, 132, 146, 128, 158, 142],
  [304, 130, 116, 124, 236, 132, 246, 244, 148, 138, 112, 126, 146, 128, 158, 142],
  [262, 246, 236, 124, 252, 268, 266, 10]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [373, 266, 268],
  [11],
  [131, 244, 128, 116, 138, 236, 112, 126, 246],
  [161, 262],
  [140, 156, 166, 262, 142],
  [305, 142, 246, 244, 236, 160, 144],
  [209, 136, 126, 112, 124, 138],
  [136, 130, 126, 112, 138, 252, 124],
  [141, 142, 124, 236, 244, 246, 132, 138, 112, 126, 128, 116],
  [147, 262],
  [142, 140, 116, 124, 236, 244, 246, 132, 138, 112, 126, 128],
  [140, 244, 124, 236, 116, 246, 132, 138, 112, 126, 128],
  [244, 126, 236, 246, 138, 112, 124, 128, 116, 252],
  [126, 112, 138, 236, 116, 128, 246, 124, 252],
  [149, 262],
  [209, 386],
  [219, 386],
  [17, 268, 252, 262, 276, 278],
  [359, 136],
  [351, 24]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [37, 42, 34, 54, 38, 142, 148, 160],
  [43, 194, 192, 174, 178, 184],
  [51, 136, 124],
  [194, 174, 36, 48, 40, 184, 178, 50],
  [174, 178, 340, 344, 350, 352, 356, 358, 36, 48, 40, 184, 50],
  [185],
  [25],
  [265, 358, 142],
  [279, 358, 142],
  [125, 266, 268],
  [266, 136, 178, 186, 268, 174],
  [136, 268, 174, 186, 178],
  [337, 186, 174, 178],
  [268, 358, 174, 186, 178],
  [387, 138, 140, 144, 156, 160, 142, 146, 154, 148],
  [386, 269],
  [209, 358, 336],
  [358, 186, 174, 178],
  [186, 178, 174],
  [167, 266, 124, 200, 112, 138, 126, 268, 208]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [247, 142, 144, 128, 112, 148, 126, 146, 160, 166],
  [143],
  [358, 336, 252, 266, 262, 278, 276],
  [147],
  [48, 36, 42, 124, 136, 194, 178, 174],
  [49, 160, 148],
  [125, 160, 144, 148, 166],
  [179, 124],
  [37, 160, 148],
  [45, 192, 178, 194, 174],
  [29, 192, 178, 194, 174],
  [174, 34, 124, 42, 48, 36, 54, 166, 358],
  [44, 28, 124, 42, 34, 48, 36, 54, 166],
  [137, 186, 166, 160, 144, 358, 190, 148],
  [277, 358],
  [252, 266, 192, 136, 178, 190, 358, 262, 186],
  [266, 186, 178, 192, 190, 136, 358, 262],
  [175, 262, 358, 166, 144],
  [35, 194, 178, 174],
  [262, 358, 166, 144]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [358, 144, 166],
  [187, 48, 36, 166, 124],
  [253, 144, 166],
  [265, 166],
  [279, 166],
  [262, 252, 166],
  [252, 166],
  [166],
  [175, 266, 262, 136],
  [253],
  [136, 266, 262],
  [266, 262],
  [174, 124, 136, 340, 356, 344, 352],
  [262],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 320 then (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD []))) else (if i < 240 then (if i < 200 then (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD []) else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD [])) else (if i < 280 then (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []) else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD [])))) else (if i < 480 then (if i < 400 then (if i < 360 then (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []) else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD [])) else (if i < 440 then (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD []) else (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []))) else (if i < 560 then (if i < 520 then (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD []) else (if i < 540 then rowsAtPart26[i-520]?.getD [] else rowsAtPart27[i-540]?.getD [])) else (if i < 600 then (if i < 580 then rowsAtPart28[i-560]?.getD [] else rowsAtPart29[i-580]?.getD []) else (if i < 620 then rowsAtPart30[i-600]?.getD [] else rowsAtPart31[i-620]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 3),
  (1, 0, 2, 4),
  (1, 0, 2, 5),
  (1, 0, 2, 6),
  (1, 0, 2, 9),
  (1, 0, 2, 11),
  (1, 0, 2, 12),
  (1, 0, 2, 13),
  (1, 0, 3, 4),
  (1, 0, 3, 6),
  (1, 0, 3, 8),
  (1, 0, 3, 10),
  (1, 0, 3, 11),
  (1, 0, 4, 5),
  (1, 0, 4, 6),
  (1, 0, 4, 8),
  (1, 0, 4, 9),
  (1, 0, 4, 11),
  (1, 0, 4, 12),
  (1, 0, 4, 13)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 5, 6),
  (1, 0, 5, 8),
  (1, 0, 5, 10),
  (1, 0, 5, 11),
  (1, 0, 6, 8),
  (1, 0, 6, 9),
  (1, 0, 6, 10),
  (1, 0, 6, 12),
  (1, 0, 6, 13),
  (1, 0, 8, 9),
  (1, 0, 8, 11),
  (1, 0, 8, 12),
  (1, 0, 8, 13),
  (1, 0, 9, 10),
  (1, 0, 9, 11),
  (1, 0, 10, 11),
  (1, 0, 10, 12),
  (1, 0, 10, 13),
  (1, 0, 11, 12),
  (1, 0, 11, 13)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 0, 4),
  (1, 1, 0, 6),
  (1, 1, 0, 10),
  (1, 1, 0, 11),
  (1, 1, 3, 4),
  (1, 1, 3, 6),
  (1, 1, 3, 10),
  (1, 1, 3, 11),
  (1, 1, 4, 5),
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 4, 11),
  (1, 1, 4, 13),
  (1, 1, 5, 10),
  (1, 1, 5, 12),
  (1, 1, 5, 13),
  (1, 1, 6, 7),
  (1, 1, 6, 8),
  (1, 1, 6, 13),
  (1, 1, 7, 10)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 7, 11),
  (1, 1, 8, 10),
  (1, 1, 8, 11),
  (1, 1, 10, 11),
  (1, 1, 10, 13),
  (1, 1, 11, 13),
  (1, 2, 0, 1),
  (1, 2, 0, 4),
  (1, 2, 0, 5),
  (1, 2, 0, 6),
  (1, 2, 0, 9),
  (1, 2, 0, 12),
  (1, 2, 1, 4),
  (1, 2, 1, 5),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 12),
  (1, 2, 1, 13),
  (1, 2, 4, 5),
  (1, 2, 4, 6)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 4, 7),
  (1, 2, 4, 8),
  (1, 2, 4, 9),
  (1, 2, 4, 12),
  (1, 2, 4, 13),
  (1, 2, 5, 6),
  (1, 2, 5, 7),
  (1, 2, 5, 8),
  (1, 2, 5, 9),
  (1, 2, 5, 12),
  (1, 2, 5, 13),
  (1, 2, 6, 7),
  (1, 2, 6, 8),
  (1, 2, 6, 12),
  (1, 2, 6, 13),
  (1, 2, 7, 9),
  (1, 2, 7, 12),
  (1, 2, 8, 9),
  (1, 2, 8, 12),
  (1, 2, 9, 12)
]

def keysAtPart5 : Array (Key) := #[
  (1, 2, 9, 13),
  (1, 2, 12, 13),
  (1, 4, 0, 1),
  (1, 4, 0, 2),
  (1, 4, 0, 6),
  (1, 4, 0, 8),
  (1, 4, 0, 9),
  (1, 4, 0, 12),
  (1, 4, 0, 13),
  (1, 4, 1, 2),
  (1, 4, 1, 6),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 9),
  (1, 4, 1, 10),
  (1, 4, 1, 12),
  (1, 4, 1, 13),
  (1, 4, 2, 6),
  (1, 4, 2, 7),
  (1, 4, 2, 9)
]

def keysAtPart6 : Array (Key) := #[
  (1, 4, 2, 12),
  (1, 4, 2, 13),
  (1, 4, 6, 7),
  (1, 4, 6, 8),
  (1, 4, 6, 10),
  (1, 4, 6, 12),
  (1, 4, 6, 13),
  (1, 4, 7, 8),
  (1, 4, 7, 9),
  (1, 4, 7, 12),
  (1, 4, 7, 13),
  (1, 4, 8, 9),
  (1, 4, 8, 12),
  (1, 4, 8, 13),
  (1, 4, 9, 10),
  (1, 4, 9, 12),
  (1, 4, 9, 13),
  (1, 4, 10, 12),
  (1, 4, 12, 13),
  (1, 5, 0, 1)
]

def keysAtPart7 : Array (Key) := #[
  (1, 5, 0, 2),
  (1, 5, 0, 3),
  (1, 5, 0, 4),
  (1, 5, 0, 9),
  (1, 5, 0, 10),
  (1, 5, 0, 11),
  (1, 5, 0, 13),
  (1, 5, 1, 2),
  (1, 5, 1, 3),
  (1, 5, 1, 4),
  (1, 5, 1, 7),
  (1, 5, 1, 8),
  (1, 5, 1, 10),
  (1, 5, 1, 11),
  (1, 5, 1, 13),
  (1, 5, 2, 3),
  (1, 5, 2, 7),
  (1, 5, 2, 8),
  (1, 5, 2, 9),
  (1, 5, 2, 11)
]

def keysAtPart8 : Array (Key) := #[
  (1, 5, 2, 13),
  (1, 5, 3, 4),
  (1, 5, 3, 7),
  (1, 5, 3, 8),
  (1, 5, 3, 9),
  (1, 5, 3, 10),
  (1, 5, 3, 11),
  (1, 5, 3, 13),
  (1, 5, 4, 7),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 11),
  (1, 5, 4, 13),
  (1, 5, 7, 10),
  (1, 5, 7, 11),
  (1, 5, 7, 13),
  (1, 5, 8, 9),
  (1, 5, 8, 10),
  (1, 5, 8, 11),
  (1, 5, 8, 13)
]

def keysAtPart9 : Array (Key) := #[
  (1, 5, 9, 10),
  (1, 5, 9, 11),
  (1, 5, 9, 13),
  (1, 5, 10, 11),
  (1, 5, 10, 13),
  (1, 5, 11, 13),
  (1, 6, 2, 5),
  (1, 6, 2, 12),
  (1, 6, 2, 13),
  (1, 6, 3, 5),
  (1, 6, 3, 7),
  (1, 6, 3, 8),
  (1, 6, 3, 9),
  (1, 6, 3, 11),
  (1, 6, 3, 12),
  (1, 6, 4, 5),
  (1, 6, 4, 12),
  (1, 6, 4, 13),
  (1, 6, 5, 7),
  (1, 6, 5, 8)
]

def keysAtPart10 : Array (Key) := #[
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 7, 9),
  (1, 6, 7, 12),
  (1, 6, 7, 13),
  (1, 6, 8, 9),
  (1, 6, 8, 12),
  (1, 6, 8, 13),
  (1, 6, 9, 12),
  (1, 6, 9, 13),
  (1, 6, 10, 12),
  (1, 6, 10, 13),
  (1, 6, 11, 13),
  (1, 6, 12, 13),
  (1, 7, 2, 3),
  (1, 7, 2, 5),
  (1, 7, 2, 6),
  (1, 7, 2, 9)
]

def keysAtPart11 : Array (Key) := #[
  (1, 7, 2, 11),
  (1, 7, 2, 12),
  (1, 7, 2, 13),
  (1, 7, 3, 4),
  (1, 7, 3, 6),
  (1, 7, 3, 10),
  (1, 7, 3, 11),
  (1, 7, 4, 5),
  (1, 7, 4, 6),
  (1, 7, 4, 9),
  (1, 7, 4, 10),
  (1, 7, 4, 11),
  (1, 7, 4, 12),
  (1, 7, 4, 13),
  (1, 7, 5, 6),
  (1, 7, 5, 10),
  (1, 7, 5, 11),
  (1, 7, 6, 9),
  (1, 7, 6, 10),
  (1, 7, 6, 12)
]

def keysAtPart12 : Array (Key) := #[
  (1, 7, 6, 13),
  (1, 7, 9, 10),
  (1, 7, 9, 11),
  (1, 7, 10, 11),
  (1, 7, 10, 12),
  (1, 7, 10, 13),
  (1, 7, 11, 12),
  (1, 7, 11, 13),
  (1, 8, 3, 6),
  (1, 8, 3, 11),
  (1, 8, 4, 5),
  (1, 8, 4, 6),
  (1, 8, 4, 9),
  (1, 8, 4, 10),
  (1, 8, 4, 11),
  (1, 8, 4, 12),
  (1, 8, 5, 6),
  (1, 8, 5, 10),
  (1, 8, 5, 11),
  (1, 8, 6, 9)
]

def keysAtPart13 : Array (Key) := #[
  (1, 8, 6, 10),
  (1, 8, 6, 11),
  (1, 8, 6, 12),
  (1, 8, 6, 13),
  (1, 8, 9, 10),
  (1, 8, 9, 11),
  (1, 8, 10, 11),
  (1, 8, 10, 12),
  (1, 8, 10, 13),
  (1, 8, 11, 12),
  (1, 8, 11, 13),
  (1, 9, 0, 4),
  (1, 9, 0, 5),
  (1, 9, 0, 6),
  (1, 9, 0, 7),
  (1, 9, 0, 8),
  (1, 9, 0, 10),
  (1, 9, 0, 12),
  (1, 9, 0, 13),
  (1, 9, 4, 5)
]

def keysAtPart14 : Array (Key) := #[
  (1, 9, 4, 7),
  (1, 9, 4, 8),
  (1, 9, 4, 12),
  (1, 9, 4, 13),
  (1, 9, 5, 6),
  (1, 9, 5, 7),
  (1, 9, 5, 8),
  (1, 9, 5, 10),
  (1, 9, 5, 12),
  (1, 9, 5, 13),
  (1, 9, 6, 7),
  (1, 9, 6, 8),
  (1, 9, 7, 8),
  (1, 9, 7, 10),
  (1, 9, 7, 12),
  (1, 9, 7, 13),
  (1, 9, 8, 10),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 10, 12)
]

def keysAtPart15 : Array (Key) := #[
  (1, 9, 10, 13),
  (1, 9, 12, 13),
  (1, 10, 0, 1),
  (1, 10, 0, 6),
  (1, 10, 0, 9),
  (1, 10, 0, 12),
  (1, 10, 1, 5),
  (1, 10, 1, 7),
  (1, 10, 1, 8),
  (1, 10, 1, 12),
  (1, 10, 1, 13),
  (1, 10, 5, 6),
  (1, 10, 5, 9),
  (1, 10, 5, 12),
  (1, 10, 6, 7),
  (1, 10, 6, 8),
  (1, 10, 6, 12),
  (1, 10, 6, 13),
  (1, 10, 7, 9),
  (1, 10, 7, 12)
]

def keysAtPart16 : Array (Key) := #[
  (1, 10, 8, 9),
  (1, 10, 8, 12),
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 12, 13),
  (1, 12, 0, 1),
  (1, 12, 0, 2),
  (1, 12, 0, 3),
  (1, 12, 0, 4),
  (1, 12, 0, 7),
  (1, 12, 0, 8),
  (1, 12, 0, 9),
  (1, 12, 0, 10),
  (1, 12, 0, 11),
  (1, 12, 1, 2),
  (1, 12, 1, 4),
  (1, 12, 1, 7),
  (1, 12, 1, 8),
  (1, 12, 1, 10),
  (1, 12, 1, 11)
]

def keysAtPart17 : Array (Key) := #[
  (1, 12, 2, 7),
  (1, 12, 2, 9),
  (1, 12, 2, 11),
  (1, 12, 3, 11),
  (1, 12, 4, 7),
  (1, 12, 4, 9),
  (1, 12, 4, 11),
  (1, 12, 7, 8),
  (1, 12, 7, 9),
  (1, 12, 7, 10),
  (1, 12, 7, 11),
  (1, 12, 8, 9),
  (1, 12, 8, 11),
  (1, 12, 9, 10),
  (1, 12, 9, 11),
  (1, 12, 10, 11),
  (1, 13, 1, 2),
  (1, 13, 1, 4),
  (1, 13, 1, 7),
  (1, 13, 1, 8)
]

def keysAtPart18 : Array (Key) := #[
  (1, 13, 1, 10),
  (1, 13, 1, 11),
  (1, 13, 2, 4),
  (1, 13, 2, 7),
  (1, 13, 2, 8),
  (1, 13, 2, 9),
  (1, 13, 2, 11),
  (1, 13, 3, 11),
  (1, 13, 4, 7),
  (1, 13, 4, 8),
  (1, 13, 4, 9),
  (1, 13, 4, 11),
  (1, 13, 7, 8),
  (1, 13, 7, 9),
  (1, 13, 7, 10),
  (1, 13, 7, 11),
  (1, 13, 8, 9),
  (1, 13, 8, 10),
  (1, 13, 8, 11),
  (1, 13, 9, 10)
]

def keysAtPart19 : Array (Key) := #[
  (1, 13, 9, 11),
  (1, 13, 10, 11),
  (1, 13, 11, 12),
  (2, 12969, 0, 0),
  (2, 13225, 0, 0),
  (2, 12842, 0, 0),
  (2, 12843, 0, 0),
  (2, 1983, 0, 0),
  (2, 14303, 0, 0),
  (2, 8875, 0, 0),
  (2, 1951, 0, 0),
  (2, 4651, 0, 0),
  (2, 12729, 0, 0),
  (2, 9133, 0, 0),
  (2, 10141, 0, 0),
  (2, 1626, 0, 0),
  (2, 1630, 0, 0),
  (2, 602, 0, 0),
  (2, 14249, 0, 0),
  (2, 12329, 0, 0)
]

def keysAtPart20 : Array (Key) := #[
  (2, 5564, 0, 0),
  (2, 12717, 0, 0),
  (2, 5565, 0, 0),
  (2, 13886, 0, 0),
  (2, 12970, 0, 0),
  (2, 12715, 0, 0),
  (2, 13753, 0, 0),
  (2, 13226, 0, 0),
  (2, 13501, 0, 0),
  (2, 10207, 0, 0),
  (2, 1822, 0, 0),
  (2, 1436, 0, 0),
  (2, 536, 0, 0),
  (2, 13497, 0, 0),
  (2, 1566, 0, 0),
  (2, 1308, 0, 0),
  (2, 13373, 0, 0),
  (2, 13613, 0, 0),
  (2, 12841, 0, 0),
  (2, 2015, 0, 0)
]

def keysAtPart21 : Array (Key) := #[
  (2, 13756, 0, 0),
  (2, 14126, 0, 0),
  (2, 13993, 0, 0),
  (2, 4650, 0, 0),
  (2, 13098, 0, 0),
  (2, 5722, 0, 0),
  (2, 40, 0, 0),
  (2, 682, 0, 0),
  (2, 1469, 0, 0),
  (2, 14239, 0, 0),
  (2, 14237, 0, 0),
  (2, 1981, 0, 0),
  (2, 13725, 0, 0),
  (2, 4698, 0, 0),
  (2, 9145, 0, 0),
  (2, 10169, 0, 0),
  (2, 8621, 0, 0),
  (2, 4778, 0, 0),
  (2, 5950, 0, 0),
  (2, 5436, 0, 0)
]

def keysAtPart22 : Array (Key) := #[
  (2, 13721, 0, 0),
  (2, 13368, 0, 0),
  (2, 13230, 0, 0),
  (2, 14270, 0, 0),
  (2, 14142, 0, 0),
  (2, 1977, 0, 0),
  (2, 13918, 0, 0),
  (2, 1594, 0, 0),
  (2, 13404, 0, 0),
  (2, 1084, 0, 0),
  (2, 9385, 0, 0),
  (2, 9692, 0, 0),
  (2, 6111, 0, 0),
  (2, 9308, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 220 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 160 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0))) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))))) else (if i < 340 then (if i < 280 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0))) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0)))) else (if i < 400 then (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0))) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else keysAtPart22[i-440]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(401, 252), (420, 260), (271, 0)],
  [(190, 175), (198, 179), (204, 187), (205, 193), (206, 195), (386, 0)],
  [(455, 183), (386, 192), (187, 173), (196, 177), (208, 185), (212, 189), (387, 166), (160, 145), (172, 149), (179, 157), (184, 161), (389, 0)],
  [(145, 141), (153, 143), (159, 145), (166, 147), (171, 149), (174, 155), (178, 157), (181, 159), (183, 161), (185, 167), (388, 0)],
  [(403, 380), (364, 369), (369, 373), (377, 385), (424, 0)],
  [(12, 7), (23, 11), (34, 19), (38, 25), (39, 27), (404, 0)],
  [(4, 5), (16, 9), (25, 13), (29, 17), (33, 21), (34, 23), (418, 0)],
  [(460, 19), (9, 7), (20, 11), (24, 17), (27, 25), (28, 27), (407, 0)],
  [(460, 19), (7, 5), (19, 9), (28, 13), (32, 17), (37, 21), (39, 23), (399, 0)],
  [(460, 19), (462, 27), (1, 5), (8, 7), (13, 11), (15, 17), (18, 25), (442, 0)],
  [(460, 19), (462, 27), (463, 9), (399, 20), (11, 7), (22, 11), (36, 25), (442, 0)],
  [(460, 19), (462, 27), (464, 4), (0, 7), (2, 11), (6, 25), (407, 0)],
  [(396, 236), (262, 249), (263, 251), (403, 0)],
  [(66, 59), (67, 65), (69, 69), (70, 75), (395, 0)],
  [(253, 233), (260, 237), (266, 247), (398, 0)],
  [(302, 281), (306, 291), (307, 295), (308, 297), (309, 305), (310, 307), (392, 0)],
  [(310, 283), (317, 293), (323, 299), (397, 0)],
  [(304, 281), (312, 291), (318, 295), (320, 297), (322, 305), (323, 307), (392, 0)],
  [(469, 283), (471, 299), (470, 307), (397, 292), (303, 281), (311, 291), (314, 295), (315, 297), (316, 305), (392, 0)],
  [(472, 246), (249, 231), (254, 233), (396, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(473, 242), (252, 233), (265, 247), (384, 0)],
  [(77, 59), (84, 65), (94, 69), (100, 75), (395, 0)],
  [(395, 68), (475, 83), (85, 67), (93, 81), (441, 0)],
  [(67, 57), (78, 67), (80, 71), (81, 73), (82, 75), (83, 81), (84, 83), (468, 0)],
  [(66, 57), (72, 65), (73, 67), (74, 71), (75, 73), (76, 81), (77, 83), (406, 0)],
  [(475, 83), (474, 244), (264, 243), (477, 65), (478, 59), (476, 74), (88, 67), (99, 81), (441, 0)],
  [(248, 231), (251, 233), (256, 235), (259, 243), (260, 245), (466, 0)],
  [(104, 113), (117, 117), (122, 127), (123, 129), (124, 133), (125, 137), (126, 139), (480, 237), (474, 244), (479, 246), (266, 0)],
  [(70, 57), (82, 65), (88, 67), (95, 71), (97, 73), (99, 81), (100, 83), (406, 0)],
  [(455, 183), (186, 173), (189, 175), (195, 177), (199, 185), (200, 187), (201, 189), (390, 0)],
  [(455, 183), (457, 163), (483, 179), (456, 194), (188, 173), (197, 177), (209, 185), (213, 189), (390, 0)],
  [(272, 253), (279, 261), (285, 267), (286, 269), (287, 273), (288, 277), (289, 279), (432, 0)],
  [(276, 253), (287, 263), (293, 267), (296, 269), (299, 277), (300, 279), (401, 0)],
  [(486, 273), (109, 115), (119, 131), (411, 0)],
  [(111, 127), (112, 129), (395, 0)],
  [(486, 273), (487, 117), (488, 115), (411, 130), (128, 127), (131, 129), (395, 0)],
  [(457, 163), (486, 273), (140, 141), (147, 143), (156, 155), (157, 157), (158, 159), (160, 167), (449, 0)],
  [(250, 233), (256, 237), (257, 245), (258, 247), (384, 0)],
  [(491, 235), (68, 57), (86, 71), (87, 73), (89, 81), (90, 83), (440, 0)],
  [(457, 163), (139, 141), (147, 145), (150, 155), (151, 157), (154, 167), (447, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(356, 369), (357, 373), (358, 379), (359, 381), (360, 385), (361, 387), (385, 0)],
  [(255, 233), (262, 237), (267, 245), (269, 247), (384, 0)],
  [(457, 163), (495, 249), (71, 57), (96, 71), (98, 73), (445, 0)],
  [(460, 19), (0, 5), (8, 9), (9, 13), (10, 17), (11, 21), (12, 23), (399, 0)],
  [(460, 19), (462, 27), (497, 7), (5, 5), (17, 9), (23, 11), (30, 17), (35, 21), (38, 25), (443, 0)],
  [(460, 19), (462, 27), (497, 7), (498, 23), (399, 12), (20, 11), (27, 25), (443, 0)],
  [(365, 369), (370, 373), (373, 379), (376, 381), (379, 385), (380, 387), (385, 0)],
  [(486, 273), (494, 367), (500, 383), (271, 261), (272, 263), (274, 267), (275, 269), (277, 277), (278, 279), (420, 0)],
  [(460, 19), (486, 273), (498, 23), (501, 253), (416, 12), (3, 5), (14, 9), (26, 21), (499, 0)],
  [(491, 235), (495, 249), (249, 231), (254, 233), (265, 243), (266, 245), (270, 251), (403, 0)],
  [(491, 235), (495, 249), (503, 247), (384, 236), (248, 231), (259, 243), (263, 251), (403, 0)],
  [(457, 163), (460, 19), (497, 7), (447, 154), (168, 149), (173, 161), (427, 0)],
  [(486, 273), (218, 209), (220, 219), (408, 0)],
  [(218, 201), (224, 203), (234, 207), (237, 215), (238, 217), (239, 221), (240, 223), (421, 0)],
  [(219, 201), (229, 205), (237, 209), (241, 217), (242, 219), (383, 0)],
  [(486, 273), (494, 367), (500, 383), (508, 215), (501, 253), (454, 268), (408, 260), (281, 0)],
  [(460, 19), (486, 273), (498, 23), (501, 253), (509, 266), (280, 261), (292, 269), (502, 16), (15, 9), (24, 13), (417, 0)],
  [(457, 163), (460, 19), (497, 7), (143, 141), (158, 145), (170, 149), (176, 157), (180, 161), (182, 167), (427, 0)],
  [(457, 163), (460, 19), (486, 273), (497, 7), (511, 159), (490, 145), (428, 142), (139, 141), (149, 149), (151, 157), (152, 161), (427, 0)],
  [(106, 113), (119, 117), (128, 127), (131, 129), (135, 137), (136, 139), (395, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(73, 59), (85, 69), (88, 75), (492, 114), (111, 127), (112, 129), (115, 137), (116, 139), (395, 0)],
  [(486, 273), (103, 113), (109, 115), (117, 125), (119, 131), (120, 137), (121, 139), (411, 0)],
  [(457, 163), (495, 249), (71, 57), (83, 65), (89, 67), (96, 71), (98, 73), (99, 75), (101, 83), (435, 0)],
  [(489, 136), (515, 117), (129, 127), (132, 129), (425, 0)],
  [(2, 5), (13, 9), (21, 17), (22, 21), (499, 0)],
  [(325, 337), (334, 341), (335, 345), (336, 351), (337, 353), (338, 357), (339, 359), (423, 0)],
  [(457, 163), (486, 273), (519, 339), (511, 159), (512, 166), (402, 276), (172, 149), (184, 161), (301, 279), (436, 0)],
  [(111, 127), (112, 129), (114, 133), (116, 139), (384, 232), (472, 242), (252, 0)],
  [(252, 233), (259, 237), (264, 245), (265, 247), (384, 0)],
  [(522, 243), (102, 113), (109, 117), (110, 125), (111, 127), (112, 129), (113, 131), (115, 137), (116, 139), (478, 59), (482, 75), (521, 244), (467, 57), (475, 83), (253, 233), (477, 65), (395, 68), (514, 67), (91, 71), (92, 73), (93, 81), (398, 0)],
  [(522, 243), (248, 231), (251, 233), (260, 245), (414, 0)],
  [(522, 243), (102, 113), (110, 125), (111, 127), (112, 129), (115, 137), (116, 139), (524, 237), (523, 246), (249, 231), (254, 233), (266, 245), (396, 0)],
  [(522, 243), (69, 57), (79, 65), (85, 67), (91, 71), (92, 73), (93, 81), (94, 83), (406, 0)],
  [(494, 367), (500, 383), (366, 369), (367, 371), (371, 373), (375, 379), (378, 381), (381, 385), (419, 0)],
  [(331, 337), (341, 341), (345, 345), (348, 351), (351, 353), (353, 357), (354, 359), (423, 0)],
  [(251, 233), (260, 245), (504, 0)],
  [(522, 243), (526, 69), (478, 59), (482, 75), (425, 0)],
  [(491, 235), (495, 249), (508, 215), (522, 243), (216, 203), (217, 207), (221, 221), (222, 223), (458, 0)],
  [(508, 215), (220, 201), (226, 203), (231, 205), (236, 207), (243, 217), (246, 221), (247, 223), (444, 0)],
  [(508, 215), (66, 57), (72, 65), (73, 67), (74, 71), (76, 81), (77, 83), (413, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(508, 215), (70, 57), (82, 65), (88, 67), (95, 71), (99, 81), (100, 83), (413, 0)],
  [(508, 215), (515, 117), (518, 11), (511, 159), (530, 246), (249, 231), (254, 233), (266, 245), (270, 251), (531, 201), (532, 219), (533, 59), (534, 75), (425, 68), (69, 57), (85, 67), (91, 71), (94, 83), (413, 0)],
  [(457, 163), (508, 215), (518, 11), (504, 380), (531, 201), (532, 219), (511, 159), (364, 369), (369, 373), (377, 385), (450, 204), (223, 203), (227, 207), (233, 223), (424, 0)],
  [(535, 80), (71, 57), (89, 67), (96, 71), (101, 83), (516, 246), (249, 231), (254, 233), (266, 245), (270, 251), (531, 201), (532, 219), (536, 220), (232, 205), (244, 217), (383, 0)],
  [(221, 201), (232, 205), (239, 209), (244, 217), (246, 219), (383, 0)],
  [(491, 235), (495, 249), (508, 215), (522, 243), (538, 221), (225, 203), (235, 207), (245, 223), (458, 0)],
  [(508, 215), (538, 221), (504, 380), (384, 236), (369, 373), (248, 231), (263, 251), (539, 217), (383, 204), (223, 203), (227, 207), (233, 223), (421, 0)],
  [(525, 115), (490, 262), (285, 267), (286, 269), (485, 130), (513, 0)],
  [(486, 273), (508, 215), (275, 253), (281, 261), (286, 263), (292, 267), (297, 277), (298, 279), (408, 0)],
  [(486, 273), (525, 115), (103, 113), (117, 125), (118, 127), (119, 131), (120, 137), (121, 139), (415, 0)],
  [(167, 147), (172, 149), (184, 161), (530, 0)],
  [(285, 263), (294, 277), (295, 279), (510, 0)],
  [(154, 143), (516, 81), (544, 0)],
  [(460, 19), (462, 27), (497, 7), (363, 369), (368, 373), (372, 381), (374, 385), (375, 387), (459, 23), (461, 13), (518, 11), (465, 16), (404, 24), (31, 0)],
  [(547, 379), (248, 231), (251, 233), (260, 245), (261, 247), (263, 251), (529, 380), (531, 201), (532, 219), (369, 373), (540, 208), (507, 0)],
  [(486, 273), (525, 115), (105, 113), (123, 125), (127, 127), (131, 131), (132, 137), (133, 139), (415, 0)],
  [(522, 243), (124, 133), (125, 137), (526, 69), (478, 59), (482, 75), (472, 244), (395, 64), (477, 0)],
  [(486, 273), (522, 243), (525, 115), (526, 69), (543, 117), (549, 129), (478, 59), (482, 75), (550, 125), (395, 64), (411, 130), (477, 245), (134, 133), (472, 0)],
  [(508, 215), (538, 221), (547, 379), (507, 209), (422, 204), (223, 203), (227, 207), (230, 217), (233, 223), (421, 0)],
  [(67, 57), (78, 67), (80, 71), (82, 75), (83, 81), (84, 83), (552, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(519, 339), (522, 243), (525, 115), (528, 355), (526, 69), (515, 117), (511, 159), (478, 59), (482, 75), (513, 131), (541, 145), (485, 263), (492, 67), (512, 166), (493, 143), (167, 147), (172, 149), (184, 161), (516, 81), (520, 358), (333, 337), (342, 341), (343, 343), (346, 345), (350, 351), (352, 353), (355, 357), (409, 136), (107, 113), (138, 139), (517, 0)],
  [(508, 215), (538, 221), (547, 379), (220, 201), (226, 203), (236, 207), (243, 217), (247, 223), (421, 0)],
  [(271, 253), (279, 263), (280, 267), (281, 269), (282, 277), (283, 279), (401, 0)],
  [(308, 283), (315, 293), (320, 299), (321, 305), (433, 0)],
  [(522, 243), (557, 297), (469, 283), (471, 299), (433, 292), (303, 281), (311, 291), (314, 295), (317, 307), (392, 0)],
  [(457, 163), (495, 249), (519, 339), (522, 243), (528, 355), (556, 261), (511, 159), (490, 145), (512, 166), (515, 117), (549, 129), (554, 64), (154, 143), (167, 147), (172, 149), (184, 161), (477, 245), (520, 358), (471, 299), (333, 337), (342, 341), (343, 343), (346, 345), (350, 351), (352, 353), (355, 357), (409, 136), (107, 113), (129, 127), (135, 131), (137, 133), (138, 139), (557, 297), (558, 304), (305, 281), (313, 291), (319, 295), (324, 307), (434, 0)],
  [(494, 367), (500, 383), (522, 243), (525, 115), (547, 379), (556, 261), (362, 369), (369, 381), (371, 387), (515, 117), (549, 129), (481, 125), (501, 253), (503, 247), (518, 11), (529, 237), (554, 64), (559, 262), (477, 245), (485, 130), (471, 299), (106, 113), (128, 127), (134, 133), (135, 137), (136, 139), (412, 0)],
  [(460, 19), (2, 5), (13, 9), (20, 13), (21, 17), (22, 21), (23, 23), (399, 0)],
  [(522, 243), (134, 133), (135, 137), (472, 0)],
  [(457, 163), (486, 273), (556, 261), (144, 141), (152, 143), (173, 155), (177, 157), (180, 159), (184, 167), (449, 0)],
  [(457, 163), (460, 19), (486, 273), (497, 7), (556, 261), (561, 11), (563, 161), (490, 145), (511, 159), (427, 148), (449, 154), (168, 0)],
  [(457, 163), (495, 249), (305, 281), (313, 291), (319, 295), (321, 297), (322, 299), (324, 307), (434, 0)],
  [(508, 215), (218, 201), (224, 203), (228, 205), (238, 217), (410, 0)],
  [(486, 273), (508, 215), (525, 115), (556, 261), (527, 387), (566, 209), (485, 263), (415, 268), (292, 267), (297, 277), (298, 279), (542, 218), (506, 201), (226, 203), (231, 205), (243, 217), (410, 0)],
  [(140, 145), (141, 147), (142, 149), (143, 159), (144, 161), (562, 131), (565, 305), (558, 0)],
  [(141, 141), (148, 143), (163, 157), (167, 167), (564, 0)],
  [(457, 163), (486, 273), (525, 115), (556, 261), (561, 11), (562, 131), (511, 159), (485, 263), (490, 145), (563, 161), (569, 147), (565, 305), (558, 148), (168, 155), (169, 157), (172, 167), (449, 0)],
  [(457, 163), (460, 19), (497, 7), (561, 11), (570, 142), (147, 145), (149, 149), (151, 157), (152, 161), (154, 167), (427, 0)],
  [(562, 131), (567, 136), (137, 133), (571, 140), (139, 143), (568, 0)],
  [(522, 243), (525, 115), (556, 261), (561, 11), (526, 69), (572, 244), (478, 59), (482, 75), (511, 159), (268, 251), (477, 65), (395, 136), (541, 145), (135, 131), (546, 167), (485, 263), (492, 67), (563, 161), (569, 147), (493, 143), (496, 81), (425, 148), (142, 141), (169, 157), (505, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(142, 141), (149, 143), (169, 157), (172, 167), (564, 0)],
  [(508, 215), (538, 221), (547, 379), (218, 201), (224, 203), (228, 205), (234, 207), (238, 217), (240, 223), (444, 0)],
  [(508, 215), (538, 221), (547, 379), (220, 201), (226, 203), (231, 205), (236, 207), (243, 217), (247, 223), (444, 0)],
  [(460, 19), (486, 273), (15, 9), (24, 13), (30, 23), (417, 0)],
  [(519, 339), (528, 355), (333, 337), (342, 341), (343, 343), (346, 345), (350, 351), (352, 353), (355, 357), (409, 0)],
  [(460, 19), (497, 7), (561, 11), (329, 337), (340, 341), (344, 345), (347, 353), (349, 357), (350, 359), (437, 0)],
  [(457, 163), (40, 29), (50, 45), (393, 0)],
  [(455, 183), (49, 37), (56, 41), (59, 49), (60, 51), (405, 0)],
  [(525, 115), (43, 29), (47, 35), (51, 37), (60, 43), (62, 45), (63, 49), (65, 55), (394, 0)],
  [(455, 183), (457, 163), (405, 192), (456, 186), (210, 0)],
  [(583, 194), (211, 187), (215, 193), (391, 0)],
  [(457, 163), (191, 175), (199, 179), (207, 187), (209, 195), (456, 0)],
  [(460, 19), (6, 5), (18, 9), (27, 13), (31, 17), (36, 21), (38, 23), (399, 0)],
  [(528, 355), (556, 261), (561, 11), (273, 253), (284, 263), (290, 267), (291, 269), (520, 0)],
  [(528, 355), (556, 261), (561, 11), (278, 253), (289, 263), (295, 267), (298, 269), (520, 0)],
  [(522, 243), (104, 113), (117, 117), (122, 127), (123, 129), (125, 137), (126, 139), (527, 387), (548, 237), (550, 246), (249, 231), (254, 233), (266, 245), (396, 0)],
  [(455, 183), (457, 163), (486, 273), (519, 339), (525, 115), (528, 355), (556, 261), (561, 11), (585, 185), (578, 359), (589, 125), (456, 194), (549, 129), (484, 138), (188, 173), (197, 177), (213, 189), (214, 191), (215, 193), (108, 113), (130, 127), (136, 131), (387, 166), (485, 263), (154, 143), (520, 252), (587, 265), (588, 279), (277, 277), (400, 336), (326, 341), (327, 343), (328, 345), (332, 357), (453, 0)],
  [(457, 163), (486, 273), (519, 339), (528, 355), (556, 261), (586, 25), (578, 359), (590, 266), (456, 194), (579, 351), (285, 263), (294, 277), (215, 193), (439, 336), (326, 341), (328, 345), (330, 353), (332, 357), (391, 0)],
  [(457, 163), (326, 341), (328, 345), (329, 351), (330, 353), (332, 357), (333, 359), (456, 194), (391, 192), (215, 0)],
  [(455, 183), (457, 163), (486, 273), (519, 339), (525, 115), (528, 355), (556, 261), (561, 11), (585, 185), (586, 25), (591, 136), (592, 337), (456, 194), (579, 351), (125, 125), (135, 131), (188, 173), (197, 177), (213, 189), (485, 263), (387, 166), (439, 276), (154, 143), (277, 253), (294, 267), (520, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(494, 367), (500, 383), (547, 379), (561, 11), (366, 369), (367, 371), (371, 373), (378, 381), (381, 385), (382, 389), (511, 159), (452, 0)],
  [(575, 209), (576, 219), (542, 0)],
  [(508, 215), (538, 221), (586, 25), (218, 201), (224, 203), (228, 205), (234, 207), (238, 217), (579, 351), (438, 0)],
  [(486, 273), (508, 215), (538, 221), (556, 261), (586, 25), (592, 337), (593, 268), (579, 351), (596, 209), (275, 253), (286, 263), (292, 267), (297, 277), (298, 279), (408, 218), (506, 201), (226, 203), (231, 205), (236, 207), (243, 217), (438, 0)],
  [(455, 183), (457, 163), (547, 379), (556, 261), (585, 185), (597, 358), (456, 194), (578, 136), (188, 173), (197, 177), (213, 189), (107, 113), (120, 117), (125, 125), (129, 127), (132, 129), (138, 139), (387, 166), (146, 141), (154, 143), (160, 145), (167, 147), (172, 149), (175, 155), (179, 157), (184, 161), (594, 387), (501, 253), (548, 237), (575, 209), (576, 219), (595, 269), (573, 246), (545, 267), (249, 231), (254, 233), (266, 245), (270, 251), (537, 64), (560, 373), (531, 201), (553, 0)],
  [(547, 379), (556, 261), (146, 141), (154, 143), (160, 145), (167, 147), (172, 149), (175, 155), (179, 157), (184, 161), (560, 373), (549, 129), (594, 387), (548, 237), (555, 219), (537, 64), (553, 0)],
  [(495, 249), (522, 243), (561, 11), (249, 231), (254, 233), (261, 237), (266, 245), (270, 251), (511, 159), (446, 0)],
  [(457, 163), (460, 19), (497, 7), (561, 11), (139, 141), (147, 145), (149, 149), (151, 157), (152, 161), (154, 167), (427, 0)],
  [(486, 273), (508, 215), (538, 221), (556, 261), (586, 25), (596, 209), (506, 201), (579, 351), (408, 218), (226, 203), (231, 205), (236, 207), (243, 217), (438, 0)],
  [(457, 163), (601, 143), (141, 141), (155, 145), (161, 149), (162, 155), (163, 157), (164, 159), (165, 161), (167, 167), (426, 0)],
  [(525, 115), (585, 185), (582, 51), (583, 40), (41, 29), (45, 35), (57, 45), (58, 55), (394, 0)],
  [(457, 163), (601, 143), (42, 29), (46, 35), (53, 39), (59, 43), (61, 45), (64, 55), (393, 0)],
  [(601, 143), (603, 147), (104, 113), (117, 117), (122, 127), (123, 129), (125, 137), (126, 139), (600, 247), (527, 387), (550, 236), (548, 0)],
  [(455, 183), (585, 185), (186, 173), (189, 175), (195, 177), (200, 187), (201, 189), (202, 193), (203, 195), (429, 0)],
  [(601, 143), (44, 35), (48, 39), (49, 43), (52, 55), (580, 0)],
  [(455, 183), (585, 185), (50, 37), (57, 41), (61, 49), (62, 51), (405, 0)],
  [(455, 183), (585, 185), (40, 37), (41, 41), (42, 49), (43, 51), (405, 0)],
  [(457, 163), (525, 115), (601, 143), (607, 179), (597, 186), (210, 193), (211, 195), (609, 45), (610, 29), (430, 52), (431, 38), (54, 0)],
  [(457, 163), (525, 115), (601, 143), (430, 52), (431, 38), (54, 0)],
  [(455, 183), (457, 163), (486, 273), (525, 115), (556, 261), (561, 11), (585, 185), (601, 143), (603, 147), (107, 113), (125, 125), (129, 127), (132, 129), (135, 131), (511, 159), (587, 265), (588, 279), (607, 179), (485, 263), (448, 276), (277, 253), (294, 267), (297, 269), (428, 0)]
]

def hintsAtPart8 : Array (List (ℕ × ℕ)) := #[
  [(528, 355), (556, 261), (561, 11), (601, 143), (277, 253), (288, 263), (294, 267), (297, 269), (520, 0)],
  [(455, 183), (486, 273), (525, 115), (528, 355), (556, 261), (561, 11), (585, 185), (601, 143), (614, 277), (520, 268), (587, 265), (588, 279), (595, 386), (602, 336), (527, 138), (326, 341), (327, 343), (328, 345), (332, 357), (108, 113), (130, 127), (133, 129), (136, 131), (453, 0)],
  [(486, 273), (519, 339), (525, 115), (528, 355), (556, 261), (586, 25), (601, 143), (614, 277), (615, 252), (579, 351), (587, 265), (588, 279), (275, 269), (501, 386), (400, 336), (527, 138), (326, 341), (327, 343), (328, 345), (330, 353), (332, 357), (108, 113), (136, 131), (451, 0)],
  [(455, 183), (486, 273), (525, 115), (556, 261), (585, 185), (601, 143), (603, 147), (189, 179), (192, 187), (193, 191), (194, 193), (563, 161), (574, 149), (614, 277), (587, 265), (588, 279), (613, 137), (616, 266), (274, 253), (292, 269), (549, 129), (577, 17), (502, 386), (527, 138), (108, 113), (130, 127), (136, 131), (448, 0)],
  [(585, 185), (44, 37), (45, 41), (46, 49), (47, 51), (583, 0)],
  [(457, 163), (585, 185), (601, 143), (563, 161), (574, 149), (617, 175), (605, 49), (606, 125), (608, 37), (607, 179), (597, 186), (210, 193), (211, 195), (581, 43), (609, 45), (610, 29), (618, 35), (431, 38), (611, 54), (55, 0)],
  [(486, 273), (522, 243), (525, 115), (556, 261), (601, 143), (614, 277), (619, 262), (588, 279), (272, 253), (285, 267), (286, 269), (549, 129), (589, 125), (432, 130), (106, 113), (128, 127), (135, 137), (136, 139), (524, 237), (551, 246), (249, 231), (254, 233), (266, 245), (396, 0)],
  [(457, 163), (585, 185), (601, 143), (192, 175), (200, 179), (210, 193), (211, 195), (581, 43), (609, 45), (610, 29), (618, 35), (431, 38), (612, 54), (55, 0)],
  [(455, 183), (486, 273), (525, 115), (556, 261), (585, 185), (603, 147), (272, 263), (273, 265), (274, 267), (275, 269), (277, 277), (278, 279), (620, 358), (563, 161), (574, 149), (549, 129), (589, 125), (578, 136), (605, 49), (608, 37), (607, 179), (107, 113), (129, 127), (135, 131), (621, 187), (448, 190), (598, 174), (193, 0)],
  [(556, 261), (561, 11), (273, 253), (284, 263), (290, 267), (291, 269), (512, 0)],
  [(556, 261), (561, 11), (278, 253), (289, 263), (295, 267), (298, 269), (512, 0)],
  [(455, 183), (457, 163), (486, 273), (525, 115), (556, 261), (561, 11), (585, 185), (601, 143), (603, 147), (563, 161), (574, 149), (623, 265), (624, 279), (490, 145), (511, 159), (605, 49), (608, 37), (606, 125), (619, 358), (607, 179), (621, 187), (578, 136), (598, 174), (107, 113), (129, 127), (132, 129), (135, 131), (193, 191), (448, 276), (294, 267), (297, 269), (428, 0)],
  [(486, 273), (522, 243), (525, 115), (556, 261), (624, 279), (625, 262), (285, 267), (286, 269), (288, 277), (549, 129), (589, 125), (432, 130), (106, 113), (128, 127), (135, 137), (136, 139), (524, 237), (551, 246), (249, 231), (254, 233), (266, 245), (396, 0)],
  [(556, 261), (626, 252), (272, 263), (622, 144), (490, 0)],
  [(189, 179), (192, 187), (193, 191), (194, 193), (578, 359), (616, 0)],
  [(585, 185), (601, 143), (603, 147), (627, 166), (272, 263), (274, 267), (275, 269), (501, 386), (146, 141), (160, 145), (172, 149), (175, 155), (179, 157), (184, 161), (589, 125), (594, 138), (605, 49), (608, 37), (607, 179), (138, 137), (628, 175), (590, 186), (210, 193), (211, 195), (581, 43), (604, 0)],
  [(528, 355), (556, 261), (561, 11), (585, 185), (586, 25), (601, 143), (629, 253), (578, 359), (563, 161), (574, 149), (628, 175), (579, 351), (520, 268), (588, 279), (614, 277), (605, 49), (608, 37), (595, 386), (602, 336), (527, 138), (326, 341), (328, 345), (330, 353), (332, 357), (126, 125), (582, 51), (607, 179), (584, 40), (592, 186), (56, 43), (211, 195), (604, 0)],
  [(547, 379), (556, 261), (601, 143), (603, 147), (627, 166), (629, 253), (563, 161), (574, 149), (630, 136), (490, 145), (146, 141), (175, 155), (179, 157), (107, 113), (120, 117), (125, 125), (129, 127), (132, 129), (138, 139), (594, 387), (548, 237), (575, 209), (595, 269), (573, 246), (599, 200), (249, 231), (254, 233), (266, 245), (270, 251), (531, 0)],
  [(585, 185), (627, 166), (607, 179), (172, 149), (184, 161), (598, 186), (605, 49), (608, 37), (210, 193), (211, 195), (581, 43), (604, 0)],
  [(455, 183), (486, 273), (519, 339), (525, 115), (528, 355), (556, 261), (585, 185), (586, 25), (601, 143), (603, 147), (627, 166), (629, 253), (563, 161), (574, 149), (631, 266), (490, 145), (579, 351), (146, 141), (175, 155), (179, 157), (290, 265), (292, 269), (294, 277), (295, 279), (549, 129), (577, 17), (502, 386), (594, 138), (108, 113), (126, 125), (130, 127), (136, 131), (138, 137), (607, 179), (578, 359), (439, 336), (326, 341), (327, 343), (328, 345), (330, 353), (332, 357), (632, 174), (192, 187), (193, 191), (194, 193), (453, 0)]
]

def hintsAtPart9 : Array (List (ℕ × ℕ)) := #[
  [(486, 273), (522, 243), (525, 115), (556, 261), (629, 253), (633, 262), (285, 267), (286, 269), (288, 277), (289, 279), (549, 129), (589, 125), (432, 130), (106, 113), (128, 127), (135, 137), (136, 139), (524, 237), (551, 246), (249, 231), (254, 233), (266, 245), (396, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 554 then (if i < 494 then (if i < 474 then hintsAtPart0[i-454]?.getD [] else hintsAtPart1[i-474]?.getD []) else (if i < 514 then hintsAtPart2[i-494]?.getD [] else (if i < 534 then hintsAtPart3[i-514]?.getD [] else hintsAtPart4[i-534]?.getD []))) else (if i < 594 then (if i < 574 then hintsAtPart5[i-554]?.getD [] else hintsAtPart6[i-574]?.getD []) else (if i < 614 then hintsAtPart7[i-594]?.getD [] else (if i < 634 then hintsAtPart8[i-614]?.getD [] else hintsAtPart9[i-634]?.getD []))))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (454+i)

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
theorem allSeedsChunk448 : (List.range' 448 6).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 454) : testSeed i = true := by
  have partition : List.range 454 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 6) := by decide +kernel
  have all : (List.range 454).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448]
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
theorem allRupChunk168 : (List.range' 168 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk180 : (List.range' 180 1).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 181) : testRup i = true := by
  have partition : List.range 181 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 12) ++ (List.range' 156 12) ++ (List.range' 168 12) ++ (List.range' 180 1) := by decide +kernel
  have all : (List.range 181).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144, allRupChunk156, allRupChunk168, allRupChunk180]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 454 634 allSeeds
  · intro j lo hi
    have check := allRup (j-454) (by omega)
    have e : 454+(j-454) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29946_aux

theorem PEqualNP.Outside.L_lib_29946 :
    let N : List (List ℕ) := [[1, 7], [2, 9], [3, 10], [4, 5], [5, 11], [6, 12], [0, 1], [1, 8], [1, 2], [2, 3], [3, 4], [5, 6], [6, 13], [0, 6]]
    ∀ M : List (List ℕ), M.length = 14 →
      (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 11 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29946_aux.verified M hM
