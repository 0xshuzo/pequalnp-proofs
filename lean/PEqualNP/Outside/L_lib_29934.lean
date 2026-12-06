import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29934_aux
def base : List (List ℕ) := [[1, 3], [2, 11], [4, 8], [1, 9], [5, 12], [6, 7], [0, 7], [0, 1], [4, 5], [2, 10], [1, 2], [2, 4], [5, 13], [6, 14], [5, 6]]
def n : ℕ := 15
def s : ℕ := 3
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
  [5, 9],
  [5, 13],
  [5, 15],
  [5, 19],
  [5, 21],
  [5, 23],
  [5, 25],
  [5, 27],
  [5, 29],
  [9, 11],
  [9, 15],
  [9, 19],
  [9, 21],
  [11, 13],
  [11, 19],
  [11, 21],
  [11, 23],
  [11, 25],
  [11, 27],
  [11, 29]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [13, 15],
  [13, 19],
  [13, 21],
  [13, 23],
  [15, 19],
  [15, 21],
  [15, 23],
  [15, 25],
  [15, 27],
  [19, 21],
  [19, 23],
  [19, 25],
  [19, 27],
  [21, 23],
  [21, 25],
  [21, 27],
  [23, 29],
  [31, 37],
  [31, 39],
  [31, 41]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [31, 45],
  [31, 47],
  [31, 49],
  [31, 51],
  [31, 59],
  [37, 39],
  [37, 41],
  [37, 43],
  [37, 45],
  [37, 47],
  [37, 51],
  [37, 55],
  [37, 57],
  [37, 59],
  [39, 41],
  [39, 45],
  [39, 47],
  [39, 49],
  [39, 51],
  [39, 59]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [41, 43],
  [41, 49],
  [41, 55],
  [41, 57],
  [43, 45],
  [43, 47],
  [43, 49],
  [43, 51],
  [43, 59],
  [45, 49],
  [45, 55],
  [45, 57],
  [47, 49],
  [47, 55],
  [47, 57],
  [49, 51],
  [49, 55],
  [49, 57],
  [49, 59],
  [51, 55]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [51, 57],
  [51, 59],
  [55, 59],
  [57, 59],
  [61, 63],
  [61, 71],
  [61, 75],
  [61, 81],
  [61, 83],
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
  [71, 79]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [71, 81],
  [71, 83],
  [71, 85],
  [71, 87],
  [71, 89],
  [73, 75],
  [73, 81],
  [73, 83],
  [75, 79],
  [75, 81],
  [75, 83],
  [75, 85],
  [75, 87],
  [75, 89],
  [79, 81],
  [79, 83],
  [81, 83],
  [81, 85],
  [81, 87],
  [81, 89]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [83, 85],
  [83, 87],
  [83, 89],
  [121, 123],
  [121, 125],
  [121, 133],
  [121, 137],
  [121, 139],
  [121, 141],
  [121, 147],
  [121, 149],
  [123, 125],
  [123, 133],
  [123, 137],
  [123, 139],
  [123, 141],
  [123, 147],
  [123, 149],
  [125, 135],
  [125, 137]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [125, 143],
  [127, 137],
  [133, 135],
  [133, 137],
  [133, 143],
  [135, 137],
  [135, 139],
  [135, 141],
  [135, 147],
  [135, 149],
  [137, 139],
  [137, 141],
  [137, 143],
  [137, 147],
  [137, 149],
  [139, 143],
  [141, 143],
  [143, 147],
  [143, 149],
  [183, 185]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [183, 187],
  [183, 191],
  [183, 197],
  [183, 199],
  [183, 201],
  [183, 207],
  [183, 209],
  [185, 187],
  [185, 189],
  [185, 191],
  [185, 197],
  [185, 199],
  [185, 201],
  [185, 203],
  [185, 205],
  [185, 207],
  [185, 209],
  [187, 191],
  [187, 197],
  [187, 199]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [187, 201],
  [187, 207],
  [187, 209],
  [189, 191],
  [189, 199],
  [191, 199],
  [191, 201],
  [191, 203],
  [191, 205],
  [191, 207],
  [191, 209],
  [197, 199],
  [197, 201],
  [197, 203],
  [197, 209],
  [199, 201],
  [199, 203],
  [199, 205],
  [199, 207],
  [199, 209]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [201, 203],
  [201, 207],
  [201, 209],
  [203, 207],
  [203, 209],
  [207, 209],
  [215, 217],
  [215, 219],
  [215, 223],
  [215, 235],
  [215, 237],
  [217, 219],
  [217, 223],
  [217, 227],
  [217, 229],
  [217, 231],
  [217, 233],
  [217, 235],
  [217, 237],
  [219, 229]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [219, 231],
  [219, 233],
  [223, 229],
  [223, 231],
  [223, 233],
  [229, 233],
  [229, 235],
  [229, 237],
  [231, 233],
  [231, 235],
  [231, 237],
  [231, 239],
  [233, 235],
  [233, 237],
  [233, 239],
  [301, 315],
  [307, 309],
  [307, 311],
  [307, 317],
  [309, 315]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [311, 323],
  [313, 315],
  [315, 317],
  [315, 323],
  [315, 325],
  [315, 327],
  [317, 323],
  [331, 341],
  [331, 343],
  [331, 345],
  [331, 347],
  [331, 355],
  [331, 357],
  [331, 359],
  [337, 341],
  [337, 343],
  [337, 345],
  [337, 347],
  [337, 355],
  [337, 357]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [337, 359],
  [341, 343],
  [341, 349],
  [341, 355],
  [341, 357],
  [343, 345],
  [343, 347],
  [343, 349],
  [343, 351],
  [343, 355],
  [343, 357],
  [343, 359],
  [345, 349],
  [345, 355],
  [345, 357],
  [347, 349],
  [347, 355],
  [347, 357],
  [349, 355],
  [349, 357]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [349, 359],
  [351, 355],
  [351, 357],
  [355, 357],
  [355, 359],
  [357, 359],
  [361, 365],
  [361, 377],
  [361, 389],
  [363, 365],
  [363, 373],
  [363, 377],
  [363, 379],
  [363, 381],
  [363, 389],
  [365, 373],
  [365, 375],
  [365, 377],
  [365, 381],
  [365, 383]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [365, 389],
  [367, 377],
  [367, 389],
  [373, 375],
  [373, 377],
  [373, 383],
  [373, 389],
  [375, 377],
  [375, 379],
  [375, 381],
  [375, 389],
  [377, 379],
  [377, 381],
  [377, 383],
  [377, 389],
  [379, 383],
  [379, 389],
  [381, 383],
  [381, 389],
  [383, 389]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [421, 425],
  [421, 437],
  [421, 439],
  [423, 425],
  [423, 437],
  [423, 439],
  [425, 427],
  [425, 435],
  [425, 437],
  [425, 439],
  [425, 441],
  [425, 443],
  [425, 447],
  [427, 437],
  [427, 439],
  [435, 437],
  [435, 439],
  [437, 439],
  [437, 441],
  [437, 443]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [439, 441],
  [439, 443],
  [439, 447],
  [310, 314, 316],
  [8, 12, 18, 20, 22, 24, 26, 28, 184, 190, 196],
  [4, 10, 14, 18, 20, 28, 60, 72, 82, 84, 86],
  [62, 70, 74, 80, 82],
  [36, 48, 50, 60, 62, 70, 72, 74, 84, 86, 88],
  [124, 132, 136, 138, 140, 146, 148, 182, 186, 188, 202],
  [30, 36, 38, 42, 48, 54, 56, 58],
  [30, 36, 38, 42, 48, 50, 54, 56],
  [4, 18, 20, 22, 60, 70, 72, 74, 84, 86, 88],
  [120, 122, 124, 126, 132, 134, 138, 140, 142, 146, 148],
  [60, 62, 70, 72, 74, 82, 84, 86, 88],
  [8, 20, 22, 120, 124, 132, 134, 136, 138, 146, 148],
  [18, 20, 30, 38, 40, 42, 44, 46, 54, 56, 58],
  [8, 14, 22, 120, 124, 132, 136, 138, 140, 146, 148],
  [8, 12, 20, 22, 24, 26, 184, 190, 196, 198, 208],
  [330, 336, 342, 348, 354, 356, 358],
  [182, 186, 188, 200, 202, 204, 206, 208, 424, 436, 438]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [346, 354, 356, 358, 420, 422, 426, 434, 438, 440, 442],
  [4, 10, 14, 18, 20, 22, 60, 72, 84, 86, 88],
  [60, 62, 72, 82, 84, 86, 218, 222, 226, 232, 234, 236],
  [182, 186, 188, 198, 200, 202, 204, 364, 372, 376, 388],
  [72, 84, 86, 182, 184, 186, 190, 198, 200, 202, 208],
  [38, 40, 44, 46, 54, 216, 222, 228, 230, 236, 238],
  [216, 218, 222, 230, 232, 234, 236],
  [216, 218, 222, 232, 234, 236, 238],
  [62, 72, 80, 82, 84, 86, 88, 184, 186, 190, 198],
  [70, 72, 74, 84, 86, 88, 214, 216, 228, 230, 232],
  [84, 360, 362, 364, 366, 372, 374, 378, 380, 382, 388],
  [8, 12, 22, 24, 26, 184, 190, 196, 198, 200, 208],
  [122, 134, 136, 142, 330, 336, 342, 348, 350, 356, 358],
  [330, 336, 342, 348, 354, 356],
  [346, 348, 350, 354, 356, 358, 420, 422, 426, 434, 442],
  [182, 186, 188, 202, 204, 364, 372, 376, 378, 380, 388],
  [336, 348, 354, 360, 362, 372, 374, 376, 380, 382, 388],
  [216, 228, 230, 232, 340, 342, 344, 346, 354, 356, 358],
  [186, 190, 198, 200, 208, 308, 312, 316, 322, 324, 326],
  [40, 44, 46, 48, 50, 58, 216, 218, 222, 234, 236]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [70, 72, 84, 86, 88, 182, 184, 186, 198, 200, 202],
  [84, 86, 88, 420, 422, 424, 426, 434, 438, 440, 442],
  [330, 336, 342, 348, 350, 354, 362, 374, 376, 382, 388],
  [346, 354, 358, 360, 362, 366, 372, 374, 378, 380, 382, 420, 422, 426, 434, 438, 440, 442, 446],
  [214, 218, 222, 226, 232, 234, 236, 300, 308, 312, 316, 322, 324, 326],
  [4, 14, 22, 60, 70, 72, 78, 80, 84, 86, 88, 306, 314, 322],
  [38, 40, 44, 46, 54, 56, 58, 216, 222, 228, 230],
  [182, 186, 188, 198, 200, 202, 204, 206, 208, 424, 436],
  [330, 336, 348, 354, 358, 362, 372, 374, 376, 380, 382, 422, 434, 436, 440, 442, 446],
  [217, 232, 234, 236, 300, 308, 312, 316, 322, 324, 326],
  [15, 60, 22, 70, 72, 74, 84, 86, 88],
  [37, 18, 20],
  [49, 18, 20],
  [31, 40, 50, 216, 218, 222, 234, 236, 54, 228, 230, 238],
  [37, 40, 50, 216, 218, 222, 234, 236, 54, 228, 230, 238],
  [235, 340, 342, 344, 346, 354, 356, 358],
  [51],
  [45, 38, 36, 48, 30, 54, 58],
  [38, 58, 36, 48, 30, 54, 216, 40, 222, 228, 230, 236, 238],
  [58, 236, 48, 216, 218, 222, 234, 40, 36, 54, 228, 230]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [59],
  [354, 356, 342, 216, 228, 230, 232, 340, 346, 344],
  [89],
  [81, 48, 36],
  [62, 74, 48, 36, 70],
  [237, 84, 74, 70, 86, 72],
  [232, 84, 230, 216, 74, 70, 86, 228, 72],
  [41],
  [230, 228, 216, 48, 36, 74, 70],
  [231],
  [341],
  [345],
  [347],
  [216, 232, 234, 342, 356, 354],
  [21, 306, 60, 70, 72, 78, 84, 86, 80, 314, 322],
  [317, 322, 60, 70, 72, 78, 84, 86, 80, 38, 42, 30, 44, 46, 56, 54],
  [314, 322, 70, 72, 78, 84, 86, 80, 21, 60, 316],
  [322, 21, 234, 214, 222, 226, 232, 218, 70, 72, 78, 84, 86, 80, 236, 60, 38, 42, 30, 44, 46, 56, 54],
  [323],
  [79]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [81],
  [235, 74, 70, 36, 48],
  [229, 308, 326, 324, 316, 312, 300],
  [74, 234, 308, 316, 312, 300, 324, 326, 70, 36, 48, 84, 86, 72],
  [217, 308, 326, 316, 312, 300, 324],
  [190, 196, 312, 316, 324, 326, 20, 18, 22, 24, 26, 8, 12, 28, 308],
  [191, 70, 86, 84, 72],
  [13, 60, 86, 72, 84],
  [27, 14, 18, 22, 60, 72, 84, 86, 20],
  [184, 200, 86, 190, 84, 72, 20, 18, 22, 26, 24, 8, 12, 28],
  [309, 70, 60, 14, 84, 86, 4, 22, 72],
  [314, 70, 60, 14, 84, 86, 4, 22, 72],
  [70, 4, 84, 72, 20, 18, 22, 60, 14, 86],
  [121, 186, 182, 188, 202],
  [124, 146, 22, 8, 132, 136, 138, 20, 148, 186, 182, 188, 202],
  [437, 356, 354, 358],
  [383, 188, 198, 200, 202, 204, 186, 182],
  [365, 330, 336, 354, 348, 342, 350],
  [376, 388, 354, 348, 342, 350, 330, 336, 188, 198, 200, 202, 204, 186, 182],
  [388, 354, 84, 348, 342, 350, 330, 336, 188, 198, 200, 202, 204, 186, 182]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [425, 354, 362, 366, 372, 374, 378, 380, 382, 358, 360],
  [424, 188, 84, 86, 198, 200, 202, 204, 206, 208, 182, 186],
  [147, 342, 356, 330, 348, 350, 336, 358],
  [123, 202, 8, 22, 188, 20, 186, 182],
  [139, 342, 356, 358, 336, 330, 348, 350],
  [143, 202, 8, 22, 188, 182, 20, 186],
  [136, 186, 8, 20, 22, 182, 188, 202, 342, 356, 330, 348, 350, 336, 358],
  [137],
  [425, 356, 354, 358],
  [71, 190, 186, 198, 184],
  [73],
  [359],
  [198, 188, 86, 424, 202, 84, 182, 186, 62, 190, 82],
  [439, 350, 354, 348, 356],
  [207, 82, 62],
  [184, 190, 198, 62, 82, 186],
  [82, 62, 184, 198, 70, 186],
  [23, 74, 70, 62, 84, 86, 60],
  [19, 208, 184, 198, 196, 190],
  [20, 22, 184, 198, 196, 208, 14, 60, 84, 86, 70]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [49, 228, 216, 236, 222, 238],
  [62, 182, 184, 198, 186, 70, 202],
  [21, 74, 70, 84, 86, 60],
  [22, 196, 198, 184, 208, 60, 84, 86, 70, 74],
  [182, 202, 184, 70, 186, 198],
  [62, 36, 70, 48, 184, 198, 186],
  [20, 18, 198, 184, 208, 196, 70, 186],
  [183, 70],
  [70, 198, 184, 186],
  [198, 186, 424, 184],
  [217, 82, 62, 84, 60, 86],
  [343, 439],
  [55, 222, 234, 236, 218, 216],
  [216, 342, 356, 354],
  [71, 217],
  [18, 22, 184, 196, 190, 60, 84, 86, 74, 70],
  [60, 86, 234, 84, 217, 14, 49],
  [61],
  [86, 84, 70, 74, 22, 4, 14, 234, 49],
  [87]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [85],
  [315, 62, 70, 74],
  [62, 74, 70],
  [187, 22, 20, 14, 70],
  [184, 186, 70, 22, 18, 74],
  [356, 8, 186, 182, 188, 202, 22, 20, 425],
  [22, 14, 18, 74, 70, 314],
  [14, 18, 74, 70, 314],
  [15, 74, 70],
  [4, 22, 70, 74],
  [18, 74, 70],
  [74, 70],
  [389, 425, 354],
  [375, 188, 202, 204, 186, 182],
  [342, 354, 365, 216],
  [355, 8, 186, 182, 188, 202, 22, 20],
  [363, 376, 202, 204, 186, 364, 388, 372, 188, 182],
  [376, 372, 202, 204, 186, 364, 388, 188, 182, 354, 348, 342, 336, 350, 330],
  [377, 330, 354, 348, 350, 342, 336],
  [388, 348, 354, 342, 336, 350, 330, 202, 204, 186, 364, 188, 182]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [438, 372, 354, 362, 366, 378, 380, 382, 360, 202, 182, 206, 188, 208, 204, 200, 186, 424],
  [342, 354, 202, 182, 206, 188, 208, 204, 200, 186, 216],
  [377],
  [83],
  [63],
  [331],
  [337],
  [349],
  [15, 190, 184, 198, 200, 208, 196],
  [23],
  [11, 190, 198, 184, 208, 200],
  [190, 198, 184, 208, 200, 20, 14],
  [199, 354],
  [9],
  [184, 356, 186, 20, 198],
  [355, 20, 186, 198],
  [185, 354],
  [20, 186, 200, 198],
  [357, 182, 186, 188, 208, 204, 200, 202],
  [135, 202, 188, 186, 182]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [125, 342, 356, 350],
  [123, 14],
  [342, 120, 124, 14, 356, 134],
  [354, 356, 186],
  [191, 356, 14],
  [356, 14, 186, 198],
  [186, 198, 200],
  [198, 200],
  [200],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 260 then (if i < 120 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 80 then rowsAtPart3[i-60]?.getD [] else (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []))) else (if i < 180 then (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])) else (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD [])))) else (if i < 400 then (if i < 320 then (if i < 280 then rowsAtPart13[i-260]?.getD [] else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD [])) else (if i < 360 then (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []) else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD []))) else (if i < 460 then (if i < 420 then rowsAtPart20[i-400]?.getD [] else (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD [])) else (if i < 500 then (if i < 480 then rowsAtPart23[i-460]?.getD [] else rowsAtPart24[i-480]?.getD []) else (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 4),
  (1, 0, 2, 6),
  (1, 0, 2, 7),
  (1, 0, 2, 9),
  (1, 0, 2, 10),
  (1, 0, 2, 11),
  (1, 0, 2, 12),
  (1, 0, 2, 13),
  (1, 0, 2, 14),
  (1, 0, 4, 5),
  (1, 0, 4, 7),
  (1, 0, 4, 9),
  (1, 0, 4, 10),
  (1, 0, 5, 6),
  (1, 0, 5, 9),
  (1, 0, 5, 10),
  (1, 0, 5, 11),
  (1, 0, 5, 12),
  (1, 0, 5, 13),
  (1, 0, 5, 14)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 6, 7),
  (1, 0, 6, 9),
  (1, 0, 6, 10),
  (1, 0, 6, 11),
  (1, 0, 7, 9),
  (1, 0, 7, 10),
  (1, 0, 7, 11),
  (1, 0, 7, 12),
  (1, 0, 7, 13),
  (1, 0, 9, 10),
  (1, 0, 9, 11),
  (1, 0, 9, 12),
  (1, 0, 9, 13),
  (1, 0, 10, 11),
  (1, 0, 10, 12),
  (1, 0, 10, 13),
  (1, 0, 11, 14),
  (1, 1, 0, 3),
  (1, 1, 0, 4),
  (1, 1, 0, 5)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 0, 7),
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 0, 10),
  (1, 1, 0, 14),
  (1, 1, 3, 4),
  (1, 1, 3, 5),
  (1, 1, 3, 6),
  (1, 1, 3, 7),
  (1, 1, 3, 8),
  (1, 1, 3, 10),
  (1, 1, 3, 12),
  (1, 1, 3, 13),
  (1, 1, 3, 14),
  (1, 1, 4, 5),
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 4, 9),
  (1, 1, 4, 10),
  (1, 1, 4, 14)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 5, 6),
  (1, 1, 5, 9),
  (1, 1, 5, 12),
  (1, 1, 5, 13),
  (1, 1, 6, 7),
  (1, 1, 6, 8),
  (1, 1, 6, 9),
  (1, 1, 6, 10),
  (1, 1, 6, 14),
  (1, 1, 7, 9),
  (1, 1, 7, 12),
  (1, 1, 7, 13),
  (1, 1, 8, 9),
  (1, 1, 8, 12),
  (1, 1, 8, 13),
  (1, 1, 9, 10),
  (1, 1, 9, 12),
  (1, 1, 9, 13),
  (1, 1, 9, 14),
  (1, 1, 10, 12)
]

def keysAtPart4 : Array (Key) := #[
  (1, 1, 10, 13),
  (1, 1, 10, 14),
  (1, 1, 12, 14),
  (1, 1, 13, 14),
  (1, 2, 0, 1),
  (1, 2, 0, 5),
  (1, 2, 0, 7),
  (1, 2, 0, 10),
  (1, 2, 0, 11),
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
  (1, 2, 5, 9)
]

def keysAtPart5 : Array (Key) := #[
  (1, 2, 5, 10),
  (1, 2, 5, 11),
  (1, 2, 5, 12),
  (1, 2, 5, 13),
  (1, 2, 5, 14),
  (1, 2, 6, 7),
  (1, 2, 6, 10),
  (1, 2, 6, 11),
  (1, 2, 7, 9),
  (1, 2, 7, 10),
  (1, 2, 7, 11),
  (1, 2, 7, 12),
  (1, 2, 7, 13),
  (1, 2, 7, 14),
  (1, 2, 9, 10),
  (1, 2, 9, 11),
  (1, 2, 10, 11),
  (1, 2, 10, 12),
  (1, 2, 10, 13),
  (1, 2, 10, 14)
]

def keysAtPart6 : Array (Key) := #[
  (1, 2, 11, 12),
  (1, 2, 11, 13),
  (1, 2, 11, 14),
  (1, 4, 0, 1),
  (1, 4, 0, 2),
  (1, 4, 0, 6),
  (1, 4, 0, 8),
  (1, 4, 0, 9),
  (1, 4, 0, 10),
  (1, 4, 0, 13),
  (1, 4, 0, 14),
  (1, 4, 1, 2),
  (1, 4, 1, 6),
  (1, 4, 1, 8),
  (1, 4, 1, 9),
  (1, 4, 1, 10),
  (1, 4, 1, 13),
  (1, 4, 1, 14),
  (1, 4, 2, 7),
  (1, 4, 2, 8)
]

def keysAtPart7 : Array (Key) := #[
  (1, 4, 2, 11),
  (1, 4, 3, 8),
  (1, 4, 6, 7),
  (1, 4, 6, 8),
  (1, 4, 6, 11),
  (1, 4, 7, 8),
  (1, 4, 7, 9),
  (1, 4, 7, 10),
  (1, 4, 7, 13),
  (1, 4, 7, 14),
  (1, 4, 8, 9),
  (1, 4, 8, 10),
  (1, 4, 8, 11),
  (1, 4, 8, 13),
  (1, 4, 8, 14),
  (1, 4, 9, 11),
  (1, 4, 10, 11),
  (1, 4, 11, 13),
  (1, 4, 11, 14),
  (1, 6, 1, 2)
]

def keysAtPart8 : Array (Key) := #[
  (1, 6, 1, 3),
  (1, 6, 1, 5),
  (1, 6, 1, 8),
  (1, 6, 1, 9),
  (1, 6, 1, 10),
  (1, 6, 1, 13),
  (1, 6, 1, 14),
  (1, 6, 2, 3),
  (1, 6, 2, 4),
  (1, 6, 2, 5),
  (1, 6, 2, 8),
  (1, 6, 2, 9),
  (1, 6, 2, 10),
  (1, 6, 2, 11),
  (1, 6, 2, 12),
  (1, 6, 2, 13),
  (1, 6, 2, 14),
  (1, 6, 3, 5),
  (1, 6, 3, 8),
  (1, 6, 3, 9)
]

def keysAtPart9 : Array (Key) := #[
  (1, 6, 3, 10),
  (1, 6, 3, 13),
  (1, 6, 3, 14),
  (1, 6, 4, 5),
  (1, 6, 4, 9),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 5, 14),
  (1, 6, 8, 9),
  (1, 6, 8, 10),
  (1, 6, 8, 11),
  (1, 6, 8, 14),
  (1, 6, 9, 10),
  (1, 6, 9, 11),
  (1, 6, 9, 12),
  (1, 6, 9, 13),
  (1, 6, 9, 14)
]

def keysAtPart10 : Array (Key) := #[
  (1, 6, 10, 11),
  (1, 6, 10, 13),
  (1, 6, 10, 14),
  (1, 6, 11, 13),
  (1, 6, 11, 14),
  (1, 6, 13, 14),
  (1, 7, 2, 3),
  (1, 7, 2, 4),
  (1, 7, 2, 6),
  (1, 7, 2, 12),
  (1, 7, 2, 13),
  (1, 7, 3, 4),
  (1, 7, 3, 6),
  (1, 7, 3, 8),
  (1, 7, 3, 9),
  (1, 7, 3, 10),
  (1, 7, 3, 11),
  (1, 7, 3, 12),
  (1, 7, 3, 13),
  (1, 7, 4, 9)
]

def keysAtPart11 : Array (Key) := #[
  (1, 7, 4, 10),
  (1, 7, 4, 11),
  (1, 7, 6, 9),
  (1, 7, 6, 10),
  (1, 7, 6, 11),
  (1, 7, 9, 11),
  (1, 7, 9, 12),
  (1, 7, 9, 13),
  (1, 7, 10, 11),
  (1, 7, 10, 12),
  (1, 7, 10, 13),
  (1, 7, 10, 14),
  (1, 7, 11, 12),
  (1, 7, 11, 13),
  (1, 7, 11, 14),
  (1, 10, 0, 7),
  (1, 10, 3, 4),
  (1, 10, 3, 5),
  (1, 10, 3, 8),
  (1, 10, 4, 7)
]

def keysAtPart12 : Array (Key) := #[
  (1, 10, 5, 11),
  (1, 10, 6, 7),
  (1, 10, 7, 8),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 8, 11),
  (1, 11, 0, 5),
  (1, 11, 0, 6),
  (1, 11, 0, 7),
  (1, 11, 0, 8),
  (1, 11, 0, 12),
  (1, 11, 0, 13),
  (1, 11, 0, 14),
  (1, 11, 3, 5),
  (1, 11, 3, 6),
  (1, 11, 3, 7),
  (1, 11, 3, 8),
  (1, 11, 3, 12),
  (1, 11, 3, 13)
]

def keysAtPart13 : Array (Key) := #[
  (1, 11, 3, 14),
  (1, 11, 5, 6),
  (1, 11, 5, 9),
  (1, 11, 5, 12),
  (1, 11, 5, 13),
  (1, 11, 6, 7),
  (1, 11, 6, 8),
  (1, 11, 6, 9),
  (1, 11, 6, 10),
  (1, 11, 6, 12),
  (1, 11, 6, 13),
  (1, 11, 6, 14),
  (1, 11, 7, 9),
  (1, 11, 7, 12),
  (1, 11, 7, 13),
  (1, 11, 8, 9),
  (1, 11, 8, 12),
  (1, 11, 8, 13),
  (1, 11, 9, 12),
  (1, 11, 9, 13)
]

def keysAtPart14 : Array (Key) := #[
  (1, 11, 9, 14),
  (1, 11, 10, 12),
  (1, 11, 10, 13),
  (1, 11, 12, 13),
  (1, 11, 12, 14),
  (1, 11, 13, 14),
  (1, 12, 0, 2),
  (1, 12, 0, 8),
  (1, 12, 0, 14),
  (1, 12, 1, 2),
  (1, 12, 1, 6),
  (1, 12, 1, 8),
  (1, 12, 1, 9),
  (1, 12, 1, 10),
  (1, 12, 1, 14),
  (1, 12, 2, 6),
  (1, 12, 2, 7),
  (1, 12, 2, 8),
  (1, 12, 2, 10),
  (1, 12, 2, 11)
]

def keysAtPart15 : Array (Key) := #[
  (1, 12, 2, 14),
  (1, 12, 3, 8),
  (1, 12, 3, 14),
  (1, 12, 6, 7),
  (1, 12, 6, 8),
  (1, 12, 6, 11),
  (1, 12, 6, 14),
  (1, 12, 7, 8),
  (1, 12, 7, 9),
  (1, 12, 7, 10),
  (1, 12, 7, 14),
  (1, 12, 8, 9),
  (1, 12, 8, 10),
  (1, 12, 8, 11),
  (1, 12, 8, 14),
  (1, 12, 9, 11),
  (1, 12, 9, 14),
  (1, 12, 10, 11),
  (1, 12, 10, 14),
  (1, 12, 11, 14)
]

def keysAtPart16 : Array (Key) := #[
  (1, 14, 0, 2),
  (1, 14, 0, 8),
  (1, 14, 0, 9),
  (1, 14, 1, 2),
  (1, 14, 1, 8),
  (1, 14, 1, 9),
  (1, 14, 2, 3),
  (1, 14, 2, 7),
  (1, 14, 2, 8),
  (1, 14, 2, 9),
  (1, 14, 2, 10),
  (1, 14, 2, 11),
  (1, 14, 2, 13),
  (1, 14, 3, 8),
  (1, 14, 3, 9),
  (1, 14, 7, 8),
  (1, 14, 7, 9),
  (1, 14, 8, 9),
  (1, 14, 8, 10),
  (1, 14, 8, 11)
]

def keysAtPart17 : Array (Key) := #[
  (1, 14, 9, 10),
  (1, 14, 9, 11),
  (1, 14, 9, 13),
  (2, 32345, 0, 0),
  (2, 32346, 0, 0),
  (2, 18094, 0, 0),
  (2, 29261, 0, 0),
  (2, 3596, 0, 0),
  (2, 2203, 0, 0),
  (2, 31325, 0, 0),
  (2, 15965, 0, 0),
  (2, 3598, 0, 0),
  (2, 32495, 0, 0),
  (2, 1548, 0, 0),
  (2, 3098, 0, 0),
  (2, 1546, 0, 0),
  (2, 2202, 0, 0),
  (2, 15450, 0, 0),
  (2, 29277, 0, 0),
  (2, 31899, 0, 0)
]

def keysAtPart18 : Array (Key) := #[
  (2, 3819, 0, 0),
  (2, 3758, 0, 0),
  (2, 18092, 0, 0),
  (2, 7835, 0, 0),
  (2, 20143, 0, 0),
  (2, 26187, 0, 0),
  (2, 15451, 0, 0),
  (2, 30811, 0, 0),
  (2, 685, 0, 0),
  (2, 3599, 0, 0),
  (2, 28399, 0, 0),
  (2, 14426, 0, 0),
  (2, 26205, 0, 0),
  (2, 12893, 0, 0),
  (2, 2283, 0, 0),
  (2, 6299, 0, 0),
  (2, 4636, 0, 0),
  (2, 3595, 0, 0),
  (2, 18089, 0, 0),
  (2, 12379, 0, 0)
]

def keysAtPart19 : Array (Key) := #[
  (2, 3727, 0, 0),
  (2, 3823, 0, 0),
  (2, 5725, 0, 0),
  (2, 12011, 0, 0),
  (2, 18088, 0, 0),
  (2, 2190, 0, 0),
  (2, 1611, 0, 0),
  (2, 32411, 0, 0),
  (2, 21021, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 140 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))))) else (if i < 300 then (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))) else (if i < 340 then (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0)) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(206, 215), (211, 219), (212, 223), (213, 227), (384, 0)],
  [(2, 5), (24, 19), (25, 21), (351, 0)],
  [(37, 31), (45, 39), (46, 41), (47, 43), (48, 45), (49, 47), (51, 55), (52, 57), (53, 59), (355, 0)],
  [(42, 31), (57, 39), (61, 41), (66, 43), (69, 45), (72, 47), (76, 55), (77, 57), (78, 59), (355, 0)],
  [(38, 39), (40, 45), (41, 47), (365, 0)],
  [(45, 39), (48, 45), (49, 47), (365, 0)],
  [(217, 217), (226, 229), (229, 231), (232, 233), (377, 0)],
  [(43, 31), (50, 37), (58, 39), (67, 43), (75, 49), (79, 55), (80, 57), (81, 59), (349, 0)],
  [(64, 43), (71, 57), (349, 0)],
  [(397, 45), (365, 46), (65, 43), (74, 57), (349, 0)],
  [(396, 51), (366, 232), (234, 239), (393, 31), (398, 38), (55, 45), (56, 47), (379, 0)],
  [(396, 51), (44, 31), (53, 37), (59, 39), (68, 43), (78, 49), (82, 55), (83, 57), (350, 0)],
  [(377, 358), (253, 331), (260, 337), (280, 349), (373, 0)],
  [(97, 63), (104, 71), (113, 75), (119, 81), (122, 83), (346, 0)],
  [(396, 51), (402, 89), (87, 61), (93, 63), (100, 71), (106, 73), (109, 75), (117, 85), (118, 87), (347, 0)],
  [(396, 51), (402, 89), (403, 81), (346, 82), (88, 61), (107, 73), (120, 85), (121, 87), (347, 0)],
  [(402, 89), (210, 215), (218, 217), (227, 229), (230, 231), (233, 233), (369, 0)],
  [(402, 89), (405, 237), (369, 214), (207, 219), (208, 223), (209, 235), (366, 0)],
  [(400, 59), (39, 31), (46, 37), (54, 39), (60, 43), (61, 49), (62, 55), (63, 57), (349, 0)],
  [(396, 51), (400, 59), (407, 41), (404, 62), (90, 73), (95, 85), (96, 87), (405, 237), (406, 232), (221, 219), (224, 223), (232, 235), (399, 54), (70, 45), (73, 47), (379, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(215, 217), (220, 219), (223, 223), (228, 233), (229, 235), (230, 237), (231, 239), (367, 0)],
  [(247, 331), (254, 337), (261, 343), (262, 349), (263, 355), (264, 357), (373, 0)],
  [(249, 331), (256, 337), (265, 343), (272, 349), (273, 355), (274, 357), (373, 0)],
  [(250, 331), (257, 337), (266, 343), (275, 349), (276, 355), (277, 357), (373, 0)],
  [(409, 231), (410, 341), (411, 345), (412, 347), (401, 228), (219, 219), (222, 223), (227, 237), (366, 0)],
  [(402, 89), (4, 5), (25, 15), (33, 23), (385, 0)],
  [(400, 59), (402, 89), (407, 41), (238, 307), (242, 315), (414, 21), (355, 18), (3, 5), (24, 15), (30, 23), (385, 0)],
  [(414, 306), (343, 310), (237, 0)],
  [(415, 317), (416, 314), (235, 301), (239, 309), (241, 313), (244, 325), (245, 327), (384, 0)],
  [(240, 311), (243, 315), (246, 317), (343, 0)],
  [(92, 63), (99, 71), (108, 75), (114, 81), (115, 83), (346, 0)],
  [(402, 89), (87, 61), (93, 63), (100, 71), (106, 73), (109, 75), (116, 83), (117, 85), (118, 87), (353, 0)],
  [(409, 231), (217, 217), (226, 229), (408, 0)],
  [(409, 231), (214, 217), (219, 219), (222, 223), (225, 233), (226, 235), (227, 237), (366, 0)],
  [(409, 231), (418, 323), (422, 229), (405, 237), (408, 216), (216, 233), (389, 0)],
  [(418, 323), (206, 215), (211, 219), (212, 223), (213, 227), (216, 233), (217, 235), (218, 237), (384, 0)],
  [(418, 323), (344, 184), (167, 187), (171, 199), (172, 201), (176, 209), (378, 0)],
  [(402, 89), (161, 183), (169, 185), (177, 187), (185, 199), (186, 201), (187, 203), (380, 0)],
  [(402, 89), (1, 5), (13, 11), (20, 15), (21, 19), (22, 21), (23, 23), (361, 0)],
  [(402, 89), (7, 5), (18, 11), (361, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(344, 196), (162, 183), (178, 187), (191, 199), (193, 203), (194, 209), (364, 0)],
  [(402, 89), (418, 323), (419, 79), (420, 81), (236, 307), (239, 315), (385, 0)],
  [(402, 89), (418, 323), (419, 79), (420, 81), (385, 306), (237, 311), (238, 317), (343, 0)],
  [(402, 89), (426, 191), (427, 13), (428, 27), (430, 309), (431, 314), (361, 10), (241, 313), (242, 317), (244, 325), (245, 327), (9, 9), (17, 25), (19, 29), (425, 196), (170, 185), (192, 201), (429, 0)],
  [(124, 125), (125, 133), (126, 137), (127, 139), (128, 141), (129, 147), (130, 149), (348, 0)],
  [(348, 140), (433, 121), (147, 135), (354, 0)],
  [(412, 347), (321, 421), (324, 423), (333, 427), (335, 435), (337, 439), (338, 441), (339, 443), (360, 0)],
  [(299, 365), (305, 373), (313, 377), (319, 389), (363, 0)],
  [(286, 361), (289, 363), (295, 373), (296, 375), (297, 377), (298, 381), (299, 383), (300, 389), (376, 0)],
  [(437, 365), (436, 383), (363, 372), (290, 363), (303, 375), (382, 0)],
  [(437, 365), (436, 383), (438, 376), (287, 361), (291, 363), (301, 367), (304, 373), (307, 375), (311, 379), (312, 381), (370, 0)],
  [(412, 347), (320, 421), (323, 423), (326, 427), (327, 435), (329, 439), (330, 441), (331, 443), (332, 447), (383, 0)],
  [(402, 89), (387, 436), (321, 421), (324, 423), (333, 427), (335, 435), (337, 439), (338, 441), (339, 443), (381, 0)],
  [(136, 123), (148, 135), (153, 137), (157, 143), (372, 0)],
  [(131, 125), (132, 133), (133, 137), (134, 139), (135, 141), (136, 147), (137, 149), (348, 0)],
  [(134, 123), (146, 135), (150, 137), (155, 143), (372, 0)],
  [(140, 125), (144, 133), (152, 137), (155, 139), (156, 141), (157, 147), (158, 149), (348, 0)],
  [(443, 123), (445, 143), (442, 147), (444, 139), (372, 134), (138, 125), (142, 133), (149, 149), (434, 0)],
  [(126, 121), (133, 123), (139, 125), (141, 127), (143, 133), (145, 135), (150, 139), (151, 141), (152, 143), (153, 147), (154, 149), (352, 0)],
  [(412, 347), (320, 421), (323, 423), (326, 427), (327, 435), (329, 439), (330, 441), (331, 443), (360, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(402, 89), (420, 81), (89, 63), (98, 73), (101, 83), (102, 85), (103, 87), (368, 0)],
  [(420, 81), (90, 63), (98, 71), (105, 75), (107, 83), (346, 0)],
  [(253, 331), (260, 337), (271, 343), (280, 349), (284, 355), (285, 357), (373, 0)],
  [(402, 89), (420, 81), (450, 73), (368, 184), (172, 201), (174, 205), (175, 207), (176, 209), (441, 0)],
  [(412, 347), (451, 359), (322, 421), (325, 423), (334, 427), (336, 435), (341, 443), (374, 0)],
  [(420, 81), (450, 73), (165, 183), (175, 185), (181, 187), (189, 191), (198, 199), (201, 201), (203, 203), (205, 209), (449, 71), (346, 74), (111, 85), (112, 87), (364, 0)],
  [(402, 89), (420, 81), (450, 73), (449, 71), (346, 74), (111, 85), (112, 87), (368, 0)],
  [(402, 89), (420, 81), (450, 73), (455, 190), (346, 74), (161, 183), (186, 201), (187, 203), (111, 85), (112, 87), (380, 0)],
  [(396, 51), (402, 89), (450, 73), (30, 19), (33, 21), (391, 37), (392, 49), (347, 0)],
  [(11, 9), (21, 13), (29, 21), (30, 23), (31, 25), (32, 27), (357, 0)],
  [(450, 73), (426, 191), (427, 13), (458, 19), (428, 27), (432, 4), (0, 9), (6, 25), (357, 0)],
  [(407, 41), (409, 231), (57, 39), (69, 45), (72, 47), (76, 55), (365, 0)],
  [(396, 51), (402, 89), (407, 41), (409, 231), (450, 73), (456, 82), (88, 61), (110, 75), (120, 85), (121, 87), (380, 200), (405, 237), (457, 23), (192, 197), (202, 209), (390, 15), (459, 20), (4, 5), (430, 309), (431, 314), (235, 301), (241, 313), (242, 317), (244, 325), (245, 327), (422, 229), (424, 217), (406, 232), (221, 219), (224, 223), (232, 235), (234, 239), (460, 49), (347, 36), (51, 55), (394, 0)],
  [(396, 51), (407, 41), (409, 231), (450, 73), (4, 5), (25, 15), (33, 23), (405, 237), (430, 309), (431, 314), (235, 301), (241, 313), (242, 317), (244, 325), (245, 327), (422, 229), (424, 217), (406, 232), (221, 219), (224, 223), (232, 235), (234, 239), (460, 49), (408, 36), (51, 55), (394, 0)],
  [(402, 89), (450, 73), (462, 21), (390, 15), (459, 0)],
  [(402, 89), (450, 73), (461, 62), (84, 61), (91, 75), (94, 83), (95, 85), (96, 87), (380, 200), (426, 191), (462, 21), (192, 197), (202, 209), (458, 19), (463, 22), (5, 5), (16, 11), (26, 15), (36, 29), (345, 0)],
  [(404, 74), (456, 82), (110, 0)],
  [(450, 73), (391, 37), (392, 49), (465, 62), (84, 61), (91, 75), (94, 83), (95, 85), (96, 87), (463, 22), (5, 5), (16, 11), (26, 15), (36, 29), (345, 0)],
  [(159, 185), (160, 187), (161, 191), (162, 197), (163, 199), (164, 201), (166, 209), (458, 19), (466, 20), (12, 9), (22, 13), (33, 23), (34, 25), (35, 27), (371, 0)],
  [(467, 183), (464, 202), (187, 191), (193, 197), (200, 201), (204, 209), (458, 19), (466, 20), (12, 9), (22, 13), (33, 23), (34, 25), (35, 27), (371, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(468, 70), (89, 63), (101, 83), (102, 85), (103, 87), (449, 190), (454, 207), (161, 183), (183, 189), (186, 201), (187, 203), (188, 205), (190, 209), (441, 0)],
  [(450, 73), (211, 219), (212, 223), (213, 227), (216, 233), (217, 235), (218, 237), (362, 0)],
  [(267, 349), (268, 351), (269, 355), (270, 357), (453, 0)],
  [(396, 51), (400, 59), (407, 41), (70, 45), (73, 47), (76, 49), (379, 0)],
  [(396, 51), (400, 59), (407, 41), (409, 231), (410, 341), (411, 345), (412, 347), (451, 359), (395, 235), (413, 232), (221, 219), (224, 223), (225, 229), (233, 237), (234, 239), (472, 55), (460, 49), (394, 37), (399, 0)],
  [(85, 61), (89, 63), (101, 83), (102, 85), (103, 87), (470, 0)],
  [(402, 89), (450, 73), (462, 21), (390, 15), (427, 13), (351, 4), (428, 27), (0, 9), (6, 25), (8, 29), (344, 0)],
  [(400, 59), (407, 41), (418, 323), (419, 79), (420, 81), (450, 73), (206, 215), (211, 219), (212, 223), (213, 227), (216, 233), (218, 237), (474, 71), (42, 31), (57, 39), (66, 43), (69, 45), (72, 47), (76, 55), (77, 57), (415, 317), (417, 21), (355, 18), (3, 5), (30, 23), (430, 309), (431, 314), (235, 301), (241, 313), (244, 325), (245, 327), (384, 0)],
  [(420, 81), (84, 63), (85, 71), (86, 75), (88, 83), (346, 0)],
  [(400, 59), (407, 41), (409, 231), (418, 323), (419, 79), (420, 81), (450, 73), (477, 61), (42, 31), (57, 39), (66, 43), (69, 45), (72, 47), (76, 55), (77, 57), (430, 309), (431, 314), (476, 217), (415, 317), (235, 301), (241, 313), (244, 325), (245, 327), (422, 229), (386, 222), (406, 232), (224, 0)],
  [(420, 81), (96, 63), (103, 71), (112, 75), (121, 83), (346, 0)],
  [(420, 81), (95, 63), (102, 71), (111, 75), (120, 83), (346, 0)],
  [(396, 51), (402, 89), (407, 41), (409, 231), (450, 73), (477, 61), (479, 87), (480, 85), (235, 301), (239, 309), (241, 313), (242, 317), (244, 325), (245, 327), (405, 237), (422, 229), (424, 217), (406, 232), (221, 219), (224, 223), (232, 235), (234, 239), (472, 55), (460, 49), (394, 37), (347, 0)],
  [(396, 51), (402, 89), (450, 73), (477, 61), (479, 87), (480, 85), (481, 315), (457, 23), (462, 21), (390, 15), (431, 4), (3, 19), (391, 37), (392, 49), (347, 0)],
  [(477, 61), (479, 87), (480, 85), (167, 185), (178, 197), (179, 199), (182, 209), (459, 0)],
  [(450, 73), (477, 61), (479, 87), (480, 85), (468, 198), (426, 191), (191, 197), (475, 0)],
  [(447, 137), (451, 359), (448, 354), (251, 331), (258, 337), (269, 343), (278, 349), (281, 351), (446, 0)],
  [(450, 73), (451, 359), (477, 61), (479, 87), (480, 85), (467, 183), (431, 4), (462, 21), (0, 9), (483, 187), (484, 184), (168, 189), (171, 199), (172, 201), (173, 203), (174, 205), (175, 207), (176, 209), (436, 383), (441, 424), (323, 423), (327, 435), (328, 437), (330, 441), (331, 443), (332, 447), (485, 356), (252, 331), (259, 337), (270, 343), (279, 349), (282, 351), (283, 355), (439, 388), (294, 363), (306, 373), (310, 375), (314, 377), (318, 381), (388, 0)],
  [(450, 73), (477, 61), (479, 87), (480, 85), (482, 62), (486, 22), (462, 21), (94, 83), (5, 5), (16, 11), (36, 29), (345, 0)],
  [(402, 89), (450, 73), (477, 61), (479, 87), (480, 85), (26, 23), (390, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(396, 51), (400, 59), (407, 41), (409, 231), (450, 73), (477, 61), (479, 87), (480, 85), (488, 15), (405, 237), (430, 309), (431, 314), (235, 301), (241, 313), (242, 317), (244, 325), (245, 327), (422, 229), (424, 217), (406, 232), (221, 219), (224, 223), (232, 235), (234, 239), (472, 55), (478, 49), (394, 37), (399, 0)],
  [(450, 73), (477, 61), (479, 87), (480, 85), (488, 15), (462, 21), (487, 314), (391, 37), (392, 49), (235, 301), (239, 309), (241, 313), (242, 317), (244, 325), (245, 327), (421, 235), (423, 0)],
  [(490, 18), (3, 5), (30, 23), (489, 0)],
  [(451, 359), (288, 361), (294, 363), (302, 367), (306, 373), (310, 375), (316, 379), (318, 381), (319, 383), (440, 0)],
  [(296, 365), (303, 373), (307, 377), (308, 379), (309, 381), (310, 389), (375, 0)],
  [(286, 361), (289, 363), (295, 373), (296, 375), (297, 377), (298, 381), (299, 383), (300, 389), (473, 356), (259, 337), (279, 349), (376, 0)],
  [(447, 137), (451, 359), (251, 331), (258, 337), (269, 343), (278, 349), (281, 351), (283, 357), (446, 0)],
  [(292, 379), (293, 381), (375, 0)],
  [(493, 375), (496, 363), (382, 382), (315, 379), (317, 381), (375, 0)],
  [(480, 85), (287, 361), (291, 363), (297, 365), (301, 367), (304, 373), (307, 375), (311, 379), (312, 381), (313, 383), (314, 389), (370, 0)],
  [(498, 377), (493, 375), (497, 372), (290, 363), (305, 383), (382, 0)],
  [(402, 89), (479, 87), (480, 85), (359, 436), (321, 421), (324, 423), (333, 427), (335, 435), (338, 441), (339, 443), (381, 0)],
  [(451, 359), (493, 375), (473, 356), (494, 365), (252, 331), (259, 337), (279, 349), (282, 351), (498, 377), (499, 388), (288, 361), (294, 363), (302, 367), (306, 373), (316, 379), (318, 381), (319, 383), (492, 425), (500, 438), (325, 423), (336, 435), (337, 437), (340, 441), (341, 443), (342, 447), (388, 0)],
  [(480, 85), (287, 361), (291, 363), (297, 365), (301, 367), (304, 373), (307, 375), (311, 379), (312, 381), (313, 383), (314, 389), (370, 0)],
  [(94, 63), (101, 71), (110, 75), (482, 0)],
  [(89, 71), (91, 75), (491, 0)],
  [(477, 61), (479, 87), (480, 85), (503, 83), (504, 63), (248, 343), (251, 355), (252, 357), (470, 217), (473, 0)],
  [(477, 61), (479, 87), (480, 85), (503, 83), (504, 63), (255, 343), (258, 355), (259, 357), (470, 217), (473, 0)],
  [(477, 61), (479, 87), (480, 85), (503, 83), (504, 63), (267, 343), (278, 355), (279, 357), (470, 217), (473, 0)],
  [(10, 9), (20, 13), (25, 21), (26, 23), (27, 25), (28, 27), (357, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(450, 73), (477, 61), (479, 87), (480, 85), (503, 83), (5, 5), (16, 11), (26, 15), (30, 19), (33, 21), (36, 29), (345, 0)],
  [(450, 73), (479, 87), (480, 85), (509, 23), (9, 9), (13, 13), (14, 19), (15, 21), (17, 25), (18, 27), (19, 29), (429, 0)],
  [(402, 89), (420, 81), (450, 73), (477, 61), (479, 87), (480, 85), (503, 83), (504, 63), (509, 23), (510, 11), (427, 13), (368, 186), (178, 197), (458, 19), (361, 4), (428, 27), (0, 9), (6, 25), (357, 0)],
  [(451, 359), (477, 61), (479, 87), (480, 85), (503, 83), (504, 63), (163, 183), (179, 187), (184, 189), (195, 201), (196, 203), (197, 205), (198, 207), (199, 209), (470, 217), (501, 342), (270, 357), (471, 439), (435, 437), (448, 425), (359, 0)],
  [(402, 89), (450, 73), (477, 61), (479, 87), (480, 85), (509, 23), (0, 5), (9, 11), (10, 15), (11, 19), (12, 21), (361, 0)],
  [(402, 89), (420, 81), (450, 73), (479, 87), (480, 85), (503, 83), (504, 63), (509, 23), (513, 9), (469, 424), (368, 190), (161, 183), (183, 189), (187, 203), (485, 0)],
  [(447, 137), (451, 359), (505, 331), (506, 337), (507, 349), (509, 23), (513, 9), (269, 343), (281, 351), (283, 357), (514, 184), (159, 183), (168, 189), (173, 203), (446, 0)],
  [(451, 359), (477, 61), (479, 87), (480, 85), (503, 83), (504, 63), (159, 183), (167, 187), (168, 189), (169, 191), (171, 199), (172, 201), (173, 203), (174, 205), (175, 207), (176, 209), (470, 217), (452, 424), (501, 342), (448, 356), (270, 0)],
  [(402, 89), (420, 81), (450, 73), (477, 61), (479, 87), (480, 85), (503, 83), (504, 63), (515, 355), (454, 207), (470, 217), (516, 185), (368, 190), (514, 356), (161, 183), (183, 189), (187, 203), (188, 205), (190, 209), (270, 343), (501, 0)],
  [(477, 61), (479, 87), (480, 85), (503, 83), (504, 63), (270, 343), (283, 355), (454, 207), (470, 217), (501, 0)],
  [(447, 137), (138, 125), (142, 133), (146, 139), (147, 141), (148, 147), (149, 149), (348, 0)],
  [(447, 137), (451, 359), (505, 331), (506, 337), (507, 349), (131, 123), (138, 135), (140, 143), (372, 0)],
  [(447, 137), (509, 23), (513, 9), (123, 121), (131, 125), (132, 133), (134, 139), (135, 141), (136, 147), (137, 149), (356, 0)],
  [(447, 137), (451, 359), (505, 331), (506, 337), (507, 349), (509, 23), (513, 9), (521, 123), (358, 354), (281, 351), (372, 142), (442, 147), (444, 139), (144, 133), (156, 141), (158, 149), (356, 0)],
  [(451, 359), (512, 199), (516, 185), (448, 425), (469, 0)],
  [(161, 183), (177, 187), (183, 189), (187, 203), (523, 354), (433, 121), (519, 135), (269, 343), (281, 351), (522, 124), (520, 0)],
  [(402, 89), (420, 81), (450, 73), (479, 87), (480, 85), (503, 83), (504, 63), (524, 191), (523, 354), (368, 184), (269, 343), (281, 351), (159, 183), (168, 189), (173, 203), (520, 125), (433, 121), (519, 135), (522, 0)],
  [(402, 89), (420, 81), (450, 73), (479, 87), (480, 85), (502, 377), (503, 83), (504, 63), (505, 331), (506, 337), (507, 349), (517, 20), (25, 15), (525, 356), (270, 343), (282, 351), (283, 355), (516, 185), (368, 190), (469, 424), (161, 183), (183, 189), (187, 203), (188, 205), (492, 389), (438, 0)],
  [(450, 73), (477, 61), (479, 87), (480, 85), (509, 23), (513, 9), (526, 186), (427, 13), (167, 185), (177, 191), (178, 197), (182, 209), (508, 15), (511, 20), (34, 25), (35, 27), (371, 0)],
  [(509, 23), (513, 9), (527, 198), (163, 183), (179, 187), (184, 189), (196, 203), (197, 205), (199, 209), (512, 354), (433, 121), (519, 135), (518, 357), (269, 343), (281, 351), (495, 20), (520, 125), (25, 15), (522, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(402, 89), (420, 81), (450, 73), (479, 87), (480, 85), (503, 83), (504, 63), (528, 200), (172, 185), (180, 187), (186, 191), (195, 199), (368, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 469 then (if i < 429 then (if i < 409 then hintsAtPart0[i-389]?.getD [] else hintsAtPart1[i-409]?.getD []) else (if i < 449 then hintsAtPart2[i-429]?.getD [] else hintsAtPart3[i-449]?.getD [])) else (if i < 509 then (if i < 489 then hintsAtPart4[i-469]?.getD [] else hintsAtPart5[i-489]?.getD []) else (if i < 529 then hintsAtPart6[i-509]?.getD [] else hintsAtPart7[i-529]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (389+i)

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
theorem allSeedsChunk384 : (List.range' 384 5).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 389) : testSeed i = true := by
  have partition : List.range 389 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 5) := by decide +kernel
  have all : (List.range 389).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384]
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
theorem allRupChunk132 : (List.range' 132 9).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 141) : testRup i = true := by
  have partition : List.range 141 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 9) := by decide +kernel
  have all : (List.range 141).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 389 529 allSeeds
  · intro j lo hi
    have check := allRup (j-389) (by omega)
    have e : 389+(j-389) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29934_aux

theorem PEqualNP.Outside.L_lib_29934 :
    let N : List (List ℕ) := [[1, 3], [2, 11], [4, 8], [1, 9], [5, 12], [6, 7], [0, 7], [0, 1], [4, 5], [2, 10], [1, 2], [2, 4], [5, 13], [6, 14], [5, 6]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 8 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29934_aux.verified M hM
