import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_31153_aux
def base : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20, 27], [20, 21, 27], [21, 22], [22, 23], [23, 24], [24, 25], [25, 26], [0, 26], [0, 1], [21, 22]]
def n : ℕ := 28
def s : ℕ := 0
def t : ℕ := 2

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
  [7, 13],
  [7, 17],
  [7, 21],
  [7, 25],
  [7, 29],
  [7, 33],
  [7, 37],
  [7, 41],
  [7, 45],
  [7, 49],
  [7, 53],
  [9, 11],
  [9, 15],
  [9, 19],
  [9, 23],
  [9, 27],
  [9, 31],
  [9, 35],
  [9, 39]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [9, 43],
  [9, 45],
  [9, 47],
  [9, 49],
  [9, 51],
  [9, 53],
  [9, 55],
  [11, 13],
  [11, 17],
  [11, 21],
  [11, 25],
  [11, 29],
  [11, 33],
  [11, 37],
  [11, 41],
  [11, 45],
  [11, 49],
  [11, 53],
  [13, 15],
  [13, 19]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [13, 23],
  [13, 27],
  [13, 31],
  [13, 35],
  [13, 39],
  [13, 43],
  [13, 45],
  [13, 47],
  [13, 49],
  [13, 51],
  [13, 53],
  [13, 55],
  [15, 17],
  [15, 21],
  [15, 25],
  [15, 29],
  [15, 33],
  [15, 37],
  [15, 41],
  [15, 45]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [15, 49],
  [15, 53],
  [17, 19],
  [17, 23],
  [17, 27],
  [17, 31],
  [17, 35],
  [17, 39],
  [17, 43],
  [17, 45],
  [17, 47],
  [17, 49],
  [17, 51],
  [17, 53],
  [17, 55],
  [19, 21],
  [19, 25],
  [19, 29],
  [19, 33],
  [19, 37]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [19, 41],
  [19, 45],
  [19, 49],
  [19, 53],
  [21, 23],
  [21, 27],
  [21, 31],
  [21, 35],
  [21, 39],
  [21, 43],
  [21, 45],
  [21, 47],
  [21, 49],
  [21, 51],
  [21, 53],
  [21, 55],
  [23, 25],
  [23, 29],
  [23, 33],
  [23, 37]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [23, 41],
  [23, 45],
  [23, 49],
  [23, 53],
  [25, 27],
  [25, 31],
  [25, 35],
  [25, 39],
  [25, 43],
  [25, 45],
  [25, 47],
  [25, 49],
  [25, 51],
  [25, 53],
  [25, 55],
  [27, 29],
  [27, 33],
  [27, 37],
  [27, 41],
  [27, 45]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [27, 49],
  [27, 53],
  [29, 31],
  [29, 35],
  [29, 39],
  [29, 43],
  [29, 45],
  [29, 47],
  [29, 49],
  [29, 51],
  [29, 53],
  [29, 55],
  [31, 33],
  [31, 37],
  [31, 41],
  [31, 45],
  [31, 49],
  [31, 53],
  [33, 35],
  [33, 39]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [33, 43],
  [33, 45],
  [33, 47],
  [33, 49],
  [33, 51],
  [33, 53],
  [33, 55],
  [35, 37],
  [35, 41],
  [35, 45],
  [35, 49],
  [35, 53],
  [37, 39],
  [37, 43],
  [37, 45],
  [37, 47],
  [37, 49],
  [37, 51],
  [37, 53],
  [37, 55]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [39, 41],
  [39, 45],
  [39, 49],
  [39, 53],
  [41, 43],
  [41, 45],
  [41, 47],
  [41, 49],
  [41, 51],
  [41, 53],
  [41, 55],
  [43, 45],
  [43, 49],
  [43, 53],
  [45, 47],
  [45, 49],
  [45, 51],
  [45, 53],
  [45, 55],
  [47, 49]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [47, 53],
  [49, 51],
  [49, 53],
  [49, 55],
  [51, 53],
  [53, 55],
  [1177, 1181],
  [1177, 1185],
  [1177, 1189],
  [1177, 1193],
  [1177, 1197],
  [1177, 1201],
  [1177, 1205],
  [1177, 1209],
  [1177, 1213],
  [1177, 1217],
  [1177, 1225],
  [1177, 1231],
  [1179, 1185],
  [1179, 1189]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [1181, 1211],
  [1181, 1215],
  [1181, 1227],
  [1181, 1231],
  [1183, 1185],
  [1183, 1189],
  [1185, 1187],
  [1185, 1191],
  [1185, 1195],
  [1185, 1199],
  [1185, 1203],
  [1185, 1207],
  [1185, 1211],
  [1185, 1215],
  [1185, 1227],
  [1185, 1229],
  [1185, 1231],
  [1187, 1189],
  [1189, 1191],
  [1189, 1195]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [1189, 1199],
  [1189, 1203],
  [1189, 1207],
  [1189, 1211],
  [1189, 1215],
  [1189, 1227],
  [1189, 1229],
  [1189, 1231],
  [1193, 1211],
  [1193, 1215],
  [1193, 1227],
  [1193, 1231],
  [1197, 1211],
  [1197, 1215],
  [1197, 1227],
  [1197, 1231],
  [1201, 1211],
  [1201, 1215],
  [1201, 1227],
  [1201, 1231]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [1205, 1211],
  [1205, 1215],
  [1205, 1227],
  [1205, 1231],
  [1209, 1211],
  [1209, 1215],
  [1209, 1227],
  [1209, 1231],
  [1211, 1213],
  [1211, 1217],
  [1211, 1225],
  [1211, 1231],
  [1213, 1215],
  [1213, 1227],
  [1213, 1231],
  [1215, 1217],
  [1215, 1225],
  [1215, 1231],
  [1217, 1227],
  [1217, 1231]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [1225, 1227],
  [1225, 1231],
  [1227, 1231],
  [1289, 1293],
  [1289, 1297],
  [1289, 1301],
  [1289, 1305],
  [1289, 1309],
  [1289, 1313],
  [1289, 1317],
  [1289, 1321],
  [1289, 1325],
  [1289, 1333],
  [1289, 1343],
  [1291, 1293],
  [1291, 1297],
  [1291, 1301],
  [1291, 1305],
  [1291, 1309],
  [1291, 1313]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [1291, 1317],
  [1291, 1321],
  [1291, 1325],
  [1291, 1333],
  [1291, 1343],
  [1293, 1295],
  [1293, 1299],
  [1293, 1303],
  [1293, 1307],
  [1293, 1311],
  [1293, 1315],
  [1293, 1319],
  [1293, 1323],
  [1293, 1327],
  [1293, 1329],
  [1293, 1333],
  [1293, 1341],
  [1295, 1297],
  [1295, 1301],
  [1295, 1305]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [1295, 1309],
  [1295, 1313],
  [1295, 1317],
  [1295, 1321],
  [1295, 1325],
  [1295, 1333],
  [1295, 1343],
  [1297, 1299],
  [1297, 1303],
  [1297, 1307],
  [1297, 1311],
  [1297, 1315],
  [1297, 1319],
  [1297, 1323],
  [1297, 1327],
  [1297, 1329],
  [1297, 1333],
  [1297, 1341],
  [1299, 1301],
  [1299, 1305]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [1299, 1309],
  [1299, 1313],
  [1299, 1317],
  [1299, 1321],
  [1299, 1325],
  [1299, 1333],
  [1299, 1343],
  [1301, 1303],
  [1301, 1307],
  [1301, 1311],
  [1301, 1315],
  [1301, 1319],
  [1301, 1323],
  [1301, 1327],
  [1301, 1329],
  [1301, 1333],
  [1301, 1341],
  [1303, 1305],
  [1303, 1309],
  [1303, 1313]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [1303, 1317],
  [1303, 1321],
  [1303, 1325],
  [1303, 1333],
  [1303, 1343],
  [1305, 1307],
  [1305, 1311],
  [1305, 1315],
  [1305, 1319],
  [1305, 1323],
  [1305, 1327],
  [1305, 1329],
  [1305, 1333],
  [1305, 1341],
  [1307, 1309],
  [1307, 1313],
  [1307, 1317],
  [1307, 1321],
  [1307, 1325],
  [1307, 1333]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [1307, 1343],
  [1309, 1311],
  [1309, 1315],
  [1309, 1319],
  [1309, 1323],
  [1309, 1327],
  [1309, 1329],
  [1309, 1333],
  [1309, 1341],
  [1311, 1313],
  [1311, 1317],
  [1311, 1321],
  [1311, 1325],
  [1311, 1333],
  [1311, 1343],
  [1313, 1315],
  [1313, 1319],
  [1313, 1323],
  [1313, 1327],
  [1313, 1329]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [1313, 1341],
  [1315, 1317],
  [1315, 1321],
  [1315, 1325],
  [1315, 1333],
  [1315, 1343],
  [1317, 1319],
  [1317, 1323],
  [1317, 1327],
  [1317, 1329],
  [1317, 1333],
  [1317, 1341],
  [1319, 1321],
  [1319, 1325],
  [1319, 1333],
  [1319, 1343],
  [1321, 1323],
  [1321, 1327],
  [1321, 1329],
  [1321, 1333]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [1321, 1341],
  [1323, 1325],
  [1323, 1333],
  [1323, 1343],
  [1325, 1327],
  [1325, 1329],
  [1325, 1333],
  [1325, 1341],
  [1327, 1333],
  [1327, 1343],
  [1329, 1343],
  [1331, 1333],
  [1333, 1341],
  [1341, 1343],
  [1403, 1413],
  [1403, 1417],
  [1403, 1421],
  [1403, 1425],
  [1403, 1427],
  [1403, 1429]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [1403, 1433],
  [1403, 1437],
  [1403, 1441],
  [1403, 1445],
  [1403, 1449],
  [1407, 1413],
  [1407, 1417],
  [1407, 1421],
  [1407, 1425],
  [1407, 1427],
  [1407, 1429],
  [1407, 1433],
  [1407, 1437],
  [1407, 1441],
  [1407, 1445],
  [1407, 1449],
  [1411, 1413],
  [1411, 1417],
  [1411, 1421],
  [1411, 1425]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [1411, 1427],
  [1411, 1429],
  [1411, 1433],
  [1411, 1437],
  [1411, 1441],
  [1411, 1445],
  [1411, 1449],
  [1413, 1415],
  [1413, 1419],
  [1413, 1423],
  [1413, 1427],
  [1413, 1431],
  [1413, 1435],
  [1413, 1439],
  [1413, 1443],
  [1413, 1447],
  [1415, 1417],
  [1415, 1421],
  [1415, 1425],
  [1415, 1427]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [1415, 1429],
  [1415, 1433],
  [1415, 1437],
  [1415, 1441],
  [1415, 1445],
  [1415, 1449],
  [1417, 1419],
  [1417, 1423],
  [1417, 1427],
  [1417, 1431],
  [1417, 1435],
  [1417, 1439],
  [1417, 1441],
  [1417, 1443],
  [1417, 1445],
  [1417, 1447],
  [1417, 1449],
  [1419, 1421],
  [1419, 1425],
  [1419, 1427]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [1419, 1429],
  [1419, 1433],
  [1419, 1437],
  [1419, 1441],
  [1419, 1445],
  [1419, 1449],
  [1421, 1423],
  [1421, 1427],
  [1421, 1431],
  [1421, 1435],
  [1421, 1439],
  [1421, 1441],
  [1421, 1443],
  [1421, 1447],
  [1423, 1425],
  [1423, 1429],
  [1423, 1433],
  [1423, 1437],
  [1423, 1441],
  [1423, 1445]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [1423, 1449],
  [1425, 1427],
  [1425, 1431],
  [1425, 1435],
  [1425, 1439],
  [1425, 1443],
  [1425, 1447],
  [1427, 1429],
  [1427, 1433],
  [1427, 1437],
  [1427, 1439],
  [1427, 1441],
  [1427, 1445],
  [1427, 1449],
  [1429, 1431],
  [1429, 1435],
  [1429, 1439],
  [1429, 1443],
  [1429, 1447],
  [1431, 1433]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [1431, 1437],
  [1431, 1441],
  [1431, 1445],
  [1431, 1449],
  [1433, 1435],
  [1433, 1439],
  [1433, 1443],
  [1433, 1447],
  [1435, 1437],
  [1435, 1441],
  [1435, 1445],
  [1435, 1449],
  [1437, 1439],
  [1437, 1443],
  [1437, 1447],
  [1439, 1441],
  [1439, 1445],
  [1439, 1449],
  [1441, 1445],
  [1441, 1447]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [1441, 1449],
  [1441, 1455],
  [1443, 1445],
  [1443, 1449],
  [1445, 1447],
  [1445, 1455],
  [1447, 1449],
  [1449, 1455],
  [8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52],
  [6, 10, 14, 18, 22, 26, 30, 34, 38, 44, 48, 52, 54],
  [6, 8, 10, 14, 18, 22, 26, 30, 34, 38, 42, 46, 50, 54, 1412, 1416, 1420, 1424, 1428, 1432, 1436, 1440, 1444, 1448],
  [1402, 1406, 1410, 1414, 1418, 1422, 1426, 1430, 1434, 1438, 1440, 1444, 1448],
  [1402, 1406, 1410, 1414, 1418, 1422, 1426, 1430, 1434, 1438, 1444, 1448, 1454],
  [6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 50, 54, 1448],
  [1292, 1296, 1300, 1304, 1308, 1312, 1316, 1320, 1324, 1332, 1342, 1402, 1406, 1410, 1414, 1418, 1422, 1426, 1430, 1434, 1438, 1440, 1442, 1446],
  [1288, 1290, 1294, 1298, 1302, 1306, 1310, 1314, 1318, 1322, 1326, 1328, 1332, 1340],
  [6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 54, 1288, 1340],
  [1180, 1184, 1188, 1192, 1196, 1200, 1204, 1208, 1212, 1216, 1224, 1226, 1402, 1406, 1410, 1414, 1418, 1422, 1426, 1430, 1434, 1438, 1442, 1454],
  [1176, 1178, 1182, 1186, 1190, 1194, 1198, 1202, 1206, 1210, 1214, 1224, 1226, 1228, 1230],
  [6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 42, 48, 52, 1176, 1210, 1214, 1226, 1230]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [1180, 1184, 1188, 1192, 1196, 1200, 1204, 1208, 1212, 1216, 1230, 1288, 1290, 1294, 1298, 1302, 1306, 1310, 1314, 1318, 1322, 1326, 1330, 1340],
  [9, 14, 18, 22, 26, 30, 34, 38, 44, 48, 52, 54],
  [13, 10, 50, 8, 6, 26, 18, 22, 14, 42, 54, 46, 1412, 1416, 1420, 1424, 1428, 1432, 1436, 1440, 1444, 1448],
  [15],
  [39, 20, 8, 12, 28, 52, 24, 40, 16, 32, 36],
  [35, 20, 8, 12, 28, 52, 24, 40, 16, 32, 36],
  [1343, 46, 38, 12, 8, 16, 20, 24, 6, 28, 44, 18, 34, 22, 30, 40, 42, 26, 32, 54, 36, 10],
  [1341, 1402, 1406, 1410, 1414, 1418, 1422, 1426, 1430, 1434, 1438, 1440, 1442, 1446, 8, 38, 12, 46, 16, 20, 24, 6, 28, 44, 18, 34, 22, 30, 40, 42, 26, 32, 54, 36, 10],
  [44, 20, 12, 16, 8, 24, 28, 40, 32, 36, 52],
  [1440, 1442, 8, 50, 6, 18, 22, 10, 42, 34, 30, 46, 54, 26, 1342, 1402, 1406, 1410, 1414, 1418, 1289, 1426, 1422, 1434, 1430, 1438, 38],
  [1441, 1438, 1414, 1418, 1406, 1426, 1422, 1434, 1430, 1410, 1402],
  [1438, 1430, 8, 50, 6, 18, 22, 10, 42, 34, 30, 46, 54, 26, 1342, 1402, 1406, 1410, 1414, 1418, 1289, 1426, 1422, 1434, 38],
  [1439, 38, 8, 50, 6, 18, 22, 10, 42, 34, 30, 46, 54, 26],
  [1305],
  [1309],
  [1327, 1442, 1402, 1446, 1332, 1406, 1410, 1414, 1418, 1426, 1422, 1434, 1430, 1438, 1440],
  [1301],
  [1447, 1434, 1414, 1418, 1406, 1410, 1422, 1426, 1430, 1438, 1402],
  [1434, 1430, 1414, 1418, 1406, 1422, 1426, 1410, 1438, 1402, 1320, 1324, 1316, 1332, 1342, 1296, 1312, 1292, 1440],
  [55]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [44, 12, 8, 24, 1448, 20, 16, 28, 40, 32, 36],
  [1435, 50, 8, 6, 18, 22, 10, 42, 34, 38, 46, 30, 26],
  [1421, 1434, 1414, 1418, 1406, 1444, 1410, 1448, 1438, 1402],
  [1431, 50, 8, 6, 18, 22, 10, 42, 34, 38, 46, 30, 26],
  [1417, 1434, 1414, 1418, 1406, 1444, 1410, 1448, 1430, 1438, 1440, 1402],
  [1423, 50, 8, 6, 18, 22, 10, 42, 34, 38, 46, 30, 26],
  [45, 1402, 8, 1440, 1448, 1414, 1418, 1406, 1410, 1438, 1444],
  [51, 1448],
  [1433, 1438, 1434, 1444, 1422, 1430, 1448, 1440],
  [1427, 30, 1444, 8, 6, 22, 18, 10, 34, 46, 42, 26, 1440, 1448, 38, 1420, 1416, 1432],
  [1429, 1426, 1434, 1448, 1444, 1422, 1430, 1438, 1440],
  [1411, 30, 1444, 8, 6, 22, 18, 10, 34, 46, 42, 26, 1440, 1448, 38, 1420, 1416, 1432, 1428],
  [1413, 1426, 1434, 1448, 1410, 1444, 1422, 1430, 1438, 1440],
  [1419, 30, 1444, 8, 6, 22, 18, 10, 34, 46, 42, 26, 1440, 1448, 38, 1420, 1416, 1432, 1428, 1412],
  [1425, 1426, 1434, 1448, 1410, 1444, 1418, 1422, 1430, 1438, 1440],
  [30, 38, 1434, 1444, 1422, 1430, 1440, 8, 6, 22, 18, 10, 34, 46, 42, 26, 1448, 1420, 1416],
  [31, 1448],
  [26, 42, 1444, 1436, 6, 22, 18, 10, 46, 8, 1416, 1420, 1432, 1428, 1412, 1424, 1440, 1448, 34],
  [27, 1448],
  [1417, 1410, 1418, 1444, 1434, 1448, 1430, 1438, 1440]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [1410, 1418, 1444, 1448, 1440, 8, 6, 22, 18, 10, 34, 46, 42, 38],
  [1411, 22, 1444, 8, 18, 10, 34, 46, 42, 1440, 1448, 38, 6, 1432, 1428],
  [45, 1432, 1444, 1440, 1448, 8, 1428, 1412],
  [43, 1448],
  [47, 1448],
  [35],
  [1417],
  [39],
  [21],
  [49, 12, 1448, 44, 6, 8, 22, 10, 18],
  [12, 10, 1448, 44, 6, 22, 8, 18],
  [10, 18, 6, 22, 44, 1448, 8],
  [11],
  [19],
  [41],
  [49],
  [25],
  [31],
  [29],
  [27]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [33],
  [23],
  [52, 44],
  [44],
  [1297],
  [1315, 1414, 1418, 1406, 1410, 1402, 1426, 1440],
  [1317],
  [1427],
  [1418, 1410, 1332, 1342, 1320, 1324, 1312, 1292, 1440, 1448],
  [1419],
  [1448, 1440, 1444],
  [1293],
  [1325],
  [1410, 1320, 1332, 1342, 1312, 1440],
  [1411],
  [1321],
  [1311, 1448, 1440],
  [1342, 1310, 1322, 1326, 1332, 1440, 1402, 1406, 1414],
  [1448, 1322, 1332, 1440],
  [1310, 1322, 1332, 1440]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [1311, 1440],
  [1440, 1332],
  [1441],
  [1225],
  [1177],
  [1185],
  [1211],
  [1189],
  [1215],
  [1230],
  [1449],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 320 then (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD []))) else (if i < 240 then (if i < 200 then (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD []) else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD [])) else (if i < 280 then (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []) else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD [])))) else (if i < 480 then (if i < 400 then (if i < 360 then (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []) else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD [])) else (if i < 440 then (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD []) else (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []))) else (if i < 560 then (if i < 520 then (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD []) else (if i < 540 then rowsAtPart26[i-520]?.getD [] else rowsAtPart27[i-540]?.getD [])) else (if i < 600 then (if i < 580 then rowsAtPart28[i-560]?.getD [] else rowsAtPart29[i-580]?.getD []) else (if i < 620 then rowsAtPart30[i-600]?.getD [] else (if i < 640 then rowsAtPart31[i-620]?.getD [] else rowsAtPart32[i-640]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 3, 4),
  (1, 0, 3, 6),
  (1, 0, 3, 8),
  (1, 0, 3, 10),
  (1, 0, 3, 12),
  (1, 0, 3, 14),
  (1, 0, 3, 16),
  (1, 0, 3, 18),
  (1, 0, 3, 20),
  (1, 0, 3, 22),
  (1, 0, 3, 24),
  (1, 0, 3, 26),
  (1, 0, 4, 5),
  (1, 0, 4, 7),
  (1, 0, 4, 9),
  (1, 0, 4, 11),
  (1, 0, 4, 13),
  (1, 0, 4, 15),
  (1, 0, 4, 17),
  (1, 0, 4, 19)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 4, 21),
  (1, 0, 4, 22),
  (1, 0, 4, 23),
  (1, 0, 4, 24),
  (1, 0, 4, 25),
  (1, 0, 4, 26),
  (1, 0, 4, 27),
  (1, 0, 5, 6),
  (1, 0, 5, 8),
  (1, 0, 5, 10),
  (1, 0, 5, 12),
  (1, 0, 5, 14),
  (1, 0, 5, 16),
  (1, 0, 5, 18),
  (1, 0, 5, 20),
  (1, 0, 5, 22),
  (1, 0, 5, 24),
  (1, 0, 5, 26),
  (1, 0, 6, 7),
  (1, 0, 6, 9)
]

def keysAtPart2 : Array (Key) := #[
  (1, 0, 6, 11),
  (1, 0, 6, 13),
  (1, 0, 6, 15),
  (1, 0, 6, 17),
  (1, 0, 6, 19),
  (1, 0, 6, 21),
  (1, 0, 6, 22),
  (1, 0, 6, 23),
  (1, 0, 6, 24),
  (1, 0, 6, 25),
  (1, 0, 6, 26),
  (1, 0, 6, 27),
  (1, 0, 7, 8),
  (1, 0, 7, 10),
  (1, 0, 7, 12),
  (1, 0, 7, 14),
  (1, 0, 7, 16),
  (1, 0, 7, 18),
  (1, 0, 7, 20),
  (1, 0, 7, 22)
]

def keysAtPart3 : Array (Key) := #[
  (1, 0, 7, 24),
  (1, 0, 7, 26),
  (1, 0, 8, 9),
  (1, 0, 8, 11),
  (1, 0, 8, 13),
  (1, 0, 8, 15),
  (1, 0, 8, 17),
  (1, 0, 8, 19),
  (1, 0, 8, 21),
  (1, 0, 8, 22),
  (1, 0, 8, 23),
  (1, 0, 8, 24),
  (1, 0, 8, 25),
  (1, 0, 8, 26),
  (1, 0, 8, 27),
  (1, 0, 9, 10),
  (1, 0, 9, 12),
  (1, 0, 9, 14),
  (1, 0, 9, 16),
  (1, 0, 9, 18)
]

def keysAtPart4 : Array (Key) := #[
  (1, 0, 9, 20),
  (1, 0, 9, 22),
  (1, 0, 9, 24),
  (1, 0, 9, 26),
  (1, 0, 10, 11),
  (1, 0, 10, 13),
  (1, 0, 10, 15),
  (1, 0, 10, 17),
  (1, 0, 10, 19),
  (1, 0, 10, 21),
  (1, 0, 10, 22),
  (1, 0, 10, 23),
  (1, 0, 10, 24),
  (1, 0, 10, 25),
  (1, 0, 10, 26),
  (1, 0, 10, 27),
  (1, 0, 11, 12),
  (1, 0, 11, 14),
  (1, 0, 11, 16),
  (1, 0, 11, 18)
]

def keysAtPart5 : Array (Key) := #[
  (1, 0, 11, 20),
  (1, 0, 11, 22),
  (1, 0, 11, 24),
  (1, 0, 11, 26),
  (1, 0, 12, 13),
  (1, 0, 12, 15),
  (1, 0, 12, 17),
  (1, 0, 12, 19),
  (1, 0, 12, 21),
  (1, 0, 12, 22),
  (1, 0, 12, 23),
  (1, 0, 12, 24),
  (1, 0, 12, 25),
  (1, 0, 12, 26),
  (1, 0, 12, 27),
  (1, 0, 13, 14),
  (1, 0, 13, 16),
  (1, 0, 13, 18),
  (1, 0, 13, 20),
  (1, 0, 13, 22)
]

def keysAtPart6 : Array (Key) := #[
  (1, 0, 13, 24),
  (1, 0, 13, 26),
  (1, 0, 14, 15),
  (1, 0, 14, 17),
  (1, 0, 14, 19),
  (1, 0, 14, 21),
  (1, 0, 14, 22),
  (1, 0, 14, 23),
  (1, 0, 14, 24),
  (1, 0, 14, 25),
  (1, 0, 14, 26),
  (1, 0, 14, 27),
  (1, 0, 15, 16),
  (1, 0, 15, 18),
  (1, 0, 15, 20),
  (1, 0, 15, 22),
  (1, 0, 15, 24),
  (1, 0, 15, 26),
  (1, 0, 16, 17),
  (1, 0, 16, 19)
]

def keysAtPart7 : Array (Key) := #[
  (1, 0, 16, 21),
  (1, 0, 16, 22),
  (1, 0, 16, 23),
  (1, 0, 16, 24),
  (1, 0, 16, 25),
  (1, 0, 16, 26),
  (1, 0, 16, 27),
  (1, 0, 17, 18),
  (1, 0, 17, 20),
  (1, 0, 17, 22),
  (1, 0, 17, 24),
  (1, 0, 17, 26),
  (1, 0, 18, 19),
  (1, 0, 18, 21),
  (1, 0, 18, 22),
  (1, 0, 18, 23),
  (1, 0, 18, 24),
  (1, 0, 18, 25),
  (1, 0, 18, 26),
  (1, 0, 18, 27)
]

def keysAtPart8 : Array (Key) := #[
  (1, 0, 19, 20),
  (1, 0, 19, 22),
  (1, 0, 19, 24),
  (1, 0, 19, 26),
  (1, 0, 20, 21),
  (1, 0, 20, 22),
  (1, 0, 20, 23),
  (1, 0, 20, 24),
  (1, 0, 20, 25),
  (1, 0, 20, 26),
  (1, 0, 20, 27),
  (1, 0, 21, 22),
  (1, 0, 21, 24),
  (1, 0, 21, 26),
  (1, 0, 22, 23),
  (1, 0, 22, 24),
  (1, 0, 22, 25),
  (1, 0, 22, 26),
  (1, 0, 22, 27),
  (1, 0, 23, 24)
]

def keysAtPart9 : Array (Key) := #[
  (1, 0, 23, 26),
  (1, 0, 24, 25),
  (1, 0, 24, 26),
  (1, 0, 24, 27),
  (1, 0, 25, 26),
  (1, 0, 26, 27),
  (1, 21, 0, 2),
  (1, 21, 0, 4),
  (1, 21, 0, 6),
  (1, 21, 0, 8),
  (1, 21, 0, 10),
  (1, 21, 0, 12),
  (1, 21, 0, 14),
  (1, 21, 0, 16),
  (1, 21, 0, 18),
  (1, 21, 0, 20),
  (1, 21, 0, 24),
  (1, 21, 0, 27),
  (1, 21, 1, 4),
  (1, 21, 1, 6)
]

def keysAtPart10 : Array (Key) := #[
  (1, 21, 2, 17),
  (1, 21, 2, 19),
  (1, 21, 2, 25),
  (1, 21, 2, 27),
  (1, 21, 3, 4),
  (1, 21, 3, 6),
  (1, 21, 4, 5),
  (1, 21, 4, 7),
  (1, 21, 4, 9),
  (1, 21, 4, 11),
  (1, 21, 4, 13),
  (1, 21, 4, 15),
  (1, 21, 4, 17),
  (1, 21, 4, 19),
  (1, 21, 4, 25),
  (1, 21, 4, 26),
  (1, 21, 4, 27),
  (1, 21, 5, 6),
  (1, 21, 6, 7),
  (1, 21, 6, 9)
]

def keysAtPart11 : Array (Key) := #[
  (1, 21, 6, 11),
  (1, 21, 6, 13),
  (1, 21, 6, 15),
  (1, 21, 6, 17),
  (1, 21, 6, 19),
  (1, 21, 6, 25),
  (1, 21, 6, 26),
  (1, 21, 6, 27),
  (1, 21, 8, 17),
  (1, 21, 8, 19),
  (1, 21, 8, 25),
  (1, 21, 8, 27),
  (1, 21, 10, 17),
  (1, 21, 10, 19),
  (1, 21, 10, 25),
  (1, 21, 10, 27),
  (1, 21, 12, 17),
  (1, 21, 12, 19),
  (1, 21, 12, 25),
  (1, 21, 12, 27)
]

def keysAtPart12 : Array (Key) := #[
  (1, 21, 14, 17),
  (1, 21, 14, 19),
  (1, 21, 14, 25),
  (1, 21, 14, 27),
  (1, 21, 16, 17),
  (1, 21, 16, 19),
  (1, 21, 16, 25),
  (1, 21, 16, 27),
  (1, 21, 17, 18),
  (1, 21, 17, 20),
  (1, 21, 17, 24),
  (1, 21, 17, 27),
  (1, 21, 18, 19),
  (1, 21, 18, 25),
  (1, 21, 18, 27),
  (1, 21, 19, 20),
  (1, 21, 19, 24),
  (1, 21, 19, 27),
  (1, 21, 20, 25),
  (1, 21, 20, 27)
]

def keysAtPart13 : Array (Key) := #[
  (1, 21, 24, 25),
  (1, 21, 24, 27),
  (1, 21, 25, 27),
  (1, 23, 0, 2),
  (1, 23, 0, 4),
  (1, 23, 0, 6),
  (1, 23, 0, 8),
  (1, 23, 0, 10),
  (1, 23, 0, 12),
  (1, 23, 0, 14),
  (1, 23, 0, 16),
  (1, 23, 0, 18),
  (1, 23, 0, 22),
  (1, 23, 0, 27),
  (1, 23, 1, 2),
  (1, 23, 1, 4),
  (1, 23, 1, 6),
  (1, 23, 1, 8),
  (1, 23, 1, 10),
  (1, 23, 1, 12)
]

def keysAtPart14 : Array (Key) := #[
  (1, 23, 1, 14),
  (1, 23, 1, 16),
  (1, 23, 1, 18),
  (1, 23, 1, 22),
  (1, 23, 1, 27),
  (1, 23, 2, 3),
  (1, 23, 2, 5),
  (1, 23, 2, 7),
  (1, 23, 2, 9),
  (1, 23, 2, 11),
  (1, 23, 2, 13),
  (1, 23, 2, 15),
  (1, 23, 2, 17),
  (1, 23, 2, 19),
  (1, 23, 2, 20),
  (1, 23, 2, 22),
  (1, 23, 2, 26),
  (1, 23, 3, 4),
  (1, 23, 3, 6),
  (1, 23, 3, 8)
]

def keysAtPart15 : Array (Key) := #[
  (1, 23, 3, 10),
  (1, 23, 3, 12),
  (1, 23, 3, 14),
  (1, 23, 3, 16),
  (1, 23, 3, 18),
  (1, 23, 3, 22),
  (1, 23, 3, 27),
  (1, 23, 4, 5),
  (1, 23, 4, 7),
  (1, 23, 4, 9),
  (1, 23, 4, 11),
  (1, 23, 4, 13),
  (1, 23, 4, 15),
  (1, 23, 4, 17),
  (1, 23, 4, 19),
  (1, 23, 4, 20),
  (1, 23, 4, 22),
  (1, 23, 4, 26),
  (1, 23, 5, 6),
  (1, 23, 5, 8)
]

def keysAtPart16 : Array (Key) := #[
  (1, 23, 5, 10),
  (1, 23, 5, 12),
  (1, 23, 5, 14),
  (1, 23, 5, 16),
  (1, 23, 5, 18),
  (1, 23, 5, 22),
  (1, 23, 5, 27),
  (1, 23, 6, 7),
  (1, 23, 6, 9),
  (1, 23, 6, 11),
  (1, 23, 6, 13),
  (1, 23, 6, 15),
  (1, 23, 6, 17),
  (1, 23, 6, 19),
  (1, 23, 6, 20),
  (1, 23, 6, 22),
  (1, 23, 6, 26),
  (1, 23, 7, 8),
  (1, 23, 7, 10),
  (1, 23, 7, 12)
]

def keysAtPart17 : Array (Key) := #[
  (1, 23, 7, 14),
  (1, 23, 7, 16),
  (1, 23, 7, 18),
  (1, 23, 7, 22),
  (1, 23, 7, 27),
  (1, 23, 8, 9),
  (1, 23, 8, 11),
  (1, 23, 8, 13),
  (1, 23, 8, 15),
  (1, 23, 8, 17),
  (1, 23, 8, 19),
  (1, 23, 8, 20),
  (1, 23, 8, 22),
  (1, 23, 8, 26),
  (1, 23, 9, 10),
  (1, 23, 9, 12),
  (1, 23, 9, 14),
  (1, 23, 9, 16),
  (1, 23, 9, 18),
  (1, 23, 9, 22)
]

def keysAtPart18 : Array (Key) := #[
  (1, 23, 9, 27),
  (1, 23, 10, 11),
  (1, 23, 10, 13),
  (1, 23, 10, 15),
  (1, 23, 10, 17),
  (1, 23, 10, 19),
  (1, 23, 10, 20),
  (1, 23, 10, 22),
  (1, 23, 10, 26),
  (1, 23, 11, 12),
  (1, 23, 11, 14),
  (1, 23, 11, 16),
  (1, 23, 11, 18),
  (1, 23, 11, 22),
  (1, 23, 11, 27),
  (1, 23, 12, 13),
  (1, 23, 12, 15),
  (1, 23, 12, 17),
  (1, 23, 12, 19),
  (1, 23, 12, 20)
]

def keysAtPart19 : Array (Key) := #[
  (1, 23, 12, 26),
  (1, 23, 13, 14),
  (1, 23, 13, 16),
  (1, 23, 13, 18),
  (1, 23, 13, 22),
  (1, 23, 13, 27),
  (1, 23, 14, 15),
  (1, 23, 14, 17),
  (1, 23, 14, 19),
  (1, 23, 14, 20),
  (1, 23, 14, 22),
  (1, 23, 14, 26),
  (1, 23, 15, 16),
  (1, 23, 15, 18),
  (1, 23, 15, 22),
  (1, 23, 15, 27),
  (1, 23, 16, 17),
  (1, 23, 16, 19),
  (1, 23, 16, 20),
  (1, 23, 16, 22)
]

def keysAtPart20 : Array (Key) := #[
  (1, 23, 16, 26),
  (1, 23, 17, 18),
  (1, 23, 17, 22),
  (1, 23, 17, 27),
  (1, 23, 18, 19),
  (1, 23, 18, 20),
  (1, 23, 18, 22),
  (1, 23, 18, 26),
  (1, 23, 19, 22),
  (1, 23, 19, 27),
  (1, 23, 20, 27),
  (1, 23, 21, 22),
  (1, 23, 22, 26),
  (1, 23, 26, 27),
  (1, 25, 1, 6),
  (1, 25, 1, 8),
  (1, 25, 1, 10),
  (1, 25, 1, 12),
  (1, 25, 1, 13),
  (1, 25, 1, 14)
]

def keysAtPart21 : Array (Key) := #[
  (1, 25, 1, 16),
  (1, 25, 1, 18),
  (1, 25, 1, 20),
  (1, 25, 1, 22),
  (1, 25, 1, 24),
  (1, 25, 3, 6),
  (1, 25, 3, 8),
  (1, 25, 3, 10),
  (1, 25, 3, 12),
  (1, 25, 3, 13),
  (1, 25, 3, 14),
  (1, 25, 3, 16),
  (1, 25, 3, 18),
  (1, 25, 3, 20),
  (1, 25, 3, 22),
  (1, 25, 3, 24),
  (1, 25, 5, 6),
  (1, 25, 5, 8),
  (1, 25, 5, 10),
  (1, 25, 5, 12)
]

def keysAtPart22 : Array (Key) := #[
  (1, 25, 5, 13),
  (1, 25, 5, 14),
  (1, 25, 5, 16),
  (1, 25, 5, 18),
  (1, 25, 5, 20),
  (1, 25, 5, 22),
  (1, 25, 5, 24),
  (1, 25, 6, 7),
  (1, 25, 6, 9),
  (1, 25, 6, 11),
  (1, 25, 6, 13),
  (1, 25, 6, 15),
  (1, 25, 6, 17),
  (1, 25, 6, 19),
  (1, 25, 6, 21),
  (1, 25, 6, 23),
  (1, 25, 7, 8),
  (1, 25, 7, 10),
  (1, 25, 7, 12),
  (1, 25, 7, 13)
]

def keysAtPart23 : Array (Key) := #[
  (1, 25, 7, 14),
  (1, 25, 7, 16),
  (1, 25, 7, 18),
  (1, 25, 7, 20),
  (1, 25, 7, 22),
  (1, 25, 7, 24),
  (1, 25, 8, 9),
  (1, 25, 8, 11),
  (1, 25, 8, 13),
  (1, 25, 8, 15),
  (1, 25, 8, 17),
  (1, 25, 8, 19),
  (1, 25, 8, 20),
  (1, 25, 8, 21),
  (1, 25, 8, 22),
  (1, 25, 8, 23),
  (1, 25, 8, 24),
  (1, 25, 9, 10),
  (1, 25, 9, 12),
  (1, 25, 9, 13)
]

def keysAtPart24 : Array (Key) := #[
  (1, 25, 9, 14),
  (1, 25, 9, 16),
  (1, 25, 9, 18),
  (1, 25, 9, 20),
  (1, 25, 9, 22),
  (1, 25, 9, 24),
  (1, 25, 10, 11),
  (1, 25, 10, 13),
  (1, 25, 10, 15),
  (1, 25, 10, 17),
  (1, 25, 10, 19),
  (1, 25, 10, 20),
  (1, 25, 10, 21),
  (1, 25, 10, 23),
  (1, 25, 11, 12),
  (1, 25, 11, 14),
  (1, 25, 11, 16),
  (1, 25, 11, 18),
  (1, 25, 11, 20),
  (1, 25, 11, 22)
]

def keysAtPart25 : Array (Key) := #[
  (1, 25, 11, 24),
  (1, 25, 12, 13),
  (1, 25, 12, 15),
  (1, 25, 12, 17),
  (1, 25, 12, 19),
  (1, 25, 12, 21),
  (1, 25, 12, 23),
  (1, 25, 13, 14),
  (1, 25, 13, 16),
  (1, 25, 13, 18),
  (1, 25, 13, 19),
  (1, 25, 13, 20),
  (1, 25, 13, 22),
  (1, 25, 13, 24),
  (1, 25, 14, 15),
  (1, 25, 14, 17),
  (1, 25, 14, 19),
  (1, 25, 14, 21),
  (1, 25, 14, 23),
  (1, 25, 15, 16)
]

def keysAtPart26 : Array (Key) := #[
  (1, 25, 15, 18),
  (1, 25, 15, 20),
  (1, 25, 15, 22),
  (1, 25, 15, 24),
  (1, 25, 16, 17),
  (1, 25, 16, 19),
  (1, 25, 16, 21),
  (1, 25, 16, 23),
  (1, 25, 17, 18),
  (1, 25, 17, 20),
  (1, 25, 17, 22),
  (1, 25, 17, 24),
  (1, 25, 18, 19),
  (1, 25, 18, 21),
  (1, 25, 18, 23),
  (1, 25, 19, 20),
  (1, 25, 19, 22),
  (1, 25, 19, 24),
  (1, 25, 20, 22),
  (1, 25, 20, 23)
]

def keysAtPart27 : Array (Key) := #[
  (1, 25, 20, 24),
  (1, 25, 20, 27),
  (1, 25, 21, 22),
  (1, 25, 21, 24),
  (1, 25, 22, 23),
  (1, 25, 22, 27),
  (1, 25, 23, 24),
  (1, 25, 24, 27),
  (2, 178956969, 0, 0),
  (2, 45438289, 0, 0),
  (2, 89478465, 0, 0),
  (2, 89828011, 0, 0),
  (2, 222997163, 0, 0),
  (2, 83886081, 0, 0),
  (2, 79342251, 0, 0),
  (2, 123382443, 0, 0),
  (2, 117440513, 0, 0),
  (2, 204122795, 0, 0),
  (2, 264940203, 0, 0),
  (2, 181010433, 0, 0)
]

def keysAtPart28 : Array (Key) := #[
  (2, 120236715, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 280 then (if i < 140 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 100 then (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)) else (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)))) else (if i < 200 then (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))) else (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0))))) else (if i < 420 then (if i < 340 then (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0))) else (if i < 380 then (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0)) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0)))) else (if i < 500 then (if i < 460 then (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else keysAtPart22[i-440]?.getD (3,0,0,0)) else (if i < 480 then keysAtPart23[i-460]?.getD (3,0,0,0) else keysAtPart24[i-480]?.getD (3,0,0,0))) else (if i < 540 then (if i < 520 then keysAtPart25[i-500]?.getD (3,0,0,0) else keysAtPart26[i-520]?.getD (3,0,0,0)) else (if i < 560 then keysAtPart27[i-540]?.getD (3,0,0,0) else keysAtPart28[i-560]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(0, 7), (12, 11), (549, 0)],
  [(42, 31), (43, 35), (44, 39), (550, 0)],
  [(13, 9), (38, 13), (52, 17), (53, 21), (54, 25), (55, 29), (56, 33), (57, 37), (58, 41), (59, 45), (60, 49), (61, 53), (548, 0)],
  [(161, 45), (162, 49), (548, 0)],
  [(149, 45), (150, 49), (548, 0)],
  [(563, 15), (273, 1289), (413, 1341), (556, 0)],
  [(296, 1293), (317, 1297), (336, 1301), (353, 1305), (368, 1309), (380, 1313), (391, 1317), (400, 1321), (407, 1325), (412, 1333), (413, 1343), (554, 0)],
  [(563, 15), (548, 48), (564, 39), (565, 35), (10, 7), (36, 11), (82, 19), (102, 23), (120, 27), (136, 31), (172, 43), (179, 47), (181, 51), (183, 55), (553, 1448), (566, 1343), (424, 1403), (435, 1407), (446, 1411), (465, 1415), (485, 1419), (500, 1423), (513, 1427), (523, 1431), (531, 1435), (537, 1439), (540, 1441), (543, 1443), (546, 1447), (567, 1341), (556, 1288), (263, 1293), (264, 1297), (265, 1301), (266, 1305), (267, 1309), (268, 1313), (269, 1317), (270, 1321), (271, 1325), (272, 1333), (554, 0)],
  [(563, 15), (263, 1293), (264, 1297), (265, 1301), (266, 1305), (267, 1309), (268, 1313), (269, 1317), (270, 1321), (271, 1325), (272, 1333), (554, 1446), (455, 1413), (475, 1417), (493, 1421), (506, 1425), (518, 1429), (527, 1433), (534, 1437), (544, 1445), (546, 1449), (550, 0)],
  [(538, 1445), (540, 1449), (541, 1455), (552, 0)],
  [(563, 15), (570, 1441), (569, 1442), (454, 1413), (473, 1417), (492, 1421), (505, 1425), (517, 1429), (526, 1433), (533, 1437), (542, 1445), (543, 1449), (550, 0)],
  [(563, 15), (453, 1413), (471, 1417), (490, 1421), (504, 1425), (516, 1429), (525, 1433), (532, 1437), (535, 1441), (536, 1445), (537, 1449), (550, 0)],
  [(266, 1289), (277, 1291), (299, 1295), (319, 1299), (337, 1303), (345, 1307), (346, 1311), (347, 1315), (348, 1319), (349, 1323), (350, 1327), (351, 1329), (352, 1333), (353, 1341), (555, 0)],
  [(267, 1289), (278, 1291), (300, 1295), (320, 1299), (338, 1303), (354, 1307), (361, 1311), (362, 1315), (363, 1319), (364, 1323), (365, 1327), (366, 1329), (367, 1333), (368, 1341), (555, 0)],
  [(573, 1305), (574, 1309), (293, 1293), (314, 1297), (333, 1301), (378, 1313), (388, 1317), (397, 1321), (404, 1325), (409, 1343), (554, 0)],
  [(265, 1289), (276, 1291), (298, 1295), (318, 1299), (327, 1303), (328, 1307), (329, 1311), (330, 1315), (331, 1319), (332, 1323), (333, 1327), (334, 1329), (335, 1333), (336, 1341), (555, 0)],
  [(539, 1441), (544, 1445), (546, 1449), (551, 0)],
  [(573, 1305), (574, 1309), (576, 1301), (577, 1447), (554, 1442), (542, 1445), (543, 1449), (551, 0)],
  [(26, 9), (51, 13), (74, 17), (95, 21), (114, 25), (131, 29), (146, 33), (159, 37), (170, 41), (178, 45), (185, 53), (568, 0)],
  [(563, 15), (579, 55), (568, 52), (11, 7), (37, 11), (83, 19), (103, 23), (121, 27), (137, 31), (151, 35), (163, 39), (173, 43), (180, 47), (184, 51), (553, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(563, 15), (579, 55), (452, 1413), (470, 1417), (489, 1421), (503, 1425), (515, 1429), (524, 1433), (528, 1437), (529, 1441), (530, 1445), (531, 1449), (550, 0)],
  [(486, 1423), (487, 1427), (488, 1431), (491, 1441), (551, 0)],
  [(563, 15), (579, 55), (451, 1413), (469, 1417), (488, 1421), (502, 1425), (514, 1429), (519, 1433), (520, 1437), (521, 1441), (522, 1445), (523, 1449), (550, 0)],
  [(467, 1423), (468, 1427), (551, 0)],
  [(563, 15), (579, 55), (449, 1413), (467, 1417), (486, 1421), (494, 1425), (495, 1429), (496, 1433), (497, 1437), (498, 1441), (499, 1445), (500, 1449), (550, 0)],
  [(563, 15), (579, 55), (9, 7), (35, 11), (81, 19), (101, 23), (119, 27), (135, 31), (149, 35), (161, 39), (171, 43), (174, 47), (176, 51), (581, 1435), (583, 1431), (585, 1423), (582, 1421), (584, 1417), (551, 1426), (450, 1413), (501, 1425), (507, 1429), (508, 1433), (509, 1437), (550, 0)],
  [(24, 9), (49, 13), (72, 17), (93, 21), (112, 25), (129, 29), (144, 33), (157, 37), (168, 41), (176, 45), (580, 0)],
  [(420, 1403), (431, 1407), (442, 1411), (461, 1415), (481, 1419), (508, 1427), (551, 0)],
  [(563, 15), (579, 55), (450, 1413), (501, 1425), (507, 1429), (509, 1437), (587, 51), (550, 0)],
  [(419, 1403), (430, 1407), (441, 1411), (460, 1415), (480, 1419), (551, 0)],
  [(563, 15), (579, 55), (436, 1413), (439, 1425), (443, 1437), (587, 51), (550, 0)],
  [(414, 1403), (425, 1407), (447, 1415), (448, 1419), (551, 0)],
  [(563, 15), (579, 55), (478, 1425), (482, 1437), (587, 51), (550, 0)],
  [(417, 1403), (428, 1407), (458, 1415), (551, 0)],
  [(563, 15), (579, 55), (587, 51), (572, 1439), (588, 1433), (589, 1427), (590, 1429), (591, 1411), (592, 1413), (593, 1419), (594, 1425), (550, 1436), (421, 1403), (432, 1407), (462, 1415), (551, 0)],
  [(17, 9), (42, 13), (65, 17), (86, 21), (105, 25), (122, 29), (132, 33), (133, 37), (134, 41), (135, 45), (580, 0)],
  [(563, 15), (579, 55), (587, 51), (596, 31), (562, 13), (550, 38), (67, 17), (88, 21), (107, 25), (124, 29), (139, 33), (152, 37), (160, 41), (163, 53), (564, 0)],
  [(16, 9), (41, 13), (64, 17), (85, 21), (104, 25), (115, 29), (116, 33), (117, 37), (118, 41), (119, 45), (580, 0)],
  [(415, 1403), (426, 1407), (456, 1415), (584, 0)],
  [(579, 55), (587, 51), (596, 31), (598, 27), (572, 1439), (581, 1435), (583, 1431), (585, 1423), (599, 1417), (595, 1420), (416, 1403), (427, 1407), (457, 1415), (582, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(436, 1413), (437, 1417), (438, 1421), (439, 1425), (443, 1437), (598, 27), (597, 0)],
  [(9, 7), (35, 11), (81, 19), (101, 23), (119, 27), (135, 31), (149, 35), (161, 39), (171, 43), (174, 47), (601, 1411), (600, 1418), (466, 1417), (477, 1421), (593, 0)],
  [(20, 9), (45, 13), (68, 17), (89, 21), (108, 25), (125, 29), (140, 33), (153, 37), (164, 41), (171, 45), (580, 0)],
  [(22, 9), (47, 13), (70, 17), (91, 21), (110, 25), (127, 29), (142, 33), (155, 37), (166, 41), (174, 45), (580, 0)],
  [(18, 9), (43, 13), (66, 17), (87, 21), (106, 25), (123, 29), (138, 33), (147, 37), (148, 41), (151, 53), (565, 0)],
  [(415, 1403), (426, 1407), (437, 1411), (456, 1415), (466, 1419), (467, 1423), (468, 1427), (469, 1431), (470, 1435), (471, 1439), (472, 1441), (474, 1445), (476, 1449), (551, 0)],
  [(19, 9), (44, 13), (67, 17), (88, 21), (107, 25), (124, 29), (139, 33), (152, 37), (160, 41), (163, 53), (564, 0)],
  [(563, 15), (579, 55), (605, 35), (607, 39), (3, 7), (29, 11), (75, 19), (84, 23), (85, 27), (86, 31), (90, 45), (92, 49), (94, 53), (549, 0)],
  [(608, 21), (71, 17), (111, 25), (128, 29), (143, 33), (156, 37), (167, 41), (580, 0)],
  [(563, 15), (579, 55), (605, 35), (607, 39), (608, 21), (587, 51), (596, 31), (598, 27), (603, 43), (604, 47), (609, 49), (549, 52), (73, 17), (113, 25), (130, 29), (145, 33), (158, 37), (169, 41), (553, 0)],
  [(563, 15), (579, 55), (605, 35), (607, 39), (596, 31), (598, 27), (610, 12), (48, 49), (50, 53), (549, 0)],
  [(608, 21), (12, 9), (27, 13), (28, 17), (30, 25), (31, 29), (32, 33), (33, 37), (34, 41), (35, 45), (37, 53), (568, 0)],
  [(608, 21), (14, 9), (39, 13), (62, 17), (76, 25), (77, 29), (78, 33), (79, 37), (80, 41), (81, 45), (83, 53), (568, 0)],
  [(563, 15), (579, 55), (605, 35), (607, 39), (612, 11), (613, 19), (8, 7), (100, 23), (118, 27), (134, 31), (165, 45), (167, 49), (169, 53), (549, 0)],
  [(608, 21), (614, 41), (23, 9), (48, 13), (71, 17), (111, 25), (128, 29), (143, 33), (156, 37), (175, 45), (182, 53), (568, 0)],
  [(563, 15), (579, 55), (605, 35), (607, 39), (612, 11), (613, 19), (615, 49), (4, 7), (96, 23), (104, 27), (105, 31), (109, 45), (113, 53), (549, 0)],
  [(608, 21), (614, 41), (615, 49), (616, 25), (17, 9), (42, 13), (65, 17), (122, 29), (132, 33), (133, 37), (135, 45), (137, 53), (548, 0)],
  [(563, 15), (579, 55), (605, 35), (607, 39), (612, 11), (613, 19), (615, 49), (617, 31), (5, 7), (97, 23), (115, 27), (126, 45), (130, 53), (549, 0)],
  [(608, 21), (614, 41), (615, 49), (616, 25), (618, 29), (16, 9), (41, 13), (64, 17), (116, 33), (117, 37), (119, 45), (121, 53), (548, 0)],
  [(563, 15), (579, 55), (605, 35), (607, 39), (612, 11), (613, 19), (615, 49), (617, 31), (619, 27), (6, 7), (98, 23), (141, 45), (145, 53), (549, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(608, 21), (614, 41), (615, 49), (616, 25), (618, 29), (620, 33), (15, 9), (40, 13), (63, 17), (99, 37), (101, 45), (103, 53), (548, 0)],
  [(563, 15), (579, 55), (605, 35), (607, 39), (608, 21), (612, 11), (613, 19), (614, 41), (615, 49), (616, 25), (617, 31), (618, 29), (619, 27), (620, 33), (621, 23), (549, 6), (561, 9), (1, 13), (2, 17), (7, 37), (548, 0)],
  [(563, 15), (579, 55), (605, 35), (607, 39), (608, 21), (612, 11), (613, 19), (614, 41), (616, 25), (617, 31), (618, 29), (619, 27), (620, 33), (621, 23), (622, 52), (11, 7), (25, 9), (50, 13), (73, 17), (158, 37), (173, 43), (180, 47), (184, 51), (611, 1448), (566, 1343), (572, 1439), (581, 1435), (583, 1431), (585, 1423), (424, 1403), (435, 1407), (446, 1411), (465, 1415), (485, 1419), (513, 1427), (540, 1441), (543, 1443), (546, 1447), (571, 1289), (567, 1341), (556, 0)],
  [(264, 1289), (275, 1291), (297, 1295), (307, 1299), (308, 1303), (309, 1307), (310, 1311), (311, 1315), (312, 1319), (313, 1323), (314, 1327), (315, 1329), (316, 1333), (317, 1341), (555, 0)],
  [(579, 55), (605, 35), (607, 39), (612, 11), (613, 19), (617, 31), (619, 27), (621, 23), (623, 44), (624, 1297), (290, 1293), (375, 1313), (381, 1317), (382, 1321), (383, 1325), (384, 1333), (385, 1343), (9, 7), (21, 9), (171, 43), (174, 47), (176, 51), (572, 1439), (581, 1435), (583, 1431), (585, 1423), (578, 0)],
  [(269, 1289), (280, 1291), (302, 1295), (322, 1299), (340, 1303), (356, 1307), (370, 1311), (381, 1315), (386, 1319), (387, 1323), (388, 1327), (389, 1329), (390, 1333), (391, 1341), (555, 0)],
  [(623, 44), (418, 1403), (429, 1407), (440, 1411), (459, 1415), (479, 1419), (510, 1439), (511, 1441), (512, 1445), (513, 1449), (21, 9), (586, 0)],
  [(579, 55), (605, 35), (607, 39), (612, 11), (613, 19), (617, 31), (619, 27), (621, 23), (623, 44), (624, 1297), (626, 1317), (627, 1427), (587, 51), (603, 43), (604, 47), (9, 7), (21, 9), (572, 1439), (581, 1435), (583, 1431), (585, 1423), (600, 1444), (423, 1403), (434, 1407), (464, 1415), (578, 0)],
  [(623, 44), (448, 1413), (480, 1429), (481, 1433), (483, 1441), (484, 1445), (485, 1449), (21, 9), (602, 0)],
  [(605, 35), (606, 1417), (607, 39), (612, 11), (613, 19), (617, 31), (619, 27), (621, 23), (623, 44), (629, 1419), (587, 51), (603, 43), (604, 47), (9, 7), (21, 9), (581, 1435), (583, 1431), (585, 1423), (600, 1410), (595, 1420), (438, 0)],
  [(263, 1289), (274, 1291), (285, 1295), (286, 1299), (287, 1303), (288, 1307), (289, 1311), (290, 1315), (291, 1319), (292, 1323), (293, 1327), (294, 1329), (295, 1333), (296, 1341), (555, 0)],
  [(271, 1289), (282, 1291), (304, 1295), (324, 1299), (342, 1303), (358, 1307), (372, 1311), (383, 1315), (393, 1319), (401, 1323), (404, 1327), (405, 1329), (406, 1333), (407, 1341), (555, 0)],
  [(579, 55), (605, 35), (607, 39), (612, 11), (613, 19), (617, 31), (619, 27), (621, 23), (623, 44), (624, 1297), (626, 1317), (627, 1427), (629, 1419), (631, 1293), (632, 1325), (9, 7), (21, 9), (171, 43), (174, 47), (176, 51), (628, 1448), (572, 1439), (581, 1435), (583, 1431), (585, 1423), (424, 1403), (435, 1407), (465, 1415), (578, 0)],
  [(444, 1441), (445, 1445), (446, 1449), (630, 0)],
  [(270, 1289), (281, 1291), (303, 1295), (323, 1299), (341, 1303), (357, 1307), (371, 1311), (382, 1315), (392, 1319), (396, 1323), (397, 1327), (398, 1329), (399, 1333), (400, 1341), (555, 0)],
  [(629, 1419), (631, 1293), (632, 1325), (634, 1411), (635, 1321), (369, 1313), (373, 1333), (374, 1343), (628, 0)],
  [(627, 1427), (629, 1419), (634, 1411), (635, 1321), (625, 1315), (633, 1312), (268, 1289), (279, 1291), (301, 1295), (321, 1299), (339, 1303), (355, 1307), (376, 1319), (379, 1329), (380, 1341), (555, 0)],
  [(627, 1427), (629, 1419), (634, 1411), (630, 1444), (636, 1311), (423, 1403), (434, 1407), (464, 1415), (499, 1423), (522, 1431), (530, 1435), (536, 1439), (542, 1443), (544, 1447), (625, 1315), (575, 1327), (637, 1342), (273, 1289), (284, 1291), (306, 1295), (326, 1299), (344, 1303), (360, 1307), (395, 1319), (410, 1329), (413, 1341), (555, 0)],
  [(627, 1427), (629, 1419), (634, 1411), (638, 1448), (424, 1403), (435, 1407), (465, 1415), (500, 1423), (523, 1431), (531, 1435), (537, 1439), (543, 1443), (546, 1447), (625, 1315), (575, 1327), (637, 1342), (273, 1289), (284, 1291), (306, 1295), (326, 1299), (344, 1303), (360, 1307), (395, 1319), (410, 1329), (413, 1341), (555, 0)],
  [(634, 1411), (635, 1321), (369, 1313), (373, 1333), (374, 1343), (633, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(634, 1411), (635, 1321), (640, 1311), (639, 1322), (377, 1313), (403, 1343), (633, 0)],
  [(627, 1427), (629, 1419), (634, 1411), (422, 1403), (433, 1407), (463, 1415), (498, 1423), (521, 1431), (529, 1435), (535, 1439), (570, 0)],
  [(563, 15), (608, 21), (612, 11), (613, 19), (614, 41), (615, 49), (616, 25), (617, 31), (618, 29), (619, 27), (620, 33), (621, 23), (623, 44), (196, 1177), (250, 1211), (256, 1215), (260, 1227), (261, 1231), (9, 7), (21, 9), (46, 13), (69, 17), (154, 37), (171, 43), (177, 53), (559, 0)],
  [(642, 1441), (186, 1181), (187, 1185), (188, 1189), (189, 1193), (190, 1197), (191, 1201), (192, 1205), (193, 1209), (194, 1213), (195, 1217), (197, 1231), (640, 1311), (641, 1332), (272, 1289), (283, 1291), (305, 1295), (325, 1299), (343, 1303), (359, 1307), (384, 1315), (394, 1319), (402, 1323), (408, 1327), (411, 1331), (412, 1341), (560, 0)],
  [(643, 1225), (644, 1177), (198, 1179), (204, 1183), (206, 1187), (207, 1191), (208, 1195), (209, 1199), (210, 1203), (211, 1207), (212, 1211), (213, 1215), (214, 1227), (215, 1229), (216, 1231), (558, 0)],
  [(642, 1441), (645, 1185), (200, 1181), (223, 1189), (228, 1193), (232, 1197), (236, 1201), (240, 1205), (244, 1209), (248, 1213), (249, 1217), (251, 1231), (640, 1311), (641, 1332), (272, 1289), (283, 1291), (305, 1295), (325, 1299), (343, 1303), (359, 1307), (384, 1315), (394, 1319), (402, 1323), (408, 1327), (411, 1331), (412, 1341), (560, 0)],
  [(643, 1225), (644, 1177), (646, 1211), (199, 1179), (205, 1183), (217, 1187), (218, 1191), (219, 1195), (220, 1199), (221, 1203), (222, 1207), (224, 1215), (225, 1227), (226, 1229), (227, 1231), (558, 0)],
  [(642, 1441), (645, 1185), (647, 1189), (201, 1181), (229, 1193), (233, 1197), (237, 1201), (241, 1205), (245, 1209), (252, 1213), (255, 1217), (257, 1231), (640, 1311), (641, 1332), (272, 1289), (283, 1291), (305, 1295), (325, 1299), (343, 1303), (359, 1307), (384, 1315), (394, 1319), (402, 1323), (408, 1327), (411, 1331), (412, 1341), (560, 0)],
  [(563, 15), (608, 21), (612, 11), (613, 19), (614, 41), (615, 49), (616, 25), (617, 31), (618, 29), (619, 27), (620, 33), (621, 23), (623, 44), (642, 1441), (644, 1177), (645, 1185), (646, 1211), (647, 1189), (648, 1215), (9, 7), (21, 9), (46, 13), (69, 17), (154, 37), (171, 43), (177, 53), (640, 1311), (641, 1332), (559, 1226), (272, 1289), (283, 1291), (305, 1295), (325, 1299), (343, 1303), (359, 1307), (384, 1315), (394, 1319), (402, 1323), (408, 1327), (411, 1331), (412, 1341), (202, 1181), (230, 1193), (234, 1197), (238, 1201), (242, 1205), (246, 1209), (253, 1213), (258, 1217), (560, 0)],
  [(627, 1427), (629, 1419), (634, 1411), (643, 1225), (645, 1185), (647, 1189), (649, 1230), (424, 1403), (435, 1407), (465, 1415), (500, 1423), (523, 1431), (531, 1435), (537, 1439), (543, 1443), (547, 1455), (203, 1181), (231, 1193), (235, 1197), (239, 1201), (243, 1205), (247, 1209), (254, 1213), (259, 1217), (262, 1227), (557, 0)],
  [(579, 55), (605, 35), (607, 39), (612, 11), (613, 19), (617, 31), (619, 27), (621, 23), (623, 44), (627, 1427), (629, 1419), (634, 1411), (642, 1441), (643, 1225), (645, 1185), (647, 1189), (649, 1230), (650, 1449), (9, 7), (21, 9), (171, 43), (174, 47), (176, 51), (203, 1181), (231, 1193), (235, 1197), (239, 1201), (243, 1205), (247, 1209), (254, 1213), (259, 1217), (262, 1227), (630, 1444), (572, 1439), (581, 1435), (583, 1431), (585, 1423), (423, 1403), (434, 1407), (464, 1415), (542, 1443), (545, 1455), (557, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 601 then (if i < 581 then hintsAtPart0[i-561]?.getD [] else hintsAtPart1[i-581]?.getD []) else (if i < 621 then hintsAtPart2[i-601]?.getD [] else (if i < 641 then hintsAtPart3[i-621]?.getD [] else hintsAtPart4[i-641]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (561+i)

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
theorem allSeedsChunk560 : (List.range' 560 1).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 561) : testSeed i = true := by
  have partition : List.range 561 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 1) := by decide +kernel
  have all : (List.range 561).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560]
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
theorem allRupChunk84 : (List.range' 84 7).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 91) : testRup i = true := by
  have partition : List.range 91 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 7) := by decide +kernel
  have all : (List.range 91).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 561 651 allSeeds
  · intro j lo hi
    have check := allRup (j-561) (by omega)
    have e : 561+(j-561) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_31153_aux

theorem PEqualNP.Outside.L_lib_31153 :
    let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20, 27], [20, 21, 27], [21, 22], [22, 23], [23, 24], [24, 25], [25, 26], [0, 26], [0, 1], [21, 22]]
    ∀ M : List (List ℕ), M.length = 28 →
      (∀ v : ℕ, v < 28 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 28 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_31153_aux.verified M hM
