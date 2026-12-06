import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_31290_aux
def base : List (List ℕ) := [[1, 3], [2, 8], [0, 14], [1, 4], [2, 5], [1, 6], [2, 7], [1, 2], [2, 9], [0, 10], [2, 11], [0, 12], [2, 13], [0, 2], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [1, 34], [0, 35], [1, 36], [0, 37], [0, 1]]
def n : ℕ := 38
def s : ℕ := 17
def t : ℕ := 34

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
  [5, 11],
  [5, 17],
  [5, 19],
  [5, 21],
  [5, 23],
  [5, 25],
  [5, 27],
  [5, 33],
  [5, 35],
  [5, 37],
  [5, 39],
  [5, 41],
  [5, 43],
  [5, 45],
  [5, 47],
  [5, 49],
  [5, 51],
  [5, 53],
  [5, 55]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [5, 57],
  [5, 59],
  [5, 61],
  [5, 63],
  [5, 65],
  [5, 67],
  [5, 69],
  [5, 71],
  [5, 75],
  [9, 11],
  [9, 13],
  [9, 15],
  [9, 17],
  [9, 19],
  [9, 21],
  [9, 23],
  [9, 25],
  [9, 27],
  [9, 29],
  [9, 31]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [9, 33],
  [9, 35],
  [9, 37],
  [9, 39],
  [9, 41],
  [9, 43],
  [9, 45],
  [9, 47],
  [9, 49],
  [9, 51],
  [9, 53],
  [9, 55],
  [9, 57],
  [9, 59],
  [9, 61],
  [9, 63],
  [9, 65],
  [9, 67],
  [9, 69],
  [9, 71]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [9, 75],
  [11, 15],
  [11, 17],
  [11, 19],
  [11, 21],
  [11, 23],
  [11, 25],
  [11, 27],
  [11, 29],
  [11, 31],
  [11, 35],
  [11, 37],
  [11, 39],
  [11, 41],
  [11, 43],
  [11, 45],
  [11, 47],
  [11, 51],
  [11, 53],
  [11, 55]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [11, 57],
  [11, 59],
  [11, 61],
  [11, 63],
  [11, 65],
  [11, 67],
  [11, 69],
  [11, 71],
  [13, 17],
  [13, 19],
  [13, 21],
  [13, 23],
  [13, 25],
  [13, 27],
  [13, 35],
  [13, 37],
  [13, 39],
  [13, 41],
  [13, 43],
  [13, 45]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [13, 47],
  [13, 49],
  [13, 51],
  [13, 55],
  [13, 57],
  [13, 59],
  [13, 61],
  [13, 63],
  [13, 65],
  [13, 67],
  [13, 69],
  [13, 71],
  [15, 17],
  [15, 19],
  [15, 21],
  [15, 23],
  [15, 25],
  [15, 27],
  [15, 35],
  [15, 37]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [15, 39],
  [15, 41],
  [15, 43],
  [15, 45],
  [15, 47],
  [15, 49],
  [15, 51],
  [15, 55],
  [15, 57],
  [15, 59],
  [15, 61],
  [15, 63],
  [15, 65],
  [15, 67],
  [15, 69],
  [15, 71],
  [17, 29],
  [17, 31],
  [17, 33],
  [17, 35]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [17, 37],
  [17, 39],
  [17, 41],
  [17, 43],
  [17, 45],
  [17, 47],
  [17, 75],
  [19, 29],
  [19, 31],
  [19, 33],
  [19, 35],
  [19, 37],
  [19, 39],
  [19, 41],
  [19, 43],
  [19, 45],
  [19, 47],
  [19, 49],
  [21, 29],
  [21, 31]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [21, 33],
  [21, 35],
  [21, 37],
  [21, 39],
  [21, 41],
  [21, 43],
  [21, 45],
  [21, 47],
  [21, 49],
  [21, 51],
  [21, 53],
  [21, 55],
  [21, 57],
  [21, 59],
  [21, 61],
  [21, 63],
  [21, 65],
  [21, 67],
  [21, 69],
  [21, 71]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [21, 75],
  [23, 29],
  [23, 31],
  [23, 33],
  [23, 35],
  [23, 37],
  [23, 39],
  [23, 41],
  [23, 43],
  [23, 45],
  [23, 47],
  [23, 49],
  [23, 51],
  [23, 53],
  [23, 55],
  [23, 57],
  [23, 59],
  [23, 61],
  [23, 63],
  [23, 65]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [23, 67],
  [23, 69],
  [23, 71],
  [23, 75],
  [25, 29],
  [25, 31],
  [25, 33],
  [25, 35],
  [25, 37],
  [25, 39],
  [25, 41],
  [25, 43],
  [25, 45],
  [25, 47],
  [25, 49],
  [25, 51],
  [25, 53],
  [25, 55],
  [25, 57],
  [25, 59]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [25, 61],
  [25, 63],
  [25, 65],
  [25, 67],
  [25, 69],
  [25, 71],
  [25, 75],
  [27, 29],
  [27, 31],
  [27, 33],
  [27, 35],
  [27, 37],
  [27, 39],
  [27, 41],
  [27, 43],
  [27, 45],
  [27, 47],
  [27, 49],
  [27, 51],
  [27, 53]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [27, 55],
  [27, 57],
  [27, 59],
  [27, 61],
  [27, 63],
  [27, 65],
  [27, 67],
  [27, 69],
  [27, 71],
  [27, 75],
  [29, 33],
  [29, 35],
  [29, 37],
  [29, 39],
  [29, 41],
  [29, 43],
  [29, 45],
  [29, 47],
  [29, 49],
  [29, 51]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [29, 53],
  [29, 55],
  [29, 57],
  [29, 59],
  [29, 61],
  [29, 63],
  [29, 65],
  [29, 67],
  [29, 69],
  [29, 71],
  [29, 75],
  [31, 35],
  [31, 37],
  [31, 39],
  [31, 41],
  [31, 43],
  [31, 45],
  [31, 47],
  [31, 49],
  [31, 51]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [33, 49],
  [33, 51],
  [33, 53],
  [33, 55],
  [33, 57],
  [33, 59],
  [33, 61],
  [33, 63],
  [33, 65],
  [33, 67],
  [33, 69],
  [33, 71],
  [35, 51],
  [35, 53],
  [35, 55],
  [35, 57],
  [35, 59],
  [35, 61],
  [35, 63],
  [35, 65]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [35, 67],
  [35, 69],
  [35, 71],
  [37, 51],
  [37, 53],
  [37, 55],
  [37, 57],
  [37, 59],
  [37, 61],
  [37, 63],
  [37, 65],
  [37, 67],
  [37, 69],
  [37, 71],
  [39, 51],
  [39, 53],
  [39, 55],
  [39, 57],
  [39, 59],
  [39, 61]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [39, 63],
  [39, 65],
  [39, 67],
  [39, 69],
  [39, 71],
  [41, 51],
  [41, 53],
  [41, 55],
  [41, 57],
  [41, 59],
  [41, 61],
  [41, 63],
  [41, 65],
  [41, 67],
  [41, 69],
  [41, 71],
  [43, 51],
  [43, 53],
  [43, 55],
  [43, 57]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [43, 59],
  [43, 61],
  [43, 63],
  [43, 65],
  [43, 67],
  [43, 69],
  [43, 71],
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
  [45, 71],
  [47, 51],
  [47, 53]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [47, 55],
  [47, 57],
  [47, 59],
  [47, 61],
  [47, 63],
  [47, 65],
  [47, 67],
  [47, 69],
  [47, 71],
  [49, 53],
  [49, 71],
  [49, 75],
  [51, 75],
  [55, 75],
  [57, 75],
  [59, 75],
  [61, 75],
  [63, 75],
  [65, 75],
  [67, 75]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [69, 75],
  [71, 75],
  [159, 161],
  [159, 163],
  [159, 165],
  [159, 167],
  [159, 169],
  [159, 171],
  [159, 175],
  [159, 177],
  [159, 179],
  [159, 183],
  [159, 185],
  [159, 187],
  [159, 189],
  [159, 191],
  [159, 193],
  [159, 195],
  [159, 197],
  [159, 199]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [159, 201],
  [159, 205],
  [159, 207],
  [159, 209],
  [159, 211],
  [159, 213],
  [159, 215],
  [159, 217],
  [159, 219],
  [159, 221],
  [159, 223],
  [159, 225],
  [159, 227],
  [161, 163],
  [161, 165],
  [161, 167],
  [161, 169],
  [161, 171],
  [161, 175],
  [161, 177]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [161, 179],
  [161, 183],
  [161, 185],
  [161, 187],
  [161, 189],
  [161, 191],
  [161, 193],
  [161, 195],
  [161, 197],
  [161, 199],
  [161, 201],
  [161, 203],
  [161, 205],
  [161, 207],
  [161, 209],
  [161, 211],
  [161, 213],
  [161, 215],
  [161, 217],
  [161, 225]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [161, 227],
  [163, 165],
  [163, 167],
  [163, 175],
  [163, 177],
  [163, 179],
  [163, 183],
  [163, 185],
  [163, 187],
  [163, 189],
  [163, 191],
  [163, 193],
  [163, 195],
  [163, 197],
  [163, 199],
  [163, 201],
  [163, 203],
  [163, 205],
  [163, 207],
  [163, 209]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [163, 211],
  [163, 213],
  [163, 215],
  [163, 217],
  [163, 219],
  [163, 221],
  [163, 223],
  [163, 225],
  [163, 227],
  [165, 167],
  [165, 169],
  [165, 171],
  [165, 175],
  [165, 177],
  [165, 179],
  [165, 183],
  [165, 185],
  [165, 205],
  [165, 207],
  [165, 209]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [165, 211],
  [165, 213],
  [165, 215],
  [165, 217],
  [165, 219],
  [165, 221],
  [165, 223],
  [165, 225],
  [165, 227],
  [167, 175],
  [167, 177],
  [167, 179],
  [167, 183],
  [167, 185],
  [167, 187],
  [167, 189],
  [167, 191],
  [167, 193],
  [167, 195],
  [167, 197]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [167, 199],
  [167, 201],
  [167, 203],
  [167, 205],
  [167, 207],
  [167, 209],
  [167, 211],
  [167, 213],
  [167, 215],
  [167, 217],
  [167, 219],
  [167, 221],
  [167, 223],
  [167, 227],
  [169, 175],
  [169, 177],
  [169, 179],
  [169, 183],
  [169, 185],
  [169, 187]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [169, 189],
  [169, 191],
  [169, 193],
  [169, 195],
  [169, 197],
  [169, 199],
  [169, 201],
  [169, 225],
  [169, 227],
  [171, 175],
  [171, 177],
  [171, 179],
  [171, 183],
  [171, 185],
  [171, 187],
  [171, 189],
  [171, 191],
  [171, 193],
  [171, 195],
  [171, 197]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [171, 199],
  [171, 201],
  [171, 225],
  [171, 227],
  [175, 183],
  [175, 185],
  [175, 205],
  [175, 207],
  [175, 209],
  [175, 211],
  [175, 213],
  [175, 215],
  [175, 217],
  [175, 219],
  [175, 221],
  [175, 223],
  [175, 225],
  [175, 227],
  [177, 183],
  [177, 185]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [177, 205],
  [177, 207],
  [177, 209],
  [177, 211],
  [177, 213],
  [177, 215],
  [177, 217],
  [177, 219],
  [177, 221],
  [177, 223],
  [177, 225],
  [177, 227],
  [179, 183],
  [179, 185],
  [179, 205],
  [179, 207],
  [179, 209],
  [179, 211],
  [179, 213],
  [179, 215]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [179, 217],
  [179, 219],
  [179, 221],
  [179, 223],
  [179, 225],
  [179, 227],
  [183, 205],
  [183, 207],
  [183, 209],
  [183, 211],
  [183, 213],
  [183, 215],
  [183, 217],
  [183, 219],
  [183, 221],
  [183, 223],
  [185, 205],
  [185, 207],
  [185, 209],
  [185, 211]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [185, 213],
  [185, 215],
  [185, 217],
  [185, 219],
  [185, 221],
  [185, 223],
  [185, 225],
  [187, 205],
  [187, 207],
  [187, 209],
  [187, 211],
  [187, 213],
  [187, 215],
  [187, 217],
  [187, 219],
  [187, 221],
  [187, 223],
  [187, 225],
  [189, 205],
  [189, 207]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [189, 209],
  [189, 211],
  [189, 213],
  [189, 215],
  [189, 217],
  [189, 219],
  [189, 221],
  [189, 223],
  [189, 225],
  [191, 205],
  [191, 207],
  [191, 209],
  [191, 211],
  [191, 213],
  [191, 215],
  [191, 217],
  [191, 219],
  [191, 221],
  [191, 223],
  [191, 225]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [193, 205],
  [193, 207],
  [193, 209],
  [193, 211],
  [193, 213],
  [193, 215],
  [193, 217],
  [193, 219],
  [193, 221],
  [193, 223],
  [193, 225],
  [195, 205],
  [195, 207],
  [195, 209],
  [195, 211],
  [195, 213],
  [195, 215],
  [195, 217],
  [195, 219],
  [195, 221]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [195, 223],
  [195, 225],
  [197, 205],
  [197, 207],
  [197, 209],
  [197, 211],
  [197, 213],
  [197, 215],
  [197, 217],
  [197, 219],
  [197, 221],
  [197, 223],
  [197, 225],
  [199, 205],
  [199, 207],
  [199, 209],
  [199, 211],
  [199, 213],
  [199, 215],
  [199, 217]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [199, 219],
  [199, 221],
  [199, 223],
  [199, 225],
  [201, 205],
  [201, 207],
  [201, 209],
  [201, 211],
  [201, 213],
  [201, 215],
  [201, 217],
  [201, 219],
  [201, 221],
  [201, 223],
  [201, 225],
  [205, 225],
  [205, 227],
  [207, 225],
  [207, 227],
  [209, 225]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [209, 227],
  [211, 225],
  [211, 227],
  [213, 225],
  [213, 227],
  [215, 225],
  [215, 227],
  [217, 225],
  [217, 227],
  [219, 225],
  [219, 227],
  [221, 225],
  [221, 227],
  [223, 227],
  [225, 227],
  [233, 239],
  [233, 245],
  [233, 247],
  [233, 249],
  [233, 251]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [233, 253],
  [233, 255],
  [233, 283],
  [233, 285],
  [233, 287],
  [233, 289],
  [233, 291],
  [233, 293],
  [233, 295],
  [233, 297],
  [233, 299],
  [239, 241],
  [239, 243],
  [239, 245],
  [239, 247],
  [239, 249],
  [239, 251],
  [239, 253],
  [239, 255],
  [239, 257]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [239, 259],
  [239, 279],
  [239, 281],
  [239, 283],
  [239, 285],
  [239, 287],
  [239, 289],
  [239, 291],
  [239, 293],
  [239, 295],
  [239, 297],
  [239, 299],
  [239, 303],
  [241, 245],
  [241, 247],
  [241, 249],
  [241, 251],
  [241, 253],
  [241, 255],
  [241, 283]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [241, 285],
  [241, 287],
  [241, 289],
  [241, 291],
  [241, 293],
  [241, 295],
  [241, 297],
  [241, 299],
  [243, 245],
  [243, 247],
  [243, 249],
  [243, 251],
  [243, 253],
  [243, 255],
  [243, 283],
  [243, 285],
  [243, 287],
  [243, 289],
  [243, 291],
  [243, 293]
]

def rowsAtPart39 : Array (List ℕ) := #[
  [243, 295],
  [243, 297],
  [243, 299],
  [243, 303],
  [245, 249],
  [245, 251],
  [245, 253],
  [245, 257],
  [245, 259],
  [245, 263],
  [245, 265],
  [245, 267],
  [245, 269],
  [245, 271],
  [245, 273],
  [245, 275],
  [245, 277],
  [245, 279],
  [245, 283],
  [245, 285]
]

def rowsAtPart40 : Array (List ℕ) := #[
  [245, 287],
  [245, 289],
  [245, 291],
  [245, 293],
  [245, 295],
  [245, 297],
  [245, 299],
  [245, 303],
  [247, 251],
  [247, 253],
  [247, 255],
  [247, 257],
  [247, 259],
  [247, 263],
  [247, 265],
  [247, 267],
  [247, 269],
  [247, 271],
  [247, 273],
  [247, 275]
]

def rowsAtPart41 : Array (List ℕ) := #[
  [247, 277],
  [247, 279],
  [247, 283],
  [247, 285],
  [247, 287],
  [247, 289],
  [247, 291],
  [247, 293],
  [247, 295],
  [247, 297],
  [247, 299],
  [247, 303],
  [249, 251],
  [249, 253],
  [249, 257],
  [249, 259],
  [249, 263],
  [249, 265],
  [249, 267],
  [249, 269]
]

def rowsAtPart42 : Array (List ℕ) := #[
  [249, 271],
  [249, 273],
  [249, 275],
  [249, 277],
  [249, 279],
  [249, 283],
  [249, 285],
  [249, 287],
  [249, 289],
  [249, 291],
  [249, 293],
  [249, 295],
  [249, 297],
  [249, 299],
  [249, 303],
  [251, 257],
  [251, 259],
  [251, 263],
  [251, 265],
  [251, 267]
]

def rowsAtPart43 : Array (List ℕ) := #[
  [251, 269],
  [251, 271],
  [251, 273],
  [251, 275],
  [251, 277],
  [251, 279],
  [251, 303],
  [253, 257],
  [253, 259],
  [253, 263],
  [253, 265],
  [253, 267],
  [253, 269],
  [253, 271],
  [253, 273],
  [253, 275],
  [253, 277],
  [253, 279],
  [253, 303],
  [255, 257]
]

def rowsAtPart44 : Array (List ℕ) := #[
  [255, 259],
  [255, 263],
  [255, 265],
  [255, 267],
  [255, 269],
  [255, 271],
  [255, 273],
  [255, 275],
  [255, 277],
  [255, 279],
  [255, 303],
  [257, 283],
  [257, 285],
  [257, 287],
  [257, 289],
  [257, 291],
  [257, 293],
  [257, 295],
  [257, 297],
  [257, 299]
]

def rowsAtPart45 : Array (List ℕ) := #[
  [257, 303],
  [259, 283],
  [259, 285],
  [259, 287],
  [259, 289],
  [259, 291],
  [259, 293],
  [259, 295],
  [259, 297],
  [259, 299],
  [259, 303],
  [263, 283],
  [263, 285],
  [263, 287],
  [263, 289],
  [263, 291],
  [263, 293],
  [263, 295],
  [263, 297],
  [263, 299]
]

def rowsAtPart46 : Array (List ℕ) := #[
  [265, 283],
  [265, 285],
  [265, 287],
  [265, 289],
  [265, 291],
  [265, 293],
  [265, 295],
  [265, 297],
  [265, 299],
  [267, 283],
  [267, 285],
  [267, 287],
  [267, 289],
  [267, 291],
  [267, 293],
  [267, 295],
  [267, 297],
  [267, 299],
  [269, 283],
  [269, 285]
]

def rowsAtPart47 : Array (List ℕ) := #[
  [269, 287],
  [269, 289],
  [269, 291],
  [269, 293],
  [269, 295],
  [269, 297],
  [269, 299],
  [271, 283],
  [271, 285],
  [271, 287],
  [271, 289],
  [271, 291],
  [271, 293],
  [271, 295],
  [271, 297],
  [271, 299],
  [273, 283],
  [273, 285],
  [273, 287],
  [273, 289]
]

def rowsAtPart48 : Array (List ℕ) := #[
  [273, 291],
  [273, 293],
  [273, 295],
  [273, 297],
  [273, 299],
  [275, 283],
  [275, 285],
  [275, 287],
  [275, 289],
  [275, 291],
  [275, 293],
  [275, 295],
  [275, 297],
  [275, 299],
  [277, 283],
  [277, 285],
  [277, 287],
  [277, 289],
  [277, 291],
  [277, 293]
]

def rowsAtPart49 : Array (List ℕ) := #[
  [277, 295],
  [277, 297],
  [277, 299],
  [279, 283],
  [279, 285],
  [279, 287],
  [279, 289],
  [279, 291],
  [279, 293],
  [279, 295],
  [279, 297],
  [279, 299],
  [279, 303],
  [281, 303],
  [283, 303],
  [285, 303],
  [287, 303],
  [289, 303],
  [291, 303],
  [293, 303]
]

def rowsAtPart50 : Array (List ℕ) := #[
  [295, 303],
  [297, 303],
  [299, 303],
  [305, 307],
  [305, 317],
  [305, 319],
  [305, 321],
  [305, 323],
  [305, 325],
  [305, 335],
  [307, 311],
  [307, 317],
  [307, 333],
  [307, 337],
  [307, 339],
  [307, 341],
  [307, 343],
  [307, 345],
  [307, 347],
  [307, 349]
]

def rowsAtPart51 : Array (List ℕ) := #[
  [307, 351],
  [307, 353],
  [307, 355],
  [307, 357],
  [307, 377],
  [307, 379],
  [311, 317],
  [311, 319],
  [311, 321],
  [311, 323],
  [311, 325],
  [311, 333],
  [311, 335],
  [317, 319],
  [317, 321],
  [317, 323],
  [317, 325],
  [317, 333],
  [317, 335],
  [317, 337]
]

def rowsAtPart52 : Array (List ℕ) := #[
  [317, 339],
  [317, 341],
  [317, 343],
  [317, 345],
  [317, 347],
  [317, 349],
  [317, 351],
  [317, 353],
  [317, 355],
  [317, 357],
  [317, 359],
  [317, 361],
  [317, 363],
  [317, 365],
  [317, 367],
  [317, 369],
  [317, 371],
  [317, 373],
  [317, 375],
  [317, 377]
]

def rowsAtPart53 : Array (List ℕ) := #[
  [317, 379],
  [319, 321],
  [319, 323],
  [319, 325],
  [319, 333],
  [319, 335],
  [319, 337],
  [319, 339],
  [319, 341],
  [319, 343],
  [319, 345],
  [319, 347],
  [319, 349],
  [319, 351],
  [319, 353],
  [319, 355],
  [319, 357],
  [319, 377],
  [319, 379],
  [321, 333]
]

def rowsAtPart54 : Array (List ℕ) := #[
  [321, 337],
  [321, 339],
  [321, 341],
  [321, 343],
  [321, 345],
  [321, 347],
  [321, 349],
  [321, 351],
  [321, 353],
  [321, 355],
  [321, 357],
  [321, 377],
  [321, 379],
  [323, 333],
  [323, 337],
  [323, 339],
  [323, 341],
  [323, 343],
  [323, 345],
  [323, 347]
]

def rowsAtPart55 : Array (List ℕ) := #[
  [323, 349],
  [323, 351],
  [323, 353],
  [323, 355],
  [323, 357],
  [323, 377],
  [323, 379],
  [325, 333],
  [325, 337],
  [325, 339],
  [325, 341],
  [325, 343],
  [325, 345],
  [325, 347],
  [325, 349],
  [325, 351],
  [325, 353],
  [325, 355],
  [325, 357],
  [325, 377]
]

def rowsAtPart56 : Array (List ℕ) := #[
  [325, 379],
  [333, 335],
  [333, 337],
  [333, 339],
  [333, 341],
  [333, 343],
  [333, 345],
  [333, 347],
  [333, 349],
  [333, 351],
  [333, 353],
  [333, 355],
  [333, 357],
  [333, 375],
  [333, 377],
  [333, 379],
  [335, 337],
  [335, 339],
  [335, 341],
  [335, 343]
]

def rowsAtPart57 : Array (List ℕ) := #[
  [335, 345],
  [335, 347],
  [335, 349],
  [335, 351],
  [335, 353],
  [335, 355],
  [335, 357],
  [335, 377],
  [335, 379],
  [337, 357],
  [337, 359],
  [337, 361],
  [337, 363],
  [337, 365],
  [337, 367],
  [337, 369],
  [337, 371],
  [337, 373],
  [337, 375],
  [337, 377]
]

def rowsAtPart58 : Array (List ℕ) := #[
  [339, 357],
  [339, 359],
  [339, 361],
  [339, 363],
  [339, 365],
  [339, 367],
  [339, 369],
  [339, 371],
  [339, 373],
  [339, 375],
  [341, 357],
  [341, 359],
  [341, 361],
  [341, 363],
  [341, 365],
  [341, 367],
  [341, 369],
  [341, 371],
  [341, 373],
  [341, 375]
]

def rowsAtPart59 : Array (List ℕ) := #[
  [343, 357],
  [343, 359],
  [343, 361],
  [343, 363],
  [343, 365],
  [343, 367],
  [343, 369],
  [343, 371],
  [343, 373],
  [343, 375],
  [345, 357],
  [345, 359],
  [345, 361],
  [345, 363],
  [345, 365],
  [345, 367],
  [345, 369],
  [345, 371],
  [345, 373],
  [345, 375]
]

def rowsAtPart60 : Array (List ℕ) := #[
  [347, 357],
  [347, 359],
  [347, 361],
  [347, 363],
  [347, 365],
  [347, 367],
  [347, 369],
  [347, 371],
  [347, 373],
  [347, 375],
  [349, 357],
  [349, 359],
  [349, 361],
  [349, 363],
  [349, 365],
  [349, 367],
  [349, 369],
  [349, 371],
  [349, 373],
  [349, 375]
]

def rowsAtPart61 : Array (List ℕ) := #[
  [351, 357],
  [351, 359],
  [351, 361],
  [351, 363],
  [351, 365],
  [351, 367],
  [351, 369],
  [351, 371],
  [351, 373],
  [351, 375],
  [353, 357],
  [353, 359],
  [353, 361],
  [353, 363],
  [353, 365],
  [353, 367],
  [353, 369],
  [353, 371],
  [353, 373],
  [353, 375]
]

def rowsAtPart62 : Array (List ℕ) := #[
  [355, 359],
  [355, 361],
  [355, 363],
  [355, 365],
  [355, 367],
  [355, 369],
  [355, 371],
  [355, 373],
  [355, 375],
  [355, 379],
  [357, 379],
  [359, 379],
  [361, 379],
  [363, 379],
  [365, 379],
  [367, 379],
  [369, 379],
  [371, 379],
  [373, 379],
  [375, 379]
]

def rowsAtPart63 : Array (List ℕ) := #[
  [385, 389],
  [385, 395],
  [385, 397],
  [385, 399],
  [385, 401],
  [385, 403],
  [385, 405],
  [385, 407],
  [385, 435],
  [385, 437],
  [385, 439],
  [385, 441],
  [385, 443],
  [385, 445],
  [385, 447],
  [385, 449],
  [385, 451],
  [389, 395],
  [389, 409],
  [389, 411]
]

def rowsAtPart64 : Array (List ℕ) := #[
  [389, 413],
  [389, 415],
  [389, 417],
  [389, 419],
  [389, 421],
  [389, 423],
  [389, 425],
  [389, 427],
  [389, 429],
  [389, 431],
  [389, 455],
  [395, 397],
  [395, 399],
  [395, 401],
  [395, 403],
  [395, 405],
  [395, 407],
  [395, 411],
  [395, 413],
  [395, 415]
]

def rowsAtPart65 : Array (List ℕ) := #[
  [395, 417],
  [395, 419],
  [395, 421],
  [395, 423],
  [395, 425],
  [395, 427],
  [395, 429],
  [395, 431],
  [395, 435],
  [395, 437],
  [395, 439],
  [395, 441],
  [395, 443],
  [395, 445],
  [395, 447],
  [395, 449],
  [395, 451],
  [395, 455],
  [397, 401],
  [397, 403]
]

def rowsAtPart66 : Array (List ℕ) := #[
  [397, 405],
  [397, 407],
  [397, 409],
  [397, 411],
  [397, 413],
  [397, 415],
  [397, 417],
  [397, 419],
  [397, 421],
  [397, 423],
  [397, 425],
  [397, 427],
  [397, 429],
  [397, 431],
  [397, 455],
  [399, 403],
  [399, 405],
  [399, 407],
  [399, 409],
  [399, 411]
]

def rowsAtPart67 : Array (List ℕ) := #[
  [399, 413],
  [399, 415],
  [399, 417],
  [399, 419],
  [399, 421],
  [399, 423],
  [399, 425],
  [399, 427],
  [399, 429],
  [399, 431],
  [399, 455],
  [401, 403],
  [401, 405],
  [401, 407],
  [401, 409],
  [401, 411],
  [401, 413],
  [401, 415],
  [401, 417],
  [401, 419]
]

def rowsAtPart68 : Array (List ℕ) := #[
  [401, 421],
  [401, 423],
  [401, 425],
  [401, 427],
  [401, 429],
  [401, 431],
  [401, 435],
  [401, 437],
  [401, 439],
  [401, 441],
  [401, 443],
  [401, 445],
  [401, 447],
  [401, 449],
  [401, 451],
  [401, 455],
  [403, 409],
  [403, 411],
  [403, 413],
  [403, 415]
]

def rowsAtPart69 : Array (List ℕ) := #[
  [403, 417],
  [403, 419],
  [403, 421],
  [403, 423],
  [403, 425],
  [403, 427],
  [403, 429],
  [403, 431],
  [403, 435],
  [403, 437],
  [403, 439],
  [403, 441],
  [403, 443],
  [403, 445],
  [403, 447],
  [403, 449],
  [403, 451],
  [403, 455],
  [405, 409],
  [405, 411]
]

def rowsAtPart70 : Array (List ℕ) := #[
  [405, 413],
  [405, 415],
  [405, 417],
  [405, 419],
  [405, 421],
  [405, 423],
  [405, 425],
  [405, 427],
  [405, 429],
  [405, 431],
  [405, 435],
  [405, 437],
  [405, 439],
  [405, 441],
  [405, 443],
  [405, 445],
  [405, 447],
  [405, 449],
  [405, 451],
  [405, 455]
]

def rowsAtPart71 : Array (List ℕ) := #[
  [407, 409],
  [407, 411],
  [407, 413],
  [407, 415],
  [407, 417],
  [407, 419],
  [407, 421],
  [407, 423],
  [407, 425],
  [407, 427],
  [407, 429],
  [407, 431],
  [407, 435],
  [407, 437],
  [407, 439],
  [407, 441],
  [407, 443],
  [407, 445],
  [407, 447],
  [407, 449]
]

def rowsAtPart72 : Array (List ℕ) := #[
  [407, 451],
  [407, 455],
  [409, 435],
  [409, 437],
  [409, 439],
  [409, 441],
  [409, 443],
  [409, 445],
  [409, 447],
  [409, 449],
  [409, 451],
  [411, 435],
  [411, 437],
  [411, 439],
  [411, 441],
  [411, 443],
  [411, 445],
  [411, 447],
  [411, 449],
  [411, 451]
]

def rowsAtPart73 : Array (List ℕ) := #[
  [413, 435],
  [413, 437],
  [413, 439],
  [413, 441],
  [413, 443],
  [413, 445],
  [413, 447],
  [413, 449],
  [413, 451],
  [415, 435],
  [415, 437],
  [415, 439],
  [415, 441],
  [415, 443],
  [415, 445],
  [415, 447],
  [415, 449],
  [415, 451],
  [417, 435],
  [417, 437]
]

def rowsAtPart74 : Array (List ℕ) := #[
  [417, 439],
  [417, 441],
  [417, 443],
  [417, 445],
  [417, 447],
  [417, 449],
  [417, 451],
  [419, 435],
  [419, 437],
  [419, 439],
  [419, 441],
  [419, 443],
  [419, 445],
  [419, 447],
  [419, 449],
  [419, 451],
  [421, 435],
  [421, 437],
  [421, 439],
  [421, 441]
]

def rowsAtPart75 : Array (List ℕ) := #[
  [421, 443],
  [421, 445],
  [421, 447],
  [421, 449],
  [421, 451],
  [423, 435],
  [423, 437],
  [423, 439],
  [423, 441],
  [423, 443],
  [423, 445],
  [423, 447],
  [423, 449],
  [423, 451],
  [425, 435],
  [425, 437],
  [425, 439],
  [425, 441],
  [425, 443],
  [425, 445]
]

def rowsAtPart76 : Array (List ℕ) := #[
  [425, 447],
  [425, 449],
  [425, 451],
  [427, 435],
  [427, 437],
  [427, 439],
  [427, 441],
  [427, 443],
  [427, 445],
  [427, 447],
  [427, 449],
  [427, 451],
  [429, 435],
  [429, 437],
  [429, 439],
  [429, 441],
  [429, 443],
  [429, 445],
  [429, 447],
  [429, 449]
]

def rowsAtPart77 : Array (List ℕ) := #[
  [429, 451],
  [431, 435],
  [431, 437],
  [431, 439],
  [431, 441],
  [431, 443],
  [431, 445],
  [431, 447],
  [431, 449],
  [431, 451],
  [435, 455],
  [437, 455],
  [439, 455],
  [441, 455],
  [443, 455],
  [445, 455],
  [447, 455],
  [449, 455],
  [451, 455],
  [457, 459]
]

def rowsAtPart78 : Array (List ℕ) := #[
  [457, 487],
  [459, 463],
  [459, 467],
  [459, 485],
  [459, 489],
  [459, 491],
  [459, 493],
  [459, 495],
  [459, 497],
  [459, 499],
  [459, 501],
  [459, 503],
  [459, 505],
  [459, 507],
  [459, 509],
  [459, 529],
  [459, 531],
  [463, 485],
  [463, 487],
  [465, 485]
]

def rowsAtPart79 : Array (List ℕ) := #[
  [467, 485],
  [467, 487],
  [473, 481],
  [473, 483],
  [473, 485],
  [473, 531],
  [475, 481],
  [475, 483],
  [475, 485],
  [475, 531],
  [477, 481],
  [477, 483],
  [477, 485],
  [477, 509],
  [477, 511],
  [477, 513],
  [477, 515],
  [477, 517],
  [477, 519],
  [477, 521]
]

def rowsAtPart80 : Array (List ℕ) := #[
  [477, 523],
  [477, 525],
  [477, 527],
  [477, 531],
  [479, 485],
  [479, 509],
  [479, 511],
  [479, 513],
  [479, 515],
  [479, 517],
  [479, 519],
  [479, 521],
  [479, 523],
  [479, 525],
  [479, 527],
  [481, 485],
  [481, 507],
  [481, 509],
  [481, 511],
  [481, 513]
]

def rowsAtPart81 : Array (List ℕ) := #[
  [481, 515],
  [481, 517],
  [481, 519],
  [481, 521],
  [481, 523],
  [481, 525],
  [481, 527],
  [483, 485],
  [483, 507],
  [483, 509],
  [483, 511],
  [483, 513],
  [483, 515],
  [483, 517],
  [483, 519],
  [483, 521],
  [483, 523],
  [483, 525],
  [483, 527],
  [485, 487]
]

def rowsAtPart82 : Array (List ℕ) := #[
  [485, 489],
  [485, 491],
  [485, 493],
  [485, 495],
  [485, 497],
  [485, 499],
  [485, 501],
  [485, 503],
  [485, 505],
  [485, 507],
  [485, 509],
  [485, 511],
  [485, 513],
  [485, 515],
  [485, 517],
  [485, 519],
  [485, 521],
  [485, 523],
  [485, 525],
  [485, 527]
]

def rowsAtPart83 : Array (List ℕ) := #[
  [485, 529],
  [485, 531],
  [487, 489],
  [487, 491],
  [487, 493],
  [487, 495],
  [487, 497],
  [487, 499],
  [487, 501],
  [487, 503],
  [487, 505],
  [487, 507],
  [487, 509],
  [487, 513],
  [487, 529],
  [487, 531],
  [489, 509],
  [489, 511],
  [489, 513],
  [489, 519]
]

def rowsAtPart84 : Array (List ℕ) := #[
  [489, 521],
  [489, 523],
  [489, 525],
  [489, 527],
  [491, 509],
  [491, 511],
  [491, 513],
  [491, 519],
  [491, 521],
  [491, 523],
  [491, 525],
  [491, 527],
  [493, 509],
  [493, 511],
  [493, 513],
  [493, 519],
  [493, 521],
  [493, 523],
  [493, 525],
  [493, 527]
]

def rowsAtPart85 : Array (List ℕ) := #[
  [495, 509],
  [495, 511],
  [495, 513],
  [495, 519],
  [495, 521],
  [495, 523],
  [495, 525],
  [495, 527],
  [497, 509],
  [497, 511],
  [497, 513],
  [497, 519],
  [497, 521],
  [497, 523],
  [497, 525],
  [497, 527],
  [499, 509],
  [499, 511],
  [499, 513],
  [499, 519]
]

def rowsAtPart86 : Array (List ℕ) := #[
  [499, 521],
  [499, 523],
  [499, 525],
  [499, 527],
  [501, 509],
  [501, 511],
  [501, 513],
  [501, 519],
  [501, 521],
  [501, 523],
  [501, 525],
  [501, 527],
  [503, 509],
  [503, 511],
  [503, 513],
  [503, 519],
  [503, 521],
  [503, 523],
  [503, 525],
  [503, 527]
]

def rowsAtPart87 : Array (List ℕ) := #[
  [505, 509],
  [505, 511],
  [505, 513],
  [505, 519],
  [505, 521],
  [505, 523],
  [505, 525],
  [505, 527],
  [507, 509],
  [507, 511],
  [507, 513],
  [507, 515],
  [507, 517],
  [507, 519],
  [507, 521],
  [507, 523],
  [507, 525],
  [507, 527],
  [507, 531],
  [509, 531]
]

def rowsAtPart88 : Array (List ℕ) := #[
  [511, 515],
  [511, 531],
  [513, 531],
  [515, 531],
  [517, 531],
  [519, 531],
  [521, 531],
  [523, 531],
  [525, 531],
  [527, 531],
  [539, 561],
  [539, 563],
  [541, 561],
  [541, 563],
  [543, 561],
  [545, 549],
  [545, 561],
  [545, 563],
  [549, 551],
  [549, 553]
]

def rowsAtPart89 : Array (List ℕ) := #[
  [549, 555],
  [549, 557],
  [549, 559],
  [549, 561],
  [549, 563],
  [549, 565],
  [549, 567],
  [549, 569],
  [549, 571],
  [549, 573],
  [549, 575],
  [549, 577],
  [549, 579],
  [549, 581],
  [549, 583],
  [549, 585],
  [549, 587],
  [549, 589],
  [549, 591],
  [549, 593]
]

def rowsAtPart90 : Array (List ℕ) := #[
  [549, 595],
  [549, 597],
  [549, 599],
  [549, 601],
  [549, 603],
  [549, 607],
  [551, 555],
  [551, 557],
  [551, 559],
  [551, 561],
  [551, 563],
  [551, 565],
  [551, 567],
  [551, 569],
  [551, 571],
  [551, 573],
  [551, 575],
  [551, 577],
  [551, 579],
  [551, 581]
]

def rowsAtPart91 : Array (List ℕ) := #[
  [551, 583],
  [551, 607],
  [553, 561],
  [553, 563],
  [553, 565],
  [553, 567],
  [553, 569],
  [553, 571],
  [553, 573],
  [553, 575],
  [553, 577],
  [553, 579],
  [553, 583],
  [553, 585],
  [553, 587],
  [553, 589],
  [553, 591],
  [553, 593],
  [553, 595],
  [553, 597]
]

def rowsAtPart92 : Array (List ℕ) := #[
  [553, 599],
  [553, 601],
  [553, 603],
  [553, 607],
  [555, 561],
  [555, 563],
  [555, 565],
  [557, 561],
  [557, 563],
  [557, 565],
  [559, 561],
  [559, 563],
  [559, 565],
  [561, 565],
  [561, 567],
  [561, 569],
  [561, 571],
  [561, 573],
  [561, 575],
  [561, 577]
]

def rowsAtPart93 : Array (List ℕ) := #[
  [561, 579],
  [561, 581],
  [561, 583],
  [561, 585],
  [561, 587],
  [561, 589],
  [561, 591],
  [561, 593],
  [561, 595],
  [561, 597],
  [561, 599],
  [561, 601],
  [561, 603],
  [561, 607],
  [563, 567],
  [563, 569],
  [563, 571],
  [563, 573],
  [563, 575],
  [563, 577]
]

def rowsAtPart94 : Array (List ℕ) := #[
  [563, 579],
  [563, 581],
  [563, 583],
  [563, 585],
  [563, 587],
  [563, 589],
  [563, 591],
  [563, 593],
  [563, 595],
  [563, 597],
  [563, 599],
  [563, 601],
  [563, 603],
  [563, 607],
  [565, 583],
  [565, 585],
  [565, 587],
  [565, 589],
  [565, 591],
  [565, 593]
]

def rowsAtPart95 : Array (List ℕ) := #[
  [565, 595],
  [565, 597],
  [565, 599],
  [565, 601],
  [565, 603],
  [567, 583],
  [567, 585],
  [567, 587],
  [567, 589],
  [567, 591],
  [567, 593],
  [567, 595],
  [567, 597],
  [567, 599],
  [567, 601],
  [567, 603],
  [569, 583],
  [569, 585],
  [569, 587],
  [569, 589]
]

def rowsAtPart96 : Array (List ℕ) := #[
  [569, 591],
  [569, 593],
  [569, 595],
  [569, 597],
  [569, 599],
  [569, 601],
  [569, 603],
  [571, 583],
  [571, 585],
  [571, 587],
  [571, 589],
  [571, 591],
  [571, 593],
  [571, 595],
  [571, 597],
  [571, 599],
  [571, 601],
  [571, 603],
  [573, 583],
  [573, 585]
]

def rowsAtPart97 : Array (List ℕ) := #[
  [573, 587],
  [573, 589],
  [573, 591],
  [573, 593],
  [573, 595],
  [573, 597],
  [573, 599],
  [573, 601],
  [573, 603],
  [575, 583],
  [575, 585],
  [575, 587],
  [575, 589],
  [575, 591],
  [575, 593],
  [575, 595],
  [575, 597],
  [575, 599],
  [575, 601],
  [575, 603]
]

def rowsAtPart98 : Array (List ℕ) := #[
  [577, 583],
  [577, 585],
  [577, 587],
  [577, 589],
  [577, 591],
  [577, 593],
  [577, 595],
  [577, 597],
  [577, 599],
  [577, 601],
  [577, 603],
  [579, 583],
  [579, 585],
  [579, 587],
  [579, 589],
  [579, 591],
  [579, 593],
  [579, 595],
  [579, 597],
  [579, 599]
]

def rowsAtPart99 : Array (List ℕ) := #[
  [579, 601],
  [579, 603],
  [583, 607],
  [585, 607],
  [587, 607],
  [589, 607],
  [591, 607],
  [593, 607],
  [595, 607],
  [597, 607],
  [599, 607],
  [601, 607],
  [603, 607],
  [995, 997],
  [995, 999],
  [995, 1001],
  [995, 1003],
  [995, 1017],
  [995, 1019],
  [995, 1021]
]

def rowsAtPart100 : Array (List ℕ) := #[
  [995, 1023],
  [995, 1025],
  [995, 1027],
  [995, 1029],
  [995, 1031],
  [995, 1033],
  [995, 1035],
  [995, 1037],
  [995, 1041],
  [995, 1043],
  [995, 1045],
  [995, 1047],
  [995, 1049],
  [995, 1051],
  [995, 1053],
  [995, 1055],
  [995, 1057],
  [995, 1059],
  [995, 1061],
  [995, 1063]
]

def rowsAtPart101 : Array (List ℕ) := #[
  [997, 999],
  [997, 1001],
  [997, 1003],
  [997, 1017],
  [997, 1019],
  [997, 1021],
  [997, 1023],
  [997, 1025],
  [997, 1027],
  [997, 1029],
  [997, 1031],
  [997, 1033],
  [997, 1035],
  [997, 1037],
  [997, 1039],
  [997, 1041],
  [997, 1043],
  [997, 1045],
  [997, 1047],
  [997, 1049]
]

def rowsAtPart102 : Array (List ℕ) := #[
  [997, 1051],
  [997, 1053],
  [997, 1055],
  [997, 1057],
  [997, 1059],
  [997, 1061],
  [997, 1063],
  [999, 1017],
  [999, 1021],
  [999, 1023],
  [999, 1025],
  [999, 1027],
  [999, 1029],
  [999, 1031],
  [999, 1033],
  [999, 1035],
  [999, 1037],
  [999, 1041],
  [999, 1061],
  [999, 1063]
]

def rowsAtPart103 : Array (List ℕ) := #[
  [1001, 1017],
  [1001, 1021],
  [1001, 1023],
  [1001, 1025],
  [1001, 1027],
  [1001, 1029],
  [1001, 1031],
  [1001, 1033],
  [1001, 1035],
  [1001, 1037],
  [1001, 1061],
  [1001, 1063],
  [1003, 1021],
  [1003, 1023],
  [1003, 1025],
  [1003, 1027],
  [1003, 1029],
  [1003, 1031],
  [1003, 1033],
  [1003, 1035]
]

def rowsAtPart104 : Array (List ℕ) := #[
  [1003, 1037],
  [1003, 1061],
  [1003, 1063],
  [1017, 1023],
  [1017, 1025],
  [1017, 1027],
  [1017, 1029],
  [1017, 1031],
  [1017, 1033],
  [1017, 1035],
  [1017, 1037],
  [1021, 1041],
  [1021, 1043],
  [1021, 1045],
  [1021, 1047],
  [1021, 1049],
  [1021, 1051],
  [1021, 1053],
  [1021, 1055],
  [1021, 1057]
]

def rowsAtPart105 : Array (List ℕ) := #[
  [1023, 1041],
  [1023, 1043],
  [1023, 1045],
  [1023, 1047],
  [1023, 1049],
  [1023, 1051],
  [1023, 1053],
  [1023, 1055],
  [1023, 1057],
  [1025, 1041],
  [1025, 1043],
  [1025, 1045],
  [1025, 1047],
  [1025, 1049],
  [1025, 1051],
  [1025, 1053],
  [1025, 1055],
  [1025, 1057],
  [1027, 1041],
  [1027, 1043]
]

def rowsAtPart106 : Array (List ℕ) := #[
  [1027, 1045],
  [1027, 1047],
  [1027, 1049],
  [1027, 1051],
  [1027, 1053],
  [1027, 1055],
  [1027, 1057],
  [1029, 1041],
  [1029, 1043],
  [1029, 1045],
  [1029, 1047],
  [1029, 1049],
  [1029, 1051],
  [1029, 1053],
  [1029, 1055],
  [1029, 1057],
  [1031, 1041],
  [1031, 1043],
  [1031, 1045],
  [1031, 1047]
]

def rowsAtPart107 : Array (List ℕ) := #[
  [1031, 1049],
  [1031, 1051],
  [1031, 1053],
  [1031, 1055],
  [1031, 1057],
  [1033, 1041],
  [1033, 1043],
  [1033, 1045],
  [1033, 1047],
  [1033, 1049],
  [1033, 1051],
  [1033, 1053],
  [1033, 1055],
  [1033, 1057],
  [1035, 1041],
  [1035, 1043],
  [1035, 1045],
  [1035, 1047],
  [1035, 1049],
  [1035, 1051]
]

def rowsAtPart108 : Array (List ℕ) := #[
  [1035, 1053],
  [1035, 1055],
  [1035, 1057],
  [1037, 1041],
  [1037, 1043],
  [1037, 1045],
  [1037, 1047],
  [1037, 1049],
  [1037, 1051],
  [1037, 1053],
  [1037, 1055],
  [1037, 1057],
  [1041, 1061],
  [1041, 1063],
  [1043, 1061],
  [1043, 1063],
  [1045, 1061],
  [1045, 1063],
  [1047, 1061],
  [1047, 1063]
]

def rowsAtPart109 : Array (List ℕ) := #[
  [1049, 1061],
  [1049, 1063],
  [1051, 1061],
  [1051, 1063],
  [1053, 1061],
  [1053, 1063],
  [1055, 1061],
  [1055, 1063],
  [1057, 1061],
  [1057, 1063],
  [232, 238, 240, 242, 244, 246, 248, 256, 258, 262, 264, 266, 268, 270, 272, 274, 276, 278, 302],
  [306, 316, 318, 320, 322, 324, 332, 334, 354, 356, 358, 360, 362, 364, 366, 368, 370, 372, 374],
  [384, 394, 400, 402, 404, 406, 408, 410, 412, 414, 416, 418, 420, 422, 424, 426, 428, 430, 454],
  [458, 472, 474, 476, 484, 486, 506, 508, 510, 512, 514, 516, 518, 520, 522, 524, 526],
  [548, 550, 552, 560, 562, 582, 584, 586, 588, 590, 592, 594, 596, 598, 600, 602],
  [552, 560, 562, 582, 584, 586, 588, 590, 592, 594, 596, 598, 600, 602],
  [548, 560, 562, 582, 584, 586, 588, 590, 592, 594, 596, 598, 600, 602],
  [158, 160, 162, 164, 166, 174, 176, 178, 182, 184, 186, 188, 190, 192, 194, 196, 198, 200, 224, 226, 548, 550, 552, 582, 584, 586, 588, 590, 592, 594, 596, 598, 600, 602],
  [158, 160, 162, 164, 166, 174, 176, 178, 204, 206, 208, 210, 212, 214, 216, 218, 220, 222, 224, 548, 550, 552, 562, 564, 566, 568, 570, 572, 574, 576, 578, 580, 582, 606],
  [8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 74, 1016, 1040, 1042, 1044, 1046, 1048, 1050, 1052, 1054, 1056, 1058, 1060]
]

def rowsAtPart110 : Array (List ℕ) := #[
  [994, 996, 998, 1000, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1060, 1062],
  [4, 8, 10, 12, 14, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50],
  [4, 8, 10, 12, 14, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 74],
  [4, 8, 10, 12, 14, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 74],
  [8, 10, 16, 18, 20, 22, 24, 26, 34, 36, 38, 40, 42, 44, 46, 48, 50, 1000, 1002, 1016, 1018, 1020, 1040, 1042, 1044, 1046, 1048, 1050, 1052, 1054, 1056, 1058, 1060, 1062],
  [4, 8, 10, 12, 14, 16, 18, 20, 28, 30, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70],
  [994, 996, 998, 1000, 1002, 1040, 1042, 1044, 1046, 1048, 1050, 1052, 1054, 1056],
  [994, 996, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1060, 1062],
  [14, 16, 18, 20, 22, 24, 26, 28, 30, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 996, 998, 1000, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1060, 1062],
  [238, 242, 244, 246, 248, 250, 252, 254, 256, 258, 278, 280, 282, 284, 286, 288, 290, 292, 294, 296, 298, 994, 1000, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1060, 1062],
  [238, 244, 246, 248, 250, 252, 254, 282, 284, 286, 288, 290, 292, 294, 296, 298, 994, 1000, 1002, 1016, 1018, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1038, 1040, 1060, 1062],
  [232, 238, 240, 242, 244, 248, 256, 258, 262, 264, 266, 268, 270, 272, 274, 276, 278, 302],
  [232, 238, 240, 242, 244, 256, 258, 262, 264, 266, 268, 270, 272, 274, 276, 278, 302],
  [548, 552, 554, 556, 558, 560, 562, 564, 566, 568, 570, 572, 574, 576, 578, 580, 582, 606],
  [158, 160, 162, 164, 166, 170, 182, 184, 204, 206, 208, 210, 212, 214, 216, 218, 220, 222, 224, 548, 552, 554, 556, 558, 566, 568, 570, 572, 574, 576, 578, 580, 582, 606],
  [244, 246, 248, 250, 252, 254, 258, 282, 284, 286, 288, 290, 292, 294, 296, 298, 304, 310, 316, 318, 332, 336, 338, 340, 342, 344, 346, 348, 350, 352, 354, 356, 376, 378, 994, 998, 1000, 1002, 1016, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1038, 1040, 1060, 1062],
  [306, 316, 318, 320, 322, 324, 332, 334, 336, 338, 340, 342, 344, 346, 348, 350, 352, 354, 378],
  [232, 238, 240, 242, 248, 256, 258, 262, 264, 266, 268, 270, 272, 274, 276, 278, 302],
  [240, 242, 244, 246, 248, 250, 252, 254, 282, 284, 286, 288, 290, 292, 294, 296, 298, 304, 310, 332, 334, 336, 338, 340, 342, 344, 346, 348, 350, 352, 354, 356, 376, 378, 388, 394, 396, 398, 400, 402, 404, 406, 434, 436, 438, 440, 442, 444, 446, 448, 450, 994, 998, 1016, 1018, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1038, 1040, 1060, 1062],
  [384, 394, 396, 398, 400, 408, 410, 412, 414, 416, 418, 420, 422, 424, 426, 428, 430, 454]
]

def rowsAtPart111 : Array (List ℕ) := #[
  [384, 394, 396, 408, 410, 412, 414, 416, 418, 420, 422, 424, 426, 428, 430, 454],
  [158, 160, 174, 176, 178, 204, 206, 208, 210, 212, 214, 216, 218, 220, 222, 224, 306, 316, 318, 320, 322, 324, 334, 336, 338, 340, 342, 344, 346, 348, 350, 352, 354, 378],
  [458, 480, 482, 484, 486, 510, 512, 514, 516, 518, 520, 522, 524, 526],
  [458, 476, 478, 480, 482, 484, 486, 506, 508, 510, 518, 520, 522, 524, 526],
  [458, 476, 478, 480, 482, 484, 486, 488, 490, 492, 494, 496, 498, 500, 502, 504, 506, 530],
  [158, 160, 162, 164, 174, 176, 178, 182, 184, 186, 188, 190, 192, 194, 196, 198, 200, 224, 226, 458, 472, 474, 476, 506, 508, 510, 512, 514, 516, 518, 520, 522, 524, 526],
  [158, 160, 164, 174, 176, 178, 182, 184, 186, 188, 190, 192, 194, 196, 198, 200, 202, 204, 224, 226, 306, 318, 320, 322, 324, 358, 360, 362, 364, 366, 368, 370, 372, 374, 458, 466, 472, 474, 476, 510, 512, 514, 516, 518, 520, 522, 524, 526],
  [158, 160, 164, 166, 174, 176, 178, 182, 184, 204, 206, 208, 210, 212, 214, 216, 218, 220, 222, 224, 306, 320, 322, 324, 338, 340, 342, 344, 346, 348, 350, 352, 354, 378, 542, 548, 550, 552, 566, 568, 570, 572, 574, 576, 578, 580, 582, 606],
  [548, 550, 552, 560, 562, 564, 566, 568, 570, 572, 574, 576, 578, 606],
  [158, 160, 162, 166, 168, 170, 204, 206, 208, 210, 212, 214, 216, 218, 220, 222, 224, 384, 400, 402, 404, 406, 410, 412, 414, 416, 418, 420, 422, 424, 426, 428, 430, 454, 544, 552, 554, 556, 558, 562, 564, 566, 568, 570, 572, 574, 576, 578, 580, 582, 606],
  [158, 160, 162, 166, 168, 170, 182, 184, 204, 206, 208, 210, 212, 214, 216, 218, 220, 222, 224, 384, 400, 402, 404, 406, 414, 416, 418, 420, 422, 424, 426, 428, 430, 454, 544, 552, 554, 556, 558, 566, 568, 570, 572, 574, 576, 578, 580, 582, 606],
  [306, 316, 318, 320, 322, 324, 332, 334, 358, 360, 362, 364, 366, 368, 370, 372, 374],
  [240, 244, 246, 248, 250, 252, 254, 258, 282, 284, 286, 288, 290, 292, 294, 296, 298, 304, 310, 318, 332, 336, 338, 340, 342, 344, 346, 348, 350, 352, 354, 356, 376, 378, 388, 396, 398, 400, 402, 404, 406, 410, 434, 436, 438, 440, 442, 444, 446, 448, 450, 456, 462, 466, 484, 488, 490, 492, 494, 496, 498, 500, 502, 504, 506, 508, 528, 530, 994, 998, 1002, 1016, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1038, 1040, 1060, 1062],
  [242, 244, 246, 248, 250, 252, 254, 258, 282, 284, 286, 288, 290, 292, 294, 296, 298, 304, 310, 316, 332, 336, 338, 340, 342, 344, 346, 348, 350, 352, 354, 356, 376, 378, 994, 998, 1000, 1016, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1038, 1040, 1060, 1062],
  [158, 160, 162, 164, 168, 170, 184, 186, 188, 190, 192, 194, 196, 198, 200, 224, 226, 458, 476, 478, 480, 482, 486, 506, 508, 510, 512, 514, 516, 518, 520, 522, 524, 526],
  [158, 160, 162, 164, 168, 170, 204, 206, 208, 210, 212, 214, 216, 218, 220, 222, 224, 458, 476, 478, 480, 482, 486, 488, 490, 492, 494, 496, 498, 500, 502, 504, 506, 530],
  [158, 162, 164, 168, 170, 184, 186, 188, 190, 192, 194, 196, 198, 200, 224, 226, 232, 242, 248, 250, 252, 254, 258, 278, 280, 282, 284, 286, 288, 290, 292, 294, 296, 298, 458, 464, 476, 478, 480, 482, 486, 506, 508, 510, 512, 514, 516, 518, 520, 522, 524, 526],
  [158, 160, 162, 164, 168, 170, 184, 186, 188, 190, 192, 194, 196, 198, 200, 458, 476, 478, 480, 482, 486, 506, 508, 510, 512, 514, 516, 518, 520, 522, 524, 526, 528, 530],
  [158, 160, 174, 176, 178, 204, 206, 208, 210, 212, 214, 216, 218, 220, 306, 316, 318, 320, 322, 324, 334, 336, 338, 340, 342, 344, 346, 348, 350, 352, 354, 374, 376, 378],
  [4, 10, 12, 14, 16, 18, 20, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 74, 160, 174, 176, 178, 204, 206, 208, 210, 212, 214, 216, 218, 220, 222, 224, 306, 310, 316, 318, 320, 322, 324, 334, 336, 338, 340, 342, 344, 346, 348, 350, 352, 354, 378]
]

def rowsAtPart112 : Array (List ℕ) := #[
  [4, 8, 16, 18, 20, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 162, 164, 166, 174, 176, 178, 182, 184, 186, 188, 190, 192, 194, 196, 198, 200, 224, 226, 538, 540, 548, 550, 552, 582, 584, 586, 588, 590, 592, 594, 596, 598, 600, 602],
  [4, 14, 20, 22, 24, 26, 30, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 160, 162, 164, 168, 170, 184, 186, 188, 190, 192, 194, 196, 198, 200, 224, 226, 458, 462, 476, 478, 480, 482, 486, 506, 508, 510, 512, 514, 516, 518, 520, 522, 524, 526],
  [158, 162, 164, 166, 174, 176, 178, 182, 184, 186, 188, 190, 192, 194, 196, 198, 200, 202, 204, 224, 226, 232, 244, 246, 248, 282, 284, 286, 288, 290, 292, 294, 296, 298, 540, 548, 550, 552, 586, 588, 590, 592, 594, 596, 598, 600, 602],
  [1063],
  [607],
  [531],
  [379],
  [227, 552, 550, 548, 562, 564, 566, 568, 570, 572, 574, 576, 578, 580, 582],
  [17, 20, 22, 24, 26, 30, 74],
  [21, 30, 74],
  [23, 30, 74],
  [25, 30, 74],
  [31, 1000, 1002, 1016, 1018, 1020, 1040, 1042, 1044, 1046, 1048, 1050, 1052, 1054, 1056, 1058, 1060],
  [55, 74, 30, 1016, 1040, 1042, 1044, 1046, 1048, 1050, 1052, 1054, 1056, 1058, 1060],
  [57, 74, 30, 1016, 1040, 1042, 1044, 1046, 1048, 1050, 1052, 1054, 1056, 1058, 1060],
  [59, 74, 30, 1016, 1040, 1042, 1044, 1046, 1048, 1050, 1052, 1054, 1056, 1058, 1060],
  [61, 74, 30, 1016, 1040, 1042, 1044, 1046, 1048, 1050, 1052, 1054, 1056, 1058, 1060],
  [63, 74, 30, 1016, 1040, 1042, 1044, 1046, 1048, 1050, 1052, 1054, 1056, 1058, 1060],
  [65, 74, 30, 1016, 1040, 1042, 1044, 1046, 1048, 1050, 1052, 1054, 1056, 1058, 1060],
  [67, 74, 30, 1016, 1040, 1042, 1044, 1046, 1048, 1050, 1052, 1054, 1056, 1058, 1060]
]

def rowsAtPart113 : Array (List ℕ) := #[
  [69, 74, 30, 1016, 1040, 1042, 1044, 1046, 1048, 1050, 1052, 1054, 1056, 1058, 1060],
  [71, 995, 30, 1016, 1040, 1060],
  [17, 20, 22, 24, 26, 30],
  [48, 50, 10, 34, 36, 38, 40, 42, 44, 46, 8, 20, 22, 24, 26, 995, 1000, 30, 1002, 1016, 1020, 1040, 1060],
  [50, 10, 34, 36, 38, 40, 42, 44, 46, 8, 20, 22, 24, 26, 996, 1000, 30, 998, 1002, 1016, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1040, 1060],
  [10, 34, 1060, 36, 38, 40, 42, 44, 46, 8, 20, 22, 24, 26, 996, 1000, 30, 998, 1002, 1016, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1040],
  [11, 20, 22, 24, 26, 70, 996, 1000, 30, 998, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1060],
  [35, 20, 22, 24, 26, 70, 996, 1000, 30, 998, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1060],
  [37, 20, 22, 24, 26, 70, 996, 1000, 30, 998, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1060],
  [39, 20, 22, 24, 26, 70, 996, 1000, 30, 998, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1060],
  [41, 20, 22, 24, 26, 70, 996, 1000, 30, 998, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1060],
  [43, 20, 22, 24, 26, 70, 996, 1000, 30, 998, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1060],
  [45, 20, 22, 24, 26, 70, 996, 1000, 30, 998, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1060],
  [47, 20, 22, 24, 26, 70, 996, 1000, 30, 998, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1060],
  [20, 22, 24, 26, 996, 1000, 30, 998, 1002, 1016, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1040, 1060],
  [21, 30],
  [159, 162, 164, 166, 174, 176, 178, 224, 226, 602, 600, 598, 596, 594, 592, 590, 588, 586, 584, 552, 550, 548, 540, 538, 582, 11, 8, 68, 66, 64, 62, 60, 58, 56, 54, 16, 20],
  [303, 994, 1000, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1060],
  [244, 246, 248, 250, 252, 254, 258, 282, 284, 286, 288, 290, 292, 294, 296, 298, 997, 1000, 319, 332, 336, 338, 340, 342, 344, 346, 348, 350, 352, 354, 356, 376, 998, 1002, 1016, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1038, 1040, 1060],
  [245, 248, 256, 258, 278, 302]
]

def rowsAtPart114 : Array (List ℕ) := #[
  [248, 250, 252, 254, 256, 258, 278, 282, 284, 286, 288, 290, 292, 294, 296, 298, 997, 1000, 319, 332, 336, 338, 340, 342, 344, 346, 348, 350, 352, 354, 356, 376, 998, 1002, 1016, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1038, 1040, 1060],
  [249, 256, 258, 278, 302],
  [251, 256, 258, 278, 302],
  [253, 256, 258, 278, 302],
  [256, 258, 278, 282, 284, 286, 288, 290, 292, 294, 296, 298, 997, 1000, 319, 332, 336, 338, 340, 342, 344, 346, 348, 350, 352, 354, 356, 376, 998, 1002, 1016, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1038, 1040, 1060],
  [257, 282, 284, 286, 288, 290, 292, 294, 296, 298, 997, 1000, 1002, 1016, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1038, 1040, 1060],
  [259, 282, 284, 286, 288, 290, 292, 294, 296, 298, 997, 1000, 1002, 1016, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1038, 1040, 1060],
  [282, 284, 286, 288, 290, 292, 294, 296, 298, 997, 1000, 319, 332, 336, 338, 340, 342, 344, 346, 348, 350, 352, 354, 356, 376, 998, 1002, 1016, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1038, 1040, 1060],
  [283, 302],
  [285, 302],
  [287, 302],
  [289, 302],
  [291, 302],
  [293, 302],
  [295, 302],
  [297, 302],
  [997, 1000, 319, 332, 336, 338, 340, 342, 344, 346, 348, 350, 352, 354, 356, 376, 998, 1002, 1016, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1038, 1040, 1060],
  [23, 30],
  [25, 30],
  [1000, 30, 319, 332, 336, 338, 340, 342, 344, 346, 348, 350, 352, 354, 356, 376, 998, 1002, 1016, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1038, 1040, 1060]
]

def rowsAtPart115 : Array (List ℕ) := #[
  [1001, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1060],
  [1000, 319, 1060, 332, 336, 338, 340, 342, 344, 346, 348, 350, 352, 354, 356, 376, 998, 1002, 1016, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1038, 1040],
  [996, 998, 1002, 1016, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1040, 1060],
  [27, 30],
  [13, 10, 8, 997, 1002, 1016, 1000, 1020, 1040, 1060],
  [14, 52, 70, 4, 54, 56, 58, 60, 62, 64, 66, 68, 50, 18, 12, 10, 8, 30, 1058, 1056, 1054, 1052, 1050, 1048, 1046, 1044, 1042, 1016, 1040, 1060],
  [15, 10, 8, 997, 1002, 1016, 1000, 1020, 1040, 1060],
  [53, 50, 18, 14, 12, 10, 8, 30, 1058, 1056, 1054, 1052, 1050, 1048, 1046, 1044, 1042, 1016, 1040, 1060],
  [71, 50, 18, 14, 12, 10, 8, 30, 1058, 1056, 1054, 1052, 1050, 1048, 1046, 1044, 1042, 1016, 1040, 1060],
  [5, 50, 18, 14, 12, 10, 8, 30, 1058, 1056, 1054, 1052, 1050, 1048, 1046, 1044, 1042, 1016, 1040, 1060],
  [55, 30, 1058, 1056, 1054, 1052, 1050, 1048, 1046, 1044, 1042, 1016, 1040, 1060],
  [57, 30, 1058, 1056, 1054, 1052, 1050, 1048, 1046, 1044, 1042, 1016, 1040, 1060],
  [59, 30, 1058, 1056, 1054, 1052, 1050, 1048, 1046, 1044, 1042, 1016, 1040, 1060],
  [61, 30, 1058, 1056, 1054, 1052, 1050, 1048, 1046, 1044, 1042, 1016, 1040, 1060],
  [63, 30, 1058, 1056, 1054, 1052, 1050, 1048, 1046, 1044, 1042, 1016, 1040, 1060],
  [65, 30, 1058, 1056, 1054, 1052, 1050, 1048, 1046, 1044, 1042, 1016, 1040, 1060],
  [67, 30, 1058, 1056, 1054, 1052, 1050, 1048, 1046, 1044, 1042, 1016, 1040, 1060],
  [69, 30, 1058, 1056, 1054, 1052, 1050, 1048, 1046, 1044, 1042, 1016, 1040, 1060],
  [50, 18, 14, 12, 10, 8, 30, 1058, 1056, 1054, 1052, 1050, 1048, 1046, 1044, 1042, 1016, 1040, 1060],
  [51, 10, 8, 30]
]

def rowsAtPart116 : Array (List ℕ) := #[
  [10, 8, 997, 1002, 1016, 1000, 1020, 1040, 1060],
  [299, 302],
  [246, 278, 238, 244, 248, 997, 1002, 1016, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1038, 1040, 1060],
  [278, 238, 244, 248, 997, 1002, 1016, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1038, 1040, 1060],
  [238, 244, 248, 997, 1002, 1016, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1038, 1040, 1060],
  [316, 304, 248, 244, 252, 250, 258, 282, 284, 286, 288, 290, 292, 294, 296, 298, 246, 254, 1060, 318, 332, 336, 338, 340, 342, 344, 346, 348, 350, 352, 354, 356, 376, 994, 998, 1000, 1002, 1016, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1038, 1040],
  [389, 400, 402, 404, 406, 410, 454],
  [397, 400, 402, 404, 406, 410, 454],
  [400, 402, 404, 406, 410, 434, 436, 438, 440, 442, 444, 446, 448, 450, 454, 466, 462, 456, 304, 244, 248, 332, 336, 338, 340, 342, 344, 346, 348, 350, 352, 354, 356, 376, 484, 488, 490, 492, 494, 496, 498, 500, 502, 504, 506, 508, 528, 998, 1002, 1016, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1038, 1040, 1060],
  [401, 410, 454],
  [403, 410, 454],
  [405, 410, 454],
  [404, 400, 1060, 402, 410, 434, 436, 438, 440, 442, 444, 446, 448, 450, 454, 466, 462, 456, 304, 244, 248, 332, 336, 338, 340, 342, 344, 346, 348, 350, 352, 354, 356, 376, 484, 488, 490, 492, 494, 496, 498, 500, 502, 504, 506, 508, 528, 998, 1002, 1016, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1038, 1040],
  [410, 434, 436, 438, 440, 442, 444, 446, 448, 450, 454, 466, 462, 456, 304, 244, 248, 332, 336, 338, 340, 342, 344, 346, 348, 350, 352, 354, 356, 376, 484, 488, 490, 492, 494, 496, 498, 500, 502, 504, 506, 508, 528, 998, 1002, 1016, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1038, 1040, 1060],
  [435, 410, 454],
  [437, 410, 454],
  [439, 410, 454],
  [441, 410, 454],
  [443, 410, 454],
  [445, 410, 454]
]

def rowsAtPart117 : Array (List ℕ) := #[
  [447, 410, 454],
  [449, 410, 454],
  [451, 410, 454],
  [455, 334, 310, 304, 254, 252, 250, 246, 242, 240, 244, 248, 332, 336, 338, 340, 342, 344, 346, 348, 350, 352, 354, 356, 376, 1018, 994, 998, 1016, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1038, 1040, 1060],
  [399, 406, 400, 402, 404, 454],
  [401, 454],
  [411, 1002, 434, 436, 438, 440, 442, 444, 446, 448, 450, 244, 248, 304, 332, 336, 356, 376, 338, 340, 342, 344, 346, 348, 350, 352, 354, 998, 1016, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1038, 1040, 1060],
  [187, 158, 160, 162, 164, 224, 486, 482, 480, 478, 476, 458, 488, 490, 492, 494, 496, 498, 500, 502, 504, 506],
  [189, 158, 160, 162, 164, 224, 486, 482, 480, 478, 476, 458, 488, 490, 492, 494, 496, 498, 500, 502, 504, 506],
  [191, 158, 160, 162, 164, 224, 486, 482, 480, 478, 476, 458, 488, 490, 492, 494, 496, 498, 500, 502, 504, 506],
  [193, 158, 160, 162, 164, 224, 485, 488, 490, 492, 494, 496, 498, 500, 502, 504, 506],
  [195, 158, 160, 162, 164, 224, 485, 488, 490, 492, 494, 496, 498, 500, 502, 504, 506],
  [197, 158, 160, 162, 164, 224, 485, 488, 490, 492, 494, 496, 498, 500, 502, 504, 506],
  [199, 158, 160, 162, 164, 224, 485, 488, 490, 492, 494, 496, 498, 500, 502, 504, 506],
  [201, 158, 160, 162, 164, 224, 485, 488, 490, 492, 494, 496, 498, 500, 502, 504, 506],
  [227, 158, 160, 162, 164, 224, 485, 488, 490, 492, 494, 496, 498, 500, 502, 504, 506],
  [175, 184, 226, 200, 198, 196, 194, 192, 190, 188, 186, 158, 160, 162, 164, 224, 485, 506, 508],
  [177, 184, 226, 200, 198, 196, 194, 192, 190, 188, 186, 158, 160, 162, 164, 224, 485, 506, 508],
  [179, 184, 226, 200, 198, 196, 194, 192, 190, 188, 186, 158, 160, 162, 164, 224, 485, 506, 508],
  [184, 226, 200, 198, 196, 194, 192, 190, 188, 186, 158, 160, 162, 164, 224, 485, 506, 508]
]

def rowsAtPart118 : Array (List ℕ) := #[
  [158, 160, 162, 164, 224, 485, 488, 490, 492, 494, 496, 498, 500, 502, 504, 506, 508],
  [9, 68, 66, 64, 62, 60, 58, 56, 54, 30, 226, 200, 198, 196, 194, 192, 190, 188, 186, 184, 170, 168, 160, 162, 164, 224, 485, 506, 508],
  [1002, 998, 1016, 1040, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1020, 1060, 226, 200, 198, 196, 194, 192, 190, 188, 186, 184, 170, 168, 160, 162, 164, 224, 485, 506, 508],
  [998, 1016, 1040, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1020, 1060, 226, 200, 198, 196, 194, 192, 190, 188, 186, 184, 170, 168, 160, 162, 164, 224, 485, 506, 508],
  [1016, 1040, 1022, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1020, 1060, 226, 200, 198, 196, 194, 192, 190, 188, 186, 184, 170, 168, 160, 162, 164, 224, 485, 506, 508],
  [1023, 1060],
  [1025, 1000, 1016, 1040, 1060],
  [1027, 1000, 1016, 1040, 1060],
  [1029, 1000, 1016, 1040, 1060],
  [1031, 1000, 1016, 1040, 1060],
  [1033, 1000, 1016, 1040, 1060],
  [1035, 1000, 1016, 1040, 1060],
  [1000, 1016, 1040, 1020, 1060, 226, 200, 198, 196, 194, 192, 190, 188, 186, 184, 170, 168, 160, 162, 164, 224, 485, 506, 508],
  [1001, 1020, 1060],
  [1017, 1020, 1060],
  [1020, 1060, 226, 200, 198, 196, 194, 192, 190, 188, 186, 184, 170, 168, 160, 162, 164, 224, 485, 506, 508],
  [1060, 226, 508, 200, 198, 196, 194, 192, 190, 188, 186, 184, 170, 168, 160, 162, 164, 224, 485, 506],
  [1061],
  [1023],
  [160, 162, 508, 164, 224, 485, 488, 490, 492, 494, 496, 498, 500, 502, 504, 506]
]

def rowsAtPart119 : Array (List ℕ) := #[
  [994, 996, 998, 1040, 1020],
  [996, 998, 1040, 1020],
  [239, 248, 258, 298, 296, 294, 292, 290, 288, 286, 284, 282, 162, 164, 224, 485, 506, 508],
  [248, 997, 1040, 1020, 162, 164, 224, 485, 506, 508],
  [997, 1040, 1020, 162, 164, 224, 485, 506, 508],
  [1040, 1020, 162, 164, 224, 485, 506, 508],
  [1020, 162, 164, 224, 485, 506, 508],
  [1021],
  [1001],
  [1017],
  [996, 1040],
  [249, 1040],
  [317, 318, 226, 204, 202, 200, 198, 196, 194, 192, 190, 188, 186, 184, 182, 178, 176, 174, 160, 158, 164, 224, 485],
  [316, 318, 248, 244, 252, 250, 258, 282, 284, 286, 288, 290, 292, 294, 296, 298, 246, 254, 1040, 332, 336, 338, 340, 342, 344, 346, 348, 350, 352, 354, 356, 376, 994, 998, 1002, 1024, 1026, 1028, 1030, 1032, 1034, 1036, 1038],
  [332, 336, 356, 376, 338, 340, 342, 344, 346, 348, 350, 352, 354, 278, 1040, 226, 204, 202, 200, 198, 196, 194, 192, 190, 188, 186, 184, 182, 178, 176, 174, 160, 158, 164, 224, 485],
  [336, 356, 376, 338, 340, 342, 344, 346, 348, 350, 352, 354, 278, 1040, 226, 222, 220, 218, 216, 214, 212, 210, 208, 206, 204, 202, 200, 198, 196, 194, 192, 190, 188, 186, 184, 182, 178, 176, 174, 160, 158, 164, 224, 485],
  [356, 376, 485, 338, 340, 342, 344, 346, 348, 350, 352, 354, 278, 1040, 226, 222, 220, 218, 216, 214, 212, 210, 208, 206, 204, 202, 200, 198, 196, 194, 192, 190, 188, 186, 184, 182, 178, 176, 174, 160, 158, 164, 224],
  [357, 338, 340, 342, 344, 346, 348, 350, 352, 354],
  [356, 338, 485, 224, 340, 342, 344, 346, 348, 350, 352, 354, 278, 1040, 226, 222, 220, 218, 216, 214, 212, 210, 208, 206, 204, 202, 200, 198, 196, 194, 192, 190, 188, 186, 184, 182, 178, 176, 174, 160, 158, 164],
  [338, 340, 342, 344, 346, 348, 350, 352, 354, 278, 1040, 226, 222, 220, 218, 216, 214, 212, 210, 208, 206, 204, 202, 200, 198, 196, 194, 192, 190, 188, 186, 184, 182, 178, 176, 174, 160, 158, 164, 224, 485]
]

def rowsAtPart120 : Array (List ℕ) := #[
  [339, 354],
  [341, 354],
  [343, 354],
  [345, 354],
  [347, 354],
  [349, 354],
  [351, 354],
  [350, 338, 485, 340, 342, 344, 346, 348, 354, 278, 1040, 226, 222, 220, 218, 216, 214, 212, 210, 208, 206, 204, 202, 200, 198, 196, 194, 192, 190, 188, 186, 184, 182, 178, 176, 174, 160, 158, 164, 224],
  [355],
  [339],
  [341],
  [343],
  [345],
  [347],
  [349],
  [351],
  [1041],
  [1025],
  [1027],
  [1029]
]

def rowsAtPart121 : Array (List ℕ) := #[
  [1031],
  [1033],
  [1035],
  [996],
  [249],
  [995],
  [999],
  [1003],
  [1019],
  [1037],
  [1039],
  [1043],
  [1045],
  [1047],
  [1049],
  [1051],
  [1053],
  [1055],
  [1057],
  [1059]
]

def rowsAtPart122 : Array (List ℕ) := #[
  [303],
  [31],
  [283],
  [285],
  [287],
  [289],
  [291],
  [293],
  [295],
  [297],
  [299],
  [21],
  [23],
  [25],
  [27],
  [55],
  [57],
  [59],
  [61],
  [63]
]

def rowsAtPart123 : Array (List ℕ) := #[
  [65],
  [67],
  [69],
  [257],
  [259],
  [17],
  [279],
  [251],
  [253],
  [245],
  [238],
  [233],
  [241],
  [243],
  [247],
  [255],
  [164, 224, 508, 485, 506],
  [334, 320, 322, 324, 306, 316, 318, 332, 352, 222, 220, 218, 216, 214, 212, 210, 208, 206, 204, 178, 176, 174, 160, 158, 224],
  [335, 316, 332, 352],
  [321, 316, 332, 352]
]

def rowsAtPart124 : Array (List ℕ) := #[
  [323, 316, 332, 352],
  [325, 316, 332, 352],
  [316, 318, 332, 352, 222, 220, 218, 216, 214, 212, 210, 208, 206, 204, 178, 176, 174, 160, 158, 224],
  [565, 548, 562, 582],
  [406, 561, 564, 562, 566, 568, 570, 572, 574, 576, 578, 580, 552, 582, 434, 436, 438, 440, 442, 444, 446, 448, 450, 317, 332, 352, 222, 220, 218, 216, 214, 212, 210, 208, 206, 204, 170, 168, 166, 162, 160, 158, 224],
  [407, 410, 454],
  [561, 564, 562, 582, 434, 436, 438, 440, 442, 444, 446, 448, 450, 317, 332, 352, 222, 220, 218, 216, 214, 212, 210, 208, 206, 204, 170, 168, 166, 162, 160, 158, 224],
  [551, 566, 568, 570, 572, 574, 576, 578, 580, 552, 564, 562, 582, 430, 428, 426, 424, 422, 420, 418, 416, 414, 412, 384, 410, 454, 222, 220, 218, 216, 214, 212, 210, 208, 206, 204, 170, 168, 166, 162, 160, 158, 224],
  [566, 568, 570, 572, 574, 576, 578, 580, 552, 560, 564, 562, 582, 430, 428, 426, 424, 422, 420, 418, 416, 414, 412, 384, 410, 454, 222, 220, 218, 216, 214, 212, 210, 208, 206, 204, 170, 168, 166, 162, 160, 158, 224],
  [567, 560, 562, 582],
  [569, 560, 562, 582],
  [571, 560, 562, 582],
  [573, 560, 562, 582],
  [575, 560, 562, 582],
  [577, 560, 562, 582],
  [579, 560, 562, 582],
  [578, 552, 566, 568, 570, 572, 574, 576, 224, 560, 564, 562, 582, 430, 428, 426, 424, 422, 420, 418, 416, 414, 412, 384, 410, 454, 222, 220, 218, 216, 214, 212, 210, 208, 206, 204, 170, 168, 166, 162, 160, 158],
  [578, 566, 158, 568, 570, 572, 574, 576, 224, 560, 564, 562, 582, 430, 428, 426, 424, 422, 420, 418, 416, 414, 412, 384, 410, 454, 222, 220, 218, 216, 214, 212, 210, 208, 206, 204, 170, 168, 166, 162, 160],
  [564, 562, 582, 434, 436, 438, 440, 442, 444, 446, 448, 450, 317, 332, 352, 222, 220, 218, 216, 214, 212, 210, 208, 206, 204, 170, 168, 166, 162, 160, 158, 224],
  [562, 582, 224, 434, 436, 438, 440, 442, 444, 446, 448, 450, 317, 332, 352, 222, 220, 218, 216, 214, 212, 210, 208, 206, 204, 170, 168, 166, 162, 160, 158]
]

def rowsAtPart125 : Array (List ℕ) := #[
  [582, 434, 436, 438, 440, 442, 444, 446, 448, 450, 317, 332, 352, 222, 220, 218, 216, 214, 212, 210, 208, 206, 204, 184, 182, 170, 168, 166, 162, 160, 158, 224],
  [583],
  [435, 454],
  [437, 454],
  [439, 454],
  [441, 454],
  [443, 454],
  [445, 454],
  [447, 454],
  [449, 454],
  [317, 332, 352, 222, 220, 218, 216, 214, 212, 210, 208, 206, 204, 184, 182, 170, 168, 166, 162, 160, 158, 224],
  [332, 352, 222, 220, 218, 216, 214, 212, 210, 208, 206, 204, 184, 182, 178, 176, 174, 170, 168, 166, 162, 160, 158, 224],
  [352, 224, 222, 220, 218, 216, 214, 212, 210, 208, 206, 204, 184, 182, 178, 176, 174, 170, 168, 166, 162, 160, 158],
  [353],
  [357],
  [224, 485, 508, 506],
  [485, 506, 508],
  [481, 486, 510, 512, 514, 516, 518, 520, 522, 524, 526, 476, 458, 506, 508],
  [486, 510, 512, 514, 516, 518, 520, 522, 524, 526, 476, 458, 506, 508],
  [318, 336, 316, 332]
]

def rowsAtPart126 : Array (List ℕ) := #[
  [336, 316, 332],
  [316, 332],
  [451, 454],
  [332, 487, 506, 508],
  [333, 225],
  [511, 476, 458, 486, 484, 506],
  [513, 458, 332, 506, 508],
  [515, 518, 520, 522, 524, 526, 476, 458, 486, 506, 508],
  [518, 520, 522, 524, 526, 476, 512, 458, 486, 506, 508],
  [519, 476, 458, 486, 484, 506],
  [521, 476, 458, 486, 484, 506],
  [523, 476, 458, 486, 484, 506],
  [525, 476, 458, 486, 484, 506],
  [476, 512, 458, 486, 506, 508],
  [458, 332, 506, 508],
  [332, 506, 508],
  [555, 552, 566, 568, 570, 572, 574, 576, 578, 562],
  [557, 552, 566, 568, 570, 572, 574, 576, 578, 562],
  [559, 552, 566, 568, 570, 572, 574, 576, 578, 562],
  [553, 562]
]

def rowsAtPart127 : Array (List ℕ) := #[
  [548, 566, 568, 570, 572, 574, 576, 578, 562, 175, 206, 208, 210, 212, 214, 216, 218, 220, 204, 160, 158, 224],
  [549, 562],
  [567, 562],
  [569, 562],
  [571, 562],
  [573, 562],
  [575, 562],
  [577, 562],
  [576, 548, 224, 566, 568, 570, 572, 574, 562, 175, 206, 208, 210, 212, 214, 216, 218, 220, 204, 160, 158],
  [562, 175, 206, 208, 210, 212, 214, 216, 218, 220, 204, 160, 158, 224],
  [175, 206, 208, 210, 212, 214, 216, 218, 220, 204, 160, 158, 224],
  [563, 548, 566, 568, 570, 572, 574, 576, 177, 206, 208, 210, 212, 214, 216, 218, 220, 204, 160, 158, 224],
  [578, 548, 566, 568, 570, 572, 574, 576, 177, 206, 208, 210, 212, 214, 216, 218, 220, 204, 160, 158, 224],
  [548, 566, 224, 568, 570, 572, 574, 576, 177, 206, 208, 210, 212, 214, 216, 218, 220, 204, 160, 158],
  [549],
  [578, 562, 222, 184, 182, 170, 166, 164, 162, 566, 568, 570, 572, 574, 576, 206, 208, 210, 212, 214, 216, 218, 220, 204, 160, 158, 224],
  [562, 222, 224, 184, 182, 170, 166, 164, 162, 566, 568, 570, 572, 574, 576, 206, 208, 210, 212, 214, 216, 218, 220, 204, 160, 158],
  [222, 184, 224, 158, 182, 170, 166, 164, 162, 566, 568, 570, 572, 574, 576, 206, 208, 210, 212, 214, 216, 218, 220, 204, 160],
  [566, 568, 570, 572, 574, 576, 206, 208, 210, 212, 214, 216, 218, 220, 204, 160, 158, 333],
  [567]
]

def rowsAtPart128 : Array (List ℕ) := #[
  [569],
  [571],
  [573],
  [575],
  [577],
  [561, 552, 207, 204, 158, 224],
  [578, 560, 562],
  [560, 562],
  [562, 207, 204, 158, 224],
  [207, 204, 158, 224],
  [563, 209, 204, 158, 224],
  [209, 204, 158, 224],
  [562, 211, 204, 158, 224],
  [211, 204, 158, 224],
  [563, 213, 204, 158, 224],
  [213, 204, 158, 224],
  [562, 215, 204, 158, 224],
  [215, 204, 158, 224],
  [563, 217, 204, 158, 224],
  [217, 204, 158, 224]
]

def rowsAtPart129 : Array (List ℕ) := #[
  [565, 562],
  [219, 160, 158, 224, 562],
  [178, 182, 166, 164, 184, 162, 220, 160, 204, 158, 224, 562],
  [179, 166, 162, 220, 160, 204, 158, 224, 562],
  [166, 164, 184, 162, 220, 160, 204, 158, 224, 562],
  [507, 202, 200, 198, 196, 194, 192, 190, 188, 186, 182, 178, 164, 184, 374, 372, 370, 368, 366, 364, 362, 360, 358, 324, 322, 320, 318, 306, 174, 176, 160, 204, 158, 224, 226],
  [164, 184, 162, 220, 160, 204, 158, 224, 562],
  [165, 162, 220, 160, 204, 158, 224, 562],
  [162, 220, 160, 204, 158, 224, 562],
  [220, 160, 204, 158, 224, 562],
  [160, 204, 158, 224, 562],
  [204, 158, 224, 562],
  [158, 224, 562],
  [509],
  [507],
  [332],
  [307],
  [311],
  [317],
  [319]
]

def rowsAtPart130 : Array (List ℕ) := #[
  [321],
  [323],
  [325],
  [335],
  [337],
  [375],
  [377],
  [225],
  [9, 159],
  [562],
  [539],
  [541],
  [551],
  [553],
  [585],
  [587],
  [589],
  [591],
  [593],
  [595]
]

def rowsAtPart131 : Array (List ℕ) := #[
  [597],
  [599],
  [601],
  [603],
  [159],
  [219, 176, 174, 178, 160],
  [176, 174, 178, 204, 160],
  [177, 204, 160],
  [175, 204, 160],
  [204, 160],
  [160],
  [163],
  [165],
  [167],
  [175],
  [177],
  [179],
  [183],
  [185],
  [187]
]

def rowsAtPart132 : Array (List ℕ) := #[
  [189],
  [191],
  [193],
  [195],
  [197],
  [199],
  [201],
  [203],
  [205],
  [227],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 1320 then (if i < 660 then (if i < 320 then (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD []))) else (if i < 240 then (if i < 200 then (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD []) else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD [])) else (if i < 280 then (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []) else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD [])))) else (if i < 480 then (if i < 400 then (if i < 360 then (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []) else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD [])) else (if i < 440 then (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD []) else (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []))) else (if i < 560 then (if i < 520 then (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD []) else (if i < 540 then rowsAtPart26[i-520]?.getD [] else rowsAtPart27[i-540]?.getD [])) else (if i < 600 then (if i < 580 then rowsAtPart28[i-560]?.getD [] else rowsAtPart29[i-580]?.getD []) else (if i < 620 then rowsAtPart30[i-600]?.getD [] else (if i < 640 then rowsAtPart31[i-620]?.getD [] else rowsAtPart32[i-640]?.getD [])))))) else (if i < 980 then (if i < 820 then (if i < 740 then (if i < 700 then (if i < 680 then rowsAtPart33[i-660]?.getD [] else rowsAtPart34[i-680]?.getD []) else (if i < 720 then rowsAtPart35[i-700]?.getD [] else rowsAtPart36[i-720]?.getD [])) else (if i < 780 then (if i < 760 then rowsAtPart37[i-740]?.getD [] else rowsAtPart38[i-760]?.getD []) else (if i < 800 then rowsAtPart39[i-780]?.getD [] else rowsAtPart40[i-800]?.getD []))) else (if i < 900 then (if i < 860 then (if i < 840 then rowsAtPart41[i-820]?.getD [] else rowsAtPart42[i-840]?.getD []) else (if i < 880 then rowsAtPart43[i-860]?.getD [] else rowsAtPart44[i-880]?.getD [])) else (if i < 940 then (if i < 920 then rowsAtPart45[i-900]?.getD [] else rowsAtPart46[i-920]?.getD []) else (if i < 960 then rowsAtPart47[i-940]?.getD [] else rowsAtPart48[i-960]?.getD [])))) else (if i < 1140 then (if i < 1060 then (if i < 1020 then (if i < 1000 then rowsAtPart49[i-980]?.getD [] else rowsAtPart50[i-1000]?.getD []) else (if i < 1040 then rowsAtPart51[i-1020]?.getD [] else rowsAtPart52[i-1040]?.getD [])) else (if i < 1100 then (if i < 1080 then rowsAtPart53[i-1060]?.getD [] else rowsAtPart54[i-1080]?.getD []) else (if i < 1120 then rowsAtPart55[i-1100]?.getD [] else rowsAtPart56[i-1120]?.getD []))) else (if i < 1220 then (if i < 1180 then (if i < 1160 then rowsAtPart57[i-1140]?.getD [] else rowsAtPart58[i-1160]?.getD []) else (if i < 1200 then rowsAtPart59[i-1180]?.getD [] else rowsAtPart60[i-1200]?.getD [])) else (if i < 1260 then (if i < 1240 then rowsAtPart61[i-1220]?.getD [] else rowsAtPart62[i-1240]?.getD []) else (if i < 1280 then rowsAtPart63[i-1260]?.getD [] else (if i < 1300 then rowsAtPart64[i-1280]?.getD [] else rowsAtPart65[i-1300]?.getD []))))))) else (if i < 1980 then (if i < 1640 then (if i < 1480 then (if i < 1400 then (if i < 1360 then (if i < 1340 then rowsAtPart66[i-1320]?.getD [] else rowsAtPart67[i-1340]?.getD []) else (if i < 1380 then rowsAtPart68[i-1360]?.getD [] else rowsAtPart69[i-1380]?.getD [])) else (if i < 1440 then (if i < 1420 then rowsAtPart70[i-1400]?.getD [] else rowsAtPart71[i-1420]?.getD []) else (if i < 1460 then rowsAtPart72[i-1440]?.getD [] else rowsAtPart73[i-1460]?.getD []))) else (if i < 1560 then (if i < 1520 then (if i < 1500 then rowsAtPart74[i-1480]?.getD [] else rowsAtPart75[i-1500]?.getD []) else (if i < 1540 then rowsAtPart76[i-1520]?.getD [] else rowsAtPart77[i-1540]?.getD [])) else (if i < 1600 then (if i < 1580 then rowsAtPart78[i-1560]?.getD [] else rowsAtPart79[i-1580]?.getD []) else (if i < 1620 then rowsAtPart80[i-1600]?.getD [] else rowsAtPart81[i-1620]?.getD [])))) else (if i < 1800 then (if i < 1720 then (if i < 1680 then (if i < 1660 then rowsAtPart82[i-1640]?.getD [] else rowsAtPart83[i-1660]?.getD []) else (if i < 1700 then rowsAtPart84[i-1680]?.getD [] else rowsAtPart85[i-1700]?.getD [])) else (if i < 1760 then (if i < 1740 then rowsAtPart86[i-1720]?.getD [] else rowsAtPart87[i-1740]?.getD []) else (if i < 1780 then rowsAtPart88[i-1760]?.getD [] else rowsAtPart89[i-1780]?.getD []))) else (if i < 1880 then (if i < 1840 then (if i < 1820 then rowsAtPart90[i-1800]?.getD [] else rowsAtPart91[i-1820]?.getD []) else (if i < 1860 then rowsAtPart92[i-1840]?.getD [] else rowsAtPart93[i-1860]?.getD [])) else (if i < 1920 then (if i < 1900 then rowsAtPart94[i-1880]?.getD [] else rowsAtPart95[i-1900]?.getD []) else (if i < 1940 then rowsAtPart96[i-1920]?.getD [] else (if i < 1960 then rowsAtPart97[i-1940]?.getD [] else rowsAtPart98[i-1960]?.getD [])))))) else (if i < 2320 then (if i < 2140 then (if i < 2060 then (if i < 2020 then (if i < 2000 then rowsAtPart99[i-1980]?.getD [] else rowsAtPart100[i-2000]?.getD []) else (if i < 2040 then rowsAtPart101[i-2020]?.getD [] else rowsAtPart102[i-2040]?.getD [])) else (if i < 2100 then (if i < 2080 then rowsAtPart103[i-2060]?.getD [] else rowsAtPart104[i-2080]?.getD []) else (if i < 2120 then rowsAtPart105[i-2100]?.getD [] else rowsAtPart106[i-2120]?.getD []))) else (if i < 2220 then (if i < 2180 then (if i < 2160 then rowsAtPart107[i-2140]?.getD [] else rowsAtPart108[i-2160]?.getD []) else (if i < 2200 then rowsAtPart109[i-2180]?.getD [] else rowsAtPart110[i-2200]?.getD [])) else (if i < 2260 then (if i < 2240 then rowsAtPart111[i-2220]?.getD [] else rowsAtPart112[i-2240]?.getD []) else (if i < 2280 then rowsAtPart113[i-2260]?.getD [] else (if i < 2300 then rowsAtPart114[i-2280]?.getD [] else rowsAtPart115[i-2300]?.getD []))))) else (if i < 2480 then (if i < 2400 then (if i < 2360 then (if i < 2340 then rowsAtPart116[i-2320]?.getD [] else rowsAtPart117[i-2340]?.getD []) else (if i < 2380 then rowsAtPart118[i-2360]?.getD [] else rowsAtPart119[i-2380]?.getD [])) else (if i < 2440 then (if i < 2420 then rowsAtPart120[i-2400]?.getD [] else rowsAtPart121[i-2420]?.getD []) else (if i < 2460 then rowsAtPart122[i-2440]?.getD [] else rowsAtPart123[i-2460]?.getD []))) else (if i < 2560 then (if i < 2520 then (if i < 2500 then rowsAtPart124[i-2480]?.getD [] else rowsAtPart125[i-2500]?.getD []) else (if i < 2540 then rowsAtPart126[i-2520]?.getD [] else rowsAtPart127[i-2540]?.getD [])) else (if i < 2600 then (if i < 2580 then rowsAtPart128[i-2560]?.getD [] else rowsAtPart129[i-2580]?.getD []) else (if i < 2620 then rowsAtPart130[i-2600]?.getD [] else (if i < 2640 then rowsAtPart131[i-2620]?.getD [] else rowsAtPart132[i-2640]?.getD []))))))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 4),
  (1, 0, 2, 5),
  (1, 0, 2, 8),
  (1, 0, 2, 9),
  (1, 0, 2, 10),
  (1, 0, 2, 11),
  (1, 0, 2, 12),
  (1, 0, 2, 13),
  (1, 0, 2, 16),
  (1, 0, 2, 17),
  (1, 0, 2, 18),
  (1, 0, 2, 19),
  (1, 0, 2, 20),
  (1, 0, 2, 21),
  (1, 0, 2, 22),
  (1, 0, 2, 23),
  (1, 0, 2, 24),
  (1, 0, 2, 25),
  (1, 0, 2, 26),
  (1, 0, 2, 27)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 2, 28),
  (1, 0, 2, 29),
  (1, 0, 2, 30),
  (1, 0, 2, 31),
  (1, 0, 2, 32),
  (1, 0, 2, 33),
  (1, 0, 2, 34),
  (1, 0, 2, 35),
  (1, 0, 2, 37),
  (1, 0, 4, 5),
  (1, 0, 4, 6),
  (1, 0, 4, 7),
  (1, 0, 4, 8),
  (1, 0, 4, 9),
  (1, 0, 4, 10),
  (1, 0, 4, 11),
  (1, 0, 4, 12),
  (1, 0, 4, 13),
  (1, 0, 4, 14),
  (1, 0, 4, 15)
]

def keysAtPart2 : Array (Key) := #[
  (1, 0, 4, 16),
  (1, 0, 4, 17),
  (1, 0, 4, 18),
  (1, 0, 4, 19),
  (1, 0, 4, 20),
  (1, 0, 4, 21),
  (1, 0, 4, 22),
  (1, 0, 4, 23),
  (1, 0, 4, 24),
  (1, 0, 4, 25),
  (1, 0, 4, 26),
  (1, 0, 4, 27),
  (1, 0, 4, 28),
  (1, 0, 4, 29),
  (1, 0, 4, 30),
  (1, 0, 4, 31),
  (1, 0, 4, 32),
  (1, 0, 4, 33),
  (1, 0, 4, 34),
  (1, 0, 4, 35)
]

def keysAtPart3 : Array (Key) := #[
  (1, 0, 4, 37),
  (1, 0, 5, 7),
  (1, 0, 5, 8),
  (1, 0, 5, 9),
  (1, 0, 5, 10),
  (1, 0, 5, 11),
  (1, 0, 5, 12),
  (1, 0, 5, 13),
  (1, 0, 5, 14),
  (1, 0, 5, 15),
  (1, 0, 5, 17),
  (1, 0, 5, 18),
  (1, 0, 5, 19),
  (1, 0, 5, 20),
  (1, 0, 5, 21),
  (1, 0, 5, 22),
  (1, 0, 5, 23),
  (1, 0, 5, 25),
  (1, 0, 5, 26),
  (1, 0, 5, 27)
]

def keysAtPart4 : Array (Key) := #[
  (1, 0, 5, 28),
  (1, 0, 5, 29),
  (1, 0, 5, 30),
  (1, 0, 5, 31),
  (1, 0, 5, 32),
  (1, 0, 5, 33),
  (1, 0, 5, 34),
  (1, 0, 5, 35),
  (1, 0, 6, 8),
  (1, 0, 6, 9),
  (1, 0, 6, 10),
  (1, 0, 6, 11),
  (1, 0, 6, 12),
  (1, 0, 6, 13),
  (1, 0, 6, 17),
  (1, 0, 6, 18),
  (1, 0, 6, 19),
  (1, 0, 6, 20),
  (1, 0, 6, 21),
  (1, 0, 6, 22)
]

def keysAtPart5 : Array (Key) := #[
  (1, 0, 6, 23),
  (1, 0, 6, 24),
  (1, 0, 6, 25),
  (1, 0, 6, 27),
  (1, 0, 6, 28),
  (1, 0, 6, 29),
  (1, 0, 6, 30),
  (1, 0, 6, 31),
  (1, 0, 6, 32),
  (1, 0, 6, 33),
  (1, 0, 6, 34),
  (1, 0, 6, 35),
  (1, 0, 7, 8),
  (1, 0, 7, 9),
  (1, 0, 7, 10),
  (1, 0, 7, 11),
  (1, 0, 7, 12),
  (1, 0, 7, 13),
  (1, 0, 7, 17),
  (1, 0, 7, 18)
]

def keysAtPart6 : Array (Key) := #[
  (1, 0, 7, 19),
  (1, 0, 7, 20),
  (1, 0, 7, 21),
  (1, 0, 7, 22),
  (1, 0, 7, 23),
  (1, 0, 7, 24),
  (1, 0, 7, 25),
  (1, 0, 7, 27),
  (1, 0, 7, 28),
  (1, 0, 7, 29),
  (1, 0, 7, 30),
  (1, 0, 7, 31),
  (1, 0, 7, 32),
  (1, 0, 7, 33),
  (1, 0, 7, 34),
  (1, 0, 7, 35),
  (1, 0, 8, 14),
  (1, 0, 8, 15),
  (1, 0, 8, 16),
  (1, 0, 8, 17)
]

def keysAtPart7 : Array (Key) := #[
  (1, 0, 8, 18),
  (1, 0, 8, 19),
  (1, 0, 8, 20),
  (1, 0, 8, 21),
  (1, 0, 8, 22),
  (1, 0, 8, 23),
  (1, 0, 8, 37),
  (1, 0, 9, 14),
  (1, 0, 9, 15),
  (1, 0, 9, 16),
  (1, 0, 9, 17),
  (1, 0, 9, 18),
  (1, 0, 9, 19),
  (1, 0, 9, 20),
  (1, 0, 9, 21),
  (1, 0, 9, 22),
  (1, 0, 9, 23),
  (1, 0, 9, 24),
  (1, 0, 10, 14),
  (1, 0, 10, 15)
]

def keysAtPart8 : Array (Key) := #[
  (1, 0, 10, 16),
  (1, 0, 10, 17),
  (1, 0, 10, 18),
  (1, 0, 10, 19),
  (1, 0, 10, 20),
  (1, 0, 10, 21),
  (1, 0, 10, 22),
  (1, 0, 10, 23),
  (1, 0, 10, 24),
  (1, 0, 10, 25),
  (1, 0, 10, 26),
  (1, 0, 10, 27),
  (1, 0, 10, 28),
  (1, 0, 10, 29),
  (1, 0, 10, 30),
  (1, 0, 10, 31),
  (1, 0, 10, 32),
  (1, 0, 10, 33),
  (1, 0, 10, 34),
  (1, 0, 10, 35)
]

def keysAtPart9 : Array (Key) := #[
  (1, 0, 10, 37),
  (1, 0, 11, 14),
  (1, 0, 11, 15),
  (1, 0, 11, 16),
  (1, 0, 11, 17),
  (1, 0, 11, 18),
  (1, 0, 11, 19),
  (1, 0, 11, 20),
  (1, 0, 11, 21),
  (1, 0, 11, 22),
  (1, 0, 11, 23),
  (1, 0, 11, 24),
  (1, 0, 11, 25),
  (1, 0, 11, 26),
  (1, 0, 11, 27),
  (1, 0, 11, 28),
  (1, 0, 11, 29),
  (1, 0, 11, 30),
  (1, 0, 11, 31),
  (1, 0, 11, 32)
]

def keysAtPart10 : Array (Key) := #[
  (1, 0, 11, 33),
  (1, 0, 11, 34),
  (1, 0, 11, 35),
  (1, 0, 11, 37),
  (1, 0, 12, 14),
  (1, 0, 12, 15),
  (1, 0, 12, 16),
  (1, 0, 12, 17),
  (1, 0, 12, 18),
  (1, 0, 12, 19),
  (1, 0, 12, 20),
  (1, 0, 12, 21),
  (1, 0, 12, 22),
  (1, 0, 12, 23),
  (1, 0, 12, 24),
  (1, 0, 12, 25),
  (1, 0, 12, 26),
  (1, 0, 12, 27),
  (1, 0, 12, 28),
  (1, 0, 12, 29)
]

def keysAtPart11 : Array (Key) := #[
  (1, 0, 12, 30),
  (1, 0, 12, 31),
  (1, 0, 12, 32),
  (1, 0, 12, 33),
  (1, 0, 12, 34),
  (1, 0, 12, 35),
  (1, 0, 12, 37),
  (1, 0, 13, 14),
  (1, 0, 13, 15),
  (1, 0, 13, 16),
  (1, 0, 13, 17),
  (1, 0, 13, 18),
  (1, 0, 13, 19),
  (1, 0, 13, 20),
  (1, 0, 13, 21),
  (1, 0, 13, 22),
  (1, 0, 13, 23),
  (1, 0, 13, 24),
  (1, 0, 13, 25),
  (1, 0, 13, 26)
]

def keysAtPart12 : Array (Key) := #[
  (1, 0, 13, 27),
  (1, 0, 13, 28),
  (1, 0, 13, 29),
  (1, 0, 13, 30),
  (1, 0, 13, 31),
  (1, 0, 13, 32),
  (1, 0, 13, 33),
  (1, 0, 13, 34),
  (1, 0, 13, 35),
  (1, 0, 13, 37),
  (1, 0, 14, 16),
  (1, 0, 14, 17),
  (1, 0, 14, 18),
  (1, 0, 14, 19),
  (1, 0, 14, 20),
  (1, 0, 14, 21),
  (1, 0, 14, 22),
  (1, 0, 14, 23),
  (1, 0, 14, 24),
  (1, 0, 14, 25)
]

def keysAtPart13 : Array (Key) := #[
  (1, 0, 14, 26),
  (1, 0, 14, 27),
  (1, 0, 14, 28),
  (1, 0, 14, 29),
  (1, 0, 14, 30),
  (1, 0, 14, 31),
  (1, 0, 14, 32),
  (1, 0, 14, 33),
  (1, 0, 14, 34),
  (1, 0, 14, 35),
  (1, 0, 14, 37),
  (1, 0, 15, 17),
  (1, 0, 15, 18),
  (1, 0, 15, 19),
  (1, 0, 15, 20),
  (1, 0, 15, 21),
  (1, 0, 15, 22),
  (1, 0, 15, 23),
  (1, 0, 15, 24),
  (1, 0, 15, 25)
]

def keysAtPart14 : Array (Key) := #[
  (1, 0, 16, 24),
  (1, 0, 16, 25),
  (1, 0, 16, 26),
  (1, 0, 16, 27),
  (1, 0, 16, 28),
  (1, 0, 16, 29),
  (1, 0, 16, 30),
  (1, 0, 16, 31),
  (1, 0, 16, 32),
  (1, 0, 16, 33),
  (1, 0, 16, 34),
  (1, 0, 16, 35),
  (1, 0, 17, 25),
  (1, 0, 17, 26),
  (1, 0, 17, 27),
  (1, 0, 17, 28),
  (1, 0, 17, 29),
  (1, 0, 17, 30),
  (1, 0, 17, 31),
  (1, 0, 17, 32)
]

def keysAtPart15 : Array (Key) := #[
  (1, 0, 17, 33),
  (1, 0, 17, 34),
  (1, 0, 17, 35),
  (1, 0, 18, 25),
  (1, 0, 18, 26),
  (1, 0, 18, 27),
  (1, 0, 18, 28),
  (1, 0, 18, 29),
  (1, 0, 18, 30),
  (1, 0, 18, 31),
  (1, 0, 18, 32),
  (1, 0, 18, 33),
  (1, 0, 18, 34),
  (1, 0, 18, 35),
  (1, 0, 19, 25),
  (1, 0, 19, 26),
  (1, 0, 19, 27),
  (1, 0, 19, 28),
  (1, 0, 19, 29),
  (1, 0, 19, 30)
]

def keysAtPart16 : Array (Key) := #[
  (1, 0, 19, 31),
  (1, 0, 19, 32),
  (1, 0, 19, 33),
  (1, 0, 19, 34),
  (1, 0, 19, 35),
  (1, 0, 20, 25),
  (1, 0, 20, 26),
  (1, 0, 20, 27),
  (1, 0, 20, 28),
  (1, 0, 20, 29),
  (1, 0, 20, 30),
  (1, 0, 20, 31),
  (1, 0, 20, 32),
  (1, 0, 20, 33),
  (1, 0, 20, 34),
  (1, 0, 20, 35),
  (1, 0, 21, 25),
  (1, 0, 21, 26),
  (1, 0, 21, 27),
  (1, 0, 21, 28)
]

def keysAtPart17 : Array (Key) := #[
  (1, 0, 21, 29),
  (1, 0, 21, 30),
  (1, 0, 21, 31),
  (1, 0, 21, 32),
  (1, 0, 21, 33),
  (1, 0, 21, 34),
  (1, 0, 21, 35),
  (1, 0, 22, 25),
  (1, 0, 22, 26),
  (1, 0, 22, 27),
  (1, 0, 22, 28),
  (1, 0, 22, 29),
  (1, 0, 22, 30),
  (1, 0, 22, 31),
  (1, 0, 22, 32),
  (1, 0, 22, 33),
  (1, 0, 22, 34),
  (1, 0, 22, 35),
  (1, 0, 23, 25),
  (1, 0, 23, 26)
]

def keysAtPart18 : Array (Key) := #[
  (1, 0, 23, 27),
  (1, 0, 23, 28),
  (1, 0, 23, 29),
  (1, 0, 23, 30),
  (1, 0, 23, 31),
  (1, 0, 23, 32),
  (1, 0, 23, 33),
  (1, 0, 23, 34),
  (1, 0, 23, 35),
  (1, 0, 24, 26),
  (1, 0, 24, 35),
  (1, 0, 24, 37),
  (1, 0, 25, 37),
  (1, 0, 27, 37),
  (1, 0, 28, 37),
  (1, 0, 29, 37),
  (1, 0, 30, 37),
  (1, 0, 31, 37),
  (1, 0, 32, 37),
  (1, 0, 33, 37)
]

def keysAtPart19 : Array (Key) := #[
  (1, 0, 34, 37),
  (1, 0, 35, 37),
  (1, 2, 3, 4),
  (1, 2, 3, 5),
  (1, 2, 3, 6),
  (1, 2, 3, 7),
  (1, 2, 3, 8),
  (1, 2, 3, 9),
  (1, 2, 3, 11),
  (1, 2, 3, 12),
  (1, 2, 3, 13),
  (1, 2, 3, 15),
  (1, 2, 3, 16),
  (1, 2, 3, 17),
  (1, 2, 3, 18),
  (1, 2, 3, 19),
  (1, 2, 3, 20),
  (1, 2, 3, 21),
  (1, 2, 3, 22),
  (1, 2, 3, 23)
]

def keysAtPart20 : Array (Key) := #[
  (1, 2, 3, 24),
  (1, 2, 3, 26),
  (1, 2, 3, 27),
  (1, 2, 3, 28),
  (1, 2, 3, 29),
  (1, 2, 3, 30),
  (1, 2, 3, 31),
  (1, 2, 3, 32),
  (1, 2, 3, 33),
  (1, 2, 3, 34),
  (1, 2, 3, 35),
  (1, 2, 3, 36),
  (1, 2, 3, 37),
  (1, 2, 4, 5),
  (1, 2, 4, 6),
  (1, 2, 4, 7),
  (1, 2, 4, 8),
  (1, 2, 4, 9),
  (1, 2, 4, 11),
  (1, 2, 4, 12)
]

def keysAtPart21 : Array (Key) := #[
  (1, 2, 4, 13),
  (1, 2, 4, 15),
  (1, 2, 4, 16),
  (1, 2, 4, 17),
  (1, 2, 4, 18),
  (1, 2, 4, 19),
  (1, 2, 4, 20),
  (1, 2, 4, 21),
  (1, 2, 4, 22),
  (1, 2, 4, 23),
  (1, 2, 4, 24),
  (1, 2, 4, 25),
  (1, 2, 4, 26),
  (1, 2, 4, 27),
  (1, 2, 4, 28),
  (1, 2, 4, 29),
  (1, 2, 4, 30),
  (1, 2, 4, 31),
  (1, 2, 4, 32),
  (1, 2, 4, 36)
]

def keysAtPart22 : Array (Key) := #[
  (1, 2, 4, 37),
  (1, 2, 5, 6),
  (1, 2, 5, 7),
  (1, 2, 5, 11),
  (1, 2, 5, 12),
  (1, 2, 5, 13),
  (1, 2, 5, 15),
  (1, 2, 5, 16),
  (1, 2, 5, 17),
  (1, 2, 5, 18),
  (1, 2, 5, 19),
  (1, 2, 5, 20),
  (1, 2, 5, 21),
  (1, 2, 5, 22),
  (1, 2, 5, 23),
  (1, 2, 5, 24),
  (1, 2, 5, 25),
  (1, 2, 5, 26),
  (1, 2, 5, 27),
  (1, 2, 5, 28)
]

def keysAtPart23 : Array (Key) := #[
  (1, 2, 5, 29),
  (1, 2, 5, 30),
  (1, 2, 5, 31),
  (1, 2, 5, 32),
  (1, 2, 5, 33),
  (1, 2, 5, 34),
  (1, 2, 5, 35),
  (1, 2, 5, 36),
  (1, 2, 5, 37),
  (1, 2, 6, 7),
  (1, 2, 6, 8),
  (1, 2, 6, 9),
  (1, 2, 6, 11),
  (1, 2, 6, 12),
  (1, 2, 6, 13),
  (1, 2, 6, 15),
  (1, 2, 6, 16),
  (1, 2, 6, 26),
  (1, 2, 6, 27),
  (1, 2, 6, 28)
]

def keysAtPart24 : Array (Key) := #[
  (1, 2, 6, 29),
  (1, 2, 6, 30),
  (1, 2, 6, 31),
  (1, 2, 6, 32),
  (1, 2, 6, 33),
  (1, 2, 6, 34),
  (1, 2, 6, 35),
  (1, 2, 6, 36),
  (1, 2, 6, 37),
  (1, 2, 7, 11),
  (1, 2, 7, 12),
  (1, 2, 7, 13),
  (1, 2, 7, 15),
  (1, 2, 7, 16),
  (1, 2, 7, 17),
  (1, 2, 7, 18),
  (1, 2, 7, 19),
  (1, 2, 7, 20),
  (1, 2, 7, 21),
  (1, 2, 7, 22)
]

def keysAtPart25 : Array (Key) := #[
  (1, 2, 7, 23),
  (1, 2, 7, 24),
  (1, 2, 7, 25),
  (1, 2, 7, 26),
  (1, 2, 7, 27),
  (1, 2, 7, 28),
  (1, 2, 7, 29),
  (1, 2, 7, 30),
  (1, 2, 7, 31),
  (1, 2, 7, 32),
  (1, 2, 7, 33),
  (1, 2, 7, 34),
  (1, 2, 7, 35),
  (1, 2, 7, 37),
  (1, 2, 8, 11),
  (1, 2, 8, 12),
  (1, 2, 8, 13),
  (1, 2, 8, 15),
  (1, 2, 8, 16),
  (1, 2, 8, 17)
]

def keysAtPart26 : Array (Key) := #[
  (1, 2, 8, 18),
  (1, 2, 8, 19),
  (1, 2, 8, 20),
  (1, 2, 8, 21),
  (1, 2, 8, 22),
  (1, 2, 8, 23),
  (1, 2, 8, 24),
  (1, 2, 8, 36),
  (1, 2, 8, 37),
  (1, 2, 9, 11),
  (1, 2, 9, 12),
  (1, 2, 9, 13),
  (1, 2, 9, 15),
  (1, 2, 9, 16),
  (1, 2, 9, 17),
  (1, 2, 9, 18),
  (1, 2, 9, 19),
  (1, 2, 9, 20),
  (1, 2, 9, 21),
  (1, 2, 9, 22)
]

def keysAtPart27 : Array (Key) := #[
  (1, 2, 9, 23),
  (1, 2, 9, 24),
  (1, 2, 9, 36),
  (1, 2, 9, 37),
  (1, 2, 11, 15),
  (1, 2, 11, 16),
  (1, 2, 11, 26),
  (1, 2, 11, 27),
  (1, 2, 11, 28),
  (1, 2, 11, 29),
  (1, 2, 11, 30),
  (1, 2, 11, 31),
  (1, 2, 11, 32),
  (1, 2, 11, 33),
  (1, 2, 11, 34),
  (1, 2, 11, 35),
  (1, 2, 11, 36),
  (1, 2, 11, 37),
  (1, 2, 12, 15),
  (1, 2, 12, 16)
]

def keysAtPart28 : Array (Key) := #[
  (1, 2, 12, 26),
  (1, 2, 12, 27),
  (1, 2, 12, 28),
  (1, 2, 12, 29),
  (1, 2, 12, 30),
  (1, 2, 12, 31),
  (1, 2, 12, 32),
  (1, 2, 12, 33),
  (1, 2, 12, 34),
  (1, 2, 12, 35),
  (1, 2, 12, 36),
  (1, 2, 12, 37),
  (1, 2, 13, 15),
  (1, 2, 13, 16),
  (1, 2, 13, 26),
  (1, 2, 13, 27),
  (1, 2, 13, 28),
  (1, 2, 13, 29),
  (1, 2, 13, 30),
  (1, 2, 13, 31)
]

def keysAtPart29 : Array (Key) := #[
  (1, 2, 13, 32),
  (1, 2, 13, 33),
  (1, 2, 13, 34),
  (1, 2, 13, 35),
  (1, 2, 13, 36),
  (1, 2, 13, 37),
  (1, 2, 15, 26),
  (1, 2, 15, 27),
  (1, 2, 15, 28),
  (1, 2, 15, 29),
  (1, 2, 15, 30),
  (1, 2, 15, 31),
  (1, 2, 15, 32),
  (1, 2, 15, 33),
  (1, 2, 15, 34),
  (1, 2, 15, 35),
  (1, 2, 16, 26),
  (1, 2, 16, 27),
  (1, 2, 16, 28),
  (1, 2, 16, 29)
]

def keysAtPart30 : Array (Key) := #[
  (1, 2, 16, 30),
  (1, 2, 16, 31),
  (1, 2, 16, 32),
  (1, 2, 16, 33),
  (1, 2, 16, 34),
  (1, 2, 16, 35),
  (1, 2, 16, 36),
  (1, 2, 17, 26),
  (1, 2, 17, 27),
  (1, 2, 17, 28),
  (1, 2, 17, 29),
  (1, 2, 17, 30),
  (1, 2, 17, 31),
  (1, 2, 17, 32),
  (1, 2, 17, 33),
  (1, 2, 17, 34),
  (1, 2, 17, 35),
  (1, 2, 17, 36),
  (1, 2, 18, 26),
  (1, 2, 18, 27)
]

def keysAtPart31 : Array (Key) := #[
  (1, 2, 18, 28),
  (1, 2, 18, 29),
  (1, 2, 18, 30),
  (1, 2, 18, 31),
  (1, 2, 18, 32),
  (1, 2, 18, 33),
  (1, 2, 18, 34),
  (1, 2, 18, 35),
  (1, 2, 18, 36),
  (1, 2, 19, 26),
  (1, 2, 19, 27),
  (1, 2, 19, 28),
  (1, 2, 19, 29),
  (1, 2, 19, 30),
  (1, 2, 19, 31),
  (1, 2, 19, 32),
  (1, 2, 19, 33),
  (1, 2, 19, 34),
  (1, 2, 19, 35),
  (1, 2, 19, 36)
]

def keysAtPart32 : Array (Key) := #[
  (1, 2, 20, 26),
  (1, 2, 20, 27),
  (1, 2, 20, 28),
  (1, 2, 20, 29),
  (1, 2, 20, 30),
  (1, 2, 20, 31),
  (1, 2, 20, 32),
  (1, 2, 20, 33),
  (1, 2, 20, 34),
  (1, 2, 20, 35),
  (1, 2, 20, 36),
  (1, 2, 21, 26),
  (1, 2, 21, 27),
  (1, 2, 21, 28),
  (1, 2, 21, 29),
  (1, 2, 21, 30),
  (1, 2, 21, 31),
  (1, 2, 21, 32),
  (1, 2, 21, 33),
  (1, 2, 21, 34)
]

def keysAtPart33 : Array (Key) := #[
  (1, 2, 21, 35),
  (1, 2, 21, 36),
  (1, 2, 22, 26),
  (1, 2, 22, 27),
  (1, 2, 22, 28),
  (1, 2, 22, 29),
  (1, 2, 22, 30),
  (1, 2, 22, 31),
  (1, 2, 22, 32),
  (1, 2, 22, 33),
  (1, 2, 22, 34),
  (1, 2, 22, 35),
  (1, 2, 22, 36),
  (1, 2, 23, 26),
  (1, 2, 23, 27),
  (1, 2, 23, 28),
  (1, 2, 23, 29),
  (1, 2, 23, 30),
  (1, 2, 23, 31),
  (1, 2, 23, 32)
]

def keysAtPart34 : Array (Key) := #[
  (1, 2, 23, 33),
  (1, 2, 23, 34),
  (1, 2, 23, 35),
  (1, 2, 23, 36),
  (1, 2, 24, 26),
  (1, 2, 24, 27),
  (1, 2, 24, 28),
  (1, 2, 24, 29),
  (1, 2, 24, 30),
  (1, 2, 24, 31),
  (1, 2, 24, 32),
  (1, 2, 24, 33),
  (1, 2, 24, 34),
  (1, 2, 24, 35),
  (1, 2, 24, 36),
  (1, 2, 26, 36),
  (1, 2, 26, 37),
  (1, 2, 27, 36),
  (1, 2, 27, 37),
  (1, 2, 28, 36)
]

def keysAtPart35 : Array (Key) := #[
  (1, 2, 28, 37),
  (1, 2, 29, 36),
  (1, 2, 29, 37),
  (1, 2, 30, 36),
  (1, 2, 30, 37),
  (1, 2, 31, 36),
  (1, 2, 31, 37),
  (1, 2, 32, 36),
  (1, 2, 32, 37),
  (1, 2, 33, 36),
  (1, 2, 33, 37),
  (1, 2, 34, 36),
  (1, 2, 34, 37),
  (1, 2, 35, 37),
  (1, 2, 36, 37),
  (1, 3, 2, 5),
  (1, 3, 2, 8),
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 11)
]

def keysAtPart36 : Array (Key) := #[
  (1, 3, 2, 12),
  (1, 3, 2, 13),
  (1, 3, 2, 27),
  (1, 3, 2, 28),
  (1, 3, 2, 29),
  (1, 3, 2, 30),
  (1, 3, 2, 31),
  (1, 3, 2, 32),
  (1, 3, 2, 33),
  (1, 3, 2, 34),
  (1, 3, 2, 35),
  (1, 3, 5, 6),
  (1, 3, 5, 7),
  (1, 3, 5, 8),
  (1, 3, 5, 9),
  (1, 3, 5, 10),
  (1, 3, 5, 11),
  (1, 3, 5, 12),
  (1, 3, 5, 13),
  (1, 3, 5, 14)
]

def keysAtPart37 : Array (Key) := #[
  (1, 3, 5, 15),
  (1, 3, 5, 25),
  (1, 3, 5, 26),
  (1, 3, 5, 27),
  (1, 3, 5, 28),
  (1, 3, 5, 29),
  (1, 3, 5, 30),
  (1, 3, 5, 31),
  (1, 3, 5, 32),
  (1, 3, 5, 33),
  (1, 3, 5, 34),
  (1, 3, 5, 35),
  (1, 3, 5, 37),
  (1, 3, 6, 8),
  (1, 3, 6, 9),
  (1, 3, 6, 10),
  (1, 3, 6, 11),
  (1, 3, 6, 12),
  (1, 3, 6, 13),
  (1, 3, 6, 27)
]

def keysAtPart38 : Array (Key) := #[
  (1, 3, 6, 28),
  (1, 3, 6, 29),
  (1, 3, 6, 30),
  (1, 3, 6, 31),
  (1, 3, 6, 32),
  (1, 3, 6, 33),
  (1, 3, 6, 34),
  (1, 3, 6, 35),
  (1, 3, 7, 8),
  (1, 3, 7, 9),
  (1, 3, 7, 10),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 7, 13),
  (1, 3, 7, 27),
  (1, 3, 7, 28),
  (1, 3, 7, 29),
  (1, 3, 7, 30),
  (1, 3, 7, 31),
  (1, 3, 7, 32)
]

def keysAtPart39 : Array (Key) := #[
  (1, 3, 7, 33),
  (1, 3, 7, 34),
  (1, 3, 7, 35),
  (1, 3, 7, 37),
  (1, 3, 8, 10),
  (1, 3, 8, 11),
  (1, 3, 8, 12),
  (1, 3, 8, 14),
  (1, 3, 8, 15),
  (1, 3, 8, 17),
  (1, 3, 8, 18),
  (1, 3, 8, 19),
  (1, 3, 8, 20),
  (1, 3, 8, 21),
  (1, 3, 8, 22),
  (1, 3, 8, 23),
  (1, 3, 8, 24),
  (1, 3, 8, 25),
  (1, 3, 8, 27),
  (1, 3, 8, 28)
]

def keysAtPart40 : Array (Key) := #[
  (1, 3, 8, 29),
  (1, 3, 8, 30),
  (1, 3, 8, 31),
  (1, 3, 8, 32),
  (1, 3, 8, 33),
  (1, 3, 8, 34),
  (1, 3, 8, 35),
  (1, 3, 8, 37),
  (1, 3, 9, 11),
  (1, 3, 9, 12),
  (1, 3, 9, 13),
  (1, 3, 9, 14),
  (1, 3, 9, 15),
  (1, 3, 9, 17),
  (1, 3, 9, 18),
  (1, 3, 9, 19),
  (1, 3, 9, 20),
  (1, 3, 9, 21),
  (1, 3, 9, 22),
  (1, 3, 9, 23)
]

def keysAtPart41 : Array (Key) := #[
  (1, 3, 9, 24),
  (1, 3, 9, 25),
  (1, 3, 9, 27),
  (1, 3, 9, 28),
  (1, 3, 9, 29),
  (1, 3, 9, 30),
  (1, 3, 9, 31),
  (1, 3, 9, 32),
  (1, 3, 9, 33),
  (1, 3, 9, 34),
  (1, 3, 9, 35),
  (1, 3, 9, 37),
  (1, 3, 10, 11),
  (1, 3, 10, 12),
  (1, 3, 10, 14),
  (1, 3, 10, 15),
  (1, 3, 10, 17),
  (1, 3, 10, 18),
  (1, 3, 10, 19),
  (1, 3, 10, 20)
]

def keysAtPart42 : Array (Key) := #[
  (1, 3, 10, 21),
  (1, 3, 10, 22),
  (1, 3, 10, 23),
  (1, 3, 10, 24),
  (1, 3, 10, 25),
  (1, 3, 10, 27),
  (1, 3, 10, 28),
  (1, 3, 10, 29),
  (1, 3, 10, 30),
  (1, 3, 10, 31),
  (1, 3, 10, 32),
  (1, 3, 10, 33),
  (1, 3, 10, 34),
  (1, 3, 10, 35),
  (1, 3, 10, 37),
  (1, 3, 11, 14),
  (1, 3, 11, 15),
  (1, 3, 11, 17),
  (1, 3, 11, 18),
  (1, 3, 11, 19)
]

def keysAtPart43 : Array (Key) := #[
  (1, 3, 11, 20),
  (1, 3, 11, 21),
  (1, 3, 11, 22),
  (1, 3, 11, 23),
  (1, 3, 11, 24),
  (1, 3, 11, 25),
  (1, 3, 11, 37),
  (1, 3, 12, 14),
  (1, 3, 12, 15),
  (1, 3, 12, 17),
  (1, 3, 12, 18),
  (1, 3, 12, 19),
  (1, 3, 12, 20),
  (1, 3, 12, 21),
  (1, 3, 12, 22),
  (1, 3, 12, 23),
  (1, 3, 12, 24),
  (1, 3, 12, 25),
  (1, 3, 12, 37),
  (1, 3, 13, 14)
]

def keysAtPart44 : Array (Key) := #[
  (1, 3, 13, 15),
  (1, 3, 13, 17),
  (1, 3, 13, 18),
  (1, 3, 13, 19),
  (1, 3, 13, 20),
  (1, 3, 13, 21),
  (1, 3, 13, 22),
  (1, 3, 13, 23),
  (1, 3, 13, 24),
  (1, 3, 13, 25),
  (1, 3, 13, 37),
  (1, 3, 14, 27),
  (1, 3, 14, 28),
  (1, 3, 14, 29),
  (1, 3, 14, 30),
  (1, 3, 14, 31),
  (1, 3, 14, 32),
  (1, 3, 14, 33),
  (1, 3, 14, 34),
  (1, 3, 14, 35)
]

def keysAtPart45 : Array (Key) := #[
  (1, 3, 14, 37),
  (1, 3, 15, 27),
  (1, 3, 15, 28),
  (1, 3, 15, 29),
  (1, 3, 15, 30),
  (1, 3, 15, 31),
  (1, 3, 15, 32),
  (1, 3, 15, 33),
  (1, 3, 15, 34),
  (1, 3, 15, 35),
  (1, 3, 15, 37),
  (1, 3, 17, 27),
  (1, 3, 17, 28),
  (1, 3, 17, 29),
  (1, 3, 17, 30),
  (1, 3, 17, 31),
  (1, 3, 17, 32),
  (1, 3, 17, 33),
  (1, 3, 17, 34),
  (1, 3, 17, 35)
]

def keysAtPart46 : Array (Key) := #[
  (1, 3, 18, 27),
  (1, 3, 18, 28),
  (1, 3, 18, 29),
  (1, 3, 18, 30),
  (1, 3, 18, 31),
  (1, 3, 18, 32),
  (1, 3, 18, 33),
  (1, 3, 18, 34),
  (1, 3, 18, 35),
  (1, 3, 19, 27),
  (1, 3, 19, 28),
  (1, 3, 19, 29),
  (1, 3, 19, 30),
  (1, 3, 19, 31),
  (1, 3, 19, 32),
  (1, 3, 19, 33),
  (1, 3, 19, 34),
  (1, 3, 19, 35),
  (1, 3, 20, 27),
  (1, 3, 20, 28)
]

def keysAtPart47 : Array (Key) := #[
  (1, 3, 20, 29),
  (1, 3, 20, 30),
  (1, 3, 20, 31),
  (1, 3, 20, 32),
  (1, 3, 20, 33),
  (1, 3, 20, 34),
  (1, 3, 20, 35),
  (1, 3, 21, 27),
  (1, 3, 21, 28),
  (1, 3, 21, 29),
  (1, 3, 21, 30),
  (1, 3, 21, 31),
  (1, 3, 21, 32),
  (1, 3, 21, 33),
  (1, 3, 21, 34),
  (1, 3, 21, 35),
  (1, 3, 22, 27),
  (1, 3, 22, 28),
  (1, 3, 22, 29),
  (1, 3, 22, 30)
]

def keysAtPart48 : Array (Key) := #[
  (1, 3, 22, 31),
  (1, 3, 22, 32),
  (1, 3, 22, 33),
  (1, 3, 22, 34),
  (1, 3, 22, 35),
  (1, 3, 23, 27),
  (1, 3, 23, 28),
  (1, 3, 23, 29),
  (1, 3, 23, 30),
  (1, 3, 23, 31),
  (1, 3, 23, 32),
  (1, 3, 23, 33),
  (1, 3, 23, 34),
  (1, 3, 23, 35),
  (1, 3, 24, 27),
  (1, 3, 24, 28),
  (1, 3, 24, 29),
  (1, 3, 24, 30),
  (1, 3, 24, 31),
  (1, 3, 24, 32)
]

def keysAtPart49 : Array (Key) := #[
  (1, 3, 24, 33),
  (1, 3, 24, 34),
  (1, 3, 24, 35),
  (1, 3, 25, 27),
  (1, 3, 25, 28),
  (1, 3, 25, 29),
  (1, 3, 25, 30),
  (1, 3, 25, 31),
  (1, 3, 25, 32),
  (1, 3, 25, 33),
  (1, 3, 25, 34),
  (1, 3, 25, 35),
  (1, 3, 25, 37),
  (1, 3, 26, 37),
  (1, 3, 27, 37),
  (1, 3, 28, 37),
  (1, 3, 29, 37),
  (1, 3, 30, 37),
  (1, 3, 31, 37),
  (1, 3, 32, 37)
]

def keysAtPart50 : Array (Key) := #[
  (1, 3, 33, 37),
  (1, 3, 34, 37),
  (1, 3, 35, 37),
  (1, 4, 0, 1),
  (1, 4, 0, 6),
  (1, 4, 0, 7),
  (1, 4, 0, 8),
  (1, 4, 0, 9),
  (1, 4, 0, 10),
  (1, 4, 0, 15),
  (1, 4, 1, 3),
  (1, 4, 1, 6),
  (1, 4, 1, 14),
  (1, 4, 1, 16),
  (1, 4, 1, 17),
  (1, 4, 1, 18),
  (1, 4, 1, 19),
  (1, 4, 1, 20),
  (1, 4, 1, 21),
  (1, 4, 1, 22)
]

def keysAtPart51 : Array (Key) := #[
  (1, 4, 1, 23),
  (1, 4, 1, 24),
  (1, 4, 1, 25),
  (1, 4, 1, 26),
  (1, 4, 1, 36),
  (1, 4, 1, 37),
  (1, 4, 3, 6),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 9),
  (1, 4, 3, 10),
  (1, 4, 3, 14),
  (1, 4, 3, 15),
  (1, 4, 6, 7),
  (1, 4, 6, 8),
  (1, 4, 6, 9),
  (1, 4, 6, 10),
  (1, 4, 6, 14),
  (1, 4, 6, 15),
  (1, 4, 6, 16)
]

def keysAtPart52 : Array (Key) := #[
  (1, 4, 6, 17),
  (1, 4, 6, 18),
  (1, 4, 6, 19),
  (1, 4, 6, 20),
  (1, 4, 6, 21),
  (1, 4, 6, 22),
  (1, 4, 6, 23),
  (1, 4, 6, 24),
  (1, 4, 6, 25),
  (1, 4, 6, 26),
  (1, 4, 6, 27),
  (1, 4, 6, 28),
  (1, 4, 6, 29),
  (1, 4, 6, 30),
  (1, 4, 6, 31),
  (1, 4, 6, 32),
  (1, 4, 6, 33),
  (1, 4, 6, 34),
  (1, 4, 6, 35),
  (1, 4, 6, 36)
]

def keysAtPart53 : Array (Key) := #[
  (1, 4, 6, 37),
  (1, 4, 7, 8),
  (1, 4, 7, 9),
  (1, 4, 7, 10),
  (1, 4, 7, 14),
  (1, 4, 7, 15),
  (1, 4, 7, 16),
  (1, 4, 7, 17),
  (1, 4, 7, 18),
  (1, 4, 7, 19),
  (1, 4, 7, 20),
  (1, 4, 7, 21),
  (1, 4, 7, 22),
  (1, 4, 7, 23),
  (1, 4, 7, 24),
  (1, 4, 7, 25),
  (1, 4, 7, 26),
  (1, 4, 7, 36),
  (1, 4, 7, 37),
  (1, 4, 8, 14)
]

def keysAtPart54 : Array (Key) := #[
  (1, 4, 8, 16),
  (1, 4, 8, 17),
  (1, 4, 8, 18),
  (1, 4, 8, 19),
  (1, 4, 8, 20),
  (1, 4, 8, 21),
  (1, 4, 8, 22),
  (1, 4, 8, 23),
  (1, 4, 8, 24),
  (1, 4, 8, 25),
  (1, 4, 8, 26),
  (1, 4, 8, 36),
  (1, 4, 8, 37),
  (1, 4, 9, 14),
  (1, 4, 9, 16),
  (1, 4, 9, 17),
  (1, 4, 9, 18),
  (1, 4, 9, 19),
  (1, 4, 9, 20),
  (1, 4, 9, 21)
]

def keysAtPart55 : Array (Key) := #[
  (1, 4, 9, 22),
  (1, 4, 9, 23),
  (1, 4, 9, 24),
  (1, 4, 9, 25),
  (1, 4, 9, 26),
  (1, 4, 9, 36),
  (1, 4, 9, 37),
  (1, 4, 10, 14),
  (1, 4, 10, 16),
  (1, 4, 10, 17),
  (1, 4, 10, 18),
  (1, 4, 10, 19),
  (1, 4, 10, 20),
  (1, 4, 10, 21),
  (1, 4, 10, 22),
  (1, 4, 10, 23),
  (1, 4, 10, 24),
  (1, 4, 10, 25),
  (1, 4, 10, 26),
  (1, 4, 10, 36)
]

def keysAtPart56 : Array (Key) := #[
  (1, 4, 10, 37),
  (1, 4, 14, 15),
  (1, 4, 14, 16),
  (1, 4, 14, 17),
  (1, 4, 14, 18),
  (1, 4, 14, 19),
  (1, 4, 14, 20),
  (1, 4, 14, 21),
  (1, 4, 14, 22),
  (1, 4, 14, 23),
  (1, 4, 14, 24),
  (1, 4, 14, 25),
  (1, 4, 14, 26),
  (1, 4, 14, 35),
  (1, 4, 14, 36),
  (1, 4, 14, 37),
  (1, 4, 15, 16),
  (1, 4, 15, 17),
  (1, 4, 15, 18),
  (1, 4, 15, 19)
]

def keysAtPart57 : Array (Key) := #[
  (1, 4, 15, 20),
  (1, 4, 15, 21),
  (1, 4, 15, 22),
  (1, 4, 15, 23),
  (1, 4, 15, 24),
  (1, 4, 15, 25),
  (1, 4, 15, 26),
  (1, 4, 15, 36),
  (1, 4, 15, 37),
  (1, 4, 16, 26),
  (1, 4, 16, 27),
  (1, 4, 16, 28),
  (1, 4, 16, 29),
  (1, 4, 16, 30),
  (1, 4, 16, 31),
  (1, 4, 16, 32),
  (1, 4, 16, 33),
  (1, 4, 16, 34),
  (1, 4, 16, 35),
  (1, 4, 16, 36)
]

def keysAtPart58 : Array (Key) := #[
  (1, 4, 17, 26),
  (1, 4, 17, 27),
  (1, 4, 17, 28),
  (1, 4, 17, 29),
  (1, 4, 17, 30),
  (1, 4, 17, 31),
  (1, 4, 17, 32),
  (1, 4, 17, 33),
  (1, 4, 17, 34),
  (1, 4, 17, 35),
  (1, 4, 18, 26),
  (1, 4, 18, 27),
  (1, 4, 18, 28),
  (1, 4, 18, 29),
  (1, 4, 18, 30),
  (1, 4, 18, 31),
  (1, 4, 18, 32),
  (1, 4, 18, 33),
  (1, 4, 18, 34),
  (1, 4, 18, 35)
]

def keysAtPart59 : Array (Key) := #[
  (1, 4, 19, 26),
  (1, 4, 19, 27),
  (1, 4, 19, 28),
  (1, 4, 19, 29),
  (1, 4, 19, 30),
  (1, 4, 19, 31),
  (1, 4, 19, 32),
  (1, 4, 19, 33),
  (1, 4, 19, 34),
  (1, 4, 19, 35),
  (1, 4, 20, 26),
  (1, 4, 20, 27),
  (1, 4, 20, 28),
  (1, 4, 20, 29),
  (1, 4, 20, 30),
  (1, 4, 20, 31),
  (1, 4, 20, 32),
  (1, 4, 20, 33),
  (1, 4, 20, 34),
  (1, 4, 20, 35)
]

def keysAtPart60 : Array (Key) := #[
  (1, 4, 21, 26),
  (1, 4, 21, 27),
  (1, 4, 21, 28),
  (1, 4, 21, 29),
  (1, 4, 21, 30),
  (1, 4, 21, 31),
  (1, 4, 21, 32),
  (1, 4, 21, 33),
  (1, 4, 21, 34),
  (1, 4, 21, 35),
  (1, 4, 22, 26),
  (1, 4, 22, 27),
  (1, 4, 22, 28),
  (1, 4, 22, 29),
  (1, 4, 22, 30),
  (1, 4, 22, 31),
  (1, 4, 22, 32),
  (1, 4, 22, 33),
  (1, 4, 22, 34),
  (1, 4, 22, 35)
]

def keysAtPart61 : Array (Key) := #[
  (1, 4, 23, 26),
  (1, 4, 23, 27),
  (1, 4, 23, 28),
  (1, 4, 23, 29),
  (1, 4, 23, 30),
  (1, 4, 23, 31),
  (1, 4, 23, 32),
  (1, 4, 23, 33),
  (1, 4, 23, 34),
  (1, 4, 23, 35),
  (1, 4, 24, 26),
  (1, 4, 24, 27),
  (1, 4, 24, 28),
  (1, 4, 24, 29),
  (1, 4, 24, 30),
  (1, 4, 24, 31),
  (1, 4, 24, 32),
  (1, 4, 24, 33),
  (1, 4, 24, 34),
  (1, 4, 24, 35)
]

def keysAtPart62 : Array (Key) := #[
  (1, 4, 25, 27),
  (1, 4, 25, 28),
  (1, 4, 25, 29),
  (1, 4, 25, 30),
  (1, 4, 25, 31),
  (1, 4, 25, 32),
  (1, 4, 25, 33),
  (1, 4, 25, 34),
  (1, 4, 25, 35),
  (1, 4, 25, 37),
  (1, 4, 26, 37),
  (1, 4, 27, 37),
  (1, 4, 28, 37),
  (1, 4, 29, 37),
  (1, 4, 30, 37),
  (1, 4, 31, 37),
  (1, 4, 32, 37),
  (1, 4, 33, 37),
  (1, 4, 34, 37),
  (1, 4, 35, 37)
]

def keysAtPart63 : Array (Key) := #[
  (1, 5, 2, 4),
  (1, 5, 2, 7),
  (1, 5, 2, 8),
  (1, 5, 2, 9),
  (1, 5, 2, 10),
  (1, 5, 2, 11),
  (1, 5, 2, 12),
  (1, 5, 2, 13),
  (1, 5, 2, 27),
  (1, 5, 2, 28),
  (1, 5, 2, 29),
  (1, 5, 2, 30),
  (1, 5, 2, 31),
  (1, 5, 2, 32),
  (1, 5, 2, 33),
  (1, 5, 2, 34),
  (1, 5, 2, 35),
  (1, 5, 4, 7),
  (1, 5, 4, 14),
  (1, 5, 4, 15)
]

def keysAtPart64 : Array (Key) := #[
  (1, 5, 4, 16),
  (1, 5, 4, 17),
  (1, 5, 4, 18),
  (1, 5, 4, 19),
  (1, 5, 4, 20),
  (1, 5, 4, 21),
  (1, 5, 4, 22),
  (1, 5, 4, 23),
  (1, 5, 4, 24),
  (1, 5, 4, 25),
  (1, 5, 4, 37),
  (1, 5, 7, 8),
  (1, 5, 7, 9),
  (1, 5, 7, 10),
  (1, 5, 7, 11),
  (1, 5, 7, 12),
  (1, 5, 7, 13),
  (1, 5, 7, 15),
  (1, 5, 7, 16),
  (1, 5, 7, 17)
]

def keysAtPart65 : Array (Key) := #[
  (1, 5, 7, 18),
  (1, 5, 7, 19),
  (1, 5, 7, 20),
  (1, 5, 7, 21),
  (1, 5, 7, 22),
  (1, 5, 7, 23),
  (1, 5, 7, 24),
  (1, 5, 7, 25),
  (1, 5, 7, 27),
  (1, 5, 7, 28),
  (1, 5, 7, 29),
  (1, 5, 7, 30),
  (1, 5, 7, 31),
  (1, 5, 7, 32),
  (1, 5, 7, 33),
  (1, 5, 7, 34),
  (1, 5, 7, 35),
  (1, 5, 7, 37),
  (1, 5, 8, 10),
  (1, 5, 8, 11)
]

def keysAtPart66 : Array (Key) := #[
  (1, 5, 8, 12),
  (1, 5, 8, 13),
  (1, 5, 8, 14),
  (1, 5, 8, 15),
  (1, 5, 8, 16),
  (1, 5, 8, 17),
  (1, 5, 8, 18),
  (1, 5, 8, 19),
  (1, 5, 8, 20),
  (1, 5, 8, 21),
  (1, 5, 8, 22),
  (1, 5, 8, 23),
  (1, 5, 8, 24),
  (1, 5, 8, 25),
  (1, 5, 8, 37),
  (1, 5, 9, 11),
  (1, 5, 9, 12),
  (1, 5, 9, 13),
  (1, 5, 9, 14),
  (1, 5, 9, 15)
]

def keysAtPart67 : Array (Key) := #[
  (1, 5, 9, 16),
  (1, 5, 9, 17),
  (1, 5, 9, 18),
  (1, 5, 9, 19),
  (1, 5, 9, 20),
  (1, 5, 9, 21),
  (1, 5, 9, 22),
  (1, 5, 9, 23),
  (1, 5, 9, 24),
  (1, 5, 9, 25),
  (1, 5, 9, 37),
  (1, 5, 10, 11),
  (1, 5, 10, 12),
  (1, 5, 10, 13),
  (1, 5, 10, 14),
  (1, 5, 10, 15),
  (1, 5, 10, 16),
  (1, 5, 10, 17),
  (1, 5, 10, 18),
  (1, 5, 10, 19)
]

def keysAtPart68 : Array (Key) := #[
  (1, 5, 10, 20),
  (1, 5, 10, 21),
  (1, 5, 10, 22),
  (1, 5, 10, 23),
  (1, 5, 10, 24),
  (1, 5, 10, 25),
  (1, 5, 10, 27),
  (1, 5, 10, 28),
  (1, 5, 10, 29),
  (1, 5, 10, 30),
  (1, 5, 10, 31),
  (1, 5, 10, 32),
  (1, 5, 10, 33),
  (1, 5, 10, 34),
  (1, 5, 10, 35),
  (1, 5, 10, 37),
  (1, 5, 11, 14),
  (1, 5, 11, 15),
  (1, 5, 11, 16),
  (1, 5, 11, 17)
]

def keysAtPart69 : Array (Key) := #[
  (1, 5, 11, 18),
  (1, 5, 11, 19),
  (1, 5, 11, 20),
  (1, 5, 11, 21),
  (1, 5, 11, 22),
  (1, 5, 11, 23),
  (1, 5, 11, 24),
  (1, 5, 11, 25),
  (1, 5, 11, 27),
  (1, 5, 11, 28),
  (1, 5, 11, 29),
  (1, 5, 11, 30),
  (1, 5, 11, 31),
  (1, 5, 11, 32),
  (1, 5, 11, 33),
  (1, 5, 11, 34),
  (1, 5, 11, 35),
  (1, 5, 11, 37),
  (1, 5, 12, 14),
  (1, 5, 12, 15)
]

def keysAtPart70 : Array (Key) := #[
  (1, 5, 12, 16),
  (1, 5, 12, 17),
  (1, 5, 12, 18),
  (1, 5, 12, 19),
  (1, 5, 12, 20),
  (1, 5, 12, 21),
  (1, 5, 12, 22),
  (1, 5, 12, 23),
  (1, 5, 12, 24),
  (1, 5, 12, 25),
  (1, 5, 12, 27),
  (1, 5, 12, 28),
  (1, 5, 12, 29),
  (1, 5, 12, 30),
  (1, 5, 12, 31),
  (1, 5, 12, 32),
  (1, 5, 12, 33),
  (1, 5, 12, 34),
  (1, 5, 12, 35),
  (1, 5, 12, 37)
]

def keysAtPart71 : Array (Key) := #[
  (1, 5, 13, 14),
  (1, 5, 13, 15),
  (1, 5, 13, 16),
  (1, 5, 13, 17),
  (1, 5, 13, 18),
  (1, 5, 13, 19),
  (1, 5, 13, 20),
  (1, 5, 13, 21),
  (1, 5, 13, 22),
  (1, 5, 13, 23),
  (1, 5, 13, 24),
  (1, 5, 13, 25),
  (1, 5, 13, 27),
  (1, 5, 13, 28),
  (1, 5, 13, 29),
  (1, 5, 13, 30),
  (1, 5, 13, 31),
  (1, 5, 13, 32),
  (1, 5, 13, 33),
  (1, 5, 13, 34)
]

def keysAtPart72 : Array (Key) := #[
  (1, 5, 13, 35),
  (1, 5, 13, 37),
  (1, 5, 14, 27),
  (1, 5, 14, 28),
  (1, 5, 14, 29),
  (1, 5, 14, 30),
  (1, 5, 14, 31),
  (1, 5, 14, 32),
  (1, 5, 14, 33),
  (1, 5, 14, 34),
  (1, 5, 14, 35),
  (1, 5, 15, 27),
  (1, 5, 15, 28),
  (1, 5, 15, 29),
  (1, 5, 15, 30),
  (1, 5, 15, 31),
  (1, 5, 15, 32),
  (1, 5, 15, 33),
  (1, 5, 15, 34),
  (1, 5, 15, 35)
]

def keysAtPart73 : Array (Key) := #[
  (1, 5, 16, 27),
  (1, 5, 16, 28),
  (1, 5, 16, 29),
  (1, 5, 16, 30),
  (1, 5, 16, 31),
  (1, 5, 16, 32),
  (1, 5, 16, 33),
  (1, 5, 16, 34),
  (1, 5, 16, 35),
  (1, 5, 17, 27),
  (1, 5, 17, 28),
  (1, 5, 17, 29),
  (1, 5, 17, 30),
  (1, 5, 17, 31),
  (1, 5, 17, 32),
  (1, 5, 17, 33),
  (1, 5, 17, 34),
  (1, 5, 17, 35),
  (1, 5, 18, 27),
  (1, 5, 18, 28)
]

def keysAtPart74 : Array (Key) := #[
  (1, 5, 18, 29),
  (1, 5, 18, 30),
  (1, 5, 18, 31),
  (1, 5, 18, 32),
  (1, 5, 18, 33),
  (1, 5, 18, 34),
  (1, 5, 18, 35),
  (1, 5, 19, 27),
  (1, 5, 19, 28),
  (1, 5, 19, 29),
  (1, 5, 19, 30),
  (1, 5, 19, 31),
  (1, 5, 19, 32),
  (1, 5, 19, 33),
  (1, 5, 19, 34),
  (1, 5, 19, 35),
  (1, 5, 20, 27),
  (1, 5, 20, 28),
  (1, 5, 20, 29),
  (1, 5, 20, 30)
]

def keysAtPart75 : Array (Key) := #[
  (1, 5, 20, 31),
  (1, 5, 20, 32),
  (1, 5, 20, 33),
  (1, 5, 20, 34),
  (1, 5, 20, 35),
  (1, 5, 21, 27),
  (1, 5, 21, 28),
  (1, 5, 21, 29),
  (1, 5, 21, 30),
  (1, 5, 21, 31),
  (1, 5, 21, 32),
  (1, 5, 21, 33),
  (1, 5, 21, 34),
  (1, 5, 21, 35),
  (1, 5, 22, 27),
  (1, 5, 22, 28),
  (1, 5, 22, 29),
  (1, 5, 22, 30),
  (1, 5, 22, 31),
  (1, 5, 22, 32)
]

def keysAtPart76 : Array (Key) := #[
  (1, 5, 22, 33),
  (1, 5, 22, 34),
  (1, 5, 22, 35),
  (1, 5, 23, 27),
  (1, 5, 23, 28),
  (1, 5, 23, 29),
  (1, 5, 23, 30),
  (1, 5, 23, 31),
  (1, 5, 23, 32),
  (1, 5, 23, 33),
  (1, 5, 23, 34),
  (1, 5, 23, 35),
  (1, 5, 24, 27),
  (1, 5, 24, 28),
  (1, 5, 24, 29),
  (1, 5, 24, 30),
  (1, 5, 24, 31),
  (1, 5, 24, 32),
  (1, 5, 24, 33),
  (1, 5, 24, 34)
]

def keysAtPart77 : Array (Key) := #[
  (1, 5, 24, 35),
  (1, 5, 25, 27),
  (1, 5, 25, 28),
  (1, 5, 25, 29),
  (1, 5, 25, 30),
  (1, 5, 25, 31),
  (1, 5, 25, 32),
  (1, 5, 25, 33),
  (1, 5, 25, 34),
  (1, 5, 25, 35),
  (1, 5, 27, 37),
  (1, 5, 28, 37),
  (1, 5, 29, 37),
  (1, 5, 30, 37),
  (1, 5, 31, 37),
  (1, 5, 32, 37),
  (1, 5, 33, 37),
  (1, 5, 34, 37),
  (1, 5, 35, 37),
  (1, 6, 0, 1)
]

def keysAtPart78 : Array (Key) := #[
  (1, 6, 0, 15),
  (1, 6, 1, 3),
  (1, 6, 1, 5),
  (1, 6, 1, 14),
  (1, 6, 1, 16),
  (1, 6, 1, 17),
  (1, 6, 1, 18),
  (1, 6, 1, 19),
  (1, 6, 1, 20),
  (1, 6, 1, 21),
  (1, 6, 1, 22),
  (1, 6, 1, 23),
  (1, 6, 1, 24),
  (1, 6, 1, 25),
  (1, 6, 1, 26),
  (1, 6, 1, 36),
  (1, 6, 1, 37),
  (1, 6, 3, 14),
  (1, 6, 3, 15),
  (1, 6, 4, 14)
]

def keysAtPart79 : Array (Key) := #[
  (1, 6, 5, 14),
  (1, 6, 5, 15),
  (1, 6, 8, 12),
  (1, 6, 8, 13),
  (1, 6, 8, 14),
  (1, 6, 8, 37),
  (1, 6, 9, 12),
  (1, 6, 9, 13),
  (1, 6, 9, 14),
  (1, 6, 9, 37),
  (1, 6, 10, 12),
  (1, 6, 10, 13),
  (1, 6, 10, 14),
  (1, 6, 10, 26),
  (1, 6, 10, 27),
  (1, 6, 10, 28),
  (1, 6, 10, 29),
  (1, 6, 10, 30),
  (1, 6, 10, 31),
  (1, 6, 10, 32)
]

def keysAtPart80 : Array (Key) := #[
  (1, 6, 10, 33),
  (1, 6, 10, 34),
  (1, 6, 10, 35),
  (1, 6, 10, 37),
  (1, 6, 11, 14),
  (1, 6, 11, 26),
  (1, 6, 11, 27),
  (1, 6, 11, 28),
  (1, 6, 11, 29),
  (1, 6, 11, 30),
  (1, 6, 11, 31),
  (1, 6, 11, 32),
  (1, 6, 11, 33),
  (1, 6, 11, 34),
  (1, 6, 11, 35),
  (1, 6, 12, 14),
  (1, 6, 12, 25),
  (1, 6, 12, 26),
  (1, 6, 12, 27),
  (1, 6, 12, 28)
]

def keysAtPart81 : Array (Key) := #[
  (1, 6, 12, 29),
  (1, 6, 12, 30),
  (1, 6, 12, 31),
  (1, 6, 12, 32),
  (1, 6, 12, 33),
  (1, 6, 12, 34),
  (1, 6, 12, 35),
  (1, 6, 13, 14),
  (1, 6, 13, 25),
  (1, 6, 13, 26),
  (1, 6, 13, 27),
  (1, 6, 13, 28),
  (1, 6, 13, 29),
  (1, 6, 13, 30),
  (1, 6, 13, 31),
  (1, 6, 13, 32),
  (1, 6, 13, 33),
  (1, 6, 13, 34),
  (1, 6, 13, 35),
  (1, 6, 14, 15)
]

def keysAtPart82 : Array (Key) := #[
  (1, 6, 14, 16),
  (1, 6, 14, 17),
  (1, 6, 14, 18),
  (1, 6, 14, 19),
  (1, 6, 14, 20),
  (1, 6, 14, 21),
  (1, 6, 14, 22),
  (1, 6, 14, 23),
  (1, 6, 14, 24),
  (1, 6, 14, 25),
  (1, 6, 14, 26),
  (1, 6, 14, 27),
  (1, 6, 14, 28),
  (1, 6, 14, 29),
  (1, 6, 14, 30),
  (1, 6, 14, 31),
  (1, 6, 14, 32),
  (1, 6, 14, 33),
  (1, 6, 14, 34),
  (1, 6, 14, 35)
]

def keysAtPart83 : Array (Key) := #[
  (1, 6, 14, 36),
  (1, 6, 14, 37),
  (1, 6, 15, 16),
  (1, 6, 15, 17),
  (1, 6, 15, 18),
  (1, 6, 15, 19),
  (1, 6, 15, 20),
  (1, 6, 15, 21),
  (1, 6, 15, 22),
  (1, 6, 15, 23),
  (1, 6, 15, 24),
  (1, 6, 15, 25),
  (1, 6, 15, 26),
  (1, 6, 15, 28),
  (1, 6, 15, 36),
  (1, 6, 15, 37),
  (1, 6, 16, 26),
  (1, 6, 16, 27),
  (1, 6, 16, 28),
  (1, 6, 16, 31)
]

def keysAtPart84 : Array (Key) := #[
  (1, 6, 16, 32),
  (1, 6, 16, 33),
  (1, 6, 16, 34),
  (1, 6, 16, 35),
  (1, 6, 17, 26),
  (1, 6, 17, 27),
  (1, 6, 17, 28),
  (1, 6, 17, 31),
  (1, 6, 17, 32),
  (1, 6, 17, 33),
  (1, 6, 17, 34),
  (1, 6, 17, 35),
  (1, 6, 18, 26),
  (1, 6, 18, 27),
  (1, 6, 18, 28),
  (1, 6, 18, 31),
  (1, 6, 18, 32),
  (1, 6, 18, 33),
  (1, 6, 18, 34),
  (1, 6, 18, 35)
]

def keysAtPart85 : Array (Key) := #[
  (1, 6, 19, 26),
  (1, 6, 19, 27),
  (1, 6, 19, 28),
  (1, 6, 19, 31),
  (1, 6, 19, 32),
  (1, 6, 19, 33),
  (1, 6, 19, 34),
  (1, 6, 19, 35),
  (1, 6, 20, 26),
  (1, 6, 20, 27),
  (1, 6, 20, 28),
  (1, 6, 20, 31),
  (1, 6, 20, 32),
  (1, 6, 20, 33),
  (1, 6, 20, 34),
  (1, 6, 20, 35),
  (1, 6, 21, 26),
  (1, 6, 21, 27),
  (1, 6, 21, 28),
  (1, 6, 21, 31)
]

def keysAtPart86 : Array (Key) := #[
  (1, 6, 21, 32),
  (1, 6, 21, 33),
  (1, 6, 21, 34),
  (1, 6, 21, 35),
  (1, 6, 22, 26),
  (1, 6, 22, 27),
  (1, 6, 22, 28),
  (1, 6, 22, 31),
  (1, 6, 22, 32),
  (1, 6, 22, 33),
  (1, 6, 22, 34),
  (1, 6, 22, 35),
  (1, 6, 23, 26),
  (1, 6, 23, 27),
  (1, 6, 23, 28),
  (1, 6, 23, 31),
  (1, 6, 23, 32),
  (1, 6, 23, 33),
  (1, 6, 23, 34),
  (1, 6, 23, 35)
]

def keysAtPart87 : Array (Key) := #[
  (1, 6, 24, 26),
  (1, 6, 24, 27),
  (1, 6, 24, 28),
  (1, 6, 24, 31),
  (1, 6, 24, 32),
  (1, 6, 24, 33),
  (1, 6, 24, 34),
  (1, 6, 24, 35),
  (1, 6, 25, 26),
  (1, 6, 25, 27),
  (1, 6, 25, 28),
  (1, 6, 25, 29),
  (1, 6, 25, 30),
  (1, 6, 25, 31),
  (1, 6, 25, 32),
  (1, 6, 25, 33),
  (1, 6, 25, 34),
  (1, 6, 25, 35),
  (1, 6, 25, 37),
  (1, 6, 26, 37)
]

def keysAtPart88 : Array (Key) := #[
  (1, 6, 27, 29),
  (1, 6, 27, 37),
  (1, 6, 28, 37),
  (1, 6, 29, 37),
  (1, 6, 30, 37),
  (1, 6, 31, 37),
  (1, 6, 32, 37),
  (1, 6, 33, 37),
  (1, 6, 34, 37),
  (1, 6, 35, 37),
  (1, 7, 3, 14),
  (1, 7, 3, 15),
  (1, 7, 4, 14),
  (1, 7, 4, 15),
  (1, 7, 5, 14),
  (1, 7, 6, 8),
  (1, 7, 6, 14),
  (1, 7, 6, 15),
  (1, 7, 8, 9),
  (1, 7, 8, 10)
]

def keysAtPart89 : Array (Key) := #[
  (1, 7, 8, 11),
  (1, 7, 8, 12),
  (1, 7, 8, 13),
  (1, 7, 8, 14),
  (1, 7, 8, 15),
  (1, 7, 8, 16),
  (1, 7, 8, 17),
  (1, 7, 8, 18),
  (1, 7, 8, 19),
  (1, 7, 8, 20),
  (1, 7, 8, 21),
  (1, 7, 8, 22),
  (1, 7, 8, 23),
  (1, 7, 8, 24),
  (1, 7, 8, 25),
  (1, 7, 8, 26),
  (1, 7, 8, 27),
  (1, 7, 8, 28),
  (1, 7, 8, 29),
  (1, 7, 8, 30)
]

def keysAtPart90 : Array (Key) := #[
  (1, 7, 8, 31),
  (1, 7, 8, 32),
  (1, 7, 8, 33),
  (1, 7, 8, 34),
  (1, 7, 8, 35),
  (1, 7, 8, 37),
  (1, 7, 9, 11),
  (1, 7, 9, 12),
  (1, 7, 9, 13),
  (1, 7, 9, 14),
  (1, 7, 9, 15),
  (1, 7, 9, 16),
  (1, 7, 9, 17),
  (1, 7, 9, 18),
  (1, 7, 9, 19),
  (1, 7, 9, 20),
  (1, 7, 9, 21),
  (1, 7, 9, 22),
  (1, 7, 9, 23),
  (1, 7, 9, 24)
]

def keysAtPart91 : Array (Key) := #[
  (1, 7, 9, 25),
  (1, 7, 9, 37),
  (1, 7, 10, 14),
  (1, 7, 10, 15),
  (1, 7, 10, 16),
  (1, 7, 10, 17),
  (1, 7, 10, 18),
  (1, 7, 10, 19),
  (1, 7, 10, 20),
  (1, 7, 10, 21),
  (1, 7, 10, 22),
  (1, 7, 10, 23),
  (1, 7, 10, 25),
  (1, 7, 10, 26),
  (1, 7, 10, 27),
  (1, 7, 10, 28),
  (1, 7, 10, 29),
  (1, 7, 10, 30),
  (1, 7, 10, 31),
  (1, 7, 10, 32)
]

def keysAtPart92 : Array (Key) := #[
  (1, 7, 10, 33),
  (1, 7, 10, 34),
  (1, 7, 10, 35),
  (1, 7, 10, 37),
  (1, 7, 11, 14),
  (1, 7, 11, 15),
  (1, 7, 11, 16),
  (1, 7, 12, 14),
  (1, 7, 12, 15),
  (1, 7, 12, 16),
  (1, 7, 13, 14),
  (1, 7, 13, 15),
  (1, 7, 13, 16),
  (1, 7, 14, 16),
  (1, 7, 14, 17),
  (1, 7, 14, 18),
  (1, 7, 14, 19),
  (1, 7, 14, 20),
  (1, 7, 14, 21),
  (1, 7, 14, 22)
]

def keysAtPart93 : Array (Key) := #[
  (1, 7, 14, 23),
  (1, 7, 14, 24),
  (1, 7, 14, 25),
  (1, 7, 14, 26),
  (1, 7, 14, 27),
  (1, 7, 14, 28),
  (1, 7, 14, 29),
  (1, 7, 14, 30),
  (1, 7, 14, 31),
  (1, 7, 14, 32),
  (1, 7, 14, 33),
  (1, 7, 14, 34),
  (1, 7, 14, 35),
  (1, 7, 14, 37),
  (1, 7, 15, 17),
  (1, 7, 15, 18),
  (1, 7, 15, 19),
  (1, 7, 15, 20),
  (1, 7, 15, 21),
  (1, 7, 15, 22)
]

def keysAtPart94 : Array (Key) := #[
  (1, 7, 15, 23),
  (1, 7, 15, 24),
  (1, 7, 15, 25),
  (1, 7, 15, 26),
  (1, 7, 15, 27),
  (1, 7, 15, 28),
  (1, 7, 15, 29),
  (1, 7, 15, 30),
  (1, 7, 15, 31),
  (1, 7, 15, 32),
  (1, 7, 15, 33),
  (1, 7, 15, 34),
  (1, 7, 15, 35),
  (1, 7, 15, 37),
  (1, 7, 16, 25),
  (1, 7, 16, 26),
  (1, 7, 16, 27),
  (1, 7, 16, 28),
  (1, 7, 16, 29),
  (1, 7, 16, 30)
]

def keysAtPart95 : Array (Key) := #[
  (1, 7, 16, 31),
  (1, 7, 16, 32),
  (1, 7, 16, 33),
  (1, 7, 16, 34),
  (1, 7, 16, 35),
  (1, 7, 17, 25),
  (1, 7, 17, 26),
  (1, 7, 17, 27),
  (1, 7, 17, 28),
  (1, 7, 17, 29),
  (1, 7, 17, 30),
  (1, 7, 17, 31),
  (1, 7, 17, 32),
  (1, 7, 17, 33),
  (1, 7, 17, 34),
  (1, 7, 17, 35),
  (1, 7, 18, 25),
  (1, 7, 18, 26),
  (1, 7, 18, 27),
  (1, 7, 18, 28)
]

def keysAtPart96 : Array (Key) := #[
  (1, 7, 18, 29),
  (1, 7, 18, 30),
  (1, 7, 18, 31),
  (1, 7, 18, 32),
  (1, 7, 18, 33),
  (1, 7, 18, 34),
  (1, 7, 18, 35),
  (1, 7, 19, 25),
  (1, 7, 19, 26),
  (1, 7, 19, 27),
  (1, 7, 19, 28),
  (1, 7, 19, 29),
  (1, 7, 19, 30),
  (1, 7, 19, 31),
  (1, 7, 19, 32),
  (1, 7, 19, 33),
  (1, 7, 19, 34),
  (1, 7, 19, 35),
  (1, 7, 20, 25),
  (1, 7, 20, 26)
]

def keysAtPart97 : Array (Key) := #[
  (1, 7, 20, 27),
  (1, 7, 20, 28),
  (1, 7, 20, 29),
  (1, 7, 20, 30),
  (1, 7, 20, 31),
  (1, 7, 20, 32),
  (1, 7, 20, 33),
  (1, 7, 20, 34),
  (1, 7, 20, 35),
  (1, 7, 21, 25),
  (1, 7, 21, 26),
  (1, 7, 21, 27),
  (1, 7, 21, 28),
  (1, 7, 21, 29),
  (1, 7, 21, 30),
  (1, 7, 21, 31),
  (1, 7, 21, 32),
  (1, 7, 21, 33),
  (1, 7, 21, 34),
  (1, 7, 21, 35)
]

def keysAtPart98 : Array (Key) := #[
  (1, 7, 22, 25),
  (1, 7, 22, 26),
  (1, 7, 22, 27),
  (1, 7, 22, 28),
  (1, 7, 22, 29),
  (1, 7, 22, 30),
  (1, 7, 22, 31),
  (1, 7, 22, 32),
  (1, 7, 22, 33),
  (1, 7, 22, 34),
  (1, 7, 22, 35),
  (1, 7, 23, 25),
  (1, 7, 23, 26),
  (1, 7, 23, 27),
  (1, 7, 23, 28),
  (1, 7, 23, 29),
  (1, 7, 23, 30),
  (1, 7, 23, 31),
  (1, 7, 23, 32),
  (1, 7, 23, 33)
]

def keysAtPart99 : Array (Key) := #[
  (1, 7, 23, 34),
  (1, 7, 23, 35),
  (1, 7, 25, 37),
  (1, 7, 26, 37),
  (1, 7, 27, 37),
  (1, 7, 28, 37),
  (1, 7, 29, 37),
  (1, 7, 30, 37),
  (1, 7, 31, 37),
  (1, 7, 32, 37),
  (1, 7, 33, 37),
  (1, 7, 34, 37),
  (1, 7, 35, 37),
  (1, 13, 3, 4),
  (1, 13, 3, 5),
  (1, 13, 3, 6),
  (1, 13, 3, 7),
  (1, 13, 3, 14),
  (1, 13, 3, 15),
  (1, 13, 3, 16)
]

def keysAtPart100 : Array (Key) := #[
  (1, 13, 3, 17),
  (1, 13, 3, 18),
  (1, 13, 3, 19),
  (1, 13, 3, 20),
  (1, 13, 3, 21),
  (1, 13, 3, 22),
  (1, 13, 3, 23),
  (1, 13, 3, 24),
  (1, 13, 3, 26),
  (1, 13, 3, 27),
  (1, 13, 3, 28),
  (1, 13, 3, 29),
  (1, 13, 3, 30),
  (1, 13, 3, 31),
  (1, 13, 3, 32),
  (1, 13, 3, 33),
  (1, 13, 3, 34),
  (1, 13, 3, 35),
  (1, 13, 3, 36),
  (1, 13, 3, 37)
]

def keysAtPart101 : Array (Key) := #[
  (1, 13, 4, 5),
  (1, 13, 4, 6),
  (1, 13, 4, 7),
  (1, 13, 4, 14),
  (1, 13, 4, 15),
  (1, 13, 4, 16),
  (1, 13, 4, 17),
  (1, 13, 4, 18),
  (1, 13, 4, 19),
  (1, 13, 4, 20),
  (1, 13, 4, 21),
  (1, 13, 4, 22),
  (1, 13, 4, 23),
  (1, 13, 4, 24),
  (1, 13, 4, 25),
  (1, 13, 4, 26),
  (1, 13, 4, 27),
  (1, 13, 4, 28),
  (1, 13, 4, 29),
  (1, 13, 4, 30)
]

def keysAtPart102 : Array (Key) := #[
  (1, 13, 4, 31),
  (1, 13, 4, 32),
  (1, 13, 4, 33),
  (1, 13, 4, 34),
  (1, 13, 4, 35),
  (1, 13, 4, 36),
  (1, 13, 4, 37),
  (1, 13, 5, 14),
  (1, 13, 5, 16),
  (1, 13, 5, 17),
  (1, 13, 5, 18),
  (1, 13, 5, 19),
  (1, 13, 5, 20),
  (1, 13, 5, 21),
  (1, 13, 5, 22),
  (1, 13, 5, 23),
  (1, 13, 5, 24),
  (1, 13, 5, 26),
  (1, 13, 5, 36),
  (1, 13, 5, 37)
]

def keysAtPart103 : Array (Key) := #[
  (1, 13, 6, 14),
  (1, 13, 6, 16),
  (1, 13, 6, 17),
  (1, 13, 6, 18),
  (1, 13, 6, 19),
  (1, 13, 6, 20),
  (1, 13, 6, 21),
  (1, 13, 6, 22),
  (1, 13, 6, 23),
  (1, 13, 6, 24),
  (1, 13, 6, 36),
  (1, 13, 6, 37),
  (1, 13, 7, 16),
  (1, 13, 7, 17),
  (1, 13, 7, 18),
  (1, 13, 7, 19),
  (1, 13, 7, 20),
  (1, 13, 7, 21),
  (1, 13, 7, 22),
  (1, 13, 7, 23)
]

def keysAtPart104 : Array (Key) := #[
  (1, 13, 7, 24),
  (1, 13, 7, 36),
  (1, 13, 7, 37),
  (1, 13, 14, 17),
  (1, 13, 14, 18),
  (1, 13, 14, 19),
  (1, 13, 14, 20),
  (1, 13, 14, 21),
  (1, 13, 14, 22),
  (1, 13, 14, 23),
  (1, 13, 14, 24),
  (1, 13, 16, 26),
  (1, 13, 16, 27),
  (1, 13, 16, 28),
  (1, 13, 16, 29),
  (1, 13, 16, 30),
  (1, 13, 16, 31),
  (1, 13, 16, 32),
  (1, 13, 16, 33),
  (1, 13, 16, 34)
]

def keysAtPart105 : Array (Key) := #[
  (1, 13, 17, 26),
  (1, 13, 17, 27),
  (1, 13, 17, 28),
  (1, 13, 17, 29),
  (1, 13, 17, 30),
  (1, 13, 17, 31),
  (1, 13, 17, 32),
  (1, 13, 17, 33),
  (1, 13, 17, 34),
  (1, 13, 18, 26),
  (1, 13, 18, 27),
  (1, 13, 18, 28),
  (1, 13, 18, 29),
  (1, 13, 18, 30),
  (1, 13, 18, 31),
  (1, 13, 18, 32),
  (1, 13, 18, 33),
  (1, 13, 18, 34),
  (1, 13, 19, 26),
  (1, 13, 19, 27)
]

def keysAtPart106 : Array (Key) := #[
  (1, 13, 19, 28),
  (1, 13, 19, 29),
  (1, 13, 19, 30),
  (1, 13, 19, 31),
  (1, 13, 19, 32),
  (1, 13, 19, 33),
  (1, 13, 19, 34),
  (1, 13, 20, 26),
  (1, 13, 20, 27),
  (1, 13, 20, 28),
  (1, 13, 20, 29),
  (1, 13, 20, 30),
  (1, 13, 20, 31),
  (1, 13, 20, 32),
  (1, 13, 20, 33),
  (1, 13, 20, 34),
  (1, 13, 21, 26),
  (1, 13, 21, 27),
  (1, 13, 21, 28),
  (1, 13, 21, 29)
]

def keysAtPart107 : Array (Key) := #[
  (1, 13, 21, 30),
  (1, 13, 21, 31),
  (1, 13, 21, 32),
  (1, 13, 21, 33),
  (1, 13, 21, 34),
  (1, 13, 22, 26),
  (1, 13, 22, 27),
  (1, 13, 22, 28),
  (1, 13, 22, 29),
  (1, 13, 22, 30),
  (1, 13, 22, 31),
  (1, 13, 22, 32),
  (1, 13, 22, 33),
  (1, 13, 22, 34),
  (1, 13, 23, 26),
  (1, 13, 23, 27),
  (1, 13, 23, 28),
  (1, 13, 23, 29),
  (1, 13, 23, 30),
  (1, 13, 23, 31)
]

def keysAtPart108 : Array (Key) := #[
  (1, 13, 23, 32),
  (1, 13, 23, 33),
  (1, 13, 23, 34),
  (1, 13, 24, 26),
  (1, 13, 24, 27),
  (1, 13, 24, 28),
  (1, 13, 24, 29),
  (1, 13, 24, 30),
  (1, 13, 24, 31),
  (1, 13, 24, 32),
  (1, 13, 24, 33),
  (1, 13, 24, 34),
  (1, 13, 26, 36),
  (1, 13, 26, 37),
  (1, 13, 27, 36),
  (1, 13, 27, 37),
  (1, 13, 28, 36),
  (1, 13, 28, 37),
  (1, 13, 29, 36),
  (1, 13, 29, 37)
]

def keysAtPart109 : Array (Key) := #[
  (1, 13, 30, 36),
  (1, 13, 30, 37),
  (1, 13, 31, 36),
  (1, 13, 31, 37),
  (1, 13, 32, 36),
  (1, 13, 32, 37),
  (1, 13, 33, 36),
  (1, 13, 33, 37),
  (1, 13, 34, 36),
  (1, 13, 34, 37),
  (2, 137505982454, 0, 0),
  (2, 206191933465, 0, 0),
  (2, 137506061510, 0, 0),
  (2, 206191933561, 0, 0),
  (2, 206191933689, 0, 0),
  (2, 206191934457, 0, 0),
  (2, 206191935225, 0, 0),
  (2, 206191982841, 0, 0),
  (2, 137506031366, 0, 0),
  (2, 137506045946, 0, 0)
]

def keysAtPart110 : Array (Key) := #[
  (2, 206191919229, 0, 0),
  (2, 67108094, 0, 0),
  (2, 137455729918, 0, 0),
  (2, 137506046206, 0, 0),
  (2, 66993978, 0, 0),
  (2, 206191933441, 0, 0),
  (2, 240585277186, 0, 0),
  (2, 206191919133, 0, 0),
  (2, 206191919221, 0, 0),
  (2, 206191919181, 0, 0),
  (2, 206292631757, 0, 0),
  (2, 137505981942, 0, 0),
  (2, 137505980918, 0, 0),
  (2, 137506061574, 0, 0),
  (2, 137505946886, 0, 0),
  (2, 206292599021, 0, 0),
  (2, 137506047974, 0, 0),
  (2, 137505981686, 0, 0),
  (2, 206292631597, 0, 0),
  (2, 137506047942, 0, 0)
]

def keysAtPart111 : Array (Key) := #[
  (2, 137506046406, 0, 0),
  (2, 137506031590, 0, 0),
  (2, 206292586361, 0, 0),
  (2, 208070968185, 0, 0),
  (2, 137506061446, 0, 0),
  (2, 206191982713, 0, 0),
  (2, 206292645977, 0, 0),
  (2, 137505933094, 0, 0),
  (2, 137455716102, 0, 0),
  (2, 137506044998, 0, 0),
  (2, 137505946694, 0, 0),
  (2, 206292596761, 0, 0),
  (2, 206292598957, 0, 0),
  (2, 206292598893, 0, 0),
  (2, 206191936377, 0, 0),
  (2, 137506045062, 0, 0),
  (2, 206191936361, 0, 0),
  (2, 33506169, 0, 0),
  (2, 240585246694, 0, 0),
  (2, 137506031598, 0, 0)
]

def keysAtPart112 : Array (Key) := #[
  (2, 206191982817, 0, 0),
  (2, 206191936369, 0, 0),
  (2, 206292646121, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 1120 then (if i < 560 then (if i < 280 then (if i < 140 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 100 then (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)) else (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)))) else (if i < 200 then (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))) else (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0))))) else (if i < 420 then (if i < 340 then (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0))) else (if i < 380 then (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0)) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0)))) else (if i < 480 then (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0))) else (if i < 520 then (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else keysAtPart25[i-500]?.getD (3,0,0,0)) else (if i < 540 then keysAtPart26[i-520]?.getD (3,0,0,0) else keysAtPart27[i-540]?.getD (3,0,0,0)))))) else (if i < 840 then (if i < 700 then (if i < 620 then (if i < 580 then keysAtPart28[i-560]?.getD (3,0,0,0) else (if i < 600 then keysAtPart29[i-580]?.getD (3,0,0,0) else keysAtPart30[i-600]?.getD (3,0,0,0))) else (if i < 660 then (if i < 640 then keysAtPart31[i-620]?.getD (3,0,0,0) else keysAtPart32[i-640]?.getD (3,0,0,0)) else (if i < 680 then keysAtPart33[i-660]?.getD (3,0,0,0) else keysAtPart34[i-680]?.getD (3,0,0,0)))) else (if i < 760 then (if i < 720 then keysAtPart35[i-700]?.getD (3,0,0,0) else (if i < 740 then keysAtPart36[i-720]?.getD (3,0,0,0) else keysAtPart37[i-740]?.getD (3,0,0,0))) else (if i < 800 then (if i < 780 then keysAtPart38[i-760]?.getD (3,0,0,0) else keysAtPart39[i-780]?.getD (3,0,0,0)) else (if i < 820 then keysAtPart40[i-800]?.getD (3,0,0,0) else keysAtPart41[i-820]?.getD (3,0,0,0))))) else (if i < 980 then (if i < 900 then (if i < 860 then keysAtPart42[i-840]?.getD (3,0,0,0) else (if i < 880 then keysAtPart43[i-860]?.getD (3,0,0,0) else keysAtPart44[i-880]?.getD (3,0,0,0))) else (if i < 940 then (if i < 920 then keysAtPart45[i-900]?.getD (3,0,0,0) else keysAtPart46[i-920]?.getD (3,0,0,0)) else (if i < 960 then keysAtPart47[i-940]?.getD (3,0,0,0) else keysAtPart48[i-960]?.getD (3,0,0,0)))) else (if i < 1040 then (if i < 1000 then keysAtPart49[i-980]?.getD (3,0,0,0) else (if i < 1020 then keysAtPart50[i-1000]?.getD (3,0,0,0) else keysAtPart51[i-1020]?.getD (3,0,0,0))) else (if i < 1080 then (if i < 1060 then keysAtPart52[i-1040]?.getD (3,0,0,0) else keysAtPart53[i-1060]?.getD (3,0,0,0)) else (if i < 1100 then keysAtPart54[i-1080]?.getD (3,0,0,0) else keysAtPart55[i-1100]?.getD (3,0,0,0))))))) else (if i < 1680 then (if i < 1400 then (if i < 1260 then (if i < 1180 then (if i < 1140 then keysAtPart56[i-1120]?.getD (3,0,0,0) else (if i < 1160 then keysAtPart57[i-1140]?.getD (3,0,0,0) else keysAtPart58[i-1160]?.getD (3,0,0,0))) else (if i < 1220 then (if i < 1200 then keysAtPart59[i-1180]?.getD (3,0,0,0) else keysAtPart60[i-1200]?.getD (3,0,0,0)) else (if i < 1240 then keysAtPart61[i-1220]?.getD (3,0,0,0) else keysAtPart62[i-1240]?.getD (3,0,0,0)))) else (if i < 1320 then (if i < 1280 then keysAtPart63[i-1260]?.getD (3,0,0,0) else (if i < 1300 then keysAtPart64[i-1280]?.getD (3,0,0,0) else keysAtPart65[i-1300]?.getD (3,0,0,0))) else (if i < 1360 then (if i < 1340 then keysAtPart66[i-1320]?.getD (3,0,0,0) else keysAtPart67[i-1340]?.getD (3,0,0,0)) else (if i < 1380 then keysAtPart68[i-1360]?.getD (3,0,0,0) else keysAtPart69[i-1380]?.getD (3,0,0,0))))) else (if i < 1540 then (if i < 1460 then (if i < 1420 then keysAtPart70[i-1400]?.getD (3,0,0,0) else (if i < 1440 then keysAtPart71[i-1420]?.getD (3,0,0,0) else keysAtPart72[i-1440]?.getD (3,0,0,0))) else (if i < 1500 then (if i < 1480 then keysAtPart73[i-1460]?.getD (3,0,0,0) else keysAtPart74[i-1480]?.getD (3,0,0,0)) else (if i < 1520 then keysAtPart75[i-1500]?.getD (3,0,0,0) else keysAtPart76[i-1520]?.getD (3,0,0,0)))) else (if i < 1600 then (if i < 1560 then keysAtPart77[i-1540]?.getD (3,0,0,0) else (if i < 1580 then keysAtPart78[i-1560]?.getD (3,0,0,0) else keysAtPart79[i-1580]?.getD (3,0,0,0))) else (if i < 1640 then (if i < 1620 then keysAtPart80[i-1600]?.getD (3,0,0,0) else keysAtPart81[i-1620]?.getD (3,0,0,0)) else (if i < 1660 then keysAtPart82[i-1640]?.getD (3,0,0,0) else keysAtPart83[i-1660]?.getD (3,0,0,0)))))) else (if i < 1960 then (if i < 1820 then (if i < 1740 then (if i < 1700 then keysAtPart84[i-1680]?.getD (3,0,0,0) else (if i < 1720 then keysAtPart85[i-1700]?.getD (3,0,0,0) else keysAtPart86[i-1720]?.getD (3,0,0,0))) else (if i < 1780 then (if i < 1760 then keysAtPart87[i-1740]?.getD (3,0,0,0) else keysAtPart88[i-1760]?.getD (3,0,0,0)) else (if i < 1800 then keysAtPart89[i-1780]?.getD (3,0,0,0) else keysAtPart90[i-1800]?.getD (3,0,0,0)))) else (if i < 1880 then (if i < 1840 then keysAtPart91[i-1820]?.getD (3,0,0,0) else (if i < 1860 then keysAtPart92[i-1840]?.getD (3,0,0,0) else keysAtPart93[i-1860]?.getD (3,0,0,0))) else (if i < 1920 then (if i < 1900 then keysAtPart94[i-1880]?.getD (3,0,0,0) else keysAtPart95[i-1900]?.getD (3,0,0,0)) else (if i < 1940 then keysAtPart96[i-1920]?.getD (3,0,0,0) else keysAtPart97[i-1940]?.getD (3,0,0,0))))) else (if i < 2100 then (if i < 2020 then (if i < 1980 then keysAtPart98[i-1960]?.getD (3,0,0,0) else (if i < 2000 then keysAtPart99[i-1980]?.getD (3,0,0,0) else keysAtPart100[i-2000]?.getD (3,0,0,0))) else (if i < 2060 then (if i < 2040 then keysAtPart101[i-2020]?.getD (3,0,0,0) else keysAtPart102[i-2040]?.getD (3,0,0,0)) else (if i < 2080 then keysAtPart103[i-2060]?.getD (3,0,0,0) else keysAtPart104[i-2080]?.getD (3,0,0,0)))) else (if i < 2180 then (if i < 2140 then (if i < 2120 then keysAtPart105[i-2100]?.getD (3,0,0,0) else keysAtPart106[i-2120]?.getD (3,0,0,0)) else (if i < 2160 then keysAtPart107[i-2140]?.getD (3,0,0,0) else keysAtPart108[i-2160]?.getD (3,0,0,0))) else (if i < 2220 then (if i < 2200 then keysAtPart109[i-2180]?.getD (3,0,0,0) else keysAtPart110[i-2200]?.getD (3,0,0,0)) else (if i < 2240 then keysAtPart111[i-2220]?.getD (3,0,0,0) else keysAtPart112[i-2240]?.getD (3,0,0,0))))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(2019, 995), (2046, 997), (2059, 999), (2071, 1001), (2082, 1003), (2173, 1041), (2175, 1043), (2177, 1045), (2179, 1047), (2181, 1049), (2183, 1051), (2185, 1053), (2187, 1055), (2189, 1057), (2206, 0)],
  [(1805, 549), (1821, 551), (1843, 553), (1873, 561), (1893, 563), (1982, 583), (1983, 585), (1984, 587), (1985, 589), (1986, 591), (1987, 593), (1988, 595), (1989, 597), (1990, 599), (1991, 601), (1992, 603), (2194, 0)],
  [(1576, 459), (1585, 473), (1589, 475), (1603, 477), (1661, 485), (1675, 487), (1758, 507), (1759, 509), (1761, 511), (1762, 513), (1763, 515), (1764, 517), (1765, 519), (1766, 521), (1767, 523), (1768, 525), (1769, 527), (2193, 0)],
  [(1025, 307), (1060, 317), (1078, 319), (1092, 321), (1106, 323), (1120, 325), (1135, 333), (1148, 335), (1249, 355), (1250, 357), (1251, 359), (1252, 361), (1253, 363), (1254, 365), (1255, 367), (1256, 369), (1257, 371), (1258, 373), (1259, 375), (2191, 0)],
  [(2244, 607), (412, 159), (440, 161), (468, 163), (488, 165), (513, 167), (557, 175), (571, 177), (585, 179), (696, 205), (698, 207), (700, 209), (702, 211), (704, 213), (706, 215), (708, 217), (710, 219), (712, 221), (713, 223), (714, 225), (2198, 0)],
  [(2, 5), (32, 9), (62, 11), (88, 13), (112, 15), (136, 29), (138, 33), (139, 35), (140, 37), (141, 39), (142, 41), (143, 43), (144, 45), (145, 47), (2202, 0)],
  [(4, 5), (34, 9), (64, 11), (90, 13), (114, 15), (158, 29), (160, 33), (161, 35), (162, 37), (163, 39), (164, 41), (165, 43), (166, 45), (167, 47), (168, 49), (169, 51), (2203, 0)],
  [(5, 5), (35, 9), (65, 11), (91, 13), (115, 15), (181, 29), (183, 33), (184, 35), (185, 37), (186, 39), (187, 41), (188, 43), (189, 45), (190, 47), (191, 49), (192, 51), (2203, 0)],
  [(6, 5), (36, 9), (66, 11), (92, 13), (116, 15), (204, 29), (206, 33), (207, 35), (208, 37), (209, 39), (210, 41), (211, 43), (212, 45), (213, 47), (214, 49), (215, 51), (2203, 0)],
  [(2243, 1063), (39, 9), (69, 11), (137, 17), (148, 19), (159, 21), (182, 23), (205, 25), (228, 27), (271, 35), (272, 37), (273, 39), (274, 41), (275, 43), (276, 45), (277, 47), (278, 49), (279, 51), (2204, 0)],
  [(19, 5), (51, 9), (79, 11), (103, 13), (127, 15), (171, 21), (194, 23), (217, 25), (240, 27), (261, 29), (283, 33), (294, 35), (305, 37), (316, 39), (327, 41), (338, 43), (349, 45), (360, 47), (2202, 0)],
  [(20, 5), (52, 9), (80, 11), (104, 13), (128, 15), (172, 21), (195, 23), (218, 25), (241, 27), (262, 29), (284, 33), (295, 35), (306, 37), (317, 39), (328, 41), (339, 43), (350, 45), (361, 47), (2202, 0)],
  [(21, 5), (53, 9), (81, 11), (105, 13), (129, 15), (173, 21), (196, 23), (219, 25), (242, 27), (263, 29), (285, 33), (296, 35), (307, 37), (318, 39), (329, 41), (340, 43), (351, 45), (362, 47), (2202, 0)],
  [(22, 5), (54, 9), (82, 11), (106, 13), (130, 15), (174, 21), (197, 23), (220, 25), (243, 27), (264, 29), (286, 33), (297, 35), (308, 37), (319, 39), (330, 41), (341, 43), (352, 45), (363, 47), (2202, 0)],
  [(23, 5), (55, 9), (83, 11), (107, 13), (131, 15), (175, 21), (198, 23), (221, 25), (244, 27), (265, 29), (287, 33), (298, 35), (309, 37), (320, 39), (331, 41), (342, 43), (353, 45), (364, 47), (2202, 0)],
  [(24, 5), (56, 9), (84, 11), (108, 13), (132, 15), (176, 21), (199, 23), (222, 25), (245, 27), (266, 29), (288, 33), (299, 35), (310, 37), (321, 39), (332, 41), (343, 43), (354, 45), (365, 47), (2202, 0)],
  [(25, 5), (57, 9), (85, 11), (109, 13), (133, 15), (177, 21), (200, 23), (223, 25), (246, 27), (267, 29), (289, 33), (300, 35), (311, 37), (322, 39), (333, 41), (344, 43), (355, 45), (366, 47), (2202, 0)],
  [(26, 5), (58, 9), (86, 11), (110, 13), (134, 15), (178, 21), (201, 23), (224, 25), (247, 27), (268, 29), (290, 33), (301, 35), (312, 37), (323, 39), (334, 41), (345, 43), (356, 45), (367, 47), (2202, 0)],
  [(27, 5), (59, 9), (87, 11), (111, 13), (135, 15), (179, 21), (202, 23), (225, 25), (248, 27), (269, 29), (291, 33), (302, 35), (313, 37), (324, 39), (335, 41), (346, 43), (357, 45), (368, 47), (381, 75), (2202, 0)],
  [(146, 75), (2248, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(2243, 1063), (1998, 1019), (2009, 1043), (2010, 1045), (2011, 1047), (2012, 1049), (2013, 1051), (2014, 1053), (2015, 1055), (2016, 1057), (2017, 1059), (2262, 17), (2204, 18), (3, 5), (89, 13), (113, 15), (147, 29), (149, 33), (2201, 0)],
  [(2243, 1063), (2200, 994), (2263, 48), (16, 5), (101, 13), (125, 15), (258, 29), (280, 33), (371, 75), (2202, 0)],
  [(2264, 50), (17, 5), (102, 13), (126, 15), (259, 29), (281, 33), (372, 75), (2202, 0)],
  [(2243, 1063), (61, 15), (62, 17), (63, 19), (68, 29), (77, 51), (78, 53), (79, 55), (80, 57), (81, 59), (82, 61), (83, 63), (84, 65), (85, 67), (86, 69), (2208, 0)],
  [(9, 5), (41, 9), (70, 11), (94, 13), (118, 15), (139, 17), (150, 19), (251, 29), (292, 51), (293, 53), (294, 55), (295, 57), (296, 59), (297, 61), (298, 63), (299, 65), (300, 67), (301, 69), (2205, 0)],
  [(10, 5), (42, 9), (71, 11), (95, 13), (119, 15), (140, 17), (151, 19), (252, 29), (303, 51), (304, 53), (305, 55), (306, 57), (307, 59), (308, 61), (309, 63), (310, 65), (311, 67), (312, 69), (2205, 0)],
  [(11, 5), (43, 9), (72, 11), (96, 13), (120, 15), (141, 17), (152, 19), (253, 29), (314, 51), (315, 53), (316, 55), (317, 57), (318, 59), (319, 61), (320, 63), (321, 65), (322, 67), (323, 69), (2205, 0)],
  [(12, 5), (44, 9), (73, 11), (97, 13), (121, 15), (142, 17), (153, 19), (254, 29), (325, 51), (326, 53), (327, 55), (328, 57), (329, 59), (330, 61), (331, 63), (332, 65), (333, 67), (334, 69), (2205, 0)],
  [(13, 5), (45, 9), (74, 11), (98, 13), (122, 15), (143, 17), (154, 19), (255, 29), (336, 51), (337, 53), (338, 55), (339, 57), (340, 59), (341, 61), (342, 63), (343, 65), (344, 67), (345, 69), (2205, 0)],
  [(14, 5), (46, 9), (75, 11), (99, 13), (123, 15), (144, 17), (155, 19), (256, 29), (347, 51), (348, 53), (349, 55), (350, 57), (351, 59), (352, 61), (353, 63), (354, 65), (355, 67), (356, 69), (2205, 0)],
  [(15, 5), (47, 9), (76, 11), (100, 13), (124, 15), (145, 17), (156, 19), (257, 29), (358, 51), (359, 53), (360, 55), (361, 57), (362, 59), (363, 61), (364, 63), (365, 65), (366, 67), (367, 69), (2205, 0)],
  [(2243, 1063), (2262, 17), (2200, 994), (2261, 71), (2266, 11), (2267, 35), (2268, 37), (2269, 39), (2270, 41), (2271, 43), (2272, 45), (2273, 47), (2265, 8), (31, 15), (33, 19), (38, 29), (49, 51), (50, 53), (51, 55), (52, 57), (53, 59), (54, 61), (55, 63), (56, 65), (57, 67), (58, 69), (2208, 0)],
  [(180, 75), (2249, 0)],
  [(391, 183), (392, 185), (393, 187), (394, 189), (395, 191), (396, 193), (397, 195), (398, 197), (399, 199), (400, 201), (1, 5), (63, 19), (77, 51), (78, 53), (87, 71), (2240, 0)],
  [(2243, 1063), (752, 239), (783, 243), (807, 245), (831, 247), (854, 249), (866, 251), (878, 253), (890, 255), (900, 257), (910, 259), (992, 279), (993, 281), (994, 283), (995, 285), (996, 287), (997, 289), (998, 291), (999, 293), (1000, 295), (1001, 297), (1002, 299), (2209, 0)],
  [(2243, 1063), (2246, 379), (1993, 995), (2024, 1019), (1005, 305), (1027, 311), (1033, 317), (2210, 238), (2233, 242), (732, 0)],
  [(716, 233), (733, 239), (753, 241), (768, 243), (789, 263), (790, 265), (791, 267), (792, 269), (793, 271), (794, 273), (795, 275), (796, 277), (2217, 0)],
  [(1993, 995), (2277, 303), (2279, 245), (2278, 246), (717, 233), (734, 239), (754, 241), (769, 243), (813, 263), (814, 265), (815, 267), (816, 269), (817, 271), (818, 273), (819, 275), (820, 277), (2211, 0)],
  [(718, 233), (735, 239), (755, 241), (770, 243), (784, 245), (836, 263), (837, 265), (838, 267), (839, 269), (840, 271), (841, 273), (842, 275), (843, 277), (2212, 0)],
  [(719, 233), (736, 239), (756, 241), (771, 243), (785, 245), (808, 247), (832, 249), (857, 263), (858, 265), (859, 267), (860, 269), (861, 271), (862, 273), (863, 275), (864, 277), (2190, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(720, 233), (737, 239), (757, 241), (772, 243), (786, 245), (809, 247), (833, 249), (869, 263), (870, 265), (871, 267), (872, 269), (873, 271), (874, 273), (875, 275), (876, 277), (2190, 0)],
  [(1993, 995), (2277, 303), (2281, 249), (2282, 251), (2283, 253), (2279, 245), (2280, 254), (721, 233), (738, 239), (758, 241), (773, 243), (810, 247), (881, 263), (882, 265), (883, 267), (884, 269), (885, 271), (886, 273), (887, 275), (888, 277), (2190, 0)],
  [(2243, 1063), (739, 239), (787, 245), (811, 247), (834, 249), (855, 251), (867, 253), (879, 255), (1993, 995), (2024, 1019), (2210, 0)],
  [(2243, 1063), (740, 239), (788, 245), (812, 247), (835, 249), (856, 251), (868, 253), (880, 255), (1993, 995), (2024, 1019), (2210, 0)],
  [(2243, 1063), (1993, 995), (2024, 1019), (2285, 257), (2286, 259), (2284, 278), (741, 239), (797, 245), (821, 247), (844, 249), (865, 251), (877, 253), (889, 255), (2210, 0)],
  [(722, 233), (743, 239), (759, 241), (774, 243), (798, 245), (822, 247), (845, 249), (891, 257), (901, 259), (911, 263), (920, 265), (929, 267), (938, 269), (947, 271), (956, 273), (965, 275), (974, 277), (983, 279), (2190, 0)],
  [(723, 233), (744, 239), (760, 241), (775, 243), (799, 245), (823, 247), (846, 249), (892, 257), (902, 259), (912, 263), (921, 265), (930, 267), (939, 269), (948, 271), (957, 273), (966, 275), (975, 277), (984, 279), (2190, 0)],
  [(724, 233), (745, 239), (761, 241), (776, 243), (800, 245), (824, 247), (847, 249), (893, 257), (903, 259), (913, 263), (922, 265), (931, 267), (940, 269), (949, 271), (958, 273), (967, 275), (976, 277), (985, 279), (2190, 0)],
  [(725, 233), (746, 239), (762, 241), (777, 243), (801, 245), (825, 247), (848, 249), (894, 257), (904, 259), (914, 263), (923, 265), (932, 267), (941, 269), (950, 271), (959, 273), (968, 275), (977, 277), (986, 279), (2190, 0)],
  [(726, 233), (747, 239), (763, 241), (778, 243), (802, 245), (826, 247), (849, 249), (895, 257), (905, 259), (915, 263), (924, 265), (933, 267), (942, 269), (951, 271), (960, 273), (969, 275), (978, 277), (987, 279), (2190, 0)],
  [(727, 233), (748, 239), (764, 241), (779, 243), (803, 245), (827, 247), (850, 249), (896, 257), (906, 259), (916, 263), (925, 265), (934, 267), (943, 269), (952, 271), (961, 273), (970, 275), (979, 277), (988, 279), (2190, 0)],
  [(728, 233), (749, 239), (765, 241), (780, 243), (804, 245), (828, 247), (851, 249), (897, 257), (907, 259), (917, 263), (926, 265), (935, 267), (944, 269), (953, 271), (962, 273), (971, 275), (980, 277), (989, 279), (2190, 0)],
  [(729, 233), (750, 239), (766, 241), (781, 243), (805, 245), (829, 247), (852, 249), (898, 257), (908, 259), (918, 263), (927, 265), (936, 267), (945, 269), (954, 271), (963, 273), (972, 275), (981, 277), (990, 279), (2190, 0)],
  [(1993, 995), (2277, 303), (2288, 283), (2289, 285), (2290, 287), (2291, 289), (2292, 291), (2293, 293), (2294, 295), (2295, 297), (2287, 298), (730, 233), (751, 239), (767, 241), (782, 243), (806, 245), (830, 247), (853, 249), (899, 257), (909, 259), (919, 263), (928, 265), (937, 267), (946, 269), (955, 271), (964, 273), (973, 275), (982, 277), (991, 279), (2190, 0)],
  [(203, 75), (2250, 0)],
  [(226, 75), (2251, 0)],
  [(2275, 21), (2297, 23), (2298, 25), (2296, 997), (2274, 26), (7, 5), (37, 9), (67, 11), (93, 13), (117, 15), (227, 29), (229, 33), (230, 35), (231, 37), (232, 39), (233, 41), (234, 43), (235, 45), (236, 47), (237, 49), (238, 51), (249, 75), (2203, 0)],
  [(2243, 1063), (1995, 995), (2021, 997), (2207, 0)],
  [(2243, 1063), (2296, 997), (2299, 30), (2200, 994), (39, 9), (69, 11), (137, 17), (148, 19), (159, 21), (182, 23), (205, 25), (228, 27), (271, 35), (272, 37), (273, 39), (274, 41), (275, 43), (276, 45), (277, 47), (278, 49), (279, 51), (1998, 1019), (2009, 1043), (2010, 1045), (2011, 1047), (2012, 1049), (2013, 1051), (2014, 1053), (2015, 1055), (2016, 1057), (2017, 1059), (2204, 0)],
  [(2243, 1063), (2300, 1001), (2207, 994), (1998, 1019), (2009, 1043), (2010, 1045), (2011, 1047), (2012, 1049), (2013, 1051), (2014, 1053), (2015, 1055), (2016, 1057), (2017, 1059), (2252, 31), (2275, 21), (2297, 23), (2298, 25), (2274, 26), (7, 5), (37, 9), (67, 11), (93, 13), (117, 15), (227, 29), (229, 33), (230, 35), (231, 37), (232, 39), (233, 41), (234, 43), (235, 45), (236, 47), (237, 49), (238, 51), (249, 75), (2203, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(7, 5), (37, 9), (67, 11), (93, 13), (117, 15), (227, 29), (229, 33), (230, 35), (231, 37), (232, 39), (233, 41), (234, 43), (235, 45), (236, 47), (237, 49), (238, 51), (249, 75), (2203, 0)],
  [(2243, 1063), (88, 17), (89, 19), (90, 21), (91, 23), (92, 25), (93, 27), (94, 35), (95, 37), (96, 39), (97, 41), (98, 43), (99, 45), (100, 47), (101, 49), (102, 51), (2024, 1019), (2036, 1043), (2037, 1045), (2038, 1047), (2039, 1049), (2040, 1051), (2041, 1053), (2042, 1055), (2043, 1057), (2044, 1059), (2204, 0)],
  [(2275, 21), (2297, 23), (2298, 25), (2303, 27), (2262, 17), (2205, 28), (250, 33), (251, 35), (252, 37), (253, 39), (254, 41), (255, 43), (256, 45), (257, 47), (258, 49), (270, 75), (2199, 0)],
  [(2243, 1063), (112, 17), (113, 19), (114, 21), (115, 23), (116, 25), (117, 27), (118, 35), (119, 37), (120, 39), (121, 41), (122, 43), (123, 45), (124, 47), (125, 49), (126, 51), (2024, 1019), (2036, 1043), (2037, 1045), (2038, 1047), (2039, 1049), (2040, 1051), (2041, 1053), (2042, 1055), (2043, 1057), (2044, 1059), (2204, 0)],
  [(18, 5), (170, 21), (193, 23), (216, 25), (239, 27), (260, 29), (282, 33), (293, 35), (304, 37), (315, 39), (326, 41), (337, 43), (348, 45), (359, 47), (369, 49), (2201, 0)],
  [(27, 5), (179, 21), (202, 23), (225, 25), (248, 27), (269, 29), (291, 33), (302, 35), (313, 37), (324, 39), (335, 41), (346, 43), (357, 45), (368, 47), (370, 49), (2201, 0)],
  [(2, 17), (4, 21), (5, 23), (6, 25), (7, 27), (8, 33), (9, 35), (10, 37), (11, 39), (12, 41), (13, 43), (14, 45), (15, 47), (16, 49), (28, 75), (2199, 0)],
  [(373, 75), (2253, 0)],
  [(374, 75), (2254, 0)],
  [(375, 75), (2255, 0)],
  [(376, 75), (2256, 0)],
  [(377, 75), (2257, 0)],
  [(378, 75), (2258, 0)],
  [(379, 75), (2259, 0)],
  [(380, 75), (2260, 0)],
  [(2307, 53), (2308, 71), (2309, 5), (2310, 55), (2311, 57), (2312, 59), (2313, 61), (2314, 63), (2315, 65), (2316, 67), (2317, 69), (2305, 0)],
  [(17, 5), (102, 13), (126, 15), (169, 21), (192, 23), (215, 25), (238, 27), (259, 29), (281, 33), (292, 35), (303, 37), (314, 39), (325, 41), (336, 43), (347, 45), (358, 47), (372, 75), (2202, 0)],
  [(2024, 1019), (2036, 1043), (2037, 1045), (2038, 1047), (2039, 1049), (2040, 1051), (2041, 1053), (2042, 1055), (2043, 1057), (2044, 1059), (2304, 13), (2306, 15), (2252, 31), (2275, 21), (2297, 23), (2298, 25), (2303, 27), (2319, 51), (2318, 18), (3, 5), (147, 29), (149, 33), (150, 35), (151, 37), (152, 39), (153, 41), (154, 43), (155, 45), (156, 47), (157, 49), (2201, 0)],
  [(730, 233), (751, 239), (767, 241), (782, 243), (806, 245), (830, 247), (853, 249), (899, 257), (909, 259), (919, 263), (928, 265), (937, 267), (946, 269), (955, 271), (964, 273), (973, 275), (982, 277), (991, 279), (2190, 0)],
  [(2243, 1063), (1993, 995), (2021, 1001), (2024, 1019), (2277, 303), (2288, 283), (2289, 285), (2290, 287), (2291, 289), (2292, 291), (2293, 293), (2294, 295), (2295, 297), (2321, 299), (2285, 257), (2286, 259), (2282, 251), (2283, 253), (2210, 254), (721, 233), (758, 241), (773, 243), (881, 263), (882, 265), (883, 267), (884, 269), (885, 271), (886, 273), (887, 275), (888, 277), (2190, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(1993, 995), (2021, 1001), (2322, 246), (2277, 303), (717, 233), (754, 241), (769, 243), (811, 257), (812, 259), (813, 263), (814, 265), (815, 267), (816, 269), (817, 271), (818, 273), (819, 275), (820, 277), (2211, 0)],
  [(2243, 1063), (1993, 995), (2021, 1001), (2024, 1019), (2323, 278), (821, 247), (865, 251), (877, 253), (889, 255), (983, 283), (984, 285), (985, 287), (986, 289), (987, 291), (988, 293), (989, 295), (990, 297), (991, 299), (2210, 0)],
  [(2243, 1063), (2246, 379), (2215, 310), (1010, 307), (1028, 321), (1029, 323), (1030, 325), (1032, 335), (2216, 0)],
  [(1260, 385), (1277, 395), (1278, 409), (1280, 413), (1281, 415), (1282, 417), (1283, 419), (1284, 421), (1285, 423), (1286, 425), (1287, 427), (1288, 429), (1289, 431), (2192, 0)],
  [(1262, 385), (1291, 395), (1322, 409), (1324, 413), (1325, 415), (1326, 417), (1327, 419), (1328, 421), (1329, 423), (1330, 425), (1331, 427), (1332, 429), (1333, 431), (2192, 0)],
  [(2243, 1063), (2245, 531), (2246, 379), (2326, 389), (2327, 397), (2300, 1001), (2302, 996), (2301, 319), (1993, 995), (2324, 238), (731, 241), (734, 247), (736, 251), (737, 253), (738, 255), (740, 259), (743, 283), (744, 285), (745, 287), (746, 289), (747, 291), (748, 293), (749, 295), (750, 297), (751, 299), (2325, 316), (1026, 311), (2232, 398), (1263, 385), (1292, 395), (1338, 409), (1340, 413), (1341, 415), (1342, 417), (1343, 419), (1344, 421), (1345, 423), (1346, 425), (1347, 427), (1348, 429), (1349, 431), (2192, 0)],
  [(1264, 385), (1293, 395), (1318, 397), (1354, 409), (1356, 413), (1357, 415), (1358, 417), (1359, 419), (1360, 421), (1361, 423), (1362, 425), (1363, 427), (1364, 429), (1365, 431), (2220, 0)],
  [(1265, 385), (1294, 395), (1319, 397), (1335, 399), (1351, 401), (1376, 409), (1378, 413), (1379, 415), (1380, 417), (1381, 419), (1382, 421), (1383, 423), (1384, 425), (1385, 427), (1386, 429), (1387, 431), (2219, 0)],
  [(1266, 385), (1295, 395), (1320, 397), (1336, 399), (1352, 401), (1398, 409), (1400, 413), (1401, 415), (1402, 417), (1403, 419), (1404, 421), (1405, 423), (1406, 425), (1407, 427), (1408, 429), (1409, 431), (2219, 0)],
  [(2328, 406), (1267, 385), (1296, 395), (1321, 397), (1337, 399), (1420, 409), (1422, 413), (1423, 415), (1424, 417), (1425, 419), (1426, 421), (1427, 423), (1428, 425), (1429, 427), (1430, 429), (1431, 431), (2219, 0)],
  [(2329, 401), (2330, 403), (2331, 405), (2332, 0)],
  [(1268, 385), (1308, 395), (1366, 401), (1388, 403), (1410, 405), (1432, 407), (1442, 409), (1460, 413), (1469, 415), (1478, 417), (1487, 419), (1496, 421), (1505, 423), (1514, 425), (1523, 427), (1532, 429), (1541, 431), (2192, 0)],
  [(1269, 385), (1309, 395), (1367, 401), (1389, 403), (1411, 405), (1433, 407), (1443, 409), (1461, 413), (1470, 415), (1479, 417), (1488, 419), (1497, 421), (1506, 423), (1515, 425), (1524, 427), (1533, 429), (1542, 431), (2192, 0)],
  [(1270, 385), (1310, 395), (1368, 401), (1390, 403), (1412, 405), (1434, 407), (1444, 409), (1462, 413), (1471, 415), (1480, 417), (1489, 419), (1498, 421), (1507, 423), (1516, 425), (1525, 427), (1534, 429), (1543, 431), (2192, 0)],
  [(1271, 385), (1311, 395), (1369, 401), (1391, 403), (1413, 405), (1435, 407), (1445, 409), (1463, 413), (1472, 415), (1481, 417), (1490, 419), (1499, 421), (1508, 423), (1517, 425), (1526, 427), (1535, 429), (1544, 431), (2192, 0)],
  [(1272, 385), (1312, 395), (1370, 401), (1392, 403), (1414, 405), (1436, 407), (1446, 409), (1464, 413), (1473, 415), (1482, 417), (1491, 419), (1500, 421), (1509, 423), (1518, 425), (1527, 427), (1536, 429), (1545, 431), (2192, 0)],
  [(1273, 385), (1313, 395), (1371, 401), (1393, 403), (1415, 405), (1437, 407), (1447, 409), (1465, 413), (1474, 415), (1483, 417), (1492, 419), (1501, 421), (1510, 423), (1519, 425), (1528, 427), (1537, 429), (1546, 431), (2192, 0)],
  [(1274, 385), (1314, 395), (1372, 401), (1394, 403), (1416, 405), (1438, 407), (1448, 409), (1466, 413), (1475, 415), (1484, 417), (1493, 419), (1502, 421), (1511, 423), (1520, 425), (1529, 427), (1538, 429), (1547, 431), (2192, 0)],
  [(1275, 385), (1315, 395), (1373, 401), (1395, 403), (1417, 405), (1439, 407), (1449, 409), (1467, 413), (1476, 415), (1485, 417), (1494, 419), (1503, 421), (1512, 423), (1521, 425), (1530, 427), (1539, 429), (1548, 431), (2192, 0)],
  [(1276, 385), (1316, 395), (1374, 401), (1396, 403), (1418, 405), (1440, 407), (1450, 409), (1468, 413), (1477, 415), (1486, 417), (1495, 419), (1504, 421), (1513, 423), (1522, 425), (1531, 427), (1540, 429), (1549, 431), (2192, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(2243, 1063), (2246, 379), (1290, 389), (1317, 395), (1334, 397), (1350, 399), (1375, 401), (1397, 403), (1419, 405), (1441, 407), (1550, 435), (1551, 437), (1552, 439), (1553, 441), (1554, 443), (1555, 445), (1556, 447), (1557, 449), (1558, 451), (2300, 1001), (2277, 303), (2288, 283), (2289, 285), (2290, 287), (2291, 289), (2292, 291), (2293, 293), (2294, 295), (2295, 297), (2321, 299), (2218, 0)],
  [(1263, 385), (1292, 395), (1338, 409), (1339, 411), (1340, 413), (1341, 415), (1342, 417), (1343, 419), (1344, 421), (1345, 423), (1346, 425), (1347, 427), (1348, 429), (1349, 431), (2192, 0)],
  [(1355, 411), (2329, 0)],
  [(2243, 1063), (2246, 379), (1279, 389), (1297, 395), (1323, 397), (1339, 399), (1355, 401), (1377, 403), (1399, 405), (1421, 407), (2300, 1001), (2302, 996), (2301, 319), (1993, 995), (2024, 1019), (2324, 238), (731, 241), (732, 243), (734, 247), (736, 251), (737, 253), (738, 255), (740, 259), (743, 283), (744, 285), (745, 287), (746, 289), (747, 291), (748, 293), (749, 295), (750, 297), (751, 299), (2325, 316), (1026, 311), (1038, 335), (2218, 0)],
  [(2245, 531), (519, 169), (534, 171), (607, 205), (608, 207), (609, 209), (610, 211), (611, 213), (612, 215), (613, 217), (614, 219), (615, 221), (616, 223), (2235, 0)],
  [(2245, 531), (520, 169), (535, 171), (618, 205), (619, 207), (620, 209), (621, 211), (622, 213), (623, 215), (624, 217), (625, 219), (626, 221), (627, 223), (2235, 0)],
  [(2245, 531), (521, 169), (536, 171), (629, 205), (630, 207), (631, 209), (632, 211), (633, 213), (634, 215), (635, 217), (636, 219), (637, 221), (638, 223), (2235, 0)],
  [(2245, 531), (522, 169), (537, 171), (640, 205), (641, 207), (642, 209), (643, 211), (644, 213), (645, 215), (646, 217), (647, 219), (648, 221), (649, 223), (1563, 459), (1592, 477), (1604, 479), (1615, 481), (1627, 483), (1639, 487), (2235, 0)],
  [(2245, 531), (523, 169), (538, 171), (651, 205), (652, 207), (653, 209), (654, 211), (655, 213), (656, 215), (657, 217), (658, 219), (659, 221), (660, 223), (1563, 459), (1592, 477), (1604, 479), (1615, 481), (1627, 483), (1639, 487), (2235, 0)],
  [(2245, 531), (524, 169), (539, 171), (662, 205), (663, 207), (664, 209), (665, 211), (666, 213), (667, 215), (668, 217), (669, 219), (670, 221), (671, 223), (1563, 459), (1592, 477), (1604, 479), (1615, 481), (1627, 483), (1639, 487), (2235, 0)],
  [(2245, 531), (525, 169), (540, 171), (673, 205), (674, 207), (675, 209), (676, 211), (677, 213), (678, 215), (679, 217), (680, 219), (681, 221), (682, 223), (1563, 459), (1592, 477), (1604, 479), (1615, 481), (1627, 483), (1639, 487), (2235, 0)],
  [(2245, 531), (526, 169), (541, 171), (684, 205), (685, 207), (686, 209), (687, 211), (688, 213), (689, 215), (690, 217), (691, 219), (692, 221), (693, 223), (1563, 459), (1592, 477), (1604, 479), (1615, 481), (1627, 483), (1639, 487), (2235, 0)],
  [(2245, 531), (528, 169), (543, 171), (696, 205), (698, 207), (700, 209), (702, 211), (704, 213), (706, 215), (708, 217), (710, 219), (712, 221), (713, 223), (1563, 459), (1592, 477), (1604, 479), (1615, 481), (1627, 483), (1639, 487), (2235, 0)],
  [(2245, 531), (514, 169), (529, 171), (546, 205), (547, 207), (548, 209), (549, 211), (550, 213), (551, 215), (552, 217), (553, 219), (554, 221), (555, 223), (1563, 459), (1592, 477), (1604, 479), (1615, 481), (1627, 483), (1639, 487), (1640, 489), (1641, 491), (1642, 493), (1643, 495), (1644, 497), (1645, 499), (1646, 501), (1647, 503), (1648, 505), (2235, 0)],
  [(2245, 531), (515, 169), (530, 171), (560, 205), (561, 207), (562, 209), (563, 211), (564, 213), (565, 215), (566, 217), (567, 219), (568, 221), (569, 223), (1563, 459), (1592, 477), (1604, 479), (1615, 481), (1627, 483), (1639, 487), (1640, 489), (1641, 491), (1642, 493), (1643, 495), (1644, 497), (1645, 499), (1646, 501), (1647, 503), (1648, 505), (2235, 0)],
  [(2245, 531), (516, 169), (531, 171), (574, 205), (575, 207), (576, 209), (577, 211), (578, 213), (579, 215), (580, 217), (581, 219), (582, 221), (583, 223), (1563, 459), (1592, 477), (1604, 479), (1615, 481), (1627, 483), (1639, 487), (1640, 489), (1641, 491), (1642, 493), (1643, 495), (1644, 497), (1645, 499), (1646, 501), (1647, 503), (1648, 505), (2235, 0)],
  [(1563, 459), (1584, 473), (1588, 475), (1592, 477), (1604, 479), (1615, 481), (1627, 483), (1639, 487), (1651, 511), (1652, 513), (1653, 515), (1654, 517), (1655, 519), (1656, 521), (1657, 523), (1658, 525), (1659, 527), (2356, 175), (2357, 177), (2358, 179), (2225, 182), (517, 169), (532, 171), (2234, 0)],
  [(2245, 531), (1563, 459), (1592, 477), (1604, 479), (1615, 481), (1627, 483), (1639, 487), (2350, 193), (2351, 195), (2352, 197), (2353, 199), (2354, 201), (2355, 227), (2347, 187), (2348, 189), (2349, 191), (2359, 184), (518, 169), (533, 171), (596, 205), (597, 207), (598, 209), (599, 211), (600, 213), (601, 215), (602, 217), (603, 219), (604, 221), (605, 223), (2235, 0)],
  [(0, 5), (31, 15), (34, 21), (35, 23), (36, 25), (37, 27), (49, 51), (50, 53), (59, 71), (1563, 459), (1577, 463), (1592, 477), (1604, 479), (1615, 481), (1627, 483), (1639, 487), (1651, 511), (1652, 513), (1653, 515), (1654, 517), (1655, 519), (1656, 521), (1657, 523), (1658, 525), (1659, 527), (2241, 0)],
  [(2300, 1001), (2302, 996), (1563, 459), (1577, 463), (1592, 477), (1604, 479), (1615, 481), (1627, 483), (1639, 487), (1651, 511), (1652, 513), (1653, 515), (1654, 517), (1655, 519), (1656, 521), (1657, 523), (1658, 525), (1659, 527), (2024, 1019), (2036, 1043), (2037, 1045), (2038, 1047), (2039, 1049), (2040, 1051), (2041, 1053), (2042, 1055), (2043, 1057), (2044, 1059), (2252, 31), (2275, 21), (2297, 23), (2298, 25), (2303, 27), (2310, 55), (2311, 57), (2312, 59), (2313, 61), (2314, 63), (2315, 65), (2316, 67), (2317, 69), (2361, 9), (2320, 10), (1, 5), (61, 15), (77, 51), (78, 53), (87, 71), (2241, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(2243, 1063), (2300, 1001), (2362, 1002), (1996, 995), (2022, 997), (2200, 0)],
  [(2243, 1063), (2363, 998), (1994, 995), (2020, 997), (2207, 0)],
  [(2000, 995), (2026, 997), (2049, 999), (2062, 1001), (2073, 1003), (2100, 1041), (2101, 1043), (2102, 1045), (2103, 1047), (2104, 1049), (2105, 1051), (2106, 1053), (2107, 1055), (2108, 1057), (2206, 0)],
  [(2001, 995), (2027, 997), (2050, 999), (2074, 1003), (2110, 1043), (2111, 1045), (2112, 1047), (2113, 1049), (2114, 1051), (2115, 1053), (2116, 1055), (2117, 1057), (2206, 0)],
  [(2002, 995), (2028, 997), (2051, 999), (2075, 1003), (2119, 1043), (2120, 1045), (2121, 1047), (2122, 1049), (2123, 1051), (2124, 1053), (2125, 1055), (2126, 1057), (2206, 0)],
  [(2003, 995), (2029, 997), (2052, 999), (2076, 1003), (2128, 1043), (2129, 1045), (2130, 1047), (2131, 1049), (2132, 1051), (2133, 1053), (2134, 1055), (2135, 1057), (2206, 0)],
  [(2004, 995), (2030, 997), (2053, 999), (2077, 1003), (2137, 1043), (2138, 1045), (2139, 1047), (2140, 1049), (2141, 1051), (2142, 1053), (2143, 1055), (2144, 1057), (2206, 0)],
  [(2005, 995), (2031, 997), (2054, 999), (2078, 1003), (2146, 1043), (2147, 1045), (2148, 1047), (2149, 1049), (2150, 1051), (2151, 1053), (2152, 1055), (2153, 1057), (2206, 0)],
  [(2006, 995), (2032, 997), (2055, 999), (2079, 1003), (2155, 1043), (2156, 1045), (2157, 1047), (2158, 1049), (2159, 1051), (2160, 1053), (2161, 1055), (2162, 1057), (2206, 0)],
  [(2365, 1023), (2366, 1025), (2367, 1027), (2368, 1029), (2369, 1031), (2370, 1033), (2371, 1035), (2364, 1036), (2007, 995), (2033, 997), (2056, 999), (2080, 1003), (2164, 1043), (2165, 1045), (2166, 1047), (2167, 1049), (2168, 1051), (2169, 1053), (2170, 1055), (2171, 1057), (2206, 0)],
  [(2243, 1063), (1995, 995), (2021, 997), (2062, 1023), (2063, 1025), (2064, 1027), (2065, 1029), (2066, 1031), (2067, 1033), (2068, 1035), (2069, 1037), (2207, 0)],
  [(2243, 1063), (1997, 995), (2023, 997), (2047, 999), (2060, 1001), (2083, 1023), (2084, 1025), (2085, 1027), (2086, 1029), (2087, 1031), (2088, 1033), (2089, 1035), (2090, 1037), (2200, 0)],
  [(2243, 1063), (2365, 1023), (2373, 1001), (2374, 1017), (2372, 1040), (2008, 995), (2035, 997), (2057, 999), (2109, 1025), (2118, 1027), (2127, 1029), (2136, 1031), (2145, 1033), (2154, 1035), (2163, 1037), (2200, 0)],
  [(2375, 1020), (1999, 995), (2025, 997), (2048, 999), (2061, 1001), (2072, 1003), (2091, 1041), (2092, 1043), (2093, 1045), (2094, 1047), (2095, 1049), (2096, 1051), (2097, 1053), (2098, 1055), (2099, 1057), (2206, 0)],
  [(2018, 995), (2045, 997), (2058, 999), (2070, 1001), (2081, 1003), (2172, 1041), (2174, 1043), (2176, 1045), (2178, 1047), (2180, 1049), (2182, 1051), (2184, 1053), (2186, 1055), (2188, 1057), (2206, 0)],
  [(2377, 1061), (2365, 0)],
  [(2377, 1061), (2360, 158), (386, 169), (387, 171), (392, 185), (393, 187), (394, 189), (395, 191), (396, 193), (397, 195), (398, 197), (399, 199), (400, 201), (412, 227), (2376, 0)],
  [(2243, 1063), (2377, 1061), (2378, 1023), (2373, 1001), (2374, 1017), (2366, 1025), (2367, 1027), (2368, 1029), (2369, 1031), (2370, 1033), (2371, 1035), (2200, 1036), (2080, 1003), (2164, 1043), (2165, 1045), (2166, 1047), (2167, 1049), (2168, 1051), (2169, 1053), (2170, 1055), (2171, 1057), (2206, 0)],
  [(2377, 1061), (2378, 1023), (2380, 994), (2374, 1017), (1996, 1003), (2001, 1025), (2002, 1027), (2003, 1029), (2004, 1031), (2005, 1033), (2006, 1035), (2007, 1037), (2302, 0)],
  [(715, 233), (732, 243), (736, 251), (737, 253), (738, 255), (741, 279), (742, 281), (1563, 459), (1579, 465), (1592, 477), (1604, 479), (1615, 481), (1627, 483), (1639, 487), (1640, 489), (1641, 491), (1642, 493), (1643, 495), (1644, 497), (1645, 499), (1646, 501), (1647, 503), (1648, 505), (1651, 511), (1652, 513), (1653, 515), (1654, 517), (1655, 519), (1656, 521), (1657, 523), (1658, 525), (1659, 527), (2379, 160), (382, 159), (416, 169), (417, 171), (422, 185), (423, 187), (424, 189), (425, 191), (426, 193), (427, 195), (428, 197), (429, 199), (430, 201), (440, 227), (2236, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(2377, 1061), (2378, 1023), (1993, 995), (2021, 1001), (2022, 1003), (2023, 1017), (2027, 1025), (2028, 1027), (2029, 1029), (2030, 1031), (2031, 1033), (2032, 1035), (2033, 1037), (2034, 1039), (2277, 303), (2288, 283), (2289, 285), (2290, 287), (2291, 289), (2292, 291), (2293, 293), (2294, 295), (2295, 297), (2321, 299), (2285, 257), (2286, 259), (2382, 239), (2324, 244), (797, 279), (2279, 0)],
  [(2377, 1061), (2378, 1023), (1993, 995), (2021, 1001), (2027, 1025), (2028, 1027), (2029, 1029), (2030, 1031), (2031, 1033), (2032, 1035), (2033, 1037), (2383, 248), (2277, 303), (834, 257), (835, 259), (844, 279), (2281, 0)],
  [(2243, 1063), (2377, 1061), (2378, 1023), (2384, 997), (2373, 1001), (2374, 1017), (2381, 998), (2366, 1025), (2367, 1027), (2368, 1029), (2369, 1031), (2370, 1033), (2371, 1035), (1994, 995), (2056, 1037), (2207, 0)],
  [(2243, 1063), (2377, 1061), (2378, 1023), (2385, 1040), (2373, 1001), (2008, 995), (2035, 997), (2057, 999), (2109, 1025), (2118, 1027), (2127, 1029), (2136, 1031), (2145, 1033), (2154, 1035), (2163, 1037), (2200, 0)],
  [(1999, 995), (2025, 997), (2048, 999), (2061, 1001), (2072, 1003), (2091, 1041), (2092, 1043), (2093, 1045), (2094, 1047), (2095, 1049), (2096, 1051), (2097, 1053), (2098, 1055), (2099, 1057), (2206, 0)],
  [(2377, 1061), (2387, 1021), (2373, 0)],
  [(2377, 1061), (2387, 1021), (2374, 0)],
  [(2243, 1063), (2377, 1061), (2378, 1023), (2387, 1021), (2388, 1001), (2389, 1017), (2381, 998), (2366, 1025), (2367, 1027), (2368, 1029), (2369, 1031), (2370, 1033), (2371, 1035), (1994, 995), (2056, 1037), (2207, 0)],
  [(718, 233), (735, 239), (755, 241), (770, 243), (784, 245), (834, 257), (835, 259), (836, 263), (837, 265), (838, 267), (839, 269), (840, 271), (841, 273), (842, 275), (843, 277), (844, 279), (854, 303), (2212, 0)],
  [(1011, 307), (1034, 321), (1035, 323), (1036, 325), (1050, 359), (1051, 361), (1052, 363), (1053, 365), (1054, 367), (1055, 369), (1056, 371), (1057, 373), (1058, 375), (1563, 459), (1580, 467), (1584, 473), (1588, 475), (1592, 477), (1651, 511), (1652, 513), (1653, 515), (1654, 517), (1655, 519), (1656, 521), (1657, 523), (1658, 525), (1659, 527), (2226, 0)],
  [(2246, 379), (2377, 1061), (2378, 1023), (2387, 1021), (2388, 1001), (2389, 1017), (2325, 304), (1003, 307), (1006, 321), (1007, 323), (1008, 325), (1009, 335), (2216, 0)],
  [(2377, 1061), (2378, 1023), (2387, 1021), (2388, 1001), (2389, 1017), (2390, 996), (2391, 249), (2366, 1025), (2367, 1027), (2368, 1029), (2369, 1031), (2370, 1033), (2371, 1035), (1993, 995), (2020, 999), (2022, 1003), (2033, 1037), (2034, 1039), (2277, 303), (2296, 319), (2288, 283), (2289, 285), (2290, 287), (2291, 289), (2292, 291), (2293, 293), (2294, 295), (2295, 297), (2321, 299), (2392, 317), (2285, 257), (2286, 259), (2279, 245), (2282, 251), (2283, 253), (2323, 238), (734, 247), (738, 255), (2393, 0)],
  [(2246, 379), (2394, 332), (1012, 307), (1037, 317), (1064, 319), (1079, 321), (1093, 323), (1107, 325), (1121, 335), (2221, 0)],
  [(2395, 336), (1013, 307), (1039, 317), (1066, 319), (1080, 321), (1094, 323), (1108, 325), (1122, 333), (1136, 335), (1150, 359), (1151, 361), (1152, 363), (1153, 365), (1154, 367), (1155, 369), (1156, 371), (1157, 373), (1158, 375), (2191, 0)],
  [(2246, 379), (1023, 307), (1049, 317), (1076, 319), (1090, 321), (1104, 323), (1118, 325), (1132, 333), (1146, 335), (1149, 337), (2216, 0)],
  [(2246, 379), (2396, 376), (1024, 307), (1059, 317), (1077, 319), (1091, 321), (1105, 323), (1119, 325), (1134, 333), (1147, 335), (1159, 337), (2216, 0)],
  [(2397, 357), (2398, 0)],
  [(1014, 307), (1040, 317), (1067, 319), (1081, 321), (1095, 323), (1109, 325), (1123, 333), (1137, 335), (1160, 357), (1161, 359), (1162, 361), (1163, 363), (1164, 365), (1165, 367), (1166, 369), (1167, 371), (1168, 373), (1169, 375), (2191, 0)],
  [(1015, 307), (1041, 317), (1068, 319), (1082, 321), (1096, 323), (1110, 325), (1124, 333), (1138, 335), (1170, 357), (1171, 359), (1172, 361), (1173, 363), (1174, 365), (1175, 367), (1176, 369), (1177, 371), (1178, 373), (1179, 375), (2191, 0)],
  [(1016, 307), (1042, 317), (1069, 319), (1083, 321), (1097, 323), (1111, 325), (1125, 333), (1139, 335), (1180, 357), (1181, 359), (1182, 361), (1183, 363), (1184, 365), (1185, 367), (1186, 369), (1187, 371), (1188, 373), (1189, 375), (2191, 0)]
]

def hintsAtPart8 : Array (List (ℕ × ℕ)) := #[
  [(1017, 307), (1043, 317), (1070, 319), (1084, 321), (1098, 323), (1112, 325), (1126, 333), (1140, 335), (1190, 357), (1191, 359), (1192, 361), (1193, 363), (1194, 365), (1195, 367), (1196, 369), (1197, 371), (1198, 373), (1199, 375), (2191, 0)],
  [(1018, 307), (1044, 317), (1071, 319), (1085, 321), (1099, 323), (1113, 325), (1127, 333), (1141, 335), (1200, 357), (1201, 359), (1202, 361), (1203, 363), (1204, 365), (1205, 367), (1206, 369), (1207, 371), (1208, 373), (1209, 375), (2191, 0)],
  [(1019, 307), (1045, 317), (1072, 319), (1086, 321), (1100, 323), (1114, 325), (1128, 333), (1142, 335), (1210, 357), (1211, 359), (1212, 361), (1213, 363), (1214, 365), (1215, 367), (1216, 369), (1217, 371), (1218, 373), (1219, 375), (2191, 0)],
  [(1020, 307), (1046, 317), (1073, 319), (1087, 321), (1101, 323), (1115, 325), (1129, 333), (1143, 335), (1220, 357), (1221, 359), (1222, 361), (1223, 363), (1224, 365), (1225, 367), (1226, 369), (1227, 371), (1228, 373), (1229, 375), (2191, 0)],
  [(2399, 352), (1021, 307), (1047, 317), (1074, 319), (1088, 321), (1102, 323), (1116, 325), (1130, 333), (1144, 335), (1230, 357), (1231, 359), (1232, 361), (1233, 363), (1234, 365), (1235, 367), (1236, 369), (1237, 371), (1238, 373), (1239, 375), (2191, 0)],
  [(1022, 307), (1048, 317), (1075, 319), (1089, 321), (1103, 323), (1117, 325), (1131, 333), (1145, 335), (1240, 359), (1241, 361), (1242, 363), (1243, 365), (1244, 367), (1245, 369), (1246, 371), (1247, 373), (1248, 375), (2231, 0)],
  [(2408, 355), (2400, 0)],
  [(2408, 355), (2401, 0)],
  [(2408, 355), (2402, 0)],
  [(2408, 355), (2403, 0)],
  [(2408, 355), (2404, 0)],
  [(2408, 355), (2405, 0)],
  [(2408, 355), (2406, 0)],
  [(2243, 1063), (2377, 1061), (2378, 1023), (2387, 1021), (2388, 1001), (2008, 995), (2035, 997), (2057, 999), (2109, 1025), (2118, 1027), (2127, 1029), (2136, 1031), (2145, 1033), (2154, 1035), (2163, 1037), (2200, 0)],
  [(2377, 1061), (2388, 1001), (2389, 1017), (2416, 1041), (2366, 0)],
  [(2377, 1061), (2388, 1001), (2389, 1017), (2416, 1041), (2367, 0)],
  [(2377, 1061), (2388, 1001), (2389, 1017), (2416, 1041), (2368, 0)],
  [(2377, 1061), (2388, 1001), (2389, 1017), (2416, 1041), (2369, 0)],
  [(2377, 1061), (2388, 1001), (2389, 1017), (2416, 1041), (2370, 0)],
  [(2377, 1061), (2388, 1001), (2389, 1017), (2416, 1041), (2371, 0)]
]

def hintsAtPart9 : Array (List (ℕ × ℕ)) := #[
  [(2416, 1041), (2390, 0)],
  [(2416, 1041), (2391, 0)],
  [(2423, 996), (1993, 0)],
  [(2423, 996), (2020, 0)],
  [(2423, 996), (2022, 0)],
  [(2423, 996), (2024, 0)],
  [(2423, 996), (2033, 0)],
  [(2423, 996), (2034, 0)],
  [(2423, 996), (2036, 0)],
  [(2423, 996), (2037, 0)],
  [(2423, 996), (2038, 0)],
  [(2423, 996), (2039, 0)],
  [(2423, 996), (2040, 0)],
  [(2423, 996), (2041, 0)],
  [(2423, 996), (2042, 0)],
  [(2423, 996), (2043, 0)],
  [(2423, 996), (2044, 0)],
  [(2377, 1061), (2378, 1023), (2387, 1021), (2388, 1001), (2417, 1025), (2418, 1027), (2419, 1029), (2420, 1031), (2421, 1033), (2422, 1035), (2425, 995), (2429, 1037), (2277, 0)],
  [(2377, 1061), (2387, 1021), (2388, 1001), (2389, 1017), (2416, 1041), (2427, 1003), (2428, 1019), (2431, 1043), (2432, 1045), (2433, 1047), (2434, 1049), (2435, 1051), (2436, 1053), (2437, 1055), (2438, 1057), (2439, 1059), (2252, 0)],
  [(2440, 303), (2288, 0)]
]

def hintsAtPart10 : Array (List (ℕ × ℕ)) := #[
  [(2440, 303), (2289, 0)],
  [(2440, 303), (2290, 0)],
  [(2440, 303), (2291, 0)],
  [(2440, 303), (2292, 0)],
  [(2440, 303), (2293, 0)],
  [(2440, 303), (2294, 0)],
  [(2440, 303), (2295, 0)],
  [(2440, 303), (2321, 0)],
  [(2441, 31), (2275, 0)],
  [(2441, 31), (2297, 0)],
  [(2441, 31), (2298, 0)],
  [(2441, 31), (2303, 0)],
  [(2377, 1061), (2389, 1017), (2416, 1041), (2431, 1043), (2432, 1045), (2433, 1047), (2434, 1049), (2435, 1051), (2436, 1053), (2437, 1055), (2438, 1057), (2439, 1059), (2441, 31), (2310, 0)],
  [(2377, 1061), (2389, 1017), (2416, 1041), (2431, 1043), (2432, 1045), (2433, 1047), (2434, 1049), (2435, 1051), (2436, 1053), (2437, 1055), (2438, 1057), (2439, 1059), (2441, 31), (2311, 0)],
  [(2377, 1061), (2389, 1017), (2416, 1041), (2431, 1043), (2432, 1045), (2433, 1047), (2434, 1049), (2435, 1051), (2436, 1053), (2437, 1055), (2438, 1057), (2439, 1059), (2441, 31), (2312, 0)],
  [(2377, 1061), (2389, 1017), (2416, 1041), (2431, 1043), (2432, 1045), (2433, 1047), (2434, 1049), (2435, 1051), (2436, 1053), (2437, 1055), (2438, 1057), (2439, 1059), (2441, 31), (2313, 0)],
  [(2377, 1061), (2389, 1017), (2416, 1041), (2431, 1043), (2432, 1045), (2433, 1047), (2434, 1049), (2435, 1051), (2436, 1053), (2437, 1055), (2438, 1057), (2439, 1059), (2441, 31), (2314, 0)],
  [(2377, 1061), (2389, 1017), (2416, 1041), (2431, 1043), (2432, 1045), (2433, 1047), (2434, 1049), (2435, 1051), (2436, 1053), (2437, 1055), (2438, 1057), (2439, 1059), (2441, 31), (2315, 0)],
  [(2377, 1061), (2389, 1017), (2416, 1041), (2431, 1043), (2432, 1045), (2433, 1047), (2434, 1049), (2435, 1051), (2436, 1053), (2437, 1055), (2438, 1057), (2439, 1059), (2441, 31), (2316, 0)],
  [(2377, 1061), (2389, 1017), (2416, 1041), (2431, 1043), (2432, 1045), (2433, 1047), (2434, 1049), (2435, 1051), (2436, 1053), (2437, 1055), (2438, 1057), (2439, 1059), (2441, 31), (2317, 0)]
]

def hintsAtPart11 : Array (List (ℕ × ℕ)) := #[
  [(2377, 1061), (2378, 1023), (2387, 1021), (2388, 1001), (2389, 1017), (2416, 1041), (2417, 1025), (2418, 1027), (2419, 1029), (2420, 1031), (2421, 1033), (2422, 1035), (2423, 996), (2427, 1003), (2429, 1037), (2430, 1039), (2442, 283), (2443, 285), (2444, 287), (2445, 289), (2446, 291), (2447, 293), (2448, 295), (2449, 297), (2450, 299), (2285, 0)],
  [(2377, 1061), (2378, 1023), (2387, 1021), (2388, 1001), (2389, 1017), (2416, 1041), (2417, 1025), (2418, 1027), (2419, 1029), (2420, 1031), (2421, 1033), (2422, 1035), (2423, 996), (2427, 1003), (2429, 1037), (2430, 1039), (2442, 283), (2443, 285), (2444, 287), (2445, 289), (2446, 291), (2447, 293), (2448, 295), (2449, 297), (2450, 299), (2286, 0)],
  [(2441, 31), (2451, 21), (2452, 23), (2453, 25), (2454, 27), (2262, 0)],
  [(2377, 1061), (2378, 1023), (2387, 1021), (2389, 1017), (2416, 1041), (2417, 1025), (2418, 1027), (2419, 1029), (2420, 1031), (2421, 1033), (2422, 1035), (2423, 996), (2424, 249), (2427, 1003), (2429, 1037), (2430, 1039), (741, 239), (797, 245), (2324, 0)],
  [(2440, 303), (2463, 257), (2464, 259), (2466, 279), (2282, 0)],
  [(2440, 303), (2463, 257), (2464, 259), (2466, 279), (2283, 0)],
  [(2424, 249), (2440, 303), (2463, 257), (2464, 259), (2466, 279), (2279, 0)],
  [(2377, 1061), (2378, 1023), (2387, 1021), (2389, 1017), (2416, 1041), (2417, 1025), (2418, 1027), (2419, 1029), (2420, 1031), (2421, 1033), (2422, 1035), (2423, 996), (2424, 249), (2427, 1003), (2429, 1037), (2430, 1039), (2469, 245), (2324, 0)],
  [(2470, 238), (715, 0)],
  [(2470, 238), (731, 0)],
  [(2470, 238), (732, 0)],
  [(2470, 238), (734, 0)],
  [(2470, 238), (738, 0)],
  [(2387, 1021), (2408, 355), (2409, 339), (2410, 341), (2411, 343), (2412, 345), (2413, 347), (2414, 349), (2415, 351), (2416, 1041), (2466, 279), (2386, 162), (383, 159), (413, 161), (443, 175), (444, 177), (445, 179), (446, 183), (447, 185), (448, 187), (449, 189), (450, 191), (451, 193), (452, 195), (453, 197), (454, 199), (455, 201), (456, 203), (457, 205), (458, 207), (459, 209), (460, 211), (461, 213), (462, 215), (463, 217), (464, 219), (465, 221), (466, 223), (468, 227), (2407, 0)],
  [(2246, 379), (2408, 355), (2409, 339), (2410, 341), (2411, 343), (2412, 345), (2413, 347), (2414, 349), (2415, 351), (2216, 336), (2397, 357), (1150, 359), (1151, 361), (1152, 363), (1153, 365), (1154, 367), (1155, 369), (1156, 371), (1157, 373), (1158, 375), (2191, 0)],
  [(2243, 1063), (2246, 379), (2377, 1061), (2378, 1023), (2387, 1021), (2388, 1001), (2389, 1017), (2408, 355), (2409, 339), (2410, 341), (2411, 343), (2412, 345), (2413, 347), (2414, 349), (2415, 351), (2416, 1041), (2417, 1025), (2418, 1027), (2419, 1029), (2420, 1031), (2421, 1033), (2422, 1035), (2424, 249), (2425, 995), (2426, 999), (2427, 1003), (2429, 1037), (2430, 1039), (2442, 283), (2443, 285), (2444, 287), (2445, 289), (2446, 291), (2447, 293), (2448, 295), (2449, 297), (2450, 299), (2464, 259), (2467, 251), (2468, 253), (2469, 245), (2474, 247), (2475, 255), (1009, 305), (1032, 311), (1065, 319), (1136, 337), (1146, 357), (1147, 377), (2215, 0)],
  [(2243, 1063), (2246, 379), (2377, 1061), (2378, 1023), (2387, 1021), (2388, 1001), (2389, 1017), (2408, 355), (2409, 339), (2410, 341), (2411, 343), (2412, 345), (2413, 347), (2414, 349), (2415, 351), (2416, 1041), (2417, 1025), (2418, 1027), (2419, 1029), (2420, 1031), (2421, 1033), (2422, 1035), (2424, 249), (2425, 995), (2426, 999), (2427, 1003), (2429, 1037), (2430, 1039), (2442, 283), (2443, 285), (2444, 287), (2445, 289), (2446, 291), (2447, 293), (2448, 295), (2449, 297), (2450, 299), (2464, 259), (2467, 251), (2468, 253), (2469, 245), (2474, 247), (2475, 255), (1006, 305), (1028, 311), (1061, 319), (1080, 337), (1090, 357), (1091, 377), (2215, 0)],
  [(2243, 1063), (2246, 379), (2377, 1061), (2378, 1023), (2387, 1021), (2388, 1001), (2389, 1017), (2408, 355), (2409, 339), (2410, 341), (2411, 343), (2412, 345), (2413, 347), (2414, 349), (2415, 351), (2416, 1041), (2417, 1025), (2418, 1027), (2419, 1029), (2420, 1031), (2421, 1033), (2422, 1035), (2424, 249), (2425, 995), (2426, 999), (2427, 1003), (2429, 1037), (2430, 1039), (2442, 283), (2443, 285), (2444, 287), (2445, 289), (2446, 291), (2447, 293), (2448, 295), (2449, 297), (2450, 299), (2464, 259), (2467, 251), (2468, 253), (2469, 245), (2474, 247), (2475, 255), (1007, 305), (1029, 311), (1062, 319), (1094, 337), (1104, 357), (1105, 377), (2215, 0)],
  [(2243, 1063), (2246, 379), (2377, 1061), (2378, 1023), (2387, 1021), (2388, 1001), (2389, 1017), (2408, 355), (2409, 339), (2410, 341), (2411, 343), (2412, 345), (2413, 347), (2414, 349), (2415, 351), (2416, 1041), (2417, 1025), (2418, 1027), (2419, 1029), (2420, 1031), (2421, 1033), (2422, 1035), (2424, 249), (2425, 995), (2426, 999), (2427, 1003), (2429, 1037), (2430, 1039), (2442, 283), (2443, 285), (2444, 287), (2445, 289), (2446, 291), (2447, 293), (2448, 295), (2449, 297), (2450, 299), (2464, 259), (2467, 251), (2468, 253), (2469, 245), (2474, 247), (2475, 255), (1008, 305), (1030, 311), (1063, 319), (1108, 337), (1118, 357), (1119, 377), (2215, 0)],
  [(2243, 1063), (2246, 379), (2377, 1061), (2378, 1023), (2387, 1021), (2388, 1001), (2389, 1017), (2408, 355), (2409, 339), (2410, 341), (2411, 343), (2412, 345), (2413, 347), (2414, 349), (2415, 351), (2416, 1041), (2417, 1025), (2418, 1027), (2419, 1029), (2420, 1031), (2421, 1033), (2422, 1035), (2424, 249), (2425, 995), (2426, 999), (2427, 1003), (2429, 1037), (2430, 1039), (2442, 283), (2443, 285), (2444, 287), (2445, 289), (2446, 291), (2447, 293), (2448, 295), (2449, 297), (2450, 299), (2464, 259), (2467, 251), (2468, 253), (2469, 245), (2474, 247), (2475, 255), (2478, 335), (2479, 321), (2480, 323), (2481, 325), (2397, 357), (2477, 306), (1003, 305), (1010, 311), (1013, 337), (1024, 377), (2215, 0)]
]

def hintsAtPart12 : Array (List (ℕ × ℕ)) := #[
  [(1811, 551), (1824, 553), (1853, 561), (1895, 585), (1896, 587), (1897, 589), (1898, 591), (1899, 593), (1900, 595), (1901, 597), (1902, 599), (1903, 601), (1904, 603), (2194, 0)],
  [(2243, 1063), (2244, 607), (2246, 379), (2377, 1061), (2378, 1023), (2387, 1021), (2389, 1017), (2408, 355), (2409, 339), (2410, 341), (2411, 343), (2412, 345), (2413, 347), (2414, 349), (2415, 351), (2416, 1041), (2417, 1025), (2418, 1027), (2419, 1029), (2420, 1031), (2421, 1033), (2422, 1035), (2424, 249), (2425, 995), (2426, 999), (2427, 1003), (2428, 1019), (2429, 1037), (2430, 1039), (2442, 283), (2443, 285), (2444, 287), (2445, 289), (2446, 291), (2447, 293), (2448, 295), (2449, 297), (2450, 299), (2467, 251), (2468, 253), (2469, 245), (2472, 241), (2473, 243), (2474, 247), (2475, 255), (1776, 545), (1844, 555), (1847, 557), (1850, 559), (1004, 305), (1026, 311), (1038, 335), (1039, 337), (1049, 357), (1059, 377), (2343, 455), (2346, 411), (2345, 401), (2330, 403), (2331, 405), (2326, 389), (2327, 397), (2344, 399), (2218, 394), (1261, 385), (1298, 413), (1299, 415), (1300, 417), (1301, 419), (1302, 421), (1303, 423), (1304, 425), (1305, 427), (1306, 429), (1307, 431), (2229, 0)],
  [(1267, 385), (1296, 395), (1321, 397), (1337, 399), (1353, 401), (1420, 409), (1422, 413), (1423, 415), (1424, 417), (1425, 419), (1426, 421), (1427, 423), (1428, 425), (1429, 427), (1430, 429), (1431, 431), (2219, 0)],
  [(2377, 1061), (2378, 1023), (2387, 1021), (2389, 1017), (2408, 355), (2409, 339), (2410, 341), (2411, 343), (2412, 345), (2413, 347), (2414, 349), (2415, 351), (2416, 1041), (2417, 1025), (2418, 1027), (2419, 1029), (2420, 1031), (2421, 1033), (2422, 1035), (2424, 249), (2425, 995), (2426, 999), (2427, 1003), (2428, 1019), (2429, 1037), (2430, 1039), (2467, 251), (2468, 253), (2469, 245), (2472, 241), (2473, 243), (2474, 247), (2475, 255), (1822, 553), (1854, 567), (1855, 569), (1856, 571), (1857, 573), (1858, 575), (1859, 577), (1860, 579), (1861, 581), (1004, 305), (1026, 311), (1038, 335), (1039, 337), (1049, 357), (1059, 377), (2484, 406), (2343, 455), (2346, 411), (2485, 0)],
  [(2244, 607), (1778, 549), (1806, 555), (1807, 557), (1808, 559), (1809, 561), (2213, 0)],
  [(2244, 607), (2329, 401), (2330, 403), (2331, 405), (2485, 407), (2487, 551), (2228, 548), (1775, 545), (1780, 555), (1781, 557), (1782, 559), (2229, 0)],
  [(1786, 549), (1812, 551), (1825, 553), (1906, 585), (1907, 587), (1908, 589), (1909, 591), (1910, 593), (1911, 595), (1912, 597), (1913, 599), (1914, 601), (1915, 603), (2194, 0)],
  [(1787, 549), (1813, 551), (1826, 553), (1917, 585), (1918, 587), (1919, 589), (1920, 591), (1921, 593), (1922, 595), (1923, 597), (1924, 599), (1925, 601), (1926, 603), (2194, 0)],
  [(1788, 549), (1814, 551), (1827, 553), (1928, 585), (1929, 587), (1930, 589), (1931, 591), (1932, 593), (1933, 595), (1934, 597), (1935, 599), (1936, 601), (1937, 603), (2194, 0)],
  [(1789, 549), (1815, 551), (1828, 553), (1939, 585), (1940, 587), (1941, 589), (1942, 591), (1943, 593), (1944, 595), (1945, 597), (1946, 599), (1947, 601), (1948, 603), (2194, 0)],
  [(1790, 549), (1816, 551), (1829, 553), (1950, 585), (1951, 587), (1952, 589), (1953, 591), (1954, 593), (1955, 595), (1956, 597), (1957, 599), (1958, 601), (1959, 603), (2194, 0)],
  [(1791, 549), (1817, 551), (1830, 553), (1961, 585), (1962, 587), (1963, 589), (1964, 591), (1965, 593), (1966, 595), (1967, 597), (1968, 599), (1969, 601), (1970, 603), (2194, 0)],
  [(1792, 549), (1818, 551), (1831, 553), (1972, 585), (1973, 587), (1974, 589), (1975, 591), (1976, 593), (1977, 595), (1978, 597), (1979, 599), (1980, 601), (1981, 603), (2194, 0)],
  [(2244, 607), (2488, 580), (1793, 549), (1819, 551), (2228, 0)],
  [(2496, 552), (1779, 549), (1833, 585), (1834, 587), (1835, 589), (1836, 591), (1837, 593), (1838, 595), (1839, 597), (1840, 599), (1841, 601), (1842, 603), (2196, 0)],
  [(2243, 1063), (2246, 379), (2377, 1061), (2378, 1023), (2387, 1021), (2389, 1017), (2408, 355), (2409, 339), (2410, 341), (2411, 343), (2412, 345), (2413, 347), (2414, 349), (2415, 351), (2416, 1041), (2417, 1025), (2418, 1027), (2419, 1029), (2420, 1031), (2421, 1033), (2422, 1035), (2424, 249), (2425, 995), (2426, 999), (2427, 1003), (2428, 1019), (2429, 1037), (2430, 1039), (2442, 283), (2443, 285), (2444, 287), (2445, 289), (2446, 291), (2447, 293), (2448, 295), (2449, 297), (2450, 299), (2467, 251), (2468, 253), (2469, 245), (2472, 241), (2473, 243), (2474, 247), (2475, 255), (1004, 305), (1026, 311), (1038, 335), (1039, 337), (1049, 357), (1059, 377), (2486, 561), (2343, 455), (2346, 411), (2489, 567), (2490, 569), (2491, 571), (2492, 573), (2493, 575), (2494, 577), (2495, 579), (2345, 401), (2330, 403), (2331, 405), (2485, 407), (2326, 389), (2327, 397), (2344, 399), (2218, 394), (1261, 385), (1298, 413), (1299, 415), (1300, 417), (1301, 419), (1302, 421), (1303, 423), (1304, 425), (1305, 427), (1306, 429), (1307, 431), (2497, 0)],
  [(2498, 564), (1785, 549), (2483, 0)],
  [(2243, 1063), (2244, 607), (2246, 379), (2377, 1061), (2378, 1023), (2387, 1021), (2389, 1017), (2408, 355), (2409, 339), (2410, 341), (2411, 343), (2412, 345), (2413, 347), (2414, 349), (2415, 351), (2416, 1041), (2417, 1025), (2418, 1027), (2419, 1029), (2420, 1031), (2421, 1033), (2422, 1035), (2424, 249), (2425, 995), (2426, 999), (2427, 1003), (2428, 1019), (2429, 1037), (2430, 1039), (2442, 283), (2443, 285), (2444, 287), (2445, 289), (2446, 291), (2447, 293), (2448, 295), (2449, 297), (2450, 299), (2467, 251), (2468, 253), (2469, 245), (2472, 241), (2473, 243), (2474, 247), (2475, 255), (1004, 305), (1026, 311), (1038, 335), (1039, 337), (1049, 357), (1059, 377), (2499, 562), (2343, 455), (2346, 411), (1777, 545), (1823, 553), (1845, 555), (1848, 557), (1851, 559), (1874, 567), (1875, 569), (1876, 571), (1877, 573), (1878, 575), (1879, 577), (1880, 579), (1881, 581), (2345, 401), (2330, 403), (2331, 405), (2485, 407), (2326, 389), (2327, 397), (2344, 399), (2218, 394), (1261, 385), (1299, 415), (1300, 417), (1301, 419), (1302, 421), (1303, 423), (1304, 425), (1305, 427), (1306, 429), (1307, 431), (2230, 0)],
  [(2244, 607), (1794, 549), (1820, 551), (1832, 553), (1862, 561), (1882, 563), (1894, 565), (1905, 567), (1916, 569), (1927, 571), (1938, 573), (1949, 575), (1960, 577), (1971, 579), (2228, 0)],
  [(1451, 411), (2334, 0)]
]

def hintsAtPart13 : Array (List (ℕ × ℕ)) := #[
  [(1452, 411), (2335, 0)],
  [(1453, 411), (2336, 0)],
  [(1454, 411), (2337, 0)],
  [(1455, 411), (2338, 0)],
  [(1456, 411), (2339, 0)],
  [(1457, 411), (2340, 0)],
  [(1458, 411), (2341, 0)],
  [(2377, 1061), (2378, 1023), (2387, 1021), (2389, 1017), (2408, 355), (2409, 339), (2410, 341), (2411, 343), (2412, 345), (2413, 347), (2414, 349), (2415, 351), (2416, 1041), (2417, 1025), (2418, 1027), (2419, 1029), (2420, 1031), (2421, 1033), (2422, 1035), (2424, 249), (2425, 995), (2426, 999), (2428, 1019), (2429, 1037), (2430, 1039), (2467, 251), (2468, 253), (2469, 245), (2472, 241), (2473, 243), (2474, 247), (2475, 255), (2501, 583), (1004, 305), (1026, 311), (1038, 335), (1039, 337), (1049, 357), (1059, 377), (2343, 455), (2502, 435), (2503, 437), (2504, 439), (2505, 441), (2506, 443), (2507, 445), (2508, 447), (2509, 449), (2500, 450), (1459, 411), (2342, 0)],
  [(2243, 1063), (2246, 379), (2377, 1061), (2378, 1023), (2387, 1021), (2388, 1001), (2389, 1017), (2408, 355), (2409, 339), (2410, 341), (2411, 343), (2412, 345), (2413, 347), (2414, 349), (2415, 351), (2416, 1041), (2417, 1025), (2418, 1027), (2419, 1029), (2420, 1031), (2421, 1033), (2422, 1035), (2424, 249), (2425, 995), (2426, 999), (2429, 1037), (2430, 1039), (2442, 283), (2443, 285), (2444, 287), (2445, 289), (2446, 291), (2447, 293), (2448, 295), (2449, 297), (2450, 299), (2464, 259), (2467, 251), (2468, 253), (2469, 245), (2473, 243), (2474, 247), (2475, 255), (2510, 317), (2397, 357), (2482, 318), (1005, 305), (1027, 311), (1066, 337), (1077, 377), (2233, 0)],
  [(2246, 379), (2408, 355), (2409, 339), (2410, 341), (2411, 343), (2412, 345), (2413, 347), (2414, 349), (2415, 351), (2511, 332), (1012, 307), (1037, 317), (1064, 319), (1079, 321), (1093, 323), (1107, 325), (1121, 335), (1122, 337), (2221, 0)],
  [(2408, 355), (1021, 307), (1047, 317), (1074, 319), (1088, 321), (1102, 323), (1116, 325), (1130, 333), (1144, 335), (1230, 357), (1231, 359), (1232, 361), (1233, 363), (1234, 365), (1235, 367), (1236, 369), (1237, 371), (1238, 373), (1239, 375), (2191, 0)],
  [(2408, 355), (2409, 339), (2410, 341), (2411, 343), (2412, 345), (2413, 347), (2414, 349), (2415, 351), (2513, 353), (2397, 0)],
  [(2513, 353), (2476, 164), (384, 159), (414, 161), (441, 163), (469, 167), (470, 169), (471, 171), (472, 175), (473, 177), (474, 179), (475, 183), (476, 185), (477, 205), (478, 207), (479, 209), (480, 211), (481, 213), (482, 215), (483, 217), (484, 219), (485, 221), (486, 223), (2512, 0)],
  [(2245, 531), (1563, 459), (1592, 477), (1604, 479), (1615, 481), (1627, 483), (1639, 487), (1651, 511), (1652, 513), (1653, 515), (1654, 517), (1655, 519), (1656, 521), (1657, 523), (1658, 525), (1659, 527), (1660, 529), (2515, 224), (411, 159), (439, 161), (467, 163), (487, 165), (527, 169), (542, 171), (606, 185), (617, 187), (628, 189), (639, 191), (650, 193), (661, 195), (672, 197), (683, 199), (694, 201), (2237, 0)],
  [(1582, 473), (1586, 475), (1615, 485), (2193, 0)],
  [(2516, 485), (2517, 481), (2222, 482), (1583, 473), (1587, 475), (2193, 0)],
  [(2246, 379), (2408, 355), (2409, 339), (2410, 341), (2411, 343), (2412, 345), (2413, 347), (2414, 349), (2415, 351), (2416, 1041), (2417, 1025), (2418, 1027), (2419, 1029), (2420, 1031), (2421, 1033), (2422, 1035), (2424, 249), (2425, 995), (2426, 999), (2427, 1003), (2429, 1037), (2430, 1039), (2442, 283), (2443, 285), (2444, 287), (2445, 289), (2446, 291), (2447, 293), (2448, 295), (2449, 297), (2450, 299), (2464, 259), (2467, 251), (2468, 253), (2469, 245), (2474, 247), (2475, 255), (2513, 353), (2514, 357), (2478, 335), (2479, 321), (2480, 323), (2481, 325), (2393, 376), (2216, 306), (1024, 0)],
  [(2377, 1061), (2378, 1023), (2387, 1021), (2388, 1001), (2389, 1017), (2408, 355), (2409, 339), (2410, 341), (2411, 343), (2412, 345), (2413, 347), (2414, 349), (2415, 351), (2416, 1041), (2417, 1025), (2418, 1027), (2419, 1029), (2420, 1031), (2421, 1033), (2422, 1035), (2423, 996), (2424, 249), (2426, 999), (2427, 1003), (2429, 1037), (2430, 1039), (2442, 283), (2443, 285), (2444, 287), (2445, 289), (2446, 291), (2447, 293), (2448, 295), (2449, 297), (2450, 299), (2464, 259), (2467, 251), (2468, 253), (2469, 245), (2474, 247), (2475, 255), (2513, 353), (2514, 357), (2519, 318), (1077, 377), (2278, 0)],
  [(2408, 355), (2513, 353), (2514, 357), (2520, 336), (2478, 335), (2479, 321), (2480, 323), (2481, 325), (1013, 307), (1066, 319), (1150, 359), (1151, 361), (1152, 363), (1153, 365), (1154, 367), (1155, 369), (1156, 371), (1157, 373), (1158, 375), (2191, 0)],
  [(1459, 411), (2342, 0)]
]

def hintsAtPart14 : Array (List (ℕ × ℕ)) := #[
  [(2377, 1061), (2378, 1023), (2387, 1021), (2389, 1017), (2408, 355), (2409, 339), (2410, 341), (2411, 343), (2412, 345), (2413, 347), (2414, 349), (2415, 351), (2416, 1041), (2417, 1025), (2418, 1027), (2419, 1029), (2420, 1031), (2421, 1033), (2422, 1035), (2424, 249), (2425, 995), (2426, 999), (2427, 1003), (2428, 1019), (2429, 1037), (2430, 1039), (2467, 251), (2468, 253), (2469, 245), (2472, 241), (2473, 243), (2474, 247), (2475, 255), (2513, 353), (2514, 357), (2521, 316), (1560, 457), (1578, 463), (1581, 467), (1639, 485), (1662, 489), (1663, 491), (1664, 493), (1665, 495), (1666, 497), (1667, 499), (1668, 501), (1669, 503), (1670, 505), (1674, 529), (1004, 305), (1026, 311), (1038, 335), (1039, 337), (1059, 377), (2343, 455), (2502, 435), (2503, 437), (2504, 439), (2505, 441), (2506, 443), (2507, 445), (2508, 447), (2509, 449), (2522, 451), (2333, 410), (2346, 0)],
  [(2246, 379), (2408, 355), (2409, 339), (2410, 341), (2411, 343), (2412, 345), (2413, 347), (2414, 349), (2415, 351), (2513, 353), (1012, 307), (1037, 317), (1064, 319), (1079, 321), (1093, 323), (1107, 325), (1121, 335), (1122, 337), (1133, 375), (1134, 377), (411, 159), (439, 161), (556, 175), (570, 177), (584, 179), (695, 205), (697, 207), (699, 209), (701, 211), (703, 213), (705, 215), (707, 217), (709, 219), (711, 221), (2238, 0)],
  [(2245, 531), (1606, 479), (1618, 481), (1630, 483), (1677, 489), (1685, 491), (1693, 493), (1701, 495), (1709, 497), (1717, 499), (1725, 501), (1733, 503), (1741, 505), (2224, 0)],
  [(2245, 531), (1595, 477), (1607, 479), (1619, 481), (1631, 483), (1652, 485), (1673, 487), (1678, 489), (1686, 491), (1694, 493), (1702, 495), (1710, 497), (1718, 499), (1726, 501), (1734, 503), (1742, 505), (2224, 0)],
  [(1608, 479), (1620, 481), (1632, 483), (1653, 485), (1760, 511), (2223, 0)],
  [(2516, 485), (2527, 515), (2525, 511), (2518, 516), (1609, 479), (1621, 481), (1633, 483), (2223, 0)],
  [(2245, 531), (1610, 479), (1622, 481), (1634, 483), (1679, 489), (1687, 491), (1695, 493), (1703, 495), (1711, 497), (1719, 499), (1727, 501), (1735, 503), (1743, 505), (2224, 0)],
  [(2245, 531), (1611, 479), (1623, 481), (1635, 483), (1680, 489), (1688, 491), (1696, 493), (1704, 495), (1712, 497), (1720, 499), (1728, 501), (1736, 503), (1744, 505), (2224, 0)],
  [(2245, 531), (1612, 479), (1624, 481), (1636, 483), (1681, 489), (1689, 491), (1697, 493), (1705, 495), (1713, 497), (1721, 499), (1729, 501), (1737, 503), (1745, 505), (2224, 0)],
  [(2245, 531), (1613, 479), (1625, 481), (1637, 483), (1682, 489), (1690, 491), (1698, 493), (1706, 495), (1714, 497), (1722, 499), (1730, 501), (1738, 503), (1746, 505), (2224, 0)],
  [(2245, 531), (2516, 485), (2529, 519), (2530, 521), (2531, 523), (2532, 525), (2528, 526), (1614, 479), (1626, 481), (1638, 483), (1683, 489), (1691, 491), (1699, 493), (1707, 495), (1715, 497), (1723, 499), (1731, 501), (1739, 503), (1747, 505), (2224, 0)],
  [(2516, 485), (2523, 487), (2526, 513), (2533, 476), (1590, 481), (1591, 483), (1594, 511), (1596, 515), (1597, 517), (1598, 519), (1599, 521), (1600, 523), (1601, 525), (1602, 527), (2222, 0)],
  [(2377, 1061), (2378, 1023), (2387, 1021), (2389, 1017), (2408, 355), (2409, 339), (2410, 341), (2411, 343), (2412, 345), (2413, 347), (2414, 349), (2415, 351), (2416, 1041), (2417, 1025), (2418, 1027), (2419, 1029), (2420, 1031), (2421, 1033), (2422, 1035), (2424, 249), (2425, 995), (2426, 999), (2427, 1003), (2428, 1019), (2429, 1037), (2430, 1039), (2467, 251), (2468, 253), (2469, 245), (2472, 241), (2473, 243), (2474, 247), (2475, 255), (2513, 353), (2514, 357), (2521, 316), (2516, 485), (2534, 458), (1004, 305), (1026, 311), (1038, 335), (1039, 337), (1059, 377), (1559, 457), (1561, 463), (1562, 467), (1564, 489), (1565, 491), (1566, 493), (1567, 495), (1568, 497), (1569, 499), (1570, 501), (1571, 503), (1572, 505), (1575, 529), (2343, 455), (2502, 435), (2503, 437), (2504, 439), (2505, 441), (2506, 443), (2507, 445), (2508, 447), (2509, 449), (2522, 451), (2333, 410), (2346, 0)],
  [(2244, 607), (1780, 549), (1806, 551), (1844, 561), (1846, 565), (2228, 0)],
  [(2244, 607), (1781, 549), (1807, 551), (1847, 561), (1849, 565), (2228, 0)],
  [(2244, 607), (1782, 549), (1808, 551), (1850, 561), (1852, 565), (2228, 0)],
  [(2501, 583), (1779, 549), (1822, 561), (1833, 585), (1834, 587), (1835, 589), (1836, 591), (1837, 593), (1838, 595), (1839, 597), (1840, 599), (1841, 601), (1842, 603), (2196, 0)],
  [(2244, 607), (2501, 583), (2539, 553), (443, 163), (472, 165), (489, 167), (529, 171), (544, 183), (545, 185), (555, 223), (2483, 565), (2536, 555), (2537, 557), (2538, 559), (2214, 580), (1819, 551), (1861, 561), (2228, 0)],
  [(2501, 583), (1779, 553), (1783, 561), (1795, 585), (1796, 587), (1797, 589), (1798, 591), (1799, 593), (1800, 595), (1801, 597), (1802, 599), (1803, 601), (1804, 603), (2195, 0)],
  [(2501, 583), (1854, 561), (2489, 0)]
]

def hintsAtPart15 : Array (List (ℕ × ℕ)) := #[
  [(2501, 583), (1855, 561), (2490, 0)],
  [(2501, 583), (1856, 561), (2491, 0)],
  [(2501, 583), (1857, 561), (2492, 0)],
  [(2501, 583), (1858, 561), (2493, 0)],
  [(2501, 583), (1859, 561), (2494, 0)],
  [(2501, 583), (2540, 578), (1860, 561), (2495, 0)],
  [(2541, 549), (2542, 567), (2543, 569), (2544, 571), (2545, 573), (2546, 575), (2547, 577), (2548, 0)],
  [(2244, 607), (2501, 583), (443, 163), (472, 165), (489, 167), (529, 171), (544, 183), (545, 185), (555, 223), (2549, 562), (1784, 549), (1823, 553), (1845, 555), (1848, 557), (1851, 559), (1874, 567), (1875, 569), (1876, 571), (1877, 573), (1878, 575), (1879, 577), (1880, 579), (1881, 581), (2214, 0)],
  [(2244, 607), (2501, 583), (1823, 553), (1845, 555), (1848, 557), (1851, 559), (1880, 579), (1881, 581), (444, 163), (473, 165), (490, 167), (530, 171), (558, 183), (559, 185), (569, 223), (2214, 0)],
  [(2244, 607), (2501, 583), (444, 163), (473, 165), (490, 167), (530, 171), (558, 183), (559, 185), (569, 223), (2551, 563), (2483, 565), (2539, 553), (2536, 555), (2537, 557), (2538, 559), (2214, 580), (1819, 551), (1861, 561), (2228, 0)],
  [(2501, 583), (2551, 563), (2552, 578), (1860, 561), (2495, 0)],
  [(1784, 563), (2541, 0)],
  [(2244, 607), (2501, 583), (2554, 549), (2539, 553), (2483, 565), (2536, 555), (2537, 557), (2538, 559), (2214, 580), (1819, 551), (1861, 561), (2228, 0)],
  [(2501, 583), (2555, 578), (1860, 561), (2495, 0)],
  [(2244, 607), (2501, 583), (2554, 549), (2556, 562), (1823, 553), (1845, 555), (1848, 557), (1851, 559), (1880, 579), (1881, 581), (2214, 0)],
  [(2246, 379), (2408, 355), (2409, 339), (2410, 341), (2411, 343), (2412, 345), (2413, 347), (2414, 349), (2415, 351), (2513, 353), (2554, 549), (1012, 307), (1037, 317), (1064, 319), (1079, 321), (1093, 323), (1107, 325), (1121, 335), (1122, 337), (1133, 375), (1134, 377), (2524, 225), (2550, 175), (2553, 177), (2238, 178), (445, 163), (474, 165), (491, 167), (531, 171), (572, 183), (573, 185), (583, 223), (2557, 0)],
  [(1874, 563), (2542, 0)],
  [(1875, 563), (2543, 0)],
  [(1876, 563), (2544, 0)],
  [(1877, 563), (2545, 0)]
]

def hintsAtPart16 : Array (List (ℕ × ℕ)) := #[
  [(1878, 563), (2546, 0)],
  [(1879, 563), (2547, 0)],
  [(2501, 583), (2554, 549), (1809, 551), (1863, 585), (1864, 587), (1865, 589), (1866, 591), (1867, 593), (1868, 595), (1869, 597), (1870, 599), (1871, 601), (1872, 603), (433, 161), (458, 163), (478, 165), (504, 167), (547, 175), (561, 177), (575, 179), (587, 183), (597, 185), (608, 187), (619, 189), (630, 191), (641, 193), (652, 195), (663, 197), (674, 199), (685, 201), (698, 227), (2197, 0)],
  [(2244, 607), (2501, 583), (2554, 549), (2559, 567), (2560, 569), (2561, 571), (2562, 573), (2563, 575), (2564, 577), (2539, 553), (2483, 565), (2536, 555), (2537, 557), (2538, 559), (2228, 550), (2213, 580), (1819, 0)],
  [(2501, 583), (2566, 578), (2495, 0)],
  [(2539, 553), (2567, 560), (2565, 0)],
  [(2501, 583), (2554, 549), (433, 161), (458, 163), (478, 165), (504, 167), (547, 175), (561, 177), (575, 179), (587, 183), (597, 185), (608, 187), (619, 189), (630, 191), (641, 193), (652, 195), (663, 197), (674, 199), (685, 201), (698, 227), (2568, 562), (1810, 551), (1823, 553), (1883, 585), (1884, 587), (1885, 589), (1886, 591), (1887, 593), (1888, 595), (1889, 597), (1890, 599), (1891, 601), (1892, 603), (2197, 0)],
  [(2501, 583), (2554, 549), (1810, 551), (1823, 553), (1883, 585), (1884, 587), (1885, 589), (1886, 591), (1887, 593), (1888, 595), (1889, 597), (1890, 599), (1891, 601), (1892, 603), (434, 161), (459, 163), (479, 165), (505, 167), (548, 175), (562, 177), (576, 179), (588, 183), (598, 185), (609, 187), (620, 189), (631, 191), (642, 193), (653, 195), (664, 197), (675, 199), (686, 201), (700, 227), (2197, 0)],
  [(2501, 583), (2554, 549), (434, 161), (459, 163), (479, 165), (505, 167), (548, 175), (562, 177), (576, 179), (588, 183), (598, 185), (609, 187), (620, 189), (631, 191), (642, 193), (653, 195), (664, 197), (675, 199), (686, 201), (700, 227), (2570, 563), (2539, 553), (2567, 560), (1809, 551), (1863, 585), (1864, 587), (1865, 589), (1866, 591), (1867, 593), (1868, 595), (1869, 597), (1870, 599), (1871, 601), (1872, 603), (2197, 0)],
  [(2501, 583), (2554, 549), (2539, 553), (2567, 560), (435, 161), (460, 163), (480, 165), (506, 167), (549, 175), (563, 177), (577, 179), (589, 183), (599, 185), (610, 187), (621, 189), (632, 191), (643, 193), (654, 195), (665, 197), (676, 199), (687, 201), (702, 227), (1809, 551), (1863, 585), (1864, 587), (1865, 589), (1866, 591), (1867, 593), (1868, 595), (1869, 597), (1870, 599), (1871, 601), (1872, 603), (2197, 0)],
  [(2501, 583), (2554, 549), (435, 161), (460, 163), (480, 165), (506, 167), (549, 175), (563, 177), (577, 179), (589, 183), (599, 185), (610, 187), (621, 189), (632, 191), (643, 193), (654, 195), (665, 197), (676, 199), (687, 201), (702, 227), (2572, 562), (1810, 551), (1823, 553), (1883, 585), (1884, 587), (1885, 589), (1886, 591), (1887, 593), (1888, 595), (1889, 597), (1890, 599), (1891, 601), (1892, 603), (2197, 0)],
  [(2501, 583), (2554, 549), (1810, 551), (1823, 553), (1883, 585), (1884, 587), (1885, 589), (1886, 591), (1887, 593), (1888, 595), (1889, 597), (1890, 599), (1891, 601), (1892, 603), (436, 161), (461, 163), (481, 165), (507, 167), (550, 175), (564, 177), (578, 179), (590, 183), (600, 185), (611, 187), (622, 189), (633, 191), (644, 193), (655, 195), (666, 197), (677, 199), (688, 201), (704, 227), (2197, 0)],
  [(2501, 583), (2554, 549), (436, 161), (461, 163), (481, 165), (507, 167), (550, 175), (564, 177), (578, 179), (590, 183), (600, 185), (611, 187), (622, 189), (633, 191), (644, 193), (655, 195), (666, 197), (677, 199), (688, 201), (704, 227), (2574, 563), (2539, 553), (2567, 560), (1809, 551), (1863, 585), (1864, 587), (1865, 589), (1866, 591), (1867, 593), (1868, 595), (1869, 597), (1870, 599), (1871, 601), (1872, 603), (2197, 0)],
  [(2501, 583), (2554, 549), (2539, 553), (2567, 560), (437, 161), (462, 163), (482, 165), (508, 167), (551, 175), (565, 177), (579, 179), (591, 183), (601, 185), (612, 187), (623, 189), (634, 191), (645, 193), (656, 195), (667, 197), (678, 199), (689, 201), (706, 227), (1809, 551), (1863, 585), (1864, 587), (1865, 589), (1866, 591), (1867, 593), (1868, 595), (1869, 597), (1870, 599), (1871, 601), (1872, 603), (2197, 0)],
  [(2501, 583), (2554, 549), (437, 161), (462, 163), (482, 165), (508, 167), (551, 175), (565, 177), (579, 179), (591, 183), (601, 185), (612, 187), (623, 189), (634, 191), (645, 193), (656, 195), (667, 197), (678, 199), (689, 201), (706, 227), (2576, 562), (1810, 551), (1823, 553), (1883, 585), (1884, 587), (1885, 589), (1886, 591), (1887, 593), (1888, 595), (1889, 597), (1890, 599), (1891, 601), (1892, 603), (2197, 0)],
  [(2501, 583), (2554, 549), (1810, 551), (1823, 553), (1883, 585), (1884, 587), (1885, 589), (1886, 591), (1887, 593), (1888, 595), (1889, 597), (1890, 599), (1891, 601), (1892, 603), (438, 161), (463, 163), (483, 165), (509, 167), (552, 175), (566, 177), (580, 179), (592, 183), (602, 185), (613, 187), (624, 189), (635, 191), (646, 193), (657, 195), (668, 197), (679, 199), (690, 201), (708, 227), (2197, 0)],
  [(2501, 583), (2554, 549), (438, 161), (463, 163), (483, 165), (509, 167), (552, 175), (566, 177), (580, 179), (592, 183), (602, 185), (613, 187), (624, 189), (635, 191), (646, 193), (657, 195), (668, 197), (679, 199), (690, 201), (708, 227), (2578, 563), (2539, 553), (2567, 560), (1809, 551), (1863, 585), (1864, 587), (1865, 589), (1866, 591), (1867, 593), (1868, 595), (1869, 597), (1870, 599), (1871, 601), (1872, 603), (2197, 0)],
  [(1853, 561), (2567, 0)],
  [(2501, 583), (2554, 549), (464, 163), (484, 165), (510, 167), (553, 175), (567, 177), (581, 179), (593, 183), (603, 185), (614, 187), (625, 189), (636, 191), (647, 193), (658, 195), (669, 197), (680, 199), (691, 201), (710, 227), (2539, 553), (2567, 560), (1809, 551), (1863, 585), (1864, 587), (1865, 589), (1866, 591), (1867, 593), (1868, 595), (1869, 597), (1870, 599), (1871, 601), (1872, 603), (2197, 0)],
  [(2244, 607), (2501, 583), (2554, 549), (2559, 567), (2560, 569), (2561, 571), (2562, 573), (2563, 575), (2564, 577), (2569, 207), (2571, 209), (2573, 211), (2575, 213), (2577, 215), (2579, 217), (2539, 553), (2567, 560), (2580, 565), (2581, 219), (1809, 551), (1860, 579), (1861, 581), (1863, 585), (1864, 587), (1865, 589), (1866, 591), (1867, 593), (1868, 595), (1869, 597), (1870, 599), (1871, 601), (1872, 603), (2548, 175), (2553, 177), (2247, 227), (2198, 222), (616, 187), (627, 189), (638, 191), (649, 193), (660, 195), (671, 197), (682, 199), (693, 201), (2197, 0)]
]

def hintsAtPart17 : Array (List (ℕ × ℕ)) := #[
  [(2559, 567), (2560, 569), (2561, 571), (2562, 573), (2563, 575), (2564, 577), (474, 165), (531, 171), (572, 183), (573, 185), (575, 207), (576, 209), (577, 211), (578, 213), (579, 215), (580, 217), (581, 219), (583, 223), (2556, 0)],
  [(2244, 607), (2501, 583), (2554, 549), (2559, 567), (2560, 569), (2561, 571), (2562, 573), (2563, 575), (2564, 577), (2569, 207), (2571, 209), (2573, 211), (2575, 213), (2577, 215), (2579, 217), (2539, 553), (2567, 560), (2580, 565), (2581, 219), (2583, 179), (1809, 551), (1860, 579), (1861, 581), (2548, 175), (2553, 177), (2582, 182), (2198, 222), (595, 0)],
  [(1573, 459), (1616, 481), (1628, 483), (1649, 485), (1671, 487), (1749, 511), (1750, 513), (1751, 515), (1752, 517), (1753, 519), (1754, 521), (1755, 523), (1756, 525), (1757, 527), (2222, 0)],
  [(2245, 531), (2408, 355), (2409, 339), (2410, 341), (2411, 343), (2412, 345), (2413, 347), (2414, 349), (2415, 351), (2416, 1041), (2466, 279), (2513, 353), (2514, 357), (2554, 549), (2559, 567), (2560, 569), (2561, 571), (2562, 573), (2563, 575), (2564, 577), (2569, 207), (2571, 209), (2573, 211), (2575, 213), (2577, 215), (2579, 217), (2581, 219), (2584, 166), (2548, 175), (2553, 177), (2558, 333), (491, 179), (492, 183), (494, 187), (495, 189), (496, 191), (497, 193), (498, 195), (499, 197), (500, 199), (501, 201), (502, 203), (512, 223), (513, 227), (2521, 316), (2398, 485), (1011, 307), (1033, 319), (1034, 321), (1035, 323), (1036, 325), (1050, 359), (1051, 361), (1052, 363), (1053, 365), (1054, 367), (1055, 369), (1056, 371), (1057, 373), (1058, 375), (2585, 507), (2535, 508), (1574, 459), (1593, 477), (1605, 479), (1617, 481), (1629, 483), (1672, 487), (1676, 489), (1684, 491), (1692, 493), (1700, 495), (1708, 497), (1716, 499), (1724, 501), (1732, 503), (1740, 505), (2224, 0)],
  [(2513, 353), (469, 167), (470, 169), (471, 171), (472, 175), (473, 177), (474, 179), (475, 183), (476, 185), (478, 207), (479, 209), (480, 211), (481, 213), (482, 215), (483, 217), (484, 219), (486, 223), (2512, 0)],
  [(2244, 607), (2501, 583), (2554, 549), (2559, 567), (2560, 569), (2561, 571), (2562, 573), (2563, 575), (2564, 577), (2569, 207), (2571, 209), (2573, 211), (2575, 213), (2577, 215), (2579, 217), (2539, 553), (2567, 560), (2580, 565), (2581, 219), (2587, 165), (1809, 551), (1860, 579), (1861, 581), (2548, 175), (2553, 177), (2586, 184), (493, 167), (573, 179), (605, 223), (2198, 0)],
  [(2244, 607), (2246, 379), (2408, 355), (2409, 339), (2410, 341), (2411, 343), (2412, 345), (2413, 347), (2414, 349), (2415, 351), (2501, 583), (2513, 353), (2554, 549), (2559, 567), (2560, 569), (2561, 571), (2562, 573), (2563, 575), (2564, 577), (2569, 207), (2571, 209), (2573, 211), (2575, 213), (2577, 215), (2579, 217), (2539, 553), (2567, 560), (2581, 219), (2588, 162), (1774, 543), (1809, 551), (1860, 579), (1861, 581), (2548, 175), (2553, 177), (2558, 333), (441, 165), (442, 167), (445, 179), (446, 183), (447, 185), (466, 223), (2521, 316), (1011, 307), (1034, 321), (1035, 323), (1036, 325), (2227, 0)],
  [(2501, 583), (2554, 549), (2539, 553), (2567, 560), (2589, 220), (1809, 551), (1863, 585), (1864, 587), (1865, 589), (1866, 591), (1867, 593), (1868, 595), (1869, 597), (1870, 599), (1871, 601), (1872, 603), (465, 163), (485, 165), (511, 167), (554, 175), (568, 177), (582, 179), (594, 183), (604, 185), (615, 187), (626, 189), (637, 191), (648, 193), (659, 195), (670, 197), (681, 199), (692, 201), (712, 227), (2197, 0)],
  [(2424, 249), (2442, 283), (2443, 285), (2444, 287), (2445, 289), (2446, 291), (2447, 293), (2448, 295), (2449, 297), (2450, 299), (2469, 245), (2471, 233), (2474, 247), (2554, 549), (2539, 553), (2567, 560), (2590, 160), (1772, 541), (1809, 551), (1864, 587), (1865, 589), (1866, 591), (1867, 593), (1868, 595), (1869, 597), (1870, 599), (1871, 601), (1872, 603), (413, 163), (414, 165), (415, 167), (418, 175), (419, 177), (420, 179), (421, 183), (422, 185), (423, 187), (424, 189), (425, 191), (426, 193), (427, 195), (428, 197), (429, 199), (430, 201), (431, 203), (440, 227), (2242, 0)],
  [(2501, 583), (2554, 549), (2539, 553), (2567, 560), (2591, 204), (1809, 551), (1863, 585), (1864, 587), (1865, 589), (1866, 591), (1867, 593), (1868, 595), (1869, 597), (1870, 599), (1871, 601), (1872, 603), (432, 161), (457, 163), (477, 165), (503, 167), (546, 175), (560, 177), (574, 179), (586, 183), (596, 185), (607, 187), (618, 189), (629, 191), (640, 193), (651, 195), (662, 197), (673, 199), (684, 201), (696, 227), (2197, 0)],
  [(2245, 531), (1574, 459), (1593, 477), (1605, 479), (1617, 481), (1629, 483), (1650, 485), (1672, 487), (1676, 489), (1684, 491), (1692, 493), (1700, 495), (1708, 497), (1716, 499), (1724, 501), (1732, 503), (1740, 505), (1748, 507), (2224, 0)],
  [(1573, 459), (1616, 481), (1628, 483), (1649, 485), (1671, 487), (1749, 511), (1750, 513), (1751, 515), (1752, 517), (1753, 519), (1754, 521), (1755, 523), (1756, 525), (1757, 527), (2222, 0)],
  [(2593, 509), (2594, 507), (2535, 0)],
  [(2595, 332), (1012, 0)],
  [(2595, 332), (1031, 0)],
  [(2595, 332), (1037, 0)],
  [(2595, 332), (1064, 0)],
  [(2595, 332), (1079, 0)],
  [(2595, 332), (1093, 0)],
  [(2595, 332), (1107, 0)]
]

def hintsAtPart18 : Array (List (ℕ × ℕ)) := #[
  [(2595, 332), (1121, 0)],
  [(2595, 332), (1122, 0)],
  [(2595, 332), (1133, 0)],
  [(2595, 332), (1134, 0)],
  [(2595, 332), (2524, 0)],
  [(2246, 379), (2408, 355), (2409, 339), (2410, 341), (2411, 343), (2412, 345), (2413, 347), (2414, 349), (2415, 351), (2441, 31), (2451, 21), (2465, 17), (2513, 353), (2596, 307), (2597, 311), (2598, 317), (2599, 319), (2600, 321), (2601, 323), (2602, 325), (2603, 335), (2604, 337), (2607, 225), (0, 5), (29, 11), (30, 13), (31, 15), (33, 19), (40, 33), (41, 35), (42, 37), (43, 39), (44, 41), (45, 43), (46, 45), (47, 47), (48, 49), (49, 51), (60, 75), (382, 161), (388, 175), (389, 177), (390, 179), (401, 205), (402, 207), (403, 209), (404, 211), (405, 213), (406, 215), (407, 217), (408, 219), (409, 221), (410, 223), (2239, 0)],
  [(2377, 1061), (2387, 1021), (2388, 1001), (2389, 1017), (2416, 1041), (2423, 996), (2427, 1003), (2451, 21), (2455, 55), (2456, 57), (2457, 59), (2458, 61), (2459, 63), (2460, 65), (2461, 67), (2462, 69), (2465, 17), (2501, 583), (2554, 549), (2607, 225), (2539, 553), (2567, 560), (2592, 158), (1770, 539), (1772, 541), (1809, 551), (1863, 585), (1864, 587), (1865, 589), (1866, 591), (1867, 593), (1868, 595), (1869, 597), (1870, 599), (1871, 601), (1872, 603), (383, 163), (384, 165), (385, 167), (388, 175), (389, 177), (390, 179), (412, 227), (2608, 9), (2276, 11), (2320, 0)],
  [(2609, 562), (1771, 0)],
  [(2609, 562), (1773, 0)],
  [(2609, 562), (1810, 0)],
  [(2609, 562), (1823, 0)],
  [(2609, 562), (1883, 0)],
  [(2609, 562), (1884, 0)],
  [(2609, 562), (1885, 0)],
  [(2609, 562), (1886, 0)],
  [(2609, 562), (1887, 0)],
  [(2609, 562), (1888, 0)],
  [(2609, 562), (1889, 0)],
  [(2609, 562), (1890, 0)],
  [(2609, 562), (1891, 0)]
]

def hintsAtPart19 : Array (List (ℕ × ℕ)) := #[
  [(2609, 562), (1892, 0)],
  [(2377, 1061), (2387, 1021), (2388, 1001), (2389, 1017), (2416, 1041), (2423, 996), (2427, 1003), (2451, 21), (2455, 55), (2456, 57), (2457, 59), (2458, 61), (2459, 63), (2460, 65), (2461, 67), (2462, 69), (2465, 17), (2501, 583), (2554, 549), (2607, 225), (2610, 539), (2611, 541), (2612, 551), (2613, 553), (2614, 585), (2615, 587), (2616, 589), (2617, 591), (2618, 593), (2619, 595), (2620, 597), (2621, 599), (2622, 601), (2623, 603), (383, 163), (384, 165), (385, 167), (388, 175), (389, 177), (390, 179), (412, 227), (2608, 9), (2276, 11), (2320, 0)],
  [(2501, 583), (2554, 549), (2607, 225), (2612, 551), (2613, 553), (2614, 585), (2615, 587), (2616, 589), (2617, 591), (2618, 593), (2619, 595), (2620, 597), (2621, 599), (2622, 601), (2623, 603), (2624, 159), (464, 163), (484, 165), (510, 167), (593, 183), (603, 185), (614, 187), (625, 189), (636, 191), (647, 193), (658, 195), (669, 197), (680, 199), (691, 201), (710, 227), (2197, 0)],
  [(2246, 379), (2408, 355), (2409, 339), (2410, 341), (2411, 343), (2412, 345), (2413, 347), (2414, 349), (2415, 351), (2501, 583), (2513, 353), (2554, 549), (2596, 307), (2598, 317), (2599, 319), (2600, 321), (2601, 323), (2602, 325), (2603, 335), (2604, 337), (2605, 375), (2606, 377), (2607, 225), (2609, 562), (2612, 551), (2613, 553), (2614, 585), (2615, 587), (2616, 589), (2617, 591), (2618, 593), (2619, 595), (2620, 597), (2621, 599), (2622, 601), (2623, 603), (2624, 159), (2625, 219), (2569, 207), (2570, 209), (2573, 211), (2574, 213), (2577, 215), (2578, 217), (2238, 220), (465, 163), (485, 165), (511, 167), (594, 183), (604, 185), (615, 187), (626, 189), (637, 191), (648, 193), (659, 195), (670, 197), (681, 199), (692, 201), (712, 227), (2197, 0)],
  [(2554, 549), (2559, 567), (2560, 569), (2561, 571), (2562, 573), (2563, 575), (2564, 577), (2607, 225), (2609, 562), (2624, 159), (561, 207), (562, 209), (563, 211), (564, 213), (565, 215), (566, 217), (567, 219), (568, 221), (2551, 0)],
  [(2607, 225), (2624, 159), (547, 207), (548, 209), (549, 211), (550, 213), (551, 215), (552, 217), (553, 219), (554, 221), (2550, 0)],
  [(2559, 567), (2560, 569), (2561, 571), (2562, 573), (2563, 575), (2564, 577), (2595, 332), (2607, 225), (2609, 562), (2624, 159), (2627, 177), (2628, 175), (2569, 207), (2570, 209), (2573, 211), (2574, 213), (2577, 215), (2578, 217), (2626, 178), (581, 219), (582, 221), (2558, 0)],
  [(2501, 583), (2554, 549), (2607, 225), (2612, 551), (2613, 553), (2614, 585), (2615, 587), (2616, 589), (2617, 591), (2618, 593), (2619, 595), (2620, 597), (2621, 599), (2622, 601), (2623, 603), (2624, 159), (2629, 204), (457, 163), (477, 165), (503, 167), (546, 175), (560, 177), (574, 179), (586, 183), (596, 185), (607, 187), (618, 189), (629, 191), (640, 193), (651, 195), (662, 197), (673, 199), (684, 201), (696, 227), (2197, 0)],
  [(2630, 160), (413, 0)],
  [(2630, 160), (414, 0)],
  [(2630, 160), (415, 0)],
  [(2630, 160), (418, 0)],
  [(2630, 160), (419, 0)],
  [(2630, 160), (420, 0)],
  [(2630, 160), (421, 0)],
  [(2630, 160), (422, 0)],
  [(2630, 160), (423, 0)],
  [(2630, 160), (424, 0)],
  [(2630, 160), (425, 0)],
  [(2630, 160), (426, 0)]
]

def hintsAtPart20 : Array (List (ℕ × ℕ)) := #[
  [(2630, 160), (427, 0)],
  [(2630, 160), (428, 0)],
  [(2630, 160), (429, 0)],
  [(2630, 160), (430, 0)],
  [(2630, 160), (431, 0)],
  [(2630, 160), (432, 0)],
  [(2630, 160), (440, 0)],
  [(2424, 249), (2442, 283), (2443, 285), (2444, 287), (2445, 289), (2446, 291), (2447, 293), (2448, 295), (2449, 297), (2450, 299), (2469, 245), (2471, 233), (2474, 247), (2554, 549), (2607, 225), (2611, 541), (2612, 551), (2613, 553), (2615, 587), (2616, 589), (2617, 591), (2618, 593), (2619, 595), (2620, 597), (2621, 599), (2622, 601), (2623, 603), (2624, 159), (2631, 163), (2632, 165), (2633, 167), (2634, 175), (2635, 177), (2636, 179), (2637, 183), (2638, 185), (2639, 187), (2640, 189), (2641, 191), (2642, 193), (2643, 195), (2644, 197), (2645, 199), (2646, 201), (2647, 203), (2648, 205), (2649, 227), (2242, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 2443 then (if i < 2343 then (if i < 2283 then (if i < 2263 then hintsAtPart0[i-2243]?.getD [] else hintsAtPart1[i-2263]?.getD []) else (if i < 2303 then hintsAtPart2[i-2283]?.getD [] else (if i < 2323 then hintsAtPart3[i-2303]?.getD [] else hintsAtPart4[i-2323]?.getD []))) else (if i < 2383 then (if i < 2363 then hintsAtPart5[i-2343]?.getD [] else hintsAtPart6[i-2363]?.getD []) else (if i < 2403 then hintsAtPart7[i-2383]?.getD [] else (if i < 2423 then hintsAtPart8[i-2403]?.getD [] else hintsAtPart9[i-2423]?.getD [])))) else (if i < 2543 then (if i < 2483 then (if i < 2463 then hintsAtPart10[i-2443]?.getD [] else hintsAtPart11[i-2463]?.getD []) else (if i < 2503 then hintsAtPart12[i-2483]?.getD [] else (if i < 2523 then hintsAtPart13[i-2503]?.getD [] else hintsAtPart14[i-2523]?.getD []))) else (if i < 2603 then (if i < 2563 then hintsAtPart15[i-2543]?.getD [] else (if i < 2583 then hintsAtPart16[i-2563]?.getD [] else hintsAtPart17[i-2583]?.getD [])) else (if i < 2623 then hintsAtPart18[i-2603]?.getD [] else (if i < 2643 then hintsAtPart19[i-2623]?.getD [] else hintsAtPart20[i-2643]?.getD [])))))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (2243+i)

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
theorem allSeedsChunk640 : (List.range' 640 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk656 : (List.range' 656 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk672 : (List.range' 672 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk688 : (List.range' 688 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk704 : (List.range' 704 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk720 : (List.range' 720 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk736 : (List.range' 736 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk752 : (List.range' 752 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk768 : (List.range' 768 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk784 : (List.range' 784 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk800 : (List.range' 800 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk816 : (List.range' 816 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk832 : (List.range' 832 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk848 : (List.range' 848 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk864 : (List.range' 864 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk880 : (List.range' 880 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk896 : (List.range' 896 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk912 : (List.range' 912 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk928 : (List.range' 928 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk944 : (List.range' 944 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk960 : (List.range' 960 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk976 : (List.range' 976 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk992 : (List.range' 992 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1008 : (List.range' 1008 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1024 : (List.range' 1024 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1040 : (List.range' 1040 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1056 : (List.range' 1056 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1072 : (List.range' 1072 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1088 : (List.range' 1088 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1104 : (List.range' 1104 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1120 : (List.range' 1120 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1136 : (List.range' 1136 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1152 : (List.range' 1152 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1168 : (List.range' 1168 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1184 : (List.range' 1184 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1200 : (List.range' 1200 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1216 : (List.range' 1216 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1232 : (List.range' 1232 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1248 : (List.range' 1248 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1264 : (List.range' 1264 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1280 : (List.range' 1280 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1296 : (List.range' 1296 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1312 : (List.range' 1312 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1328 : (List.range' 1328 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1344 : (List.range' 1344 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1360 : (List.range' 1360 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1376 : (List.range' 1376 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1392 : (List.range' 1392 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1408 : (List.range' 1408 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1424 : (List.range' 1424 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1440 : (List.range' 1440 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1456 : (List.range' 1456 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1472 : (List.range' 1472 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1488 : (List.range' 1488 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1504 : (List.range' 1504 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1520 : (List.range' 1520 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1536 : (List.range' 1536 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1552 : (List.range' 1552 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1568 : (List.range' 1568 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1584 : (List.range' 1584 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1600 : (List.range' 1600 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1616 : (List.range' 1616 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1632 : (List.range' 1632 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1648 : (List.range' 1648 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1664 : (List.range' 1664 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1680 : (List.range' 1680 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1696 : (List.range' 1696 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1712 : (List.range' 1712 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1728 : (List.range' 1728 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1744 : (List.range' 1744 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1760 : (List.range' 1760 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1776 : (List.range' 1776 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1792 : (List.range' 1792 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1808 : (List.range' 1808 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1824 : (List.range' 1824 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1840 : (List.range' 1840 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1856 : (List.range' 1856 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1872 : (List.range' 1872 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1888 : (List.range' 1888 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1904 : (List.range' 1904 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1920 : (List.range' 1920 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1936 : (List.range' 1936 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1952 : (List.range' 1952 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1968 : (List.range' 1968 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk1984 : (List.range' 1984 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2000 : (List.range' 2000 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2016 : (List.range' 2016 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2032 : (List.range' 2032 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2048 : (List.range' 2048 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2064 : (List.range' 2064 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2080 : (List.range' 2080 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2096 : (List.range' 2096 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2112 : (List.range' 2112 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2128 : (List.range' 2128 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2144 : (List.range' 2144 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2160 : (List.range' 2160 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2176 : (List.range' 2176 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2192 : (List.range' 2192 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2208 : (List.range' 2208 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2224 : (List.range' 2224 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk2240 : (List.range' 2240 3).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 2243) : testSeed i = true := by
  have partition : List.range 2243 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 16) ++ (List.range' 624 16) ++ (List.range' 640 16) ++ (List.range' 656 16) ++ (List.range' 672 16) ++ (List.range' 688 16) ++ (List.range' 704 16) ++ (List.range' 720 16) ++ (List.range' 736 16) ++ (List.range' 752 16) ++ (List.range' 768 16) ++ (List.range' 784 16) ++ (List.range' 800 16) ++ (List.range' 816 16) ++ (List.range' 832 16) ++ (List.range' 848 16) ++ (List.range' 864 16) ++ (List.range' 880 16) ++ (List.range' 896 16) ++ (List.range' 912 16) ++ (List.range' 928 16) ++ (List.range' 944 16) ++ (List.range' 960 16) ++ (List.range' 976 16) ++ (List.range' 992 16) ++ (List.range' 1008 16) ++ (List.range' 1024 16) ++ (List.range' 1040 16) ++ (List.range' 1056 16) ++ (List.range' 1072 16) ++ (List.range' 1088 16) ++ (List.range' 1104 16) ++ (List.range' 1120 16) ++ (List.range' 1136 16) ++ (List.range' 1152 16) ++ (List.range' 1168 16) ++ (List.range' 1184 16) ++ (List.range' 1200 16) ++ (List.range' 1216 16) ++ (List.range' 1232 16) ++ (List.range' 1248 16) ++ (List.range' 1264 16) ++ (List.range' 1280 16) ++ (List.range' 1296 16) ++ (List.range' 1312 16) ++ (List.range' 1328 16) ++ (List.range' 1344 16) ++ (List.range' 1360 16) ++ (List.range' 1376 16) ++ (List.range' 1392 16) ++ (List.range' 1408 16) ++ (List.range' 1424 16) ++ (List.range' 1440 16) ++ (List.range' 1456 16) ++ (List.range' 1472 16) ++ (List.range' 1488 16) ++ (List.range' 1504 16) ++ (List.range' 1520 16) ++ (List.range' 1536 16) ++ (List.range' 1552 16) ++ (List.range' 1568 16) ++ (List.range' 1584 16) ++ (List.range' 1600 16) ++ (List.range' 1616 16) ++ (List.range' 1632 16) ++ (List.range' 1648 16) ++ (List.range' 1664 16) ++ (List.range' 1680 16) ++ (List.range' 1696 16) ++ (List.range' 1712 16) ++ (List.range' 1728 16) ++ (List.range' 1744 16) ++ (List.range' 1760 16) ++ (List.range' 1776 16) ++ (List.range' 1792 16) ++ (List.range' 1808 16) ++ (List.range' 1824 16) ++ (List.range' 1840 16) ++ (List.range' 1856 16) ++ (List.range' 1872 16) ++ (List.range' 1888 16) ++ (List.range' 1904 16) ++ (List.range' 1920 16) ++ (List.range' 1936 16) ++ (List.range' 1952 16) ++ (List.range' 1968 16) ++ (List.range' 1984 16) ++ (List.range' 2000 16) ++ (List.range' 2016 16) ++ (List.range' 2032 16) ++ (List.range' 2048 16) ++ (List.range' 2064 16) ++ (List.range' 2080 16) ++ (List.range' 2096 16) ++ (List.range' 2112 16) ++ (List.range' 2128 16) ++ (List.range' 2144 16) ++ (List.range' 2160 16) ++ (List.range' 2176 16) ++ (List.range' 2192 16) ++ (List.range' 2208 16) ++ (List.range' 2224 16) ++ (List.range' 2240 3) := by decide +kernel
  have all : (List.range 2243).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576, allSeedsChunk592, allSeedsChunk608, allSeedsChunk624, allSeedsChunk640, allSeedsChunk656, allSeedsChunk672, allSeedsChunk688, allSeedsChunk704, allSeedsChunk720, allSeedsChunk736, allSeedsChunk752, allSeedsChunk768, allSeedsChunk784, allSeedsChunk800, allSeedsChunk816, allSeedsChunk832, allSeedsChunk848, allSeedsChunk864, allSeedsChunk880, allSeedsChunk896, allSeedsChunk912, allSeedsChunk928, allSeedsChunk944, allSeedsChunk960, allSeedsChunk976, allSeedsChunk992, allSeedsChunk1008, allSeedsChunk1024, allSeedsChunk1040, allSeedsChunk1056, allSeedsChunk1072, allSeedsChunk1088, allSeedsChunk1104, allSeedsChunk1120, allSeedsChunk1136, allSeedsChunk1152, allSeedsChunk1168, allSeedsChunk1184, allSeedsChunk1200, allSeedsChunk1216, allSeedsChunk1232, allSeedsChunk1248, allSeedsChunk1264, allSeedsChunk1280, allSeedsChunk1296, allSeedsChunk1312, allSeedsChunk1328, allSeedsChunk1344, allSeedsChunk1360, allSeedsChunk1376, allSeedsChunk1392, allSeedsChunk1408, allSeedsChunk1424, allSeedsChunk1440, allSeedsChunk1456, allSeedsChunk1472, allSeedsChunk1488, allSeedsChunk1504, allSeedsChunk1520, allSeedsChunk1536, allSeedsChunk1552, allSeedsChunk1568, allSeedsChunk1584, allSeedsChunk1600, allSeedsChunk1616, allSeedsChunk1632, allSeedsChunk1648, allSeedsChunk1664, allSeedsChunk1680, allSeedsChunk1696, allSeedsChunk1712, allSeedsChunk1728, allSeedsChunk1744, allSeedsChunk1760, allSeedsChunk1776, allSeedsChunk1792, allSeedsChunk1808, allSeedsChunk1824, allSeedsChunk1840, allSeedsChunk1856, allSeedsChunk1872, allSeedsChunk1888, allSeedsChunk1904, allSeedsChunk1920, allSeedsChunk1936, allSeedsChunk1952, allSeedsChunk1968, allSeedsChunk1984, allSeedsChunk2000, allSeedsChunk2016, allSeedsChunk2032, allSeedsChunk2048, allSeedsChunk2064, allSeedsChunk2080, allSeedsChunk2096, allSeedsChunk2112, allSeedsChunk2128, allSeedsChunk2144, allSeedsChunk2160, allSeedsChunk2176, allSeedsChunk2192, allSeedsChunk2208, allSeedsChunk2224, allSeedsChunk2240]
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
theorem allRupChunk180 : (List.range' 180 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk192 : (List.range' 192 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk204 : (List.range' 204 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk216 : (List.range' 216 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk228 : (List.range' 228 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk240 : (List.range' 240 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk252 : (List.range' 252 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk264 : (List.range' 264 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk276 : (List.range' 276 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk288 : (List.range' 288 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk300 : (List.range' 300 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk312 : (List.range' 312 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk324 : (List.range' 324 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk336 : (List.range' 336 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk348 : (List.range' 348 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk360 : (List.range' 360 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk372 : (List.range' 372 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk384 : (List.range' 384 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk396 : (List.range' 396 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 408) : testRup i = true := by
  have partition : List.range 408 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 12) ++ (List.range' 156 12) ++ (List.range' 168 12) ++ (List.range' 180 12) ++ (List.range' 192 12) ++ (List.range' 204 12) ++ (List.range' 216 12) ++ (List.range' 228 12) ++ (List.range' 240 12) ++ (List.range' 252 12) ++ (List.range' 264 12) ++ (List.range' 276 12) ++ (List.range' 288 12) ++ (List.range' 300 12) ++ (List.range' 312 12) ++ (List.range' 324 12) ++ (List.range' 336 12) ++ (List.range' 348 12) ++ (List.range' 360 12) ++ (List.range' 372 12) ++ (List.range' 384 12) ++ (List.range' 396 12) := by decide +kernel
  have all : (List.range 408).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144, allRupChunk156, allRupChunk168, allRupChunk180, allRupChunk192, allRupChunk204, allRupChunk216, allRupChunk228, allRupChunk240, allRupChunk252, allRupChunk264, allRupChunk276, allRupChunk288, allRupChunk300, allRupChunk312, allRupChunk324, allRupChunk336, allRupChunk348, allRupChunk360, allRupChunk372, allRupChunk384, allRupChunk396]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 2243 2650 allSeeds
  · intro j lo hi
    have check := allRup (j-2243) (by omega)
    have e : 2243+(j-2243) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_31290_aux

theorem PEqualNP.Outside.L_lib_31290 :
    let N : List (List ℕ) := [[1, 3], [2, 8], [0, 14], [1, 4], [2, 5], [1, 6], [2, 7], [1, 2], [2, 9], [0, 10], [2, 11], [0, 12], [2, 13], [0, 2], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [1, 34], [0, 35], [1, 36], [0, 37], [0, 1]]
    ∀ M : List (List ℕ), M.length = 38 →
      (∀ v : ℕ, v < 38 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 38 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 17 ∧ q 0 = 34 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_31290_aux.verified M hM
