import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30686_aux
def base : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [4, 15], [5, 16], [6, 17], [7, 8], [8, 18], [9, 10], [10, 19], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [8, 9], [0, 10]]
def n : ℕ := 20
def s : ℕ := 7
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
  [3, 5],
  [3, 9],
  [3, 11],
  [3, 13],
  [3, 17],
  [3, 21],
  [3, 27],
  [3, 29],
  [3, 31],
  [3, 33],
  [3, 35],
  [5, 9],
  [5, 11],
  [5, 13],
  [5, 17],
  [5, 21],
  [5, 27],
  [5, 31],
  [5, 33],
  [5, 35]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [7, 9],
  [7, 13],
  [7, 17],
  [7, 21],
  [7, 33],
  [9, 11],
  [9, 17],
  [9, 27],
  [9, 31],
  [9, 35],
  [11, 13],
  [11, 17],
  [11, 21],
  [11, 27],
  [11, 33],
  [13, 17],
  [13, 27],
  [13, 31],
  [13, 35],
  [17, 27]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [17, 29],
  [17, 31],
  [17, 33],
  [17, 35],
  [21, 27],
  [21, 31],
  [21, 35],
  [27, 29],
  [27, 31],
  [27, 33],
  [27, 35],
  [31, 33],
  [33, 35],
  [41, 47],
  [41, 49],
  [41, 51],
  [41, 53],
  [41, 57],
  [41, 63],
  [41, 69]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [41, 71],
  [41, 73],
  [47, 49],
  [47, 53],
  [47, 57],
  [47, 63],
  [47, 69],
  [47, 73],
  [47, 79],
  [49, 51],
  [49, 55],
  [49, 59],
  [49, 65],
  [49, 71],
  [49, 75],
  [49, 77],
  [49, 79],
  [51, 53],
  [51, 57],
  [51, 63]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [51, 69],
  [51, 73],
  [53, 55],
  [53, 59],
  [53, 65],
  [53, 71],
  [53, 75],
  [53, 77],
  [53, 79],
  [55, 57],
  [55, 63],
  [55, 69],
  [55, 73],
  [57, 59],
  [57, 65],
  [57, 71],
  [57, 75],
  [57, 77],
  [57, 79],
  [59, 63]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [59, 69],
  [59, 73],
  [63, 65],
  [63, 71],
  [63, 75],
  [63, 77],
  [63, 79],
  [65, 69],
  [65, 73],
  [69, 71],
  [69, 75],
  [69, 77],
  [69, 79],
  [71, 73],
  [71, 79],
  [73, 75],
  [73, 77],
  [73, 79],
  [81, 83],
  [81, 89]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [81, 93],
  [81, 97],
  [81, 101],
  [81, 107],
  [81, 113],
  [83, 91],
  [83, 95],
  [83, 99],
  [83, 105],
  [83, 111],
  [83, 115],
  [83, 117],
  [83, 119],
  [89, 91],
  [89, 95],
  [89, 99],
  [89, 105],
  [89, 111],
  [89, 115],
  [89, 117]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [89, 119],
  [91, 93],
  [91, 97],
  [91, 101],
  [91, 103],
  [91, 107],
  [91, 113],
  [93, 95],
  [93, 99],
  [93, 105],
  [93, 111],
  [93, 115],
  [93, 117],
  [93, 119],
  [95, 97],
  [95, 101],
  [95, 103],
  [95, 107],
  [95, 113],
  [97, 99]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [97, 105],
  [97, 111],
  [97, 115],
  [97, 117],
  [97, 119],
  [99, 101],
  [99, 107],
  [99, 113],
  [101, 105],
  [101, 111],
  [101, 115],
  [101, 117],
  [101, 119],
  [103, 111],
  [103, 115],
  [103, 117],
  [105, 107],
  [105, 113],
  [107, 111],
  [107, 115]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [107, 117],
  [107, 119],
  [111, 113],
  [113, 115],
  [113, 117],
  [113, 119],
  [121, 123],
  [121, 133],
  [121, 137],
  [121, 141],
  [121, 143],
  [121, 147],
  [121, 153],
  [123, 125],
  [123, 131],
  [123, 135],
  [123, 139],
  [123, 145],
  [123, 149],
  [123, 155]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [123, 157],
  [123, 159],
  [125, 133],
  [125, 137],
  [125, 141],
  [125, 143],
  [125, 147],
  [125, 153],
  [131, 133],
  [131, 137],
  [131, 141],
  [131, 143],
  [131, 147],
  [131, 153],
  [133, 135],
  [133, 139],
  [133, 145],
  [133, 149],
  [133, 155],
  [133, 157]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [133, 159],
  [135, 137],
  [135, 141],
  [135, 143],
  [135, 147],
  [135, 153],
  [137, 139],
  [137, 145],
  [137, 149],
  [137, 155],
  [137, 157],
  [137, 159],
  [139, 141],
  [139, 143],
  [139, 147],
  [139, 153],
  [141, 145],
  [141, 149],
  [141, 155],
  [141, 157]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [141, 159],
  [143, 145],
  [143, 149],
  [143, 155],
  [143, 157],
  [143, 159],
  [145, 147],
  [145, 153],
  [147, 149],
  [147, 155],
  [147, 157],
  [147, 159],
  [149, 153],
  [153, 155],
  [153, 157],
  [153, 159],
  [201, 203],
  [201, 207],
  [201, 217],
  [201, 221]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [201, 223],
  [201, 227],
  [201, 231],
  [203, 205],
  [203, 209],
  [203, 215],
  [203, 219],
  [203, 221],
  [203, 225],
  [203, 229],
  [203, 233],
  [203, 237],
  [203, 239],
  [205, 207],
  [205, 215],
  [205, 217],
  [205, 221],
  [205, 223],
  [205, 227],
  [205, 231]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [205, 237],
  [207, 209],
  [207, 215],
  [207, 217],
  [207, 219],
  [207, 221],
  [207, 225],
  [207, 229],
  [207, 233],
  [207, 237],
  [207, 239],
  [209, 215],
  [209, 217],
  [209, 221],
  [209, 223],
  [209, 227],
  [209, 231],
  [209, 237],
  [215, 217],
  [215, 221]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [215, 223],
  [215, 227],
  [215, 229],
  [215, 231],
  [215, 233],
  [217, 219],
  [217, 225],
  [217, 229],
  [217, 231],
  [217, 233],
  [217, 237],
  [217, 239],
  [219, 221],
  [219, 223],
  [219, 227],
  [219, 231],
  [221, 223],
  [221, 225],
  [221, 227],
  [221, 229]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [221, 231],
  [221, 233],
  [221, 237],
  [221, 239],
  [223, 225],
  [223, 229],
  [223, 233],
  [223, 237],
  [223, 239],
  [225, 227],
  [225, 231],
  [227, 229],
  [227, 233],
  [227, 237],
  [227, 239],
  [229, 231],
  [229, 237],
  [231, 233],
  [231, 237],
  [231, 239]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [233, 237],
  [241, 243],
  [241, 247],
  [241, 251],
  [241, 261],
  [241, 267],
  [241, 271],
  [241, 275],
  [243, 247],
  [243, 251],
  [243, 259],
  [243, 261],
  [243, 265],
  [243, 267],
  [243, 271],
  [243, 275],
  [243, 277],
  [243, 279],
  [247, 259],
  [247, 261]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [247, 265],
  [247, 267],
  [247, 275],
  [247, 277],
  [247, 279],
  [251, 259],
  [251, 261],
  [251, 265],
  [251, 267],
  [251, 275],
  [251, 277],
  [251, 279],
  [259, 261],
  [259, 267],
  [259, 271],
  [259, 275],
  [261, 265],
  [261, 267],
  [261, 271],
  [261, 275]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [261, 277],
  [261, 279],
  [265, 267],
  [265, 271],
  [265, 275],
  [267, 271],
  [267, 275],
  [267, 277],
  [267, 279],
  [271, 275],
  [271, 277],
  [271, 279],
  [275, 277],
  [275, 279],
  [321, 323],
  [321, 327],
  [321, 331],
  [321, 335],
  [321, 345],
  [321, 347]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [321, 351],
  [321, 355],
  [321, 357],
  [323, 325],
  [323, 327],
  [323, 329],
  [323, 331],
  [323, 333],
  [323, 335],
  [323, 343],
  [323, 345],
  [323, 347],
  [323, 349],
  [323, 351],
  [323, 353],
  [323, 355],
  [323, 357],
  [323, 359],
  [325, 327],
  [325, 331]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [325, 335],
  [325, 345],
  [325, 347],
  [325, 351],
  [325, 355],
  [325, 357],
  [327, 329],
  [327, 333],
  [327, 335],
  [327, 343],
  [327, 345],
  [327, 347],
  [327, 349],
  [327, 353],
  [327, 355],
  [327, 357],
  [327, 359],
  [329, 331],
  [329, 335],
  [329, 345]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [329, 347],
  [329, 351],
  [329, 355],
  [329, 357],
  [331, 333],
  [331, 335],
  [331, 343],
  [331, 345],
  [331, 349],
  [331, 353],
  [331, 355],
  [331, 357],
  [331, 359],
  [333, 335],
  [333, 347],
  [333, 351],
  [333, 355],
  [333, 357],
  [335, 343],
  [335, 345]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [335, 347],
  [335, 349],
  [335, 351],
  [335, 353],
  [335, 355],
  [335, 359],
  [343, 347],
  [343, 351],
  [343, 355],
  [343, 357],
  [345, 347],
  [345, 351],
  [345, 355],
  [345, 357],
  [345, 359],
  [347, 355],
  [347, 357],
  [347, 359],
  [349, 351],
  [349, 355]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [349, 357],
  [351, 353],
  [351, 355],
  [351, 357],
  [351, 359],
  [353, 355],
  [353, 357],
  [355, 357],
  [355, 359],
  [357, 359],
  [405, 407],
  [405, 411],
  [405, 415],
  [405, 419],
  [405, 425],
  [405, 427],
  [405, 431],
  [405, 435],
  [405, 437],
  [405, 439]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [407, 409],
  [407, 413],
  [407, 417],
  [407, 423],
  [407, 425],
  [407, 429],
  [407, 433],
  [409, 411],
  [409, 415],
  [409, 419],
  [409, 425],
  [409, 427],
  [409, 431],
  [409, 435],
  [409, 437],
  [409, 439],
  [411, 413],
  [411, 417],
  [411, 423],
  [411, 425]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [411, 429],
  [411, 433],
  [413, 415],
  [413, 419],
  [413, 425],
  [413, 427],
  [413, 431],
  [413, 435],
  [413, 437],
  [413, 439],
  [415, 417],
  [415, 423],
  [415, 425],
  [415, 429],
  [415, 433],
  [417, 419],
  [417, 425],
  [417, 427],
  [417, 431],
  [417, 435]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [417, 437],
  [417, 439],
  [419, 423],
  [419, 425],
  [419, 429],
  [419, 433],
  [423, 425],
  [423, 427],
  [423, 431],
  [423, 435],
  [423, 437],
  [423, 439],
  [425, 427],
  [425, 429],
  [425, 431],
  [425, 433],
  [425, 435],
  [425, 437],
  [425, 439],
  [427, 429]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [427, 433],
  [427, 439],
  [429, 431],
  [429, 435],
  [429, 437],
  [429, 439],
  [431, 433],
  [433, 435],
  [433, 437],
  [433, 439],
  [487, 489],
  [487, 493],
  [487, 497],
  [487, 501],
  [487, 503],
  [487, 507],
  [487, 513],
  [489, 491],
  [489, 495],
  [489, 501]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [489, 503],
  [489, 507],
  [489, 509],
  [489, 511],
  [489, 515],
  [491, 493],
  [491, 497],
  [491, 501],
  [491, 503],
  [491, 507],
  [491, 513],
  [493, 495],
  [493, 501],
  [493, 503],
  [493, 507],
  [493, 509],
  [493, 511],
  [493, 515],
  [495, 497],
  [495, 501]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [495, 503],
  [495, 507],
  [495, 513],
  [497, 501],
  [497, 503],
  [497, 507],
  [497, 509],
  [497, 511],
  [497, 515],
  [501, 507],
  [501, 509],
  [501, 511],
  [501, 513],
  [501, 515],
  [501, 517],
  [503, 507],
  [503, 509],
  [503, 511],
  [503, 513],
  [503, 515]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [503, 517],
  [507, 509],
  [507, 513],
  [507, 515],
  [509, 513],
  [509, 515],
  [511, 513],
  [513, 515],
  [521, 529],
  [521, 531],
  [521, 533],
  [521, 535],
  [521, 537],
  [521, 541],
  [521, 543],
  [521, 545],
  [521, 549],
  [521, 551],
  [521, 553],
  [521, 555]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [521, 557],
  [529, 531],
  [529, 535],
  [529, 539],
  [529, 545],
  [529, 551],
  [529, 555],
  [529, 557],
  [529, 559],
  [531, 533],
  [531, 535],
  [531, 537],
  [531, 539],
  [531, 543],
  [531, 545],
  [531, 549],
  [531, 551],
  [531, 553],
  [531, 555],
  [531, 557]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [531, 559],
  [533, 535],
  [533, 539],
  [533, 545],
  [533, 551],
  [533, 555],
  [533, 557],
  [533, 559],
  [535, 543],
  [535, 545],
  [535, 549],
  [535, 551],
  [535, 553],
  [535, 555],
  [537, 551],
  [537, 555],
  [539, 543],
  [539, 545],
  [539, 549],
  [539, 551]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [539, 553],
  [539, 555],
  [543, 545],
  [543, 551],
  [543, 553],
  [543, 555],
  [543, 557],
  [543, 559],
  [545, 549],
  [545, 551],
  [545, 553],
  [545, 555],
  [545, 557],
  [545, 559],
  [549, 551],
  [549, 555],
  [549, 557],
  [549, 559],
  [551, 553],
  [551, 555]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [551, 557],
  [551, 559],
  [553, 555],
  [553, 557],
  [553, 559],
  [555, 557],
  [555, 559],
  [601, 603],
  [601, 605],
  [601, 613],
  [601, 615],
  [601, 617],
  [601, 619],
  [601, 621],
  [601, 623],
  [601, 625],
  [601, 627],
  [601, 629],
  [601, 633],
  [601, 635]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [601, 637],
  [601, 639],
  [603, 605],
  [603, 615],
  [603, 619],
  [603, 625],
  [603, 629],
  [603, 637],
  [603, 639],
  [605, 613],
  [605, 615],
  [605, 617],
  [605, 619],
  [605, 621],
  [605, 623],
  [605, 625],
  [605, 627],
  [605, 633],
  [605, 635],
  [605, 637]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [605, 639],
  [613, 615],
  [613, 619],
  [613, 625],
  [613, 629],
  [613, 637],
  [613, 639],
  [615, 617],
  [615, 621],
  [615, 623],
  [615, 627],
  [615, 629],
  [615, 633],
  [615, 635],
  [617, 619],
  [617, 625],
  [617, 629],
  [617, 635],
  [617, 637],
  [617, 639]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [619, 621],
  [619, 623],
  [619, 627],
  [619, 629],
  [619, 633],
  [619, 635],
  [621, 625],
  [621, 629],
  [621, 637],
  [621, 639],
  [623, 625],
  [623, 629],
  [623, 635],
  [623, 637],
  [623, 639],
  [625, 627],
  [625, 629],
  [625, 633],
  [625, 635],
  [627, 629]
]

def rowsAtPart39 : Array (List ℕ) := #[
  [627, 637],
  [627, 639],
  [629, 633],
  [629, 635],
  [629, 637],
  [629, 639],
  [633, 635],
  [633, 637],
  [633, 639],
  [635, 637],
  [635, 639],
  [681, 683],
  [681, 685],
  [681, 689],
  [681, 697],
  [681, 701],
  [681, 705],
  [681, 707],
  [681, 709],
  [681, 713]
]

def rowsAtPart40 : Array (List ℕ) := #[
  [683, 685],
  [683, 689],
  [683, 699],
  [683, 705],
  [683, 709],
  [683, 713],
  [683, 717],
  [683, 719],
  [685, 697],
  [685, 699],
  [685, 701],
  [685, 707],
  [685, 717],
  [685, 719],
  [689, 697],
  [689, 699],
  [689, 701],
  [689, 705],
  [689, 707],
  [689, 709]
]

def rowsAtPart41 : Array (List ℕ) := #[
  [689, 717],
  [689, 719],
  [697, 699],
  [697, 705],
  [697, 709],
  [697, 713],
  [697, 717],
  [697, 719],
  [699, 701],
  [699, 705],
  [699, 707],
  [699, 709],
  [699, 713],
  [701, 705],
  [701, 709],
  [701, 713],
  [701, 717],
  [701, 719],
  [705, 707],
  [705, 709]
]

def rowsAtPart42 : Array (List ℕ) := #[
  [705, 713],
  [705, 717],
  [705, 719],
  [707, 709],
  [707, 713],
  [707, 717],
  [707, 719],
  [709, 713],
  [709, 717],
  [709, 719],
  [713, 717],
  [713, 719],
  [82, 88, 90, 92, 94, 96, 100, 106, 110, 112, 114, 116],
  [322, 326, 330, 334, 344, 346, 350, 354, 356],
  [406, 410, 414, 418, 424, 426, 430, 434, 436, 438],
  [488, 492, 496, 500, 502, 506, 508, 512],
  [326, 330, 334, 346, 350, 354, 356, 404, 408, 412, 416, 422, 424, 428, 432, 438],
  [46, 48, 52, 56, 62, 68, 70, 72, 320, 322, 330, 334, 344, 354, 356, 358],
  [46, 48, 50, 52, 56, 62, 68, 70, 72, 320, 322, 334, 344, 354, 356, 358],
  [120, 124, 130, 134, 138, 144, 148, 154, 156, 158]
]

def rowsAtPart43 : Array (List ℕ) := #[
  [242, 246, 250, 260, 266, 270, 274],
  [40, 48, 52, 56, 62, 68, 72, 78, 322, 326, 330, 334, 344, 350, 354, 356],
  [82, 88, 92, 96, 100, 102, 106, 112],
  [40, 46, 50, 54, 58, 64, 70, 74, 76, 78],
  [274, 276, 320, 322, 324, 326, 328, 330, 332, 342, 344, 346, 348, 350, 352, 358],
  [204, 208, 222, 228, 232, 240, 242, 246, 250, 258, 260, 264, 266, 270, 276, 278],
  [242, 246, 250, 264, 266, 270, 274, 276, 320, 324, 328, 332, 342, 348, 352, 358],
  [214, 216, 236, 320, 322, 324, 326, 328, 330, 342, 344, 346, 348, 350, 352, 358],
  [530, 542, 550, 554, 680, 682, 688, 696, 698, 700, 704, 706, 708, 712, 716, 718],
  [520, 528, 530, 532, 534, 538, 544, 548, 550, 552, 554, 556, 558],
  [680, 684, 688, 698, 704, 708, 712, 716, 718],
  [40, 48, 52, 62, 68, 72, 242, 246, 250, 258, 260, 264, 270, 274, 276, 278],
  [80, 90, 94, 98, 104, 110, 114, 116, 118, 488, 492, 496, 500, 502, 506, 512],
  [520, 534, 538, 544, 548, 550, 554, 556, 558, 602, 612, 616, 620, 622, 626, 632],
  [600, 604, 614, 618, 624, 628, 634, 636, 638],
  [322, 330, 334, 346, 350, 354, 356, 520, 528, 532, 536, 542, 544, 548, 552, 558],
  [488, 492, 496, 500, 502, 508, 512],
  [326, 330, 334, 350, 354, 356, 358, 404, 408, 412, 416, 422, 424, 426, 428, 432],
  [4, 8, 12, 16, 20, 28, 32, 406, 410, 414, 418, 426, 430, 434, 436, 438],
  [200, 204, 208, 214, 216, 218, 220, 224, 228, 232, 236, 238]
]

def rowsAtPart44 : Array (List ℕ) := #[
  [2, 12, 16, 20, 26, 32, 520, 528, 530, 534, 538, 548, 550, 554, 556, 558],
  [2, 4, 8, 12, 16, 20, 28, 32],
  [406, 410, 418, 422, 426, 430, 434, 436, 438, 684, 688, 696, 700, 704, 708, 712],
  [530, 542, 548, 550, 554, 680, 682, 688, 696, 698, 700, 704, 706, 712, 716, 718],
  [520, 530, 534, 538, 544, 550, 554, 556, 558],
  [122, 132, 136, 140, 142, 146, 152, 520, 530, 534, 538, 544, 548, 554, 556, 558],
  [322, 334, 344, 346, 354, 356, 520, 528, 530, 532, 536, 542, 548, 550, 552, 558],
  [320, 342, 344, 358, 486, 488, 490, 492, 494, 496, 506, 508, 510, 512, 514, 516],
  [322, 326, 330, 334, 346, 350, 354, 356],
  [240, 242, 258, 260, 264, 266, 276, 278, 528, 530, 532, 542, 548, 550, 552, 554],
  [246, 250, 266, 270, 274, 276, 320, 322, 324, 328, 332, 342, 344, 348, 352, 358],
  [200, 204, 208, 214, 216, 218, 224, 228, 232, 236, 238],
  [2, 4, 8, 12, 16, 20, 26, 32, 80, 90, 94, 98, 110, 114, 116, 118],
  [2, 4, 6, 8, 10, 12, 26, 28, 30, 32, 240, 258, 260, 274, 276, 278],
  [2, 4, 6, 10, 26, 30, 34, 680, 688, 696, 698, 700, 708, 712, 716, 718],
  [200, 204, 208, 214, 218, 224, 228, 232, 236, 238],
  [202, 206, 216, 220, 222, 226, 230, 600, 604, 614, 618, 624, 628, 632, 636, 638],
  [520, 534, 538, 544, 550, 556, 558, 602, 612, 616, 620, 622, 626, 628, 632, 634],
  [528, 530, 542, 548, 550, 552, 554, 680, 682, 696, 698, 700, 704, 706, 716, 718],
  [520, 542, 548, 550, 602, 612, 614, 616, 618, 620, 624, 626, 632, 634, 636, 638]
]

def rowsAtPart45 : Array (List ℕ) := #[
  [520, 528, 530, 542, 544, 548, 550, 554, 682, 696, 698, 700, 706, 712, 716, 718],
  [486, 500, 502, 506, 508, 510, 600, 612, 614, 616, 618, 624, 632, 634, 636, 638],
  [418, 422, 426, 438, 528, 530, 532, 534, 536, 540, 544, 548, 550, 552, 554, 556],
  [515],
  [529],
  [549],
  [433],
  [405],
  [429],
  [237, 260, 240, 242, 246, 250, 258, 264, 266, 270, 276, 278],
  [215, 260, 278, 240, 242, 246, 250, 258, 264, 266, 270, 276],
  [277],
  [639, 550, 558, 534, 556, 538, 544, 520],
  [623, 216, 220, 222, 226, 230, 206, 202],
  [17, 260, 240, 258, 274, 278],
  [551, 152, 142, 122, 146, 132, 136, 140],
  [617, 624, 220, 222, 226, 230, 206, 638, 614, 618, 216, 632, 636, 202],
  [601, 616, 542, 520, 638, 614, 636, 550, 618, 624, 632],
  [603, 624, 220, 222, 226, 230, 206, 638, 614, 618, 216, 600, 632, 636, 202],
  [605, 616, 550, 520, 558, 544, 556, 538, 534, 554, 622, 602, 632]
]

def rowsAtPart46 : Array (List ℕ) := #[
  [624, 636, 520, 558, 544, 556, 538, 534, 554, 632, 216, 220, 222, 226, 230, 206, 638, 614, 618, 550, 202, 542],
  [625, 534, 550, 520, 558, 544, 556, 538, 622, 554, 632],
  [621, 534, 558, 544, 556, 538, 520, 554, 632, 216, 220, 222, 226, 230, 206, 638, 550, 202, 542],
  [615, 616, 550, 520, 558, 544, 556, 538, 534, 554, 620, 602, 622, 632],
  [613, 614, 558, 544, 556, 538, 534, 554, 632, 216, 220, 222, 226, 230, 206, 638, 520, 550, 202, 542],
  [616, 602, 558, 544, 556, 538, 534, 554, 632, 216, 220, 222, 226, 230, 206, 638, 550, 202, 542, 520],
  [617, 220, 222, 226, 230, 206, 202, 216],
  [251, 530, 550, 554, 552, 542, 532],
  [266, 258, 530, 554, 260, 550, 532, 542, 552, 324, 328, 270, 274, 332, 344, 322, 342, 320, 348, 352, 358],
  [95],
  [91],
  [487, 110, 98, 80, 114, 118, 104, 116],
  [495, 110, 98, 80, 114, 118, 104, 116],
  [600, 634, 508, 486, 510, 500, 502, 614, 618, 624, 632, 506, 636, 638, 216, 220, 222, 226, 230, 206, 628, 202],
  [325],
  [343, 334, 326, 346, 350, 322, 356],
  [261, 348, 358, 352, 342, 328, 332, 320],
  [413],
  [417],
  [117]
]

def rowsAtPart47 : Array (List ℕ) := #[
  [423],
  [409],
  [323, 424, 438],
  [115],
  [111],
  [147],
  [141],
  [123],
  [137],
  [231],
  [329],
  [533],
  [275, 260, 554, 550, 530, 542, 552],
  [266, 258, 554, 550, 530, 542, 552, 332, 352, 344, 322, 342, 320, 348, 358],
  [81],
  [119],
  [99],
  [207],
  [241],
  [633]
]

def rowsAtPart48 : Array (List ℕ) := #[
  [279],
  [143],
  [265],
  [531, 542, 226, 222, 216, 202, 550, 220],
  [259],
  [543],
  [553],
  [73],
  [49],
  [359],
  [69],
  [217],
  [343],
  [330, 326, 346, 350, 322, 334, 356],
  [75, 50, 52, 70, 46, 320, 322, 334, 344, 356, 354],
  [63],
  [52, 354, 50, 70, 64, 320, 322, 334, 344, 356, 46],
  [53],
  [355],
  [321]
]

def rowsAtPart49 : Array (List ℕ) := #[
  [344, 50, 322, 334, 70, 356, 46, 330],
  [345],
  [70, 46, 322, 334, 356, 330],
  [551, 346, 322, 356, 350, 330, 334],
  [558, 520, 346, 356, 350, 322, 330, 334, 536],
  [559, 40, 348, 352, 322, 332],
  [554, 530, 550, 40, 352, 322, 332, 348],
  [555, 346, 356, 350, 322, 330, 334, 558],
  [71, 350, 356, 322, 330, 334],
  [350, 334, 322, 330, 356],
  [227],
  [201, 531],
  [223],
  [225, 531],
  [203],
  [531],
  [221],
  [323, 424],
  [275, 550, 554],
  [509, 104]
]

def rowsAtPart50 : Array (List ℕ) := #[
  [491, 104],
  [105],
  [507],
  [512, 496, 492, 488, 502],
  [637, 558, 550, 538, 544, 520, 556, 534],
  [619, 558, 550, 538, 544, 520, 556, 534],
  [3, 406, 410, 438, 426, 436, 414, 418, 430, 434],
  [705, 700, 4, 2, 30, 34, 6, 10, 26, 716, 696],
  [683],
  [35],
  [500, 502, 636, 628, 600, 618, 614, 634, 624, 638],
  [503],
  [707],
  [697],
  [500, 612, 618, 634, 636, 600, 624, 614, 638],
  [501],
  [629],
  [605],
  [33, 705, 716],
  [11]
]

def rowsAtPart51 : Array (List ℕ) := #[
  [9, 705, 716],
  [31],
  [26, 705, 4, 2],
  [27],
  [333],
  [335],
  [350, 322, 348, 330],
  [153],
  [601, 520, 550],
  [615, 538, 550, 520, 558, 534, 544, 556],
  [555],
  [133],
  [323, 534, 538, 520, 32, 556, 558, 705],
  [357],
  [41, 322],
  [331],
  [322],
  [717],
  [709],
  [689]
]

def rowsAtPart52 : Array (List ℕ) := #[
  [681],
  [713],
  [700, 704],
  [704],
  [520],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 520 then (if i < 260 then (if i < 120 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 80 then rowsAtPart3[i-60]?.getD [] else (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []))) else (if i < 180 then (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])) else (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD [])))) else (if i < 380 then (if i < 320 then (if i < 280 then rowsAtPart13[i-260]?.getD [] else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD [])) else (if i < 340 then rowsAtPart16[i-320]?.getD [] else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []))) else (if i < 440 then (if i < 400 then rowsAtPart19[i-380]?.getD [] else (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD [])) else (if i < 480 then (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []) else (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD []))))) else (if i < 780 then (if i < 640 then (if i < 580 then (if i < 540 then rowsAtPart26[i-520]?.getD [] else (if i < 560 then rowsAtPart27[i-540]?.getD [] else rowsAtPart28[i-560]?.getD [])) else (if i < 600 then rowsAtPart29[i-580]?.getD [] else (if i < 620 then rowsAtPart30[i-600]?.getD [] else rowsAtPart31[i-620]?.getD []))) else (if i < 700 then (if i < 660 then rowsAtPart32[i-640]?.getD [] else (if i < 680 then rowsAtPart33[i-660]?.getD [] else rowsAtPart34[i-680]?.getD [])) else (if i < 740 then (if i < 720 then rowsAtPart35[i-700]?.getD [] else rowsAtPart36[i-720]?.getD []) else (if i < 760 then rowsAtPart37[i-740]?.getD [] else rowsAtPart38[i-760]?.getD [])))) else (if i < 920 then (if i < 840 then (if i < 800 then rowsAtPart39[i-780]?.getD [] else (if i < 820 then rowsAtPart40[i-800]?.getD [] else rowsAtPart41[i-820]?.getD [])) else (if i < 880 then (if i < 860 then rowsAtPart42[i-840]?.getD [] else rowsAtPart43[i-860]?.getD []) else (if i < 900 then rowsAtPart44[i-880]?.getD [] else rowsAtPart45[i-900]?.getD []))) else (if i < 980 then (if i < 940 then rowsAtPart46[i-920]?.getD [] else (if i < 960 then rowsAtPart47[i-940]?.getD [] else rowsAtPart48[i-960]?.getD [])) else (if i < 1020 then (if i < 1000 then rowsAtPart49[i-980]?.getD [] else rowsAtPart50[i-1000]?.getD []) else (if i < 1040 then rowsAtPart51[i-1020]?.getD [] else rowsAtPart52[i-1040]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 1, 2),
  (1, 0, 1, 4),
  (1, 0, 1, 5),
  (1, 0, 1, 6),
  (1, 0, 1, 8),
  (1, 0, 1, 10),
  (1, 0, 1, 13),
  (1, 0, 1, 14),
  (1, 0, 1, 15),
  (1, 0, 1, 16),
  (1, 0, 1, 17),
  (1, 0, 2, 4),
  (1, 0, 2, 5),
  (1, 0, 2, 6),
  (1, 0, 2, 8),
  (1, 0, 2, 10),
  (1, 0, 2, 13),
  (1, 0, 2, 15),
  (1, 0, 2, 16),
  (1, 0, 2, 17)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 3, 4),
  (1, 0, 3, 6),
  (1, 0, 3, 8),
  (1, 0, 3, 10),
  (1, 0, 3, 16),
  (1, 0, 4, 5),
  (1, 0, 4, 8),
  (1, 0, 4, 13),
  (1, 0, 4, 15),
  (1, 0, 4, 17),
  (1, 0, 5, 6),
  (1, 0, 5, 8),
  (1, 0, 5, 10),
  (1, 0, 5, 13),
  (1, 0, 5, 16),
  (1, 0, 6, 8),
  (1, 0, 6, 13),
  (1, 0, 6, 15),
  (1, 0, 6, 17),
  (1, 0, 8, 13)
]

def keysAtPart2 : Array (Key) := #[
  (1, 0, 8, 14),
  (1, 0, 8, 15),
  (1, 0, 8, 16),
  (1, 0, 8, 17),
  (1, 0, 10, 13),
  (1, 0, 10, 15),
  (1, 0, 10, 17),
  (1, 0, 13, 14),
  (1, 0, 13, 15),
  (1, 0, 13, 16),
  (1, 0, 13, 17),
  (1, 0, 15, 16),
  (1, 0, 16, 17),
  (1, 1, 0, 3),
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 6),
  (1, 1, 0, 8),
  (1, 1, 0, 11),
  (1, 1, 0, 14)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 0, 15),
  (1, 1, 0, 16),
  (1, 1, 3, 4),
  (1, 1, 3, 6),
  (1, 1, 3, 8),
  (1, 1, 3, 11),
  (1, 1, 3, 14),
  (1, 1, 3, 16),
  (1, 1, 3, 19),
  (1, 1, 4, 5),
  (1, 1, 4, 7),
  (1, 1, 4, 9),
  (1, 1, 4, 12),
  (1, 1, 4, 15),
  (1, 1, 4, 17),
  (1, 1, 4, 18),
  (1, 1, 4, 19),
  (1, 1, 5, 6),
  (1, 1, 5, 8),
  (1, 1, 5, 11)
]

def keysAtPart4 : Array (Key) := #[
  (1, 1, 5, 14),
  (1, 1, 5, 16),
  (1, 1, 6, 7),
  (1, 1, 6, 9),
  (1, 1, 6, 12),
  (1, 1, 6, 15),
  (1, 1, 6, 17),
  (1, 1, 6, 18),
  (1, 1, 6, 19),
  (1, 1, 7, 8),
  (1, 1, 7, 11),
  (1, 1, 7, 14),
  (1, 1, 7, 16),
  (1, 1, 8, 9),
  (1, 1, 8, 12),
  (1, 1, 8, 15),
  (1, 1, 8, 17),
  (1, 1, 8, 18),
  (1, 1, 8, 19),
  (1, 1, 9, 11)
]

def keysAtPart5 : Array (Key) := #[
  (1, 1, 9, 14),
  (1, 1, 9, 16),
  (1, 1, 11, 12),
  (1, 1, 11, 15),
  (1, 1, 11, 17),
  (1, 1, 11, 18),
  (1, 1, 11, 19),
  (1, 1, 12, 14),
  (1, 1, 12, 16),
  (1, 1, 14, 15),
  (1, 1, 14, 17),
  (1, 1, 14, 18),
  (1, 1, 14, 19),
  (1, 1, 15, 16),
  (1, 1, 15, 19),
  (1, 1, 16, 17),
  (1, 1, 16, 18),
  (1, 1, 16, 19),
  (1, 2, 0, 1),
  (1, 2, 0, 4)
]

def keysAtPart6 : Array (Key) := #[
  (1, 2, 0, 6),
  (1, 2, 0, 8),
  (1, 2, 0, 10),
  (1, 2, 0, 13),
  (1, 2, 0, 16),
  (1, 2, 1, 5),
  (1, 2, 1, 7),
  (1, 2, 1, 9),
  (1, 2, 1, 12),
  (1, 2, 1, 15),
  (1, 2, 1, 17),
  (1, 2, 1, 18),
  (1, 2, 1, 19),
  (1, 2, 4, 5),
  (1, 2, 4, 7),
  (1, 2, 4, 9),
  (1, 2, 4, 12),
  (1, 2, 4, 15),
  (1, 2, 4, 17),
  (1, 2, 4, 18)
]

def keysAtPart7 : Array (Key) := #[
  (1, 2, 4, 19),
  (1, 2, 5, 6),
  (1, 2, 5, 8),
  (1, 2, 5, 10),
  (1, 2, 5, 11),
  (1, 2, 5, 13),
  (1, 2, 5, 16),
  (1, 2, 6, 7),
  (1, 2, 6, 9),
  (1, 2, 6, 12),
  (1, 2, 6, 15),
  (1, 2, 6, 17),
  (1, 2, 6, 18),
  (1, 2, 6, 19),
  (1, 2, 7, 8),
  (1, 2, 7, 10),
  (1, 2, 7, 11),
  (1, 2, 7, 13),
  (1, 2, 7, 16),
  (1, 2, 8, 9)
]

def keysAtPart8 : Array (Key) := #[
  (1, 2, 8, 12),
  (1, 2, 8, 15),
  (1, 2, 8, 17),
  (1, 2, 8, 18),
  (1, 2, 8, 19),
  (1, 2, 9, 10),
  (1, 2, 9, 13),
  (1, 2, 9, 16),
  (1, 2, 10, 12),
  (1, 2, 10, 15),
  (1, 2, 10, 17),
  (1, 2, 10, 18),
  (1, 2, 10, 19),
  (1, 2, 11, 15),
  (1, 2, 11, 17),
  (1, 2, 11, 18),
  (1, 2, 12, 13),
  (1, 2, 12, 16),
  (1, 2, 13, 15),
  (1, 2, 13, 17)
]

def keysAtPart9 : Array (Key) := #[
  (1, 2, 13, 18),
  (1, 2, 13, 19),
  (1, 2, 15, 16),
  (1, 2, 16, 17),
  (1, 2, 16, 18),
  (1, 2, 16, 19),
  (1, 3, 0, 1),
  (1, 3, 0, 6),
  (1, 3, 0, 8),
  (1, 3, 0, 10),
  (1, 3, 0, 11),
  (1, 3, 0, 13),
  (1, 3, 0, 16),
  (1, 3, 1, 2),
  (1, 3, 1, 5),
  (1, 3, 1, 7),
  (1, 3, 1, 9),
  (1, 3, 1, 12),
  (1, 3, 1, 14),
  (1, 3, 1, 17)
]

def keysAtPart10 : Array (Key) := #[
  (1, 3, 1, 18),
  (1, 3, 1, 19),
  (1, 3, 2, 6),
  (1, 3, 2, 8),
  (1, 3, 2, 10),
  (1, 3, 2, 11),
  (1, 3, 2, 13),
  (1, 3, 2, 16),
  (1, 3, 5, 6),
  (1, 3, 5, 8),
  (1, 3, 5, 10),
  (1, 3, 5, 11),
  (1, 3, 5, 13),
  (1, 3, 5, 16),
  (1, 3, 6, 7),
  (1, 3, 6, 9),
  (1, 3, 6, 12),
  (1, 3, 6, 14),
  (1, 3, 6, 17),
  (1, 3, 6, 18)
]

def keysAtPart11 : Array (Key) := #[
  (1, 3, 6, 19),
  (1, 3, 7, 8),
  (1, 3, 7, 10),
  (1, 3, 7, 11),
  (1, 3, 7, 13),
  (1, 3, 7, 16),
  (1, 3, 8, 9),
  (1, 3, 8, 12),
  (1, 3, 8, 14),
  (1, 3, 8, 17),
  (1, 3, 8, 18),
  (1, 3, 8, 19),
  (1, 3, 9, 10),
  (1, 3, 9, 11),
  (1, 3, 9, 13),
  (1, 3, 9, 16),
  (1, 3, 10, 12),
  (1, 3, 10, 14),
  (1, 3, 10, 17),
  (1, 3, 10, 18)
]

def keysAtPart12 : Array (Key) := #[
  (1, 3, 10, 19),
  (1, 3, 11, 12),
  (1, 3, 11, 14),
  (1, 3, 11, 17),
  (1, 3, 11, 18),
  (1, 3, 11, 19),
  (1, 3, 12, 13),
  (1, 3, 12, 16),
  (1, 3, 13, 14),
  (1, 3, 13, 17),
  (1, 3, 13, 18),
  (1, 3, 13, 19),
  (1, 3, 14, 16),
  (1, 3, 16, 17),
  (1, 3, 16, 18),
  (1, 3, 16, 19),
  (1, 5, 0, 1),
  (1, 5, 0, 3),
  (1, 5, 0, 8),
  (1, 5, 0, 10)
]

def keysAtPart13 : Array (Key) := #[
  (1, 5, 0, 11),
  (1, 5, 0, 13),
  (1, 5, 0, 15),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 7),
  (1, 5, 1, 9),
  (1, 5, 1, 10),
  (1, 5, 1, 12),
  (1, 5, 1, 14),
  (1, 5, 1, 16),
  (1, 5, 1, 18),
  (1, 5, 1, 19),
  (1, 5, 2, 3),
  (1, 5, 2, 7),
  (1, 5, 2, 8),
  (1, 5, 2, 10),
  (1, 5, 2, 11),
  (1, 5, 2, 13),
  (1, 5, 2, 15)
]

def keysAtPart14 : Array (Key) := #[
  (1, 5, 2, 18),
  (1, 5, 3, 4),
  (1, 5, 3, 7),
  (1, 5, 3, 8),
  (1, 5, 3, 9),
  (1, 5, 3, 10),
  (1, 5, 3, 12),
  (1, 5, 3, 14),
  (1, 5, 3, 16),
  (1, 5, 3, 18),
  (1, 5, 3, 19),
  (1, 5, 4, 7),
  (1, 5, 4, 8),
  (1, 5, 4, 10),
  (1, 5, 4, 11),
  (1, 5, 4, 13),
  (1, 5, 4, 15),
  (1, 5, 4, 18),
  (1, 5, 7, 8),
  (1, 5, 7, 10)
]

def keysAtPart15 : Array (Key) := #[
  (1, 5, 7, 11),
  (1, 5, 7, 13),
  (1, 5, 7, 14),
  (1, 5, 7, 15),
  (1, 5, 7, 16),
  (1, 5, 8, 9),
  (1, 5, 8, 12),
  (1, 5, 8, 14),
  (1, 5, 8, 15),
  (1, 5, 8, 16),
  (1, 5, 8, 18),
  (1, 5, 8, 19),
  (1, 5, 9, 10),
  (1, 5, 9, 11),
  (1, 5, 9, 13),
  (1, 5, 9, 15),
  (1, 5, 10, 11),
  (1, 5, 10, 12),
  (1, 5, 10, 13),
  (1, 5, 10, 14)
]

def keysAtPart16 : Array (Key) := #[
  (1, 5, 10, 15),
  (1, 5, 10, 16),
  (1, 5, 10, 18),
  (1, 5, 10, 19),
  (1, 5, 11, 12),
  (1, 5, 11, 14),
  (1, 5, 11, 16),
  (1, 5, 11, 18),
  (1, 5, 11, 19),
  (1, 5, 12, 13),
  (1, 5, 12, 15),
  (1, 5, 13, 14),
  (1, 5, 13, 16),
  (1, 5, 13, 18),
  (1, 5, 13, 19),
  (1, 5, 14, 15),
  (1, 5, 14, 18),
  (1, 5, 15, 16),
  (1, 5, 15, 18),
  (1, 5, 15, 19)
]

def keysAtPart17 : Array (Key) := #[
  (1, 5, 16, 18),
  (1, 6, 0, 1),
  (1, 6, 0, 3),
  (1, 6, 0, 5),
  (1, 6, 0, 10),
  (1, 6, 0, 13),
  (1, 6, 0, 15),
  (1, 6, 0, 17),
  (1, 6, 1, 3),
  (1, 6, 1, 5),
  (1, 6, 1, 9),
  (1, 6, 1, 10),
  (1, 6, 1, 12),
  (1, 6, 1, 13),
  (1, 6, 1, 15),
  (1, 6, 1, 17),
  (1, 6, 1, 18),
  (1, 6, 1, 19),
  (1, 6, 3, 9),
  (1, 6, 3, 10)
]

def keysAtPart18 : Array (Key) := #[
  (1, 6, 3, 12),
  (1, 6, 3, 13),
  (1, 6, 3, 17),
  (1, 6, 3, 18),
  (1, 6, 3, 19),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 5, 17),
  (1, 6, 5, 18),
  (1, 6, 5, 19),
  (1, 6, 9, 10),
  (1, 6, 9, 13),
  (1, 6, 9, 15),
  (1, 6, 9, 17),
  (1, 6, 10, 12),
  (1, 6, 10, 13),
  (1, 6, 10, 15),
  (1, 6, 10, 17)
]

def keysAtPart19 : Array (Key) := #[
  (1, 6, 10, 18),
  (1, 6, 10, 19),
  (1, 6, 12, 13),
  (1, 6, 12, 15),
  (1, 6, 12, 17),
  (1, 6, 13, 15),
  (1, 6, 13, 17),
  (1, 6, 13, 18),
  (1, 6, 13, 19),
  (1, 6, 15, 17),
  (1, 6, 15, 18),
  (1, 6, 15, 19),
  (1, 6, 17, 18),
  (1, 6, 17, 19),
  (1, 8, 0, 1),
  (1, 8, 0, 3),
  (1, 8, 0, 5),
  (1, 8, 0, 7),
  (1, 8, 0, 12),
  (1, 8, 0, 13)
]

def keysAtPart20 : Array (Key) := #[
  (1, 8, 0, 15),
  (1, 8, 0, 17),
  (1, 8, 0, 18),
  (1, 8, 1, 2),
  (1, 8, 1, 3),
  (1, 8, 1, 4),
  (1, 8, 1, 5),
  (1, 8, 1, 6),
  (1, 8, 1, 7),
  (1, 8, 1, 11),
  (1, 8, 1, 12),
  (1, 8, 1, 13),
  (1, 8, 1, 14),
  (1, 8, 1, 15),
  (1, 8, 1, 16),
  (1, 8, 1, 17),
  (1, 8, 1, 18),
  (1, 8, 1, 19),
  (1, 8, 2, 3),
  (1, 8, 2, 5)
]

def keysAtPart21 : Array (Key) := #[
  (1, 8, 2, 7),
  (1, 8, 2, 12),
  (1, 8, 2, 13),
  (1, 8, 2, 15),
  (1, 8, 2, 17),
  (1, 8, 2, 18),
  (1, 8, 3, 4),
  (1, 8, 3, 6),
  (1, 8, 3, 7),
  (1, 8, 3, 11),
  (1, 8, 3, 12),
  (1, 8, 3, 13),
  (1, 8, 3, 14),
  (1, 8, 3, 16),
  (1, 8, 3, 17),
  (1, 8, 3, 18),
  (1, 8, 3, 19),
  (1, 8, 4, 5),
  (1, 8, 4, 7),
  (1, 8, 4, 12)
]

def keysAtPart22 : Array (Key) := #[
  (1, 8, 4, 13),
  (1, 8, 4, 15),
  (1, 8, 4, 17),
  (1, 8, 4, 18),
  (1, 8, 5, 6),
  (1, 8, 5, 7),
  (1, 8, 5, 11),
  (1, 8, 5, 12),
  (1, 8, 5, 14),
  (1, 8, 5, 16),
  (1, 8, 5, 17),
  (1, 8, 5, 18),
  (1, 8, 5, 19),
  (1, 8, 6, 7),
  (1, 8, 6, 13),
  (1, 8, 6, 15),
  (1, 8, 6, 17),
  (1, 8, 6, 18),
  (1, 8, 7, 11),
  (1, 8, 7, 12)
]

def keysAtPart23 : Array (Key) := #[
  (1, 8, 7, 13),
  (1, 8, 7, 14),
  (1, 8, 7, 15),
  (1, 8, 7, 16),
  (1, 8, 7, 17),
  (1, 8, 7, 19),
  (1, 8, 11, 13),
  (1, 8, 11, 15),
  (1, 8, 11, 17),
  (1, 8, 11, 18),
  (1, 8, 12, 13),
  (1, 8, 12, 15),
  (1, 8, 12, 17),
  (1, 8, 12, 18),
  (1, 8, 12, 19),
  (1, 8, 13, 17),
  (1, 8, 13, 18),
  (1, 8, 13, 19),
  (1, 8, 14, 15),
  (1, 8, 14, 17)
]

def keysAtPart24 : Array (Key) := #[
  (1, 8, 14, 18),
  (1, 8, 15, 16),
  (1, 8, 15, 17),
  (1, 8, 15, 18),
  (1, 8, 15, 19),
  (1, 8, 16, 17),
  (1, 8, 16, 18),
  (1, 8, 17, 18),
  (1, 8, 17, 19),
  (1, 8, 18, 19),
  (1, 10, 2, 3),
  (1, 10, 2, 5),
  (1, 10, 2, 7),
  (1, 10, 2, 9),
  (1, 10, 2, 12),
  (1, 10, 2, 13),
  (1, 10, 2, 15),
  (1, 10, 2, 17),
  (1, 10, 2, 18),
  (1, 10, 2, 19)
]

def keysAtPart25 : Array (Key) := #[
  (1, 10, 3, 4),
  (1, 10, 3, 6),
  (1, 10, 3, 8),
  (1, 10, 3, 11),
  (1, 10, 3, 12),
  (1, 10, 3, 14),
  (1, 10, 3, 16),
  (1, 10, 4, 5),
  (1, 10, 4, 7),
  (1, 10, 4, 9),
  (1, 10, 4, 12),
  (1, 10, 4, 13),
  (1, 10, 4, 15),
  (1, 10, 4, 17),
  (1, 10, 4, 18),
  (1, 10, 4, 19),
  (1, 10, 5, 6),
  (1, 10, 5, 8),
  (1, 10, 5, 11),
  (1, 10, 5, 12)
]

def keysAtPart26 : Array (Key) := #[
  (1, 10, 5, 14),
  (1, 10, 5, 16),
  (1, 10, 6, 7),
  (1, 10, 6, 9),
  (1, 10, 6, 12),
  (1, 10, 6, 13),
  (1, 10, 6, 15),
  (1, 10, 6, 17),
  (1, 10, 6, 18),
  (1, 10, 6, 19),
  (1, 10, 7, 8),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 14),
  (1, 10, 7, 16),
  (1, 10, 8, 9),
  (1, 10, 8, 12),
  (1, 10, 8, 13),
  (1, 10, 8, 15),
  (1, 10, 8, 17)
]

def keysAtPart27 : Array (Key) := #[
  (1, 10, 8, 18),
  (1, 10, 8, 19),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 9, 14),
  (1, 10, 9, 16),
  (1, 10, 11, 12),
  (1, 10, 11, 13),
  (1, 10, 11, 15),
  (1, 10, 11, 17),
  (1, 10, 11, 18),
  (1, 10, 11, 19),
  (1, 10, 12, 13),
  (1, 10, 12, 14),
  (1, 10, 12, 15),
  (1, 10, 12, 16),
  (1, 10, 12, 17),
  (1, 10, 12, 18),
  (1, 10, 12, 19),
  (1, 10, 13, 14)
]

def keysAtPart28 : Array (Key) := #[
  (1, 10, 13, 16),
  (1, 10, 13, 19),
  (1, 10, 14, 15),
  (1, 10, 14, 17),
  (1, 10, 14, 18),
  (1, 10, 14, 19),
  (1, 10, 15, 16),
  (1, 10, 16, 17),
  (1, 10, 16, 18),
  (1, 10, 16, 19),
  (1, 12, 3, 4),
  (1, 12, 3, 6),
  (1, 12, 3, 8),
  (1, 12, 3, 10),
  (1, 12, 3, 11),
  (1, 12, 3, 13),
  (1, 12, 3, 16),
  (1, 12, 4, 5),
  (1, 12, 4, 7),
  (1, 12, 4, 10)
]

def keysAtPart29 : Array (Key) := #[
  (1, 12, 4, 11),
  (1, 12, 4, 13),
  (1, 12, 4, 14),
  (1, 12, 4, 15),
  (1, 12, 4, 17),
  (1, 12, 5, 6),
  (1, 12, 5, 8),
  (1, 12, 5, 10),
  (1, 12, 5, 11),
  (1, 12, 5, 13),
  (1, 12, 5, 16),
  (1, 12, 6, 7),
  (1, 12, 6, 10),
  (1, 12, 6, 11),
  (1, 12, 6, 13),
  (1, 12, 6, 14),
  (1, 12, 6, 15),
  (1, 12, 6, 17),
  (1, 12, 7, 8),
  (1, 12, 7, 10)
]

def keysAtPart30 : Array (Key) := #[
  (1, 12, 7, 11),
  (1, 12, 7, 13),
  (1, 12, 7, 16),
  (1, 12, 8, 10),
  (1, 12, 8, 11),
  (1, 12, 8, 13),
  (1, 12, 8, 14),
  (1, 12, 8, 15),
  (1, 12, 8, 17),
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 10, 15),
  (1, 12, 10, 16),
  (1, 12, 10, 17),
  (1, 12, 10, 18),
  (1, 12, 11, 13),
  (1, 12, 11, 14),
  (1, 12, 11, 15),
  (1, 12, 11, 16),
  (1, 12, 11, 17)
]

def keysAtPart31 : Array (Key) := #[
  (1, 12, 11, 18),
  (1, 12, 13, 14),
  (1, 12, 13, 16),
  (1, 12, 13, 17),
  (1, 12, 14, 16),
  (1, 12, 14, 17),
  (1, 12, 15, 16),
  (1, 12, 16, 17),
  (1, 13, 0, 4),
  (1, 13, 0, 5),
  (1, 13, 0, 6),
  (1, 13, 0, 7),
  (1, 13, 0, 8),
  (1, 13, 0, 10),
  (1, 13, 0, 11),
  (1, 13, 0, 12),
  (1, 13, 0, 14),
  (1, 13, 0, 15),
  (1, 13, 0, 16),
  (1, 13, 0, 17)
]

def keysAtPart32 : Array (Key) := #[
  (1, 13, 0, 18),
  (1, 13, 4, 5),
  (1, 13, 4, 7),
  (1, 13, 4, 9),
  (1, 13, 4, 12),
  (1, 13, 4, 15),
  (1, 13, 4, 17),
  (1, 13, 4, 18),
  (1, 13, 4, 19),
  (1, 13, 5, 6),
  (1, 13, 5, 7),
  (1, 13, 5, 8),
  (1, 13, 5, 9),
  (1, 13, 5, 11),
  (1, 13, 5, 12),
  (1, 13, 5, 14),
  (1, 13, 5, 15),
  (1, 13, 5, 16),
  (1, 13, 5, 17),
  (1, 13, 5, 18)
]

def keysAtPart33 : Array (Key) := #[
  (1, 13, 5, 19),
  (1, 13, 6, 7),
  (1, 13, 6, 9),
  (1, 13, 6, 12),
  (1, 13, 6, 15),
  (1, 13, 6, 17),
  (1, 13, 6, 18),
  (1, 13, 6, 19),
  (1, 13, 7, 11),
  (1, 13, 7, 12),
  (1, 13, 7, 14),
  (1, 13, 7, 15),
  (1, 13, 7, 16),
  (1, 13, 7, 17),
  (1, 13, 8, 15),
  (1, 13, 8, 17),
  (1, 13, 9, 11),
  (1, 13, 9, 12),
  (1, 13, 9, 14),
  (1, 13, 9, 15)
]

def keysAtPart34 : Array (Key) := #[
  (1, 13, 9, 16),
  (1, 13, 9, 17),
  (1, 13, 11, 12),
  (1, 13, 11, 15),
  (1, 13, 11, 16),
  (1, 13, 11, 17),
  (1, 13, 11, 18),
  (1, 13, 11, 19),
  (1, 13, 12, 14),
  (1, 13, 12, 15),
  (1, 13, 12, 16),
  (1, 13, 12, 17),
  (1, 13, 12, 18),
  (1, 13, 12, 19),
  (1, 13, 14, 15),
  (1, 13, 14, 17),
  (1, 13, 14, 18),
  (1, 13, 14, 19),
  (1, 13, 15, 16),
  (1, 13, 15, 17)
]

def keysAtPart35 : Array (Key) := #[
  (1, 13, 15, 18),
  (1, 13, 15, 19),
  (1, 13, 16, 17),
  (1, 13, 16, 18),
  (1, 13, 16, 19),
  (1, 13, 17, 18),
  (1, 13, 17, 19),
  (1, 15, 0, 1),
  (1, 15, 0, 2),
  (1, 15, 0, 6),
  (1, 15, 0, 7),
  (1, 15, 0, 8),
  (1, 15, 0, 9),
  (1, 15, 0, 10),
  (1, 15, 0, 11),
  (1, 15, 0, 12),
  (1, 15, 0, 13),
  (1, 15, 0, 14),
  (1, 15, 0, 16),
  (1, 15, 0, 17)
]

def keysAtPart36 : Array (Key) := #[
  (1, 15, 0, 18),
  (1, 15, 0, 19),
  (1, 15, 1, 2),
  (1, 15, 1, 7),
  (1, 15, 1, 9),
  (1, 15, 1, 12),
  (1, 15, 1, 14),
  (1, 15, 1, 18),
  (1, 15, 1, 19),
  (1, 15, 2, 6),
  (1, 15, 2, 7),
  (1, 15, 2, 8),
  (1, 15, 2, 9),
  (1, 15, 2, 10),
  (1, 15, 2, 11),
  (1, 15, 2, 12),
  (1, 15, 2, 13),
  (1, 15, 2, 16),
  (1, 15, 2, 17),
  (1, 15, 2, 18)
]

def keysAtPart37 : Array (Key) := #[
  (1, 15, 2, 19),
  (1, 15, 6, 7),
  (1, 15, 6, 9),
  (1, 15, 6, 12),
  (1, 15, 6, 14),
  (1, 15, 6, 18),
  (1, 15, 6, 19),
  (1, 15, 7, 8),
  (1, 15, 7, 10),
  (1, 15, 7, 11),
  (1, 15, 7, 13),
  (1, 15, 7, 14),
  (1, 15, 7, 16),
  (1, 15, 7, 17),
  (1, 15, 8, 9),
  (1, 15, 8, 12),
  (1, 15, 8, 14),
  (1, 15, 8, 17),
  (1, 15, 8, 18),
  (1, 15, 8, 19)
]

def keysAtPart38 : Array (Key) := #[
  (1, 15, 9, 10),
  (1, 15, 9, 11),
  (1, 15, 9, 13),
  (1, 15, 9, 14),
  (1, 15, 9, 16),
  (1, 15, 9, 17),
  (1, 15, 10, 12),
  (1, 15, 10, 14),
  (1, 15, 10, 18),
  (1, 15, 10, 19),
  (1, 15, 11, 12),
  (1, 15, 11, 14),
  (1, 15, 11, 17),
  (1, 15, 11, 18),
  (1, 15, 11, 19),
  (1, 15, 12, 13),
  (1, 15, 12, 14),
  (1, 15, 12, 16),
  (1, 15, 12, 17),
  (1, 15, 13, 14)
]

def keysAtPart39 : Array (Key) := #[
  (1, 15, 13, 18),
  (1, 15, 13, 19),
  (1, 15, 14, 16),
  (1, 15, 14, 17),
  (1, 15, 14, 18),
  (1, 15, 14, 19),
  (1, 15, 16, 17),
  (1, 15, 16, 18),
  (1, 15, 16, 19),
  (1, 15, 17, 18),
  (1, 15, 17, 19),
  (1, 17, 0, 1),
  (1, 17, 0, 2),
  (1, 17, 0, 4),
  (1, 17, 0, 8),
  (1, 17, 0, 10),
  (1, 17, 0, 12),
  (1, 17, 0, 13),
  (1, 17, 0, 14),
  (1, 17, 0, 16)
]

def keysAtPart40 : Array (Key) := #[
  (1, 17, 1, 2),
  (1, 17, 1, 4),
  (1, 17, 1, 9),
  (1, 17, 1, 12),
  (1, 17, 1, 14),
  (1, 17, 1, 16),
  (1, 17, 1, 18),
  (1, 17, 1, 19),
  (1, 17, 2, 8),
  (1, 17, 2, 9),
  (1, 17, 2, 10),
  (1, 17, 2, 13),
  (1, 17, 2, 18),
  (1, 17, 2, 19),
  (1, 17, 4, 8),
  (1, 17, 4, 9),
  (1, 17, 4, 10),
  (1, 17, 4, 12),
  (1, 17, 4, 13),
  (1, 17, 4, 14)
]

def keysAtPart41 : Array (Key) := #[
  (1, 17, 4, 18),
  (1, 17, 4, 19),
  (1, 17, 8, 9),
  (1, 17, 8, 12),
  (1, 17, 8, 14),
  (1, 17, 8, 16),
  (1, 17, 8, 18),
  (1, 17, 8, 19),
  (1, 17, 9, 10),
  (1, 17, 9, 12),
  (1, 17, 9, 13),
  (1, 17, 9, 14),
  (1, 17, 9, 16),
  (1, 17, 10, 12),
  (1, 17, 10, 14),
  (1, 17, 10, 16),
  (1, 17, 10, 18),
  (1, 17, 10, 19),
  (1, 17, 12, 13),
  (1, 17, 12, 14)
]

def keysAtPart42 : Array (Key) := #[
  (1, 17, 12, 16),
  (1, 17, 12, 18),
  (1, 17, 12, 19),
  (1, 17, 13, 14),
  (1, 17, 13, 16),
  (1, 17, 13, 18),
  (1, 17, 13, 19),
  (1, 17, 14, 16),
  (1, 17, 14, 18),
  (1, 17, 14, 19),
  (1, 17, 16, 18),
  (1, 17, 16, 19),
  (2, 517626, 0, 0),
  (2, 439978, 0, 0),
  (2, 963243, 0, 0),
  (2, 955049, 0, 0),
  (2, 435880, 0, 0),
  (2, 923299, 0, 0),
  (2, 923267, 0, 0),
  (2, 971445, 0, 0)
]

def keysAtPart43 : Array (Key) := #[
  (2, 173482, 0, 0),
  (2, 431786, 0, 0),
  (2, 955045, 0, 0),
  (2, 963245, 0, 0),
  (2, 393600, 0, 0),
  (2, 833451, 0, 0),
  (2, 438698, 0, 0),
  (2, 393664, 0, 0),
  (2, 882643, 0, 0),
  (2, 1037053, 0, 0),
  (2, 873173, 0, 0),
  (2, 956330, 0, 0),
  (2, 971433, 0, 0),
  (2, 971405, 0, 0),
  (2, 938677, 0, 0),
  (2, 435874, 0, 0),
  (2, 963241, 0, 0),
  (2, 951976, 0, 0),
  (2, 959147, 0, 0),
  (2, 1005525, 0, 0)
]

def keysAtPart44 : Array (Key) := #[
  (2, 967357, 0, 0),
  (2, 959145, 0, 0),
  (2, 87508, 0, 0),
  (2, 866259, 0, 0),
  (2, 955053, 0, 0),
  (2, 938669, 0, 0),
  (2, 407170, 0, 0),
  (2, 516606, 0, 0),
  (2, 435882, 0, 0),
  (2, 800643, 0, 0),
  (2, 434600, 0, 0),
  (2, 1004501, 0, 0),
  (2, 967337, 0, 0),
  (2, 919425, 0, 0),
  (2, 870353, 0, 0),
  (2, 1004245, 0, 0),
  (2, 873141, 0, 0),
  (2, 823949, 0, 0),
  (2, 800707, 0, 0),
  (2, 997362, 0, 0)
]

def keysAtPart45 : Array (Key) := #[
  (2, 862146, 0, 0),
  (2, 988145, 0, 0),
  (2, 513532, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 460 then (if i < 220 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 160 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0))) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))))) else (if i < 340 then (if i < 280 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0))) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0)))) else (if i < 400 then (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0))) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else keysAtPart22[i-440]?.getD (3,0,0,0)))))) else (if i < 680 then (if i < 560 then (if i < 500 then (if i < 480 then keysAtPart23[i-460]?.getD (3,0,0,0) else keysAtPart24[i-480]?.getD (3,0,0,0)) else (if i < 520 then keysAtPart25[i-500]?.getD (3,0,0,0) else (if i < 540 then keysAtPart26[i-520]?.getD (3,0,0,0) else keysAtPart27[i-540]?.getD (3,0,0,0)))) else (if i < 620 then (if i < 580 then keysAtPart28[i-560]?.getD (3,0,0,0) else (if i < 600 then keysAtPart29[i-580]?.getD (3,0,0,0) else keysAtPart30[i-600]?.getD (3,0,0,0))) else (if i < 640 then keysAtPart31[i-620]?.getD (3,0,0,0) else (if i < 660 then keysAtPart32[i-640]?.getD (3,0,0,0) else keysAtPart33[i-660]?.getD (3,0,0,0))))) else (if i < 800 then (if i < 740 then (if i < 700 then keysAtPart34[i-680]?.getD (3,0,0,0) else (if i < 720 then keysAtPart35[i-700]?.getD (3,0,0,0) else keysAtPart36[i-720]?.getD (3,0,0,0))) else (if i < 760 then keysAtPart37[i-740]?.getD (3,0,0,0) else (if i < 780 then keysAtPart38[i-760]?.getD (3,0,0,0) else keysAtPart39[i-780]?.getD (3,0,0,0)))) else (if i < 860 then (if i < 820 then keysAtPart40[i-800]?.getD (3,0,0,0) else (if i < 840 then keysAtPart41[i-820]?.getD (3,0,0,0) else keysAtPart42[i-840]?.getD (3,0,0,0))) else (if i < 880 then keysAtPart43[i-860]?.getD (3,0,0,0) else (if i < 900 then keysAtPart44[i-880]?.getD (3,0,0,0) else keysAtPart45[i-900]?.getD (3,0,0,0)))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(584, 489), (597, 493), (608, 497), (613, 501), (619, 503), (623, 507), (625, 509), (627, 513), (855, 0)],
  [(628, 521), (641, 531), (642, 535), (643, 539), (644, 545), (645, 551), (646, 555), (647, 557), (648, 559), (884, 0)],
  [(636, 521), (655, 531), (670, 535), (678, 539), (688, 545), (694, 551), (695, 555), (696, 557), (697, 559), (884, 0)],
  [(506, 407), (521, 411), (534, 415), (545, 419), (555, 425), (560, 427), (566, 431), (567, 435), (568, 437), (569, 439), (854, 0)],
  [(490, 407), (491, 411), (492, 415), (493, 419), (494, 425), (495, 427), (496, 431), (497, 435), (498, 437), (499, 439), (854, 0)],
  [(505, 407), (520, 411), (533, 415), (544, 419), (553, 425), (559, 427), (562, 431), (563, 435), (564, 437), (565, 439), (854, 0)],
  [(280, 205), (297, 209), (327, 223), (336, 229), (340, 233), (865, 0)],
  [(274, 205), (291, 209), (300, 223), (302, 229), (304, 233), (865, 0)],
  [(356, 243), (363, 247), (370, 251), (380, 261), (387, 267), (390, 271), (392, 275), (860, 0)],
  [(728, 603), (746, 613), (759, 617), (769, 621), (774, 623), (781, 627), (785, 629), (788, 633), (790, 635), (897, 0)],
  [(714, 601), (734, 605), (749, 615), (761, 619), (770, 625), (771, 629), (772, 635), (773, 637), (774, 639), (874, 0)],
  [(911, 277), (4, 3), (14, 5), (22, 7), (26, 9), (31, 11), (35, 13), (39, 27), (40, 29), (41, 31), (42, 33), (893, 0)],
  [(905, 549), (637, 521), (656, 531), (671, 535), (679, 539), (689, 545), (699, 555), (700, 557), (701, 559), (885, 0)],
  [(711, 601), (731, 605), (756, 629), (896, 0)],
  [(905, 549), (707, 603), (709, 613), (713, 621), (716, 627), (719, 635), (899, 0)],
  [(722, 605), (726, 629), (896, 0)],
  [(905, 549), (729, 613), (733, 621), (736, 627), (873, 0)],
  [(905, 549), (913, 623), (916, 617), (917, 601), (918, 603), (919, 605), (896, 628), (744, 613), (767, 621), (779, 627), (873, 0)],
  [(905, 549), (725, 603), (743, 613), (755, 617), (766, 621), (775, 627), (873, 0)],
  [(748, 615), (760, 619), (766, 625), (768, 637), (920, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(905, 549), (741, 613), (750, 627), (873, 0)],
  [(742, 619), (743, 625), (745, 637), (920, 0)],
  [(905, 549), (913, 623), (922, 621), (921, 625), (923, 615), (924, 613), (873, 626), (762, 619), (780, 637), (920, 0)],
  [(711, 601), (731, 605), (747, 615), (754, 619), (755, 625), (756, 629), (757, 635), (758, 637), (759, 639), (874, 0)],
  [(904, 529), (905, 549), (911, 277), (343, 241), (349, 243), (365, 259), (366, 261), (367, 265), (368, 267), (371, 279), (889, 0)],
  [(904, 529), (905, 549), (911, 277), (927, 251), (890, 246), (342, 241), (348, 243), (360, 265), (364, 279), (889, 0)],
  [(126, 83), (134, 89), (147, 93), (154, 97), (155, 101), (156, 103), (157, 107), (158, 113), (862, 0)],
  [(125, 83), (133, 89), (141, 93), (142, 97), (143, 101), (144, 103), (145, 107), (146, 113), (862, 0)],
  [(929, 95), (930, 91), (570, 489), (571, 493), (572, 497), (573, 501), (574, 503), (575, 507), (576, 513), (872, 0)],
  [(929, 95), (930, 91), (578, 489), (591, 493), (598, 497), (599, 501), (600, 503), (601, 507), (602, 513), (872, 0)],
  [(874, 604), (916, 617), (729, 613), (901, 0)],
  [(403, 323), (418, 327), (419, 331), (420, 335), (421, 345), (422, 347), (423, 351), (424, 355), (425, 357), (853, 0)],
  [(446, 331), (468, 355), (888, 0)],
  [(911, 277), (934, 325), (351, 243), (359, 247), (366, 251), (376, 265), (377, 267), (378, 271), (379, 275), (866, 0)],
  [(501, 407), (516, 411), (522, 415), (523, 419), (524, 425), (525, 427), (526, 431), (527, 435), (528, 437), (529, 439), (854, 0)],
  [(502, 407), (517, 411), (530, 415), (535, 419), (536, 425), (537, 427), (538, 431), (539, 435), (540, 437), (541, 439), (854, 0)],
  [(131, 83), (139, 89), (152, 93), (163, 97), (171, 101), (175, 103), (180, 107), (184, 113), (862, 0)],
  [(503, 407), (518, 411), (531, 415), (542, 419), (546, 425), (547, 427), (548, 431), (549, 435), (550, 437), (551, 439), (854, 0)],
  [(500, 407), (507, 411), (508, 415), (509, 419), (510, 425), (511, 427), (512, 431), (513, 435), (514, 437), (515, 439), (854, 0)],
  [(906, 433), (907, 405), (908, 429), (937, 413), (938, 417), (940, 423), (941, 409), (404, 327), (406, 331), (408, 335), (411, 347), (413, 351), (415, 355), (416, 357), (856, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(130, 83), (138, 89), (151, 93), (162, 97), (170, 101), (174, 103), (179, 107), (183, 113), (862, 0)],
  [(129, 83), (137, 89), (150, 93), (161, 97), (169, 101), (173, 103), (178, 107), (182, 113), (862, 0)],
  [(191, 121), (206, 125), (212, 131), (224, 135), (234, 139), (246, 145), (248, 149), (249, 155), (250, 157), (251, 159), (859, 0)],
  [(189, 121), (204, 125), (210, 131), (222, 135), (232, 139), (236, 145), (237, 149), (238, 155), (239, 157), (240, 159), (859, 0)],
  [(186, 121), (193, 125), (194, 131), (195, 135), (196, 139), (197, 145), (198, 149), (199, 155), (200, 157), (201, 159), (859, 0)],
  [(188, 121), (203, 125), (209, 131), (221, 135), (226, 139), (227, 145), (228, 149), (229, 155), (230, 157), (231, 159), (859, 0)],
  [(262, 201), (279, 205), (296, 209), (303, 215), (308, 217), (315, 219), (320, 221), (330, 225), (335, 229), (337, 233), (338, 237), (339, 239), (879, 0)],
  [(405, 323), (426, 327), (437, 331), (438, 335), (439, 345), (440, 347), (441, 351), (442, 355), (443, 357), (853, 0)],
  [(630, 521), (649, 531), (661, 535), (662, 539), (663, 545), (664, 551), (665, 555), (666, 557), (667, 559), (884, 0)],
  [(904, 529), (905, 549), (911, 277), (951, 533), (347, 241), (355, 243), (375, 259), (384, 265), (386, 267), (393, 279), (889, 0)],
  [(904, 529), (905, 549), (911, 277), (934, 325), (950, 329), (951, 533), (936, 261), (952, 275), (928, 270), (346, 241), (354, 243), (383, 265), (391, 279), (889, 0)],
  [(929, 95), (930, 91), (939, 117), (943, 115), (944, 111), (118, 83), (119, 89), (120, 93), (121, 97), (122, 101), (123, 107), (124, 113), (852, 0)],
  [(929, 95), (930, 91), (939, 117), (943, 115), (944, 111), (132, 83), (140, 89), (153, 93), (164, 97), (172, 101), (181, 107), (185, 113), (852, 0)],
  [(929, 95), (930, 91), (939, 117), (943, 115), (944, 111), (127, 83), (135, 89), (148, 93), (159, 97), (165, 101), (166, 107), (167, 113), (852, 0)],
  [(257, 201), (273, 205), (281, 209), (282, 215), (283, 217), (284, 219), (285, 221), (286, 225), (287, 229), (288, 233), (289, 237), (290, 239), (879, 0)],
  [(341, 243), (342, 247), (343, 251), (344, 261), (345, 267), (346, 271), (347, 275), (860, 0)],
  [(718, 601), (737, 605), (752, 615), (764, 619), (777, 625), (782, 629), (786, 635), (787, 637), (788, 639), (874, 0)],
  [(357, 243), (364, 247), (371, 251), (381, 261), (388, 267), (391, 271), (393, 275), (860, 0)],
  [(190, 121), (205, 125), (211, 131), (223, 135), (233, 139), (241, 145), (242, 149), (243, 155), (244, 157), (245, 159), (859, 0)],
  [(352, 243), (360, 247), (367, 251), (376, 261), (382, 267), (383, 271), (384, 275), (860, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(949, 231), (957, 207), (959, 633), (629, 521), (650, 535), (652, 539), (654, 545), (658, 555), (659, 557), (660, 559), (913, 623), (926, 617), (912, 639), (921, 625), (925, 602), (707, 601), (723, 615), (724, 619), (727, 637), (918, 0)],
  [(350, 243), (358, 247), (365, 251), (372, 261), (373, 267), (374, 271), (375, 275), (860, 0)],
  [(904, 529), (905, 549), (951, 533), (634, 521), (653, 531), (668, 535), (676, 539), (682, 545), (683, 551), (684, 553), (685, 555), (686, 557), (687, 559), (869, 0)],
  [(638, 521), (657, 531), (672, 535), (680, 539), (690, 545), (698, 551), (702, 555), (703, 557), (704, 559), (884, 0)],
  [(61, 41), (67, 47), (81, 51), (92, 55), (101, 59), (108, 65), (113, 71), (115, 75), (116, 77), (117, 79), (863, 0)],
  [(54, 41), (62, 47), (69, 51), (70, 55), (71, 59), (72, 65), (73, 71), (74, 75), (75, 77), (76, 79), (863, 0)],
  [(417, 323), (436, 327), (452, 331), (465, 335), (474, 345), (477, 347), (484, 351), (488, 355), (489, 357), (853, 0)],
  [(59, 41), (66, 47), (80, 51), (91, 55), (100, 59), (107, 65), (109, 71), (110, 75), (111, 77), (112, 79), (863, 0)],
  [(258, 201), (275, 205), (292, 209), (298, 215), (305, 219), (306, 225), (307, 229), (309, 233), (310, 237), (311, 239), (895, 0)],
  [(409, 323), (429, 327), (458, 335), (466, 347), (467, 351), (469, 357), (935, 0)],
  [(911, 277), (934, 325), (950, 329), (958, 241), (960, 279), (962, 265), (964, 259), (969, 359), (971, 217), (972, 343), (888, 354), (401, 321), (456, 333), (472, 345), (479, 349), (485, 353), (864, 274), (936, 261), (355, 243), (362, 247), (369, 251), (386, 267), (389, 271), (909, 237), (910, 215), (867, 0)],
  [(967, 73), (968, 49), (969, 359), (970, 69), (96, 57), (104, 63), (858, 0)],
  [(58, 41), (65, 47), (79, 51), (90, 55), (99, 59), (102, 65), (103, 71), (104, 75), (105, 77), (106, 79), (863, 0)],
  [(967, 73), (968, 49), (969, 359), (970, 69), (975, 63), (974, 75), (858, 56), (57, 41), (89, 55), (93, 59), (97, 77), (98, 79), (863, 0)],
  [(56, 41), (63, 47), (77, 51), (82, 55), (83, 59), (84, 65), (85, 71), (86, 75), (87, 77), (88, 79), (863, 0)],
  [(415, 323), (434, 327), (450, 331), (464, 335), (475, 347), (482, 351), (487, 357), (973, 0)],
  [(978, 355), (394, 323), (395, 327), (396, 331), (397, 335), (398, 345), (399, 347), (400, 351), (402, 357), (853, 0)],
  [(967, 73), (968, 49), (969, 359), (970, 69), (975, 63), (977, 53), (978, 355), (979, 321), (857, 56), (976, 64), (94, 0)],
  [(978, 355), (410, 323), (430, 327), (447, 331), (459, 335), (470, 347), (471, 351), (473, 357), (888, 0)],
  [(967, 73), (968, 49), (969, 359), (970, 69), (975, 63), (977, 53), (978, 355), (979, 321), (981, 345), (857, 56), (980, 50), (78, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(904, 529), (905, 549), (951, 533), (965, 543), (966, 553), (978, 355), (637, 521), (674, 537), (689, 545), (701, 559), (875, 0)],
  [(904, 529), (905, 549), (951, 533), (965, 543), (966, 553), (978, 355), (981, 345), (983, 551), (875, 544), (886, 530), (654, 0)],
  [(911, 277), (950, 329), (951, 533), (960, 279), (962, 265), (964, 259), (965, 543), (966, 553), (967, 73), (968, 49), (969, 359), (970, 69), (972, 343), (975, 63), (977, 53), (979, 321), (981, 345), (660, 531), (701, 551), (706, 555), (936, 261), (927, 251), (953, 266), (952, 275), (353, 243), (361, 247), (385, 271), (871, 0)],
  [(911, 277), (950, 329), (951, 533), (960, 279), (962, 265), (964, 259), (965, 543), (966, 553), (967, 73), (968, 49), (969, 359), (970, 69), (972, 343), (975, 63), (977, 53), (979, 321), (981, 345), (927, 251), (936, 261), (953, 266), (952, 275), (353, 243), (361, 247), (385, 271), (871, 0)],
  [(639, 521), (675, 537), (984, 0)],
  [(967, 73), (968, 49), (970, 69), (975, 63), (977, 53), (978, 355), (981, 345), (60, 41), (95, 57), (114, 79), (861, 326), (427, 333), (431, 347), (432, 349), (433, 353), (983, 551), (985, 559), (987, 555), (986, 530), (629, 521), (651, 537), (984, 0)],
  [(967, 73), (968, 49), (970, 69), (975, 63), (977, 53), (978, 355), (981, 345), (988, 71), (982, 46), (53, 41), (64, 57), (68, 79), (861, 326), (427, 333), (431, 347), (432, 349), (433, 353), (983, 551), (985, 559), (987, 555), (986, 530), (629, 521), (651, 537), (984, 0)],
  [(971, 217), (261, 201), (278, 205), (295, 209), (301, 215), (314, 219), (318, 221), (329, 225), (331, 229), (332, 233), (333, 237), (334, 239), (879, 0)],
  [(965, 543), (971, 217), (990, 227), (256, 203), (259, 221), (260, 223), (656, 551), (963, 0)],
  [(971, 217), (260, 201), (277, 205), (294, 209), (300, 215), (313, 219), (316, 221), (324, 225), (325, 229), (326, 233), (327, 237), (328, 239), (879, 0)],
  [(965, 543), (971, 217), (990, 227), (992, 223), (268, 203), (317, 221), (656, 551), (963, 0)],
  [(971, 217), (256, 201), (263, 205), (264, 209), (265, 215), (266, 219), (267, 221), (268, 225), (269, 229), (270, 233), (271, 237), (272, 239), (879, 0)],
  [(965, 543), (971, 217), (990, 227), (992, 223), (994, 203), (656, 551), (991, 201), (993, 225), (963, 220), (276, 205), (293, 209), (299, 215), (312, 219), (319, 229), (321, 233), (322, 237), (323, 239), (891, 0)],
  [(971, 217), (259, 201), (276, 205), (293, 209), (299, 215), (312, 219), (317, 225), (319, 229), (321, 233), (322, 237), (323, 239), (891, 0)],
  [(906, 433), (907, 405), (908, 429), (937, 413), (938, 417), (940, 423), (941, 409), (969, 359), (978, 355), (404, 327), (406, 331), (408, 335), (413, 351), (416, 357), (942, 438), (877, 426), (561, 0)],
  [(965, 543), (966, 553), (995, 531), (379, 261), (952, 0)],
  [(929, 95), (930, 91), (939, 117), (943, 115), (944, 111), (954, 81), (955, 119), (956, 99), (582, 489), (595, 493), (606, 497), (610, 501), (616, 503), (621, 507), (624, 513), (872, 0)],
  [(929, 95), (930, 91), (939, 117), (943, 115), (944, 111), (954, 81), (955, 119), (956, 99), (577, 489), (585, 493), (586, 497), (587, 501), (588, 503), (589, 507), (590, 513), (872, 0)],
  [(929, 95), (930, 91), (939, 117), (943, 115), (944, 111), (128, 83), (136, 89), (149, 93), (160, 97), (168, 101), (176, 107), (177, 113), (852, 0)],
  [(581, 489), (594, 493), (605, 497), (609, 501), (615, 503), (621, 509), (622, 513), (876, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(903, 515), (929, 95), (930, 91), (939, 117), (943, 115), (944, 111), (954, 81), (955, 119), (956, 99), (969, 359), (972, 343), (979, 321), (981, 345), (1001, 105), (1002, 507), (931, 487), (932, 495), (999, 509), (1000, 491), (872, 500), (611, 511), (614, 517), (887, 0)],
  [(959, 633), (727, 603), (745, 613), (758, 617), (768, 621), (773, 623), (780, 627), (784, 629), (789, 635), (897, 0)],
  [(959, 633), (724, 603), (742, 613), (754, 617), (760, 621), (761, 623), (762, 627), (763, 629), (765, 635), (897, 0)],
  [(0, 5), (1, 9), (3, 13), (4, 17), (5, 21), (7, 29), (9, 33), (878, 0)],
  [(796, 681), (817, 689), (829, 699), (839, 709), (840, 713), (842, 719), (894, 0)],
  [(791, 681), (800, 685), (801, 689), (802, 699), (803, 705), (804, 709), (805, 713), (806, 717), (807, 719), (870, 0)],
  [(929, 95), (930, 91), (939, 117), (943, 115), (944, 111), (954, 81), (955, 119), (956, 99), (10, 3), (19, 5), (29, 9), (38, 13), (43, 17), (46, 21), (50, 27), (52, 33), (892, 0)],
  [(939, 117), (943, 115), (944, 111), (949, 231), (954, 81), (955, 119), (956, 99), (957, 207), (959, 633), (971, 217), (990, 227), (992, 223), (994, 203), (996, 221), (1001, 105), (1002, 507), (931, 487), (999, 509), (933, 510), (583, 489), (596, 493), (607, 497), (626, 513), (855, 0)],
  [(903, 515), (969, 359), (972, 343), (979, 321), (981, 345), (1002, 507), (574, 487), (580, 489), (588, 491), (593, 493), (600, 495), (604, 497), (616, 509), (617, 511), (618, 513), (620, 517), (887, 0)],
  [(797, 681), (811, 685), (818, 689), (830, 699), (838, 705), (843, 709), (844, 713), (845, 717), (846, 719), (870, 0)],
  [(794, 681), (808, 685), (814, 689), (822, 699), (823, 705), (824, 709), (825, 713), (826, 717), (827, 719), (870, 0)],
  [(939, 117), (943, 115), (944, 111), (949, 231), (954, 81), (955, 119), (956, 99), (957, 207), (959, 633), (971, 217), (990, 227), (992, 223), (994, 203), (996, 221), (1001, 105), (1002, 507), (1011, 503), (916, 617), (931, 487), (999, 509), (901, 510), (583, 489), (596, 493), (607, 497), (626, 513), (855, 0)],
  [(1011, 503), (579, 489), (592, 493), (603, 497), (612, 513), (1003, 0)],
  [(1015, 501), (717, 601), (744, 613), (751, 615), (763, 619), (776, 625), (783, 635), (784, 637), (785, 639), (1014, 0)],
  [(1011, 503), (1015, 501), (1016, 629), (708, 601), (730, 615), (732, 619), (735, 625), (738, 635), (739, 637), (740, 639), (1010, 0)],
  [(1009, 35), (1013, 697), (9, 3), (18, 5), (24, 7), (34, 11), (49, 27), (51, 31), (833, 701), (1007, 0)],
  [(929, 95), (930, 91), (939, 117), (943, 115), (944, 111), (954, 81), (955, 119), (956, 99), (2, 3), (12, 5), (25, 9), (30, 13), (31, 17), (32, 21), (33, 27), (34, 33), (892, 0)],
  [(1009, 35), (1013, 697), (1019, 11), (1, 3), (11, 5), (20, 7), (27, 27), (28, 31), (833, 701), (1007, 0)],
  [(929, 95), (930, 91), (939, 117), (943, 115), (944, 111), (954, 81), (955, 119), (956, 99), (8, 3), (17, 5), (28, 9), (37, 13), (41, 17), (45, 21), (48, 27), (51, 33), (892, 0)],
  [(929, 95), (930, 91), (939, 117), (943, 115), (944, 111), (954, 81), (955, 119), (956, 99), (1009, 35), (1013, 697), (1019, 11), (1021, 31), (833, 701), (841, 717), (1007, 6), (1018, 33), (1020, 9), (21, 13), (22, 17), (23, 21), (892, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(6, 3), (16, 5), (27, 9), (36, 13), (39, 17), (44, 21), (47, 29), (49, 33), (881, 0)],
  [(978, 355), (981, 345), (407, 323), (427, 327), (444, 331), (453, 335), (454, 347), (455, 351), (457, 357), (853, 0)],
  [(911, 277), (934, 325), (950, 329), (958, 241), (960, 279), (962, 265), (964, 259), (969, 359), (971, 217), (972, 343), (979, 321), (981, 345), (1024, 333), (408, 323), (428, 327), (445, 331), (460, 347), (461, 349), (462, 351), (463, 353), (864, 274), (936, 261), (355, 243), (362, 247), (369, 251), (386, 267), (389, 271), (909, 237), (910, 215), (867, 0)],
  [(911, 277), (934, 325), (950, 329), (958, 241), (960, 279), (962, 265), (964, 259), (969, 359), (971, 217), (972, 343), (979, 321), (981, 345), (1024, 333), (1025, 335), (989, 356), (435, 327), (476, 347), (486, 353), (864, 274), (936, 261), (355, 243), (362, 247), (369, 251), (386, 267), (389, 271), (909, 237), (910, 215), (867, 0)],
  [(192, 121), (207, 125), (213, 131), (225, 135), (235, 139), (247, 145), (252, 149), (253, 155), (254, 157), (255, 159), (859, 0)],
  [(905, 549), (959, 633), (965, 543), (707, 603), (709, 613), (710, 615), (711, 617), (712, 619), (713, 621), (715, 625), (716, 627), (719, 635), (720, 637), (721, 639), (899, 0)],
  [(959, 633), (1016, 629), (723, 603), (741, 613), (747, 617), (748, 621), (749, 623), (750, 627), (753, 635), (897, 0)],
  [(949, 231), (957, 207), (959, 633), (971, 217), (990, 227), (992, 223), (994, 203), (996, 221), (1016, 629), (1017, 605), (639, 521), (673, 535), (681, 539), (691, 545), (699, 551), (705, 557), (706, 559), (913, 623), (926, 617), (1028, 601), (912, 639), (1004, 637), (1005, 619), (1029, 615), (896, 624), (725, 603), (743, 613), (766, 621), (775, 627), (778, 635), (897, 0)],
  [(187, 121), (202, 125), (208, 131), (214, 135), (215, 139), (216, 145), (217, 149), (218, 155), (219, 157), (220, 159), (859, 0)],
  [(904, 529), (905, 549), (945, 147), (946, 141), (947, 123), (948, 137), (950, 329), (958, 241), (960, 279), (961, 143), (964, 259), (969, 359), (972, 343), (979, 321), (995, 531), (1023, 27), (1024, 333), (1027, 153), (1030, 555), (1031, 133), (412, 349), (414, 353), (997, 424), (915, 551), (936, 261), (504, 407), (519, 411), (532, 415), (543, 419), (552, 427), (554, 431), (556, 435), (557, 437), (558, 439), (998, 275), (1006, 3), (914, 17), (1022, 4), (13, 13), (15, 21), (880, 0)],
  [(416, 323), (451, 331), (480, 349), (483, 351), (1026, 0)],
  [(967, 73), (968, 49), (969, 359), (970, 69), (975, 63), (977, 53), (978, 355), (979, 321), (981, 345), (1025, 335), (1033, 357), (53, 47), (55, 51), (57, 57), (60, 71), (858, 0)],
  [(945, 147), (946, 141), (947, 123), (948, 137), (961, 143), (995, 531), (1024, 333), (1027, 153), (1030, 555), (1031, 133), (406, 323), (448, 349), (449, 353), (915, 551), (1034, 41), (986, 0)],
  [(945, 147), (946, 141), (947, 123), (948, 137), (961, 143), (995, 531), (1024, 333), (1025, 335), (1027, 153), (1030, 555), (1031, 133), (1033, 357), (1035, 331), (1034, 41), (915, 551), (989, 350), (478, 349), (481, 353), (986, 0)],
  [(940, 423), (1013, 697), (1036, 322), (812, 685), (820, 689), (836, 701), (841, 705), (848, 709), (850, 713), (997, 424), (504, 407), (519, 411), (543, 419), (552, 427), (554, 431), (556, 435), (557, 437), (558, 439), (882, 0)],
  [(905, 549), (945, 147), (946, 141), (947, 123), (948, 137), (961, 143), (965, 543), (995, 531), (1008, 683), (1012, 707), (1013, 697), (1027, 153), (1030, 555), (1031, 133), (1037, 717), (798, 681), (819, 689), (831, 699), (834, 701), (839, 705), (847, 713), (849, 719), (915, 551), (883, 0)],
  [(904, 529), (905, 549), (945, 147), (946, 141), (947, 123), (948, 137), (961, 143), (965, 543), (966, 553), (995, 531), (1008, 683), (1012, 707), (1013, 697), (1027, 153), (1030, 555), (1031, 133), (1037, 717), (793, 681), (815, 699), (816, 701), (817, 705), (821, 719), (915, 551), (898, 0)],
  [(940, 423), (1013, 697), (1036, 322), (1038, 709), (1039, 689), (792, 685), (795, 701), (796, 705), (799, 713), (997, 424), (504, 407), (519, 411), (543, 419), (552, 427), (554, 431), (556, 435), (557, 437), (558, 439), (882, 0)],
  [(904, 529), (905, 549), (945, 147), (946, 141), (947, 123), (948, 137), (961, 143), (965, 543), (966, 553), (995, 531), (1008, 683), (1012, 707), (1013, 697), (1027, 153), (1030, 555), (1031, 133), (1037, 717), (1040, 681), (832, 699), (835, 701), (840, 705), (851, 719), (915, 551), (898, 0)],
  [(940, 423), (945, 147), (946, 141), (947, 123), (948, 137), (961, 143), (965, 543), (995, 531), (1008, 683), (1012, 707), (1013, 697), (1027, 153), (1030, 555), (1031, 133), (1036, 322), (1037, 717), (1038, 709), (1039, 689), (1040, 681), (1041, 713), (915, 551), (997, 424), (504, 407), (519, 411), (543, 419), (552, 427), (554, 431), (556, 435), (557, 437), (558, 439), (882, 684), (809, 699), (813, 719), (868, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(1037, 717), (1038, 709), (1039, 689), (1040, 681), (1041, 713), (1042, 700), (810, 685), (828, 699), (837, 719), (870, 0)],
  [(904, 529), (905, 549), (945, 147), (946, 141), (947, 123), (948, 137), (961, 143), (965, 543), (995, 531), (1008, 683), (1012, 707), (1013, 697), (1027, 153), (1030, 555), (1031, 133), (1036, 322), (1037, 717), (1041, 713), (1043, 704), (915, 551), (829, 699), (833, 701), (842, 719), (1018, 33), (900, 544), (669, 535), (677, 539), (692, 557), (693, 559), (1032, 0)],
  [(904, 529), (905, 549), (940, 423), (945, 147), (946, 141), (947, 123), (948, 137), (951, 533), (961, 143), (966, 553), (995, 531), (1027, 153), (1030, 555), (1031, 133), (1036, 322), (1044, 520), (915, 551), (997, 424), (631, 535), (632, 537), (633, 541), (635, 545), (640, 557), (543, 419), (552, 427), (558, 439), (902, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 983 then (if i < 943 then (if i < 923 then hintsAtPart0[i-903]?.getD [] else hintsAtPart1[i-923]?.getD []) else (if i < 963 then hintsAtPart2[i-943]?.getD [] else hintsAtPart3[i-963]?.getD [])) else (if i < 1023 then (if i < 1003 then hintsAtPart4[i-983]?.getD [] else hintsAtPart5[i-1003]?.getD []) else (if i < 1043 then hintsAtPart6[i-1023]?.getD [] else hintsAtPart7[i-1043]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (903+i)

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
theorem allSeedsChunk896 : (List.range' 896 7).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 903) : testSeed i = true := by
  have partition : List.range 903 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 16) ++ (List.range' 624 16) ++ (List.range' 640 16) ++ (List.range' 656 16) ++ (List.range' 672 16) ++ (List.range' 688 16) ++ (List.range' 704 16) ++ (List.range' 720 16) ++ (List.range' 736 16) ++ (List.range' 752 16) ++ (List.range' 768 16) ++ (List.range' 784 16) ++ (List.range' 800 16) ++ (List.range' 816 16) ++ (List.range' 832 16) ++ (List.range' 848 16) ++ (List.range' 864 16) ++ (List.range' 880 16) ++ (List.range' 896 7) := by decide +kernel
  have all : (List.range 903).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576, allSeedsChunk592, allSeedsChunk608, allSeedsChunk624, allSeedsChunk640, allSeedsChunk656, allSeedsChunk672, allSeedsChunk688, allSeedsChunk704, allSeedsChunk720, allSeedsChunk736, allSeedsChunk752, allSeedsChunk768, allSeedsChunk784, allSeedsChunk800, allSeedsChunk816, allSeedsChunk832, allSeedsChunk848, allSeedsChunk864, allSeedsChunk880, allSeedsChunk896]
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
theorem allRupChunk132 : (List.range' 132 11).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 143) : testRup i = true := by
  have partition : List.range 143 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 11) := by decide +kernel
  have all : (List.range 143).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 903 1045 allSeeds
  · intro j lo hi
    have check := allRup (j-903) (by omega)
    have e : 903+(j-903) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30686_aux

theorem PEqualNP.Outside.L_lib_30686 :
    let N : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [4, 15], [5, 16], [6, 17], [7, 8], [8, 18], [9, 10], [10, 19], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [8, 9], [0, 10]]
    ∀ M : List (List ℕ), M.length = 20 →
      (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 11 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30686_aux.verified M hM
