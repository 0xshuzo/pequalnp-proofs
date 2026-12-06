import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29923_aux
def base : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 11], [5, 12], [0, 6], [0, 13], [1, 8], [2, 9], [1, 2], [2, 3], [4, 5], [5, 6], [0, 14], [0, 1]]
def n : ℕ := 15
def s : ℕ := 4
def t : ℕ := 7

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
  [5, 13],
  [5, 17],
  [5, 19],
  [5, 21],
  [5, 23],
  [5, 25],
  [5, 27],
  [5, 29],
  [7, 13],
  [7, 17],
  [7, 19],
  [7, 25],
  [7, 27],
  [7, 29],
  [11, 13],
  [11, 17],
  [11, 19],
  [11, 25]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [11, 27],
  [11, 29],
  [13, 17],
  [13, 19],
  [13, 21],
  [13, 23],
  [13, 25],
  [13, 27],
  [13, 29],
  [17, 19],
  [17, 21],
  [17, 23],
  [17, 25],
  [17, 27],
  [17, 29],
  [19, 21],
  [19, 23],
  [19, 25],
  [19, 27],
  [19, 29]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [21, 25],
  [21, 27],
  [21, 29],
  [23, 25],
  [23, 27],
  [23, 29],
  [25, 27],
  [25, 29],
  [27, 29],
  [31, 37],
  [31, 39],
  [31, 41],
  [31, 43],
  [31, 45],
  [31, 47],
  [31, 49],
  [31, 53],
  [31, 55],
  [31, 57],
  [31, 59]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [37, 39],
  [37, 41],
  [37, 43],
  [37, 45],
  [37, 47],
  [37, 49],
  [37, 55],
  [37, 57],
  [37, 59],
  [39, 41],
  [39, 45],
  [39, 47],
  [39, 53],
  [41, 43],
  [41, 45],
  [41, 47],
  [41, 49],
  [41, 53],
  [41, 55],
  [41, 57]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [41, 59],
  [43, 45],
  [43, 47],
  [43, 53],
  [45, 49],
  [45, 53],
  [45, 55],
  [45, 57],
  [45, 59],
  [47, 49],
  [47, 53],
  [47, 55],
  [47, 57],
  [47, 59],
  [49, 53],
  [53, 55],
  [53, 57],
  [53, 59],
  [61, 63],
  [61, 73]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [61, 81],
  [61, 85],
  [61, 87],
  [61, 89],
  [63, 71],
  [63, 73],
  [63, 77],
  [63, 79],
  [63, 81],
  [63, 83],
  [63, 85],
  [63, 87],
  [63, 89],
  [71, 73],
  [71, 81],
  [71, 85],
  [71, 87],
  [71, 89],
  [73, 77],
  [73, 79]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [73, 81],
  [73, 83],
  [73, 85],
  [73, 87],
  [73, 89],
  [77, 81],
  [77, 85],
  [77, 87],
  [77, 89],
  [79, 81],
  [79, 85],
  [79, 87],
  [79, 89],
  [81, 83],
  [81, 85],
  [81, 87],
  [81, 89],
  [83, 85],
  [83, 87],
  [83, 89]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [85, 87],
  [85, 89],
  [91, 103],
  [91, 115],
  [91, 117],
  [91, 119],
  [93, 95],
  [93, 101],
  [95, 103],
  [95, 111],
  [95, 115],
  [95, 117],
  [95, 119],
  [101, 103],
  [101, 111],
  [101, 115],
  [101, 117],
  [101, 119],
  [103, 107],
  [103, 109]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [107, 115],
  [107, 117],
  [107, 119],
  [109, 115],
  [109, 117],
  [109, 119],
  [153, 155],
  [153, 159],
  [153, 165],
  [153, 167],
  [153, 169],
  [153, 171],
  [153, 175],
  [153, 177],
  [153, 179],
  [155, 157],
  [155, 159],
  [155, 165],
  [155, 167],
  [155, 169]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [155, 171],
  [155, 173],
  [155, 175],
  [155, 177],
  [155, 179],
  [157, 175],
  [157, 177],
  [157, 179],
  [159, 165],
  [159, 167],
  [159, 169],
  [159, 171],
  [159, 175],
  [159, 177],
  [159, 179],
  [165, 167],
  [165, 169],
  [165, 171],
  [165, 175],
  [165, 177]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [165, 179],
  [167, 169],
  [167, 171],
  [167, 175],
  [167, 177],
  [167, 179],
  [169, 171],
  [169, 175],
  [169, 177],
  [169, 179],
  [171, 175],
  [171, 177],
  [171, 179],
  [173, 175],
  [175, 177],
  [175, 179],
  [183, 185],
  [183, 197],
  [183, 205],
  [185, 187]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [185, 189],
  [185, 191],
  [185, 195],
  [185, 199],
  [185, 201],
  [185, 203],
  [185, 209],
  [187, 197],
  [187, 205],
  [189, 195],
  [189, 197],
  [189, 209],
  [191, 195],
  [191, 197],
  [191, 205],
  [195, 197],
  [195, 205],
  [195, 209],
  [197, 201],
  [197, 203]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [197, 205],
  [197, 209],
  [199, 205],
  [201, 205],
  [203, 205],
  [205, 209],
  [271, 277],
  [271, 279],
  [271, 283],
  [271, 291],
  [271, 295],
  [271, 297],
  [271, 299],
  [277, 283],
  [277, 285],
  [277, 295],
  [277, 297],
  [277, 299],
  [279, 283],
  [279, 285]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [279, 291],
  [279, 297],
  [279, 299],
  [281, 283],
  [281, 295],
  [281, 297],
  [281, 299],
  [283, 285],
  [283, 291],
  [283, 293],
  [283, 295],
  [285, 291],
  [285, 295],
  [285, 297],
  [285, 299],
  [291, 295],
  [291, 297],
  [291, 299],
  [293, 295],
  [293, 297]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [293, 299],
  [295, 297],
  [295, 299],
  [301, 309],
  [301, 313],
  [301, 319],
  [301, 323],
  [301, 325],
  [301, 327],
  [301, 329],
  [309, 311],
  [309, 315],
  [309, 317],
  [309, 323],
  [311, 313],
  [311, 315],
  [311, 317],
  [311, 319],
  [311, 323],
  [311, 325]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [311, 327],
  [311, 329],
  [313, 315],
  [313, 317],
  [313, 323],
  [315, 317],
  [315, 319],
  [315, 323],
  [315, 325],
  [315, 327],
  [315, 329],
  [317, 319],
  [317, 323],
  [317, 325],
  [317, 327],
  [317, 329],
  [319, 323],
  [323, 325],
  [323, 327],
  [323, 329]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [331, 333],
  [331, 335],
  [331, 343],
  [331, 347],
  [331, 355],
  [331, 357],
  [331, 359],
  [333, 335],
  [333, 347],
  [333, 349],
  [333, 355],
  [335, 343],
  [335, 351],
  [335, 355],
  [335, 357],
  [335, 359],
  [337, 355],
  [343, 347],
  [343, 349],
  [343, 355]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [347, 351],
  [347, 355],
  [347, 357],
  [347, 359],
  [349, 355],
  [349, 357],
  [349, 359],
  [351, 355],
  [355, 357],
  [355, 359],
  [361, 369],
  [361, 387],
  [361, 389],
  [363, 369],
  [363, 387],
  [363, 389],
  [365, 387],
  [367, 369],
  [367, 387],
  [367, 389]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [369, 375],
  [369, 381],
  [369, 383],
  [369, 387],
  [369, 389],
  [375, 387],
  [375, 389],
  [377, 387],
  [377, 389],
  [379, 387],
  [379, 389],
  [381, 387],
  [381, 389],
  [383, 387],
  [383, 389],
  [387, 389],
  [393, 395],
  [393, 399],
  [393, 407],
  [393, 415]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [395, 397],
  [395, 401],
  [395, 405],
  [395, 413],
  [397, 399],
  [397, 407],
  [397, 415],
  [399, 401],
  [399, 405],
  [399, 413],
  [401, 407],
  [401, 415],
  [405, 407],
  [405, 415],
  [407, 411],
  [407, 413],
  [409, 411],
  [413, 415],
  [425, 431],
  [425, 435]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [425, 443],
  [427, 429],
  [427, 431],
  [427, 433],
  [427, 435],
  [427, 437],
  [427, 439],
  [427, 441],
  [427, 443],
  [429, 431],
  [429, 435],
  [429, 443],
  [431, 433],
  [431, 435],
  [431, 437],
  [431, 439],
  [431, 441],
  [431, 443],
  [431, 445],
  [433, 435]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [433, 437],
  [433, 439],
  [433, 441],
  [433, 443],
  [435, 439],
  [435, 441],
  [435, 443],
  [435, 445],
  [437, 441],
  [437, 443],
  [437, 445],
  [439, 441],
  [439, 443],
  [439, 445],
  [441, 443],
  [443, 445],
  [62, 72, 80, 84, 86, 88],
  [276, 278, 282, 290, 294, 296, 298],
  [426, 430, 434, 436, 438, 440, 442],
  [278, 282, 290, 294, 296, 298]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [6, 10, 16, 18, 20, 22, 26, 28, 154, 158, 174],
  [94, 100, 152, 156, 164, 166, 168, 170, 174, 176, 178],
  [36, 38, 40, 52, 152, 164, 166, 168, 174, 176, 178],
  [30, 36, 40, 44, 46, 48, 52],
  [70, 82, 84, 152, 154, 164, 166, 168, 170, 176, 178],
  [70, 82, 152, 154, 164, 166, 168, 170, 174, 176, 178],
  [152, 164, 170, 176, 178, 308, 310, 316, 318, 322, 324],
  [152, 154, 156, 164, 166, 168, 170, 172, 176, 178, 354],
  [182, 186, 190, 194, 196, 198, 200, 202, 208],
  [4, 6, 10, 16, 18, 20, 22, 158, 174, 176, 178],
  [300, 310, 314, 316, 322],
  [36, 38, 42, 54, 56, 58, 430, 434, 436, 438, 442],
  [6, 20, 22, 28, 330, 334, 342, 346, 348, 354, 356],
  [4, 16, 18, 26, 28, 60, 70, 72, 80, 82, 84],
  [6, 12, 18, 20, 26, 28, 90, 94, 100, 106, 114],
  [12, 18, 24, 26, 28, 30, 36, 38, 40, 46, 52],
  [16, 18, 26, 28, 30, 36, 38, 40, 42, 52, 54],
  [92, 102, 110, 114, 116, 118, 300, 310, 314, 316, 318],
  [102, 114, 116, 118, 424, 426, 430, 434, 436, 438, 440],
  [426, 430, 434, 440, 442]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [60, 62, 70, 80, 82, 426, 428, 430, 440, 442],
  [6, 20, 22, 24, 26, 28, 330, 334, 342, 346, 348, 360, 364, 368, 376, 378],
  [4, 12, 16, 18, 26, 28, 60, 70, 80, 82, 84],
  [12, 24, 26, 28, 30, 36, 38, 40, 46, 48, 52],
  [16, 18, 28, 30, 36, 38, 40, 42, 52, 54, 56],
  [62, 70, 80, 82, 84, 86, 88, 154, 164, 166, 168],
  [182, 186, 190, 194, 200, 202, 208],
  [152, 164, 166, 168, 170, 176, 178, 308, 310, 322, 324],
  [6, 12, 20, 22, 24, 26, 28, 330, 334, 346, 348],
  [4, 12, 16, 18, 24, 26, 28, 60, 70, 80, 82],
  [62, 70, 72, 78, 80, 82, 184, 194, 196, 204, 208, 362, 366, 368, 378, 380, 382],
  [360, 362, 366, 374, 380, 382, 386, 388],
  [4, 16, 18, 20, 28, 60, 70, 72, 82, 84, 86],
  [30, 40, 44, 46, 48, 62, 72, 82, 84, 86, 88],
  [30, 44, 46, 48, 62, 70, 72, 82, 84, 86, 88],
  [44, 46, 48, 60, 62, 70, 72, 82, 84, 86, 88],
  [308, 312, 316, 318, 322, 324, 326, 328, 430, 434, 440],
  [38, 42, 46, 48, 54, 56, 58, 426, 430, 434, 442],
  [4, 6, 12, 16, 18, 20, 22, 24, 188, 190, 208, 330, 356, 358],
  [60, 62, 72, 78, 80, 84, 152, 156, 158, 168, 170, 174, 426, 428, 432, 438, 440, 444]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [62, 70, 80, 82, 86, 88, 154, 164, 166, 168, 174],
  [6, 12, 20, 24, 26, 28, 90, 94, 100, 106, 108],
  [36, 38, 40, 46, 52, 54, 152, 164, 168, 176, 178],
  [6, 10, 20, 22, 26, 28, 154, 158, 166, 168, 174],
  [36, 40, 44, 46, 48, 52, 152, 158, 174, 176, 178],
  [16, 18, 30, 36, 38, 40, 42, 52, 54, 56, 58],
  [30, 36, 40, 44, 46, 52],
  [62, 70, 78, 80, 82, 154, 164, 166, 174, 176, 178],
  [6, 10, 18, 20, 22, 26, 28, 154, 158, 166, 174],
  [342, 354, 356, 358, 424, 426, 434, 436, 438, 440, 442],
  [152, 156, 164, 168, 170, 172, 176, 178, 334, 346, 354],
  [70, 76, 78, 80, 82, 84, 152, 154, 164, 176, 178, 270, 282, 284, 296, 298],
  [392, 396, 400, 404, 410, 412],
  [278, 282, 294, 296, 298],
  [308, 310, 312, 322, 324, 326, 328, 434, 436, 438, 440],
  [38, 42, 54, 56, 392, 396, 400, 404, 406, 408, 412],
  [30, 36, 44, 46, 48, 52, 332, 342, 354, 356, 358],
  [36, 44, 46, 48, 52, 330, 332, 342, 354, 356, 358],
  [314, 316, 318, 322, 330, 332, 342, 350, 354, 356, 358],
  [4, 16, 18, 20, 60, 70, 72, 82, 84, 86, 88]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [308, 312, 324, 326, 328, 430, 434, 436, 438, 440, 442],
  [4, 6, 16, 18, 20, 22, 24, 28, 330, 342, 356, 360, 368, 386],
  [270, 276, 278, 280, 290, 292, 424, 426, 428, 430, 440, 442],
  [70, 76, 78, 82, 84, 152, 154, 164, 170, 176, 178, 270, 282, 284, 290, 296, 298],
  [36, 38, 42, 52, 54, 56, 58, 430, 434, 436, 438],
  [60, 62, 70, 80, 330, 332, 336, 350, 426, 428, 430, 440],
  [342, 356, 358, 368, 386, 388, 424, 426, 434, 436, 438, 440, 442, 444],
  [4, 6, 10, 12, 16, 18, 20, 22, 28, 188, 204, 362, 364, 366, 374, 376, 378, 380, 382, 388],
  [62, 70, 72, 78, 80, 82, 88, 184, 194, 196, 204, 362, 366, 368, 378, 380, 382, 388],
  [6, 10, 12, 16, 18, 20, 22, 26, 362, 366, 374, 376, 378, 380, 382, 386, 394, 398, 414],
  [301, 316, 318, 322, 324, 326, 328, 430, 434, 440],
  [325],
  [319],
  [55],
  [153, 6, 22, 26, 28, 10, 20],
  [166, 174, 36, 38, 52, 168, 40, 6, 22, 26, 28, 10, 20, 158],
  [355, 6, 22, 24, 26, 28, 12, 20],
  [285],
  [79],
  [271]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [77],
  [333, 354, 172, 152, 168, 176, 164, 156, 170, 178],
  [41, 342, 332, 354, 356, 358],
  [317, 322, 166, 152, 176, 164, 170, 168, 178],
  [322, 350, 166, 152, 176, 164, 170, 168, 354, 178, 332, 342, 330, 356, 358],
  [115, 156, 164, 152, 166, 168, 170, 174, 176, 178],
  [323, 92, 114, 116, 118, 110, 102],
  [354, 322, 152, 176, 164, 170, 168, 166, 178, 172, 156, 334],
  [17, 28, 22, 330, 6, 26, 346, 20, 334, 348],
  [29, 88, 60, 70, 72, 82, 84, 86],
  [18, 4, 70, 28, 16, 80, 72, 60, 82, 84, 86],
  [111, 156, 164, 152, 166, 168, 170, 174, 176, 178],
  [322, 354, 176, 164, 170, 168, 166, 178, 172, 156, 152, 174, 158],
  [95, 323],
  [323, 156, 164, 152, 166, 168, 170, 174, 176, 178],
  [19, 355],
  [23, 70, 86, 84, 80, 72, 60, 82],
  [5, 88, 80, 72, 84, 86, 334, 346, 330, 348],
  [88, 86, 72, 84, 80, 176, 164, 178, 152, 282, 296, 298],
  [17, 348, 330, 334, 346]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [28, 334, 346, 330, 348, 70, 18, 80, 72, 60, 82, 84, 86],
  [86, 72, 178, 80, 176, 84, 164, 152, 282, 296, 298],
  [29, 158, 176, 178, 174],
  [4, 20, 16, 18, 22, 158, 174, 176, 178, 80, 70, 72, 60, 82, 84],
  [20, 22, 346, 334, 330, 348, 18, 158, 174, 176, 178, 80, 70, 72, 60, 82, 84],
  [21, 70, 80, 84, 82, 60, 72],
  [72, 164, 84, 176, 178, 80, 152, 282, 296, 298],
  [23, 70, 80, 82, 60],
  [13, 174, 176, 178, 158],
  [4, 18, 16, 158, 174, 176, 178, 80, 70, 60, 82, 84],
  [164, 176, 178, 80, 84, 152, 282, 296, 298],
  [5, 154, 166, 174, 168, 158],
  [61],
  [71],
  [83],
  [293, 298, 80, 84, 152, 176, 164, 178],
  [435, 276, 294, 290, 292, 278, 280],
  [317, 438, 434, 436, 440],
  [37, 430, 434, 426, 442],
  [47, 430, 434, 442, 436, 438]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [49],
  [439, 58, 56, 38, 42, 46],
  [25, 30, 36, 42, 40, 38, 52, 56, 58],
  [19, 30, 46, 52, 36, 40],
  [30, 52, 46, 36, 40],
  [343, 6, 24, 22, 12, 26, 28, 20],
  [335, 52, 36, 44, 46],
  [81, 44, 46],
  [331, 440, 436, 434, 442, 424, 438, 426],
  [359, 17],
  [17, 354, 434, 436, 440, 442, 334, 342, 426, 438, 424],
  [177, 174, 16, 10, 22, 6, 28, 26, 20, 18],
  [175, 178, 40, 46, 52, 152, 176, 36],
  [85, 174, 164, 166, 154, 168],
  [62, 164, 80, 166, 154, 168, 428, 152, 426, 170, 174, 156, 158, 432, 438, 440, 444],
  [177, 18, 28, 348, 346, 80, 330, 334, 428, 426, 432, 438, 440, 444],
  [158, 152, 62, 154, 428, 80, 426, 174, 432, 438, 440, 444, 18, 4, 176, 16, 84],
  [159, 62, 80],
  [174, 62, 80, 428, 426, 432, 438, 440, 444, 18, 16, 10, 20, 4, 176, 6],
  [175, 52, 46, 40, 36]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [178, 62, 176, 36, 46, 40, 52],
  [62, 176, 426, 432, 440, 444, 428, 36, 46, 40, 52],
  [17, 168, 174, 154, 166, 158],
  [179, 28, 84, 80, 72, 86],
  [158, 28, 20, 84, 178, 176, 36, 46, 40, 52],
  [176, 52, 40, 36, 46, 426, 432, 440, 444, 428],
  [19, 168, 174, 154, 166, 158],
  [63, 16, 20, 4, 18],
  [429, 58, 56, 38, 42, 46],
  [427, 58, 56, 36, 38, 42],
  [152, 164, 428, 432, 440, 166, 62, 168, 174, 154, 80, 438, 426, 444],
  [11, 80],
  [25, 432, 428, 440, 438, 426, 444, 174, 18, 16, 176, 4, 62, 80],
  [432, 444, 428, 440, 438, 426, 80, 174, 18, 16, 176, 4, 62, 28, 12],
  [433, 58, 56, 36, 38, 42],
  [7, 444, 432, 438, 426, 80, 174, 18, 16, 176, 4, 62, 440, 428],
  [444, 440, 432, 438, 426, 80, 174, 18, 16, 176, 4, 62, 428],
  [445, 58, 56, 36, 38, 42],
  [441, 58, 56, 36, 38, 42],
  [168, 166, 354, 176, 174, 158, 10, 6, 22, 28, 20, 26]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [347, 442, 436, 440, 434, 424, 438, 426],
  [171, 62, 444, 80, 428, 426, 440, 432, 438],
  [179, 80, 444, 426, 438, 428, 432, 440],
  [21, 80],
  [4, 168, 432, 440, 166, 428, 174, 80, 438, 426, 444, 18, 16],
  [168, 28, 26, 166, 174, 16, 18, 432, 440, 428, 80, 438, 426, 444],
  [28, 166, 16, 80, 18, 174, 26, 432, 440, 428, 438, 426, 444],
  [166, 174, 438, 426, 80, 444, 440, 18, 432, 16, 428, 26],
  [174, 26, 438, 426, 80, 444, 18, 16, 440, 428, 432],
  [7, 346, 334, 348, 80, 330],
  [407],
  [57],
  [43],
  [412, 396, 404, 400, 392, 38],
  [205],
  [387, 366, 20, 10, 4, 22, 28, 18, 6, 12, 188, 16, 364, 378],
  [383, 434, 342, 358, 426, 424, 356, 444, 436, 438, 440, 442],
  [386, 388, 38, 434, 342, 358, 426, 424, 356, 436, 438, 440, 442, 444],
  [388, 72, 196, 62, 80, 88, 184, 194, 38, 434, 342, 358, 426, 424, 356, 436, 438, 440, 442, 444],
  [349, 41]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [29, 376, 414, 382, 398, 394, 374, 362, 380, 366, 386, 378],
  [18, 16, 342, 386, 356, 6, 368, 360, 376, 26, 382, 366, 378, 380, 362, 374, 394, 398, 414, 438, 426, 80, 444, 440, 428, 432],
  [175, 354],
  [331, 41],
  [26, 346, 334, 330, 80, 348, 438, 426, 444, 174, 440, 428, 432],
  [346, 174, 428, 440, 438, 426, 444, 80, 432, 348, 330, 334],
  [354, 41, 428, 440, 438, 426, 444, 80, 432, 334],
  [386, 24, 356, 342, 16, 18, 22, 20, 6, 330, 4, 28, 38, 434, 358, 426, 424, 436, 438, 440, 442, 444],
  [27, 80, 62, 72, 444, 442, 440, 356, 342, 330, 38, 434, 358, 426, 424, 436, 438],
  [387, 4, 62, 72, 16, 80, 18, 12, 6, 28],
  [386, 342, 16, 18, 6, 356, 26, 394, 398, 414, 438, 426, 80, 444, 440, 428, 432, 38, 434, 358, 424, 436, 442],
  [28, 62, 72, 80, 18, 387, 348, 330, 346, 334, 342, 26],
  [189, 80, 368, 62, 72, 380, 362, 366, 378, 382],
  [194, 196, 72, 62, 80, 88, 388, 38, 434, 342, 358, 426, 424, 356, 436, 438, 440, 442, 444],
  [195, 12, 16, 18, 4, 22, 20, 6, 24, 358, 330, 356],
  [46, 36, 394, 398, 414, 38, 52, 30],
  [197],
  [185],
  [39],
  [431, 356, 358, 440, 354, 342, 426, 438]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [281, 296, 72, 178, 80, 152, 176, 164, 84],
  [299, 280, 430, 442, 440, 426, 428],
  [296, 164, 430, 442, 426, 428, 80, 152, 176, 440, 178],
  [297, 442, 430, 440, 426, 428],
  [176, 442, 354, 6, 26, 80, 430, 28, 426, 428, 440],
  [177, 19],
  [357, 330, 174, 80, 26, 438, 426, 444, 346, 440, 428, 432],
  [442, 428, 80, 426, 440, 26, 354, 342, 6, 176, 28],
  [359, 346, 174, 80, 438, 426, 444, 26, 440, 428, 432],
  [115, 24, 6, 26, 28, 20, 12],
  [109, 434, 424, 440, 426, 430, 438, 436],
  [103, 12, 24, 6, 26, 28, 20],
  [435, 28, 80, 176, 26, 354, 342, 6],
  [442, 426, 440, 80, 26, 354, 342, 6, 176, 28],
  [119, 12, 24, 6, 26, 28, 20],
  [426, 440, 6, 26, 28, 12, 24, 80, 354, 176],
  [315, 436, 434, 440, 430, 442, 438],
  [329],
  [37, 62, 88, 86, 72, 84],
  [53, 62, 86, 84, 72, 88]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [29, 174, 426, 432, 444, 438, 440, 428],
  [41, 62, 86, 84, 72, 88],
  [415],
  [399],
  [395],
  [432, 444, 16, 6, 80, 426, 438, 440, 18, 26, 428],
  [433],
  [81, 29],
  [431, 6, 16, 26, 80, 18],
  [29, 434, 440, 426],
  [16, 18, 80, 26, 28, 438, 444, 426, 440, 428],
  [17, 26, 20, 426, 440, 434, 430],
  [26, 430, 426, 80, 434, 440],
  [174, 428, 440, 80, 438, 426, 444, 18, 16, 4, 6],
  [430, 80, 426, 440, 434],
  [18, 16, 440, 434, 426, 80, 6],
  [19, 80, 426, 440],
  [26, 354, 434, 440, 426, 80],
  [354, 80, 440, 426, 434],
  [80, 434, 440, 426]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [31, 81],
  [355, 36, 30, 40, 52],
  [349, 442, 434, 440, 426, 342, 438],
  [442, 346, 434, 440, 438, 12, 26, 330, 20, 22, 426, 6],
  [443, 52, 36, 58],
  [19, 434, 440, 426],
  [434, 426, 440],
  [168, 166, 170, 176, 174, 36, 20, 26, 6, 22, 40, 28, 10, 52],
  [166, 170, 174, 22, 18, 10, 6, 20, 28, 26, 176, 36, 40, 52],
  [299, 426, 440],
  [291],
  [278, 282, 426, 440],
  [18, 81, 282, 176, 170, 154, 298, 296, 22, 6, 20, 28, 26, 36, 40, 52, 30],
  [167, 81, 282, 176, 170, 154, 298, 296, 152],
  [40, 22, 176, 170, 154, 36, 20, 26, 6, 282, 28, 52, 426, 440],
  [41],
  [179, 28, 36, 30, 52],
  [19, 154, 174, 166, 36, 282, 440, 52, 426],
  [154, 81, 282, 298, 296, 152, 166],
  [81, 296, 166, 282, 298, 152]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [30, 28, 166, 80, 174, 36, 52],
  [31, 174, 166],
  [174, 36, 52, 166, 80],
  [36, 52, 166, 80],
  [327],
  [323, 430, 440, 438, 442, 436, 434],
  [441, 58, 46],
  [434, 430, 440, 438, 80],
  [175, 442, 80, 428, 430, 426, 440],
  [165, 18, 20, 63],
  [16, 426, 438, 80, 174, 440, 428, 444, 63],
  [430, 80, 166, 428, 440, 438],
  [37, 166],
  [80, 166],
  [283, 435],
  [166, 30],
  [435, 167],
  [440, 176, 178, 434],
  [167],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 360 then (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])))) else (if i < 260 then (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD [])) else (if i < 300 then (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []) else (if i < 320 then rowsAtPart15[i-300]?.getD [] else (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []))))) else (if i < 540 then (if i < 440 then (if i < 400 then (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD []) else (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD [])) else (if i < 480 then (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []) else (if i < 500 then rowsAtPart24[i-480]?.getD [] else (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD [])))) else (if i < 620 then (if i < 580 then (if i < 560 then rowsAtPart27[i-540]?.getD [] else rowsAtPart28[i-560]?.getD []) else (if i < 600 then rowsAtPart29[i-580]?.getD [] else rowsAtPart30[i-600]?.getD [])) else (if i < 660 then (if i < 640 then rowsAtPart31[i-620]?.getD [] else rowsAtPart32[i-640]?.getD []) else (if i < 680 then rowsAtPart33[i-660]?.getD [] else (if i < 700 then rowsAtPart34[i-680]?.getD [] else rowsAtPart35[i-700]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 3),
  (1, 0, 2, 5),
  (1, 0, 2, 6),
  (1, 0, 2, 8),
  (1, 0, 2, 9),
  (1, 0, 2, 10),
  (1, 0, 2, 11),
  (1, 0, 2, 12),
  (1, 0, 2, 13),
  (1, 0, 2, 14),
  (1, 0, 3, 6),
  (1, 0, 3, 8),
  (1, 0, 3, 9),
  (1, 0, 3, 12),
  (1, 0, 3, 13),
  (1, 0, 3, 14),
  (1, 0, 5, 6),
  (1, 0, 5, 8),
  (1, 0, 5, 9),
  (1, 0, 5, 12)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 5, 13),
  (1, 0, 5, 14),
  (1, 0, 6, 8),
  (1, 0, 6, 9),
  (1, 0, 6, 10),
  (1, 0, 6, 11),
  (1, 0, 6, 12),
  (1, 0, 6, 13),
  (1, 0, 6, 14),
  (1, 0, 8, 9),
  (1, 0, 8, 10),
  (1, 0, 8, 11),
  (1, 0, 8, 12),
  (1, 0, 8, 13),
  (1, 0, 8, 14),
  (1, 0, 9, 10),
  (1, 0, 9, 11),
  (1, 0, 9, 12),
  (1, 0, 9, 13),
  (1, 0, 9, 14)
]

def keysAtPart2 : Array (Key) := #[
  (1, 0, 10, 12),
  (1, 0, 10, 13),
  (1, 0, 10, 14),
  (1, 0, 11, 12),
  (1, 0, 11, 13),
  (1, 0, 11, 14),
  (1, 0, 12, 13),
  (1, 0, 12, 14),
  (1, 0, 13, 14),
  (1, 1, 0, 3),
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 6),
  (1, 1, 0, 7),
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 13),
  (1, 1, 0, 14)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 3, 4),
  (1, 1, 3, 5),
  (1, 1, 3, 6),
  (1, 1, 3, 7),
  (1, 1, 3, 8),
  (1, 1, 3, 9),
  (1, 1, 3, 12),
  (1, 1, 3, 13),
  (1, 1, 3, 14),
  (1, 1, 4, 5),
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 4, 11),
  (1, 1, 5, 6),
  (1, 1, 5, 7),
  (1, 1, 5, 8),
  (1, 1, 5, 9),
  (1, 1, 5, 11),
  (1, 1, 5, 12),
  (1, 1, 5, 13)
]

def keysAtPart4 : Array (Key) := #[
  (1, 1, 5, 14),
  (1, 1, 6, 7),
  (1, 1, 6, 8),
  (1, 1, 6, 11),
  (1, 1, 7, 9),
  (1, 1, 7, 11),
  (1, 1, 7, 12),
  (1, 1, 7, 13),
  (1, 1, 7, 14),
  (1, 1, 8, 9),
  (1, 1, 8, 11),
  (1, 1, 8, 12),
  (1, 1, 8, 13),
  (1, 1, 8, 14),
  (1, 1, 9, 11),
  (1, 1, 11, 12),
  (1, 1, 11, 13),
  (1, 1, 11, 14),
  (1, 2, 0, 1),
  (1, 2, 0, 6)
]

def keysAtPart5 : Array (Key) := #[
  (1, 2, 0, 10),
  (1, 2, 0, 12),
  (1, 2, 0, 13),
  (1, 2, 0, 14),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 10),
  (1, 2, 1, 11),
  (1, 2, 1, 12),
  (1, 2, 1, 13),
  (1, 2, 1, 14),
  (1, 2, 5, 6),
  (1, 2, 5, 10),
  (1, 2, 5, 12),
  (1, 2, 5, 13),
  (1, 2, 5, 14),
  (1, 2, 6, 8),
  (1, 2, 6, 9)
]

def keysAtPart6 : Array (Key) := #[
  (1, 2, 6, 10),
  (1, 2, 6, 11),
  (1, 2, 6, 12),
  (1, 2, 6, 13),
  (1, 2, 6, 14),
  (1, 2, 8, 10),
  (1, 2, 8, 12),
  (1, 2, 8, 13),
  (1, 2, 8, 14),
  (1, 2, 9, 10),
  (1, 2, 9, 12),
  (1, 2, 9, 13),
  (1, 2, 9, 14),
  (1, 2, 10, 11),
  (1, 2, 10, 12),
  (1, 2, 10, 13),
  (1, 2, 10, 14),
  (1, 2, 11, 12),
  (1, 2, 11, 13),
  (1, 2, 11, 14)
]

def keysAtPart7 : Array (Key) := #[
  (1, 2, 12, 13),
  (1, 2, 12, 14),
  (1, 3, 0, 6),
  (1, 3, 0, 12),
  (1, 3, 0, 13),
  (1, 3, 0, 14),
  (1, 3, 1, 2),
  (1, 3, 1, 5),
  (1, 3, 2, 6),
  (1, 3, 2, 10),
  (1, 3, 2, 12),
  (1, 3, 2, 13),
  (1, 3, 2, 14),
  (1, 3, 5, 6),
  (1, 3, 5, 10),
  (1, 3, 5, 12),
  (1, 3, 5, 13),
  (1, 3, 5, 14),
  (1, 3, 6, 8),
  (1, 3, 6, 9)
]

def keysAtPart8 : Array (Key) := #[
  (1, 3, 8, 12),
  (1, 3, 8, 13),
  (1, 3, 8, 14),
  (1, 3, 9, 12),
  (1, 3, 9, 13),
  (1, 3, 9, 14),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 7),
  (1, 5, 1, 8),
  (1, 5, 1, 9),
  (1, 5, 1, 10),
  (1, 5, 1, 12),
  (1, 5, 1, 13),
  (1, 5, 1, 14),
  (1, 5, 2, 3),
  (1, 5, 2, 4),
  (1, 5, 2, 7),
  (1, 5, 2, 8),
  (1, 5, 2, 9)
]

def keysAtPart9 : Array (Key) := #[
  (1, 5, 2, 10),
  (1, 5, 2, 11),
  (1, 5, 2, 12),
  (1, 5, 2, 13),
  (1, 5, 2, 14),
  (1, 5, 3, 12),
  (1, 5, 3, 13),
  (1, 5, 3, 14),
  (1, 5, 4, 7),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 4, 12),
  (1, 5, 4, 13),
  (1, 5, 4, 14),
  (1, 5, 7, 8),
  (1, 5, 7, 9),
  (1, 5, 7, 10),
  (1, 5, 7, 12),
  (1, 5, 7, 13)
]

def keysAtPart10 : Array (Key) := #[
  (1, 5, 7, 14),
  (1, 5, 8, 9),
  (1, 5, 8, 10),
  (1, 5, 8, 12),
  (1, 5, 8, 13),
  (1, 5, 8, 14),
  (1, 5, 9, 10),
  (1, 5, 9, 12),
  (1, 5, 9, 13),
  (1, 5, 9, 14),
  (1, 5, 10, 12),
  (1, 5, 10, 13),
  (1, 5, 10, 14),
  (1, 5, 11, 12),
  (1, 5, 12, 13),
  (1, 5, 12, 14),
  (1, 6, 1, 2),
  (1, 6, 1, 8),
  (1, 6, 1, 12),
  (1, 6, 2, 3)
]

def keysAtPart11 : Array (Key) := #[
  (1, 6, 2, 4),
  (1, 6, 2, 5),
  (1, 6, 2, 7),
  (1, 6, 2, 9),
  (1, 6, 2, 10),
  (1, 6, 2, 11),
  (1, 6, 2, 14),
  (1, 6, 3, 8),
  (1, 6, 3, 12),
  (1, 6, 4, 7),
  (1, 6, 4, 8),
  (1, 6, 4, 14),
  (1, 6, 5, 7),
  (1, 6, 5, 8),
  (1, 6, 5, 12),
  (1, 6, 7, 8),
  (1, 6, 7, 12),
  (1, 6, 7, 14),
  (1, 6, 8, 10),
  (1, 6, 8, 11)
]

def keysAtPart12 : Array (Key) := #[
  (1, 6, 8, 12),
  (1, 6, 8, 14),
  (1, 6, 9, 12),
  (1, 6, 10, 12),
  (1, 6, 11, 12),
  (1, 6, 12, 14),
  (1, 9, 0, 3),
  (1, 9, 0, 4),
  (1, 9, 0, 6),
  (1, 9, 0, 10),
  (1, 9, 0, 12),
  (1, 9, 0, 13),
  (1, 9, 0, 14),
  (1, 9, 3, 6),
  (1, 9, 3, 7),
  (1, 9, 3, 12),
  (1, 9, 3, 13),
  (1, 9, 3, 14),
  (1, 9, 4, 6),
  (1, 9, 4, 7)
]

def keysAtPart13 : Array (Key) := #[
  (1, 9, 4, 10),
  (1, 9, 4, 13),
  (1, 9, 4, 14),
  (1, 9, 5, 6),
  (1, 9, 5, 12),
  (1, 9, 5, 13),
  (1, 9, 5, 14),
  (1, 9, 6, 7),
  (1, 9, 6, 10),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 7, 10),
  (1, 9, 7, 12),
  (1, 9, 7, 13),
  (1, 9, 7, 14),
  (1, 9, 10, 12),
  (1, 9, 10, 13),
  (1, 9, 10, 14),
  (1, 9, 11, 12),
  (1, 9, 11, 13)
]

def keysAtPart14 : Array (Key) := #[
  (1, 9, 11, 14),
  (1, 9, 12, 13),
  (1, 9, 12, 14),
  (1, 10, 0, 4),
  (1, 10, 0, 6),
  (1, 10, 0, 9),
  (1, 10, 0, 11),
  (1, 10, 0, 12),
  (1, 10, 0, 13),
  (1, 10, 0, 14),
  (1, 10, 4, 5),
  (1, 10, 4, 7),
  (1, 10, 4, 8),
  (1, 10, 4, 11),
  (1, 10, 5, 6),
  (1, 10, 5, 7),
  (1, 10, 5, 8),
  (1, 10, 5, 9),
  (1, 10, 5, 11),
  (1, 10, 5, 12)
]

def keysAtPart15 : Array (Key) := #[
  (1, 10, 5, 13),
  (1, 10, 5, 14),
  (1, 10, 6, 7),
  (1, 10, 6, 8),
  (1, 10, 6, 11),
  (1, 10, 7, 8),
  (1, 10, 7, 9),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 7, 14),
  (1, 10, 8, 9),
  (1, 10, 8, 11),
  (1, 10, 8, 12),
  (1, 10, 8, 13),
  (1, 10, 8, 14),
  (1, 10, 9, 11),
  (1, 10, 11, 12),
  (1, 10, 11, 13),
  (1, 10, 11, 14)
]

def keysAtPart16 : Array (Key) := #[
  (1, 11, 0, 1),
  (1, 11, 0, 2),
  (1, 11, 0, 6),
  (1, 11, 0, 8),
  (1, 11, 0, 12),
  (1, 11, 0, 13),
  (1, 11, 0, 14),
  (1, 11, 1, 2),
  (1, 11, 1, 8),
  (1, 11, 1, 9),
  (1, 11, 1, 12),
  (1, 11, 2, 6),
  (1, 11, 2, 10),
  (1, 11, 2, 12),
  (1, 11, 2, 13),
  (1, 11, 2, 14),
  (1, 11, 3, 12),
  (1, 11, 6, 8),
  (1, 11, 6, 9),
  (1, 11, 6, 12)
]

def keysAtPart17 : Array (Key) := #[
  (1, 11, 8, 10),
  (1, 11, 8, 12),
  (1, 11, 8, 13),
  (1, 11, 8, 14),
  (1, 11, 9, 12),
  (1, 11, 9, 13),
  (1, 11, 9, 14),
  (1, 11, 10, 12),
  (1, 11, 12, 13),
  (1, 11, 12, 14),
  (1, 12, 0, 4),
  (1, 12, 0, 13),
  (1, 12, 0, 14),
  (1, 12, 1, 4),
  (1, 12, 1, 13),
  (1, 12, 1, 14),
  (1, 12, 2, 13),
  (1, 12, 3, 4),
  (1, 12, 3, 13),
  (1, 12, 3, 14)
]

def keysAtPart18 : Array (Key) := #[
  (1, 12, 4, 7),
  (1, 12, 4, 10),
  (1, 12, 4, 11),
  (1, 12, 4, 13),
  (1, 12, 4, 14),
  (1, 12, 7, 13),
  (1, 12, 7, 14),
  (1, 12, 8, 13),
  (1, 12, 8, 14),
  (1, 12, 9, 13),
  (1, 12, 9, 14),
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 11, 13),
  (1, 12, 11, 14),
  (1, 12, 13, 14),
  (1, 13, 1, 2),
  (1, 13, 1, 4),
  (1, 13, 1, 8),
  (1, 13, 1, 12)
]

def keysAtPart19 : Array (Key) := #[
  (1, 13, 2, 3),
  (1, 13, 2, 5),
  (1, 13, 2, 7),
  (1, 13, 2, 11),
  (1, 13, 3, 4),
  (1, 13, 3, 8),
  (1, 13, 3, 12),
  (1, 13, 4, 5),
  (1, 13, 4, 7),
  (1, 13, 4, 11),
  (1, 13, 5, 8),
  (1, 13, 5, 12),
  (1, 13, 7, 8),
  (1, 13, 7, 12),
  (1, 13, 8, 10),
  (1, 13, 8, 11),
  (1, 13, 9, 10),
  (1, 13, 11, 12),
  (1, 14, 2, 5),
  (1, 14, 2, 7)
]

def keysAtPart20 : Array (Key) := #[
  (1, 14, 2, 11),
  (1, 14, 3, 4),
  (1, 14, 3, 5),
  (1, 14, 3, 6),
  (1, 14, 3, 7),
  (1, 14, 3, 8),
  (1, 14, 3, 9),
  (1, 14, 3, 10),
  (1, 14, 3, 11),
  (1, 14, 4, 5),
  (1, 14, 4, 7),
  (1, 14, 4, 11),
  (1, 14, 5, 6),
  (1, 14, 5, 7),
  (1, 14, 5, 8),
  (1, 14, 5, 9),
  (1, 14, 5, 10),
  (1, 14, 5, 11),
  (1, 14, 5, 12),
  (1, 14, 6, 7)
]

def keysAtPart21 : Array (Key) := #[
  (1, 14, 6, 8),
  (1, 14, 6, 9),
  (1, 14, 6, 10),
  (1, 14, 6, 11),
  (1, 14, 7, 9),
  (1, 14, 7, 10),
  (1, 14, 7, 11),
  (1, 14, 7, 12),
  (1, 14, 8, 10),
  (1, 14, 8, 11),
  (1, 14, 8, 12),
  (1, 14, 9, 10),
  (1, 14, 9, 11),
  (1, 14, 9, 12),
  (1, 14, 10, 11),
  (1, 14, 11, 12),
  (2, 29786, 0, 0),
  (2, 29790, 0, 0),
  (2, 28756, 0, 0),
  (2, 29782, 0, 0)
]

def keysAtPart22 : Array (Key) := #[
  (2, 4181, 0, 0),
  (2, 2100, 0, 0),
  (2, 3132, 0, 0),
  (2, 28754, 0, 0),
  (2, 6200, 0, 0),
  (2, 2104, 0, 0),
  (2, 6972, 0, 0),
  (2, 4144, 0, 0),
  (2, 4180, 0, 0),
  (2, 28753, 0, 0),
  (2, 30290, 0, 0),
  (2, 29788, 0, 0),
  (2, 13173, 0, 0),
  (2, 7289, 0, 0),
  (2, 6453, 0, 0),
  (2, 3389, 0, 0),
  (2, 7293, 0, 0),
  (2, 31826, 0, 0),
  (2, 30800, 0, 0),
  (2, 29524, 0, 0)
]

def keysAtPart23 : Array (Key) := #[
  (2, 3131, 0, 0),
  (2, 885, 0, 0),
  (2, 7225, 0, 0),
  (2, 3901, 0, 0),
  (2, 15485, 0, 0),
  (2, 31802, 0, 0),
  (2, 4948, 0, 0),
  (2, 6204, 0, 0),
  (2, 821, 0, 0),
  (2, 3129, 0, 0),
  (2, 3706, 0, 0),
  (2, 4884, 0, 0),
  (2, 14457, 0, 0),
  (2, 30810, 0, 0),
  (2, 30842, 0, 0),
  (2, 30843, 0, 0),
  (2, 31580, 0, 0),
  (2, 30548, 0, 0),
  (2, 24625, 0, 0),
  (2, 5723, 0, 0)
]

def keysAtPart24 : Array (Key) := #[
  (2, 27706, 0, 0),
  (2, 2869, 0, 0),
  (2, 7484, 0, 0),
  (2, 4949, 0, 0),
  (2, 28755, 0, 0),
  (2, 31869, 0, 0),
  (2, 29266, 0, 0),
  (2, 3642, 0, 0),
  (2, 4437, 0, 0),
  (2, 28784, 0, 0),
  (2, 4404, 0, 0),
  (2, 7992, 0, 0),
  (2, 13140, 0, 0),
  (2, 28758, 0, 0),
  (2, 30844, 0, 0),
  (2, 13396, 0, 0),
  (2, 28786, 0, 0),
  (2, 28787, 0, 0),
  (2, 29811, 0, 0),
  (2, 30841, 0, 0)
]

def keysAtPart25 : Array (Key) := #[
  (2, 28764, 0, 0),
  (2, 8305, 0, 0),
  (2, 3135, 0, 0),
  (2, 6968, 0, 0),
  (2, 31836, 0, 0),
  (2, 1083, 0, 0),
  (2, 24688, 0, 0),
  (2, 12305, 0, 0),
  (2, 20090, 0, 0),
  (2, 20501, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 260 then (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0))))) else (if i < 380 then (if i < 320 then (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0))) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0)))) else (if i < 440 then (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0))) else (if i < 480 then (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0)) else (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else keysAtPart25[i-500]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(283, 309), (284, 313), (476, 0)],
  [(287, 301), (299, 311), (308, 315), (313, 317), (317, 323), (450, 0)],
  [(285, 301), (297, 311), (306, 315), (311, 317), (316, 323), (450, 0)],
  [(57, 31), (66, 37), (78, 41), (86, 45), (91, 47), (95, 53), (486, 0)],
  [(166, 155), (167, 159), (169, 167), (170, 169), (172, 175), (483, 0)],
  [(514, 153), (483, 154), (177, 165), (183, 177), (184, 179), (442, 0)],
  [(324, 331), (333, 335), (341, 347), (344, 349), (468, 0)],
  [(254, 277), (259, 279), (267, 283), (271, 291), (272, 295), (273, 297), (274, 299), (437, 0)],
  [(107, 63), (119, 73), (129, 81), (130, 85), (131, 87), (132, 89), (436, 0)],
  [(246, 277), (247, 279), (248, 283), (249, 291), (250, 295), (251, 297), (252, 299), (437, 0)],
  [(106, 63), (118, 73), (125, 81), (126, 85), (127, 87), (128, 89), (436, 0)],
  [(327, 335), (328, 347), (490, 0)],
  [(51, 31), (61, 37), (74, 45), (75, 47), (76, 49), (77, 53), (496, 0)],
  [(511, 325), (292, 309), (296, 311), (467, 0)],
  [(511, 325), (512, 319), (523, 317), (498, 314), (291, 309), (295, 311), (446, 0)],
  [(150, 95), (155, 101), (441, 0)],
  [(512, 319), (286, 301), (298, 311), (307, 315), (312, 317), (457, 0)],
  [(521, 333), (490, 346), (323, 331), (337, 343), (340, 351), (342, 357), (343, 359), (524, 0)],
  [(22, 13), (32, 25), (468, 0)],
  [(9, 5), (34, 17), (39, 19), (42, 21), (499, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(453, 26), (472, 20), (41, 0)],
  [(149, 95), (154, 101), (441, 0)],
  [(521, 333), (527, 334), (321, 331), (331, 343), (332, 351), (334, 357), (335, 359), (524, 0)],
  [(146, 93), (148, 103), (149, 111), (150, 115), (151, 117), (152, 119), (526, 0)],
  [(512, 319), (286, 301), (298, 311), (307, 315), (312, 317), (533, 95), (525, 115), (531, 111), (441, 100), (147, 93), (153, 103), (156, 117), (157, 119), (457, 0)],
  [(12, 7), (23, 13), (35, 21), (36, 23), (37, 25), (38, 27), (39, 29), (516, 0)],
  [(6, 5), (31, 17), (36, 19), (45, 29), (530, 0)],
  [(0, 7), (2, 13), (5, 21), (6, 23), (7, 25), (8, 27), (9, 29), (468, 0)],
  [(517, 285), (518, 79), (519, 271), (520, 77), (436, 62), (98, 61), (104, 71), (109, 83), (491, 154), (529, 29), (536, 23), (175, 157), (176, 159), (178, 167), (179, 169), (180, 171), (181, 173), (182, 175), (534, 323), (532, 354), (324, 331), (333, 335), (341, 347), (344, 349), (535, 19), (537, 5), (530, 16), (11, 7), (30, 21), (33, 27), (528, 0)],
  [(11, 7), (22, 13), (30, 21), (31, 23), (32, 25), (33, 27), (34, 29), (468, 0)],
  [(539, 17), (536, 23), (530, 4), (0, 7), (2, 13), (5, 21), (7, 25), (8, 27), (468, 0)],
  [(517, 285), (518, 79), (519, 271), (520, 77), (538, 88), (103, 61), (117, 71), (139, 83), (491, 154), (536, 23), (175, 157), (176, 159), (178, 167), (179, 169), (180, 171), (181, 173), (182, 175), (534, 323), (532, 354), (324, 331), (333, 335), (341, 347), (344, 349), (535, 19), (539, 17), (540, 28), (9, 5), (15, 7), (21, 11), (42, 21), (449, 0)],
  [(9, 5), (15, 7), (21, 11), (34, 17), (39, 19), (42, 21), (45, 23), (449, 0)],
  [(542, 29), (453, 26), (14, 7), (20, 11), (449, 0)],
  [(539, 17), (542, 29), (543, 4), (0, 7), (2, 13), (7, 25), (8, 27), (468, 0)],
  [(5, 5), (30, 17), (35, 19), (41, 27), (42, 29), (453, 0)],
  [(517, 285), (518, 79), (519, 271), (520, 77), (541, 86), (102, 61), (116, 71), (138, 83), (491, 154), (545, 21), (175, 157), (176, 159), (178, 167), (179, 169), (180, 171), (181, 173), (182, 175), (534, 323), (542, 29), (532, 354), (324, 331), (333, 335), (341, 347), (344, 349), (535, 19), (539, 17), (544, 22), (6, 5), (44, 27), (453, 0)],
  [(6, 5), (25, 13), (31, 17), (36, 19), (43, 25), (44, 27), (45, 29), (469, 0)],
  [(2, 5), (10, 7), (16, 11), (22, 17), (23, 19), (24, 21), (25, 23), (449, 0)],
  [(542, 29), (548, 13), (547, 23), (462, 26), (14, 7), (20, 11), (41, 21), (449, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(517, 285), (518, 79), (519, 271), (520, 77), (546, 72), (99, 61), (113, 71), (121, 83), (491, 154), (547, 23), (175, 157), (176, 159), (178, 167), (179, 169), (180, 171), (181, 173), (182, 175), (534, 323), (542, 29), (548, 13), (532, 354), (324, 331), (333, 335), (341, 347), (344, 349), (535, 19), (539, 17), (549, 4), (0, 7), (5, 21), (7, 25), (8, 27), (468, 0)],
  [(0, 7), (1, 11), (3, 17), (4, 19), (5, 21), (6, 23), (8, 27), (9, 29), (440, 0)],
  [(98, 63), (99, 73), (100, 81), (101, 85), (102, 87), (103, 89), (436, 0)],
  [(104, 63), (113, 73), (114, 81), (115, 85), (116, 87), (117, 89), (436, 0)],
  [(109, 63), (121, 73), (133, 81), (137, 85), (138, 87), (139, 89), (436, 0)],
  [(269, 283), (279, 297), (550, 0)],
  [(519, 271), (399, 425), (404, 427), (410, 429), (413, 431), (425, 441), (426, 443), (502, 0)],
  [(511, 325), (292, 309), (296, 311), (303, 313), (312, 323), (314, 327), (315, 329), (494, 0)],
  [(513, 55), (60, 39), (62, 43), (64, 47), (65, 49), (67, 57), (68, 59), (477, 0)],
  [(513, 55), (64, 37), (71, 39), (82, 43), (92, 57), (93, 59), (451, 0)],
  [(55, 31), (65, 37), (76, 41), (84, 45), (89, 47), (94, 53), (486, 0)],
  [(513, 55), (560, 49), (406, 427), (415, 431), (424, 435), (432, 443), (477, 0)],
  [(513, 55), (32, 17), (37, 19), (485, 0)],
  [(560, 49), (23, 13), (37, 25), (38, 27), (39, 29), (486, 44), (463, 38), (70, 0)],
  [(513, 55), (486, 44), (563, 19), (70, 39), (81, 43), (87, 57), (88, 59), (485, 16), (562, 25), (22, 13), (33, 27), (34, 29), (455, 0)],
  [(322, 331), (331, 335), (337, 347), (338, 349), (468, 0)],
  [(560, 49), (321, 331), (327, 333), (331, 343), (333, 355), (334, 357), (335, 359), (497, 0)],
  [(552, 61), (553, 71), (554, 83), (560, 49), (108, 63), (120, 73), (134, 85), (135, 87), (136, 89), (475, 0)],
  [(322, 343), (324, 355), (325, 357), (326, 359), (489, 0)],
  [(326, 331), (335, 335), (343, 347), (346, 349), (539, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(11, 7), (22, 13), (30, 21), (31, 23), (32, 25), (33, 27), (34, 29), (569, 359), (568, 331), (489, 356), (342, 347), (345, 349), (468, 0)],
  [(183, 155), (193, 159), (440, 0)],
  [(513, 55), (198, 165), (207, 169), (564, 30), (482, 38), (50, 0)],
  [(553, 71), (554, 83), (110, 63), (134, 81), (140, 87), (141, 89), (480, 0)],
  [(518, 79), (552, 61), (553, 71), (554, 83), (573, 85), (479, 72), (123, 87), (124, 89), (465, 0)],
  [(552, 61), (553, 71), (554, 83), (173, 153), (183, 155), (186, 157), (193, 159), (199, 165), (204, 167), (208, 169), (211, 171), (214, 175), (539, 17), (551, 5), (573, 85), (574, 62), (105, 73), (111, 87), (530, 0)],
  [(552, 61), (553, 71), (554, 83), (549, 178), (187, 157), (200, 165), (205, 167), (209, 169), (212, 171), (574, 0)],
  [(553, 71), (554, 83), (167, 153), (176, 155), (188, 165), (189, 167), (190, 169), (191, 171), (192, 175), (193, 177), (194, 179), (445, 0)],
  [(552, 61), (553, 71), (554, 83), (577, 159), (547, 23), (449, 178), (174, 153), (184, 155), (200, 165), (205, 167), (209, 169), (576, 84), (573, 0)],
  [(172, 153), (214, 177), (215, 179), (572, 0)],
  [(518, 79), (553, 71), (554, 83), (560, 49), (564, 30), (579, 175), (53, 45), (567, 81), (577, 159), (484, 152), (166, 155), (168, 165), (169, 167), (487, 0)],
  [(564, 30), (579, 175), (580, 178), (50, 39), (52, 43), (53, 45), (58, 57), (59, 59), (174, 153), (184, 155), (187, 157), (194, 159), (200, 165), (205, 167), (209, 169), (212, 171), (567, 81), (561, 439), (574, 0)],
  [(11, 7), (17, 11), (30, 21), (31, 23), (33, 27), (34, 29), (483, 0)],
  [(552, 61), (553, 71), (554, 83), (184, 155), (194, 159), (205, 167), (209, 169), (215, 175), (536, 23), (545, 21), (551, 5), (582, 17), (472, 18), (12, 7), (18, 11), (38, 27), (483, 0)],
  [(552, 61), (553, 71), (554, 83), (560, 49), (564, 30), (579, 175), (580, 62), (53, 45), (105, 73), (108, 81), (111, 87), (484, 152), (547, 23), (166, 155), (169, 167), (170, 169), (551, 5), (582, 17), (472, 18), (12, 7), (18, 11), (38, 27), (483, 0)],
  [(513, 55), (552, 61), (553, 71), (554, 83), (564, 30), (581, 62), (50, 39), (105, 73), (108, 81), (110, 85), (111, 87), (112, 89), (545, 21), (529, 29), (583, 179), (584, 158), (167, 153), (188, 165), (190, 169), (482, 0)],
  [(12, 7), (18, 11), (35, 21), (36, 23), (38, 27), (39, 29), (483, 0)],
  [(552, 61), (553, 71), (554, 83), (105, 73), (110, 85), (111, 87), (112, 89), (499, 0)],
  [(513, 55), (560, 49), (401, 427), (409, 431), (410, 435), (411, 443), (477, 0)],
  [(513, 55), (402, 431), (404, 435), (405, 437), (406, 439), (408, 443), (451, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(573, 85), (577, 159), (551, 5), (582, 17), (586, 19), (576, 176), (186, 157), (211, 171), (574, 0)],
  [(552, 61), (553, 71), (554, 83), (1, 5), (16, 13), (17, 17), (18, 19), (19, 25), (20, 27), (21, 29), (469, 0)],
  [(13, 7), (19, 11), (40, 21), (578, 0)],
  [(552, 61), (553, 71), (554, 83), (591, 11), (592, 25), (469, 26), (14, 7), (41, 21), (578, 0)],
  [(513, 55), (412, 431), (419, 435), (420, 437), (421, 439), (423, 443), (451, 0)],
  [(10, 13), (15, 29), (593, 0)],
  [(591, 11), (595, 7), (578, 20), (24, 13), (42, 29), (593, 0)],
  [(513, 55), (418, 431), (427, 435), (430, 437), (433, 439), (435, 443), (451, 0)],
  [(513, 55), (416, 431), (425, 435), (428, 437), (431, 439), (434, 443), (451, 0)],
  [(483, 154), (514, 153), (175, 157), (177, 165), (180, 171), (181, 173), (184, 179), (532, 322), (534, 0)],
  [(337, 343), (341, 355), (342, 357), (343, 359), (489, 0)],
  [(171, 153), (180, 155), (197, 165), (202, 167), (206, 169), (210, 175), (590, 0)],
  [(552, 61), (553, 71), (554, 83), (174, 153), (184, 155), (187, 157), (194, 159), (200, 165), (205, 167), (209, 169), (212, 171), (215, 175), (551, 5), (573, 85), (574, 62), (582, 17), (586, 19), (105, 73), (587, 20), (545, 0)],
  [(552, 61), (553, 71), (554, 83), (5, 5), (24, 13), (30, 17), (35, 19), (40, 25), (41, 27), (42, 29), (469, 0)],
  [(603, 21), (587, 63), (596, 176), (173, 153), (183, 155), (199, 165), (590, 0)],
  [(552, 61), (553, 71), (554, 83), (591, 11), (603, 21), (602, 179), (604, 4), (547, 23), (0, 7), (2, 13), (7, 25), (514, 153), (571, 177), (516, 355), (599, 158), (176, 155), (188, 165), (191, 171), (445, 0)],
  [(518, 79), (552, 61), (553, 71), (554, 83), (591, 11), (603, 21), (602, 179), (605, 168), (547, 23), (179, 155), (190, 159), (196, 165), (208, 177), (440, 6), (487, 62), (0, 5), (587, 0)],
  [(591, 11), (603, 21), (606, 28), (9, 5), (15, 7), (587, 63), (604, 168), (578, 176), (208, 0)],
  [(552, 61), (553, 71), (554, 83), (591, 11), (603, 21), (602, 179), (607, 166), (547, 23), (178, 155), (189, 159), (204, 177), (542, 29), (548, 13), (440, 6), (0, 5), (13, 25), (469, 0)],
  [(552, 61), (553, 71), (554, 83), (0, 5), (10, 13), (11, 17), (12, 19), (13, 25), (14, 27), (15, 29), (469, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(378, 393), (385, 397), (390, 401), (392, 405), (394, 411), (395, 413), (492, 0)],
  [(560, 49), (58, 31), (67, 37), (79, 41), (87, 45), (92, 47), (96, 53), (443, 0)],
  [(560, 49), (52, 31), (62, 37), (73, 41), (81, 45), (82, 47), (83, 53), (443, 0)],
  [(513, 55), (610, 407), (611, 57), (612, 43), (492, 410), (495, 408), (396, 0)],
  [(218, 183), (228, 187), (234, 191), (236, 195), (240, 197), (242, 199), (243, 201), (244, 203), (245, 209), (448, 0)],
  [(614, 205), (354, 363), (365, 375), (367, 377), (371, 381), (373, 383), (375, 389), (507, 0)],
  [(362, 369), (373, 387), (374, 389), (506, 0)],
  [(506, 368), (616, 383), (350, 361), (353, 363), (357, 367), (360, 375), (361, 381), (471, 0)],
  [(518, 79), (553, 71), (554, 83), (614, 205), (616, 383), (617, 386), (354, 363), (358, 367), (363, 369), (369, 379), (371, 381), (508, 0)],
  [(329, 333), (338, 343), (344, 355), (345, 357), (346, 359), (522, 0)],
  [(15, 7), (21, 11), (28, 13), (34, 17), (39, 19), (42, 21), (45, 23), (48, 27), (509, 0)],
  [(552, 61), (553, 71), (554, 83), (620, 29), (591, 11), (603, 21), (602, 179), (608, 174), (547, 23), (172, 153), (182, 155), (185, 157), (198, 165), (203, 167), (207, 169), (210, 171), (213, 173), (214, 177), (509, 12), (447, 354), (2, 5), (26, 25), (324, 331), (501, 0)],
  [(172, 153), (182, 155), (185, 157), (198, 165), (203, 167), (207, 169), (210, 171), (213, 173), (214, 177), (215, 179), (447, 0)],
  [(320, 333), (322, 343), (324, 355), (325, 357), (326, 359), (522, 0)],
  [(552, 61), (553, 71), (554, 83), (603, 21), (539, 17), (609, 7), (547, 23), (608, 18), (23, 13), (37, 25), (39, 29), (468, 0)],
  [(591, 11), (603, 21), (539, 17), (609, 7), (624, 26), (8, 5), (38, 19), (48, 29), (587, 63), (575, 177), (578, 0)],
  [(560, 49), (622, 175), (51, 31), (61, 37), (74, 45), (75, 47), (77, 53), (619, 349), (623, 331), (625, 346), (328, 333), (337, 343), (342, 357), (343, 359), (496, 0)],
  [(617, 388), (352, 361), (364, 369), (501, 0)],
  [(518, 79), (553, 71), (554, 83), (614, 205), (8, 5), (14, 7), (20, 11), (27, 13), (33, 17), (38, 19), (41, 21), (44, 23), (46, 25), (48, 29), (616, 383), (627, 386), (354, 363), (356, 365), (358, 367), (363, 369), (369, 379), (371, 381), (615, 188), (220, 185), (229, 195), (230, 197), (231, 209), (470, 0)],
  [(518, 79), (552, 61), (553, 71), (554, 83), (614, 205), (354, 363), (356, 365), (358, 367), (363, 369), (365, 375), (367, 377), (369, 379), (371, 381), (373, 383), (375, 389), (591, 11), (603, 21), (547, 23), (507, 188), (220, 185), (229, 195), (230, 197), (231, 209), (470, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(616, 383), (617, 388), (352, 361), (355, 363), (359, 367), (364, 369), (366, 375), (368, 377), (370, 379), (372, 381), (621, 0)],
  [(552, 61), (553, 71), (554, 83), (603, 21), (351, 361), (356, 365), (363, 369), (367, 377), (369, 379), (539, 17), (609, 7), (547, 23), (461, 24), (7, 5), (26, 13), (629, 0)],
  [(518, 79), (553, 71), (554, 83), (614, 205), (220, 185), (229, 195), (230, 197), (231, 209), (470, 0)],
  [(618, 184), (216, 183), (219, 187), (221, 191), (223, 199), (224, 201), (225, 203), (226, 209), (448, 0)],
  [(229, 189), (232, 191), (237, 209), (478, 0)],
  [(552, 61), (553, 71), (554, 83), (611, 57), (612, 43), (564, 40), (74, 45), (80, 59), (619, 349), (623, 331), (566, 335), (567, 81), (561, 439), (588, 429), (589, 427), (594, 433), (597, 445), (598, 441), (547, 23), (603, 21), (602, 179), (626, 354), (330, 333), (336, 337), (339, 343), (341, 347), (347, 351), (348, 357), (349, 359), (535, 19), (539, 17), (609, 7), (625, 174), (172, 153), (182, 155), (198, 165), (203, 167), (207, 169), (210, 171), (214, 177), (444, 84), (110, 63), (122, 73), (141, 89), (505, 430), (398, 425), (413, 435), (414, 437), (417, 443), (616, 383), (628, 27), (630, 386), (354, 363), (358, 367), (363, 369), (369, 379), (371, 381), (375, 389), (631, 28), (632, 189), (9, 5), (28, 13), (47, 25), (634, 195), (633, 196), (233, 191), (241, 209), (478, 0)],
  [(217, 183), (227, 187), (233, 191), (235, 195), (238, 201), (239, 203), (241, 209), (466, 0)],
  [(636, 197), (216, 183), (219, 187), (221, 191), (222, 195), (223, 199), (224, 201), (225, 203), (226, 209), (448, 0)],
  [(560, 49), (50, 31), (60, 37), (69, 41), (70, 45), (71, 47), (72, 53), (443, 0)],
  [(398, 425), (413, 435), (414, 437), (417, 443), (489, 0)],
  [(263, 283), (266, 299), (546, 0)],
  [(257, 277), (262, 279), (277, 291), (280, 293), (282, 295), (459, 434), (556, 0)],
  [(519, 271), (552, 61), (553, 71), (554, 83), (459, 434), (460, 62), (399, 425), (105, 73), (110, 85), (111, 87), (112, 89), (640, 281), (641, 299), (538, 282), (555, 293), (253, 277), (258, 279), (268, 291), (502, 0)],
  [(256, 277), (261, 279), (265, 281), (276, 291), (279, 293), (281, 295), (459, 434), (556, 0)],
  [(552, 61), (553, 71), (554, 83), (622, 175), (591, 11), (603, 21), (459, 434), (643, 297), (547, 23), (419, 433), (424, 439), (427, 445), (514, 153), (602, 179), (642, 164), (177, 155), (188, 159), (195, 167), (196, 169), (483, 0)],
  [(183, 155), (193, 159), (204, 167), (208, 169), (214, 175), (586, 0)],
  [(334, 335), (345, 349), (624, 0)],
  [(552, 61), (553, 71), (554, 83), (603, 21), (622, 175), (644, 430), (547, 23), (398, 425), (412, 433), (413, 435), (414, 437), (415, 439), (418, 445), (568, 331), (600, 347), (646, 357), (489, 358), (335, 335), (346, 349), (452, 0)],
  [(326, 331), (335, 335), (346, 349), (624, 0)],
  [(143, 91), (150, 95), (155, 101), (160, 107), (163, 109), (481, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(159, 103), (163, 115), (164, 117), (165, 119), (458, 0)],
  [(142, 91), (148, 95), (153, 101), (158, 107), (159, 109), (481, 0)],
  [(404, 427), (410, 429), (413, 431), (425, 441), (426, 443), (644, 0)],
  [(647, 428), (652, 435), (409, 431), (459, 0)],
  [(145, 91), (152, 95), (157, 101), (162, 107), (165, 109), (481, 0)],
  [(552, 61), (553, 71), (554, 83), (603, 21), (547, 23), (649, 115), (651, 103), (654, 119), (565, 343), (652, 435), (653, 442), (400, 425), (417, 431), (429, 437), (432, 439), (458, 116), (650, 109), (144, 91), (151, 95), (156, 101), (161, 107), (481, 0)],
  [(511, 325), (512, 319), (291, 309), (302, 313), (305, 317), (307, 323), (309, 327), (310, 329), (476, 0)],
  [(289, 301), (301, 311), (310, 315), (315, 317), (319, 323), (450, 0)],
  [(554, 83), (560, 49), (49, 31), (61, 41), (63, 45), (64, 47), (473, 0)],
  [(554, 83), (560, 49), (56, 31), (77, 41), (85, 45), (90, 47), (473, 0)],
  [(552, 61), (553, 71), (554, 83), (9, 5), (34, 17), (39, 19), (42, 21), (48, 27), (608, 80), (120, 73), (134, 85), (135, 87), (136, 89), (499, 0)],
  [(553, 71), (554, 83), (560, 49), (51, 31), (74, 45), (75, 47), (474, 0)],
  [(638, 39), (379, 393), (386, 397), (391, 401), (393, 405), (397, 413), (613, 0)],
  [(638, 39), (377, 393), (384, 397), (387, 401), (388, 405), (389, 413), (613, 0)],
  [(638, 39), (376, 393), (380, 397), (381, 401), (382, 405), (383, 413), (613, 0)],
  [(518, 79), (552, 61), (553, 71), (554, 83), (614, 205), (636, 197), (637, 185), (638, 39), (662, 415), (663, 399), (664, 395), (603, 21), (602, 179), (608, 174), (547, 23), (172, 153), (182, 155), (198, 165), (203, 167), (207, 169), (210, 171), (214, 177), (622, 354), (444, 84), (324, 331), (330, 333), (333, 335), (336, 337), (339, 343), (341, 347), (344, 349), (347, 351), (348, 357), (349, 359), (110, 63), (122, 73), (141, 89), (505, 430), (398, 425), (413, 435), (414, 437), (417, 443), (616, 383), (630, 386), (354, 363), (358, 367), (363, 369), (369, 379), (371, 381), (375, 389), (631, 28), (508, 194), (9, 5), (28, 13), (47, 25), (634, 0)],
  [(403, 427), (412, 431), (419, 435), (420, 437), (421, 439), (422, 441), (423, 443), (438, 0)],
  [(552, 61), (553, 71), (554, 83), (120, 73), (134, 85), (135, 87), (136, 89), (529, 0)],
  [(666, 433), (402, 427), (409, 429), (415, 439), (416, 441), (418, 445), (665, 0)],
  [(666, 433), (15, 7), (34, 17), (39, 19), (48, 27), (667, 81), (668, 431), (459, 442), (411, 429), (432, 439), (435, 445), (665, 0)]
]

def hintsAtPart8 : Array (List (ℕ × ℕ)) := #[
  [(552, 61), (553, 71), (554, 83), (666, 433), (665, 6), (0, 5), (10, 13), (13, 25), (469, 0)],
  [(11, 7), (22, 13), (29, 19), (32, 25), (34, 29), (459, 442), (649, 115), (651, 103), (654, 119), (400, 425), (429, 437), (432, 439), (458, 116), (144, 91), (151, 95), (156, 101), (161, 107), (454, 0)],
  [(603, 21), (459, 442), (669, 29), (671, 17), (411, 429), (432, 439), (435, 445), (670, 18), (12, 7), (23, 13), (37, 25), (535, 355), (645, 177), (655, 0)],
  [(666, 433), (591, 11), (603, 21), (587, 63), (577, 159), (578, 176), (601, 171), (173, 153), (183, 155), (186, 157), (199, 165), (204, 167), (208, 169), (574, 0)],
  [(552, 61), (553, 71), (603, 21), (459, 442), (672, 26), (411, 429), (432, 439), (435, 445), (8, 5), (14, 7), (33, 17), (38, 19), (587, 63), (673, 174), (622, 354), (324, 331), (330, 333), (336, 337), (347, 351), (505, 0)],
  [(553, 71), (554, 83), (638, 39), (666, 433), (603, 21), (674, 430), (398, 425), (409, 429), (414, 437), (415, 439), (417, 443), (418, 445), (668, 26), (568, 331), (602, 179), (8, 5), (587, 63), (673, 174), (601, 171), (172, 153), (182, 155), (198, 165), (203, 167), (207, 169), (214, 177), (622, 354), (444, 84), (339, 343), (348, 357), (349, 359), (122, 73), (628, 0)],
  [(12, 7), (23, 13), (37, 25), (38, 27), (39, 29), (535, 355), (645, 177), (655, 0)],
  [(552, 61), (553, 71), (554, 83), (666, 433), (622, 175), (669, 29), (603, 21), (672, 430), (676, 19), (547, 23), (398, 425), (409, 429), (414, 437), (415, 439), (417, 443), (418, 445), (568, 331), (600, 347), (608, 16), (646, 357), (648, 359), (11, 7), (22, 13), (32, 25), (489, 342), (565, 0)],
  [(622, 175), (676, 19), (674, 430), (677, 26), (409, 429), (415, 439), (418, 445), (8, 5), (14, 7), (33, 17), (673, 0)],
  [(676, 19), (678, 354), (324, 331), (333, 335), (341, 347), (344, 349), (539, 17), (609, 7), (675, 0)],
  [(53, 45), (54, 47), (567, 0)],
  [(513, 55), (611, 57), (612, 43), (638, 39), (324, 331), (333, 335), (341, 347), (344, 349), (535, 19), (564, 46), (539, 17), (93, 59), (485, 0)],
  [(344, 355), (345, 357), (346, 359), (459, 430), (639, 0)],
  [(611, 57), (612, 43), (638, 39), (662, 415), (663, 399), (664, 395), (459, 430), (669, 29), (679, 80), (398, 425), (414, 437), (108, 63), (120, 73), (134, 85), (135, 87), (136, 89), (680, 31), (658, 37), (659, 53), (661, 41), (635, 46), (681, 355), (93, 59), (562, 25), (565, 343), (682, 349), (468, 334), (334, 357), (335, 359), (489, 0)],
  [(513, 55), (611, 57), (612, 43), (638, 39), (417, 431), (426, 435), (429, 437), (432, 439), (504, 0)],
  [(638, 39), (662, 415), (663, 399), (664, 395), (12, 7), (23, 13), (35, 21), (36, 23), (38, 27), (676, 80), (108, 63), (120, 73), (134, 85), (135, 87), (136, 89), (680, 31), (658, 37), (659, 53), (635, 46), (93, 59), (684, 443), (459, 430), (398, 425), (414, 437), (415, 439), (568, 331), (600, 347), (683, 0)],
  [(513, 55), (611, 57), (612, 43), (638, 39), (662, 415), (663, 399), (664, 395), (669, 29), (679, 80), (685, 19), (108, 63), (120, 73), (134, 85), (135, 87), (136, 89), (680, 31), (658, 37), (659, 53), (661, 41), (635, 46), (464, 16), (681, 355), (93, 59), (11, 7), (22, 13), (30, 21), (31, 23), (32, 25), (33, 27), (569, 359), (684, 443), (565, 343), (671, 430), (398, 425), (414, 437), (415, 439), (489, 356), (570, 334), (334, 0)],
  [(638, 39), (514, 153), (515, 158), (188, 165), (194, 179), (442, 0)],
  [(687, 168), (179, 155), (190, 159), (488, 0)],
  [(257, 277), (262, 279), (266, 281), (277, 291), (280, 293), (282, 295), (686, 434), (556, 0)]
]

def hintsAtPart9 : Array (List (ℕ × ℕ)) := #[
  [(260, 279), (268, 283), (275, 295), (276, 297), (277, 299), (493, 0)],
  [(519, 271), (690, 291), (686, 434), (689, 299), (399, 425), (410, 429), (413, 431), (426, 443), (643, 297), (439, 294), (255, 277), (264, 281), (278, 293), (502, 0)],
  [(513, 55), (517, 285), (518, 79), (519, 271), (520, 77), (553, 71), (554, 83), (612, 43), (638, 39), (690, 291), (134, 85), (681, 355), (456, 16), (622, 175), (17, 11), (514, 153), (688, 166), (195, 165), (205, 179), (503, 0)],
  [(517, 285), (518, 79), (519, 271), (520, 77), (553, 71), (554, 83), (690, 291), (195, 165), (205, 179), (134, 85), (503, 0)],
  [(517, 285), (518, 79), (519, 271), (520, 77), (553, 71), (554, 83), (666, 433), (690, 291), (686, 434), (689, 299), (691, 278), (410, 429), (413, 431), (426, 443), (427, 445), (261, 297), (585, 46), (54, 31), (681, 355), (622, 175), (644, 80), (134, 85), (692, 18), (18, 11), (514, 153), (693, 167), (687, 168), (196, 165), (209, 179), (503, 0)],
  [(638, 39), (662, 415), (663, 399), (664, 395), (51, 31), (61, 37), (75, 47), (77, 53), (635, 0)],
  [(513, 55), (611, 57), (612, 43), (638, 39), (695, 41), (184, 155), (194, 159), (205, 167), (209, 169), (215, 175), (582, 17), (586, 19), (464, 0)],
  [(695, 41), (12, 7), (18, 11), (35, 21), (36, 23), (38, 27), (39, 29), (645, 177), (694, 170), (191, 159), (206, 169), (483, 0)],
  [(513, 55), (611, 57), (612, 43), (638, 39), (695, 41), (108, 63), (120, 73), (134, 85), (135, 87), (136, 89), (667, 29), (680, 31), (658, 37), (659, 53), (564, 46), (681, 355), (696, 179), (93, 59), (622, 175), (589, 427), (598, 441), (697, 19), (464, 16), (11, 7), (17, 11), (30, 21), (31, 23), (33, 27), (488, 158), (188, 165), (190, 169), (193, 177), (442, 0)],
  [(638, 39), (695, 41), (108, 63), (120, 73), (134, 85), (135, 87), (136, 89), (698, 154), (658, 37), (659, 53), (177, 165), (179, 169), (182, 175), (183, 177), (184, 179), (442, 0)],
  [(513, 55), (552, 61), (553, 71), (554, 83), (611, 57), (612, 43), (638, 39), (662, 415), (663, 399), (664, 395), (695, 41), (591, 11), (603, 21), (547, 23), (635, 46), (681, 355), (93, 59), (589, 427), (598, 441), (684, 443), (676, 19), (678, 434), (464, 16), (410, 429), (413, 431), (11, 7), (33, 27), (644, 176), (183, 155), (193, 159), (488, 0)],
  [(611, 57), (612, 43), (638, 39), (666, 433), (695, 41), (49, 37), (54, 47), (56, 53), (59, 59), (680, 81), (561, 439), (588, 429), (589, 427), (597, 445), (598, 441), (585, 176), (676, 19), (183, 155), (193, 159), (208, 169), (551, 5), (582, 17), (604, 0)],
  [(513, 55), (611, 57), (612, 43), (638, 39), (695, 41), (701, 31), (564, 46), (700, 28), (93, 59), (34, 17), (39, 19), (485, 0)],
  [(695, 41), (702, 174), (579, 46), (622, 354), (54, 31), (681, 0)],
  [(288, 301), (300, 311), (309, 315), (314, 317), (318, 323), (450, 0)],
  [(511, 325), (657, 329), (704, 327), (293, 309), (304, 313), (500, 0)],
  [(513, 55), (560, 49), (611, 57), (612, 43), (638, 39), (407, 427), (416, 431), (425, 435), (434, 443), (477, 0)],
  [(511, 325), (512, 319), (657, 329), (704, 327), (686, 426), (405, 437), (408, 443), (557, 317), (656, 315), (705, 323), (510, 301), (450, 310), (290, 309), (294, 313), (476, 0)],
  [(172, 153), (198, 165), (214, 177), (215, 179), (643, 297), (642, 0)],
  [(552, 61), (553, 71), (554, 83), (177, 155), (188, 159), (195, 167), (196, 169), (198, 175), (105, 73), (110, 85), (111, 87), (112, 89), (551, 5), (582, 17), (499, 0)]
]

def hintsAtPart10 : Array (List (ℕ × ℕ)) := #[
  [(666, 433), (603, 21), (676, 19), (587, 4), (608, 26), (8, 0)],
  [(552, 61), (553, 71), (554, 83), (666, 433), (591, 11), (603, 21), (707, 434), (547, 23), (404, 427), (426, 443), (427, 445), (676, 19), (460, 62), (643, 297), (708, 175), (602, 179), (709, 165), (660, 29), (710, 16), (11, 7), (33, 27), (514, 153), (642, 176), (183, 155), (193, 159), (488, 0)],
  [(611, 57), (612, 43), (638, 39), (63, 45), (64, 47), (68, 59), (567, 81), (561, 439), (588, 429), (706, 441), (711, 430), (402, 427), (413, 435), (679, 0)],
  [(611, 57), (612, 43), (638, 39), (712, 37), (703, 52), (90, 47), (97, 59), (561, 439), (588, 429), (589, 427), (598, 441), (679, 434), (711, 430), (413, 0)],
  [(690, 291), (253, 277), (258, 279), (263, 281), (269, 293), (270, 295), (556, 0)],
  [(513, 55), (611, 57), (612, 43), (638, 39), (695, 41), (712, 37), (713, 80), (108, 63), (120, 73), (134, 85), (135, 87), (136, 89), (667, 29), (659, 53), (564, 46), (681, 355), (93, 59), (622, 175), (589, 427), (598, 441), (684, 443), (686, 434), (689, 299), (410, 429), (413, 431), (714, 283), (643, 297), (699, 152), (166, 155), (167, 159), (170, 169), (697, 19), (582, 17), (464, 0)],
  [(404, 427), (410, 429), (413, 431), (425, 441), (426, 443), (714, 283), (169, 153), (178, 155), (195, 165), (202, 171), (204, 177), (205, 179), (689, 299), (643, 297), (642, 80), (693, 0)],
  [(513, 55), (611, 57), (612, 43), (638, 39), (686, 426), (402, 431), (405, 437), (406, 439), (408, 443), (707, 80), (559, 47), (108, 63), (120, 73), (134, 85), (135, 87), (136, 89), (567, 44), (658, 37), (88, 59), (451, 0)],
  [(513, 55), (611, 57), (612, 43), (638, 39), (695, 41), (169, 153), (195, 165), (201, 169), (204, 177), (205, 179), (716, 435), (717, 440), (407, 427), (416, 431), (428, 437), (431, 439), (434, 443), (558, 37), (559, 47), (451, 58), (482, 52), (97, 0)],
  [(718, 167), (713, 80), (715, 30), (680, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 610 then (if i < 550 then (if i < 530 then hintsAtPart0[i-510]?.getD [] else hintsAtPart1[i-530]?.getD []) else (if i < 570 then hintsAtPart2[i-550]?.getD [] else (if i < 590 then hintsAtPart3[i-570]?.getD [] else hintsAtPart4[i-590]?.getD []))) else (if i < 670 then (if i < 630 then hintsAtPart5[i-610]?.getD [] else (if i < 650 then hintsAtPart6[i-630]?.getD [] else hintsAtPart7[i-650]?.getD [])) else (if i < 690 then hintsAtPart8[i-670]?.getD [] else (if i < 710 then hintsAtPart9[i-690]?.getD [] else hintsAtPart10[i-710]?.getD []))))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (510+i)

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
theorem allSeedsChunk496 : (List.range' 496 14).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 510) : testSeed i = true := by
  have partition : List.range 510 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 14) := by decide +kernel
  have all : (List.range 510).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496]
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
theorem allRupChunk204 : (List.range' 204 6).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 210) : testRup i = true := by
  have partition : List.range 210 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 12) ++ (List.range' 156 12) ++ (List.range' 168 12) ++ (List.range' 180 12) ++ (List.range' 192 12) ++ (List.range' 204 6) := by decide +kernel
  have all : (List.range 210).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144, allRupChunk156, allRupChunk168, allRupChunk180, allRupChunk192, allRupChunk204]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 510 719 allSeeds
  · intro j lo hi
    have check := allRup (j-510) (by omega)
    have e : 510+(j-510) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29923_aux

theorem PEqualNP.Outside.L_lib_29923 :
    let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 11], [5, 12], [0, 6], [0, 13], [1, 8], [2, 9], [1, 2], [2, 3], [4, 5], [5, 6], [0, 14], [0, 1]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 7 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29923_aux.verified M hM
