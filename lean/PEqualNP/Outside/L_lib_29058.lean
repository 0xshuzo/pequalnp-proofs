import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29058_aux
def base : List (List ℕ) := [[1, 3], [2, 10], [0, 1], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 11], [0, 12], [2, 13], [0, 14], [0, 2]]
def n : ℕ := 15
def s : ℕ := 9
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
  [5, 9],
  [5, 11],
  [5, 21],
  [5, 23],
  [5, 25],
  [5, 27],
  [5, 29],
  [9, 15],
  [9, 19],
  [9, 21],
  [9, 23],
  [9, 25],
  [9, 27],
  [9, 29],
  [11, 21],
  [11, 23],
  [11, 25],
  [11, 27],
  [11, 29],
  [13, 21]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [13, 23],
  [13, 25],
  [13, 27],
  [13, 29],
  [15, 21],
  [15, 23],
  [15, 25],
  [15, 27],
  [15, 29],
  [17, 21],
  [17, 23],
  [17, 25],
  [17, 27],
  [17, 29],
  [19, 21],
  [19, 23],
  [19, 25],
  [19, 27],
  [19, 29],
  [21, 25]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [21, 29],
  [25, 29],
  [37, 43],
  [37, 45],
  [37, 47],
  [37, 49],
  [39, 43],
  [39, 45],
  [39, 47],
  [39, 49],
  [43, 53],
  [43, 55],
  [43, 57],
  [43, 59],
  [45, 53],
  [45, 55],
  [45, 57],
  [45, 59],
  [47, 53],
  [47, 55]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [47, 57],
  [47, 59],
  [49, 53],
  [49, 55],
  [49, 57],
  [49, 59],
  [53, 57],
  [53, 59],
  [55, 57],
  [55, 59],
  [67, 81],
  [67, 83],
  [67, 87],
  [69, 81],
  [69, 83],
  [69, 87],
  [71, 81],
  [71, 83],
  [71, 87],
  [73, 81]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [73, 83],
  [73, 87],
  [75, 81],
  [75, 83],
  [75, 87],
  [77, 81],
  [77, 83],
  [77, 87],
  [79, 81],
  [79, 83],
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

def rowsAtPart5 : Array (List ℕ) := #[
  [95, 111],
  [95, 113],
  [95, 115],
  [95, 117],
  [95, 119],
  [101, 103],
  [101, 105],
  [101, 107],
  [101, 109],
  [101, 111],
  [101, 113],
  [101, 115],
  [101, 117],
  [101, 119],
  [103, 111],
  [103, 113],
  [103, 115],
  [103, 117],
  [103, 119],
  [105, 111]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [105, 113],
  [105, 115],
  [105, 117],
  [105, 119],
  [107, 111],
  [107, 113],
  [107, 115],
  [107, 117],
  [107, 119],
  [109, 111],
  [109, 113],
  [109, 115],
  [109, 117],
  [109, 119],
  [111, 113],
  [111, 115],
  [111, 119],
  [121, 123],
  [121, 133],
  [121, 135]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [121, 137],
  [121, 139],
  [121, 141],
  [123, 127],
  [123, 147],
  [127, 133],
  [127, 135],
  [127, 137],
  [127, 139],
  [127, 141],
  [133, 135],
  [133, 137],
  [133, 139],
  [133, 147],
  [135, 147],
  [137, 147],
  [139, 147],
  [141, 147],
  [155, 159],
  [155, 165]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [155, 171],
  [155, 173],
  [155, 175],
  [155, 177],
  [155, 179],
  [159, 165],
  [159, 167],
  [159, 169],
  [165, 167],
  [165, 169],
  [165, 171],
  [165, 173],
  [165, 175],
  [165, 177],
  [165, 179],
  [167, 171],
  [167, 173],
  [167, 175],
  [167, 177],
  [167, 179]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [169, 171],
  [169, 173],
  [169, 175],
  [169, 177],
  [169, 179],
  [181, 183],
  [181, 197],
  [181, 199],
  [181, 201],
  [183, 187],
  [183, 191],
  [183, 207],
  [187, 197],
  [187, 199],
  [187, 201],
  [191, 197],
  [191, 199],
  [191, 201],
  [197, 199],
  [197, 207]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [199, 207],
  [201, 207],
  [215, 219],
  [215, 223],
  [215, 231],
  [215, 233],
  [215, 235],
  [215, 239],
  [219, 229],
  [223, 229],
  [229, 231],
  [229, 233],
  [229, 235],
  [229, 237],
  [229, 239],
  [241, 243],
  [243, 247],
  [243, 249],
  [243, 251],
  [243, 253]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [243, 255],
  [307, 325],
  [309, 325],
  [309, 327],
  [309, 329],
  [311, 325],
  [311, 327],
  [311, 329],
  [313, 325],
  [313, 327],
  [313, 329],
  [315, 325],
  [315, 327],
  [315, 329],
  [317, 325],
  [317, 327],
  [317, 329],
  [319, 325],
  [319, 327],
  [319, 329]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [325, 327],
  [325, 329],
  [333, 335],
  [333, 337],
  [333, 339],
  [333, 357],
  [333, 359],
  [335, 343],
  [335, 351],
  [337, 341],
  [337, 343],
  [337, 351],
  [337, 357],
  [337, 359],
  [339, 343],
  [339, 351],
  [339, 357],
  [341, 357],
  [343, 357],
  [343, 359]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [345, 357],
  [347, 357],
  [349, 357],
  [351, 357],
  [351, 359],
  [361, 367],
  [361, 369],
  [361, 383],
  [361, 389],
  [367, 383],
  [367, 389],
  [369, 373],
  [369, 383],
  [369, 389],
  [371, 389],
  [373, 389],
  [375, 389],
  [377, 389],
  [427, 429],
  [427, 431]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [427, 433],
  [427, 435],
  [427, 437],
  [427, 439],
  [429, 431],
  [429, 433],
  [429, 435],
  [429, 437],
  [429, 439],
  [429, 447],
  [431, 439],
  [433, 437],
  [433, 439],
  [439, 447],
  [78, 80, 82],
  [94, 100, 102, 104, 106, 108, 110],
  [182, 196, 198, 200],
  [122, 132, 134, 136, 138, 140],
  [80, 82, 84, 86, 88],
  [334, 336, 338, 356, 358]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [36, 38, 52, 54, 56, 58, 70, 72, 74, 76, 78],
  [42, 44, 46, 48, 52, 54, 66, 68, 70, 86, 88],
  [66, 68, 70, 72, 74, 76, 78, 80, 324, 326, 328],
  [8, 10, 20, 22, 24, 26, 28, 432, 434, 436, 438],
  [426, 428, 436, 438],
  [4, 8, 10, 12, 14, 16, 18, 20, 24],
  [240, 246, 248, 252, 426, 428, 432, 438],
  [242],
  [66, 80, 86, 308, 310, 312, 314, 316, 318, 324, 328],
  [66, 80, 86, 88, 308, 310, 312, 314, 316, 318, 324],
  [70, 72, 74, 76, 78, 80, 84, 306, 308, 326, 328, 332, 340, 342, 344, 346, 348, 350, 366, 368, 382, 388],
  [360, 366, 368, 388],
  [42, 44, 46, 48, 66, 68, 70, 82, 84, 86, 88],
  [66, 70, 72, 74, 76, 78, 80, 84, 308, 326, 328, 332, 336, 340, 342, 344, 346, 348, 350, 368, 382, 388],
  [360, 366, 368, 370, 372, 426, 428, 430, 432, 446],
  [70, 80, 84, 86, 88, 306, 308, 312, 314, 316, 318, 332, 340, 350, 356, 358],
  [4, 8, 10, 12, 14, 16, 18, 20, 28],
  [66, 68, 70, 74, 76, 78, 80, 84, 312, 326, 328, 332, 336, 338, 340, 344, 346, 348, 350, 372, 382, 388],
  [100, 110, 112, 114, 116, 118, 426, 432, 434, 436, 438],
  [10, 20, 22, 24, 26, 28, 428, 432, 434, 436, 438]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [4, 8, 10, 12, 14, 16, 18, 24, 28],
  [20, 22, 24, 26, 28, 428, 430, 432, 434, 436, 438],
  [66, 80, 84, 86, 308, 310, 312, 314, 316, 318, 328, 332, 336, 350, 356],
  [154, 164, 166, 168],
  [102, 108, 110, 112, 114, 118, 120, 126, 134, 136, 146, 158, 168, 170, 172, 174, 178, 180, 186, 190, 196, 206, 360, 366, 370, 374, 376, 426, 430, 434, 436, 446],
  [94, 100, 102, 104, 106, 108, 114],
  [102, 106, 108, 110, 112, 114, 118, 120, 126, 134, 146, 158, 166, 168, 170, 172, 174, 178, 180, 186, 190, 206, 218, 222, 228, 230, 232, 234, 238, 360, 366, 370, 374, 426, 430, 434, 446],
  [214, 228],
  [102, 106, 110, 112, 114, 116, 118, 120, 126, 134, 138, 158, 166, 170, 172, 174, 176, 178, 180, 186, 190, 198, 218, 222, 230, 232, 234, 236, 238, 240, 246, 250, 254, 426, 430, 434, 438],
  [104, 106, 108, 110, 112, 114, 118, 120, 126, 132, 146, 360, 366, 370, 372, 426, 430, 432, 446],
  [102, 104, 110, 112, 114, 116, 118, 120, 126, 136, 138, 158, 164, 170, 172, 174, 176, 178, 426, 430, 436, 438],
  [43, 78, 76, 74, 72, 70],
  [59, 70, 86, 88, 66, 68],
  [47, 78, 76, 74, 70, 72],
  [57, 70, 86, 88, 68, 66],
  [49, 78, 76, 74, 72, 70],
  [82, 84, 86, 88],
  [87, 324, 326, 328],
  [82, 80, 86],
  [80, 66, 324, 326, 328]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [81],
  [82],
  [328, 324],
  [324],
  [333],
  [361, 344, 346, 348, 350, 340, 342],
  [368, 388, 336, 344, 346, 348, 350, 340, 342],
  [388, 336, 338, 346, 348, 350, 340, 344, 342],
  [21, 18, 4, 14, 10, 24, 28],
  [18, 24, 4, 14, 10, 28, 26, 428, 432, 438],
  [24, 26, 10, 28, 432, 438, 4, 14, 428],
  [25],
  [389, 432, 426, 430, 428, 446],
  [343],
  [357, 361],
  [350, 356],
  [356],
  [433],
  [28, 4, 10, 14, 438, 428],
  [4, 14, 10, 438, 428]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [5, 434, 438, 436],
  [10, 428, 438],
  [428, 438],
  [121],
  [181],
  [101, 126, 446, 430, 132, 146, 426],
  [108, 106, 104, 110, 132, 112, 118, 126, 146, 426, 430, 446],
  [109, 438],
  [100, 118, 114, 110, 112, 438],
  [127],
  [147],
  [429, 108, 112, 118, 104, 106, 132, 114, 110],
  [428, 426],
  [113],
  [119],
  [439],
  [110, 100],
  [100],
  [187],
  [178, 174, 170, 172, 158, 176, 196, 190, 206]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [179],
  [155],
  [177],
  [167],
  [164],
  [207],
  [196],
  [233],
  [229],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 140 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []) else (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])))) else (if i < 300 then (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []))) else (if i < 340 then (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD []) else (if i < 360 then rowsAtPart17[i-340]?.getD [] else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 4),
  (1, 0, 2, 5),
  (1, 0, 2, 10),
  (1, 0, 2, 11),
  (1, 0, 2, 12),
  (1, 0, 2, 13),
  (1, 0, 2, 14),
  (1, 0, 4, 7),
  (1, 0, 4, 9),
  (1, 0, 4, 10),
  (1, 0, 4, 11),
  (1, 0, 4, 12),
  (1, 0, 4, 13),
  (1, 0, 4, 14),
  (1, 0, 5, 10),
  (1, 0, 5, 11),
  (1, 0, 5, 12),
  (1, 0, 5, 13),
  (1, 0, 5, 14),
  (1, 0, 6, 10)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 6, 11),
  (1, 0, 6, 12),
  (1, 0, 6, 13),
  (1, 0, 6, 14),
  (1, 0, 7, 10),
  (1, 0, 7, 11),
  (1, 0, 7, 12),
  (1, 0, 7, 13),
  (1, 0, 7, 14),
  (1, 0, 8, 10),
  (1, 0, 8, 11),
  (1, 0, 8, 12),
  (1, 0, 8, 13),
  (1, 0, 8, 14),
  (1, 0, 9, 10),
  (1, 0, 9, 11),
  (1, 0, 9, 12),
  (1, 0, 9, 13),
  (1, 0, 9, 14),
  (1, 0, 10, 12)
]

def keysAtPart2 : Array (Key) := #[
  (1, 0, 10, 14),
  (1, 0, 12, 14),
  (1, 1, 3, 6),
  (1, 1, 3, 7),
  (1, 1, 3, 8),
  (1, 1, 3, 9),
  (1, 1, 4, 6),
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 4, 9),
  (1, 1, 6, 11),
  (1, 1, 6, 12),
  (1, 1, 6, 13),
  (1, 1, 6, 14),
  (1, 1, 7, 11),
  (1, 1, 7, 12),
  (1, 1, 7, 13),
  (1, 1, 7, 14),
  (1, 1, 8, 11),
  (1, 1, 8, 12)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 8, 13),
  (1, 1, 8, 14),
  (1, 1, 9, 11),
  (1, 1, 9, 12),
  (1, 1, 9, 13),
  (1, 1, 9, 14),
  (1, 1, 11, 13),
  (1, 1, 11, 14),
  (1, 1, 12, 13),
  (1, 1, 12, 14),
  (1, 2, 3, 10),
  (1, 2, 3, 11),
  (1, 2, 3, 13),
  (1, 2, 4, 10),
  (1, 2, 4, 11),
  (1, 2, 4, 13),
  (1, 2, 5, 10),
  (1, 2, 5, 11),
  (1, 2, 5, 13),
  (1, 2, 6, 10)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 6, 11),
  (1, 2, 6, 13),
  (1, 2, 7, 10),
  (1, 2, 7, 11),
  (1, 2, 7, 13),
  (1, 2, 8, 10),
  (1, 2, 8, 11),
  (1, 2, 8, 13),
  (1, 2, 9, 10),
  (1, 2, 9, 11),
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

def keysAtPart5 : Array (Key) := #[
  (1, 3, 2, 10),
  (1, 3, 2, 11),
  (1, 3, 2, 12),
  (1, 3, 2, 13),
  (1, 3, 2, 14),
  (1, 3, 5, 6),
  (1, 3, 5, 7),
  (1, 3, 5, 8),
  (1, 3, 5, 9),
  (1, 3, 5, 10),
  (1, 3, 5, 11),
  (1, 3, 5, 12),
  (1, 3, 5, 13),
  (1, 3, 5, 14),
  (1, 3, 6, 10),
  (1, 3, 6, 11),
  (1, 3, 6, 12),
  (1, 3, 6, 13),
  (1, 3, 6, 14),
  (1, 3, 7, 10)
]

def keysAtPart6 : Array (Key) := #[
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 7, 13),
  (1, 3, 7, 14),
  (1, 3, 8, 10),
  (1, 3, 8, 11),
  (1, 3, 8, 12),
  (1, 3, 8, 13),
  (1, 3, 8, 14),
  (1, 3, 9, 10),
  (1, 3, 9, 11),
  (1, 3, 9, 12),
  (1, 3, 9, 13),
  (1, 3, 9, 14),
  (1, 3, 10, 11),
  (1, 3, 10, 12),
  (1, 3, 10, 14),
  (1, 4, 0, 1),
  (1, 4, 0, 6),
  (1, 4, 0, 7)
]

def keysAtPart7 : Array (Key) := #[
  (1, 4, 0, 8),
  (1, 4, 0, 9),
  (1, 4, 0, 10),
  (1, 4, 1, 3),
  (1, 4, 1, 13),
  (1, 4, 3, 6),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 9),
  (1, 4, 3, 10),
  (1, 4, 6, 7),
  (1, 4, 6, 8),
  (1, 4, 6, 9),
  (1, 4, 6, 13),
  (1, 4, 7, 13),
  (1, 4, 8, 13),
  (1, 4, 9, 13),
  (1, 4, 10, 13),
  (1, 5, 2, 4),
  (1, 5, 2, 7)
]

def keysAtPart8 : Array (Key) := #[
  (1, 5, 2, 10),
  (1, 5, 2, 11),
  (1, 5, 2, 12),
  (1, 5, 2, 13),
  (1, 5, 2, 14),
  (1, 5, 4, 7),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 7, 8),
  (1, 5, 7, 9),
  (1, 5, 7, 10),
  (1, 5, 7, 11),
  (1, 5, 7, 12),
  (1, 5, 7, 13),
  (1, 5, 7, 14),
  (1, 5, 8, 10),
  (1, 5, 8, 11),
  (1, 5, 8, 12),
  (1, 5, 8, 13),
  (1, 5, 8, 14)
]

def keysAtPart9 : Array (Key) := #[
  (1, 5, 9, 10),
  (1, 5, 9, 11),
  (1, 5, 9, 12),
  (1, 5, 9, 13),
  (1, 5, 9, 14),
  (1, 6, 0, 1),
  (1, 6, 0, 8),
  (1, 6, 0, 9),
  (1, 6, 0, 10),
  (1, 6, 1, 3),
  (1, 6, 1, 5),
  (1, 6, 1, 13),
  (1, 6, 3, 8),
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 8, 9),
  (1, 6, 8, 13)
]

def keysAtPart10 : Array (Key) := #[
  (1, 6, 9, 13),
  (1, 6, 10, 13),
  (1, 7, 2, 4),
  (1, 7, 2, 6),
  (1, 7, 2, 10),
  (1, 7, 2, 11),
  (1, 7, 2, 12),
  (1, 7, 2, 14),
  (1, 7, 4, 9),
  (1, 7, 6, 9),
  (1, 7, 9, 10),
  (1, 7, 9, 11),
  (1, 7, 9, 12),
  (1, 7, 9, 13),
  (1, 7, 9, 14),
  (1, 8, 0, 1),
  (1, 8, 1, 3),
  (1, 8, 1, 4),
  (1, 8, 1, 5),
  (1, 8, 1, 6)
]

def keysAtPart11 : Array (Key) := #[
  (1, 8, 1, 7),
  (1, 10, 3, 12),
  (1, 10, 4, 12),
  (1, 10, 4, 13),
  (1, 10, 4, 14),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 5, 14),
  (1, 10, 6, 12),
  (1, 10, 6, 13),
  (1, 10, 6, 14),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 7, 14),
  (1, 10, 8, 12),
  (1, 10, 8, 13),
  (1, 10, 8, 14),
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 9, 14)
]

def keysAtPart12 : Array (Key) := #[
  (1, 10, 12, 13),
  (1, 10, 12, 14),
  (1, 11, 1, 2),
  (1, 11, 1, 3),
  (1, 11, 1, 4),
  (1, 11, 1, 13),
  (1, 11, 1, 14),
  (1, 11, 2, 6),
  (1, 11, 2, 10),
  (1, 11, 3, 5),
  (1, 11, 3, 6),
  (1, 11, 3, 10),
  (1, 11, 3, 13),
  (1, 11, 3, 14),
  (1, 11, 4, 6),
  (1, 11, 4, 10),
  (1, 11, 4, 13),
  (1, 11, 5, 13),
  (1, 11, 6, 13),
  (1, 11, 6, 14)
]

def keysAtPart13 : Array (Key) := #[
  (1, 11, 7, 13),
  (1, 11, 8, 13),
  (1, 11, 9, 13),
  (1, 11, 10, 13),
  (1, 11, 10, 14),
  (1, 12, 0, 3),
  (1, 12, 0, 4),
  (1, 12, 0, 11),
  (1, 12, 0, 14),
  (1, 12, 3, 11),
  (1, 12, 3, 14),
  (1, 12, 4, 6),
  (1, 12, 4, 11),
  (1, 12, 4, 14),
  (1, 12, 5, 14),
  (1, 12, 6, 14),
  (1, 12, 7, 14),
  (1, 12, 8, 14),
  (1, 14, 3, 4),
  (1, 14, 3, 5)
]

def keysAtPart14 : Array (Key) := #[
  (1, 14, 3, 6),
  (1, 14, 3, 7),
  (1, 14, 3, 8),
  (1, 14, 3, 9),
  (1, 14, 4, 5),
  (1, 14, 4, 6),
  (1, 14, 4, 7),
  (1, 14, 4, 8),
  (1, 14, 4, 9),
  (1, 14, 4, 13),
  (1, 14, 5, 9),
  (1, 14, 6, 8),
  (1, 14, 6, 9),
  (1, 14, 9, 13),
  (2, 3587, 0, 0),
  (2, 2038, 0, 0),
  (2, 1926, 0, 0),
  (2, 2022, 0, 0),
  (2, 1020, 0, 0),
  (2, 4066, 0, 0)
]

def keysAtPart15 : Array (Key) := #[
  (2, 995, 0, 0),
  (2, 8132, 0, 0),
  (2, 2043, 0, 0),
  (2, 965, 0, 0),
  (2, 797, 0, 0),
  (2, 6142, 0, 0),
  (2, 605, 0, 0),
  (2, 518, 0, 0),
  (2, 23540, 0, 0),
  (2, 7156, 0, 0),
  (2, 6115, 0, 0),
  (2, 8162, 0, 0),
  (2, 1988, 0, 0),
  (2, 6123, 0, 0),
  (2, 24450, 0, 0),
  (2, 3036, 0, 0),
  (2, 18430, 0, 0),
  (2, 6075, 0, 0),
  (2, 973, 0, 0),
  (2, 981, 0, 0)
]

def keysAtPart16 : Array (Key) := #[
  (2, 21502, 0, 0),
  (2, 1013, 0, 0),
  (2, 19444, 0, 0),
  (2, 966, 0, 0),
  (2, 24146, 0, 0),
  (2, 5110, 0, 0),
  (2, 24402, 0, 0),
  (2, 774, 0, 0),
  (2, 685, 0, 0),
  (2, 24466, 0, 0),
  (2, 813, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0)))) else (if i < 240 then (if i < 200 then (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0)) else (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0))) else (if i < 280 then (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0)) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(42, 37), (46, 39), (50, 53), (51, 55), (52, 57), (53, 59), (300, 0)],
  [(53, 43), (57, 45), (61, 47), (65, 49), (67, 53), (69, 55), (301, 0)],
  [(44, 37), (48, 39), (58, 53), (59, 55), (60, 57), (61, 59), (300, 0)],
  [(52, 43), (56, 45), (60, 47), (64, 49), (66, 53), (68, 55), (301, 0)],
  [(45, 37), (49, 39), (62, 53), (63, 55), (64, 57), (65, 59), (300, 0)],
  [(298, 80), (70, 67), (73, 69), (76, 71), (79, 73), (82, 75), (85, 77), (88, 79), (332, 59), (334, 57), (331, 43), (333, 47), (335, 49), (312, 44), (43, 37), (47, 39), (54, 53), (55, 55), (300, 0)],
  [(72, 67), (75, 69), (78, 71), (81, 73), (84, 75), (87, 77), (91, 79), (95, 81), (302, 0)],
  [(294, 78), (90, 85), (92, 89), (298, 0)],
  [(337, 87), (338, 82), (74, 69), (77, 71), (80, 73), (83, 75), (86, 77), (89, 79), (302, 0)],
  [(93, 83), (94, 85), (95, 87), (96, 89), (336, 0)],
  [(340, 81), (294, 78), (338, 86), (91, 0)],
  [(340, 81), (341, 82), (71, 67), (98, 87), (339, 326), (223, 309), (226, 311), (229, 313), (232, 315), (235, 317), (238, 319), (308, 0)],
  [(340, 81), (341, 82), (342, 328), (71, 67), (98, 87), (99, 89), (224, 309), (227, 311), (230, 313), (233, 315), (236, 317), (239, 319), (309, 0)],
  [(242, 335), (243, 337), (244, 339), (245, 357), (246, 359), (299, 0)],
  [(340, 81), (341, 82), (343, 324), (344, 333), (265, 367), (266, 369), (267, 383), (268, 389), (77, 71), (80, 73), (83, 75), (86, 77), (89, 79), (97, 85), (221, 307), (222, 309), (240, 327), (241, 329), (310, 0)],
  [(340, 81), (341, 82), (343, 324), (344, 333), (345, 361), (71, 67), (77, 71), (80, 73), (83, 75), (86, 77), (89, 79), (97, 85), (222, 309), (240, 327), (241, 329), (311, 366), (313, 382), (269, 0)],
  [(340, 81), (341, 82), (343, 324), (344, 333), (346, 368), (71, 67), (74, 69), (77, 71), (83, 75), (86, 77), (89, 79), (97, 85), (228, 313), (240, 327), (241, 329), (271, 373), (272, 383), (317, 0)],
  [(9, 9), (19, 13), (29, 17), (320, 0)],
  [(307, 242), (348, 21), (215, 241), (216, 247), (217, 249), (219, 253), (306, 426), (281, 435), (282, 437), (319, 22), (10, 9), (20, 13), (30, 17), (305, 0)],
  [(307, 242), (349, 18), (215, 241), (216, 247), (217, 249), (219, 253), (8, 9), (34, 21), (35, 23), (306, 426), (281, 435), (282, 437), (303, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(4, 5), (11, 9), (16, 11), (21, 13), (26, 15), (31, 17), (36, 19), (39, 21), (41, 29), (316, 0)],
  [(268, 361), (270, 367), (273, 369), (274, 371), (275, 373), (314, 0)],
  [(247, 335), (250, 337), (254, 339), (258, 357), (259, 359), (299, 0)],
  [(353, 343), (257, 341), (260, 345), (261, 347), (262, 349), (263, 351), (345, 0)],
  [(340, 81), (341, 82), (343, 324), (344, 333), (71, 67), (77, 71), (97, 85), (98, 87), (99, 89), (221, 307), (222, 309), (225, 311), (228, 313), (231, 315), (234, 317), (237, 319), (241, 329), (322, 336), (249, 341), (253, 359), (315, 0)],
  [(355, 350), (248, 335), (251, 337), (255, 339), (264, 359), (299, 0)],
  [(280, 427), (285, 429), (291, 437), (292, 439), (304, 0)],
  [(351, 25), (357, 433), (350, 26), (12, 9), (22, 13), (32, 17), (37, 19), (320, 0)],
  [(351, 25), (358, 28), (13, 9), (23, 13), (33, 17), (38, 19), (40, 21), (305, 0)],
  [(351, 25), (357, 433), (0, 9), (1, 11), (2, 21), (3, 23), (5, 27), (6, 29), (303, 0)],
  [(307, 242), (351, 25), (357, 433), (215, 241), (216, 247), (217, 249), (219, 253), (306, 426), (281, 435), (282, 437), (360, 5), (359, 14), (7, 9), (24, 21), (25, 23), (27, 27), (28, 29), (303, 0)],
  [(307, 242), (351, 25), (357, 433), (361, 10), (215, 241), (216, 247), (217, 249), (219, 253), (14, 21), (15, 23), (17, 27), (18, 29), (306, 426), (279, 431), (281, 435), (282, 437), (321, 0)],
  [(137, 123), (138, 133), (139, 135), (140, 137), (141, 139), (142, 141), (297, 0)],
  [(185, 183), (186, 197), (187, 199), (188, 201), (296, 0)],
  [(353, 343), (356, 356), (357, 433), (363, 121), (106, 105), (107, 107), (108, 109), (109, 111), (110, 113), (111, 115), (113, 119), (252, 337), (256, 339), (257, 341), (260, 345), (261, 347), (262, 349), (263, 351), (354, 361), (347, 388), (270, 367), (274, 371), (275, 373), (329, 0)],
  [(353, 343), (356, 356), (357, 433), (363, 121), (365, 101), (252, 337), (256, 339), (257, 341), (260, 345), (261, 347), (262, 349), (263, 351), (354, 361), (347, 388), (270, 367), (274, 371), (275, 373), (329, 114), (102, 95), (116, 103), (295, 0)],
  [(357, 433), (108, 101), (129, 111), (130, 113), (131, 115), (132, 117), (133, 119), (362, 428), (278, 427), (286, 435), (287, 437), (318, 0)],
  [(357, 433), (362, 428), (367, 109), (278, 427), (286, 435), (287, 437), (318, 116), (103, 95), (117, 103), (122, 105), (127, 107), (295, 0)],
  [(143, 123), (145, 133), (146, 135), (147, 137), (148, 139), (149, 141), (297, 0)],
  [(144, 123), (153, 133), (154, 135), (155, 137), (156, 139), (157, 141), (297, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(369, 127), (370, 147), (278, 427), (284, 431), (289, 447), (366, 0)],
  [(353, 343), (356, 356), (357, 433), (362, 438), (252, 337), (256, 339), (257, 341), (260, 345), (261, 347), (262, 349), (263, 351), (290, 431), (293, 447), (347, 388), (352, 0)],
  [(101, 95), (110, 101), (115, 103), (120, 105), (125, 107), (130, 109), (134, 111), (295, 0)],
  [(104, 95), (113, 101), (118, 103), (123, 105), (128, 107), (133, 109), (136, 111), (295, 0)],
  [(283, 427), (288, 429), (372, 0)],
  [(373, 113), (374, 119), (375, 439), (367, 109), (368, 114), (102, 95), (116, 103), (121, 105), (126, 107), (295, 0)],
  [(375, 439), (376, 110), (367, 109), (100, 95), (114, 103), (119, 105), (124, 107), (135, 115), (325, 0)],
  [(189, 183), (192, 197), (193, 199), (194, 201), (296, 0)],
  [(353, 343), (356, 356), (363, 121), (364, 181), (369, 127), (370, 147), (373, 113), (374, 119), (375, 439), (377, 100), (378, 187), (252, 337), (256, 339), (257, 341), (260, 345), (261, 347), (262, 349), (263, 351), (354, 361), (362, 428), (367, 109), (105, 103), (106, 105), (107, 107), (109, 111), (111, 115), (112, 117), (347, 388), (278, 427), (284, 431), (286, 435), (287, 437), (289, 447), (371, 132), (270, 367), (274, 371), (276, 375), (277, 377), (150, 135), (151, 137), (152, 139), (324, 168), (330, 164), (169, 0)],
  [(164, 155), (174, 165), (179, 167), (184, 169), (323, 0)],
  [(363, 121), (369, 127), (373, 113), (374, 119), (375, 439), (377, 100), (380, 179), (158, 159), (159, 165), (160, 171), (161, 173), (162, 175), (163, 177), (362, 428), (367, 109), (105, 103), (106, 105), (107, 107), (109, 111), (111, 115), (112, 117), (278, 427), (284, 431), (287, 437), (371, 132), (151, 137), (152, 139), (330, 0)],
  [(381, 155), (173, 165), (178, 167), (183, 169), (323, 0)],
  [(363, 121), (369, 127), (373, 113), (374, 119), (375, 439), (377, 100), (380, 179), (382, 177), (166, 159), (168, 165), (175, 171), (176, 173), (177, 175), (362, 428), (367, 109), (105, 103), (106, 105), (107, 107), (109, 111), (111, 115), (112, 117), (278, 427), (284, 431), (287, 437), (371, 132), (151, 137), (152, 139), (330, 0)],
  [(363, 121), (369, 127), (373, 113), (374, 119), (375, 439), (377, 100), (380, 179), (381, 155), (382, 177), (383, 167), (362, 428), (367, 109), (105, 103), (106, 105), (107, 107), (109, 111), (111, 115), (112, 117), (323, 168), (278, 427), (284, 431), (287, 437), (371, 132), (167, 159), (180, 171), (181, 173), (182, 175), (151, 137), (152, 139), (330, 0)],
  [(191, 183), (199, 197), (200, 199), (201, 201), (296, 0)],
  [(380, 179), (382, 177), (384, 164), (385, 207), (165, 159), (170, 171), (171, 173), (172, 175), (379, 190), (190, 183), (196, 199), (197, 201), (296, 0)],
  [(205, 215), (211, 229), (327, 0)],
  [(307, 242), (363, 121), (364, 181), (369, 127), (373, 113), (374, 119), (375, 439), (377, 100), (378, 187), (380, 179), (382, 177), (383, 167), (384, 164), (386, 196), (387, 233), (208, 219), (209, 223), (210, 231), (212, 235), (213, 237), (214, 239), (215, 241), (216, 247), (218, 251), (220, 255), (362, 428), (367, 109), (105, 103), (106, 105), (107, 107), (109, 111), (111, 115), (112, 117), (165, 159), (170, 171), (171, 173), (172, 175), (195, 191), (198, 199), (278, 427), (284, 431), (286, 435), (371, 132), (150, 135), (152, 139), (328, 0)],
  [(353, 343), (356, 356), (363, 121), (364, 181), (369, 127), (370, 147), (373, 113), (374, 119), (375, 439), (377, 100), (378, 187), (380, 179), (383, 167), (384, 164), (385, 207), (386, 196), (387, 233), (388, 229), (252, 337), (256, 339), (257, 341), (260, 345), (261, 347), (262, 349), (263, 351), (354, 361), (362, 428), (367, 109), (105, 103), (106, 105), (107, 107), (109, 111), (111, 115), (165, 159), (169, 169), (170, 171), (171, 173), (172, 175), (195, 191), (327, 214), (347, 388), (278, 427), (284, 431), (286, 435), (289, 447), (371, 132), (202, 219), (203, 223), (204, 231), (206, 235), (207, 239), (270, 367), (274, 371), (276, 375), (150, 135), (326, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 351 then hintsAtPart0[i-331]?.getD [] else (if i < 371 then hintsAtPart1[i-351]?.getD [] else hintsAtPart2[i-371]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (331+i)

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
theorem allSeedsChunk320 : (List.range' 320 11).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 331) : testSeed i = true := by
  have partition : List.range 331 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 11) := by decide +kernel
  have all : (List.range 331).all testSeed = true := by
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
theorem allRupChunk48 : (List.range' 48 11).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 59) : testRup i = true := by
  have partition : List.range 59 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 11) := by decide +kernel
  have all : (List.range 59).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 331 389 allSeeds
  · intro j lo hi
    have check := allRup (j-331) (by omega)
    have e : 331+(j-331) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29058_aux

theorem PEqualNP.Outside.L_lib_29058 :
    let N : List (List ℕ) := [[1, 3], [2, 10], [0, 1], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 11], [0, 12], [2, 13], [0, 14], [0, 2]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 13 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29058_aux.verified M hM
