import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29937_aux
def base : List (List ℕ) := [[2, 6], [7, 8], [1, 14], [4, 10], [11, 12], [0, 6], [2, 13], [3, 8, 9], [3, 4, 9], [3, 4], [4, 5], [0, 5, 12], [0, 5], [1, 2], [1, 3]]
def n : ℕ := 15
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
  [3, 7],
  [3, 11],
  [3, 15],
  [3, 19],
  [3, 21],
  [3, 29],
  [7, 9],
  [7, 11],
  [7, 15],
  [7, 17],
  [7, 19],
  [7, 21],
  [7, 23],
  [7, 25],
  [7, 27],
  [9, 11],
  [9, 21],
  [9, 29],
  [11, 15],
  [11, 17]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [11, 19],
  [11, 21],
  [11, 23],
  [11, 25],
  [11, 27],
  [11, 29],
  [15, 17],
  [15, 21],
  [15, 23],
  [15, 27],
  [15, 29],
  [17, 19],
  [17, 21],
  [17, 29],
  [19, 21],
  [19, 23],
  [19, 27],
  [19, 29],
  [21, 23],
  [21, 25]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [21, 27],
  [21, 29],
  [23, 29],
  [25, 29],
  [27, 29],
  [91, 93],
  [91, 95],
  [91, 101],
  [91, 103],
  [91, 105],
  [91, 109],
  [91, 113],
  [91, 117],
  [93, 95],
  [93, 107],
  [93, 109],
  [93, 113],
  [93, 115],
  [93, 119],
  [95, 101]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [95, 103],
  [95, 105],
  [95, 113],
  [95, 115],
  [95, 117],
  [101, 107],
  [101, 109],
  [101, 113],
  [101, 115],
  [101, 119],
  [103, 107],
  [103, 109],
  [103, 113],
  [103, 115],
  [103, 119],
  [105, 107],
  [105, 113],
  [105, 115],
  [105, 119],
  [107, 109]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [107, 117],
  [109, 113],
  [109, 115],
  [109, 117],
  [109, 119],
  [113, 115],
  [113, 117],
  [115, 117],
  [115, 119],
  [117, 119],
  [153, 157],
  [153, 159],
  [153, 165],
  [153, 167],
  [153, 169],
  [153, 171],
  [153, 173],
  [153, 175],
  [153, 177],
  [153, 179]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [157, 159],
  [157, 177],
  [159, 165],
  [159, 169],
  [159, 171],
  [159, 173],
  [159, 175],
  [159, 177],
  [159, 179],
  [165, 167],
  [165, 173],
  [165, 175],
  [165, 177],
  [167, 169],
  [167, 177],
  [169, 173],
  [169, 175],
  [169, 177],
  [171, 177],
  [173, 175]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [173, 177],
  [175, 177],
  [177, 179],
  [183, 187],
  [183, 189],
  [183, 191],
  [183, 195],
  [183, 197],
  [183, 201],
  [183, 205],
  [183, 209],
  [187, 189],
  [187, 191],
  [187, 195],
  [187, 197],
  [187, 199],
  [187, 201],
  [187, 205],
  [189, 191],
  [189, 195]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [189, 197],
  [189, 199],
  [189, 201],
  [189, 205],
  [189, 209],
  [191, 195],
  [191, 197],
  [191, 199],
  [191, 201],
  [191, 205],
  [191, 209],
  [195, 197],
  [195, 201],
  [195, 209],
  [197, 201],
  [199, 201],
  [199, 209],
  [201, 203],
  [205, 209],
  [271, 275]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [271, 287],
  [271, 291],
  [271, 293],
  [271, 295],
  [271, 299],
  [273, 299],
  [275, 281],
  [275, 283],
  [275, 285],
  [275, 287],
  [275, 291],
  [275, 293],
  [275, 299],
  [281, 287],
  [281, 291],
  [281, 299],
  [283, 287],
  [283, 291],
  [283, 299],
  [285, 287]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [285, 299],
  [287, 291],
  [287, 293],
  [287, 295],
  [287, 297],
  [287, 299],
  [291, 293],
  [291, 295],
  [291, 297],
  [291, 299],
  [293, 295],
  [293, 299],
  [295, 299],
  [297, 299],
  [301, 303],
  [301, 305],
  [301, 317],
  [301, 319],
  [303, 305],
  [303, 307]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [303, 313],
  [303, 317],
  [303, 319],
  [303, 323],
  [303, 325],
  [303, 327],
  [303, 329],
  [305, 313],
  [305, 323],
  [305, 325],
  [305, 327],
  [307, 313],
  [307, 327],
  [313, 315],
  [313, 317],
  [313, 319],
  [313, 323],
  [313, 325],
  [313, 327],
  [313, 329]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [315, 317],
  [315, 319],
  [315, 325],
  [317, 319],
  [317, 323],
  [317, 325],
  [317, 327],
  [319, 323],
  [319, 325],
  [323, 325],
  [325, 327],
  [325, 329],
  [327, 329],
  [363, 367],
  [363, 375],
  [363, 381],
  [363, 383],
  [363, 389],
  [367, 373],
  [367, 375]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [367, 377],
  [367, 379],
  [367, 381],
  [367, 383],
  [367, 387],
  [367, 389],
  [373, 375],
  [373, 379],
  [373, 381],
  [373, 383],
  [373, 389],
  [375, 379],
  [375, 381],
  [375, 383],
  [375, 387],
  [375, 389],
  [377, 381],
  [377, 383],
  [377, 389],
  [379, 381]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [379, 383],
  [379, 389],
  [381, 383],
  [381, 387],
  [383, 387],
  [383, 389],
  [387, 389],
  [397, 401],
  [397, 405],
  [397, 409],
  [397, 419],
  [399, 401],
  [399, 407],
  [399, 409],
  [399, 411],
  [399, 419],
  [401, 405],
  [401, 407],
  [401, 409],
  [401, 411]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [401, 415],
  [401, 419],
  [403, 409],
  [403, 419],
  [405, 407],
  [405, 409],
  [405, 411],
  [405, 419],
  [407, 409],
  [407, 411],
  [407, 413],
  [407, 415],
  [407, 419],
  [409, 411],
  [409, 413],
  [409, 415],
  [409, 419],
  [411, 415],
  [411, 419],
  [413, 419]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [415, 419],
  [421, 425],
  [421, 435],
  [421, 439],
  [421, 441],
  [425, 429],
  [425, 431],
  [425, 433],
  [425, 435],
  [425, 437],
  [425, 441],
  [425, 443],
  [425, 445],
  [425, 447],
  [429, 435],
  [429, 439],
  [429, 441],
  [431, 435],
  [431, 439],
  [431, 441]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [433, 435],
  [433, 439],
  [433, 441],
  [435, 437],
  [435, 441],
  [435, 443],
  [435, 445],
  [435, 447],
  [437, 439],
  [437, 441],
  [439, 441],
  [439, 443],
  [439, 445],
  [439, 447],
  [441, 445],
  [441, 447],
  [6, 10, 14, 18, 20, 28],
  [372, 382, 386, 396, 398, 404, 406, 408, 410, 414, 418],
  [2, 8, 16, 24, 26, 28, 366, 374, 378, 380, 382],
  [366, 372, 374, 378, 380, 386, 398, 406, 412, 414, 418]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [2, 8, 16, 22, 24, 26, 28, 366, 374, 378, 380],
  [2, 8, 16, 18, 22, 24, 26, 28, 366, 374, 380],
  [2, 6, 8, 14, 16, 18, 20, 22, 24, 26, 28],
  [158, 166, 168, 172, 174, 182, 186, 190, 194, 200, 208],
  [152, 158, 164, 168, 172, 176],
  [274, 286, 290, 292, 294, 298, 362, 372, 374, 378, 386],
  [274, 286, 290, 294, 298, 362, 372, 374, 378, 382, 386],
  [274, 290, 294, 298, 362, 372, 374, 376, 378, 382, 386],
  [2, 16, 18, 26, 28, 270, 280, 284, 290, 292, 294],
  [6, 10, 16, 20, 28],
  [152, 158, 164, 168, 172, 186, 190, 196, 200, 204, 208],
  [300, 302, 312, 314, 316, 322, 324, 326],
  [152, 158, 166, 172, 176],
  [152, 158, 164, 168, 174, 176],
  [158, 164, 168, 172, 174, 182, 186, 190, 196, 200, 208],
  [182, 186, 188, 194, 196, 198, 200, 204, 208, 372, 382],
  [90, 92, 100, 102, 104, 108, 112, 114, 116],
  [2, 10, 14, 18, 20, 22, 26, 28, 270, 286, 294],
  [182, 188, 194, 196, 204, 208, 366, 372, 378, 380, 382],
  [2, 8, 14, 16, 24, 26, 366, 378, 380, 382, 388]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [420, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446],
  [2, 10, 14, 18, 20, 24, 26, 270, 286, 292, 298],
  [2, 10, 14, 18, 24, 26, 270, 286, 290, 292, 298],
  [90, 92, 100, 102, 106, 112, 114, 116],
  [170, 174, 182, 186, 188, 190, 194, 196, 198, 202, 208, 302, 304, 306, 314, 316, 318, 322, 326, 328],
  [6, 8, 10, 16, 24, 28, 274, 280, 282, 286, 294, 298, 304, 306, 312, 316, 324, 328],
  [156, 168, 170, 174, 176, 302, 304, 314, 316, 322, 328, 398, 400, 404, 406, 412, 418],
  [158, 164, 168, 172, 174, 176, 396, 400, 406, 410, 418],
  [152, 164, 168, 170, 174, 176, 274, 280, 286, 292, 298, 304, 306, 316, 322, 328],
  [156, 158, 166, 172, 174, 176, 178, 270, 282, 286, 292, 294, 296, 298, 400, 404, 408, 410],
  [300, 302, 312, 316, 318, 322, 324, 326],
  [2, 8, 10, 14, 18, 20, 24, 26, 92, 94, 100, 102, 104, 108, 114, 116],
  [2, 8, 10, 16, 18, 24, 26, 302, 304, 312, 316, 318, 324, 326],
  [2, 8, 10, 16, 18, 22, 26, 302, 304, 312, 316, 318, 322, 326],
  [270, 280, 282, 284, 290, 292, 294, 296, 406, 408, 418],
  [156, 166, 170, 172, 178, 182, 188, 190, 194, 198, 204, 302, 304, 314, 318, 324, 326],
  [182, 196, 198, 208, 270, 280, 282, 284, 290, 292, 294],
  [2, 8, 14, 16, 18, 24, 26, 366, 380, 382, 388],
  [300, 312, 316, 322, 324, 326, 328, 396, 404, 408, 410, 424, 434, 438, 440],
  [94, 106, 108, 112, 114, 118, 362, 366, 372, 374, 386, 420, 430, 432, 434, 446]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [2, 10, 14, 18, 20, 22, 26, 270, 286, 294, 298],
  [366, 372, 374, 380, 386, 388, 398, 406, 408, 412, 414],
  [366, 372, 376, 380, 386, 398, 404, 408, 412, 414, 418],
  [300, 312, 318, 322, 324, 326, 396, 404, 406, 410, 418],
  [270, 280, 282, 286, 290, 292, 294, 296, 404, 408, 418],
  [2, 8, 10, 14, 18, 20, 22, 26, 92, 94, 100, 102, 104, 108, 112, 116],
  [270, 272, 280, 282, 286, 290, 292, 294, 296, 420, 428, 430, 432, 436, 440, 442, 444, 446],
  [156, 164, 170, 172, 176, 178, 302, 304, 316, 318, 324, 398, 400, 406, 408, 414],
  [300, 302, 312, 314, 318, 322, 324, 326],
  [372, 380, 382, 386, 388, 396, 398, 404, 406, 408, 414, 424, 428, 434, 436, 438, 444],
  [2, 8, 10, 16, 24, 302, 304, 312, 316, 324, 398, 400, 402, 406, 414],
  [175],
  [190, 194, 198, 204, 302, 304, 314, 318, 324, 326, 158, 152, 164, 168, 196, 200, 208],
  [26, 24, 16, 2, 8, 366, 378, 380, 382, 388, 374],
  [27],
  [23],
  [383, 8, 28, 24, 2, 16],
  [191, 372, 382],
  [290, 292, 208, 196, 182, 198, 294, 372, 298, 362, 374, 376, 378, 382, 386],
  [299, 16, 28, 2, 18]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [270, 294, 16, 2, 18, 290, 292, 28, 14, 10, 24],
  [363, 16, 2, 24, 28, 8, 18],
  [387, 16, 2, 24, 28, 8, 18],
  [367, 274, 298, 294, 290],
  [294, 292, 374, 16, 2, 24, 28, 8, 18, 290, 14, 10],
  [292, 290, 10, 24, 2, 18, 14, 374, 16, 28, 8],
  [290, 374, 16, 2, 24, 28, 8, 18, 10, 14],
  [317],
  [302, 326, 318, 324, 312, 8, 16, 2, 24, 18, 10],
  [303, 312, 24, 8, 16, 28, 291, 6, 10, 324],
  [326, 314, 302, 312, 324, 8, 16, 2, 24, 18, 10],
  [327, 304, 24, 8, 16, 28, 291, 6, 312, 324, 10],
  [326, 302, 312, 324, 8, 16, 2, 24, 18, 10],
  [312, 324, 8, 16, 28, 291, 6, 24, 10, 2, 18],
  [169, 172, 324, 302, 194, 190, 188, 182, 198, 204, 304, 314, 318, 326],
  [172, 152, 324, 302, 194, 188, 182, 198, 204, 304, 314, 318, 326, 158, 190, 196, 200, 208],
  [159, 328, 322, 274, 280, 286, 292, 298, 304, 306],
  [168, 172, 158, 186, 194, 190, 182, 200, 208, 196],
  [172, 186, 152, 158, 194, 190, 182, 200, 208, 196],
  [189, 152, 324, 302, 158, 304, 314, 318, 326]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [173, 328, 274, 280, 286, 292, 298, 304, 306, 322],
  [200, 208, 302, 158, 304, 314, 318, 326, 194, 190, 196, 324, 152, 182, 172],
  [208, 196, 170, 182, 194, 190, 302, 304, 306, 314, 318, 322, 326, 328, 158, 324, 152, 172],
  [209, 194, 324, 302, 172, 188, 166, 156, 182, 190, 170, 178, 304, 314, 318, 326],
  [194, 182, 158, 172, 166, 168, 190, 170, 302, 304, 306, 314, 318, 322, 326, 328, 324, 152, 156, 178],
  [182, 164, 158, 172, 168, 190, 302, 304, 306, 314, 318, 322, 326, 328, 324, 152],
  [164, 168, 158, 172, 152, 190, 302, 304, 306, 314, 318, 322, 326, 328, 324],
  [165],
  [169],
  [183, 158, 172, 152],
  [14, 290, 8, 24, 2, 18, 292, 10, 16, 28],
  [375, 204, 182, 196, 208, 194, 188],
  [380, 382, 182, 204, 208, 366, 188, 194, 196, 14, 16, 8, 24, 2, 18],
  [294, 362, 208, 198, 196, 290, 292, 374, 182, 372, 376, 378, 382, 386],
  [295, 290, 10, 24, 2, 18, 292, 14],
  [270, 298, 208, 198, 196, 290, 292, 10, 24, 2, 18, 182, 14],
  [382, 366, 198, 196, 290, 292, 182, 294, 204, 208, 188, 194, 14, 16, 8, 24, 2, 18],
  [298, 290, 292, 198, 196, 182, 204, 208, 188, 194, 14, 16, 8, 24, 2, 18, 10],
  [290, 2, 208, 198, 196, 292, 204, 188, 194, 14, 16, 8, 24, 182, 18, 10],
  [10, 2, 324, 291, 24, 312, 18, 14, 292]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [3],
  [195, 172, 158],
  [373, 28, 16, 24, 8, 18],
  [407, 410, 172, 156, 178, 270, 282, 286, 292, 294, 296, 298, 166, 176, 400, 158],
  [405, 158, 172, 176],
  [400, 410, 172, 176, 158, 406, 156, 178, 270, 282, 286, 292, 294, 296, 298, 166],
  [410, 406, 372, 386, 382, 172, 176, 158, 156, 178, 270, 282, 286, 292, 294, 296, 298, 166],
  [406, 302, 172, 156, 178, 170, 304, 318, 324, 176, 372, 386, 382, 158, 270, 282, 286, 292, 294, 296, 298, 166],
  [407, 156, 172, 178, 270, 282, 286, 292, 294, 296, 298, 166, 176, 158],
  [324, 156, 172, 178, 170, 176, 372, 386, 382, 158, 292, 166, 10, 291, 24, 18, 14],
  [325, 404, 156, 170, 398, 412, 176, 406, 400, 418],
  [312, 8, 16, 10, 18, 28, 291, 6, 24],
  [18, 24, 10, 291, 292, 14, 16],
  [19],
  [21, 292],
  [28, 16, 292, 10],
  [287, 408, 418, 406],
  [16, 292, 378, 380, 382, 388, 374, 366, 10],
  [17],
  [10, 20, 28]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [20, 28],
  [28],
  [293],
  [389, 286, 298],
  [286, 366, 298, 382],
  [381, 274, 298],
  [366, 382, 298],
  [275],
  [408, 418, 383, 287],
  [418, 380, 366, 383, 287],
  [298],
  [419, 380, 386, 366, 388, 372, 374],
  [406, 380, 378, 386, 366, 372, 374, 418],
  [383],
  [407],
  [302, 304, 170, 156, 176, 418],
  [303, 418],
  [312, 324, 302, 400, 398, 402, 414],
  [158, 172, 418, 190, 324],
  [159, 304, 418]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [324, 190, 418],
  [325],
  [191],
  [152, 158, 302],
  [158, 302],
  [302],
  [373],
  [91],
  [441, 434, 94, 118, 112, 366, 114, 374, 386, 106, 362, 108],
  [434, 438, 94, 118, 112, 366, 114, 374, 386, 106, 362, 108],
  [435, 366, 380],
  [366, 380, 94, 118, 112, 114, 106, 108],
  [439],
  [425],
  [440],
  [367],
  [113],
  [119],
  [106, 94, 114, 108],
  [94, 108, 114]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [108, 114],
  [114],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 260 then (if i < 120 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 80 then rowsAtPart3[i-60]?.getD [] else (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []))) else (if i < 180 then (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])) else (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD [])))) else (if i < 380 then (if i < 320 then (if i < 280 then rowsAtPart13[i-260]?.getD [] else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD [])) else (if i < 340 then rowsAtPart16[i-320]?.getD [] else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []))) else (if i < 440 then (if i < 400 then rowsAtPart19[i-380]?.getD [] else (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD [])) else (if i < 480 then (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []) else (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 1, 3),
  (1, 0, 1, 5),
  (1, 0, 1, 7),
  (1, 0, 1, 9),
  (1, 0, 1, 10),
  (1, 0, 1, 14),
  (1, 0, 3, 4),
  (1, 0, 3, 5),
  (1, 0, 3, 7),
  (1, 0, 3, 8),
  (1, 0, 3, 9),
  (1, 0, 3, 10),
  (1, 0, 3, 11),
  (1, 0, 3, 12),
  (1, 0, 3, 13),
  (1, 0, 4, 5),
  (1, 0, 4, 10),
  (1, 0, 4, 14),
  (1, 0, 5, 7),
  (1, 0, 5, 8)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 5, 9),
  (1, 0, 5, 10),
  (1, 0, 5, 11),
  (1, 0, 5, 12),
  (1, 0, 5, 13),
  (1, 0, 5, 14),
  (1, 0, 7, 8),
  (1, 0, 7, 10),
  (1, 0, 7, 11),
  (1, 0, 7, 13),
  (1, 0, 7, 14),
  (1, 0, 8, 9),
  (1, 0, 8, 10),
  (1, 0, 8, 14),
  (1, 0, 9, 10),
  (1, 0, 9, 11),
  (1, 0, 9, 13),
  (1, 0, 9, 14),
  (1, 0, 10, 11),
  (1, 0, 10, 12)
]

def keysAtPart2 : Array (Key) := #[
  (1, 0, 10, 13),
  (1, 0, 10, 14),
  (1, 0, 11, 14),
  (1, 0, 12, 14),
  (1, 0, 13, 14),
  (1, 3, 0, 1),
  (1, 3, 0, 2),
  (1, 3, 0, 5),
  (1, 3, 0, 6),
  (1, 3, 0, 7),
  (1, 3, 0, 9),
  (1, 3, 0, 11),
  (1, 3, 0, 13),
  (1, 3, 1, 2),
  (1, 3, 1, 8),
  (1, 3, 1, 9),
  (1, 3, 1, 11),
  (1, 3, 1, 12),
  (1, 3, 1, 14),
  (1, 3, 2, 5)
]

def keysAtPart3 : Array (Key) := #[
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 11),
  (1, 3, 2, 12),
  (1, 3, 2, 13),
  (1, 3, 5, 8),
  (1, 3, 5, 9),
  (1, 3, 5, 11),
  (1, 3, 5, 12),
  (1, 3, 5, 14),
  (1, 3, 6, 8),
  (1, 3, 6, 9),
  (1, 3, 6, 11),
  (1, 3, 6, 12),
  (1, 3, 6, 14),
  (1, 3, 7, 8),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 7, 14),
  (1, 3, 8, 9)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 8, 13),
  (1, 3, 9, 11),
  (1, 3, 9, 12),
  (1, 3, 9, 13),
  (1, 3, 9, 14),
  (1, 3, 11, 12),
  (1, 3, 11, 13),
  (1, 3, 12, 13),
  (1, 3, 12, 14),
  (1, 3, 13, 14),
  (1, 5, 1, 3),
  (1, 5, 1, 4),
  (1, 5, 1, 7),
  (1, 5, 1, 8),
  (1, 5, 1, 9),
  (1, 5, 1, 10),
  (1, 5, 1, 11),
  (1, 5, 1, 12),
  (1, 5, 1, 13),
  (1, 5, 1, 14)
]

def keysAtPart5 : Array (Key) := #[
  (1, 5, 3, 4),
  (1, 5, 3, 13),
  (1, 5, 4, 7),
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 4, 11),
  (1, 5, 4, 12),
  (1, 5, 4, 13),
  (1, 5, 4, 14),
  (1, 5, 7, 8),
  (1, 5, 7, 11),
  (1, 5, 7, 12),
  (1, 5, 7, 13),
  (1, 5, 8, 9),
  (1, 5, 8, 13),
  (1, 5, 9, 11),
  (1, 5, 9, 12),
  (1, 5, 9, 13),
  (1, 5, 10, 13),
  (1, 5, 11, 12)
]

def keysAtPart6 : Array (Key) := #[
  (1, 5, 11, 13),
  (1, 5, 12, 13),
  (1, 5, 13, 14),
  (1, 6, 1, 3),
  (1, 6, 1, 4),
  (1, 6, 1, 5),
  (1, 6, 1, 7),
  (1, 6, 1, 8),
  (1, 6, 1, 10),
  (1, 6, 1, 12),
  (1, 6, 1, 14),
  (1, 6, 3, 4),
  (1, 6, 3, 5),
  (1, 6, 3, 7),
  (1, 6, 3, 8),
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 3, 12),
  (1, 6, 4, 5),
  (1, 6, 4, 7)
]

def keysAtPart7 : Array (Key) := #[
  (1, 6, 4, 8),
  (1, 6, 4, 9),
  (1, 6, 4, 10),
  (1, 6, 4, 12),
  (1, 6, 4, 14),
  (1, 6, 5, 7),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 12),
  (1, 6, 5, 14),
  (1, 6, 7, 8),
  (1, 6, 7, 10),
  (1, 6, 7, 14),
  (1, 6, 8, 10),
  (1, 6, 9, 10),
  (1, 6, 9, 14),
  (1, 6, 10, 11),
  (1, 6, 12, 14),
  (1, 9, 0, 2)
]

def keysAtPart8 : Array (Key) := #[
  (1, 9, 0, 8),
  (1, 9, 0, 10),
  (1, 9, 0, 11),
  (1, 9, 0, 12),
  (1, 9, 0, 14),
  (1, 9, 1, 14),
  (1, 9, 2, 5),
  (1, 9, 2, 6),
  (1, 9, 2, 7),
  (1, 9, 2, 8),
  (1, 9, 2, 10),
  (1, 9, 2, 11),
  (1, 9, 2, 14),
  (1, 9, 5, 8),
  (1, 9, 5, 10),
  (1, 9, 5, 14),
  (1, 9, 6, 8),
  (1, 9, 6, 10),
  (1, 9, 6, 14),
  (1, 9, 7, 8)
]

def keysAtPart9 : Array (Key) := #[
  (1, 9, 7, 14),
  (1, 9, 8, 10),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 8, 14),
  (1, 9, 10, 11),
  (1, 9, 10, 12),
  (1, 9, 10, 13),
  (1, 9, 10, 14),
  (1, 9, 11, 12),
  (1, 9, 11, 14),
  (1, 9, 12, 14),
  (1, 9, 13, 14),
  (1, 10, 0, 1),
  (1, 10, 0, 2),
  (1, 10, 0, 8),
  (1, 10, 0, 9),
  (1, 10, 1, 2),
  (1, 10, 1, 3)
]

def keysAtPart10 : Array (Key) := #[
  (1, 10, 1, 6),
  (1, 10, 1, 8),
  (1, 10, 1, 9),
  (1, 10, 1, 11),
  (1, 10, 1, 12),
  (1, 10, 1, 13),
  (1, 10, 1, 14),
  (1, 10, 2, 6),
  (1, 10, 2, 11),
  (1, 10, 2, 12),
  (1, 10, 2, 13),
  (1, 10, 3, 6),
  (1, 10, 3, 13),
  (1, 10, 6, 7),
  (1, 10, 6, 8),
  (1, 10, 6, 9),
  (1, 10, 6, 11),
  (1, 10, 6, 12),
  (1, 10, 6, 13),
  (1, 10, 6, 14)
]

def keysAtPart11 : Array (Key) := #[
  (1, 10, 7, 8),
  (1, 10, 7, 9),
  (1, 10, 7, 12),
  (1, 10, 8, 9),
  (1, 10, 8, 11),
  (1, 10, 8, 12),
  (1, 10, 8, 13),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 11, 12),
  (1, 10, 12, 13),
  (1, 10, 12, 14),
  (1, 10, 13, 14),
  (1, 12, 1, 3),
  (1, 12, 1, 7),
  (1, 12, 1, 10),
  (1, 12, 1, 11),
  (1, 12, 1, 14),
  (1, 12, 3, 6),
  (1, 12, 3, 7)
]

def keysAtPart12 : Array (Key) := #[
  (1, 12, 3, 8),
  (1, 12, 3, 9),
  (1, 12, 3, 10),
  (1, 12, 3, 11),
  (1, 12, 3, 13),
  (1, 12, 3, 14),
  (1, 12, 6, 7),
  (1, 12, 6, 9),
  (1, 12, 6, 10),
  (1, 12, 6, 11),
  (1, 12, 6, 14),
  (1, 12, 7, 9),
  (1, 12, 7, 10),
  (1, 12, 7, 11),
  (1, 12, 7, 13),
  (1, 12, 7, 14),
  (1, 12, 8, 10),
  (1, 12, 8, 11),
  (1, 12, 8, 14),
  (1, 12, 9, 10)
]

def keysAtPart13 : Array (Key) := #[
  (1, 12, 9, 11),
  (1, 12, 9, 14),
  (1, 12, 10, 11),
  (1, 12, 10, 13),
  (1, 12, 11, 13),
  (1, 12, 11, 14),
  (1, 12, 13, 14),
  (1, 13, 3, 5),
  (1, 13, 3, 7),
  (1, 13, 3, 9),
  (1, 13, 3, 14),
  (1, 13, 4, 5),
  (1, 13, 4, 8),
  (1, 13, 4, 9),
  (1, 13, 4, 10),
  (1, 13, 4, 14),
  (1, 13, 5, 7),
  (1, 13, 5, 8),
  (1, 13, 5, 9),
  (1, 13, 5, 10)
]

def keysAtPart14 : Array (Key) := #[
  (1, 13, 5, 12),
  (1, 13, 5, 14),
  (1, 13, 6, 9),
  (1, 13, 6, 14),
  (1, 13, 7, 8),
  (1, 13, 7, 9),
  (1, 13, 7, 10),
  (1, 13, 7, 14),
  (1, 13, 8, 9),
  (1, 13, 8, 10),
  (1, 13, 8, 11),
  (1, 13, 8, 12),
  (1, 13, 8, 14),
  (1, 13, 9, 10),
  (1, 13, 9, 11),
  (1, 13, 9, 12),
  (1, 13, 9, 14),
  (1, 13, 10, 12),
  (1, 13, 10, 14),
  (1, 13, 11, 14)
]

def keysAtPart15 : Array (Key) := #[
  (1, 13, 12, 14),
  (1, 14, 0, 2),
  (1, 14, 0, 7),
  (1, 14, 0, 9),
  (1, 14, 0, 10),
  (1, 14, 2, 4),
  (1, 14, 2, 5),
  (1, 14, 2, 6),
  (1, 14, 2, 7),
  (1, 14, 2, 8),
  (1, 14, 2, 10),
  (1, 14, 2, 11),
  (1, 14, 2, 12),
  (1, 14, 2, 13),
  (1, 14, 4, 7),
  (1, 14, 4, 9),
  (1, 14, 4, 10),
  (1, 14, 5, 7),
  (1, 14, 5, 9),
  (1, 14, 5, 10)
]

def keysAtPart16 : Array (Key) := #[
  (1, 14, 6, 7),
  (1, 14, 6, 9),
  (1, 14, 6, 10),
  (1, 14, 7, 8),
  (1, 14, 7, 10),
  (1, 14, 7, 11),
  (1, 14, 7, 12),
  (1, 14, 7, 13),
  (1, 14, 8, 9),
  (1, 14, 8, 10),
  (1, 14, 9, 10),
  (1, 14, 9, 11),
  (1, 14, 9, 12),
  (1, 14, 9, 13),
  (1, 14, 10, 12),
  (1, 14, 10, 13),
  (2, 14611, 0, 0),
  (2, 10337, 0, 0),
  (2, 3753, 0, 0),
  (2, 9961, 0, 0)
]

def keysAtPart17 : Array (Key) := #[
  (2, 1705, 0, 0),
  (2, 1193, 0, 0),
  (2, 33, 0, 0),
  (2, 6993, 0, 0),
  (2, 10963, 0, 0),
  (2, 8931, 0, 0),
  (2, 10979, 0, 0),
  (2, 11235, 0, 0),
  (2, 7353, 0, 0),
  (2, 14995, 0, 0),
  (2, 2771, 0, 0),
  (2, 14835, 0, 0),
  (2, 10579, 0, 0),
  (2, 13011, 0, 0),
  (2, 6865, 0, 0),
  (2, 2145, 0, 0),
  (2, 16115, 0, 0),
  (2, 4377, 0, 0),
  (2, 3689, 0, 0),
  (2, 20009, 0, 0)
]

def keysAtPart18 : Array (Key) := #[
  (2, 16379, 0, 0),
  (2, 18713, 0, 0),
  (2, 19737, 0, 0),
  (2, 15731, 0, 0),
  (2, 5185, 0, 0),
  (2, 11907, 0, 0),
  (2, 13897, 0, 0),
  (2, 15057, 0, 0),
  (2, 14019, 0, 0),
  (2, 31065, 0, 0),
  (2, 15219, 0, 0),
  (2, 18697, 0, 0),
  (2, 19593, 0, 0),
  (2, 21641, 0, 0),
  (2, 15609, 0, 0),
  (2, 19785, 0, 0),
  (2, 7417, 0, 0),
  (2, 19497, 0, 0),
  (2, 31089, 0, 0),
  (2, 8427, 0, 0)
]

def keysAtPart19 : Array (Key) := #[
  (2, 20761, 0, 0),
  (2, 25833, 0, 0),
  (2, 9577, 0, 0),
  (2, 14961, 0, 0),
  (2, 15737, 0, 0),
  (2, 20745, 0, 0),
  (2, 15739, 0, 0),
  (2, 27849, 0, 0),
  (2, 15091, 0, 0),
  (2, 27745, 0, 0),
  (2, 28297, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 140 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))))) else (if i < 300 then (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))) else (if i < 340 then (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0)) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(97, 153), (106, 159), (111, 165), (116, 169), (119, 173), (121, 177), (344, 0)],
  [(391, 175), (353, 176), (101, 157), (114, 167), (118, 171), (120, 173), (122, 179), (350, 186), (123, 183), (131, 189), (375, 0)],
  [(359, 14), (338, 28), (30, 0)],
  [(14, 7), (24, 11), (29, 15), (36, 19), (40, 21), (44, 29), (336, 0)],
  [(12, 7), (22, 11), (28, 15), (35, 19), (38, 21), (42, 29), (336, 0)],
  [(394, 27), (395, 23), (243, 367), (253, 375), (260, 379), (262, 381), (340, 0)],
  [(125, 183), (132, 187), (138, 189), (145, 195), (146, 197), (147, 199), (148, 201), (149, 205), (150, 209), (355, 0)],
  [(347, 274), (159, 271), (166, 281), (167, 283), (168, 285), (376, 0)],
  [(394, 27), (164, 271), (175, 281), (180, 285), (189, 291), (191, 293), (192, 295), (348, 0)],
  [(394, 27), (399, 299), (362, 286), (173, 281), (179, 285), (348, 0)],
  [(394, 27), (395, 23), (233, 367), (234, 375), (235, 381), (341, 0)],
  [(394, 27), (395, 23), (244, 367), (254, 375), (263, 381), (341, 0)],
  [(233, 363), (238, 373), (239, 375), (240, 377), (241, 379), (243, 383), (244, 387), (347, 0)],
  [(394, 27), (395, 23), (399, 299), (401, 363), (402, 387), (400, 270), (159, 275), (160, 287), (403, 367), (341, 380), (248, 373), (259, 379), (345, 0)],
  [(394, 27), (399, 299), (404, 294), (163, 271), (183, 287), (362, 0)],
  [(394, 27), (395, 23), (396, 383), (399, 299), (401, 363), (402, 387), (405, 292), (171, 275), (182, 287), (190, 295), (403, 367), (341, 380), (248, 373), (259, 379), (346, 0)],
  [(196, 301), (201, 303), (214, 313), (220, 315), (223, 319), (224, 323), (225, 325), (226, 327), (388, 0)],
  [(394, 27), (407, 317), (372, 304), (195, 301), (208, 323), (370, 0)],
  [(407, 317), (198, 305), (199, 307), (206, 329), (170, 275), (174, 281), (177, 283), (181, 287), (187, 295), (189, 299), (365, 0)],
  [(407, 317), (408, 318), (197, 301), (227, 323), (351, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(407, 317), (212, 307), (232, 329), (170, 275), (174, 281), (177, 283), (181, 287), (187, 295), (189, 299), (365, 0)],
  [(408, 318), (410, 314), (221, 0)],
  [(409, 303), (412, 326), (210, 305), (411, 0)],
  [(94, 153), (103, 159), (113, 167), (117, 177), (352, 0)],
  [(414, 169), (392, 164), (109, 167), (112, 177), (352, 0)],
  [(391, 175), (407, 317), (91, 153), (102, 165), (103, 169), (104, 171), (107, 177), (368, 0)],
  [(391, 175), (343, 166), (354, 164), (109, 0)],
  [(417, 168), (113, 167), (117, 177), (352, 0)],
  [(124, 183), (131, 187), (138, 191), (139, 195), (140, 197), (141, 199), (142, 201), (143, 205), (144, 209), (418, 172), (110, 165), (115, 169), (392, 0)],
  [(391, 175), (96, 153), (105, 159), (110, 165), (115, 169), (120, 177), (353, 0)],
  [(419, 189), (418, 186), (135, 199), (137, 205), (415, 0)],
  [(391, 175), (407, 317), (419, 189), (421, 200), (136, 187), (155, 199), (157, 203), (364, 0)],
  [(156, 199), (158, 205), (375, 0)],
  [(391, 175), (419, 189), (423, 209), (422, 196), (134, 187), (154, 201), (343, 0)],
  [(391, 175), (344, 176), (101, 157), (114, 167), (118, 171), (122, 179), (424, 194), (133, 187), (151, 197), (152, 201), (153, 209), (354, 0)],
  [(425, 182), (123, 187), (127, 197), (128, 201), (129, 205), (130, 209), (350, 0)],
  [(92, 153), (102, 159), (109, 167), (110, 173), (112, 177), (352, 0)],
  [(94, 153), (103, 159), (113, 167), (115, 173), (117, 177), (352, 0)],
  [(427, 165), (428, 169), (123, 187), (125, 191), (127, 197), (128, 201), (129, 205), (130, 209), (350, 0)],
  [(394, 27), (396, 383), (405, 374), (239, 367), (251, 379), (252, 381), (255, 389), (359, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(239, 367), (246, 373), (251, 379), (252, 381), (253, 383), (358, 0)],
  [(394, 27), (377, 388), (250, 373), (261, 379), (358, 0)],
  [(398, 298), (164, 271), (175, 281), (178, 283), (180, 285), (376, 0)],
  [(394, 27), (163, 271), (183, 287), (192, 299), (362, 0)],
  [(394, 27), (434, 295), (362, 286), (173, 281), (176, 283), (179, 285), (376, 0)],
  [(431, 375), (432, 380), (235, 363), (248, 373), (256, 377), (259, 379), (263, 387), (433, 0)],
  [(431, 375), (434, 295), (435, 270), (159, 275), (160, 287), (403, 367), (436, 382), (236, 363), (249, 373), (260, 379), (264, 387), (345, 0)],
  [(434, 295), (437, 298), (164, 271), (175, 281), (178, 283), (180, 285), (376, 0)],
  [(394, 27), (161, 271), (181, 287), (189, 299), (361, 20), (11, 7), (16, 9), (32, 17), (41, 29), (413, 0)],
  [(0, 7), (1, 11), (2, 15), (3, 19), (4, 21), (5, 29), (336, 0)],
  [(391, 175), (427, 165), (428, 169), (126, 183), (133, 187), (145, 191), (151, 197), (152, 201), (153, 209), (354, 0)],
  [(394, 27), (395, 23), (440, 3), (238, 367), (246, 375), (248, 381), (341, 0)],
  [(391, 175), (284, 405), (288, 409), (369, 0)],
  [(391, 175), (427, 165), (428, 169), (268, 397), (276, 401), (284, 407), (286, 411), (287, 419), (367, 0)],
  [(391, 175), (427, 165), (428, 169), (444, 405), (369, 408), (269, 397), (296, 419), (367, 0)],
  [(444, 405), (445, 400), (267, 397), (271, 399), (278, 409), (280, 415), (281, 419), (337, 0)],
  [(407, 317), (427, 165), (446, 410), (274, 399), (279, 401), (293, 409), (297, 415), (387, 0)],
  [(277, 401), (289, 411), (443, 0)],
  [(440, 3), (161, 271), (177, 283), (181, 287), (187, 295), (188, 297), (189, 299), (439, 312), (448, 407), (200, 303), (207, 305), (215, 319), (447, 0)],
  [(391, 175), (407, 317), (428, 169), (204, 303), (209, 305), (222, 315), (229, 323), (231, 329), (366, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(394, 27), (395, 23), (407, 317), (440, 3), (413, 324), (204, 303), (209, 305), (228, 319), (229, 323), (230, 327), (373, 0)],
  [(394, 27), (427, 165), (428, 169), (440, 3), (161, 271), (170, 275), (174, 281), (181, 287), (189, 299), (361, 20), (11, 7), (16, 9), (41, 29), (396, 383), (402, 387), (442, 373), (451, 312), (397, 191), (200, 303), (207, 305), (211, 307), (213, 315), (215, 319), (216, 323), (217, 325), (218, 327), (219, 329), (416, 159), (420, 173), (426, 152), (90, 157), (93, 167), (95, 171), (98, 177), (99, 179), (449, 0)],
  [(10, 7), (20, 11), (31, 17), (34, 21), (37, 29), (349, 0)],
  [(440, 3), (453, 19), (16, 9), (21, 11), (27, 15), (32, 17), (39, 25), (41, 29), (452, 291), (430, 0)],
  [(440, 3), (453, 19), (454, 21), (349, 6), (6, 9), (8, 15), (13, 25), (430, 290), (452, 0)],
  [(160, 271), (173, 281), (176, 283), (179, 285), (181, 291), (182, 293), (183, 295), (184, 297), (374, 0)],
  [(394, 27), (440, 3), (455, 28), (17, 9), (43, 25), (393, 0)],
  [(453, 19), (9, 7), (19, 11), (26, 15), (32, 21), (33, 29), (336, 0)],
  [(394, 27), (395, 23), (440, 3), (453, 19), (458, 17), (349, 6), (455, 292), (8, 15), (162, 271), (182, 287), (190, 295), (357, 0)],
  [(394, 27), (395, 23), (440, 3), (453, 19), (458, 17), (459, 10), (7, 7), (15, 9), (18, 15), (23, 25), (342, 0)],
  [(394, 27), (440, 3), (453, 19), (458, 17), (460, 20), (399, 299), (16, 9), (21, 11), (27, 15), (39, 25), (454, 292), (396, 383), (171, 275), (186, 291), (190, 295), (406, 374), (403, 367), (251, 379), (252, 381), (255, 389), (359, 0)],
  [(394, 27), (395, 23), (440, 3), (453, 19), (461, 28), (162, 271), (182, 287), (190, 295), (191, 299), (25, 11), (30, 15), (41, 21), (380, 0)],
  [(394, 27), (440, 3), (453, 19), (458, 17), (461, 28), (462, 293), (237, 363), (250, 373), (255, 375), (261, 379), (266, 387), (25, 11), (30, 15), (41, 21), (43, 25), (361, 270), (452, 291), (159, 275), (163, 295), (345, 0)],
  [(394, 27), (440, 3), (453, 19), (458, 17), (461, 28), (462, 293), (463, 389), (17, 9), (25, 11), (30, 15), (41, 21), (43, 25), (361, 270), (377, 380), (452, 291), (159, 275), (163, 295), (235, 363), (248, 373), (252, 375), (259, 379), (263, 387), (345, 0)],
  [(453, 19), (458, 17), (461, 28), (462, 293), (235, 363), (242, 367), (248, 373), (252, 375), (256, 377), (259, 379), (262, 383), (263, 387), (25, 11), (30, 15), (43, 25), (464, 286), (452, 291), (183, 295), (347, 0)],
  [(394, 27), (440, 3), (453, 19), (458, 17), (461, 28), (464, 286), (17, 9), (30, 15), (43, 25), (169, 275), (181, 291), (183, 295), (465, 381), (377, 388), (237, 363), (250, 373), (255, 375), (258, 377), (261, 379), (266, 387), (347, 0)],
  [(394, 27), (440, 3), (453, 19), (461, 28), (462, 293), (159, 271), (169, 287), (170, 291), (172, 299), (25, 11), (30, 15), (43, 25), (362, 0)],
  [(243, 367), (249, 373), (257, 377), (262, 381), (264, 387), (456, 406), (272, 399), (284, 405), (290, 413), (291, 415), (382, 0)],
  [(249, 373), (253, 375), (260, 379), (264, 387), (468, 408), (273, 399), (288, 407), (294, 413), (295, 415), (339, 0)],
  [(440, 3), (453, 19), (458, 17), (461, 28), (462, 293), (467, 275), (25, 11), (30, 15), (43, 25), (465, 381), (452, 291), (434, 295), (403, 367), (466, 382), (236, 363), (249, 373), (253, 375), (260, 379), (264, 387), (265, 389), (345, 286), (469, 418), (275, 399), (292, 407), (296, 409), (299, 413), (300, 415), (381, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(275, 399), (292, 407), (296, 409), (299, 413), (300, 415), (381, 0)],
  [(462, 293), (470, 298), (164, 271), (175, 281), (178, 283), (180, 285), (189, 291), (192, 295), (193, 297), (374, 408), (273, 399), (294, 413), (295, 415), (339, 0)],
  [(462, 293), (470, 298), (243, 367), (249, 373), (253, 375), (260, 379), (262, 381), (264, 387), (265, 389), (164, 271), (175, 281), (178, 283), (185, 287), (189, 291), (192, 295), (193, 297), (471, 419), (472, 406), (284, 405), (288, 409), (384, 0)],
  [(462, 293), (470, 298), (284, 405), (288, 409), (292, 419), (164, 271), (175, 281), (178, 283), (185, 287), (189, 291), (192, 295), (193, 297), (384, 0)],
  [(391, 175), (407, 317), (428, 169), (440, 3), (458, 17), (461, 28), (462, 293), (470, 298), (474, 407), (17, 9), (25, 11), (43, 25), (164, 271), (175, 281), (178, 283), (180, 285), (189, 291), (192, 295), (193, 297), (374, 408), (273, 399), (278, 401), (282, 403), (285, 405), (294, 413), (295, 415), (450, 325), (390, 312), (213, 315), (216, 323), (219, 329), (366, 0)],
  [(462, 293), (470, 298), (474, 407), (194, 301), (200, 313), (202, 319), (203, 323), (204, 325), (205, 327), (164, 271), (175, 281), (178, 283), (180, 285), (189, 291), (192, 295), (193, 297), (374, 408), (269, 397), (285, 405), (293, 411), (383, 0)],
  [(407, 317), (440, 3), (453, 19), (458, 17), (461, 28), (474, 407), (17, 9), (25, 11), (43, 25), (390, 304), (412, 326), (210, 0)],
  [(391, 175), (427, 165), (428, 169), (462, 293), (470, 298), (474, 407), (476, 303), (164, 271), (175, 281), (178, 283), (180, 285), (189, 291), (192, 295), (193, 297), (374, 408), (269, 397), (273, 399), (278, 401), (282, 403), (293, 411), (295, 415), (367, 176), (477, 312), (98, 153), (207, 305), (211, 307), (213, 315), (215, 319), (216, 323), (218, 327), (219, 329), (426, 0)],
  [(100, 157), (104, 171), (107, 177), (476, 303), (475, 0)],
  [(391, 175), (427, 165), (428, 169), (462, 293), (470, 298), (474, 407), (476, 303), (164, 271), (175, 281), (178, 283), (180, 285), (189, 291), (192, 295), (193, 297), (374, 408), (273, 399), (278, 401), (282, 403), (295, 415), (477, 312), (207, 305), (479, 159), (478, 172), (96, 153), (120, 177), (353, 0)],
  [(394, 27), (395, 23), (407, 317), (440, 3), (453, 19), (458, 17), (461, 28), (204, 303), (209, 305), (217, 313), (228, 319), (229, 323), (230, 327), (17, 9), (25, 11), (373, 0)],
  [(440, 3), (453, 19), (458, 17), (461, 28), (462, 293), (470, 298), (125, 183), (138, 189), (145, 195), (146, 197), (147, 199), (149, 205), (150, 209), (17, 9), (25, 11), (30, 15), (43, 25), (189, 291), (438, 0)],
  [(391, 175), (427, 165), (428, 169), (481, 325), (482, 191), (353, 176), (480, 418), (101, 157), (114, 167), (118, 171), (120, 173), (122, 179), (275, 399), (281, 401), (283, 403), (300, 415), (429, 183), (441, 195), (477, 312), (207, 305), (211, 307), (213, 315), (215, 319), (216, 323), (218, 327), (219, 329), (424, 0)],
  [(407, 317), (427, 165), (474, 407), (481, 325), (482, 191), (483, 152), (480, 418), (90, 157), (95, 171), (96, 173), (98, 177), (99, 179), (275, 399), (281, 401), (283, 403), (296, 409), (300, 415), (477, 312), (207, 305), (215, 319), (387, 0)],
  [(407, 317), (427, 165), (474, 407), (481, 325), (482, 191), (484, 158), (480, 418), (100, 157), (104, 171), (105, 173), (107, 177), (108, 179), (275, 399), (281, 401), (283, 403), (296, 409), (300, 415), (477, 312), (207, 305), (215, 319), (387, 0)],
  [(458, 17), (461, 28), (462, 293), (473, 383), (238, 367), (246, 375), (247, 379), (248, 381), (250, 389), (25, 11), (457, 0)],
  [(394, 27), (395, 23), (440, 3), (453, 19), (461, 28), (45, 93), (46, 95), (47, 101), (48, 103), (49, 105), (50, 109), (51, 113), (52, 117), (17, 9), (25, 11), (30, 15), (41, 21), (385, 0)],
  [(486, 373), (304, 421), (319, 431), (322, 433), (335, 447), (379, 0)],
  [(407, 317), (481, 325), (482, 191), (485, 302), (486, 373), (488, 441), (480, 418), (194, 301), (200, 313), (203, 323), (205, 327), (206, 329), (270, 397), (287, 405), (296, 409), (298, 411), (378, 424), (301, 421), (306, 431), (307, 433), (313, 447), (379, 0)],
  [(462, 293), (470, 298), (302, 421), (314, 429), (317, 431), (320, 433), (323, 437), (324, 441), (325, 443), (326, 445), (327, 447), (164, 271), (165, 273), (175, 281), (178, 283), (185, 287), (189, 291), (192, 295), (193, 297), (386, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(394, 27), (440, 3), (453, 19), (458, 17), (461, 28), (473, 383), (486, 373), (490, 435), (17, 9), (30, 15), (43, 25), (377, 388), (237, 363), (255, 375), (266, 387), (489, 438), (303, 421), (318, 431), (321, 433), (333, 447), (379, 0)],
  [(462, 293), (470, 298), (303, 421), (315, 429), (318, 431), (321, 433), (328, 437), (330, 441), (331, 443), (332, 445), (333, 447), (164, 271), (165, 273), (175, 281), (178, 283), (185, 287), (189, 291), (192, 295), (193, 297), (386, 0)],
  [(492, 439), (301, 421), (305, 429), (306, 431), (307, 433), (308, 435), (309, 437), (310, 441), (311, 443), (312, 445), (313, 447), (360, 0)],
  [(407, 317), (462, 293), (470, 298), (481, 325), (482, 191), (485, 302), (492, 439), (493, 425), (164, 271), (165, 273), (175, 281), (178, 283), (185, 287), (189, 291), (192, 295), (193, 297), (480, 418), (194, 301), (200, 313), (203, 323), (205, 327), (206, 329), (270, 397), (287, 405), (296, 409), (298, 411), (378, 434), (302, 421), (314, 429), (317, 431), (320, 433), (323, 437), (325, 443), (326, 445), (327, 447), (386, 0)],
  [(473, 383), (474, 407), (481, 325), (482, 191), (486, 373), (492, 439), (493, 425), (494, 440), (242, 381), (244, 387), (245, 389), (480, 418), (316, 429), (324, 435), (329, 437), (334, 445), (270, 397), (275, 399), (287, 405), (296, 409), (300, 415), (389, 0)],
  [(394, 27), (440, 3), (453, 19), (461, 28), (56, 93), (62, 95), (67, 101), (72, 103), (76, 105), (81, 109), (85, 115), (86, 117), (17, 9), (25, 11), (30, 15), (41, 21), (43, 25), (371, 0)],
  [(487, 91), (496, 113), (58, 93), (69, 101), (74, 103), (78, 105), (84, 109), (88, 115), (89, 117), (356, 0)],
  [(486, 373), (494, 440), (495, 367), (496, 113), (497, 119), (304, 421), (319, 431), (322, 433), (324, 435), (335, 447), (491, 380), (235, 363), (252, 375), (263, 387), (379, 0)],
  [(487, 91), (496, 113), (498, 106), (54, 93), (65, 101), (70, 103), (75, 105), (80, 117), (356, 0)],
  [(487, 91), (496, 113), (499, 94), (53, 93), (59, 101), (60, 103), (61, 105), (64, 117), (356, 0)],
  [(487, 91), (496, 113), (500, 108), (55, 93), (66, 101), (71, 103), (79, 107), (83, 117), (363, 0)],
  [(394, 27), (395, 23), (440, 3), (453, 19), (461, 28), (496, 113), (501, 114), (17, 9), (25, 11), (30, 15), (41, 21), (57, 93), (63, 95), (68, 101), (73, 103), (77, 105), (82, 109), (87, 117), (385, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 451 then (if i < 411 then hintsAtPart0[i-391]?.getD [] else (if i < 431 then hintsAtPart1[i-411]?.getD [] else hintsAtPart2[i-431]?.getD [])) else (if i < 471 then hintsAtPart3[i-451]?.getD [] else (if i < 491 then hintsAtPart4[i-471]?.getD [] else hintsAtPart5[i-491]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (391+i)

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
theorem allSeedsChunk384 : (List.range' 384 7).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 391) : testSeed i = true := by
  have partition : List.range 391 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 7) := by decide +kernel
  have all : (List.range 391).all testSeed = true := by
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
theorem allRupChunk108 : (List.range' 108 4).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 112) : testRup i = true := by
  have partition : List.range 112 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 4) := by decide +kernel
  have all : (List.range 112).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 391 502 allSeeds
  · intro j lo hi
    have check := allRup (j-391) (by omega)
    have e : 391+(j-391) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29937_aux

theorem PEqualNP.Outside.L_lib_29937 :
    let N : List (List ℕ) := [[2, 6], [7, 8], [1, 14], [4, 10], [11, 12], [0, 6], [2, 13], [3, 8, 9], [3, 4, 9], [3, 4], [4, 5], [0, 5, 12], [0, 5], [1, 2], [1, 3]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29937_aux.verified M hM
