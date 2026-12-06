import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29050_aux
def base : List (List ℕ) := [[7, 8, 9], [2, 10], [3, 11], [4, 5], [5, 12], [0, 6], [13, 14], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [5, 6], [0, 1, 14], [0, 1]]
def n : ℕ := 15
def s : ℕ := 6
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
  [61, 63],
  [61, 69],
  [61, 81],
  [61, 85],
  [61, 87],
  [63, 69],
  [63, 71],
  [63, 75],
  [63, 77],
  [63, 79],
  [63, 85],
  [63, 89],
  [69, 71],
  [69, 75],
  [69, 77],
  [69, 79],
  [69, 81],
  [69, 85],
  [69, 87],
  [69, 89]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [71, 81],
  [71, 85],
  [71, 87],
  [75, 81],
  [75, 85],
  [75, 87],
  [77, 81],
  [77, 85],
  [77, 87],
  [79, 81],
  [79, 85],
  [79, 87],
  [81, 85],
  [81, 87],
  [81, 89],
  [85, 87],
  [85, 89],
  [87, 89],
  [91, 93],
  [91, 95]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [91, 103],
  [91, 107],
  [91, 109],
  [91, 111],
  [91, 113],
  [91, 115],
  [91, 117],
  [91, 119],
  [93, 95],
  [93, 113],
  [95, 103],
  [95, 105],
  [95, 107],
  [95, 109],
  [95, 111],
  [95, 113],
  [95, 115],
  [95, 117],
  [95, 119],
  [103, 113]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [105, 107],
  [105, 113],
  [105, 119],
  [107, 109],
  [107, 113],
  [107, 115],
  [107, 117],
  [109, 113],
  [109, 119],
  [111, 113],
  [113, 115],
  [113, 117],
  [113, 119],
  [115, 119],
  [117, 119],
  [153, 159],
  [153, 169],
  [153, 175],
  [155, 159],
  [155, 165]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [155, 169],
  [155, 179],
  [157, 159],
  [157, 169],
  [157, 175],
  [159, 165],
  [159, 167],
  [159, 169],
  [159, 171],
  [159, 177],
  [159, 179],
  [165, 167],
  [165, 169],
  [165, 175],
  [165, 177],
  [165, 179],
  [167, 175],
  [167, 179],
  [169, 171],
  [169, 175]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [169, 177],
  [169, 179],
  [171, 175],
  [175, 177],
  [175, 179],
  [177, 179],
  [277, 279],
  [277, 283],
  [277, 291],
  [277, 295],
  [277, 297],
  [279, 281],
  [279, 283],
  [279, 285],
  [279, 287],
  [279, 291],
  [279, 293],
  [279, 297],
  [279, 299],
  [281, 283]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [281, 291],
  [281, 295],
  [283, 285],
  [283, 287],
  [283, 291],
  [283, 293],
  [283, 295],
  [283, 297],
  [283, 299],
  [285, 291],
  [285, 295],
  [285, 297],
  [287, 291],
  [287, 295],
  [287, 297],
  [291, 293],
  [291, 295],
  [291, 297],
  [291, 299],
  [293, 295]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [293, 297],
  [295, 297],
  [295, 299],
  [297, 299],
  [301, 303],
  [301, 311],
  [301, 313],
  [301, 317],
  [301, 319],
  [301, 327],
  [303, 323],
  [309, 319],
  [311, 315],
  [311, 317],
  [311, 319],
  [311, 323],
  [313, 323],
  [315, 319],
  [315, 323],
  [317, 319]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [317, 323],
  [319, 323],
  [319, 329],
  [323, 327],
  [323, 329],
  [361, 363],
  [361, 367],
  [361, 377],
  [361, 381],
  [361, 387],
  [363, 365],
  [363, 367],
  [363, 375],
  [363, 377],
  [363, 379],
  [363, 381],
  [363, 387],
  [363, 389],
  [365, 367],
  [365, 377]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [365, 381],
  [365, 387],
  [367, 375],
  [367, 377],
  [367, 379],
  [367, 381],
  [367, 387],
  [367, 389],
  [375, 377],
  [375, 381],
  [375, 387],
  [377, 379],
  [377, 381],
  [377, 387],
  [377, 389],
  [379, 381],
  [379, 387],
  [381, 387],
  [381, 389],
  [387, 389]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [362, 366, 376, 380, 386],
  [60, 70, 74, 76, 78, 88, 278, 282, 290, 294, 296],
  [62, 68, 80, 84, 86, 360, 364, 374, 376, 378, 388],
  [362, 366, 378, 380, 386, 388],
  [362, 366, 376, 378, 380, 388],
  [94, 112, 114, 152, 156, 164, 166, 168, 170, 176, 178],
  [90, 92, 94, 102, 104, 106, 108, 110, 114, 116, 118],
  [90, 94, 106, 112, 118],
  [90, 94, 104, 108, 112, 114, 116],
  [94, 106, 108, 112, 152, 156, 164, 170, 174, 176, 178],
  [62, 70, 74, 78, 80, 88, 154, 158, 166, 174, 176],
  [60, 70, 74, 78, 86, 278, 282, 286, 290, 294, 298],
  [60, 68, 70, 74, 76, 78, 84, 88, 282, 290, 296],
  [278, 284, 286, 292, 294, 298, 360, 366, 378, 380, 386],
  [68, 80, 84, 360, 362, 364, 374, 376, 378, 386, 388],
  [60, 68, 70, 74, 76, 78, 80, 88, 282, 294, 296],
  [90, 104, 108, 112, 114, 118, 276, 282, 286, 290, 296],
  [62, 70, 76, 78, 80, 88, 154, 158, 164, 174, 176],
  [112, 152, 154, 156, 164, 166, 168, 170, 174, 176, 178],
  [60, 70, 74, 78, 80, 88, 278, 282, 286, 294, 296]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [158, 164, 166, 168, 174, 176, 276, 280, 290, 292, 298],
  [164, 168, 176, 276, 278, 280, 286, 290, 292, 294, 298],
  [68, 84, 360, 362, 364, 374, 376, 378, 380, 386, 388],
  [90, 102, 108, 114, 116, 276, 284, 286, 290, 292, 298],
  [158, 168, 174, 178, 276, 280, 284, 286, 290, 292, 296],
  [300, 302, 310, 312, 314, 316, 318, 326, 328, 360, 362, 364, 366, 374, 376, 378, 386, 388],
  [300, 308, 310, 314, 316, 322, 328],
  [300, 310, 318, 322],
  [276, 280, 282, 286, 296, 302, 310, 312, 316, 326, 362, 364, 366, 376, 386],
  [92, 102, 110, 114, 116, 118, 300, 314, 316, 318, 322],
  [113],
  [119],
  [168, 170, 174, 176, 178, 276, 280, 284, 286, 290, 292, 296],
  [170, 174, 94, 106, 108, 176, 178, 276, 280, 284, 286, 290, 292, 296],
  [174, 176, 276, 280, 290, 292, 298, 94, 106, 108, 178, 284, 286, 296],
  [176, 178, 94, 114, 276, 280, 290, 292, 298, 106, 108, 284, 286, 296],
  [178, 276, 280, 284, 286, 290, 292, 296, 94, 114, 298, 106, 108],
  [284, 286, 292, 298, 290, 296, 94, 114, 106, 108, 294, 360, 366, 378, 380, 386],
  [179, 278, 276, 280, 286, 290, 292, 294, 298],
  [71, 86, 84, 80, 360, 364, 374, 376, 378, 388]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [85, 282, 294, 296],
  [75, 80, 84, 360, 364, 374, 376, 378, 388],
  [61, 68, 84, 80, 360, 364, 374, 376, 378, 388],
  [71, 80, 84, 360, 364, 374, 376, 378, 388],
  [81, 360, 362, 364, 374, 376, 378, 380, 386, 388],
  [63, 360, 362, 364, 374, 376, 378, 380, 386, 388],
  [297, 60, 70, 74, 78, 86],
  [301, 316, 296, 282, 280, 286, 362, 276, 366, 376, 386],
  [310, 300, 316, 318, 360, 362, 366, 376, 378, 386, 388],
  [316, 318, 102, 116, 92, 110, 114, 360, 362, 366, 376, 378, 386, 388, 296, 282, 280, 286, 276],
  [318, 282, 116, 92, 110, 114, 360, 362, 366, 376, 378, 386, 388, 296, 102, 280, 286, 276],
  [319],
  [179, 76, 70, 80, 88, 78, 62],
  [291, 78, 70, 60, 74, 80, 282, 286, 88, 296],
  [158, 174, 70, 76, 88, 78, 164, 80, 62, 290, 276, 280, 284, 286, 292, 296],
  [174, 164, 70, 76, 88, 78, 80, 62, 290, 276, 280, 284, 286, 292, 296],
  [164, 94, 114, 70, 76, 88, 78, 80, 62, 290, 276, 280, 284, 286, 292, 296],
  [165, 88, 70, 74, 80, 78, 62],
  [293, 78, 70, 60, 74, 80, 282, 286, 88, 296],
  [285, 78, 70, 60, 74, 80, 282, 286, 88, 296]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [69, 60, 114, 282, 286, 296, 70, 80, 62, 280, 276, 74],
  [61, 388, 360, 364, 374, 376, 378],
  [295, 104, 114, 90, 108],
  [282, 296, 70, 78, 286, 88, 80, 360, 364, 374, 376, 378, 388, 104, 114, 290, 108, 90],
  [283, 108, 114, 116, 102, 90],
  [286, 108, 114, 116, 102, 290, 284, 292, 90, 70, 78, 88, 80, 360, 364, 374, 376, 378, 388, 104],
  [95, 88, 78, 70, 290, 360, 364, 374, 376, 378, 388, 380, 362, 386, 284, 292],
  [287, 296, 282, 78, 70, 88, 290, 360, 364, 374, 376, 378, 388, 380, 362, 386],
  [115],
  [107, 374, 282, 78, 80, 88, 360, 364, 376, 378, 388, 296, 286, 290, 70, 90],
  [375],
  [365],
  [361],
  [88, 78, 282, 70, 80, 376, 378, 388, 296, 286, 290, 90],
  [89, 380, 362, 376, 386],
  [79, 380, 362, 376, 386],
  [295, 94, 70, 88, 78, 80, 76, 164, 62],
  [290, 282, 76, 296, 70, 74, 376, 380, 362, 386],
  [282, 74, 70, 296, 76, 376, 380, 362, 386],
  [84, 380, 376, 362, 386]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [380, 362, 376, 386],
  [81, 290, 84, 282, 74, 88, 60, 78, 296],
  [290, 74, 282, 78, 296, 88, 90, 108, 376, 104, 362, 386],
  [291, 92, 362, 110, 376, 386, 116, 102],
  [81, 282, 296, 290],
  [95, 296, 376, 362, 386],
  [279, 74, 60, 69, 70, 80],
  [84, 80, 282, 296, 376, 362, 386],
  [80, 282, 296, 376, 362, 386],
  [107, 291, 362, 376, 386],
  [291, 94, 376, 386, 362],
  [282, 296, 376, 362, 386],
  [106, 276, 296, 178, 290, 286, 280, 284, 292, 298, 94],
  [296, 362, 376, 386],
  [107],
  [81, 297],
  [87, 362, 386, 376],
  [79, 362, 386, 376],
  [84, 86, 286, 282, 290, 294, 78, 278, 298, 80, 376, 378, 388],
  [362, 386, 286, 282, 294, 278, 298, 80, 376, 290]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [386, 376, 294, 286, 292, 284, 278, 282, 80, 298, 290],
  [376, 294, 286, 292, 284, 278, 282, 80, 298, 290],
  [297],
  [377],
  [79, 388, 378],
  [89, 388, 378],
  [294, 94, 290, 292, 108, 286, 284, 378, 386, 80, 282, 74],
  [286, 282, 378, 386, 80, 290, 74, 70],
  [77, 388, 378],
  [283, 386, 378],
  [84, 286, 80, 378, 386],
  [286, 80, 378, 386],
  [80, 386, 378],
  [386, 378],
  [378],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD []))) else (if i < 240 then (if i < 200 then (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD []) else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD [])) else (if i < 280 then (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []) else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD []))))

def keysAtPart0 : Array (Key) := #[
  (1, 2, 0, 1),
  (1, 2, 0, 4),
  (1, 2, 0, 10),
  (1, 2, 0, 12),
  (1, 2, 0, 13),
  (1, 2, 1, 4),
  (1, 2, 1, 5),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 12),
  (1, 2, 1, 14),
  (1, 2, 4, 5),
  (1, 2, 4, 7),
  (1, 2, 4, 8),
  (1, 2, 4, 9),
  (1, 2, 4, 10),
  (1, 2, 4, 12),
  (1, 2, 4, 13),
  (1, 2, 4, 14)
]

def keysAtPart1 : Array (Key) := #[
  (1, 2, 5, 10),
  (1, 2, 5, 12),
  (1, 2, 5, 13),
  (1, 2, 7, 10),
  (1, 2, 7, 12),
  (1, 2, 7, 13),
  (1, 2, 8, 10),
  (1, 2, 8, 12),
  (1, 2, 8, 13),
  (1, 2, 9, 10),
  (1, 2, 9, 12),
  (1, 2, 9, 13),
  (1, 2, 10, 12),
  (1, 2, 10, 13),
  (1, 2, 10, 14),
  (1, 2, 12, 13),
  (1, 2, 12, 14),
  (1, 2, 13, 14),
  (1, 3, 0, 1),
  (1, 3, 0, 2)
]

def keysAtPart2 : Array (Key) := #[
  (1, 3, 0, 6),
  (1, 3, 0, 8),
  (1, 3, 0, 9),
  (1, 3, 0, 10),
  (1, 3, 0, 11),
  (1, 3, 0, 12),
  (1, 3, 0, 13),
  (1, 3, 0, 14),
  (1, 3, 1, 2),
  (1, 3, 1, 11),
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 11),
  (1, 3, 2, 12),
  (1, 3, 2, 13),
  (1, 3, 2, 14),
  (1, 3, 6, 11)
]

def keysAtPart3 : Array (Key) := #[
  (1, 3, 7, 8),
  (1, 3, 7, 11),
  (1, 3, 7, 14),
  (1, 3, 8, 9),
  (1, 3, 8, 11),
  (1, 3, 8, 12),
  (1, 3, 8, 13),
  (1, 3, 9, 11),
  (1, 3, 9, 14),
  (1, 3, 10, 11),
  (1, 3, 11, 12),
  (1, 3, 11, 13),
  (1, 3, 11, 14),
  (1, 3, 12, 14),
  (1, 3, 13, 14),
  (1, 5, 1, 4),
  (1, 5, 1, 9),
  (1, 5, 1, 12),
  (1, 5, 2, 4),
  (1, 5, 2, 7)
]

def keysAtPart4 : Array (Key) := #[
  (1, 5, 2, 9),
  (1, 5, 2, 14),
  (1, 5, 3, 4),
  (1, 5, 3, 9),
  (1, 5, 3, 12),
  (1, 5, 4, 7),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 4, 13),
  (1, 5, 4, 14),
  (1, 5, 7, 8),
  (1, 5, 7, 9),
  (1, 5, 7, 12),
  (1, 5, 7, 13),
  (1, 5, 7, 14),
  (1, 5, 8, 12),
  (1, 5, 8, 14),
  (1, 5, 9, 10),
  (1, 5, 9, 12)
]

def keysAtPart5 : Array (Key) := #[
  (1, 5, 9, 13),
  (1, 5, 9, 14),
  (1, 5, 10, 12),
  (1, 5, 12, 13),
  (1, 5, 12, 14),
  (1, 5, 13, 14),
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 10),
  (1, 9, 3, 12),
  (1, 9, 3, 13),
  (1, 9, 4, 5),
  (1, 9, 4, 6),
  (1, 9, 4, 7),
  (1, 9, 4, 8),
  (1, 9, 4, 10),
  (1, 9, 4, 11),
  (1, 9, 4, 13),
  (1, 9, 4, 14),
  (1, 9, 5, 6)
]

def keysAtPart6 : Array (Key) := #[
  (1, 9, 5, 10),
  (1, 9, 5, 12),
  (1, 9, 6, 7),
  (1, 9, 6, 8),
  (1, 9, 6, 10),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 9, 6, 14),
  (1, 9, 7, 10),
  (1, 9, 7, 12),
  (1, 9, 7, 13),
  (1, 9, 8, 10),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 10, 11),
  (1, 9, 10, 12),
  (1, 9, 10, 13),
  (1, 9, 10, 14),
  (1, 9, 11, 12)
]

def keysAtPart7 : Array (Key) := #[
  (1, 9, 11, 13),
  (1, 9, 12, 13),
  (1, 9, 12, 14),
  (1, 9, 13, 14),
  (1, 10, 0, 1),
  (1, 10, 0, 5),
  (1, 10, 0, 6),
  (1, 10, 0, 8),
  (1, 10, 0, 9),
  (1, 10, 0, 13),
  (1, 10, 1, 11),
  (1, 10, 4, 9),
  (1, 10, 5, 7),
  (1, 10, 5, 8),
  (1, 10, 5, 9),
  (1, 10, 5, 11),
  (1, 10, 6, 11),
  (1, 10, 7, 9),
  (1, 10, 7, 11),
  (1, 10, 8, 9)
]

def keysAtPart8 : Array (Key) := #[
  (1, 10, 8, 11),
  (1, 10, 9, 11),
  (1, 10, 9, 14),
  (1, 10, 11, 13),
  (1, 10, 11, 14),
  (1, 12, 0, 1),
  (1, 12, 0, 3),
  (1, 12, 0, 8),
  (1, 12, 0, 10),
  (1, 12, 0, 13),
  (1, 12, 1, 2),
  (1, 12, 1, 3),
  (1, 12, 1, 7),
  (1, 12, 1, 8),
  (1, 12, 1, 9),
  (1, 12, 1, 10),
  (1, 12, 1, 13),
  (1, 12, 1, 14),
  (1, 12, 2, 3),
  (1, 12, 2, 8)
]

def keysAtPart9 : Array (Key) := #[
  (1, 12, 2, 10),
  (1, 12, 2, 13),
  (1, 12, 3, 7),
  (1, 12, 3, 8),
  (1, 12, 3, 9),
  (1, 12, 3, 10),
  (1, 12, 3, 13),
  (1, 12, 3, 14),
  (1, 12, 7, 8),
  (1, 12, 7, 10),
  (1, 12, 7, 13),
  (1, 12, 8, 9),
  (1, 12, 8, 10),
  (1, 12, 8, 13),
  (1, 12, 8, 14),
  (1, 12, 9, 10),
  (1, 12, 9, 13),
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 13, 14)
]

def keysAtPart10 : Array (Key) := #[
  (2, 9578, 0, 0),
  (2, 13398, 0, 0),
  (2, 17381, 0, 0),
  (2, 26218, 0, 0),
  (2, 18282, 0, 0),
  (2, 26571, 0, 0),
  (2, 30711, 0, 0),
  (2, 14026, 0, 0),
  (2, 17738, 0, 0),
  (2, 29899, 0, 0),
  (2, 12629, 0, 0),
  (2, 21846, 0, 0),
  (2, 9286, 0, 0),
  (2, 9833, 0, 0),
  (2, 25575, 0, 0),
  (2, 12358, 0, 0),
  (2, 9550, 0, 0),
  (2, 12501, 0, 0),
  (2, 30671, 0, 0),
  (2, 12630, 0, 0)
]

def keysAtPart11 : Array (Key) := #[
  (2, 13265, 0, 0),
  (2, 8897, 0, 0),
  (2, 26599, 0, 0),
  (2, 12913, 0, 0),
  (2, 21073, 0, 0),
  (2, 25583, 0, 0),
  (2, 13890, 0, 0),
  (2, 30162, 0, 0),
  (2, 8558, 0, 0),
  (2, 29810, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(44, 91), (49, 93), (55, 95), (59, 103), (61, 105), (64, 107), (67, 109), (69, 111), (70, 115), (71, 117), (72, 119), (206, 0)],
  [(230, 113), (47, 91), (58, 95), (62, 105), (68, 109), (73, 115), (74, 117), (208, 0)],
  [(230, 113), (224, 158), (75, 153), (78, 155), (82, 157), (85, 165), (86, 167), (218, 0)],
  [(230, 113), (232, 168), (76, 153), (83, 157), (92, 165), (209, 0)],
  [(233, 170), (88, 159), (98, 169), (224, 0)],
  [(230, 113), (234, 174), (77, 153), (84, 157), (93, 165), (96, 167), (99, 169), (102, 171), (205, 0)],
  [(235, 176), (89, 159), (100, 169), (103, 175), (224, 0)],
  [(213, 278), (106, 277), (111, 281), (236, 178), (90, 159), (95, 165), (97, 167), (101, 169), (104, 175), (105, 177), (220, 0)],
  [(95, 165), (101, 169), (105, 177), (221, 0)],
  [(6, 63), (12, 69), (202, 0)],
  [(3, 61), (17, 69), (21, 71), (24, 75), (27, 77), (30, 79), (32, 81), (36, 89), (215, 0)],
  [(7, 63), (13, 69), (25, 87), (202, 0)],
  [(0, 63), (4, 87), (202, 0)],
  [(22, 87), (239, 0)],
  [(16, 69), (32, 85), (222, 0)],
  [(5, 69), (10, 85), (222, 0)],
  [(117, 279), (127, 283), (134, 287), (137, 291), (141, 295), (143, 299), (211, 0)],
  [(144, 303), (145, 311), (146, 313), (149, 327), (200, 380), (228, 364), (180, 0)],
  [(227, 322), (200, 380), (150, 303), (156, 313), (158, 315), (163, 327), (164, 329), (180, 365), (189, 375), (225, 0)],
  [(231, 119), (247, 301), (248, 310), (152, 315), (155, 323), (229, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(249, 316), (147, 301), (153, 311), (160, 323), (227, 0)],
  [(148, 301), (151, 309), (154, 311), (157, 315), (159, 317), (161, 323), (162, 329), (226, 0)],
  [(81, 155), (90, 159), (95, 165), (104, 175), (105, 177), (217, 0)],
  [(115, 279), (136, 295), (219, 0)],
  [(252, 179), (224, 168), (80, 155), (100, 177), (217, 0)],
  [(230, 113), (252, 179), (254, 158), (75, 153), (78, 155), (82, 157), (86, 167), (87, 169), (88, 171), (89, 177), (218, 0)],
  [(230, 113), (252, 179), (255, 174), (77, 153), (84, 157), (96, 167), (99, 169), (102, 171), (103, 177), (205, 0)],
  [(79, 155), (85, 159), (91, 167), (93, 175), (94, 177), (210, 0)],
  [(116, 279), (139, 295), (219, 0)],
  [(113, 279), (130, 295), (219, 0)],
  [(230, 113), (231, 119), (14, 77), (15, 79), (19, 89), (253, 291), (257, 165), (258, 293), (259, 285), (256, 94), (39, 91), (51, 105), (53, 109), (216, 0)],
  [(1, 69), (2, 81), (3, 85), (242, 0)],
  [(230, 113), (231, 119), (109, 277), (126, 283), (133, 287), (136, 291), (141, 297), (216, 0)],
  [(230, 113), (231, 119), (261, 61), (262, 295), (216, 276), (240, 85), (106, 279), (241, 75), (219, 0)],
  [(107, 277), (122, 285), (123, 287), (124, 291), (125, 293), (128, 299), (223, 0)],
  [(264, 283), (263, 296), (110, 277), (143, 299), (223, 0)],
  [(39, 91), (50, 103), (51, 105), (53, 109), (56, 115), (57, 117), (261, 61), (244, 81), (262, 295), (264, 283), (265, 286), (114, 279), (134, 297), (240, 85), (214, 68), (241, 75), (14, 77), (201, 0)],
  [(114, 279), (133, 295), (261, 61), (244, 81), (240, 85), (214, 68), (241, 75), (14, 77), (201, 0)],
  [(230, 113), (231, 119), (45, 91), (56, 95), (65, 107), (207, 0)],
  [(268, 115), (60, 105), (63, 109), (263, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(172, 363), (182, 367), (188, 377), (189, 381), (190, 387), (200, 0)],
  [(170, 363), (178, 367), (179, 377), (180, 381), (181, 387), (200, 0)],
  [(165, 363), (166, 367), (167, 377), (168, 381), (169, 387), (200, 0)],
  [(230, 113), (231, 119), (268, 115), (270, 375), (271, 365), (272, 361), (269, 107), (207, 94), (51, 105), (53, 109), (263, 0)],
  [(270, 375), (271, 365), (272, 361), (11, 63), (19, 69), (34, 81), (36, 85), (37, 87), (200, 366), (184, 379), (187, 389), (202, 0)],
  [(270, 375), (271, 365), (272, 361), (9, 63), (15, 69), (29, 81), (30, 85), (31, 87), (200, 366), (184, 379), (187, 389), (202, 0)],
  [(268, 115), (109, 277), (121, 281), (130, 285), (133, 287), (136, 291), (139, 293), (141, 297), (256, 0)],
  [(268, 115), (270, 375), (271, 365), (272, 361), (200, 366), (274, 89), (275, 79), (184, 379), (187, 389), (244, 81), (245, 63), (261, 61), (267, 287), (257, 165), (258, 293), (259, 285), (266, 95), (276, 295), (201, 278), (106, 277), (111, 281), (256, 0)],
  [(270, 375), (271, 365), (272, 361), (200, 366), (274, 89), (275, 79), (277, 290), (184, 379), (187, 389), (115, 279), (132, 287), (136, 295), (244, 81), (261, 61), (219, 0)],
  [(268, 115), (270, 375), (271, 365), (272, 361), (200, 366), (274, 89), (275, 79), (184, 379), (187, 389), (222, 68), (244, 81), (245, 63), (261, 61), (12, 71), (13, 75), (14, 77), (18, 87), (257, 165), (246, 297), (278, 282), (107, 277), (119, 281), (122, 285), (123, 287), (124, 291), (125, 293), (256, 94), (266, 0)],
  [(268, 115), (270, 375), (271, 365), (272, 361), (200, 366), (274, 89), (275, 79), (279, 84), (184, 379), (187, 389), (3, 61), (10, 63), (21, 71), (24, 75), (27, 77), (32, 81), (35, 87), (257, 165), (246, 297), (278, 282), (107, 277), (119, 281), (122, 285), (123, 287), (124, 291), (125, 293), (256, 94), (266, 0)],
  [(16, 69), (20, 71), (26, 77), (212, 0)],
  [(268, 115), (270, 375), (271, 365), (272, 361), (280, 380), (262, 295), (195, 379), (198, 389), (240, 85), (261, 61), (281, 81), (214, 68), (243, 71), (14, 77), (263, 286), (201, 278), (114, 0)],
  [(251, 319), (268, 115), (272, 361), (108, 277), (120, 281), (124, 283), (132, 287), (137, 297), (280, 380), (185, 367), (195, 379), (198, 389), (250, 0)],
  [(2, 61), (16, 69), (20, 71), (23, 75), (26, 77), (29, 79), (32, 85), (34, 89), (212, 0)],
  [(268, 115), (270, 375), (271, 365), (272, 361), (39, 91), (48, 93), (50, 103), (51, 105), (53, 109), (54, 111), (57, 117), (280, 380), (262, 295), (264, 283), (283, 291), (195, 379), (198, 389), (240, 85), (284, 81), (214, 68), (241, 75), (15, 79), (19, 89), (282, 0)],
  [(268, 115), (106, 277), (111, 281), (112, 283), (114, 287), (117, 297), (5, 63), (260, 0)],
  [(270, 375), (271, 365), (272, 361), (279, 380), (285, 95), (195, 379), (198, 389), (214, 68), (241, 75), (243, 71), (261, 61), (5, 63), (14, 77), (15, 79), (19, 89), (286, 279), (257, 165), (276, 295), (201, 290), (219, 286), (132, 0)],
  [(285, 95), (287, 84), (10, 63), (21, 71), (24, 75), (27, 77), (30, 79), (36, 89), (240, 294), (257, 165), (276, 0)],
  [(230, 113), (268, 115), (41, 91), (52, 95), (60, 105), (63, 109), (66, 117), (208, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(230, 113), (231, 119), (251, 319), (268, 115), (272, 361), (108, 277), (120, 281), (124, 283), (132, 287), (137, 297), (280, 380), (289, 107), (185, 367), (195, 379), (198, 389), (207, 90), (38, 93), (40, 103), (43, 111), (46, 117), (250, 0)],
  [(285, 95), (288, 80), (290, 291), (284, 0)],
  [(230, 113), (231, 119), (268, 115), (207, 90), (236, 108), (42, 0)],
  [(230, 113), (268, 115), (285, 95), (291, 282), (290, 291), (107, 277), (112, 279), (119, 281), (122, 285), (123, 287), (125, 293), (126, 295), (128, 299), (238, 179), (292, 106), (41, 91), (60, 105), (63, 109), (66, 117), (208, 0)],
  [(230, 113), (268, 115), (41, 91), (52, 95), (60, 105), (63, 109), (66, 117), (208, 0)],
  [(2, 61), (20, 71), (23, 75), (29, 79), (33, 87), (246, 0)],
  [(270, 375), (271, 365), (272, 361), (18, 69), (33, 81), (35, 85), (280, 380), (195, 379), (198, 389), (214, 0)],
  [(270, 375), (271, 365), (272, 361), (9, 63), (15, 69), (29, 81), (30, 85), (31, 87), (275, 380), (195, 379), (198, 389), (202, 0)],
  [(270, 375), (271, 365), (272, 361), (239, 71), (241, 75), (261, 61), (211, 0)],
  [(270, 375), (271, 365), (272, 361), (280, 380), (296, 87), (297, 79), (195, 379), (198, 389), (261, 61), (298, 84), (21, 71), (24, 75), (211, 0)],
  [(272, 361), (299, 362), (171, 367), (174, 379), (175, 381), (213, 0)],
  [(300, 386), (176, 363), (186, 367), (196, 379), (197, 381), (199, 389), (204, 0)],
  [(272, 361), (117, 279), (127, 283), (131, 285), (134, 287), (137, 291), (140, 293), (141, 295), (143, 299), (295, 81), (301, 376), (183, 367), (191, 379), (192, 381), (193, 387), (213, 0)],
  [(173, 363), (183, 367), (191, 379), (192, 381), (193, 387), (194, 389), (203, 0)],
  [(270, 375), (271, 365), (272, 361), (303, 377), (9, 63), (15, 69), (29, 81), (30, 85), (31, 87), (202, 0)],
  [(270, 375), (271, 365), (272, 361), (303, 377), (11, 63), (19, 69), (34, 81), (36, 85), (37, 87), (202, 0)],
  [(268, 115), (270, 375), (271, 365), (272, 361), (294, 107), (302, 297), (303, 377), (240, 85), (288, 362), (171, 367), (175, 381), (177, 389), (237, 298), (243, 71), (261, 61), (304, 79), (305, 89), (118, 279), (219, 0)],
  [(268, 115), (270, 375), (271, 365), (272, 361), (294, 107), (302, 297), (303, 377), (288, 362), (177, 389), (261, 61), (304, 79), (305, 89), (258, 293), (259, 285), (273, 90), (39, 95), (42, 109), (306, 294), (109, 277), (121, 281), (142, 299), (236, 178), (90, 159), (95, 165), (97, 167), (101, 169), (104, 175), (105, 177), (220, 0)],
  [(270, 375), (271, 365), (272, 361), (303, 377), (8, 63), (14, 69), (26, 81), (27, 85), (28, 87), (202, 0)],
  [(272, 361), (302, 297), (303, 377), (112, 279), (122, 285), (123, 287), (125, 293), (126, 295), (128, 299), (293, 362), (171, 367), (175, 381), (213, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(270, 375), (271, 365), (272, 361), (302, 297), (303, 377), (309, 283), (293, 362), (177, 389), (241, 75), (243, 71), (261, 61), (304, 79), (305, 89), (307, 290), (253, 0)],
  [(302, 297), (309, 283), (310, 84), (3, 61), (21, 71), (24, 75), (30, 79), (36, 89), (307, 290), (253, 0)],
  [(270, 375), (271, 365), (272, 361), (302, 297), (303, 377), (309, 283), (311, 286), (293, 362), (114, 279), (132, 291), (133, 295), (177, 389), (240, 85), (261, 61), (304, 79), (305, 89), (308, 77), (241, 75), (243, 71), (201, 0)],
  [(272, 361), (302, 297), (303, 377), (309, 283), (312, 80), (293, 362), (284, 290), (171, 367), (175, 381), (115, 279), (129, 285), (132, 287), (135, 293), (136, 295), (138, 299), (213, 0)],
  [(303, 377), (313, 386), (176, 363), (186, 367), (197, 381), (199, 389), (204, 0)],
  [(302, 297), (303, 377), (314, 378), (174, 363), (196, 387), (293, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 270 then (if i < 250 then hintsAtPart0[i-230]?.getD [] else hintsAtPart1[i-250]?.getD []) else (if i < 290 then hintsAtPart2[i-270]?.getD [] else (if i < 310 then hintsAtPart3[i-290]?.getD [] else hintsAtPart4[i-310]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (230+i)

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
theorem allSeedsChunk224 : (List.range' 224 6).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 230) : testSeed i = true := by
  have partition : List.range 230 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 6) := by decide +kernel
  have all : (List.range 230).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224]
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
theorem allRupChunk84 : (List.range' 84 2).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 86) : testRup i = true := by
  have partition : List.range 86 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 2) := by decide +kernel
  have all : (List.range 86).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 230 315 allSeeds
  · intro j lo hi
    have check := allRup (j-230) (by omega)
    have e : 230+(j-230) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29050_aux

theorem PEqualNP.Outside.L_lib_29050 :
    let N : List (List ℕ) := [[7, 8, 9], [2, 10], [3, 11], [4, 5], [5, 12], [0, 6], [13, 14], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [5, 6], [0, 1, 14], [0, 1]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 11 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29050_aux.verified M hM
