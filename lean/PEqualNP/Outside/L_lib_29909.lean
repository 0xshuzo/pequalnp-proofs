import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29909_aux
def base : List (List ℕ) := [[1, 2], [2, 9], [3, 4], [4, 5], [5, 11], [6, 7], [0, 8], [6, 8], [0, 13], [3, 10], [2, 3], [5, 12], [5, 6], [0, 14], [0, 2]]
def n : ℕ := 15
def s : ℕ := 1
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
  [7, 9],
  [7, 13],
  [7, 19],
  [7, 21],
  [7, 23],
  [7, 25],
  [7, 27],
  [7, 29],
  [9, 11],
  [9, 13],
  [9, 17],
  [9, 19],
  [9, 21],
  [9, 23],
  [9, 25],
  [9, 27],
  [9, 29],
  [11, 13],
  [11, 21],
  [11, 23]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [11, 25],
  [11, 27],
  [11, 29],
  [13, 17],
  [13, 19],
  [13, 21],
  [13, 23],
  [13, 27],
  [13, 29],
  [17, 23],
  [17, 25],
  [19, 23],
  [19, 25],
  [19, 27],
  [19, 29],
  [21, 23],
  [21, 25],
  [21, 27],
  [21, 29],
  [23, 25]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [23, 27],
  [23, 29],
  [25, 27],
  [25, 29],
  [61, 63],
  [61, 71],
  [61, 73],
  [61, 75],
  [61, 77],
  [61, 79],
  [61, 81],
  [61, 83],
  [61, 85],
  [61, 87],
  [61, 89],
  [63, 71],
  [63, 73],
  [63, 75],
  [63, 77],
  [63, 79]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [63, 81],
  [63, 83],
  [63, 85],
  [63, 87],
  [63, 89],
  [71, 79],
  [73, 79],
  [73, 83],
  [73, 85],
  [75, 79],
  [77, 79],
  [79, 83],
  [79, 85],
  [79, 87],
  [79, 89],
  [81, 83],
  [81, 85],
  [83, 85],
  [91, 95],
  [91, 105]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [91, 107],
  [91, 111],
  [91, 113],
  [91, 115],
  [91, 117],
  [91, 119],
  [93, 95],
  [93, 105],
  [93, 107],
  [93, 117],
  [93, 119],
  [95, 103],
  [95, 109],
  [95, 111],
  [95, 113],
  [95, 115],
  [103, 105],
  [103, 107],
  [103, 113],
  [103, 117]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [103, 119],
  [105, 109],
  [105, 111],
  [105, 113],
  [105, 115],
  [107, 109],
  [107, 111],
  [107, 113],
  [107, 115],
  [109, 111],
  [109, 115],
  [109, 117],
  [109, 119],
  [111, 115],
  [111, 117],
  [111, 119],
  [113, 117],
  [113, 119],
  [115, 117],
  [115, 119]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [121, 123],
  [121, 125],
  [121, 127],
  [121, 133],
  [121, 135],
  [121, 137],
  [121, 145],
  [121, 147],
  [121, 149],
  [123, 125],
  [123, 133],
  [123, 135],
  [123, 137],
  [123, 141],
  [123, 145],
  [123, 147],
  [123, 149],
  [125, 127],
  [125, 133],
  [125, 139]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [125, 145],
  [127, 133],
  [127, 135],
  [127, 137],
  [127, 141],
  [127, 145],
  [127, 147],
  [127, 149],
  [133, 135],
  [133, 137],
  [133, 147],
  [133, 149],
  [135, 139],
  [135, 145],
  [137, 139],
  [137, 145],
  [139, 141],
  [139, 147],
  [139, 149],
  [145, 147]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [145, 149],
  [151, 155],
  [151, 159],
  [151, 167],
  [151, 171],
  [151, 173],
  [151, 175],
  [151, 177],
  [151, 179],
  [155, 159],
  [155, 167],
  [155, 169],
  [155, 171],
  [155, 173],
  [155, 175],
  [155, 177],
  [155, 179],
  [159, 167],
  [159, 169],
  [159, 171]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [159, 177],
  [159, 179],
  [167, 169],
  [167, 171],
  [167, 173],
  [167, 175],
  [167, 177],
  [167, 179],
  [169, 173],
  [169, 175],
  [169, 177],
  [169, 179],
  [171, 173],
  [171, 175],
  [171, 177],
  [171, 179],
  [173, 177],
  [173, 179],
  [175, 177],
  [175, 179]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [183, 187],
  [183, 191],
  [183, 195],
  [183, 199],
  [183, 201],
  [183, 207],
  [183, 209],
  [185, 187],
  [185, 191],
  [185, 195],
  [185, 199],
  [185, 201],
  [185, 207],
  [185, 209],
  [187, 189],
  [187, 199],
  [187, 201],
  [187, 203],
  [187, 207],
  [187, 209]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [189, 191],
  [189, 195],
  [189, 199],
  [189, 201],
  [191, 199],
  [191, 201],
  [191, 203],
  [191, 207],
  [191, 209],
  [195, 199],
  [195, 201],
  [195, 203],
  [195, 205],
  [195, 207],
  [195, 209],
  [199, 203],
  [199, 205],
  [199, 207],
  [199, 209],
  [201, 203]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [201, 205],
  [201, 207],
  [201, 209],
  [207, 209],
  [301, 315],
  [301, 317],
  [301, 327],
  [301, 329],
  [303, 315],
  [309, 311],
  [309, 315],
  [309, 317],
  [309, 327],
  [309, 329],
  [311, 313],
  [311, 315],
  [311, 317],
  [311, 323],
  [311, 327],
  [311, 329]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [313, 315],
  [313, 317],
  [313, 325],
  [313, 327],
  [313, 329],
  [315, 317],
  [315, 323],
  [315, 325],
  [315, 327],
  [315, 329],
  [317, 323],
  [317, 325],
  [323, 327],
  [323, 329],
  [325, 327],
  [325, 329],
  [331, 335],
  [331, 345],
  [331, 347],
  [331, 351]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [331, 357],
  [331, 359],
  [333, 335],
  [333, 345],
  [333, 347],
  [333, 351],
  [333, 357],
  [333, 359],
  [335, 337],
  [335, 343],
  [335, 349],
  [337, 345],
  [337, 347],
  [337, 351],
  [337, 357],
  [337, 359],
  [343, 345],
  [343, 347],
  [343, 351],
  [343, 357]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [343, 359],
  [345, 349],
  [347, 349],
  [349, 351],
  [349, 357],
  [349, 359],
  [361, 365],
  [361, 375],
  [361, 377],
  [361, 381],
  [361, 387],
  [361, 389],
  [363, 365],
  [363, 375],
  [363, 377],
  [363, 381],
  [363, 387],
  [363, 389],
  [365, 367],
  [365, 379]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [367, 375],
  [367, 377],
  [367, 381],
  [367, 387],
  [367, 389],
  [375, 379],
  [377, 379],
  [379, 381],
  [379, 387],
  [379, 389],
  [423, 427],
  [423, 429],
  [423, 431],
  [423, 433],
  [423, 435],
  [423, 437],
  [423, 439],
  [423, 441],
  [423, 443],
  [423, 445]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [429, 439],
  [429, 441],
  [433, 439],
  [433, 441],
  [439, 441],
  [439, 443],
  [439, 445],
  [441, 443],
  [441, 445],
  [94, 102, 104, 106, 110, 112, 114, 116, 118],
  [154, 158, 166, 170, 172, 174, 176, 178],
  [308, 310, 314, 316, 322, 324, 326, 328],
  [310, 314, 316, 326, 328],
  [8, 12, 18, 20, 22, 24, 186, 190, 194, 206, 208],
  [126, 132, 134, 144, 182, 184, 188, 198, 200, 206, 208],
  [62, 78, 120, 124, 132, 134, 136, 140, 144, 146, 148],
  [18, 20, 60, 70, 72, 74, 76, 82, 84, 86, 88],
  [60, 62, 72, 78, 80, 124, 134, 136, 144, 146, 148],
  [120, 122, 126, 132, 138, 144],
  [8, 12, 22, 24, 26, 28, 186, 190, 194, 198, 200]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [60, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88],
  [360, 362, 366, 378],
  [300, 308, 310, 312, 314, 322, 324, 426, 428, 430, 432, 434, 442, 444],
  [60, 62, 72, 78, 82, 84],
  [60, 62, 72, 78, 80, 84, 124, 134, 136, 146, 148],
  [70, 72, 74, 76, 82, 84, 86, 88, 422, 438, 440],
  [60, 62, 78, 82, 84, 364, 374, 376, 380, 386, 388],
  [6, 8, 10, 18, 20, 150, 166, 172, 174, 176, 178],
  [154, 158, 172, 174, 176, 178, 182, 186, 190, 198, 200],
  [6, 10, 18, 20, 28, 150, 158, 166, 172, 174, 176],
  [422, 428, 432, 440, 442, 444],
  [90, 94, 102, 104, 106, 112, 114, 116, 118],
  [182, 184, 186, 188, 190, 198, 200, 202, 204, 206, 208],
  [8, 12, 20, 22, 24, 28, 186, 190, 194, 198, 206],
  [330, 332, 336, 342, 348],
  [62, 70, 78, 80, 82, 84, 150, 154, 166, 176, 178],
  [70, 72, 74, 78, 80, 82, 84, 182, 184, 206, 208],
  [60, 62, 72, 78, 82, 334, 344, 346, 350, 356, 358],
  [6, 8, 10, 16, 18, 20, 22, 26, 28, 150, 174],
  [6, 10, 16, 18, 20, 26, 28, 150, 158, 172, 174]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [90, 92, 102, 108, 110, 112, 114, 314, 316, 326, 328],
  [422, 428, 432, 442, 444],
  [150, 154, 158, 166, 170, 172, 174, 428, 432, 434, 436, 440, 442, 444],
  [150, 154, 158, 166, 172, 174, 176, 178],
  [70, 72, 74, 82, 84, 182, 184, 198, 200, 206, 208],
  [168, 170, 174, 182, 184, 186, 188, 190, 202, 206, 208, 300, 302, 308, 310, 316, 322, 326, 328],
  [168, 170, 182, 184, 186, 188, 190, 202, 204, 206, 208, 300, 302, 308, 310, 316, 322, 324, 326, 328],
  [94, 104, 106, 112, 116, 118],
  [94, 104, 106, 116, 118],
  [95, 108, 110, 112, 114, 314, 316, 326, 328],
  [103],
  [63],
  [335],
  [85, 344, 358, 346, 350, 356],
  [123, 78],
  [149],
  [127, 78],
  [120, 132, 78, 144],
  [83, 124, 144, 146, 134, 136],
  [60, 72, 78, 124, 146, 134, 136, 144]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [423, 300, 312, 314, 322, 324, 308, 310],
  [445, 72, 82, 76, 70, 86, 88, 74, 84],
  [439],
  [84, 78, 82, 440, 422, 72],
  [147],
  [78, 124, 72, 422, 144, 132],
  [79, 422],
  [441],
  [121, 72, 422],
  [133, 60, 78, 72, 84, 80],
  [84, 72, 422],
  [359],
  [347],
  [345],
  [357],
  [351],
  [323],
  [91],
  [203, 12, 8, 22, 28, 24, 26],
  [198, 190, 8, 22, 28, 24, 26, 186, 194, 12, 20]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [375],
  [422, 364, 376, 380, 386, 388],
  [73, 364, 376, 380, 386, 388],
  [82, 78, 182, 206, 72, 208, 184],
  [309],
  [317, 423],
  [313],
  [365],
  [363, 422],
  [389],
  [327, 423],
  [310, 314, 423],
  [113],
  [361, 422],
  [387],
  [379, 422],
  [422],
  [209, 24, 12, 20, 28, 22, 8],
  [145, 80, 72, 60, 78],
  [78, 200, 208, 182, 184, 188, 206, 198, 72]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [79, 18, 20],
  [185, 24, 12, 28, 22, 26, 8, 20],
  [191, 78, 72],
  [183, 24, 12, 22, 28, 8, 26],
  [186, 200, 190, 198, 184, 208, 24, 12, 22, 28, 8, 26],
  [200, 198, 78, 184, 208, 72, 24, 12, 22, 28, 8, 26],
  [198, 24, 12, 28, 22, 26, 8, 20, 78, 72],
  [7, 72],
  [78, 208, 72, 206, 184, 182],
  [171],
  [315, 168, 182, 186, 184, 202, 206, 188, 190, 174, 208],
  [119, 314],
  [109],
  [110, 114, 314],
  [111],
  [115],
  [169],
  [187, 72],
  [381],
  [377]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [29, 194, 206, 190, 208],
  [174, 22, 20, 18, 8, 26, 28, 10, 16],
  [82, 150, 154, 166, 78, 176, 178],
  [83, 120],
  [175, 78, 82],
  [179],
  [177],
  [190, 206, 22, 20, 28, 8, 24, 12, 174, 184, 182, 202],
  [206, 184, 182, 82, 74, 70, 22, 20, 28, 8, 24, 12, 174, 202],
  [20, 28, 8, 82, 174, 79],
  [207, 22, 26, 12, 8, 24, 28],
  [201, 174],
  [198, 12, 190, 184, 22, 28, 8, 24, 200, 21],
  [199, 202, 206, 182, 190, 174, 184],
  [208, 198, 184, 182, 200, 206],
  [79, 20, 174],
  [13, 174],
  [25, 22, 174, 8, 18, 28, 20],
  [26, 208, 78, 184, 22, 12, 8, 24, 28],
  [150, 166, 174, 8, 18, 10, 20, 82]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [166, 82, 8, 18, 10, 20, 174],
  [167, 182, 190, 198],
  [83],
  [11, 78],
  [28, 184, 8, 20, 174, 182, 78, 22, 24],
  [184, 22, 174, 8, 20, 78, 182, 24],
  [22, 24, 20, 8, 174, 78, 182],
  [23, 174],
  [199, 174],
  [25, 174],
  [20, 8, 174],
  [190, 21, 200, 198, 12, 8, 22, 24],
  [8, 174],
  [159, 78],
  [150, 166, 174],
  [166, 174],
  [174],
  [201],
  [20],
  [199]
]

def rowsAtPart25 : Array (List ℕ) := #[
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 260 then (if i < 120 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 80 then rowsAtPart3[i-60]?.getD [] else (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []))) else (if i < 180 then (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])) else (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD [])))) else (if i < 380 then (if i < 320 then (if i < 280 then rowsAtPart13[i-260]?.getD [] else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD [])) else (if i < 340 then rowsAtPart16[i-320]?.getD [] else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []))) else (if i < 440 then (if i < 400 then rowsAtPart19[i-380]?.getD [] else (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD [])) else (if i < 480 then (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []) else (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 3, 4),
  (1, 0, 3, 6),
  (1, 0, 3, 9),
  (1, 0, 3, 10),
  (1, 0, 3, 11),
  (1, 0, 3, 12),
  (1, 0, 3, 13),
  (1, 0, 3, 14),
  (1, 0, 4, 5),
  (1, 0, 4, 6),
  (1, 0, 4, 8),
  (1, 0, 4, 9),
  (1, 0, 4, 10),
  (1, 0, 4, 11),
  (1, 0, 4, 12),
  (1, 0, 4, 13),
  (1, 0, 4, 14),
  (1, 0, 5, 6),
  (1, 0, 5, 10),
  (1, 0, 5, 11)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 5, 12),
  (1, 0, 5, 13),
  (1, 0, 5, 14),
  (1, 0, 6, 8),
  (1, 0, 6, 9),
  (1, 0, 6, 10),
  (1, 0, 6, 11),
  (1, 0, 6, 13),
  (1, 0, 6, 14),
  (1, 0, 8, 11),
  (1, 0, 8, 12),
  (1, 0, 9, 11),
  (1, 0, 9, 12),
  (1, 0, 9, 13),
  (1, 0, 9, 14),
  (1, 0, 10, 11),
  (1, 0, 10, 12),
  (1, 0, 10, 13),
  (1, 0, 10, 14),
  (1, 0, 11, 12)
]

def keysAtPart2 : Array (Key) := #[
  (1, 0, 11, 13),
  (1, 0, 11, 14),
  (1, 0, 12, 13),
  (1, 0, 12, 14),
  (1, 2, 0, 1),
  (1, 2, 0, 5),
  (1, 2, 0, 6),
  (1, 2, 0, 7),
  (1, 2, 0, 8),
  (1, 2, 0, 9),
  (1, 2, 0, 10),
  (1, 2, 0, 11),
  (1, 2, 0, 12),
  (1, 2, 0, 13),
  (1, 2, 0, 14),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 9)
]

def keysAtPart3 : Array (Key) := #[
  (1, 2, 1, 10),
  (1, 2, 1, 11),
  (1, 2, 1, 12),
  (1, 2, 1, 13),
  (1, 2, 1, 14),
  (1, 2, 5, 9),
  (1, 2, 6, 9),
  (1, 2, 6, 11),
  (1, 2, 6, 12),
  (1, 2, 7, 9),
  (1, 2, 8, 9),
  (1, 2, 9, 11),
  (1, 2, 9, 12),
  (1, 2, 9, 13),
  (1, 2, 9, 14),
  (1, 2, 10, 11),
  (1, 2, 10, 12),
  (1, 2, 11, 12),
  (1, 3, 0, 2),
  (1, 3, 0, 7)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 0, 8),
  (1, 3, 0, 10),
  (1, 3, 0, 11),
  (1, 3, 0, 12),
  (1, 3, 0, 13),
  (1, 3, 0, 14),
  (1, 3, 1, 2),
  (1, 3, 1, 7),
  (1, 3, 1, 8),
  (1, 3, 1, 13),
  (1, 3, 1, 14),
  (1, 3, 2, 6),
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 11),
  (1, 3, 2, 12),
  (1, 3, 6, 7),
  (1, 3, 6, 8),
  (1, 3, 6, 11),
  (1, 3, 6, 13)
]

def keysAtPart5 : Array (Key) := #[
  (1, 3, 6, 14),
  (1, 3, 7, 9),
  (1, 3, 7, 10),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 8, 9),
  (1, 3, 8, 10),
  (1, 3, 8, 11),
  (1, 3, 8, 12),
  (1, 3, 9, 10),
  (1, 3, 9, 12),
  (1, 3, 9, 13),
  (1, 3, 9, 14),
  (1, 3, 10, 12),
  (1, 3, 10, 13),
  (1, 3, 10, 14),
  (1, 3, 11, 13),
  (1, 3, 11, 14),
  (1, 3, 12, 13),
  (1, 3, 12, 14)
]

def keysAtPart6 : Array (Key) := #[
  (1, 4, 0, 1),
  (1, 4, 0, 2),
  (1, 4, 0, 3),
  (1, 4, 0, 6),
  (1, 4, 0, 7),
  (1, 4, 0, 8),
  (1, 4, 0, 12),
  (1, 4, 0, 13),
  (1, 4, 0, 14),
  (1, 4, 1, 2),
  (1, 4, 1, 6),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 10),
  (1, 4, 1, 12),
  (1, 4, 1, 13),
  (1, 4, 1, 14),
  (1, 4, 2, 3),
  (1, 4, 2, 6),
  (1, 4, 2, 9)
]

def keysAtPart7 : Array (Key) := #[
  (1, 4, 2, 12),
  (1, 4, 3, 6),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 10),
  (1, 4, 3, 12),
  (1, 4, 3, 13),
  (1, 4, 3, 14),
  (1, 4, 6, 7),
  (1, 4, 6, 8),
  (1, 4, 6, 13),
  (1, 4, 6, 14),
  (1, 4, 7, 9),
  (1, 4, 7, 12),
  (1, 4, 8, 9),
  (1, 4, 8, 12),
  (1, 4, 9, 10),
  (1, 4, 9, 13),
  (1, 4, 9, 14),
  (1, 4, 12, 13)
]

def keysAtPart8 : Array (Key) := #[
  (1, 4, 12, 14),
  (1, 5, 0, 2),
  (1, 5, 0, 4),
  (1, 5, 0, 8),
  (1, 5, 0, 10),
  (1, 5, 0, 11),
  (1, 5, 0, 12),
  (1, 5, 0, 13),
  (1, 5, 0, 14),
  (1, 5, 2, 4),
  (1, 5, 2, 8),
  (1, 5, 2, 9),
  (1, 5, 2, 10),
  (1, 5, 2, 11),
  (1, 5, 2, 12),
  (1, 5, 2, 13),
  (1, 5, 2, 14),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 10)
]

def keysAtPart9 : Array (Key) := #[
  (1, 5, 4, 13),
  (1, 5, 4, 14),
  (1, 5, 8, 9),
  (1, 5, 8, 10),
  (1, 5, 8, 11),
  (1, 5, 8, 12),
  (1, 5, 8, 13),
  (1, 5, 8, 14),
  (1, 5, 9, 11),
  (1, 5, 9, 12),
  (1, 5, 9, 13),
  (1, 5, 9, 14),
  (1, 5, 10, 11),
  (1, 5, 10, 12),
  (1, 5, 10, 13),
  (1, 5, 10, 14),
  (1, 5, 11, 13),
  (1, 5, 11, 14),
  (1, 5, 12, 13),
  (1, 5, 12, 14)
]

def keysAtPart10 : Array (Key) := #[
  (1, 6, 1, 3),
  (1, 6, 1, 5),
  (1, 6, 1, 7),
  (1, 6, 1, 9),
  (1, 6, 1, 10),
  (1, 6, 1, 13),
  (1, 6, 1, 14),
  (1, 6, 2, 3),
  (1, 6, 2, 5),
  (1, 6, 2, 7),
  (1, 6, 2, 9),
  (1, 6, 2, 10),
  (1, 6, 2, 13),
  (1, 6, 2, 14),
  (1, 6, 3, 4),
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 3, 11),
  (1, 6, 3, 13),
  (1, 6, 3, 14)
]

def keysAtPart11 : Array (Key) := #[
  (1, 6, 4, 5),
  (1, 6, 4, 7),
  (1, 6, 4, 9),
  (1, 6, 4, 10),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 13),
  (1, 6, 5, 14),
  (1, 6, 7, 9),
  (1, 6, 7, 10),
  (1, 6, 7, 11),
  (1, 6, 7, 12),
  (1, 6, 7, 13),
  (1, 6, 7, 14),
  (1, 6, 9, 11),
  (1, 6, 9, 12),
  (1, 6, 9, 13),
  (1, 6, 9, 14),
  (1, 6, 10, 11)
]

def keysAtPart12 : Array (Key) := #[
  (1, 6, 10, 12),
  (1, 6, 10, 13),
  (1, 6, 10, 14),
  (1, 6, 13, 14),
  (1, 10, 0, 7),
  (1, 10, 0, 8),
  (1, 10, 0, 13),
  (1, 10, 0, 14),
  (1, 10, 1, 7),
  (1, 10, 4, 5),
  (1, 10, 4, 7),
  (1, 10, 4, 8),
  (1, 10, 4, 13),
  (1, 10, 4, 14),
  (1, 10, 5, 6),
  (1, 10, 5, 7),
  (1, 10, 5, 8),
  (1, 10, 5, 11),
  (1, 10, 5, 13),
  (1, 10, 5, 14)
]

def keysAtPart13 : Array (Key) := #[
  (1, 10, 6, 7),
  (1, 10, 6, 8),
  (1, 10, 6, 12),
  (1, 10, 6, 13),
  (1, 10, 6, 14),
  (1, 10, 7, 8),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 7, 14),
  (1, 10, 8, 11),
  (1, 10, 8, 12),
  (1, 10, 11, 13),
  (1, 10, 11, 14),
  (1, 10, 12, 13),
  (1, 10, 12, 14),
  (1, 11, 0, 2),
  (1, 11, 0, 7),
  (1, 11, 0, 8),
  (1, 11, 0, 10)
]

def keysAtPart14 : Array (Key) := #[
  (1, 11, 0, 13),
  (1, 11, 0, 14),
  (1, 11, 1, 2),
  (1, 11, 1, 7),
  (1, 11, 1, 8),
  (1, 11, 1, 10),
  (1, 11, 1, 13),
  (1, 11, 1, 14),
  (1, 11, 2, 3),
  (1, 11, 2, 6),
  (1, 11, 2, 9),
  (1, 11, 3, 7),
  (1, 11, 3, 8),
  (1, 11, 3, 10),
  (1, 11, 3, 13),
  (1, 11, 3, 14),
  (1, 11, 6, 7),
  (1, 11, 6, 8),
  (1, 11, 6, 10),
  (1, 11, 6, 13)
]

def keysAtPart15 : Array (Key) := #[
  (1, 11, 6, 14),
  (1, 11, 7, 9),
  (1, 11, 8, 9),
  (1, 11, 9, 10),
  (1, 11, 9, 13),
  (1, 11, 9, 14),
  (1, 12, 0, 2),
  (1, 12, 0, 7),
  (1, 12, 0, 8),
  (1, 12, 0, 10),
  (1, 12, 0, 13),
  (1, 12, 0, 14),
  (1, 12, 1, 2),
  (1, 12, 1, 7),
  (1, 12, 1, 8),
  (1, 12, 1, 10),
  (1, 12, 1, 13),
  (1, 12, 1, 14),
  (1, 12, 2, 3),
  (1, 12, 2, 9)
]

def keysAtPart16 : Array (Key) := #[
  (1, 12, 3, 7),
  (1, 12, 3, 8),
  (1, 12, 3, 10),
  (1, 12, 3, 13),
  (1, 12, 3, 14),
  (1, 12, 7, 9),
  (1, 12, 8, 9),
  (1, 12, 9, 10),
  (1, 12, 9, 13),
  (1, 12, 9, 14),
  (1, 14, 1, 3),
  (1, 14, 1, 4),
  (1, 14, 1, 5),
  (1, 14, 1, 6),
  (1, 14, 1, 7),
  (1, 14, 1, 8),
  (1, 14, 1, 9),
  (1, 14, 1, 10),
  (1, 14, 1, 11),
  (1, 14, 1, 12)
]

def keysAtPart17 : Array (Key) := #[
  (1, 14, 4, 9),
  (1, 14, 4, 10),
  (1, 14, 6, 9),
  (1, 14, 6, 10),
  (1, 14, 9, 10),
  (1, 14, 9, 11),
  (1, 14, 9, 12),
  (1, 14, 10, 11),
  (1, 14, 10, 12),
  (2, 523, 0, 0),
  (2, 555, 0, 0),
  (2, 1603, 0, 0),
  (2, 7763, 0, 0),
  (2, 7766, 0, 0),
  (2, 26391, 0, 0),
  (2, 538, 0, 0),
  (2, 1542, 0, 0),
  (2, 1627, 0, 0),
  (2, 6763, 0, 0),
  (2, 30806, 0, 0)
]

def keysAtPart18 : Array (Key) := #[
  (2, 6, 0, 0),
  (2, 619, 0, 0),
  (2, 26370, 0, 0),
  (2, 6747, 0, 0),
  (2, 5723, 0, 0),
  (2, 1543, 0, 0),
  (2, 6683, 0, 0),
  (2, 1598, 0, 0),
  (2, 1835, 0, 0),
  (2, 17966, 0, 0),
  (2, 7255, 0, 0),
  (2, 1546, 0, 0),
  (2, 32575, 0, 0),
  (2, 23638, 0, 0),
  (2, 4715, 0, 0),
  (2, 7738, 0, 0),
  (2, 24839, 0, 0),
  (2, 2651, 0, 0),
  (2, 28478, 0, 0),
  (2, 26414, 0, 0)
]

def keysAtPart19 : Array (Key) := #[
  (2, 7795, 0, 0),
  (2, 6231, 0, 0),
  (2, 25130, 0, 0),
  (2, 1578, 0, 0),
  (2, 26375, 0, 0),
  (2, 26943, 0, 0),
  (2, 31039, 0, 0),
  (2, 5707, 0, 0),
  (2, 7755, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 140 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))))) else (if i < 300 then (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))) else (if i < 340 then (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0)) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(78, 91), (86, 93), (91, 103), (380, 0)],
  [(91, 95), (96, 105), (97, 107), (98, 113), (99, 117), (100, 119), (387, 0)],
  [(44, 61), (55, 71), (56, 73), (57, 75), (58, 77), (59, 79), (60, 81), (61, 83), (62, 85), (63, 87), (64, 89), (360, 0)],
  [(276, 331), (282, 333), (288, 337), (289, 343), (290, 349), (374, 0)],
  [(391, 63), (392, 335), (52, 61), (68, 73), (72, 79), (77, 83), (377, 0)],
  [(391, 63), (120, 121), (129, 125), (130, 133), (131, 135), (132, 137), (133, 141), (134, 145), (135, 147), (136, 149), (355, 0)],
  [(128, 121), (136, 123), (147, 127), (151, 133), (158, 139), (160, 145), (358, 0)],
  [(391, 63), (395, 149), (122, 121), (137, 125), (141, 133), (142, 135), (143, 137), (144, 141), (145, 145), (146, 147), (355, 0)],
  [(391, 63), (395, 149), (394, 123), (396, 127), (358, 138), (139, 125), (152, 135), (154, 137), (156, 141), (157, 147), (355, 0)],
  [(391, 63), (395, 149), (51, 61), (67, 73), (71, 79), (75, 81), (357, 0)],
  [(391, 63), (395, 149), (398, 83), (357, 80), (363, 84), (76, 0)],
  [(330, 427), (331, 429), (332, 431), (333, 433), (334, 435), (338, 443), (339, 445), (362, 0)],
  [(339, 423), (346, 439), (348, 441), (365, 0)],
  [(336, 423), (340, 429), (342, 433), (344, 441), (345, 443), (346, 445), (370, 0)],
  [(391, 63), (402, 439), (363, 60), (45, 71), (47, 75), (48, 77), (53, 87), (54, 89), (365, 0)],
  [(127, 121), (135, 123), (146, 127), (150, 133), (157, 139), (159, 145), (358, 0)],
  [(404, 147), (397, 120), (124, 135), (125, 137), (398, 83), (399, 60), (45, 71), (47, 75), (48, 77), (52, 85), (53, 87), (54, 89), (403, 440), (401, 445), (341, 429), (343, 433), (347, 443), (381, 0)],
  [(402, 439), (65, 71), (66, 73), (69, 75), (70, 77), (71, 83), (72, 85), (73, 87), (74, 89), (365, 440), (401, 445), (341, 429), (343, 433), (347, 443), (381, 0)],
  [(337, 423), (341, 429), (343, 433), (347, 443), (348, 445), (381, 0)],
  [(121, 125), (123, 133), (126, 145), (406, 79), (405, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(391, 63), (395, 149), (404, 147), (138, 125), (148, 135), (149, 137), (364, 0)],
  [(391, 63), (395, 149), (404, 147), (407, 441), (406, 79), (408, 121), (403, 82), (51, 61), (75, 81), (409, 133), (397, 144), (140, 125), (153, 135), (155, 137), (364, 0)],
  [(281, 331), (287, 333), (295, 337), (300, 343), (305, 349), (374, 0)],
  [(278, 331), (284, 333), (292, 337), (297, 343), (302, 349), (374, 0)],
  [(277, 331), (283, 333), (291, 337), (296, 343), (301, 349), (374, 0)],
  [(280, 331), (286, 333), (294, 337), (299, 343), (304, 349), (374, 0)],
  [(279, 331), (285, 333), (293, 337), (298, 343), (303, 349), (374, 0)],
  [(257, 311), (266, 315), (270, 317), (272, 327), (273, 329), (352, 0)],
  [(390, 103), (78, 95), (79, 105), (80, 107), (81, 111), (82, 113), (83, 115), (84, 117), (85, 119), (349, 0)],
  [(217, 187), (226, 191), (231, 195), (235, 199), (239, 201), (359, 0)],
  [(359, 200), (373, 206), (241, 0)],
  [(307, 361), (313, 363), (320, 367), (325, 379), (361, 0)],
  [(391, 63), (411, 359), (412, 347), (413, 345), (414, 357), (415, 351), (420, 375), (406, 79), (393, 85), (410, 72), (46, 61), (67, 83), (366, 0)],
  [(391, 63), (420, 375), (46, 61), (66, 79), (67, 83), (68, 85), (366, 0)],
  [(391, 63), (392, 335), (411, 359), (412, 347), (413, 345), (414, 357), (415, 351), (377, 60), (393, 85), (45, 71), (47, 75), (50, 81), (376, 0)],
  [(249, 311), (250, 315), (251, 317), (252, 327), (253, 329), (352, 0)],
  [(416, 323), (424, 309), (245, 301), (256, 311), (261, 313), (265, 315), (271, 325), (400, 0)],
  [(416, 323), (424, 309), (254, 311), (260, 315), (261, 317), (262, 325), (263, 327), (264, 329), (351, 0)],
  [(306, 361), (312, 363), (318, 367), (319, 379), (361, 0)],
  [(427, 365), (314, 377), (315, 381), (316, 387), (317, 389), (421, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(311, 361), (317, 363), (324, 367), (329, 379), (361, 0)],
  [(416, 323), (424, 309), (426, 313), (246, 301), (258, 311), (268, 315), (274, 325), (400, 0)],
  [(416, 323), (424, 309), (426, 313), (330, 427), (331, 429), (332, 431), (333, 433), (334, 435), (338, 443), (339, 445), (425, 317), (430, 327), (352, 328), (247, 301), (275, 325), (362, 0)],
  [(94, 95), (103, 105), (107, 107), (116, 117), (117, 119), (388, 0)],
  [(427, 365), (429, 389), (308, 377), (309, 381), (310, 387), (421, 0)],
  [(310, 361), (316, 363), (323, 367), (328, 379), (361, 0)],
  [(427, 365), (429, 389), (434, 387), (326, 377), (327, 381), (421, 0)],
  [(427, 365), (429, 389), (434, 387), (428, 363), (433, 361), (435, 379), (361, 366), (321, 377), (322, 381), (421, 0)],
  [(219, 187), (228, 191), (234, 195), (238, 199), (243, 207), (373, 0)],
  [(391, 63), (395, 149), (404, 147), (411, 359), (412, 347), (413, 345), (414, 357), (415, 351), (140, 125), (153, 135), (155, 137), (393, 85), (364, 0)],
  [(411, 359), (412, 347), (413, 345), (414, 357), (415, 351), (396, 127), (423, 82), (393, 85), (51, 61), (75, 81), (409, 133), (438, 145), (354, 134), (397, 120), (124, 0)],
  [(49, 61), (65, 71), (66, 73), (69, 75), (70, 77), (71, 83), (72, 85), (73, 87), (74, 89), (356, 0)],
  [(207, 187), (208, 191), (209, 195), (210, 199), (419, 0)],
  [(201, 183), (208, 185), (220, 189), (224, 199), (225, 201), (227, 207), (228, 209), (439, 0)],
  [(200, 187), (201, 191), (202, 195), (203, 199), (204, 201), (359, 0)],
  [(359, 194), (418, 203), (443, 183), (221, 189), (232, 205), (233, 207), (372, 0)],
  [(442, 191), (443, 183), (444, 186), (214, 189), (218, 207), (439, 0)],
  [(437, 209), (441, 185), (442, 191), (445, 200), (216, 187), (230, 195), (419, 0)],
  [(0, 9), (1, 13), (2, 19), (3, 21), (4, 23), (5, 25), (6, 27), (7, 29), (440, 79), (437, 209), (442, 191), (446, 198), (215, 187), (229, 195), (237, 207), (353, 0)],
  [(391, 63), (395, 149), (404, 147), (411, 359), (412, 347), (413, 345), (414, 357), (415, 351), (423, 82), (393, 85), (51, 61), (75, 81), (409, 133), (438, 145), (397, 120), (121, 125), (124, 135), (125, 137), (357, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(164, 151), (172, 155), (179, 159), (183, 167), (192, 173), (193, 175), (194, 177), (195, 179), (383, 0)],
  [(416, 323), (424, 309), (449, 171), (244, 301), (248, 303), (255, 311), (265, 317), (268, 327), (269, 329), (385, 0)],
  [(390, 103), (417, 91), (432, 113), (436, 422), (90, 93), (112, 109), (115, 111), (119, 115), (425, 317), (430, 327), (431, 310), (380, 328), (259, 0)],
  [(390, 103), (432, 113), (92, 95), (101, 105), (105, 107), (109, 111), (110, 115), (111, 117), (112, 119), (349, 0)],
  [(390, 103), (417, 91), (432, 113), (436, 422), (452, 109), (451, 119), (425, 317), (430, 327), (431, 310), (259, 329), (380, 92), (389, 95), (87, 105), (88, 107), (89, 117), (349, 0)],
  [(390, 103), (417, 91), (432, 113), (93, 95), (102, 105), (106, 107), (113, 115), (114, 117), (115, 119), (371, 0)],
  [(432, 113), (95, 95), (104, 105), (108, 107), (118, 117), (119, 119), (387, 0)],
  [(449, 171), (171, 155), (178, 159), (182, 167), (188, 173), (189, 175), (190, 177), (191, 179), (350, 0)],
  [(411, 359), (412, 347), (413, 345), (414, 357), (415, 351), (200, 183), (207, 185), (214, 189), (215, 199), (216, 201), (218, 207), (219, 209), (393, 85), (439, 78), (65, 71), (69, 75), (71, 83), (384, 0)],
  [(309, 361), (315, 363), (322, 367), (327, 379), (361, 0)],
  [(308, 361), (314, 363), (321, 367), (326, 379), (361, 0)],
  [(427, 365), (429, 389), (434, 387), (458, 381), (459, 377), (16, 9), (28, 13), (34, 19), (38, 21), (41, 23), (43, 25), (422, 73), (353, 186), (457, 0)],
  [(427, 365), (429, 389), (434, 387), (449, 171), (458, 381), (459, 377), (422, 73), (447, 7), (378, 150), (161, 155), (162, 159), (163, 167), (165, 173), (167, 177), (168, 179), (350, 0)],
  [(391, 63), (411, 359), (412, 347), (413, 345), (414, 357), (415, 351), (420, 375), (427, 365), (429, 389), (434, 387), (458, 381), (459, 377), (393, 85), (366, 60), (45, 71), (50, 81), (375, 0)],
  [(51, 61), (67, 73), (71, 79), (75, 81), (77, 85), (438, 145), (409, 133), (397, 0)],
  [(166, 151), (174, 155), (185, 167), (198, 177), (199, 179), (462, 0)],
  [(407, 441), (436, 422), (449, 171), (168, 151), (176, 155), (181, 159), (187, 167), (197, 173), (199, 175), (331, 429), (333, 433), (334, 435), (335, 437), (338, 443), (339, 445), (382, 0)],
  [(407, 441), (436, 422), (449, 171), (167, 151), (175, 155), (180, 159), (186, 167), (196, 173), (198, 175), (331, 429), (333, 433), (334, 435), (335, 437), (338, 443), (339, 445), (382, 0)],
  [(416, 323), (424, 309), (427, 365), (429, 389), (434, 387), (436, 422), (449, 171), (454, 111), (455, 115), (456, 169), (458, 381), (459, 377), (437, 209), (425, 317), (430, 327), (453, 314), (422, 73), (244, 301), (248, 303), (255, 311), (269, 329), (457, 187), (385, 188), (221, 195), (222, 199), (373, 0)],
  [(411, 359), (412, 347), (413, 345), (414, 357), (415, 351), (427, 365), (429, 389), (434, 387), (458, 381), (459, 377), (437, 209), (467, 190), (393, 85), (422, 73), (224, 199), (225, 201), (384, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(65, 71), (66, 73), (69, 75), (440, 18), (457, 187), (24, 13), (31, 23), (32, 25), (33, 27), (418, 203), (441, 185), (443, 183), (468, 206), (227, 191), (233, 195), (237, 199), (419, 0)],
  [(218, 187), (227, 191), (233, 195), (237, 199), (241, 201), (359, 0)],
  [(454, 111), (455, 115), (456, 169), (204, 183), (211, 185), (216, 187), (223, 189), (225, 191), (239, 203), (241, 207), (242, 209), (453, 314), (450, 0)],
  [(427, 365), (429, 389), (434, 387), (458, 381), (459, 377), (37, 27), (422, 73), (457, 187), (359, 194), (444, 208), (234, 0)],
  [(454, 111), (455, 115), (456, 169), (215, 187), (222, 189), (238, 209), (453, 314), (450, 0)],
  [(411, 359), (412, 347), (413, 345), (414, 357), (415, 351), (427, 365), (429, 389), (434, 387), (458, 381), (459, 377), (393, 85), (422, 73), (448, 78), (65, 71), (69, 75), (71, 83), (384, 0)],
  [(71, 83), (440, 18), (11, 9), (34, 29), (469, 0)],
  [(9, 9), (17, 11), (23, 17), (24, 19), (25, 21), (26, 23), (27, 27), (28, 29), (461, 0)],
  [(20, 11), (30, 17), (42, 27), (461, 0)],
  [(427, 365), (429, 389), (434, 387), (458, 381), (459, 377), (443, 183), (470, 207), (422, 73), (448, 0)],
  [(427, 365), (429, 389), (434, 387), (458, 381), (459, 377), (465, 179), (466, 177), (440, 79), (422, 73), (462, 154), (447, 7), (173, 173), (367, 0)],
  [(449, 171), (465, 179), (466, 177), (479, 150), (161, 155), (162, 159), (165, 173), (350, 0)],
  [(427, 365), (429, 389), (434, 387), (458, 381), (459, 377), (465, 179), (466, 177), (170, 155), (177, 159), (184, 173), (185, 175), (422, 73), (471, 201), (457, 187), (368, 0)],
  [(391, 63), (395, 149), (404, 147), (51, 61), (67, 73), (71, 79), (75, 81), (463, 120), (438, 145), (121, 125), (124, 135), (125, 137), (357, 0)],
  [(8, 9), (17, 13), (18, 21), (19, 23), (20, 25), (21, 27), (22, 29), (437, 209), (441, 185), (478, 0)],
  [(427, 365), (429, 389), (434, 387), (458, 381), (459, 377), (482, 83), (476, 13), (483, 11), (422, 73), (437, 209), (442, 191), (423, 206), (478, 26), (237, 199), (33, 19), (481, 167), (480, 0)],
  [(427, 365), (429, 389), (434, 387), (458, 381), (459, 377), (482, 83), (483, 11), (484, 28), (422, 73), (34, 19), (442, 191), (480, 166), (481, 198), (235, 203), (237, 207), (473, 0)],
  [(476, 13), (485, 184), (207, 187), (208, 191), (209, 195), (210, 199), (212, 207), (213, 209), (373, 28), (460, 0)],
  [(482, 83), (4, 7), (13, 9), (19, 11), (29, 17), (31, 19), (35, 21), (40, 27), (41, 29), (480, 166), (163, 151), (177, 159), (184, 173), (379, 0)],
  [(203, 183), (210, 185), (224, 191), (235, 203), (237, 207), (473, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(14, 9), (32, 19), (36, 21), (39, 23), (43, 29), (477, 0)],
  [(427, 365), (429, 389), (434, 387), (458, 381), (459, 377), (475, 79), (476, 13), (487, 23), (488, 199), (489, 25), (422, 73), (486, 182), (442, 191), (457, 187), (202, 195), (205, 207), (206, 209), (373, 28), (460, 0)],
  [(427, 365), (429, 389), (434, 387), (458, 381), (459, 377), (37, 27), (38, 29), (422, 73), (472, 184), (457, 187), (209, 195), (359, 0)],
  [(471, 201), (476, 13), (487, 23), (488, 199), (489, 25), (490, 20), (37, 27), (38, 29), (491, 190), (443, 183), (470, 207), (208, 185), (228, 209), (474, 0)],
  [(465, 179), (466, 177), (482, 83), (162, 151), (169, 155), (177, 167), (462, 0)],
  [(465, 179), (466, 177), (482, 83), (492, 8), (0, 7), (8, 11), (11, 19), (12, 21), (16, 29), (440, 79), (462, 154), (493, 159), (173, 173), (369, 0)],
  [(449, 171), (465, 179), (466, 177), (494, 150), (161, 155), (162, 159), (165, 173), (350, 0)],
  [(492, 8), (495, 166), (0, 7), (8, 11), (10, 17), (11, 19), (12, 21), (15, 27), (16, 29), (163, 151), (177, 159), (184, 173), (379, 0)],
  [(416, 323), (424, 309), (436, 422), (449, 171), (454, 111), (455, 115), (456, 169), (204, 183), (211, 185), (216, 187), (223, 189), (225, 191), (239, 203), (240, 205), (241, 207), (242, 209), (425, 317), (430, 327), (453, 314), (244, 301), (248, 303), (255, 311), (267, 325), (269, 329), (386, 0)],
  [(411, 359), (412, 347), (413, 345), (414, 357), (415, 351), (416, 323), (424, 309), (427, 365), (429, 389), (434, 387), (436, 422), (449, 171), (454, 111), (455, 115), (456, 169), (458, 381), (459, 377), (482, 83), (496, 174), (497, 201), (393, 85), (425, 317), (430, 327), (453, 314), (422, 73), (464, 78), (244, 301), (248, 303), (255, 311), (267, 325), (269, 329), (457, 187), (65, 71), (69, 75), (440, 18), (11, 9), (24, 13), (31, 23), (32, 25), (33, 27), (34, 29), (418, 203), (437, 209), (441, 185), (443, 183), (470, 207), (384, 198), (222, 189), (224, 191), (236, 205), (386, 0)],
  [(416, 323), (424, 309), (436, 422), (449, 171), (454, 111), (455, 115), (456, 169), (203, 183), (210, 185), (215, 187), (222, 189), (224, 191), (235, 203), (236, 205), (237, 207), (238, 209), (425, 317), (430, 327), (453, 314), (244, 301), (248, 303), (255, 311), (267, 325), (269, 329), (386, 0)],
  [(411, 359), (412, 347), (413, 345), (414, 357), (415, 351), (427, 365), (429, 389), (434, 387), (458, 381), (459, 377), (482, 83), (496, 174), (497, 201), (498, 20), (499, 199), (393, 85), (422, 73), (464, 78), (12, 9), (25, 13), (35, 23), (36, 25), (37, 27), (38, 29), (65, 71), (69, 75), (491, 190), (443, 183), (470, 207), (208, 185), (228, 209), (384, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 449 then (if i < 409 then hintsAtPart0[i-389]?.getD [] else (if i < 429 then hintsAtPart1[i-409]?.getD [] else hintsAtPart2[i-429]?.getD [])) else (if i < 469 then hintsAtPart3[i-449]?.getD [] else (if i < 489 then hintsAtPart4[i-469]?.getD [] else hintsAtPart5[i-489]?.getD [])))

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
  apply replayChecked M hM rowsAt keysAt hintsAt 389 500 allSeeds
  · intro j lo hi
    have check := allRup (j-389) (by omega)
    have e : 389+(j-389) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29909_aux

theorem PEqualNP.Outside.L_lib_29909 :
    let N : List (List ℕ) := [[1, 2], [2, 9], [3, 4], [4, 5], [5, 11], [6, 7], [0, 8], [6, 8], [0, 13], [3, 10], [2, 3], [5, 12], [5, 6], [0, 14], [0, 2]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 7 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29909_aux.verified M hM
