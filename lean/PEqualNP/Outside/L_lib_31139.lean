import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_31139_aux
def base : List (List ℕ) := [[1, 7], [2, 3], [3, 9], [4, 17], [5, 20], [6, 21], [0, 22], [1, 8], [1, 2], [3, 10], [4, 11], [3, 12], [4, 13], [3, 14], [4, 15], [3, 16], [3, 4], [4, 18], [5, 19], [4, 5], [5, 6], [0, 6], [0, 23], [1, 24], [0, 1]]
def n : ℕ := 25
def s : ℕ := 8
def t : ℕ := 22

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
  [13, 17],
  [17, 45],
  [17, 47],
  [51, 59],
  [51, 61],
  [51, 65],
  [51, 67],
  [51, 69],
  [51, 71],
  [51, 73],
  [51, 75],
  [51, 77],
  [51, 79],
  [51, 81],
  [51, 83],
  [51, 85],
  [51, 87],
  [51, 89],
  [51, 91],
  [51, 93]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [59, 65],
  [59, 67],
  [59, 87],
  [59, 93],
  [61, 65],
  [61, 67],
  [61, 69],
  [61, 71],
  [61, 73],
  [61, 75],
  [61, 79],
  [61, 85],
  [61, 87],
  [61, 89],
  [61, 93],
  [63, 65],
  [63, 67],
  [65, 67],
  [65, 69],
  [65, 71]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [65, 73],
  [65, 75],
  [65, 77],
  [65, 79],
  [65, 81],
  [65, 83],
  [65, 85],
  [65, 87],
  [65, 89],
  [65, 91],
  [65, 93],
  [65, 95],
  [65, 97],
  [65, 99],
  [67, 69],
  [67, 71],
  [67, 73],
  [67, 75],
  [67, 77],
  [67, 79]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [67, 81],
  [67, 83],
  [67, 85],
  [67, 87],
  [67, 89],
  [67, 91],
  [67, 93],
  [67, 95],
  [67, 97],
  [67, 99],
  [69, 73],
  [69, 75],
  [69, 77],
  [69, 79],
  [69, 85],
  [69, 87],
  [69, 93],
  [71, 85],
  [71, 87],
  [71, 93]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [73, 77],
  [73, 85],
  [73, 87],
  [73, 93],
  [75, 85],
  [75, 87],
  [75, 93],
  [77, 85],
  [77, 87],
  [77, 93],
  [79, 85],
  [79, 87],
  [79, 93],
  [81, 85],
  [81, 87],
  [81, 93],
  [83, 85],
  [83, 87],
  [83, 93],
  [85, 87]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [85, 89],
  [85, 93],
  [85, 99],
  [87, 89],
  [87, 91],
  [87, 93],
  [87, 99],
  [89, 93],
  [91, 93],
  [151, 153],
  [151, 163],
  [151, 191],
  [151, 195],
  [151, 197],
  [153, 155],
  [153, 161],
  [153, 165],
  [153, 167],
  [153, 169],
  [153, 171]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [153, 173],
  [153, 175],
  [153, 187],
  [153, 189],
  [153, 193],
  [155, 163],
  [155, 191],
  [155, 195],
  [155, 197],
  [161, 163],
  [161, 191],
  [161, 195],
  [161, 197],
  [163, 165],
  [163, 167],
  [163, 169],
  [163, 171],
  [163, 173],
  [163, 175],
  [163, 187]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [163, 189],
  [163, 193],
  [165, 191],
  [165, 195],
  [165, 197],
  [167, 191],
  [167, 195],
  [167, 197],
  [169, 191],
  [169, 195],
  [169, 197],
  [171, 191],
  [171, 195],
  [171, 197],
  [173, 191],
  [173, 195],
  [173, 197],
  [175, 191],
  [175, 195],
  [175, 197]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [187, 191],
  [187, 195],
  [187, 197],
  [189, 191],
  [189, 195],
  [189, 197],
  [191, 193],
  [193, 195],
  [193, 197],
  [201, 203],
  [201, 207],
  [201, 213],
  [201, 227],
  [201, 229],
  [201, 231],
  [201, 233],
  [201, 235],
  [201, 237],
  [201, 245],
  [201, 247]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [203, 205],
  [203, 215],
  [203, 217],
  [203, 219],
  [203, 221],
  [203, 223],
  [203, 225],
  [203, 227],
  [203, 229],
  [203, 231],
  [203, 233],
  [203, 235],
  [203, 237],
  [203, 243],
  [203, 249],
  [205, 207],
  [205, 213],
  [205, 227],
  [205, 229],
  [205, 231]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [205, 233],
  [205, 235],
  [205, 237],
  [205, 239],
  [205, 245],
  [205, 247],
  [207, 231],
  [207, 233],
  [207, 243],
  [207, 249],
  [213, 215],
  [213, 217],
  [213, 219],
  [213, 221],
  [213, 223],
  [213, 225],
  [213, 227],
  [213, 229],
  [213, 231],
  [213, 233]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [213, 235],
  [213, 243],
  [213, 249],
  [215, 237],
  [215, 245],
  [215, 247],
  [217, 237],
  [217, 245],
  [217, 247],
  [219, 237],
  [219, 245],
  [219, 247],
  [221, 237],
  [221, 245],
  [221, 247],
  [223, 237],
  [223, 245],
  [223, 247],
  [225, 237],
  [225, 245]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [225, 247],
  [227, 231],
  [227, 233],
  [227, 237],
  [227, 243],
  [227, 245],
  [227, 247],
  [227, 249],
  [229, 233],
  [229, 237],
  [229, 243],
  [229, 245],
  [229, 247],
  [229, 249],
  [231, 233],
  [231, 237],
  [231, 239],
  [231, 243],
  [231, 245],
  [231, 247]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [231, 249],
  [233, 237],
  [233, 239],
  [233, 243],
  [233, 245],
  [233, 247],
  [233, 249],
  [235, 243],
  [235, 245],
  [235, 247],
  [235, 249],
  [237, 243],
  [237, 249],
  [239, 243],
  [239, 249],
  [243, 245],
  [243, 247],
  [245, 249],
  [247, 249],
  [251, 253]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [251, 257],
  [251, 259],
  [251, 269],
  [251, 271],
  [251, 273],
  [251, 275],
  [251, 281],
  [251, 283],
  [251, 285],
  [251, 287],
  [251, 289],
  [251, 291],
  [251, 295],
  [251, 297],
  [251, 299],
  [253, 255],
  [253, 259],
  [253, 265],
  [253, 267],
  [253, 269]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [253, 271],
  [253, 283],
  [253, 291],
  [255, 257],
  [255, 273],
  [255, 281],
  [255, 283],
  [255, 285],
  [255, 287],
  [255, 289],
  [255, 295],
  [255, 297],
  [255, 299],
  [257, 259],
  [257, 265],
  [257, 267],
  [257, 269],
  [257, 271],
  [257, 291],
  [259, 273]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [259, 281],
  [259, 283],
  [259, 285],
  [259, 287],
  [259, 289],
  [259, 295],
  [259, 297],
  [259, 299],
  [265, 273],
  [265, 281],
  [265, 283],
  [265, 285],
  [265, 287],
  [265, 289],
  [265, 295],
  [265, 297],
  [265, 299],
  [267, 273],
  [267, 281],
  [267, 283]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [267, 285],
  [267, 287],
  [267, 289],
  [267, 295],
  [267, 297],
  [267, 299],
  [269, 273],
  [269, 281],
  [269, 283],
  [269, 285],
  [269, 287],
  [269, 289],
  [269, 295],
  [269, 297],
  [269, 299],
  [271, 273],
  [271, 281],
  [271, 283],
  [271, 285],
  [271, 287]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [271, 289],
  [271, 295],
  [271, 297],
  [271, 299],
  [273, 281],
  [273, 283],
  [273, 287],
  [273, 291],
  [275, 281],
  [275, 283],
  [275, 285],
  [275, 287],
  [281, 291],
  [283, 291],
  [283, 295],
  [283, 297],
  [283, 299],
  [285, 291],
  [287, 291],
  [289, 291]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [291, 295],
  [291, 297],
  [291, 299],
  [801, 803],
  [801, 813],
  [801, 841],
  [801, 845],
  [801, 847],
  [803, 805],
  [803, 811],
  [803, 815],
  [803, 817],
  [803, 835],
  [803, 841],
  [803, 843],
  [803, 849],
  [805, 813],
  [805, 841],
  [805, 845],
  [805, 847]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [811, 813],
  [811, 845],
  [811, 847],
  [813, 815],
  [813, 817],
  [813, 835],
  [813, 841],
  [813, 843],
  [813, 849],
  [815, 841],
  [815, 845],
  [815, 847],
  [817, 841],
  [817, 845],
  [817, 847],
  [835, 841],
  [835, 843],
  [835, 845],
  [835, 847],
  [835, 849]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [837, 841],
  [839, 841],
  [841, 843],
  [841, 845],
  [841, 847],
  [841, 849],
  [843, 845],
  [843, 847],
  [845, 849],
  [847, 849],
  [851, 853],
  [851, 863],
  [851, 877],
  [851, 879],
  [851, 881],
  [851, 883],
  [851, 891],
  [851, 895],
  [851, 897],
  [851, 899]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [853, 855],
  [853, 861],
  [853, 865],
  [853, 867],
  [853, 869],
  [853, 871],
  [853, 879],
  [853, 881],
  [853, 883],
  [853, 889],
  [853, 893],
  [855, 863],
  [855, 875],
  [855, 877],
  [855, 879],
  [855, 881],
  [855, 883],
  [855, 891],
  [855, 895],
  [855, 897]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [855, 899],
  [861, 863],
  [861, 875],
  [861, 877],
  [861, 879],
  [861, 881],
  [861, 883],
  [861, 889],
  [861, 891],
  [861, 895],
  [861, 897],
  [861, 899],
  [863, 865],
  [863, 867],
  [863, 869],
  [863, 871],
  [863, 879],
  [863, 881],
  [863, 883],
  [863, 889]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [863, 893],
  [865, 877],
  [865, 879],
  [865, 881],
  [865, 883],
  [865, 891],
  [865, 895],
  [865, 897],
  [865, 899],
  [867, 877],
  [867, 879],
  [867, 881],
  [867, 883],
  [867, 891],
  [867, 895],
  [867, 897],
  [867, 899],
  [869, 875],
  [869, 877],
  [869, 879]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [869, 881],
  [869, 883],
  [869, 889],
  [869, 891],
  [869, 895],
  [869, 897],
  [869, 899],
  [871, 875],
  [871, 877],
  [871, 879],
  [871, 881],
  [871, 883],
  [871, 889],
  [871, 891],
  [871, 895],
  [871, 897],
  [871, 899],
  [873, 879],
  [873, 881],
  [873, 883]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [873, 897],
  [875, 893],
  [875, 897],
  [877, 883],
  [877, 893],
  [877, 897],
  [879, 883],
  [879, 891],
  [879, 893],
  [879, 895],
  [879, 897],
  [881, 891],
  [881, 893],
  [881, 895],
  [883, 891],
  [883, 893],
  [883, 895],
  [883, 897],
  [889, 891],
  [889, 893]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [889, 895],
  [889, 897],
  [891, 893],
  [893, 895],
  [893, 897],
  [893, 899],
  [951, 953],
  [951, 957],
  [951, 963],
  [951, 969],
  [951, 971],
  [951, 975],
  [951, 977],
  [951, 979],
  [951, 981],
  [951, 983],
  [951, 985],
  [951, 987],
  [951, 991],
  [951, 993]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [951, 995],
  [951, 997],
  [951, 999],
  [953, 955],
  [953, 965],
  [953, 967],
  [953, 969],
  [953, 971],
  [953, 991],
  [953, 993],
  [955, 957],
  [955, 963],
  [955, 969],
  [955, 971],
  [955, 975],
  [955, 977],
  [955, 979],
  [955, 981],
  [955, 983],
  [955, 985]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [955, 987],
  [955, 991],
  [955, 993],
  [955, 995],
  [955, 997],
  [955, 999],
  [957, 965],
  [957, 967],
  [957, 969],
  [957, 971],
  [963, 965],
  [963, 967],
  [963, 969],
  [963, 971],
  [963, 993],
  [965, 969],
  [965, 971],
  [965, 975],
  [965, 977],
  [965, 979]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [965, 981],
  [965, 983],
  [965, 985],
  [965, 987],
  [965, 991],
  [965, 993],
  [965, 995],
  [965, 997],
  [965, 999],
  [967, 969],
  [967, 971],
  [967, 975],
  [967, 977],
  [967, 979],
  [967, 981],
  [967, 983],
  [967, 985],
  [967, 987],
  [967, 991],
  [967, 993]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [967, 995],
  [967, 997],
  [967, 999],
  [969, 975],
  [969, 977],
  [969, 979],
  [969, 981],
  [969, 983],
  [969, 985],
  [969, 987],
  [969, 991],
  [969, 993],
  [969, 995],
  [969, 997],
  [969, 999],
  [971, 975],
  [971, 977],
  [971, 979],
  [971, 981],
  [971, 983]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [971, 985],
  [971, 987],
  [971, 991],
  [971, 993],
  [971, 995],
  [971, 997],
  [971, 999],
  [973, 991],
  [973, 997],
  [975, 991],
  [975, 993],
  [977, 991],
  [977, 993],
  [979, 991],
  [979, 993],
  [981, 991],
  [981, 993],
  [981, 997],
  [983, 991],
  [983, 993]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [987, 993],
  [991, 993],
  [991, 995],
  [991, 999],
  [993, 995],
  [993, 997],
  [993, 999],
  [1053, 1055],
  [1053, 1059],
  [1053, 1065],
  [1053, 1067],
  [1053, 1069],
  [1053, 1071],
  [1053, 1083],
  [1053, 1089],
  [1053, 1091],
  [1055, 1095],
  [1055, 1097],
  [1055, 1099],
  [1059, 1065]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [1059, 1095],
  [1059, 1097],
  [1059, 1099],
  [1065, 1071],
  [1065, 1073],
  [1065, 1075],
  [1065, 1077],
  [1065, 1079],
  [1065, 1081],
  [1065, 1083],
  [1065, 1091],
  [1065, 1095],
  [1065, 1097],
  [1065, 1099],
  [1067, 1095],
  [1067, 1097],
  [1067, 1099],
  [1069, 1095],
  [1069, 1097],
  [1069, 1099]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [1071, 1095],
  [1071, 1097],
  [1071, 1099],
  [1083, 1095],
  [1083, 1097],
  [1083, 1099],
  [1089, 1095],
  [1089, 1097],
  [1089, 1099],
  [1091, 1095],
  [1091, 1097],
  [1091, 1099],
  [1054, 1058, 1064, 1066, 1068, 1070, 1082, 1088, 1090],
  [802, 812, 840, 844, 846, 848],
  [150, 154, 160, 164, 166, 168, 170, 172, 174, 186, 188, 192],
  [50, 60, 64, 66, 76, 78, 80, 82, 84, 86, 252, 258, 268, 270, 272, 274, 288, 290, 294, 296, 298],
  [50, 58, 60, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 252, 294, 296, 298],
  [50, 60, 64, 66, 68, 72, 84, 86, 92],
  [50, 60, 64, 66, 68, 76, 84, 86, 92],
  [50, 60, 64, 66, 72, 74, 76, 84, 86, 92]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [250, 254, 258, 264, 266, 268, 270, 282, 290],
  [202, 206, 212, 226, 228, 230, 232, 234, 236, 238, 244, 246],
  [950, 954, 964, 966, 968, 970, 972, 974, 976, 978, 980, 982, 992, 998],
  [12, 44, 46, 50, 58, 60, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 98],
  [16, 50, 58, 60, 62, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98],
  [802, 812, 834, 840, 844, 846],
  [850, 854, 860, 864, 866, 868, 870, 878, 880, 882, 888, 892],
  [50, 60, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 86, 88, 92, 98, 152, 162, 190, 194, 196],
  [250, 254, 258, 264, 266, 268, 270, 272, 274, 290, 298],
  [202, 206, 212, 226, 228, 230, 232, 234, 236, 242, 244, 246],
  [202, 206, 212, 226, 228, 230, 234, 236, 238, 242, 244, 246],
  [202, 206, 212, 226, 234, 236, 238, 242, 244, 246],
  [50, 58, 60, 62, 64, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98],
  [58, 60, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 1052, 1064, 1094, 1096, 1098],
  [50, 58, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 88, 98, 202, 212, 236, 242, 244, 246],
  [58, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 200, 202, 212, 242, 244, 246, 248],
  [950, 954, 964, 966, 968, 970, 990, 992],
  [50, 64, 66, 68, 70, 72, 84, 86, 88, 92, 952, 962, 974, 976, 978, 980, 982, 990, 994, 996, 998],
  [50, 60, 64, 66, 68, 70, 72, 84, 92, 852, 862, 874, 876, 878, 880, 882, 888, 890, 894, 896, 898],
  [60, 64, 66, 68, 84, 86, 88, 92, 1052, 1058, 1070, 1072, 1074, 1076, 1078, 1080, 1082, 1090, 1094, 1096, 1098]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [850, 854, 860, 862, 864, 866, 868, 870, 872, 874, 876, 878, 882, 888, 890, 892],
  [850, 854, 860, 862, 864, 866, 868, 870, 872, 874, 882, 888, 890, 892],
  [850, 854, 860, 864, 866, 868, 870, 872, 874, 876, 878, 888, 892],
  [50, 58, 60, 64, 66, 84, 90, 92, 98, 800, 804, 810, 814, 816, 834, 840, 842, 848, 950, 954, 956, 964, 966, 984, 990, 992, 998],
  [50, 64, 66, 72, 74, 76, 78, 80, 82, 84, 88, 98, 852, 860, 862, 868, 870, 890, 892, 894, 896, 952, 962, 968, 970, 986, 990, 992, 994, 996],
  [200, 204, 214, 216, 218, 220, 222, 224, 226, 228, 230, 232, 234, 236, 242, 802, 812, 838, 844, 846, 848],
  [200, 204, 214, 216, 218, 220, 222, 224, 226, 228, 230, 232, 242, 802, 812, 834, 836, 838, 844, 846, 848],
  [252, 256, 272, 280, 282, 284, 286, 288, 294, 296, 950, 954, 964, 966, 968, 970, 974, 976, 978, 990, 998],
  [843],
  [997, 998, 976, 978, 980, 982, 974],
  [993, 998, 68, 70, 72, 64, 50, 66, 92, 86, 88, 974, 976, 978, 980, 982, 990, 84],
  [953],
  [86, 962, 70, 72, 64, 50, 66, 92, 84, 68, 974, 976, 978, 980, 982, 990, 996, 994, 998],
  [995],
  [191],
  [153],
  [65],
  [73],
  [197],
  [969, 990, 50, 92, 66, 68, 86, 84]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [982, 998, 84, 50, 92, 66, 68, 86, 976, 978, 980, 974, 990],
  [983],
  [967, 84, 92, 66, 68, 86, 50, 990],
  [975],
  [195],
  [85, 70, 162, 50, 86, 66, 68, 92],
  [955, 84, 92, 68, 66, 86, 50, 990],
  [999],
  [965, 990, 92, 68, 50, 86, 84, 66],
  [977],
  [971, 84, 92, 50, 68, 86, 66, 990],
  [979],
  [84, 86, 990, 970, 66, 50, 92, 68, 964],
  [163, 74, 70, 68, 76, 66],
  [862, 894, 876, 878, 882, 888, 890, 66, 68, 60, 50, 92, 70, 84, 880, 874, 896, 898],
  [863],
  [990, 86, 50, 68, 84, 66, 92],
  [991],
  [855, 878, 68, 50, 92, 60, 84, 70, 66, 880, 882, 888],
  [897, 874, 854, 876, 878, 882, 888, 890]
]

def rowsAtPart39 : Array (List ℕ) := #[
  [874, 898, 878, 882, 888, 890, 60, 70, 66, 68, 50, 92, 84, 880, 876],
  [891],
  [866, 850, 868, 860, 854, 864, 870, 878, 892, 882, 888, 874],
  [68, 92, 878, 882, 888, 898, 66, 50, 874, 84, 880, 876],
  [92, 84, 74, 50, 66, 878, 882, 888, 898, 874, 880, 876],
  [987],
  [963],
  [997],
  [897],
  [253],
  [295],
  [74, 298, 50, 76, 66, 78, 80, 82, 296, 60, 86, 84],
  [75],
  [297],
  [299],
  [68, 50, 66, 86, 250, 84],
  [50, 86, 66, 84, 250],
  [968, 970, 280, 282, 284, 256, 288, 286, 272, 50, 852, 84, 894, 860, 868, 870, 892, 80, 98, 76, 82, 66, 78, 88],
  [867, 876, 92, 878, 888, 66, 50, 874, 84, 882, 68],
  [867, 882, 878, 888, 66, 50, 874, 84, 92, 68]
]

def rowsAtPart40 : Array (List ℕ) := #[
  [880, 850, 878, 882, 888, 874, 68, 92, 66, 50, 84, 876, 60, 70],
  [850, 876, 882, 888, 874, 68, 92, 66, 50, 84, 878, 60, 70],
  [813, 992, 92, 60, 50, 58, 98, 84, 90, 66, 950, 954, 956, 964, 966, 984],
  [849],
  [957, 992, 852, 84, 894, 860, 868, 870, 892, 80, 98, 76, 82, 66, 78, 88, 50],
  [985, 992, 852, 84, 894, 860, 868, 870, 892, 80, 98, 76, 82, 66, 78, 88, 50],
  [969, 956, 92, 50, 60, 804, 84, 90, 810, 814, 800, 834, 840, 816, 58, 98, 66, 984, 992],
  [992, 90, 92, 50, 60, 804, 84, 66, 810, 814, 800, 834, 840, 816, 58, 98, 852, 894, 860, 868, 870, 892, 80, 76, 82, 78, 88],
  [287],
  [281],
  [273],
  [289, 258, 290, 254, 250, 266, 282],
  [257, 258, 290, 254, 250, 266, 282, 268],
  [853],
  [285],
  [805],
  [817],
  [894, 968, 800, 84, 66, 92, 60, 810, 834, 840, 814, 58, 98, 90, 860, 868, 870, 892, 80, 76, 82, 78, 88, 282, 256, 288, 50],
  [895],
  [815]
]

def rowsAtPart41 : Array (List ℕ) := #[
  [79],
  [86, 50, 84, 66, 92],
  [801],
  [847, 256, 84, 50, 840, 92, 860, 868, 870, 892, 282, 66, 288],
  [993, 256, 282, 288],
  [968, 256, 66, 84, 840, 860, 868, 870, 892, 50, 282, 92, 288, 844],
  [256, 282, 84, 50, 840, 92, 860, 868, 870, 892, 844, 66, 288],
  [283],
  [860, 892, 84, 50, 840, 92, 868, 870, 66, 256, 288],
  [861, 50, 66, 92, 84],
  [869, 50, 66, 92, 84],
  [893, 50, 66, 92, 84],
  [850, 878, 882, 874, 92, 66, 50, 84, 888],
  [878, 882, 888, 92, 66, 50, 84, 874],
  [882, 888, 874, 92, 66, 50, 84],
  [888, 874, 92, 66, 50, 84],
  [205],
  [202, 234, 206, 212, 230, 232, 236, 226, 228, 244, 246],
  [841, 234, 236, 216, 200, 226, 228, 230, 232, 218, 222, 224, 220, 242, 214],
  [289]
]

def rowsAtPart42 : Array (List ℕ) := #[
  [257],
  [67],
  [50, 84, 86],
  [207, 244, 86, 84, 242, 212, 246, 202],
  [249],
  [201, 236, 202, 212, 206, 244, 246],
  [236, 84, 86, 202, 212, 246, 244, 206],
  [84, 86, 202, 212, 246, 244, 206],
  [86, 206, 212, 246, 244, 202],
  [871, 92, 50, 84],
  [237, 836, 846, 802, 844, 812, 838, 834],
  [87, 244, 246, 202, 212],
  [244, 202, 246, 212],
  [85],
  [245, 836, 846, 844, 812, 838, 834, 802],
  [235],
  [50, 840],
  [1099],
  [1083, 70, 76, 60, 80, 82, 58, 92, 88, 90, 68, 86],
  [1053]
]

def rowsAtPart43 : Array (List ℕ) := #[
  [1059, 86],
  [1097],
  [86, 1094, 1064],
  [233],
  [203, 841],
  [231],
  [51, 1064],
  [1095],
  [213, 812, 836, 844, 834, 838, 846, 802],
  [841],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 440 then (if i < 220 then (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 160 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD [])) else (if i < 180 then rowsAtPart8[i-160]?.getD [] else (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD [])))) else (if i < 320 then (if i < 260 then (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD []) else (if i < 280 then rowsAtPart13[i-260]?.getD [] else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD []))) else (if i < 380 then (if i < 340 then rowsAtPart16[i-320]?.getD [] else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD [])) else (if i < 400 then rowsAtPart19[i-380]?.getD [] else (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD []))))) else (if i < 660 then (if i < 540 then (if i < 480 then (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []) else (if i < 500 then rowsAtPart24[i-480]?.getD [] else (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD []))) else (if i < 600 then (if i < 560 then rowsAtPart27[i-540]?.getD [] else (if i < 580 then rowsAtPart28[i-560]?.getD [] else rowsAtPart29[i-580]?.getD [])) else (if i < 620 then rowsAtPart30[i-600]?.getD [] else (if i < 640 then rowsAtPart31[i-620]?.getD [] else rowsAtPart32[i-640]?.getD [])))) else (if i < 760 then (if i < 700 then (if i < 680 then rowsAtPart33[i-660]?.getD [] else rowsAtPart34[i-680]?.getD []) else (if i < 720 then rowsAtPart35[i-700]?.getD [] else (if i < 740 then rowsAtPart36[i-720]?.getD [] else rowsAtPart37[i-740]?.getD []))) else (if i < 820 then (if i < 780 then rowsAtPart38[i-760]?.getD [] else (if i < 800 then rowsAtPart39[i-780]?.getD [] else rowsAtPart40[i-800]?.getD [])) else (if i < 840 then rowsAtPart41[i-820]?.getD [] else (if i < 860 then rowsAtPart42[i-840]?.getD [] else rowsAtPart43[i-860]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 6, 8),
  (1, 0, 8, 22),
  (1, 0, 8, 23),
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 7),
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 0, 10),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 13),
  (1, 1, 0, 14),
  (1, 1, 0, 15),
  (1, 1, 0, 16),
  (1, 1, 0, 17),
  (1, 1, 0, 18),
  (1, 1, 0, 19),
  (1, 1, 0, 20),
  (1, 1, 0, 21)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 4, 18),
  (1, 1, 4, 21),
  (1, 1, 5, 7),
  (1, 1, 5, 8),
  (1, 1, 5, 9),
  (1, 1, 5, 10),
  (1, 1, 5, 11),
  (1, 1, 5, 12),
  (1, 1, 5, 14),
  (1, 1, 5, 17),
  (1, 1, 5, 18),
  (1, 1, 5, 19),
  (1, 1, 5, 21),
  (1, 1, 6, 7),
  (1, 1, 6, 8),
  (1, 1, 7, 8),
  (1, 1, 7, 9),
  (1, 1, 7, 10)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 7, 11),
  (1, 1, 7, 12),
  (1, 1, 7, 13),
  (1, 1, 7, 14),
  (1, 1, 7, 15),
  (1, 1, 7, 16),
  (1, 1, 7, 17),
  (1, 1, 7, 18),
  (1, 1, 7, 19),
  (1, 1, 7, 20),
  (1, 1, 7, 21),
  (1, 1, 7, 22),
  (1, 1, 7, 23),
  (1, 1, 7, 24),
  (1, 1, 8, 9),
  (1, 1, 8, 10),
  (1, 1, 8, 11),
  (1, 1, 8, 12),
  (1, 1, 8, 13),
  (1, 1, 8, 14)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 8, 15),
  (1, 1, 8, 16),
  (1, 1, 8, 17),
  (1, 1, 8, 18),
  (1, 1, 8, 19),
  (1, 1, 8, 20),
  (1, 1, 8, 21),
  (1, 1, 8, 22),
  (1, 1, 8, 23),
  (1, 1, 8, 24),
  (1, 1, 9, 11),
  (1, 1, 9, 12),
  (1, 1, 9, 13),
  (1, 1, 9, 14),
  (1, 1, 9, 17),
  (1, 1, 9, 18),
  (1, 1, 9, 21),
  (1, 1, 10, 17),
  (1, 1, 10, 18),
  (1, 1, 10, 21)
]

def keysAtPart4 : Array (Key) := #[
  (1, 1, 11, 13),
  (1, 1, 11, 17),
  (1, 1, 11, 18),
  (1, 1, 11, 21),
  (1, 1, 12, 17),
  (1, 1, 12, 18),
  (1, 1, 12, 21),
  (1, 1, 13, 17),
  (1, 1, 13, 18),
  (1, 1, 13, 21),
  (1, 1, 14, 17),
  (1, 1, 14, 18),
  (1, 1, 14, 21),
  (1, 1, 15, 17),
  (1, 1, 15, 18),
  (1, 1, 15, 21),
  (1, 1, 16, 17),
  (1, 1, 16, 18),
  (1, 1, 16, 21),
  (1, 1, 17, 18)
]

def keysAtPart5 : Array (Key) := #[
  (1, 1, 17, 19),
  (1, 1, 17, 21),
  (1, 1, 17, 24),
  (1, 1, 18, 19),
  (1, 1, 18, 20),
  (1, 1, 18, 21),
  (1, 1, 18, 24),
  (1, 1, 19, 21),
  (1, 1, 20, 21),
  (1, 3, 0, 1),
  (1, 3, 0, 6),
  (1, 3, 0, 20),
  (1, 3, 0, 22),
  (1, 3, 0, 23),
  (1, 3, 1, 2),
  (1, 3, 1, 5),
  (1, 3, 1, 7),
  (1, 3, 1, 8),
  (1, 3, 1, 9),
  (1, 3, 1, 10)
]

def keysAtPart6 : Array (Key) := #[
  (1, 3, 1, 11),
  (1, 3, 1, 12),
  (1, 3, 1, 18),
  (1, 3, 1, 19),
  (1, 3, 1, 21),
  (1, 3, 2, 6),
  (1, 3, 2, 20),
  (1, 3, 2, 22),
  (1, 3, 2, 23),
  (1, 3, 5, 6),
  (1, 3, 5, 20),
  (1, 3, 5, 22),
  (1, 3, 5, 23),
  (1, 3, 6, 7),
  (1, 3, 6, 8),
  (1, 3, 6, 9),
  (1, 3, 6, 10),
  (1, 3, 6, 11),
  (1, 3, 6, 12),
  (1, 3, 6, 18)
]

def keysAtPart7 : Array (Key) := #[
  (1, 3, 6, 19),
  (1, 3, 6, 21),
  (1, 3, 7, 20),
  (1, 3, 7, 22),
  (1, 3, 7, 23),
  (1, 3, 8, 20),
  (1, 3, 8, 22),
  (1, 3, 8, 23),
  (1, 3, 9, 20),
  (1, 3, 9, 22),
  (1, 3, 9, 23),
  (1, 3, 10, 20),
  (1, 3, 10, 22),
  (1, 3, 10, 23),
  (1, 3, 11, 20),
  (1, 3, 11, 22),
  (1, 3, 11, 23),
  (1, 3, 12, 20),
  (1, 3, 12, 22),
  (1, 3, 12, 23)
]

def keysAtPart8 : Array (Key) := #[
  (1, 3, 18, 20),
  (1, 3, 18, 22),
  (1, 3, 18, 23),
  (1, 3, 19, 20),
  (1, 3, 19, 22),
  (1, 3, 19, 23),
  (1, 3, 20, 21),
  (1, 3, 21, 22),
  (1, 3, 21, 23),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 6),
  (1, 4, 0, 13),
  (1, 4, 0, 14),
  (1, 4, 0, 15),
  (1, 4, 0, 16),
  (1, 4, 0, 17),
  (1, 4, 0, 18),
  (1, 4, 0, 22),
  (1, 4, 0, 23)
]

def keysAtPart9 : Array (Key) := #[
  (1, 4, 1, 2),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 9),
  (1, 4, 1, 10),
  (1, 4, 1, 11),
  (1, 4, 1, 12),
  (1, 4, 1, 13),
  (1, 4, 1, 14),
  (1, 4, 1, 15),
  (1, 4, 1, 16),
  (1, 4, 1, 17),
  (1, 4, 1, 18),
  (1, 4, 1, 21),
  (1, 4, 1, 24),
  (1, 4, 2, 3),
  (1, 4, 2, 6),
  (1, 4, 2, 13),
  (1, 4, 2, 14),
  (1, 4, 2, 15)
]

def keysAtPart10 : Array (Key) := #[
  (1, 4, 2, 16),
  (1, 4, 2, 17),
  (1, 4, 2, 18),
  (1, 4, 2, 19),
  (1, 4, 2, 22),
  (1, 4, 2, 23),
  (1, 4, 3, 15),
  (1, 4, 3, 16),
  (1, 4, 3, 21),
  (1, 4, 3, 24),
  (1, 4, 6, 7),
  (1, 4, 6, 8),
  (1, 4, 6, 9),
  (1, 4, 6, 10),
  (1, 4, 6, 11),
  (1, 4, 6, 12),
  (1, 4, 6, 13),
  (1, 4, 6, 14),
  (1, 4, 6, 15),
  (1, 4, 6, 16)
]

def keysAtPart11 : Array (Key) := #[
  (1, 4, 6, 17),
  (1, 4, 6, 21),
  (1, 4, 6, 24),
  (1, 4, 7, 18),
  (1, 4, 7, 22),
  (1, 4, 7, 23),
  (1, 4, 8, 18),
  (1, 4, 8, 22),
  (1, 4, 8, 23),
  (1, 4, 9, 18),
  (1, 4, 9, 22),
  (1, 4, 9, 23),
  (1, 4, 10, 18),
  (1, 4, 10, 22),
  (1, 4, 10, 23),
  (1, 4, 11, 18),
  (1, 4, 11, 22),
  (1, 4, 11, 23),
  (1, 4, 12, 18),
  (1, 4, 12, 22)
]

def keysAtPart12 : Array (Key) := #[
  (1, 4, 12, 23),
  (1, 4, 13, 15),
  (1, 4, 13, 16),
  (1, 4, 13, 18),
  (1, 4, 13, 21),
  (1, 4, 13, 22),
  (1, 4, 13, 23),
  (1, 4, 13, 24),
  (1, 4, 14, 16),
  (1, 4, 14, 18),
  (1, 4, 14, 21),
  (1, 4, 14, 22),
  (1, 4, 14, 23),
  (1, 4, 14, 24),
  (1, 4, 15, 16),
  (1, 4, 15, 18),
  (1, 4, 15, 19),
  (1, 4, 15, 21),
  (1, 4, 15, 22),
  (1, 4, 15, 23)
]

def keysAtPart13 : Array (Key) := #[
  (1, 4, 15, 24),
  (1, 4, 16, 18),
  (1, 4, 16, 19),
  (1, 4, 16, 21),
  (1, 4, 16, 22),
  (1, 4, 16, 23),
  (1, 4, 16, 24),
  (1, 4, 17, 21),
  (1, 4, 17, 22),
  (1, 4, 17, 23),
  (1, 4, 17, 24),
  (1, 4, 18, 21),
  (1, 4, 18, 24),
  (1, 4, 19, 21),
  (1, 4, 19, 24),
  (1, 4, 21, 22),
  (1, 4, 21, 23),
  (1, 4, 22, 24),
  (1, 4, 23, 24),
  (1, 5, 0, 1)
]

def keysAtPart14 : Array (Key) := #[
  (1, 5, 0, 3),
  (1, 5, 0, 4),
  (1, 5, 0, 9),
  (1, 5, 0, 10),
  (1, 5, 0, 11),
  (1, 5, 0, 12),
  (1, 5, 0, 15),
  (1, 5, 0, 16),
  (1, 5, 0, 17),
  (1, 5, 0, 18),
  (1, 5, 0, 19),
  (1, 5, 0, 20),
  (1, 5, 0, 22),
  (1, 5, 0, 23),
  (1, 5, 0, 24),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 7),
  (1, 5, 1, 8),
  (1, 5, 1, 9)
]

def keysAtPart15 : Array (Key) := #[
  (1, 5, 1, 10),
  (1, 5, 1, 16),
  (1, 5, 1, 20),
  (1, 5, 2, 3),
  (1, 5, 2, 11),
  (1, 5, 2, 15),
  (1, 5, 2, 16),
  (1, 5, 2, 17),
  (1, 5, 2, 18),
  (1, 5, 2, 19),
  (1, 5, 2, 22),
  (1, 5, 2, 23),
  (1, 5, 2, 24),
  (1, 5, 3, 4),
  (1, 5, 3, 7),
  (1, 5, 3, 8),
  (1, 5, 3, 9),
  (1, 5, 3, 10),
  (1, 5, 3, 20),
  (1, 5, 4, 11)
]

def keysAtPart16 : Array (Key) := #[
  (1, 5, 4, 15),
  (1, 5, 4, 16),
  (1, 5, 4, 17),
  (1, 5, 4, 18),
  (1, 5, 4, 19),
  (1, 5, 4, 22),
  (1, 5, 4, 23),
  (1, 5, 4, 24),
  (1, 5, 7, 11),
  (1, 5, 7, 15),
  (1, 5, 7, 16),
  (1, 5, 7, 17),
  (1, 5, 7, 18),
  (1, 5, 7, 19),
  (1, 5, 7, 22),
  (1, 5, 7, 23),
  (1, 5, 7, 24),
  (1, 5, 8, 11),
  (1, 5, 8, 15),
  (1, 5, 8, 16)
]

def keysAtPart17 : Array (Key) := #[
  (1, 5, 8, 17),
  (1, 5, 8, 18),
  (1, 5, 8, 19),
  (1, 5, 8, 22),
  (1, 5, 8, 23),
  (1, 5, 8, 24),
  (1, 5, 9, 11),
  (1, 5, 9, 15),
  (1, 5, 9, 16),
  (1, 5, 9, 17),
  (1, 5, 9, 18),
  (1, 5, 9, 19),
  (1, 5, 9, 22),
  (1, 5, 9, 23),
  (1, 5, 9, 24),
  (1, 5, 10, 11),
  (1, 5, 10, 15),
  (1, 5, 10, 16),
  (1, 5, 10, 17),
  (1, 5, 10, 18)
]

def keysAtPart18 : Array (Key) := #[
  (1, 5, 10, 19),
  (1, 5, 10, 22),
  (1, 5, 10, 23),
  (1, 5, 10, 24),
  (1, 5, 11, 15),
  (1, 5, 11, 16),
  (1, 5, 11, 18),
  (1, 5, 11, 20),
  (1, 5, 12, 15),
  (1, 5, 12, 16),
  (1, 5, 12, 17),
  (1, 5, 12, 18),
  (1, 5, 15, 20),
  (1, 5, 16, 20),
  (1, 5, 16, 22),
  (1, 5, 16, 23),
  (1, 5, 16, 24),
  (1, 5, 17, 20),
  (1, 5, 18, 20),
  (1, 5, 19, 20)
]

def keysAtPart19 : Array (Key) := #[
  (1, 5, 20, 22),
  (1, 5, 20, 23),
  (1, 5, 20, 24),
  (1, 16, 0, 1),
  (1, 16, 0, 6),
  (1, 16, 0, 20),
  (1, 16, 0, 22),
  (1, 16, 0, 23),
  (1, 16, 1, 2),
  (1, 16, 1, 5),
  (1, 16, 1, 7),
  (1, 16, 1, 8),
  (1, 16, 1, 17),
  (1, 16, 1, 20),
  (1, 16, 1, 21),
  (1, 16, 1, 24),
  (1, 16, 2, 6),
  (1, 16, 2, 20),
  (1, 16, 2, 22),
  (1, 16, 2, 23)
]

def keysAtPart20 : Array (Key) := #[
  (1, 16, 5, 6),
  (1, 16, 5, 22),
  (1, 16, 5, 23),
  (1, 16, 6, 7),
  (1, 16, 6, 8),
  (1, 16, 6, 17),
  (1, 16, 6, 20),
  (1, 16, 6, 21),
  (1, 16, 6, 24),
  (1, 16, 7, 20),
  (1, 16, 7, 22),
  (1, 16, 7, 23),
  (1, 16, 8, 20),
  (1, 16, 8, 22),
  (1, 16, 8, 23),
  (1, 16, 17, 20),
  (1, 16, 17, 21),
  (1, 16, 17, 22),
  (1, 16, 17, 23),
  (1, 16, 17, 24)
]

def keysAtPart21 : Array (Key) := #[
  (1, 16, 18, 20),
  (1, 16, 19, 20),
  (1, 16, 20, 21),
  (1, 16, 20, 22),
  (1, 16, 20, 23),
  (1, 16, 20, 24),
  (1, 16, 21, 22),
  (1, 16, 21, 23),
  (1, 16, 22, 24),
  (1, 16, 23, 24),
  (1, 17, 0, 1),
  (1, 17, 0, 6),
  (1, 17, 0, 13),
  (1, 17, 0, 14),
  (1, 17, 0, 15),
  (1, 17, 0, 16),
  (1, 17, 0, 20),
  (1, 17, 0, 22),
  (1, 17, 0, 23),
  (1, 17, 0, 24)
]

def keysAtPart22 : Array (Key) := #[
  (1, 17, 1, 2),
  (1, 17, 1, 5),
  (1, 17, 1, 7),
  (1, 17, 1, 8),
  (1, 17, 1, 9),
  (1, 17, 1, 10),
  (1, 17, 1, 14),
  (1, 17, 1, 15),
  (1, 17, 1, 16),
  (1, 17, 1, 19),
  (1, 17, 1, 21),
  (1, 17, 2, 6),
  (1, 17, 2, 12),
  (1, 17, 2, 13),
  (1, 17, 2, 14),
  (1, 17, 2, 15),
  (1, 17, 2, 16),
  (1, 17, 2, 20),
  (1, 17, 2, 22),
  (1, 17, 2, 23)
]

def keysAtPart23 : Array (Key) := #[
  (1, 17, 2, 24),
  (1, 17, 5, 6),
  (1, 17, 5, 12),
  (1, 17, 5, 13),
  (1, 17, 5, 14),
  (1, 17, 5, 15),
  (1, 17, 5, 16),
  (1, 17, 5, 19),
  (1, 17, 5, 20),
  (1, 17, 5, 22),
  (1, 17, 5, 23),
  (1, 17, 5, 24),
  (1, 17, 6, 7),
  (1, 17, 6, 8),
  (1, 17, 6, 9),
  (1, 17, 6, 10),
  (1, 17, 6, 14),
  (1, 17, 6, 15),
  (1, 17, 6, 16),
  (1, 17, 6, 19)
]

def keysAtPart24 : Array (Key) := #[
  (1, 17, 6, 21),
  (1, 17, 7, 13),
  (1, 17, 7, 14),
  (1, 17, 7, 15),
  (1, 17, 7, 16),
  (1, 17, 7, 20),
  (1, 17, 7, 22),
  (1, 17, 7, 23),
  (1, 17, 7, 24),
  (1, 17, 8, 13),
  (1, 17, 8, 14),
  (1, 17, 8, 15),
  (1, 17, 8, 16),
  (1, 17, 8, 20),
  (1, 17, 8, 22),
  (1, 17, 8, 23),
  (1, 17, 8, 24),
  (1, 17, 9, 12),
  (1, 17, 9, 13),
  (1, 17, 9, 14)
]

def keysAtPart25 : Array (Key) := #[
  (1, 17, 9, 15),
  (1, 17, 9, 16),
  (1, 17, 9, 19),
  (1, 17, 9, 20),
  (1, 17, 9, 22),
  (1, 17, 9, 23),
  (1, 17, 9, 24),
  (1, 17, 10, 12),
  (1, 17, 10, 13),
  (1, 17, 10, 14),
  (1, 17, 10, 15),
  (1, 17, 10, 16),
  (1, 17, 10, 19),
  (1, 17, 10, 20),
  (1, 17, 10, 22),
  (1, 17, 10, 23),
  (1, 17, 10, 24),
  (1, 17, 11, 14),
  (1, 17, 11, 15),
  (1, 17, 11, 16)
]

def keysAtPart26 : Array (Key) := #[
  (1, 17, 11, 23),
  (1, 17, 12, 21),
  (1, 17, 12, 23),
  (1, 17, 13, 16),
  (1, 17, 13, 21),
  (1, 17, 13, 23),
  (1, 17, 14, 16),
  (1, 17, 14, 20),
  (1, 17, 14, 21),
  (1, 17, 14, 22),
  (1, 17, 14, 23),
  (1, 17, 15, 20),
  (1, 17, 15, 21),
  (1, 17, 15, 22),
  (1, 17, 16, 20),
  (1, 17, 16, 21),
  (1, 17, 16, 22),
  (1, 17, 16, 23),
  (1, 17, 19, 20),
  (1, 17, 19, 21)
]

def keysAtPart27 : Array (Key) := #[
  (1, 17, 19, 22),
  (1, 17, 19, 23),
  (1, 17, 20, 21),
  (1, 17, 21, 22),
  (1, 17, 21, 23),
  (1, 17, 21, 24),
  (1, 19, 0, 1),
  (1, 19, 0, 3),
  (1, 19, 0, 6),
  (1, 19, 0, 9),
  (1, 19, 0, 10),
  (1, 19, 0, 12),
  (1, 19, 0, 13),
  (1, 19, 0, 14),
  (1, 19, 0, 15),
  (1, 19, 0, 16),
  (1, 19, 0, 17),
  (1, 19, 0, 18),
  (1, 19, 0, 20),
  (1, 19, 0, 21)
]

def keysAtPart28 : Array (Key) := #[
  (1, 19, 0, 22),
  (1, 19, 0, 23),
  (1, 19, 0, 24),
  (1, 19, 1, 2),
  (1, 19, 1, 7),
  (1, 19, 1, 8),
  (1, 19, 1, 9),
  (1, 19, 1, 10),
  (1, 19, 1, 20),
  (1, 19, 1, 21),
  (1, 19, 2, 3),
  (1, 19, 2, 6),
  (1, 19, 2, 9),
  (1, 19, 2, 10),
  (1, 19, 2, 12),
  (1, 19, 2, 13),
  (1, 19, 2, 14),
  (1, 19, 2, 15),
  (1, 19, 2, 16),
  (1, 19, 2, 17)
]

def keysAtPart29 : Array (Key) := #[
  (1, 19, 2, 18),
  (1, 19, 2, 20),
  (1, 19, 2, 21),
  (1, 19, 2, 22),
  (1, 19, 2, 23),
  (1, 19, 2, 24),
  (1, 19, 3, 7),
  (1, 19, 3, 8),
  (1, 19, 3, 9),
  (1, 19, 3, 10),
  (1, 19, 6, 7),
  (1, 19, 6, 8),
  (1, 19, 6, 9),
  (1, 19, 6, 10),
  (1, 19, 6, 21),
  (1, 19, 7, 9),
  (1, 19, 7, 10),
  (1, 19, 7, 12),
  (1, 19, 7, 13),
  (1, 19, 7, 14)
]

def keysAtPart30 : Array (Key) := #[
  (1, 19, 7, 15),
  (1, 19, 7, 16),
  (1, 19, 7, 17),
  (1, 19, 7, 18),
  (1, 19, 7, 20),
  (1, 19, 7, 21),
  (1, 19, 7, 22),
  (1, 19, 7, 23),
  (1, 19, 7, 24),
  (1, 19, 8, 9),
  (1, 19, 8, 10),
  (1, 19, 8, 12),
  (1, 19, 8, 13),
  (1, 19, 8, 14),
  (1, 19, 8, 15),
  (1, 19, 8, 16),
  (1, 19, 8, 17),
  (1, 19, 8, 18),
  (1, 19, 8, 20),
  (1, 19, 8, 21)
]

def keysAtPart31 : Array (Key) := #[
  (1, 19, 8, 22),
  (1, 19, 8, 23),
  (1, 19, 8, 24),
  (1, 19, 9, 12),
  (1, 19, 9, 13),
  (1, 19, 9, 14),
  (1, 19, 9, 15),
  (1, 19, 9, 16),
  (1, 19, 9, 17),
  (1, 19, 9, 18),
  (1, 19, 9, 20),
  (1, 19, 9, 21),
  (1, 19, 9, 22),
  (1, 19, 9, 23),
  (1, 19, 9, 24),
  (1, 19, 10, 12),
  (1, 19, 10, 13),
  (1, 19, 10, 14),
  (1, 19, 10, 15),
  (1, 19, 10, 16)
]

def keysAtPart32 : Array (Key) := #[
  (1, 19, 10, 17),
  (1, 19, 10, 18),
  (1, 19, 10, 20),
  (1, 19, 10, 21),
  (1, 19, 10, 22),
  (1, 19, 10, 23),
  (1, 19, 10, 24),
  (1, 19, 11, 20),
  (1, 19, 11, 23),
  (1, 19, 12, 20),
  (1, 19, 12, 21),
  (1, 19, 13, 20),
  (1, 19, 13, 21),
  (1, 19, 14, 20),
  (1, 19, 14, 21),
  (1, 19, 15, 20),
  (1, 19, 15, 21),
  (1, 19, 15, 23),
  (1, 19, 16, 20),
  (1, 19, 16, 21)
]

def keysAtPart33 : Array (Key) := #[
  (1, 19, 18, 21),
  (1, 19, 20, 21),
  (1, 19, 20, 22),
  (1, 19, 20, 24),
  (1, 19, 21, 22),
  (1, 19, 21, 23),
  (1, 19, 21, 24),
  (1, 21, 1, 2),
  (1, 21, 1, 4),
  (1, 21, 1, 7),
  (1, 21, 1, 8),
  (1, 21, 1, 9),
  (1, 21, 1, 10),
  (1, 21, 1, 16),
  (1, 21, 1, 19),
  (1, 21, 1, 20),
  (1, 21, 2, 22),
  (1, 21, 2, 23),
  (1, 21, 2, 24),
  (1, 21, 4, 7)
]

def keysAtPart34 : Array (Key) := #[
  (1, 21, 4, 22),
  (1, 21, 4, 23),
  (1, 21, 4, 24),
  (1, 21, 7, 10),
  (1, 21, 7, 11),
  (1, 21, 7, 12),
  (1, 21, 7, 13),
  (1, 21, 7, 14),
  (1, 21, 7, 15),
  (1, 21, 7, 16),
  (1, 21, 7, 20),
  (1, 21, 7, 22),
  (1, 21, 7, 23),
  (1, 21, 7, 24),
  (1, 21, 8, 22),
  (1, 21, 8, 23),
  (1, 21, 8, 24),
  (1, 21, 9, 22),
  (1, 21, 9, 23),
  (1, 21, 9, 24)
]

def keysAtPart35 : Array (Key) := #[
  (1, 21, 10, 22),
  (1, 21, 10, 23),
  (1, 21, 10, 24),
  (1, 21, 16, 22),
  (1, 21, 16, 23),
  (1, 21, 16, 24),
  (1, 21, 19, 22),
  (1, 21, 19, 23),
  (1, 21, 19, 24),
  (1, 21, 20, 22),
  (1, 21, 20, 23),
  (1, 21, 20, 24),
  (2, 1640405, 0, 0),
  (2, 3145637, 0, 0),
  (2, 3022773, 0, 0),
  (2, 516525, 0, 0),
  (2, 2097085, 0, 0),
  (2, 2493357, 0, 0),
  (2, 2499501, 0, 0),
  (2, 2505133, 0, 0)
]

def keysAtPart36 : Array (Key) := #[
  (2, 3213269, 0, 0),
  (2, 18882453, 0, 0),
  (2, 19005365, 0, 0),
  (2, 20971325, 0, 0),
  (2, 386, 0, 0),
  (2, 19791781, 0, 0),
  (2, 3000245, 0, 0),
  (2, 19791789, 0, 0),
  (2, 19931093, 0, 0),
  (2, 17309589, 0, 0),
  (2, 16850837, 0, 0),
  (2, 16899989, 0, 0),
  (2, 258, 0, 0),
  (2, 4194108, 0, 0),
  (2, 17563549, 0, 0),
  (2, 1048476, 0, 0),
  (2, 3147701, 0, 0),
  (2, 3018637, 0, 0),
  (2, 2232237, 0, 0),
  (2, 3015596, 0, 0)
]

def keysAtPart37 : Array (Key) := #[
  (2, 4030453, 0, 0),
  (2, 4005877, 0, 0),
  (2, 2916277, 0, 0),
  (2, 20054461, 0, 0),
  (2, 17561997, 0, 0),
  (2, 3669925, 0, 0),
  (2, 3276709, 0, 0),
  (2, 17856437, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 380 then (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))))) else (if i < 280 then (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0)))) else (if i < 320 then (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0)) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0)))))) else (if i < 560 then (if i < 460 then (if i < 420 then (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0)) else (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else keysAtPart22[i-440]?.getD (3,0,0,0))) else (if i < 500 then (if i < 480 then keysAtPart23[i-460]?.getD (3,0,0,0) else keysAtPart24[i-480]?.getD (3,0,0,0)) else (if i < 520 then keysAtPart25[i-500]?.getD (3,0,0,0) else (if i < 540 then keysAtPart26[i-520]?.getD (3,0,0,0) else keysAtPart27[i-540]?.getD (3,0,0,0))))) else (if i < 660 then (if i < 600 then (if i < 580 then keysAtPart28[i-560]?.getD (3,0,0,0) else keysAtPart29[i-580]?.getD (3,0,0,0)) else (if i < 620 then keysAtPart30[i-600]?.getD (3,0,0,0) else (if i < 640 then keysAtPart31[i-620]?.getD (3,0,0,0) else keysAtPart32[i-640]?.getD (3,0,0,0)))) else (if i < 700 then (if i < 680 then keysAtPart33[i-660]?.getD (3,0,0,0) else keysAtPart34[i-680]?.getD (3,0,0,0)) else (if i < 720 then keysAtPart35[i-700]?.getD (3,0,0,0) else (if i < 740 then keysAtPart36[i-720]?.getD (3,0,0,0) else keysAtPart37[i-740]?.getD (3,0,0,0)))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(394, 803), (407, 813), (416, 835), (422, 841), (426, 845), (427, 847), (725, 0)],
  [(561, 951), (584, 955), (607, 965), (621, 967), (633, 969), (645, 971), (648, 973), (665, 993), (722, 0)],
  [(569, 953), (594, 963), (664, 995), (665, 997), (737, 0)],
  [(546, 951), (563, 955), (564, 965), (565, 967), (566, 969), (567, 971), (568, 991), (569, 993), (736, 0)],
  [(751, 953), (717, 60), (737, 88), (33, 0)],
  [(560, 951), (583, 955), (606, 965), (620, 967), (632, 969), (644, 971), (662, 991), (664, 993), (736, 0)],
  [(111, 151), (126, 155), (130, 161), (142, 165), (145, 167), (148, 169), (151, 171), (154, 173), (157, 175), (160, 187), (163, 189), (166, 193), (714, 0)],
  [(109, 151), (114, 155), (115, 161), (116, 165), (117, 167), (118, 169), (119, 171), (120, 173), (121, 175), (122, 187), (123, 189), (124, 193), (714, 0)],
  [(5, 51), (20, 59), (24, 61), (35, 63), (37, 67), (38, 69), (39, 71), (40, 73), (41, 75), (42, 77), (43, 79), (44, 81), (45, 83), (46, 85), (47, 87), (48, 89), (49, 91), (50, 93), (51, 95), (52, 97), (53, 99), (724, 16), (0, 13), (1, 45), (2, 47), (723, 0)],
  [(756, 65), (9, 51), (28, 61), (56, 67), (70, 69), (80, 77), (81, 85), (82, 87), (83, 93), (718, 0)],
  [(113, 151), (128, 155), (132, 161), (144, 165), (147, 167), (150, 169), (153, 171), (156, 173), (159, 175), (162, 187), (165, 189), (168, 193), (714, 0)],
  [(753, 995), (756, 65), (757, 73), (592, 963), (623, 975), (624, 977), (625, 979), (626, 981), (627, 983), (633, 997), (634, 999), (717, 60), (752, 70), (27, 0)],
  [(753, 995), (756, 65), (757, 73), (749, 997), (759, 969), (717, 60), (27, 71), (33, 89), (752, 962), (750, 993), (548, 951), (571, 955), (590, 965), (591, 967), (593, 971), (736, 0)],
  [(555, 951), (578, 955), (601, 965), (615, 967), (627, 969), (639, 971), (658, 991), (659, 993), (736, 0)],
  [(761, 983), (611, 975), (612, 977), (613, 979), (614, 981), (622, 999), (760, 0)],
  [(551, 951), (574, 955), (597, 965), (611, 967), (623, 969), (635, 971), (649, 991), (650, 993), (736, 0)],
  [(112, 151), (127, 155), (131, 161), (143, 165), (146, 167), (149, 169), (152, 171), (155, 173), (158, 175), (161, 187), (164, 189), (167, 193), (714, 0)],
  [(754, 191), (755, 153), (756, 65), (757, 73), (758, 197), (764, 195), (31, 61), (84, 75), (87, 77), (90, 79), (93, 81), (96, 83), (100, 89), (102, 99), (727, 0)],
  [(761, 983), (763, 975), (575, 977), (576, 979), (577, 981), (585, 999), (760, 0)],
  [(562, 951), (585, 955), (608, 965), (622, 967), (634, 969), (646, 971), (663, 991), (666, 993), (736, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(761, 983), (763, 975), (767, 999), (598, 977), (599, 979), (600, 981), (760, 0)],
  [(552, 951), (575, 955), (598, 965), (612, 967), (624, 969), (636, 971), (651, 991), (652, 993), (736, 0)],
  [(761, 983), (763, 975), (767, 999), (769, 977), (637, 979), (638, 981), (760, 0)],
  [(553, 951), (576, 955), (599, 965), (613, 967), (625, 969), (637, 971), (653, 991), (654, 993), (736, 0)],
  [(761, 983), (763, 975), (767, 999), (769, 977), (771, 979), (759, 969), (762, 967), (766, 955), (760, 980), (554, 951), (656, 993), (736, 0)],
  [(110, 151), (125, 155), (129, 161), (133, 165), (134, 167), (135, 169), (136, 171), (137, 173), (138, 175), (139, 187), (140, 189), (141, 193), (714, 0)],
  [(756, 65), (757, 73), (738, 852), (430, 851), (440, 855), (441, 861), (442, 865), (443, 867), (444, 869), (445, 871), (450, 893), (726, 0)],
  [(431, 851), (451, 855), (461, 861), (472, 865), (473, 867), (474, 869), (475, 871), (476, 879), (477, 881), (478, 883), (479, 889), (480, 893), (726, 0)],
  [(768, 965), (770, 971), (772, 0)],
  [(761, 983), (763, 975), (767, 999), (769, 977), (771, 979), (558, 951), (581, 955), (604, 965), (618, 967), (630, 969), (642, 971), (647, 973), (655, 981), (661, 993), (722, 0)],
  [(756, 65), (757, 73), (775, 863), (440, 853), (452, 875), (453, 877), (457, 891), (458, 895), (459, 897), (460, 899), (738, 0)],
  [(775, 863), (438, 851), (470, 861), (487, 865), (495, 867), (505, 869), (515, 871), (520, 873), (544, 893), (740, 0)],
  [(775, 863), (778, 855), (779, 897), (774, 894), (437, 851), (469, 861), (486, 865), (494, 867), (504, 869), (514, 871), (543, 893), (726, 0)],
  [(436, 851), (457, 855), (468, 861), (485, 865), (493, 867), (503, 869), (513, 871), (527, 879), (531, 881), (534, 883), (538, 889), (542, 893), (726, 0)],
  [(775, 863), (781, 891), (726, 880), (741, 872), (518, 0)],
  [(777, 991), (781, 891), (776, 86), (32, 61), (78, 71), (780, 0)],
  [(756, 65), (757, 73), (783, 68), (26, 61), (72, 77), (75, 87), (719, 0)],
  [(777, 991), (557, 951), (580, 955), (603, 965), (617, 967), (629, 969), (641, 971), (660, 993), (736, 0)],
  [(777, 991), (548, 951), (571, 955), (590, 965), (591, 967), (592, 969), (593, 971), (594, 993), (736, 0)],
  [(761, 983), (763, 975), (767, 999), (769, 977), (771, 979), (657, 981), (749, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(781, 891), (459, 855), (522, 875), (525, 877), (530, 879), (537, 883), (541, 889), (779, 0)],
  [(279, 251), (295, 255), (296, 259), (297, 265), (298, 267), (299, 269), (300, 271), (301, 283), (302, 291), (720, 0)],
  [(292, 251), (310, 255), (325, 259), (334, 265), (343, 267), (352, 269), (361, 271), (374, 283), (380, 291), (720, 0)],
  [(756, 65), (757, 73), (789, 253), (790, 295), (719, 92), (23, 59), (76, 69), (79, 71), (107, 89), (108, 91), (716, 0)],
  [(756, 65), (757, 73), (10, 51), (29, 61), (57, 67), (71, 69), (84, 85), (85, 87), (86, 93), (717, 0)],
  [(293, 251), (311, 255), (326, 259), (335, 265), (344, 267), (353, 269), (362, 271), (375, 283), (381, 291), (720, 0)],
  [(294, 251), (312, 255), (327, 259), (336, 265), (345, 267), (354, 269), (363, 271), (376, 283), (382, 291), (720, 0)],
  [(777, 991), (792, 75), (793, 297), (794, 299), (776, 92), (34, 61), (89, 77), (92, 79), (95, 81), (98, 83), (791, 0)],
  [(756, 65), (757, 73), (792, 75), (795, 68), (26, 61), (72, 77), (76, 93), (719, 0)],
  [(751, 953), (753, 995), (756, 65), (757, 73), (763, 975), (767, 999), (769, 977), (771, 979), (775, 863), (777, 991), (781, 891), (785, 987), (786, 963), (787, 997), (788, 897), (789, 253), (790, 295), (792, 75), (793, 297), (744, 992), (559, 951), (582, 955), (605, 965), (619, 967), (747, 0)],
  [(491, 881), (496, 899), (783, 0)],
  [(489, 877), (798, 0)],
  [(799, 867), (783, 898), (778, 855), (471, 861), (488, 865), (506, 869), (516, 871), (545, 893), (726, 0)],
  [(798, 867), (800, 880), (455, 855), (465, 861), (483, 865), (500, 869), (510, 871), (532, 893), (782, 0)],
  [(748, 843), (756, 65), (767, 999), (777, 991), (384, 801), (396, 805), (400, 811), (403, 815), (404, 817), (405, 835), (406, 841), (408, 849), (743, 0)],
  [(395, 803), (408, 813), (419, 835), (425, 841), (428, 845), (429, 847), (725, 0)],
  [(777, 991), (547, 951), (570, 955), (586, 965), (587, 967), (588, 969), (589, 971), (736, 0)],
  [(777, 991), (556, 951), (579, 955), (602, 965), (616, 967), (628, 969), (640, 971), (736, 0)],
  [(748, 843), (756, 65), (767, 999), (777, 991), (803, 849), (549, 951), (572, 955), (595, 965), (609, 967), (743, 0)],
  [(748, 843), (751, 953), (753, 995), (756, 65), (757, 73), (767, 999), (775, 863), (777, 991), (781, 891), (785, 987), (786, 963), (787, 997), (788, 897), (792, 75), (803, 849), (804, 957), (805, 985), (806, 969), (744, 970), (550, 951), (573, 955), (596, 965), (610, 967), (743, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(794, 299), (289, 251), (308, 255), (323, 259), (332, 265), (341, 267), (350, 269), (359, 271), (366, 273), (371, 275), (378, 291), (728, 0)],
  [(794, 299), (286, 251), (305, 255), (320, 259), (329, 265), (338, 267), (347, 269), (356, 271), (364, 273), (368, 275), (372, 291), (728, 0)],
  [(284, 251), (304, 255), (319, 259), (328, 265), (337, 267), (346, 269), (355, 271), (365, 283), (367, 291), (720, 0)],
  [(333, 265), (351, 269), (360, 271), (720, 0)],
  [(314, 265), (317, 271), (720, 0)],
  [(430, 851), (440, 855), (441, 861), (442, 865), (443, 867), (444, 869), (445, 871), (446, 879), (447, 881), (448, 883), (449, 889), (450, 893), (726, 0)],
  [(794, 299), (810, 273), (288, 251), (307, 255), (322, 259), (331, 265), (340, 267), (349, 269), (358, 271), (370, 275), (377, 291), (728, 0)],
  [(803, 849), (388, 803), (396, 813), (397, 841), (398, 845), (399, 847), (713, 0)],
  [(803, 849), (391, 803), (404, 813), (412, 841), (413, 845), (414, 847), (713, 0)],
  [(808, 287), (809, 281), (810, 273), (813, 853), (814, 285), (815, 805), (816, 817), (797, 970), (807, 992), (643, 0)],
  [(437, 851), (458, 855), (469, 861), (486, 865), (494, 867), (504, 869), (514, 871), (529, 879), (533, 881), (536, 883), (540, 889), (543, 893), (726, 0)],
  [(803, 849), (390, 803), (403, 813), (409, 841), (410, 845), (411, 847), (713, 0)],
  [(756, 65), (757, 73), (12, 51), (30, 61), (59, 67), (73, 69), (90, 85), (91, 87), (92, 93), (717, 0)],
  [(756, 65), (757, 73), (777, 991), (792, 75), (776, 68), (26, 61), (72, 77), (719, 0)],
  [(803, 849), (383, 803), (384, 813), (385, 841), (386, 845), (387, 847), (713, 0)],
  [(813, 853), (815, 805), (816, 817), (818, 895), (819, 815), (820, 79), (822, 801), (402, 811), (418, 835), (821, 86), (22, 59), (32, 61), (88, 77), (94, 81), (97, 83), (103, 89), (104, 91), (106, 99), (807, 992), (817, 968), (631, 0)],
  [(763, 975), (767, 999), (769, 977), (771, 979), (777, 991), (789, 253), (790, 295), (793, 297), (808, 287), (809, 281), (810, 273), (814, 285), (559, 951), (582, 955), (605, 965), (619, 967), (631, 969), (643, 971), (747, 0)],
  [(748, 843), (751, 953), (753, 995), (756, 65), (757, 73), (767, 999), (775, 863), (777, 991), (781, 891), (785, 987), (786, 963), (787, 997), (788, 897), (792, 75), (803, 849), (813, 853), (815, 805), (816, 817), (818, 895), (819, 815), (820, 79), (822, 801), (821, 86), (823, 847), (824, 993), (22, 59), (32, 61), (88, 77), (94, 81), (97, 83), (103, 89), (104, 91), (106, 99), (744, 970), (804, 957), (805, 985), (550, 951), (573, 955), (596, 965), (610, 967), (802, 813), (713, 802), (389, 811), (392, 835), (743, 0)],
  [(748, 843), (756, 65), (767, 999), (777, 991), (803, 849), (815, 805), (816, 817), (819, 815), (822, 801), (821, 86), (823, 847), (824, 993), (825, 968), (22, 59), (32, 61), (104, 91), (106, 99), (549, 951), (572, 955), (588, 957), (595, 965), (609, 967), (628, 985), (802, 813), (713, 802), (389, 811), (392, 835), (743, 0)],
  [(794, 299), (810, 273), (287, 251), (306, 255), (321, 259), (330, 265), (339, 267), (348, 269), (357, 271), (369, 275), (373, 291), (728, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(813, 853), (815, 805), (816, 817), (818, 895), (819, 815), (820, 79), (822, 801), (827, 283), (821, 86), (824, 993), (826, 844), (22, 59), (32, 61), (88, 77), (94, 81), (97, 83), (103, 89), (104, 91), (106, 99), (401, 811), (417, 835), (807, 0)],
  [(792, 75), (462, 875), (463, 877), (464, 879), (465, 881), (466, 883), (467, 889), (471, 899), (784, 0)],
  [(792, 75), (497, 875), (498, 877), (499, 879), (500, 881), (501, 883), (502, 889), (506, 899), (784, 0)],
  [(792, 75), (521, 875), (524, 877), (528, 879), (532, 881), (535, 883), (539, 889), (545, 899), (784, 0)],
  [(821, 86), (829, 861), (830, 869), (831, 893), (32, 61), (75, 69), (78, 71), (799, 867), (801, 876), (453, 855), (481, 865), (508, 871), (782, 0)],
  [(756, 65), (757, 73), (775, 863), (781, 891), (788, 897), (813, 853), (818, 895), (821, 86), (832, 850), (32, 61), (75, 69), (78, 71), (432, 877), (434, 881), (439, 899), (738, 0)],
  [(775, 863), (781, 891), (829, 861), (830, 869), (831, 893), (833, 878), (433, 851), (454, 855), (482, 865), (490, 867), (509, 871), (517, 873), (741, 0)],
  [(829, 861), (830, 869), (831, 893), (834, 882), (435, 851), (456, 855), (484, 865), (492, 867), (511, 871), (519, 873), (523, 877), (526, 879), (742, 0)],
  [(180, 203), (195, 207), (196, 213), (197, 227), (198, 229), (199, 231), (200, 233), (201, 235), (202, 237), (203, 239), (204, 245), (205, 247), (721, 0)],
  [(721, 238), (729, 242), (273, 0)],
  [(803, 849), (836, 205), (393, 803), (406, 813), (421, 839), (423, 845), (424, 847), (745, 0)],
  [(827, 283), (290, 251), (309, 255), (324, 259), (342, 267), (379, 291), (811, 0)],
  [(827, 283), (280, 251), (303, 255), (313, 259), (315, 267), (316, 269), (318, 291), (812, 0)],
  [(756, 65), (757, 73), (792, 75), (820, 79), (6, 51), (21, 59), (25, 61), (36, 63), (54, 69), (55, 71), (58, 77), (60, 81), (61, 83), (62, 85), (63, 87), (64, 89), (65, 91), (66, 93), (67, 95), (68, 97), (69, 99), (732, 0)],
  [(756, 65), (789, 253), (790, 295), (793, 297), (794, 299), (810, 273), (820, 79), (839, 289), (841, 67), (796, 250), (821, 92), (281, 259), (282, 269), (283, 271), (285, 275), (291, 291), (34, 61), (89, 77), (95, 81), (98, 83), (715, 0)],
  [(756, 65), (757, 73), (792, 75), (820, 79), (841, 67), (170, 201), (209, 249), (842, 50), (3, 59), (7, 69), (8, 71), (11, 77), (13, 81), (14, 83), (17, 89), (735, 0)],
  [(194, 203), (209, 207), (222, 213), (247, 227), (253, 229), (260, 231), (266, 233), (270, 235), (272, 237), (274, 239), (277, 245), (278, 247), (721, 0)],
  [(172, 227), (173, 229), (174, 231), (175, 233), (176, 235), (837, 0)],
  [(756, 65), (757, 73), (792, 75), (820, 79), (841, 67), (844, 249), (842, 50), (845, 201), (3, 59), (7, 69), (8, 71), (11, 77), (13, 81), (14, 83), (17, 89), (735, 242), (244, 227), (250, 229), (257, 231), (263, 233), (267, 235), (837, 0)],
  [(756, 65), (757, 73), (792, 75), (820, 79), (841, 67), (844, 249), (842, 50), (846, 236), (3, 59), (7, 69), (8, 71), (11, 77), (13, 81), (14, 83), (17, 89), (177, 201), (271, 243), (735, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(792, 75), (841, 67), (847, 84), (15, 51), (74, 69), (77, 71), (87, 77), (101, 93), (773, 163), (765, 0)],
  [(841, 67), (507, 875), (512, 889), (835, 0)],
  [(803, 849), (836, 205), (177, 201), (223, 215), (226, 217), (229, 219), (232, 221), (235, 223), (238, 225), (243, 227), (249, 229), (255, 231), (261, 233), (271, 243), (746, 0)],
  [(756, 65), (757, 73), (792, 75), (820, 79), (839, 289), (840, 257), (841, 67), (16, 51), (22, 59), (75, 69), (78, 71), (88, 77), (94, 81), (97, 83), (99, 85), (103, 89), (105, 93), (106, 99), (829, 861), (830, 869), (831, 893), (849, 871), (828, 840), (393, 803), (406, 813), (415, 835), (420, 837), (421, 839), (423, 845), (424, 847), (850, 237), (734, 242), (208, 207), (244, 227), (250, 229), (257, 231), (263, 233), (267, 235), (837, 0)],
  [(792, 75), (841, 67), (851, 87), (848, 206), (208, 243), (843, 84), (15, 51), (74, 69), (77, 71), (87, 77), (101, 93), (773, 163), (765, 0)],
  [(792, 75), (841, 67), (15, 51), (74, 69), (77, 71), (87, 77), (99, 87), (101, 93), (773, 163), (765, 0)],
  [(803, 849), (836, 205), (178, 201), (224, 215), (227, 217), (230, 219), (233, 221), (236, 223), (239, 225), (245, 227), (251, 229), (258, 231), (264, 233), (275, 243), (746, 0)],
  [(191, 203), (220, 213), (268, 245), (269, 247), (852, 0)],
  [(839, 289), (840, 257), (841, 67), (853, 85), (842, 86), (105, 93), (829, 861), (830, 869), (831, 893), (849, 871), (828, 0)],
  [(678, 1055), (682, 1059), (693, 1065), (696, 1067), (699, 1069), (702, 1071), (705, 1083), (708, 1089), (711, 1091), (712, 0)],
  [(757, 73), (792, 75), (820, 79), (841, 67), (853, 85), (857, 1099), (673, 1053), (689, 1065), (703, 1095), (704, 1097), (733, 0)],
  [(667, 1055), (668, 1059), (669, 1065), (670, 1067), (671, 1069), (672, 1071), (673, 1083), (674, 1089), (675, 1091), (712, 0)],
  [(757, 73), (792, 75), (820, 79), (841, 67), (853, 85), (857, 1099), (859, 1053), (679, 1065), (680, 1095), (681, 1097), (842, 50), (3, 59), (4, 61), (7, 69), (8, 71), (11, 77), (13, 81), (14, 83), (17, 89), (18, 91), (19, 93), (733, 0)],
  [(677, 1055), (681, 1059), (692, 1065), (695, 1067), (698, 1069), (701, 1071), (704, 1083), (707, 1089), (710, 1091), (712, 0)],
  [(757, 73), (792, 75), (820, 79), (841, 67), (853, 85), (857, 1099), (859, 1053), (861, 1097), (842, 50), (3, 59), (4, 61), (7, 69), (8, 71), (11, 77), (13, 81), (14, 83), (17, 89), (18, 91), (19, 93), (733, 0)],
  [(855, 235), (190, 203), (207, 207), (219, 213), (242, 227), (248, 229), (254, 231), (261, 237), (262, 239), (263, 243), (264, 245), (265, 247), (730, 0)],
  [(855, 235), (863, 233), (169, 201), (181, 215), (182, 217), (183, 219), (184, 221), (185, 223), (186, 225), (187, 227), (188, 229), (189, 231), (192, 237), (193, 243), (838, 0)],
  [(855, 235), (189, 203), (206, 207), (218, 213), (241, 227), (255, 237), (256, 239), (257, 243), (258, 245), (259, 247), (731, 0)],
  [(3, 59), (4, 61), (7, 69), (8, 71), (11, 77), (13, 81), (14, 83), (16, 87), (17, 89), (18, 91), (19, 93), (860, 1059), (862, 1094), (858, 1083), (676, 1055), (694, 1067), (697, 1069), (700, 1071), (706, 1089), (709, 1091), (712, 0)],
  [(676, 1055), (680, 1059), (691, 1065), (694, 1067), (697, 1069), (700, 1071), (703, 1083), (706, 1089), (709, 1091), (712, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(803, 849), (836, 205), (863, 233), (865, 231), (171, 201), (210, 215), (211, 217), (212, 219), (213, 221), (214, 223), (215, 225), (216, 227), (217, 229), (221, 243), (746, 0)],
  [(803, 849), (836, 205), (855, 235), (863, 233), (865, 231), (393, 803), (406, 813), (415, 835), (420, 837), (421, 839), (423, 845), (424, 847), (864, 203), (850, 237), (854, 245), (868, 213), (852, 246), (179, 201), (225, 215), (228, 217), (231, 219), (234, 221), (237, 223), (240, 225), (246, 227), (252, 229), (276, 243), (745, 0)],
  [(756, 65), (841, 67), (853, 85), (857, 1099), (859, 1053), (861, 1097), (867, 1095), (869, 841), (856, 50), (3, 59), (4, 61), (7, 69), (8, 71), (11, 77), (13, 81), (14, 83), (16, 87), (17, 89), (18, 91), (19, 93), (866, 1064), (860, 1059), (858, 1083), (683, 1071), (684, 1073), (685, 1075), (686, 1077), (687, 1079), (688, 1081), (690, 1091), (739, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 808 then (if i < 768 then hintsAtPart0[i-748]?.getD [] else (if i < 788 then hintsAtPart1[i-768]?.getD [] else hintsAtPart2[i-788]?.getD [])) else (if i < 848 then (if i < 828 then hintsAtPart3[i-808]?.getD [] else hintsAtPart4[i-828]?.getD []) else (if i < 868 then hintsAtPart5[i-848]?.getD [] else hintsAtPart6[i-868]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (748+i)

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
theorem allSeedsChunk736 : (List.range' 736 12).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 748) : testSeed i = true := by
  have partition : List.range 748 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 16) ++ (List.range' 624 16) ++ (List.range' 640 16) ++ (List.range' 656 16) ++ (List.range' 672 16) ++ (List.range' 688 16) ++ (List.range' 704 16) ++ (List.range' 720 16) ++ (List.range' 736 12) := by decide +kernel
  have all : (List.range 748).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576, allSeedsChunk592, allSeedsChunk608, allSeedsChunk624, allSeedsChunk640, allSeedsChunk656, allSeedsChunk672, allSeedsChunk688, allSeedsChunk704, allSeedsChunk720, allSeedsChunk736]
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
theorem allRupChunk120 : (List.range' 120 3).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 123) : testRup i = true := by
  have partition : List.range 123 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 3) := by decide +kernel
  have all : (List.range 123).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 748 870 allSeeds
  · intro j lo hi
    have check := allRup (j-748) (by omega)
    have e : 748+(j-748) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_31139_aux

theorem PEqualNP.Outside.L_lib_31139 :
    let N : List (List ℕ) := [[1, 7], [2, 3], [3, 9], [4, 17], [5, 20], [6, 21], [0, 22], [1, 8], [1, 2], [3, 10], [4, 11], [3, 12], [4, 13], [3, 14], [4, 15], [3, 16], [3, 4], [4, 18], [5, 19], [4, 5], [5, 6], [0, 6], [0, 23], [1, 24], [0, 1]]
    ∀ M : List (List ℕ), M.length = 25 →
      (∀ v : ℕ, v < 25 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 25 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 22 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_31139_aux.verified M hM
