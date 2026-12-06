import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30690_aux
def base : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [4, 15], [5, 16], [17, 18], [7, 8], [8, 19], [20, 21], [0, 10], [0, 22], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7, 18], [6, 7], [8, 9], [9, 10, 21], [9, 10], [0, 1]]
def n : ℕ := 23
def s : ℕ := 11
def t : ℕ := 21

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
  [93, 95],
  [93, 101],
  [93, 105],
  [93, 109],
  [93, 113],
  [93, 119],
  [93, 137],
  [95, 103],
  [95, 107],
  [95, 111],
  [95, 115],
  [95, 117],
  [95, 123],
  [95, 125],
  [95, 127],
  [95, 129],
  [95, 131],
  [95, 133],
  [95, 135],
  [101, 103]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [101, 107],
  [101, 109],
  [101, 111],
  [101, 115],
  [101, 117],
  [101, 119],
  [101, 123],
  [101, 127],
  [101, 129],
  [101, 131],
  [101, 133],
  [101, 135],
  [103, 105],
  [103, 109],
  [103, 113],
  [103, 119],
  [103, 125],
  [103, 137],
  [105, 107],
  [105, 109]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [105, 111],
  [105, 115],
  [105, 117],
  [105, 119],
  [105, 123],
  [105, 125],
  [105, 127],
  [105, 129],
  [105, 131],
  [105, 133],
  [105, 135],
  [107, 109],
  [107, 113],
  [107, 119],
  [107, 125],
  [107, 137],
  [109, 111],
  [109, 115],
  [109, 117],
  [109, 119]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [109, 123],
  [109, 125],
  [109, 127],
  [109, 129],
  [109, 131],
  [109, 133],
  [109, 135],
  [111, 113],
  [111, 119],
  [111, 125],
  [111, 137],
  [113, 115],
  [113, 117],
  [113, 123],
  [113, 125],
  [113, 127],
  [113, 129],
  [113, 131],
  [113, 133],
  [113, 135]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [115, 119],
  [115, 123],
  [115, 125],
  [115, 135],
  [115, 137],
  [117, 119],
  [117, 137],
  [119, 123],
  [119, 125],
  [119, 127],
  [119, 129],
  [119, 131],
  [119, 133],
  [119, 135],
  [123, 125],
  [123, 133],
  [123, 137],
  [125, 127],
  [125, 129],
  [125, 131]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [125, 133],
  [125, 135],
  [125, 137],
  [127, 137],
  [129, 137],
  [131, 137],
  [133, 135],
  [133, 137],
  [135, 137],
  [139, 149],
  [139, 153],
  [139, 173],
  [139, 177],
  [143, 149],
  [143, 153],
  [143, 157],
  [143, 173],
  [143, 177],
  [143, 181],
  [149, 163]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [149, 167],
  [149, 181],
  [151, 167],
  [153, 157],
  [153, 163],
  [153, 167],
  [153, 181],
  [155, 167],
  [157, 161],
  [157, 167],
  [161, 181],
  [163, 173],
  [163, 177],
  [167, 171],
  [167, 173],
  [167, 175],
  [167, 177],
  [167, 179],
  [167, 181],
  [171, 173]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [173, 175],
  [185, 187],
  [185, 191],
  [185, 197],
  [185, 201],
  [185, 205],
  [185, 211],
  [185, 215],
  [185, 229],
  [187, 189],
  [187, 199],
  [187, 203],
  [187, 207],
  [187, 209],
  [187, 213],
  [187, 215],
  [187, 219],
  [187, 221],
  [187, 223],
  [187, 225]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [187, 227],
  [189, 191],
  [189, 197],
  [189, 201],
  [189, 205],
  [189, 211],
  [189, 215],
  [189, 221],
  [189, 229],
  [191, 197],
  [191, 199],
  [191, 201],
  [191, 203],
  [191, 207],
  [191, 209],
  [191, 211],
  [191, 213],
  [191, 215],
  [191, 219],
  [191, 221]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [191, 223],
  [191, 225],
  [191, 227],
  [191, 229],
  [197, 199],
  [197, 203],
  [197, 207],
  [197, 209],
  [197, 213],
  [197, 215],
  [197, 219],
  [197, 221],
  [197, 223],
  [197, 225],
  [197, 227],
  [199, 201],
  [199, 205],
  [199, 211],
  [199, 215],
  [199, 221]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [199, 229],
  [201, 203],
  [201, 207],
  [201, 209],
  [201, 213],
  [201, 215],
  [201, 219],
  [201, 221],
  [201, 223],
  [201, 225],
  [201, 227],
  [203, 205],
  [203, 211],
  [203, 215],
  [203, 221],
  [203, 225],
  [203, 229],
  [205, 207],
  [205, 209],
  [205, 213]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [205, 215],
  [205, 219],
  [205, 221],
  [205, 223],
  [205, 225],
  [205, 227],
  [207, 209],
  [207, 211],
  [207, 213],
  [207, 215],
  [207, 221],
  [207, 227],
  [207, 229],
  [209, 211],
  [209, 215],
  [209, 229],
  [211, 213],
  [211, 215],
  [211, 219],
  [211, 221]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [211, 223],
  [211, 225],
  [211, 227],
  [213, 229],
  [215, 219],
  [215, 221],
  [215, 223],
  [215, 225],
  [215, 227],
  [215, 229],
  [219, 221],
  [219, 225],
  [219, 227],
  [219, 229],
  [221, 223],
  [221, 225],
  [221, 227],
  [221, 229],
  [223, 229],
  [225, 227]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [225, 229],
  [227, 229],
  [279, 295],
  [279, 299],
  [279, 315],
  [279, 317],
  [279, 319],
  [283, 295],
  [283, 299],
  [283, 315],
  [283, 317],
  [283, 319],
  [287, 295],
  [287, 299],
  [287, 315],
  [287, 317],
  [287, 319],
  [295, 297],
  [295, 303],
  [295, 307]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [295, 313],
  [295, 317],
  [295, 321],
  [297, 299],
  [297, 315],
  [297, 317],
  [297, 319],
  [299, 303],
  [299, 307],
  [299, 311],
  [299, 313],
  [299, 319],
  [299, 321],
  [303, 315],
  [303, 317],
  [303, 319],
  [307, 315],
  [307, 317],
  [307, 319],
  [311, 315]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [311, 317],
  [313, 315],
  [313, 317],
  [313, 319],
  [315, 319],
  [315, 321],
  [317, 319],
  [317, 321],
  [319, 321],
  [417, 419],
  [417, 423],
  [417, 427],
  [417, 431],
  [417, 443],
  [417, 447],
  [417, 457],
  [419, 423],
  [419, 427],
  [419, 431],
  [419, 437]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [419, 439],
  [419, 443],
  [419, 447],
  [419, 449],
  [419, 455],
  [419, 457],
  [419, 459],
  [421, 423],
  [421, 427],
  [421, 431],
  [421, 447],
  [421, 449],
  [423, 427],
  [423, 431],
  [423, 437],
  [423, 439],
  [423, 441],
  [423, 443],
  [423, 447],
  [423, 449]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [423, 451],
  [423, 455],
  [423, 457],
  [423, 459],
  [425, 431],
  [427, 431],
  [427, 437],
  [427, 439],
  [427, 441],
  [427, 443],
  [427, 445],
  [427, 449],
  [427, 455],
  [427, 459],
  [431, 437],
  [431, 439],
  [431, 441],
  [431, 443],
  [431, 445],
  [431, 447]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [431, 449],
  [431, 451],
  [431, 455],
  [431, 459],
  [437, 439],
  [437, 443],
  [437, 447],
  [437, 449],
  [437, 457],
  [437, 459],
  [439, 443],
  [439, 447],
  [439, 449],
  [439, 455],
  [441, 443],
  [441, 447],
  [441, 449],
  [443, 447],
  [443, 449],
  [443, 455]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [443, 457],
  [443, 459],
  [445, 447],
  [445, 449],
  [447, 455],
  [447, 457],
  [447, 459],
  [449, 459],
  [455, 457],
  [559, 561],
  [559, 565],
  [559, 569],
  [559, 573],
  [559, 585],
  [559, 597],
  [561, 563],
  [561, 565],
  [561, 567],
  [561, 569],
  [561, 571]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [561, 573],
  [561, 575],
  [561, 579],
  [561, 581],
  [561, 583],
  [561, 587],
  [561, 589],
  [561, 591],
  [561, 593],
  [561, 595],
  [561, 597],
  [563, 565],
  [563, 569],
  [563, 573],
  [563, 585],
  [563, 597],
  [565, 567],
  [565, 569],
  [565, 571],
  [565, 573]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [565, 575],
  [565, 579],
  [565, 581],
  [565, 583],
  [565, 585],
  [565, 587],
  [565, 589],
  [565, 591],
  [565, 593],
  [565, 595],
  [565, 597],
  [567, 569],
  [567, 573],
  [567, 575],
  [567, 585],
  [567, 593],
  [567, 597],
  [569, 571],
  [569, 579],
  [569, 581]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [569, 583],
  [569, 585],
  [569, 587],
  [569, 589],
  [569, 591],
  [569, 593],
  [569, 595],
  [569, 597],
  [571, 573],
  [571, 585],
  [571, 597],
  [573, 579],
  [573, 581],
  [573, 583],
  [573, 585],
  [573, 587],
  [573, 589],
  [573, 591],
  [573, 593],
  [573, 595]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [575, 579],
  [575, 585],
  [575, 587],
  [575, 589],
  [575, 591],
  [575, 595],
  [579, 581],
  [579, 585],
  [579, 587],
  [579, 589],
  [579, 593],
  [579, 595],
  [579, 597],
  [581, 585],
  [581, 587],
  [581, 589],
  [581, 593],
  [581, 595],
  [581, 597],
  [583, 585]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [583, 597],
  [585, 587],
  [585, 589],
  [585, 591],
  [585, 593],
  [585, 595],
  [585, 597],
  [587, 593],
  [587, 597],
  [589, 593],
  [589, 597],
  [591, 593],
  [591, 597],
  [593, 595],
  [593, 597],
  [595, 597],
  [645, 647],
  [645, 657],
  [645, 661],
  [645, 665]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [645, 671],
  [645, 679],
  [645, 685],
  [645, 687],
  [645, 689],
  [647, 655],
  [647, 657],
  [647, 659],
  [647, 663],
  [647, 667],
  [647, 669],
  [647, 675],
  [647, 677],
  [647, 679],
  [647, 681],
  [647, 683],
  [655, 657],
  [655, 661],
  [655, 665],
  [655, 667]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [655, 671],
  [655, 677],
  [655, 687],
  [655, 689],
  [657, 659],
  [657, 661],
  [657, 663],
  [657, 665],
  [657, 667],
  [657, 669],
  [657, 671],
  [657, 675],
  [657, 677],
  [657, 681],
  [657, 683],
  [657, 685],
  [657, 687],
  [657, 689],
  [659, 661],
  [659, 665]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [659, 667],
  [659, 671],
  [659, 677],
  [659, 687],
  [659, 689],
  [661, 663],
  [661, 667],
  [661, 669],
  [661, 671],
  [661, 675],
  [661, 677],
  [661, 679],
  [661, 681],
  [661, 683],
  [661, 685],
  [663, 665],
  [663, 671],
  [663, 685],
  [663, 687],
  [663, 689]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [665, 667],
  [665, 669],
  [665, 675],
  [665, 677],
  [665, 679],
  [665, 681],
  [665, 683],
  [667, 671],
  [667, 675],
  [667, 677],
  [667, 679],
  [667, 681],
  [667, 683],
  [667, 687],
  [667, 689],
  [669, 671],
  [669, 675],
  [669, 677],
  [669, 679],
  [669, 683]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [669, 687],
  [669, 689],
  [671, 675],
  [671, 677],
  [671, 679],
  [671, 681],
  [671, 683],
  [671, 685],
  [675, 685],
  [675, 687],
  [675, 689],
  [677, 679],
  [677, 681],
  [677, 683],
  [677, 685],
  [677, 687],
  [677, 689],
  [679, 685],
  [679, 687],
  [679, 689]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [681, 687],
  [681, 689],
  [683, 687],
  [683, 689],
  [737, 739],
  [737, 743],
  [737, 753],
  [737, 757],
  [737, 763],
  [737, 767],
  [737, 781],
  [739, 741],
  [739, 743],
  [739, 751],
  [739, 755],
  [739, 759],
  [739, 761],
  [739, 763],
  [739, 771],
  [739, 773]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [739, 775],
  [741, 743],
  [741, 751],
  [741, 753],
  [741, 757],
  [741, 759],
  [741, 763],
  [741, 767],
  [741, 771],
  [741, 773],
  [741, 775],
  [741, 777],
  [741, 781],
  [743, 751],
  [743, 755],
  [743, 759],
  [743, 761],
  [743, 765],
  [743, 767],
  [743, 771]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [743, 773],
  [743, 775],
  [743, 779],
  [751, 753],
  [751, 757],
  [751, 761],
  [751, 763],
  [751, 767],
  [751, 781],
  [753, 755],
  [753, 759],
  [753, 761],
  [753, 771],
  [753, 773],
  [753, 775],
  [755, 757],
  [755, 763],
  [755, 767],
  [755, 781],
  [757, 759]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [757, 761],
  [757, 771],
  [757, 773],
  [757, 775],
  [759, 761],
  [759, 763],
  [759, 767],
  [759, 771],
  [759, 779],
  [759, 781],
  [761, 763],
  [761, 767],
  [761, 771],
  [761, 773],
  [761, 775],
  [761, 777],
  [761, 781],
  [763, 765],
  [763, 771],
  [763, 773]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [763, 775],
  [763, 779],
  [765, 767],
  [767, 771],
  [767, 773],
  [767, 775],
  [767, 779],
  [771, 773],
  [771, 775],
  [771, 777],
  [771, 781],
  [773, 779],
  [773, 781],
  [775, 781],
  [777, 779],
  [94, 100, 104, 108, 112, 118, 122, 124, 134, 136],
  [186, 190, 196, 200, 204, 210, 214, 220, 226, 228],
  [278, 282, 286, 296, 298, 302, 306, 312, 314, 316, 320],
  [418, 422, 426, 430, 436, 438, 442, 446, 448, 454],
  [560, 564, 568, 572, 574, 578, 580, 584, 592, 596]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [738, 742, 750, 752, 756, 758, 762, 766, 770, 772, 774, 776, 780],
  [646, 654, 656, 658, 660, 664, 670, 674, 676, 678, 680, 682, 686, 688],
  [418, 422, 426, 430, 436, 442, 446, 448, 454],
  [418, 422, 426, 430, 438, 442, 446, 456],
  [422, 426, 430, 438, 442, 446, 456, 458, 558, 562, 566, 570, 574, 578, 582, 586, 588, 590, 592],
  [190, 198, 202, 214, 218, 220, 222, 226, 416, 418, 422, 426, 430, 436, 438, 440, 442, 454, 458],
  [186, 190, 196, 200, 204, 206, 210, 214, 218, 220, 224, 228],
  [560, 564, 568, 572, 574, 580, 584, 586, 592, 596],
  [186, 190, 196, 200, 204, 206, 210, 214, 218, 224, 228],
  [92, 100, 102, 104, 106, 110, 114, 116, 118, 122, 124, 126, 128, 130, 568, 572, 592, 594, 596],
  [94, 100, 104, 108, 112, 114, 118, 124, 132, 136],
  [196, 198, 200, 202, 218, 220, 222, 224, 226, 416, 418, 420, 422, 436, 438, 440, 442, 444, 458],
  [148, 152, 156, 172, 176, 180, 416, 418, 420, 426, 430, 436, 438, 440, 442, 446, 450, 454, 458],
  [138, 142, 148, 152, 156, 162, 166, 170, 174, 176, 180],
  [560, 564, 568, 572, 580, 584, 588, 594, 596],
  [278, 282, 286, 296, 302, 306, 310, 312, 318, 320],
  [94, 100, 104, 108, 112, 114, 118, 128, 132, 136, 184, 188, 198, 202, 208, 214, 218, 222, 226],
  [94, 100, 104, 108, 112, 114, 118, 122, 132, 136, 184, 188, 198, 202, 208, 218, 220, 222, 226],
  [94, 100, 102, 106, 110, 114, 118, 122, 124, 126, 128, 130, 132, 418, 426, 430, 438, 456, 458],
  [148, 150, 152, 154, 156, 170, 172, 174, 176, 178, 180, 416, 418, 420, 436, 438, 440, 442, 458]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [294, 314, 316, 318, 416, 418, 420, 422, 424, 426, 436, 438, 440, 442, 444, 446, 448, 450, 458],
  [102, 106, 110, 118, 122, 128, 130, 134, 416, 418, 422, 426, 430, 436, 438, 446, 448, 454, 458],
  [184, 198, 202, 208, 214, 218, 220, 222, 226, 558, 560, 564, 568, 572, 574, 578, 580, 592, 596],
  [138, 142, 156, 162, 166, 180, 186, 190, 196, 198, 200, 204, 206, 210, 218, 220, 222, 224, 228],
  [142, 160, 166, 184, 186, 190, 196, 198, 200, 202, 204, 208, 210, 218, 220, 222, 224, 226, 228],
  [100, 102, 106, 110, 122, 126, 128, 130, 134, 416, 418, 426, 430, 436, 438, 440, 446, 454, 458],
  [436, 438, 454, 458, 558, 560, 562, 564, 566, 568, 570, 578, 580, 582, 584, 586, 588, 590, 594],
  [738, 742, 752, 756, 758, 762, 766, 772, 776, 780],
  [100, 102, 104, 106, 110, 122, 124, 126, 128, 130, 134, 416, 418, 430, 436, 438, 440, 454, 458],
  [430, 436, 438, 454, 558, 560, 562, 564, 566, 570, 578, 580, 582, 584, 586, 588, 590, 594, 596],
  [560, 568, 572, 580, 584, 592, 594, 596, 736, 742, 750, 754, 758, 760, 762, 766, 770, 772, 774],
  [568, 572, 578, 580, 592, 594, 596, 644, 654, 656, 658, 662, 666, 668, 674, 676, 678, 680, 682],
  [646, 656, 660, 664, 670, 676, 686, 688],
  [92, 102, 106, 110, 114, 116, 122, 126, 128, 130, 132, 560, 564, 568, 572, 578, 584, 594, 596],
  [738, 742, 752, 756, 762, 766, 770, 778, 780],
  [560, 568, 572, 578, 580, 584, 592, 594, 596, 736, 742, 750, 754, 758, 760, 766, 770, 772, 774],
  [564, 568, 572, 580, 586, 594, 596, 644, 654, 658, 662, 666, 668, 670, 674, 676, 680, 682, 684],
  [184, 188, 198, 202, 206, 208, 212, 214, 220, 222, 646, 656, 660, 664, 670, 678, 684, 686, 688],
  [426, 430, 438, 446, 448, 456, 558, 560, 562, 566, 570, 574, 578, 580, 582, 588, 590, 592, 596],
  [646, 660, 664, 666, 670, 676, 684, 688, 736, 740, 750, 754, 760, 764, 766, 770, 772, 774, 778]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [646, 660, 664, 666, 670, 674, 676, 684, 688, 736, 740, 750, 754, 760, 764, 770, 772, 774, 778],
  [439],
  [567, 596, 560, 578, 580, 584, 564],
  [591, 596, 560, 578, 580, 584, 564],
  [596, 594, 560, 578, 580, 584, 436, 430, 454, 562, 558, 582, 586, 588, 564],
  [594, 580, 454, 458, 560, 562, 564, 558, 578, 436, 582, 584, 586, 588, 430],
  [580, 588, 560, 578, 584, 454, 458, 562, 558, 436, 582, 586, 564, 430],
  [190, 196, 214, 198, 220, 226, 416, 418, 422, 426, 430, 436, 440, 442, 454, 458, 202, 200, 204, 210, 228],
  [196, 198, 202, 200, 220, 224, 226, 416, 418, 420, 422, 436, 440, 442, 444, 458, 214, 426, 430, 454, 204, 210, 228],
  [198, 200, 214, 220, 226, 416, 418, 422, 426, 430, 436, 440, 442, 454, 458, 202, 224, 420, 444, 204, 210, 228],
  [200, 228, 210, 214, 220, 226, 204, 416, 418, 422, 426, 430, 436, 440, 442, 454, 458, 202, 224, 420, 444],
  [227],
  [95, 100, 122, 106, 126, 134, 416, 418, 426, 430, 436, 440, 446, 454, 458],
  [101, 594, 596, 584, 560, 564, 568, 572, 578],
  [123],
  [135],
  [594, 568, 458, 560, 564, 578, 436, 584, 430, 106, 102, 110, 114, 126, 128, 130, 132, 92, 116, 454, 596],
  [568, 578, 560, 596, 564, 584, 458, 436, 430, 106, 102, 110, 114, 126, 128, 130, 132, 92, 116, 454],
  [578, 596, 458, 560, 564, 436, 584, 430, 454, 106, 102, 110, 114, 126, 128, 130, 132, 92, 116],
  [596, 560, 564, 584, 458, 436, 430, 454, 106, 102, 110, 114, 126, 128, 130, 132, 92, 116]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [560, 564, 458, 454, 436, 584, 430, 106, 102, 110, 114, 126, 128, 130, 132, 92, 116],
  [210, 218, 200, 204, 228, 196, 214, 224, 426, 422, 220, 418, 416, 430, 436, 440, 442, 454, 458, 420, 444],
  [218, 228, 94, 114, 118, 196, 200, 204, 214, 220, 224, 100, 426, 422, 418, 416, 430, 436, 440, 442, 454, 458, 420, 444],
  [228, 220, 204, 196, 214, 200, 94, 114, 118, 224, 100, 426, 422, 418, 416, 430, 436, 440, 442, 454, 458, 420, 444],
  [220, 204, 444, 200, 196, 224, 418, 416, 436, 440, 442, 420, 458, 422, 214, 94, 114, 118, 100, 426, 430, 454],
  [221, 214, 112, 100, 94, 118, 104, 132, 136, 108, 114],
  [205, 202, 112, 100, 94, 118, 132, 136, 104, 108, 220, 218, 114],
  [222, 198, 112, 100, 94, 118, 132, 136, 104, 108, 218, 114, 202, 426, 214, 418, 416, 430, 436, 440, 454, 458],
  [198, 202, 214, 418, 416, 430, 436, 440, 454, 458, 426, 200, 112, 100, 94, 118, 132, 136, 104, 108, 218, 114],
  [202, 218, 418, 416, 436, 440, 458, 214, 94, 114, 118, 100, 426, 430, 454, 112, 132, 136, 104, 108, 200],
  [203, 220, 200, 444, 418, 416, 436, 440, 442, 420, 458, 422, 214, 94, 114, 118, 100, 426, 430, 454],
  [214, 200, 418, 416, 436, 440, 458, 94, 114, 118, 100, 426, 430, 454, 112, 132, 136, 104, 108],
  [200, 108, 416, 436, 440, 458, 94, 114, 118, 100, 426, 430, 454, 112, 132, 136, 104, 418],
  [108, 104, 100, 94, 118, 132, 136, 112, 114, 426, 418, 416, 430, 436, 440, 454, 458],
  [104, 112, 416, 418, 430, 436, 440, 454, 458, 94, 118, 132, 136, 100, 114, 426],
  [105, 426, 132, 94, 114, 118, 418, 100, 430, 458, 416, 436, 440, 454],
  [113, 104, 100, 416, 418, 430, 436, 440, 454, 458],
  [426, 416, 100, 418, 430, 436, 440, 454, 458, 94, 118, 132, 114],
  [201, 218, 112, 100, 94, 118, 132, 136, 104, 108, 220, 114, 202],
  [223]
]

def rowsAtPart39 : Array (List ℕ) := #[
  [189],
  [209, 204, 200, 214, 196, 218, 224],
  [133, 118, 100, 104, 112, 94, 136],
  [417],
  [441, 430, 436, 418, 442, 422, 454],
  [203],
  [199],
  [427, 220, 442, 440, 218, 200, 418, 436, 224, 196, 422, 458],
  [421, 430, 436, 418, 442, 422, 426, 454],
  [431, 220, 442, 440, 218, 200, 418, 436, 224, 196, 422, 458],
  [220, 454, 418, 442, 422, 436, 224, 440, 218, 200, 196, 458],
  [455],
  [221],
  [436, 430, 418, 442, 422, 218, 196, 200, 224],
  [430, 422, 442, 418, 218, 196, 200, 224],
  [422, 442, 218, 200, 418, 224, 196],
  [115, 426, 446, 458, 418, 430, 436, 440],
  [127],
  [118, 100, 94, 418, 458, 436, 430, 440, 426, 114],
  [100, 94, 418, 436, 440, 458, 430, 426, 114]
]

def rowsAtPart40 : Array (List ℕ) := #[
  [661, 658, 594, 586, 572, 596, 568, 580, 564, 662, 666, 668, 670, 674, 676, 680, 682, 684],
  [667],
  [564, 572, 580, 568, 596, 662, 594, 658, 644, 654, 668, 670, 674, 676, 680, 682, 684],
  [423, 446, 560, 430, 426, 580, 562, 566, 570, 574, 578, 558, 582, 588, 590, 592, 596],
  [197, 218, 426, 422, 430, 418, 436, 440, 442, 458],
  [218, 224, 426, 430, 418, 436, 440, 442, 458, 422],
  [225],
  [219],
  [565, 574, 456, 430, 426, 448, 580, 560, 446, 578, 592, 596],
  [572, 568, 580, 578, 560, 564, 596, 592, 574, 214, 208, 184],
  [684, 654, 676, 564, 594, 572, 596, 568, 580, 586, 658, 662, 668, 674, 680, 682, 670],
  [654, 680, 594, 572, 596, 568, 580, 658, 578, 662, 668, 674, 676, 592, 682, 564, 586, 670],
  [655],
  [647, 594, 592, 572, 596, 568, 580, 578, 676],
  [659],
  [587, 564, 580, 578, 568, 596, 572, 592],
  [683, 686, 664, 670, 676, 646, 688],
  [661, 682, 594, 572, 596, 568, 580, 564, 670, 676, 586],
  [686, 688, 568, 580, 572, 578, 594, 676, 592, 564, 670, 664, 646, 596],
  [687, 594, 568, 580, 572, 578, 596, 676, 592, 564, 670]
]

def rowsAtPart41 : Array (List ℕ) := #[
  [681],
  [595],
  [665, 668, 580, 568, 572, 578, 676, 592, 682, 564, 596, 670],
  [668, 682, 580, 568, 572, 578, 676, 592, 596, 564, 670],
  [669],
  [593],
  [683],
  [449],
  [443, 565, 596, 580],
  [446, 426, 430, 565, 580, 596],
  [426, 430, 565, 580, 596],
  [299],
  [739, 766, 584, 572, 596, 568, 560, 750, 736, 758, 754, 580, 770, 772, 774],
  [760, 766, 670, 676, 684, 688, 660, 750, 736, 754, 740, 664, 770, 772, 774, 580, 578, 584, 572, 596, 568, 560, 758],
  [766, 740, 758, 770, 772, 774, 670, 676, 684, 688, 660, 736, 754, 750, 664, 580, 578, 584, 572, 596, 568, 560],
  [740, 754, 670, 674, 676, 684, 688, 660, 750, 736, 664, 770, 772, 774, 758, 580, 578, 584, 572, 596, 568, 560],
  [741],
  [761],
  [752, 756, 738, 762, 742, 770, 766, 780, 758, 772],
  [753, 770, 762, 596, 580, 560, 568, 572, 758, 584, 750, 742, 766, 772, 774]
]

def rowsAtPart42 : Array (List ℕ) := #[
  [781, 770, 762, 596, 580, 560, 568, 572, 758, 584, 750, 742, 766, 772, 774],
  [770, 750, 762, 596, 580, 560, 568, 572, 758, 584, 766, 742, 772, 774, 738],
  [771, 762, 738, 758, 766, 742, 772],
  [676, 572, 568, 580, 596, 578, 564],
  [197, 184, 574, 580, 568, 564, 572, 558, 578, 560, 596],
  [423, 562, 596, 580, 560, 566, 570, 574, 578, 558, 582, 588, 590],
  [214, 196, 580, 572, 568, 564, 596, 578, 560, 574, 184],
  [457, 200, 196],
  [419, 574, 560, 596, 580, 566, 570, 562, 578, 558, 582, 588, 590],
  [443, 456, 560, 426, 574, 580, 566, 570, 562, 578, 558, 582, 588, 590, 596],
  [201, 196, 572, 568, 564, 596, 578, 560, 574, 580],
  [196, 574, 560, 580, 566, 570, 562, 578, 558, 582, 588, 590, 596, 572, 568, 564],
  [572, 568, 580, 560, 596, 762, 750, 758, 766, 742, 772, 774, 738],
  [677, 212, 214, 208, 184, 206],
  [313, 422, 418, 426, 420, 446, 424, 458, 436, 440, 442, 444, 450],
  [315],
  [283, 318, 422, 426, 446, 424, 420, 436, 440, 442, 444, 418, 450, 458],
  [295, 420, 418, 458, 442, 436, 440],
  [318, 420, 436, 440, 442, 458, 418, 422, 426, 446, 424, 444, 450],
  [431]
]

def rowsAtPart43 : Array (List ℕ) := #[
  [459],
  [437],
  [587],
  [573],
  [569],
  [588, 558, 564, 580, 578, 560, 596],
  [589],
  [560, 564, 580, 596],
  [185],
  [204, 200, 214, 206, 196, 677],
  [205, 677],
  [214, 212, 208, 677],
  [153, 186, 190, 196, 228, 200, 204, 206, 210],
  [418, 442, 170, 156, 154, 150, 148, 176, 178, 180, 172, 174, 152, 196, 200],
  [101, 426, 446, 422, 418],
  [443],
  [422, 426, 418],
  [148, 176, 152, 156, 170, 180, 418, 426],
  [149, 186, 196, 190, 156, 200, 204, 206, 210, 228],
  [167, 148, 156, 418, 180, 152, 196, 200]
]

def rowsAtPart44 : Array (List ℕ) := #[
  [177, 186, 190, 196, 180, 156, 166, 200, 204, 206, 210, 228],
  [186, 228, 152, 418, 426, 180, 190, 196, 200, 204, 206, 210, 156],
  [581, 101],
  [201, 646, 684, 656, 664, 670, 678, 660, 686, 688],
  [197, 677],
  [214, 677],
  [181, 200, 190, 196, 186, 204, 208, 210, 228],
  [677, 426, 418],
  [564, 580, 596, 676],
  [656, 644, 670, 596, 580, 662, 676, 674],
  [579],
  [775, 738, 762, 742, 766, 758, 772],
  [738, 762, 742, 766, 758, 772, 580, 596, 560],
  [739, 766, 560, 596, 758, 580, 772],
  [763, 750, 670, 688, 684, 766, 774, 664, 770, 772, 676, 580, 596, 660, 560, 758],
  [750, 770, 670, 688, 684, 766, 774, 664, 676, 772, 580, 596, 660, 560, 758],
  [751, 766, 758, 772, 580, 596, 560],
  [743, 750, 670, 688, 660, 674, 676, 664, 772, 758, 580, 596, 684, 560],
  [766, 758, 688, 684, 664, 772, 676, 580, 596, 660, 560, 670, 674],
  [758, 772, 670, 688, 660, 674, 664, 676, 580, 596, 684, 560]
]

def rowsAtPart45 : Array (List ℕ) := #[
  [773],
  [685, 580, 596],
  [661, 580, 596],
  [665, 656, 596, 580, 670, 676, 674],
  [671, 580, 596],
  [759],
  [427, 196, 200],
  [677, 580, 596],
  [656, 580, 596, 674],
  [580, 596, 674],
  [129],
  [108, 112, 100, 94, 118, 104, 132, 136, 114],
  [109],
  [137, 102, 114, 132, 100, 118, 104, 124],
  [102, 124, 114, 100, 118, 104, 132, 94],
  [103, 94, 118, 104, 132, 100, 114],
  [94, 132, 118, 104, 100, 114],
  [132, 118, 100, 114, 104],
  [118, 114, 104, 100],
  [597, 132, 116, 106, 114, 102, 130, 92, 110]
]

def rowsAtPart46 : Array (List ℕ) := #[
  [564, 560, 132, 106, 114, 130, 92, 110, 116, 102],
  [560, 114, 100, 104],
  [114, 100, 104],
  [100, 104],
  [101],
  [580],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 460 then (if i < 220 then (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 160 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD [])) else (if i < 180 then rowsAtPart8[i-160]?.getD [] else (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD [])))) else (if i < 340 then (if i < 280 then (if i < 240 then rowsAtPart11[i-220]?.getD [] else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD [])) else (if i < 300 then rowsAtPart14[i-280]?.getD [] else (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD []))) else (if i < 400 then (if i < 360 then rowsAtPart17[i-340]?.getD [] else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD [])) else (if i < 420 then rowsAtPart20[i-400]?.getD [] else (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD []))))) else (if i < 700 then (if i < 580 then (if i < 520 then (if i < 480 then rowsAtPart23[i-460]?.getD [] else (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD [])) else (if i < 540 then rowsAtPart26[i-520]?.getD [] else (if i < 560 then rowsAtPart27[i-540]?.getD [] else rowsAtPart28[i-560]?.getD []))) else (if i < 640 then (if i < 600 then rowsAtPart29[i-580]?.getD [] else (if i < 620 then rowsAtPart30[i-600]?.getD [] else rowsAtPart31[i-620]?.getD [])) else (if i < 660 then rowsAtPart32[i-640]?.getD [] else (if i < 680 then rowsAtPart33[i-660]?.getD [] else rowsAtPart34[i-680]?.getD [])))) else (if i < 820 then (if i < 760 then (if i < 720 then rowsAtPart35[i-700]?.getD [] else (if i < 740 then rowsAtPart36[i-720]?.getD [] else rowsAtPart37[i-740]?.getD [])) else (if i < 780 then rowsAtPart38[i-760]?.getD [] else (if i < 800 then rowsAtPart39[i-780]?.getD [] else rowsAtPart40[i-800]?.getD []))) else (if i < 880 then (if i < 840 then rowsAtPart41[i-820]?.getD [] else (if i < 860 then rowsAtPart42[i-840]?.getD [] else rowsAtPart43[i-860]?.getD [])) else (if i < 900 then rowsAtPart44[i-880]?.getD [] else (if i < 920 then rowsAtPart45[i-900]?.getD [] else rowsAtPart46[i-920]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 2, 0, 1),
  (1, 2, 0, 4),
  (1, 2, 0, 6),
  (1, 2, 0, 8),
  (1, 2, 0, 10),
  (1, 2, 0, 13),
  (1, 2, 0, 22),
  (1, 2, 1, 5),
  (1, 2, 1, 7),
  (1, 2, 1, 9),
  (1, 2, 1, 11),
  (1, 2, 1, 12),
  (1, 2, 1, 15),
  (1, 2, 1, 16),
  (1, 2, 1, 17),
  (1, 2, 1, 18),
  (1, 2, 1, 19),
  (1, 2, 1, 20),
  (1, 2, 1, 21),
  (1, 2, 4, 5)
]

def keysAtPart1 : Array (Key) := #[
  (1, 2, 4, 7),
  (1, 2, 4, 8),
  (1, 2, 4, 9),
  (1, 2, 4, 11),
  (1, 2, 4, 12),
  (1, 2, 4, 13),
  (1, 2, 4, 15),
  (1, 2, 4, 17),
  (1, 2, 4, 18),
  (1, 2, 4, 19),
  (1, 2, 4, 20),
  (1, 2, 4, 21),
  (1, 2, 5, 6),
  (1, 2, 5, 8),
  (1, 2, 5, 10),
  (1, 2, 5, 13),
  (1, 2, 5, 16),
  (1, 2, 5, 22),
  (1, 2, 6, 7),
  (1, 2, 6, 8)
]

def keysAtPart2 : Array (Key) := #[
  (1, 2, 6, 9),
  (1, 2, 6, 11),
  (1, 2, 6, 12),
  (1, 2, 6, 13),
  (1, 2, 6, 15),
  (1, 2, 6, 16),
  (1, 2, 6, 17),
  (1, 2, 6, 18),
  (1, 2, 6, 19),
  (1, 2, 6, 20),
  (1, 2, 6, 21),
  (1, 2, 7, 8),
  (1, 2, 7, 10),
  (1, 2, 7, 13),
  (1, 2, 7, 16),
  (1, 2, 7, 22),
  (1, 2, 8, 9),
  (1, 2, 8, 11),
  (1, 2, 8, 12),
  (1, 2, 8, 13)
]

def keysAtPart3 : Array (Key) := #[
  (1, 2, 8, 15),
  (1, 2, 8, 16),
  (1, 2, 8, 17),
  (1, 2, 8, 18),
  (1, 2, 8, 19),
  (1, 2, 8, 20),
  (1, 2, 8, 21),
  (1, 2, 9, 10),
  (1, 2, 9, 13),
  (1, 2, 9, 16),
  (1, 2, 9, 22),
  (1, 2, 10, 11),
  (1, 2, 10, 12),
  (1, 2, 10, 15),
  (1, 2, 10, 16),
  (1, 2, 10, 17),
  (1, 2, 10, 18),
  (1, 2, 10, 19),
  (1, 2, 10, 20),
  (1, 2, 10, 21)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 11, 13),
  (1, 2, 11, 15),
  (1, 2, 11, 16),
  (1, 2, 11, 21),
  (1, 2, 11, 22),
  (1, 2, 12, 13),
  (1, 2, 12, 22),
  (1, 2, 13, 15),
  (1, 2, 13, 16),
  (1, 2, 13, 17),
  (1, 2, 13, 18),
  (1, 2, 13, 19),
  (1, 2, 13, 20),
  (1, 2, 13, 21),
  (1, 2, 15, 16),
  (1, 2, 15, 20),
  (1, 2, 15, 22),
  (1, 2, 16, 17),
  (1, 2, 16, 18),
  (1, 2, 16, 19)
]

def keysAtPart5 : Array (Key) := #[
  (1, 2, 16, 20),
  (1, 2, 16, 21),
  (1, 2, 16, 22),
  (1, 2, 17, 22),
  (1, 2, 18, 22),
  (1, 2, 19, 22),
  (1, 2, 20, 21),
  (1, 2, 20, 22),
  (1, 2, 21, 22),
  (1, 3, 0, 5),
  (1, 3, 0, 7),
  (1, 3, 0, 17),
  (1, 3, 0, 19),
  (1, 3, 2, 5),
  (1, 3, 2, 7),
  (1, 3, 2, 9),
  (1, 3, 2, 17),
  (1, 3, 2, 19),
  (1, 3, 2, 21),
  (1, 3, 5, 12)
]

def keysAtPart6 : Array (Key) := #[
  (1, 3, 5, 14),
  (1, 3, 5, 21),
  (1, 3, 6, 14),
  (1, 3, 7, 9),
  (1, 3, 7, 12),
  (1, 3, 7, 14),
  (1, 3, 7, 21),
  (1, 3, 8, 14),
  (1, 3, 9, 11),
  (1, 3, 9, 14),
  (1, 3, 11, 21),
  (1, 3, 12, 17),
  (1, 3, 12, 19),
  (1, 3, 14, 16),
  (1, 3, 14, 17),
  (1, 3, 14, 18),
  (1, 3, 14, 19),
  (1, 3, 14, 20),
  (1, 3, 14, 21),
  (1, 3, 16, 17)
]

def keysAtPart7 : Array (Key) := #[
  (1, 3, 17, 18),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 6),
  (1, 4, 0, 8),
  (1, 4, 0, 10),
  (1, 4, 0, 13),
  (1, 4, 0, 15),
  (1, 4, 0, 22),
  (1, 4, 1, 2),
  (1, 4, 1, 7),
  (1, 4, 1, 9),
  (1, 4, 1, 11),
  (1, 4, 1, 12),
  (1, 4, 1, 14),
  (1, 4, 1, 15),
  (1, 4, 1, 17),
  (1, 4, 1, 18),
  (1, 4, 1, 19),
  (1, 4, 1, 20)
]

def keysAtPart8 : Array (Key) := #[
  (1, 4, 1, 21),
  (1, 4, 2, 3),
  (1, 4, 2, 6),
  (1, 4, 2, 8),
  (1, 4, 2, 10),
  (1, 4, 2, 13),
  (1, 4, 2, 15),
  (1, 4, 2, 18),
  (1, 4, 2, 22),
  (1, 4, 3, 6),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 9),
  (1, 4, 3, 11),
  (1, 4, 3, 12),
  (1, 4, 3, 13),
  (1, 4, 3, 14),
  (1, 4, 3, 15),
  (1, 4, 3, 17),
  (1, 4, 3, 18)
]

def keysAtPart9 : Array (Key) := #[
  (1, 4, 3, 19),
  (1, 4, 3, 20),
  (1, 4, 3, 21),
  (1, 4, 3, 22),
  (1, 4, 6, 7),
  (1, 4, 6, 9),
  (1, 4, 6, 11),
  (1, 4, 6, 12),
  (1, 4, 6, 14),
  (1, 4, 6, 15),
  (1, 4, 6, 17),
  (1, 4, 6, 18),
  (1, 4, 6, 19),
  (1, 4, 6, 20),
  (1, 4, 6, 21),
  (1, 4, 7, 8),
  (1, 4, 7, 10),
  (1, 4, 7, 13),
  (1, 4, 7, 15),
  (1, 4, 7, 18)
]

def keysAtPart10 : Array (Key) := #[
  (1, 4, 7, 22),
  (1, 4, 8, 9),
  (1, 4, 8, 11),
  (1, 4, 8, 12),
  (1, 4, 8, 14),
  (1, 4, 8, 15),
  (1, 4, 8, 17),
  (1, 4, 8, 18),
  (1, 4, 8, 19),
  (1, 4, 8, 20),
  (1, 4, 8, 21),
  (1, 4, 9, 10),
  (1, 4, 9, 13),
  (1, 4, 9, 15),
  (1, 4, 9, 18),
  (1, 4, 9, 20),
  (1, 4, 9, 22),
  (1, 4, 10, 11),
  (1, 4, 10, 12),
  (1, 4, 10, 14)
]

def keysAtPart11 : Array (Key) := #[
  (1, 4, 10, 15),
  (1, 4, 10, 17),
  (1, 4, 10, 18),
  (1, 4, 10, 19),
  (1, 4, 10, 20),
  (1, 4, 10, 21),
  (1, 4, 11, 12),
  (1, 4, 11, 13),
  (1, 4, 11, 14),
  (1, 4, 11, 15),
  (1, 4, 11, 18),
  (1, 4, 11, 21),
  (1, 4, 11, 22),
  (1, 4, 12, 13),
  (1, 4, 12, 15),
  (1, 4, 12, 22),
  (1, 4, 13, 14),
  (1, 4, 13, 15),
  (1, 4, 13, 17),
  (1, 4, 13, 18)
]

def keysAtPart12 : Array (Key) := #[
  (1, 4, 13, 19),
  (1, 4, 13, 20),
  (1, 4, 13, 21),
  (1, 4, 14, 22),
  (1, 4, 15, 17),
  (1, 4, 15, 18),
  (1, 4, 15, 19),
  (1, 4, 15, 20),
  (1, 4, 15, 21),
  (1, 4, 15, 22),
  (1, 4, 17, 18),
  (1, 4, 17, 20),
  (1, 4, 17, 21),
  (1, 4, 17, 22),
  (1, 4, 18, 19),
  (1, 4, 18, 20),
  (1, 4, 18, 21),
  (1, 4, 18, 22),
  (1, 4, 19, 22),
  (1, 4, 20, 21)
]

def keysAtPart13 : Array (Key) := #[
  (1, 4, 20, 22),
  (1, 4, 21, 22),
  (1, 6, 1, 9),
  (1, 6, 1, 11),
  (1, 6, 1, 19),
  (1, 6, 1, 20),
  (1, 6, 1, 21),
  (1, 6, 3, 9),
  (1, 6, 3, 11),
  (1, 6, 3, 19),
  (1, 6, 3, 20),
  (1, 6, 3, 21),
  (1, 6, 5, 9),
  (1, 6, 5, 11),
  (1, 6, 5, 19),
  (1, 6, 5, 20),
  (1, 6, 5, 21),
  (1, 6, 9, 10),
  (1, 6, 9, 13),
  (1, 6, 9, 15)
]

def keysAtPart14 : Array (Key) := #[
  (1, 6, 9, 18),
  (1, 6, 9, 20),
  (1, 6, 9, 22),
  (1, 6, 10, 11),
  (1, 6, 10, 19),
  (1, 6, 10, 20),
  (1, 6, 10, 21),
  (1, 6, 11, 13),
  (1, 6, 11, 15),
  (1, 6, 11, 17),
  (1, 6, 11, 18),
  (1, 6, 11, 21),
  (1, 6, 11, 22),
  (1, 6, 13, 19),
  (1, 6, 13, 20),
  (1, 6, 13, 21),
  (1, 6, 15, 19),
  (1, 6, 15, 20),
  (1, 6, 15, 21),
  (1, 6, 17, 19)
]

def keysAtPart15 : Array (Key) := #[
  (1, 6, 17, 20),
  (1, 6, 18, 19),
  (1, 6, 18, 20),
  (1, 6, 18, 21),
  (1, 6, 19, 21),
  (1, 6, 19, 22),
  (1, 6, 20, 21),
  (1, 6, 20, 22),
  (1, 6, 21, 22),
  (1, 9, 1, 2),
  (1, 9, 1, 4),
  (1, 9, 1, 6),
  (1, 9, 1, 8),
  (1, 9, 1, 14),
  (1, 9, 1, 16),
  (1, 9, 1, 21),
  (1, 9, 2, 4),
  (1, 9, 2, 6),
  (1, 9, 2, 8),
  (1, 9, 2, 11)
]

def keysAtPart16 : Array (Key) := #[
  (1, 9, 2, 12),
  (1, 9, 2, 14),
  (1, 9, 2, 16),
  (1, 9, 2, 17),
  (1, 9, 2, 20),
  (1, 9, 2, 21),
  (1, 9, 2, 22),
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 8),
  (1, 9, 3, 16),
  (1, 9, 3, 17),
  (1, 9, 4, 6),
  (1, 9, 4, 8),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 4, 13),
  (1, 9, 4, 14),
  (1, 9, 4, 16),
  (1, 9, 4, 17)
]

def keysAtPart17 : Array (Key) := #[
  (1, 9, 4, 18),
  (1, 9, 4, 20),
  (1, 9, 4, 21),
  (1, 9, 4, 22),
  (1, 9, 5, 8),
  (1, 9, 6, 8),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 9, 6, 14),
  (1, 9, 6, 15),
  (1, 9, 6, 17),
  (1, 9, 6, 20),
  (1, 9, 6, 22),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 8, 14),
  (1, 9, 8, 15),
  (1, 9, 8, 16)
]

def keysAtPart18 : Array (Key) := #[
  (1, 9, 8, 17),
  (1, 9, 8, 18),
  (1, 9, 8, 20),
  (1, 9, 8, 22),
  (1, 9, 11, 12),
  (1, 9, 11, 14),
  (1, 9, 11, 16),
  (1, 9, 11, 17),
  (1, 9, 11, 21),
  (1, 9, 11, 22),
  (1, 9, 12, 14),
  (1, 9, 12, 16),
  (1, 9, 12, 17),
  (1, 9, 12, 20),
  (1, 9, 13, 14),
  (1, 9, 13, 16),
  (1, 9, 13, 17),
  (1, 9, 14, 16),
  (1, 9, 14, 17),
  (1, 9, 14, 20)
]

def keysAtPart19 : Array (Key) := #[
  (1, 9, 14, 21),
  (1, 9, 14, 22),
  (1, 9, 15, 16),
  (1, 9, 15, 17),
  (1, 9, 16, 20),
  (1, 9, 16, 21),
  (1, 9, 16, 22),
  (1, 9, 17, 22),
  (1, 9, 20, 21),
  (1, 12, 3, 4),
  (1, 12, 3, 6),
  (1, 12, 3, 8),
  (1, 12, 3, 10),
  (1, 12, 3, 16),
  (1, 12, 3, 22),
  (1, 12, 4, 5),
  (1, 12, 4, 6),
  (1, 12, 4, 7),
  (1, 12, 4, 8),
  (1, 12, 4, 9)
]

def keysAtPart20 : Array (Key) := #[
  (1, 12, 4, 10),
  (1, 12, 4, 11),
  (1, 12, 4, 13),
  (1, 12, 4, 14),
  (1, 12, 4, 15),
  (1, 12, 4, 17),
  (1, 12, 4, 18),
  (1, 12, 4, 19),
  (1, 12, 4, 20),
  (1, 12, 4, 21),
  (1, 12, 4, 22),
  (1, 12, 5, 6),
  (1, 12, 5, 8),
  (1, 12, 5, 10),
  (1, 12, 5, 16),
  (1, 12, 5, 22),
  (1, 12, 6, 7),
  (1, 12, 6, 8),
  (1, 12, 6, 9),
  (1, 12, 6, 10)
]

def keysAtPart21 : Array (Key) := #[
  (1, 12, 6, 11),
  (1, 12, 6, 13),
  (1, 12, 6, 14),
  (1, 12, 6, 15),
  (1, 12, 6, 16),
  (1, 12, 6, 17),
  (1, 12, 6, 18),
  (1, 12, 6, 19),
  (1, 12, 6, 20),
  (1, 12, 6, 21),
  (1, 12, 6, 22),
  (1, 12, 7, 8),
  (1, 12, 7, 10),
  (1, 12, 7, 11),
  (1, 12, 7, 16),
  (1, 12, 7, 20),
  (1, 12, 7, 22),
  (1, 12, 8, 9),
  (1, 12, 8, 13),
  (1, 12, 8, 14)
]

def keysAtPart22 : Array (Key) := #[
  (1, 12, 8, 15),
  (1, 12, 8, 16),
  (1, 12, 8, 17),
  (1, 12, 8, 18),
  (1, 12, 8, 19),
  (1, 12, 8, 20),
  (1, 12, 8, 21),
  (1, 12, 8, 22),
  (1, 12, 9, 10),
  (1, 12, 9, 16),
  (1, 12, 9, 22),
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 10, 15),
  (1, 12, 10, 16),
  (1, 12, 10, 17),
  (1, 12, 10, 18),
  (1, 12, 10, 19),
  (1, 12, 10, 20),
  (1, 12, 10, 21)
]

def keysAtPart23 : Array (Key) := #[
  (1, 12, 11, 13),
  (1, 12, 11, 16),
  (1, 12, 11, 17),
  (1, 12, 11, 18),
  (1, 12, 11, 19),
  (1, 12, 11, 21),
  (1, 12, 13, 14),
  (1, 12, 13, 16),
  (1, 12, 13, 17),
  (1, 12, 13, 18),
  (1, 12, 13, 20),
  (1, 12, 13, 21),
  (1, 12, 13, 22),
  (1, 12, 14, 16),
  (1, 12, 14, 17),
  (1, 12, 14, 18),
  (1, 12, 14, 20),
  (1, 12, 14, 21),
  (1, 12, 14, 22),
  (1, 12, 15, 16)
]

def keysAtPart24 : Array (Key) := #[
  (1, 12, 15, 22),
  (1, 12, 16, 17),
  (1, 12, 16, 18),
  (1, 12, 16, 19),
  (1, 12, 16, 20),
  (1, 12, 16, 21),
  (1, 12, 16, 22),
  (1, 12, 17, 20),
  (1, 12, 17, 22),
  (1, 12, 18, 20),
  (1, 12, 18, 22),
  (1, 12, 19, 20),
  (1, 12, 19, 22),
  (1, 12, 20, 21),
  (1, 12, 20, 22),
  (1, 12, 21, 22),
  (1, 14, 0, 1),
  (1, 14, 0, 6),
  (1, 14, 0, 8),
  (1, 14, 0, 10)
]

def keysAtPart25 : Array (Key) := #[
  (1, 14, 0, 13),
  (1, 14, 0, 17),
  (1, 14, 0, 20),
  (1, 14, 0, 21),
  (1, 14, 0, 22),
  (1, 14, 1, 5),
  (1, 14, 1, 6),
  (1, 14, 1, 7),
  (1, 14, 1, 9),
  (1, 14, 1, 11),
  (1, 14, 1, 12),
  (1, 14, 1, 15),
  (1, 14, 1, 16),
  (1, 14, 1, 17),
  (1, 14, 1, 18),
  (1, 14, 1, 19),
  (1, 14, 5, 6),
  (1, 14, 5, 8),
  (1, 14, 5, 10),
  (1, 14, 5, 11)
]

def keysAtPart26 : Array (Key) := #[
  (1, 14, 5, 13),
  (1, 14, 5, 16),
  (1, 14, 5, 21),
  (1, 14, 5, 22),
  (1, 14, 6, 7),
  (1, 14, 6, 8),
  (1, 14, 6, 9),
  (1, 14, 6, 10),
  (1, 14, 6, 11),
  (1, 14, 6, 12),
  (1, 14, 6, 13),
  (1, 14, 6, 15),
  (1, 14, 6, 16),
  (1, 14, 6, 18),
  (1, 14, 6, 19),
  (1, 14, 6, 20),
  (1, 14, 6, 21),
  (1, 14, 6, 22),
  (1, 14, 7, 8),
  (1, 14, 7, 10)
]

def keysAtPart27 : Array (Key) := #[
  (1, 14, 7, 11),
  (1, 14, 7, 13),
  (1, 14, 7, 16),
  (1, 14, 7, 21),
  (1, 14, 7, 22),
  (1, 14, 8, 9),
  (1, 14, 8, 11),
  (1, 14, 8, 12),
  (1, 14, 8, 13),
  (1, 14, 8, 15),
  (1, 14, 8, 16),
  (1, 14, 8, 17),
  (1, 14, 8, 18),
  (1, 14, 8, 19),
  (1, 14, 8, 20),
  (1, 14, 9, 10),
  (1, 14, 9, 13),
  (1, 14, 9, 20),
  (1, 14, 9, 21),
  (1, 14, 9, 22)
]

def keysAtPart28 : Array (Key) := #[
  (1, 14, 10, 11),
  (1, 14, 10, 12),
  (1, 14, 10, 15),
  (1, 14, 10, 16),
  (1, 14, 10, 17),
  (1, 14, 10, 18),
  (1, 14, 10, 19),
  (1, 14, 11, 13),
  (1, 14, 11, 15),
  (1, 14, 11, 16),
  (1, 14, 11, 17),
  (1, 14, 11, 18),
  (1, 14, 11, 19),
  (1, 14, 11, 21),
  (1, 14, 11, 22),
  (1, 14, 12, 13),
  (1, 14, 12, 15),
  (1, 14, 12, 16),
  (1, 14, 12, 17),
  (1, 14, 12, 19)
]

def keysAtPart29 : Array (Key) := #[
  (1, 14, 12, 21),
  (1, 14, 12, 22),
  (1, 14, 13, 15),
  (1, 14, 13, 16),
  (1, 14, 13, 17),
  (1, 14, 13, 18),
  (1, 14, 13, 19),
  (1, 14, 13, 20),
  (1, 14, 15, 20),
  (1, 14, 15, 21),
  (1, 14, 15, 22),
  (1, 14, 16, 17),
  (1, 14, 16, 18),
  (1, 14, 16, 19),
  (1, 14, 16, 20),
  (1, 14, 16, 21),
  (1, 14, 16, 22),
  (1, 14, 17, 20),
  (1, 14, 17, 21),
  (1, 14, 17, 22)
]

def keysAtPart30 : Array (Key) := #[
  (1, 14, 18, 21),
  (1, 14, 18, 22),
  (1, 14, 19, 21),
  (1, 14, 19, 22),
  (1, 16, 0, 1),
  (1, 16, 0, 3),
  (1, 16, 0, 8),
  (1, 16, 0, 10),
  (1, 16, 0, 13),
  (1, 16, 0, 15),
  (1, 16, 0, 22),
  (1, 16, 1, 2),
  (1, 16, 1, 3),
  (1, 16, 1, 7),
  (1, 16, 1, 9),
  (1, 16, 1, 11),
  (1, 16, 1, 12),
  (1, 16, 1, 13),
  (1, 16, 1, 17),
  (1, 16, 1, 18)
]

def keysAtPart31 : Array (Key) := #[
  (1, 16, 1, 19),
  (1, 16, 2, 3),
  (1, 16, 2, 7),
  (1, 16, 2, 8),
  (1, 16, 2, 10),
  (1, 16, 2, 11),
  (1, 16, 2, 13),
  (1, 16, 2, 15),
  (1, 16, 2, 17),
  (1, 16, 2, 18),
  (1, 16, 2, 19),
  (1, 16, 2, 20),
  (1, 16, 2, 22),
  (1, 16, 3, 7),
  (1, 16, 3, 9),
  (1, 16, 3, 11),
  (1, 16, 3, 12),
  (1, 16, 3, 14),
  (1, 16, 3, 15),
  (1, 16, 3, 17)
]

def keysAtPart32 : Array (Key) := #[
  (1, 16, 3, 18),
  (1, 16, 3, 19),
  (1, 16, 3, 21),
  (1, 16, 7, 8),
  (1, 16, 7, 10),
  (1, 16, 7, 12),
  (1, 16, 7, 13),
  (1, 16, 7, 15),
  (1, 16, 7, 22),
  (1, 16, 8, 9),
  (1, 16, 8, 11),
  (1, 16, 8, 12),
  (1, 16, 8, 17),
  (1, 16, 8, 18),
  (1, 16, 8, 19),
  (1, 16, 9, 10),
  (1, 16, 9, 13),
  (1, 16, 9, 15),
  (1, 16, 9, 22),
  (1, 16, 10, 11)
]

def keysAtPart33 : Array (Key) := #[
  (1, 16, 10, 12),
  (1, 16, 10, 17),
  (1, 16, 10, 18),
  (1, 16, 10, 19),
  (1, 16, 11, 12),
  (1, 16, 11, 13),
  (1, 16, 11, 15),
  (1, 16, 11, 17),
  (1, 16, 11, 21),
  (1, 16, 11, 22),
  (1, 16, 12, 13),
  (1, 16, 12, 15),
  (1, 16, 12, 17),
  (1, 16, 12, 18),
  (1, 16, 12, 19),
  (1, 16, 12, 20),
  (1, 16, 12, 22),
  (1, 16, 13, 14),
  (1, 16, 13, 17),
  (1, 16, 13, 18)
]

def keysAtPart34 : Array (Key) := #[
  (1, 16, 13, 19),
  (1, 16, 13, 21),
  (1, 16, 14, 15),
  (1, 16, 15, 17),
  (1, 16, 15, 18),
  (1, 16, 15, 19),
  (1, 16, 15, 21),
  (1, 16, 17, 18),
  (1, 16, 17, 19),
  (1, 16, 17, 20),
  (1, 16, 17, 22),
  (1, 16, 18, 21),
  (1, 16, 18, 22),
  (1, 16, 19, 22),
  (1, 16, 20, 21),
  (2, 1972901, 0, 0),
  (2, 1727125, 0, 0),
  (2, 6073770, 0, 0),
  (2, 1269077, 0, 0),
  (2, 5336406, 0, 0)
]

def keysAtPart35 : Array (Key) := #[
  (2, 6204906, 0, 0),
  (2, 1071621, 0, 0),
  (2, 1264981, 0, 0),
  (2, 6204074, 0, 0),
  (2, 2009774, 0, 0),
  (2, 5274967, 0, 0),
  (2, 5746026, 0, 0),
  (2, 5459286, 0, 0),
  (2, 5483882, 0, 0),
  (2, 1047289, 0, 0),
  (2, 5336410, 0, 0),
  (2, 4258847, 0, 0),
  (2, 5602639, 0, 0),
  (2, 5385546, 0, 0),
  (2, 1751721, 0, 0),
  (2, 1661525, 0, 0),
  (2, 5533018, 0, 0),
  (2, 5303642, 0, 0),
  (2, 2091706, 0, 0),
  (2, 4226063, 0, 0)
]

def keysAtPart36 : Array (Key) := #[
  (2, 4717695, 0, 0),
  (2, 5446999, 0, 0),
  (2, 5270878, 0, 0),
  (2, 6237674, 0, 0),
  (2, 51220, 0, 0),
  (2, 5324103, 0, 0),
  (2, 5250049, 0, 0),
  (2, 5549418, 0, 0),
  (2, 5258503, 0, 0),
  (2, 1056001, 0, 0),
  (2, 965353, 0, 0),
  (2, 1022713, 0, 0),
  (2, 2022053, 0, 0),
  (2, 2022057, 0, 0),
  (2, 1923733, 0, 0),
  (2, 957161, 0, 0),
  (2, 1948345, 0, 0),
  (2, 907941, 0, 0),
  (2, 6089406, 0, 0),
  (2, 5319962, 0, 0)
]

def keysAtPart37 : Array (Key) := #[
  (2, 5352730, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 380 then (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))))) else (if i < 280 then (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0)))) else (if i < 320 then (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0)) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0)))))) else (if i < 560 then (if i < 460 then (if i < 420 then (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0)) else (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else keysAtPart22[i-440]?.getD (3,0,0,0))) else (if i < 500 then (if i < 480 then keysAtPart23[i-460]?.getD (3,0,0,0) else keysAtPart24[i-480]?.getD (3,0,0,0)) else (if i < 520 then keysAtPart25[i-500]?.getD (3,0,0,0) else (if i < 540 then keysAtPart26[i-520]?.getD (3,0,0,0) else keysAtPart27[i-540]?.getD (3,0,0,0))))) else (if i < 660 then (if i < 600 then (if i < 580 then keysAtPart28[i-560]?.getD (3,0,0,0) else keysAtPart29[i-580]?.getD (3,0,0,0)) else (if i < 620 then keysAtPart30[i-600]?.getD (3,0,0,0) else (if i < 640 then keysAtPart31[i-620]?.getD (3,0,0,0) else keysAtPart32[i-640]?.getD (3,0,0,0)))) else (if i < 700 then (if i < 680 then keysAtPart33[i-660]?.getD (3,0,0,0) else keysAtPart34[i-680]?.getD (3,0,0,0)) else (if i < 720 then keysAtPart35[i-700]?.getD (3,0,0,0) else (if i < 740 then keysAtPart36[i-720]?.getD (3,0,0,0) else keysAtPart37[i-740]?.getD (3,0,0,0)))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(320, 419), (335, 423), (347, 427), (355, 431), (364, 437), (370, 443), (371, 447), (372, 449), (373, 455), (702, 0)],
  [(431, 569), (432, 573), (433, 575), (435, 593), (699, 0)],
  [(444, 569), (457, 573), (464, 575), (491, 593), (699, 0)],
  [(741, 439), (742, 567), (743, 591), (729, 570), (437, 569), (448, 573), (714, 0)],
  [(741, 439), (744, 596), (436, 567), (447, 569), (450, 571), (492, 591), (726, 0)],
  [(745, 594), (446, 569), (459, 573), (465, 575), (493, 593), (495, 597), (699, 0)],
  [(741, 439), (696, 186), (156, 219), (158, 223), (705, 0)],
  [(741, 439), (747, 190), (178, 219), (180, 223), (711, 0)],
  [(741, 439), (748, 196), (169, 191), (190, 219), (192, 223), (705, 0)],
  [(749, 198), (150, 187), (170, 191), (184, 197), (696, 0)],
  [(160, 187), (182, 191), (194, 197), (210, 201), (225, 205), (231, 207), (242, 211), (248, 215), (252, 219), (256, 221), (259, 225), (261, 229), (706, 0)],
  [(741, 439), (7, 103), (9, 111), (15, 129), (16, 131), (725, 0)],
  [(1, 93), (19, 103), (20, 107), (22, 111), (23, 115), (24, 117), (26, 123), (27, 127), (28, 129), (29, 131), (30, 133), (733, 0)],
  [(12, 95), (26, 101), (44, 105), (60, 109), (73, 113), (81, 115), (87, 119), (94, 125), (95, 133), (96, 137), (710, 0)],
  [(18, 95), (31, 101), (50, 105), (66, 109), (79, 113), (83, 115), (93, 119), (101, 125), (106, 133), (108, 137), (710, 0)],
  [(754, 123), (733, 572), (392, 559), (413, 563), (452, 581), (453, 583), (455, 587), (456, 589), (744, 0)],
  [(756, 594), (459, 573), (465, 575), (477, 581), (493, 593), (699, 0)],
  [(757, 568), (391, 559), (412, 563), (439, 581), (440, 583), (442, 587), (443, 589), (746, 0)],
  [(758, 578), (438, 569), (451, 573), (460, 575), (466, 581), (468, 587), (470, 593), (707, 0)],
  [(759, 596), (394, 559), (415, 563), (472, 579), (478, 581), (480, 583), (488, 587), (490, 589), (746, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(751, 227), (750, 202), (151, 187), (172, 191), (696, 0)],
  [(741, 439), (751, 227), (761, 210), (175, 191), (197, 199), (212, 203), (240, 223), (705, 0)],
  [(751, 227), (762, 218), (156, 187), (178, 191), (238, 211), (696, 0)],
  [(741, 439), (751, 227), (763, 228), (183, 191), (200, 199), (216, 203), (253, 219), (258, 223), (705, 0)],
  [(157, 187), (179, 191), (191, 197), (207, 201), (222, 205), (230, 207), (239, 211), (250, 219), (255, 225), (257, 229), (708, 0)],
  [(751, 227), (754, 123), (145, 185), (164, 189), (196, 199), (218, 209), (223, 223), (717, 0)],
  [(741, 439), (751, 227), (754, 123), (755, 135), (710, 124), (765, 221), (36, 103), (54, 107), (69, 111), (97, 127), (98, 129), (99, 131), (725, 446), (338, 423), (377, 443), (705, 190), (142, 185), (161, 189), (174, 209), (716, 0)],
  [(751, 227), (765, 221), (767, 222), (766, 205), (158, 187), (180, 191), (192, 197), (240, 211), (258, 229), (696, 0)],
  [(751, 227), (765, 221), (768, 198), (766, 205), (150, 187), (170, 191), (184, 197), (197, 211), (200, 229), (696, 0)],
  [(185, 197), (211, 205), (215, 225), (764, 0)],
  [(741, 439), (754, 123), (755, 135), (710, 124), (765, 221), (36, 103), (54, 107), (69, 111), (97, 127), (98, 129), (99, 131), (725, 446), (330, 421), (338, 423), (377, 443), (382, 445), (770, 203), (769, 218), (190, 197), (221, 205), (251, 225), (764, 0)],
  [(751, 227), (754, 123), (771, 214), (147, 185), (166, 189), (198, 199), (213, 203), (234, 209), (244, 219), (245, 221), (246, 223), (717, 0)],
  [(751, 227), (710, 124), (772, 200), (98, 129), (144, 185), (163, 189), (195, 199), (201, 203), (203, 209), (205, 215), (206, 219), (208, 223), (716, 0)],
  [(741, 439), (754, 123), (755, 135), (773, 108), (33, 103), (51, 107), (56, 111), (61, 125), (62, 127), (63, 129), (64, 131), (728, 0)],
  [(741, 439), (754, 123), (755, 135), (32, 103), (38, 107), (40, 111), (45, 125), (46, 127), (47, 129), (48, 131), (718, 456), (725, 446), (385, 0)],
  [(741, 439), (754, 123), (755, 135), (34, 103), (52, 107), (67, 111), (74, 125), (75, 127), (76, 129), (77, 131), (728, 0)],
  [(741, 439), (754, 123), (755, 135), (775, 105), (776, 113), (774, 136), (37, 103), (55, 107), (70, 111), (102, 125), (103, 127), (104, 129), (105, 131), (728, 0)],
  [(751, 227), (754, 123), (144, 185), (163, 189), (195, 199), (203, 209), (208, 223), (717, 0)],
  [(751, 227), (158, 187), (180, 191), (192, 197), (208, 201), (223, 205), (240, 211), (246, 215), (254, 221), (258, 229), (696, 0)],
  [(751, 227), (149, 187), (161, 191), (162, 197), (163, 201), (164, 205), (165, 211), (166, 215), (167, 221), (168, 229), (696, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(153, 187), (174, 191), (226, 207), (233, 211), (235, 229), (708, 0)],
  [(754, 123), (755, 135), (65, 109), (100, 125), (695, 0)],
  [(741, 439), (309, 419), (310, 423), (311, 427), (312, 431), (313, 443), (314, 447), (315, 457), (703, 0)],
  [(741, 439), (348, 427), (375, 447), (376, 449), (698, 0)],
  [(751, 227), (151, 187), (172, 191), (185, 197), (201, 201), (211, 205), (212, 211), (213, 215), (214, 221), (216, 229), (696, 0)],
  [(751, 227), (150, 187), (170, 191), (184, 197), (195, 201), (196, 205), (197, 211), (198, 215), (199, 221), (200, 229), (696, 0)],
  [(741, 439), (751, 227), (779, 223), (783, 417), (785, 203), (786, 199), (328, 421), (350, 445), (711, 0)],
  [(741, 439), (330, 447), (331, 449), (698, 0)],
  [(741, 439), (751, 227), (779, 223), (783, 417), (785, 203), (786, 199), (329, 421), (358, 445), (711, 0)],
  [(741, 439), (751, 227), (779, 223), (783, 417), (785, 203), (786, 199), (787, 427), (789, 431), (788, 421), (711, 444), (382, 447), (383, 449), (698, 0)],
  [(741, 439), (324, 419), (341, 423), (352, 427), (362, 431), (379, 443), (384, 447), (388, 457), (703, 0)],
  [(157, 187), (179, 191), (191, 197), (207, 201), (222, 205), (230, 207), (239, 211), (245, 215), (250, 219), (255, 225), (257, 229), (708, 0)],
  [(741, 439), (791, 455), (792, 221), (784, 441), (790, 458), (353, 427), (386, 447), (387, 449), (698, 0)],
  [(741, 439), (793, 436), (346, 427), (366, 447), (368, 457), (703, 0)],
  [(792, 221), (794, 430), (354, 437), (356, 441), (363, 459), (789, 0)],
  [(754, 123), (755, 135), (10, 95), (23, 101), (41, 105), (57, 109), (71, 113), (80, 119), (82, 125), (84, 137), (695, 0)],
  [(754, 123), (755, 135), (14, 95), (27, 101), (46, 105), (62, 109), (75, 113), (89, 119), (97, 125), (103, 137), (695, 0)],
  [(783, 417), (791, 455), (777, 132), (49, 105), (78, 113), (107, 137), (782, 0)],
  [(741, 439), (754, 123), (755, 135), (783, 417), (791, 455), (797, 127), (798, 118), (35, 103), (43, 105), (53, 107), (68, 111), (88, 125), (90, 129), (91, 131), (728, 0)],
  [(498, 645), (517, 655), (736, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(509, 647), (519, 655), (528, 657), (540, 659), (546, 661), (560, 665), (567, 671), (568, 675), (569, 677), (570, 679), (571, 681), (572, 683), (573, 687), (574, 689), (701, 0)],
  [(801, 667), (736, 586), (405, 561), (462, 575), (468, 579), (481, 585), (487, 593), (699, 0)],
  [(741, 439), (339, 449), (342, 457), (738, 0)],
  [(741, 439), (751, 227), (779, 223), (783, 417), (785, 203), (786, 199), (791, 455), (792, 221), (169, 191), (189, 215), (705, 0)],
  [(741, 439), (751, 227), (779, 223), (783, 417), (785, 203), (786, 199), (791, 455), (792, 221), (804, 197), (790, 200), (171, 191), (205, 215), (705, 0)],
  [(751, 227), (792, 221), (159, 187), (181, 191), (193, 197), (209, 201), (224, 205), (241, 211), (247, 215), (260, 229), (696, 0)],
  [(751, 227), (792, 221), (156, 187), (178, 191), (190, 197), (206, 201), (221, 205), (238, 211), (244, 215), (253, 229), (696, 0)],
  [(741, 439), (390, 559), (411, 563), (416, 567), (418, 571), (423, 583), (426, 589), (427, 591), (738, 0)],
  [(751, 227), (779, 223), (785, 203), (786, 199), (792, 221), (807, 219), (699, 584), (722, 558), (393, 0)],
  [(801, 667), (802, 644), (800, 661), (496, 647), (497, 657), (499, 665), (501, 679), (503, 687), (504, 689), (701, 0)],
  [(801, 667), (810, 684), (502, 645), (535, 657), (597, 679), (731, 0)],
  [(505, 647), (516, 657), (517, 661), (518, 665), (520, 671), (521, 677), (522, 687), (523, 689), (732, 0)],
  [(801, 667), (812, 655), (496, 645), (506, 657), (507, 659), (508, 663), (510, 669), (511, 675), (513, 679), (514, 681), (515, 683), (731, 0)],
  [(507, 647), (524, 657), (538, 661), (539, 665), (541, 671), (542, 677), (543, 687), (544, 689), (732, 0)],
  [(405, 561), (462, 575), (481, 585), (699, 0)],
  [(534, 657), (553, 661), (732, 0)],
  [(801, 667), (812, 655), (814, 659), (498, 645), (545, 663), (547, 669), (549, 675), (552, 681), (554, 685), (736, 0)],
  [(812, 655), (814, 659), (816, 683), (815, 587), (817, 661), (732, 656), (526, 663), (529, 669), (531, 675), (533, 681), (811, 0)],
  [(801, 667), (812, 655), (814, 659), (503, 645), (536, 657), (558, 663), (580, 669), (589, 675), (598, 679), (600, 681), (602, 683), (731, 0)],
  [(514, 647), (533, 657), (552, 661), (565, 665), (585, 671), (592, 677), (600, 687), (601, 689), (732, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(409, 561), (429, 565), (446, 569), (459, 573), (465, 575), (471, 579), (477, 581), (485, 585), (493, 593), (495, 597), (699, 0)],
  [(801, 667), (812, 655), (814, 659), (820, 681), (821, 595), (499, 645), (527, 657), (555, 663), (562, 675), (564, 679), (731, 0)],
  [(812, 655), (814, 659), (820, 681), (821, 595), (815, 587), (822, 665), (813, 647), (819, 687), (818, 688), (559, 663), (590, 675), (811, 0)],
  [(812, 655), (814, 659), (820, 681), (510, 647), (529, 657), (547, 661), (561, 665), (575, 671), (576, 675), (577, 677), (578, 679), (579, 683), (580, 687), (581, 689), (701, 0)],
  [(821, 595), (408, 561), (428, 565), (445, 569), (458, 573), (476, 581), (484, 585), (489, 589), (494, 597), (714, 0)],
  [(515, 647), (534, 657), (553, 661), (566, 665), (586, 671), (593, 677), (602, 687), (603, 689), (732, 0)],
  [(806, 225), (807, 219), (323, 419), (339, 423), (351, 427), (360, 431), (367, 437), (376, 441), (378, 443), (387, 459), (805, 0)],
  [(825, 593), (827, 449), (349, 427), (357, 431), (377, 447), (380, 457), (396, 561), (420, 575), (421, 579), (808, 0)],
  [(741, 439), (791, 455), (825, 593), (827, 449), (390, 559), (396, 561), (411, 563), (416, 567), (418, 571), (420, 575), (421, 579), (423, 583), (426, 589), (427, 591), (828, 443), (808, 456), (803, 423), (325, 419), (368, 437), (698, 0)],
  [(806, 225), (807, 219), (828, 443), (829, 446), (322, 419), (338, 423), (366, 437), (375, 441), (386, 459), (805, 0)],
  [(263, 279), (268, 283), (273, 287), (283, 297), (287, 303), (288, 307), (289, 311), (290, 313), (291, 319), (292, 321), (715, 0)],
  [(821, 595), (825, 593), (612, 743), (616, 761), (617, 763), (730, 0)],
  [(801, 667), (821, 595), (825, 593), (735, 742), (813, 647), (637, 765), (642, 779), (739, 0)],
  [(832, 739), (833, 760), (636, 743), (651, 753), (660, 757), (670, 763), (675, 777), (676, 781), (700, 0)],
  [(801, 667), (821, 595), (825, 593), (834, 766), (813, 647), (671, 761), (682, 765), (686, 779), (740, 0)],
  [(611, 739), (621, 743), (622, 751), (623, 753), (624, 757), (625, 759), (626, 763), (627, 767), (628, 771), (629, 773), (630, 775), (631, 777), (632, 781), (700, 0)],
  [(616, 739), (636, 743), (645, 751), (651, 753), (660, 757), (664, 759), (670, 763), (671, 767), (672, 771), (673, 773), (674, 775), (675, 777), (676, 781), (700, 0)],
  [(734, 778), (727, 776), (694, 0)],
  [(821, 595), (825, 593), (837, 761), (606, 737), (649, 755), (730, 0)],
  [(821, 595), (825, 593), (837, 761), (610, 737), (658, 755), (730, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(821, 595), (825, 593), (837, 761), (839, 753), (840, 781), (838, 756), (607, 737), (655, 755), (730, 0)],
  [(652, 753), (661, 757), (689, 777), (690, 781), (727, 0)],
  [(801, 667), (812, 655), (814, 659), (820, 681), (821, 595), (824, 669), (825, 593), (826, 683), (823, 670), (500, 645), (530, 657), (556, 663), (582, 675), (584, 679), (731, 0)],
  [(751, 227), (779, 223), (785, 203), (786, 199), (792, 221), (807, 219), (825, 593), (187, 209), (189, 215), (722, 0)],
  [(825, 593), (332, 427), (333, 431), (338, 447), (803, 0)],
  [(806, 225), (807, 219), (825, 593), (809, 208), (203, 201), (218, 205), (781, 0)],
  [(806, 225), (807, 219), (325, 419), (342, 423), (380, 443), (795, 0)],
  [(741, 439), (825, 593), (827, 449), (317, 427), (318, 431), (322, 447), (325, 457), (738, 0)],
  [(741, 439), (825, 593), (827, 449), (357, 431), (377, 447), (738, 0)],
  [(144, 185), (205, 215), (846, 0)],
  [(806, 225), (807, 219), (845, 423), (848, 419), (850, 201), (795, 442), (847, 457), (349, 427), (849, 0)],
  [(842, 771), (841, 584), (393, 559), (414, 563), (424, 565), (434, 567), (449, 571), (461, 575), (467, 579), (479, 583), (482, 589), (483, 591), (851, 196), (143, 185), (844, 0)],
  [(779, 223), (780, 189), (785, 203), (786, 199), (792, 221), (512, 647), (532, 657), (550, 661), (563, 665), (583, 671), (591, 679), (594, 685), (595, 687), (596, 689), (737, 0)],
  [(741, 439), (783, 417), (827, 449), (280, 295), (301, 315), (302, 317), (303, 319), (720, 0)],
  [(264, 279), (269, 283), (274, 287), (284, 297), (293, 303), (296, 307), (299, 311), (301, 313), (304, 319), (305, 321), (715, 0)],
  [(741, 439), (783, 417), (827, 449), (855, 315), (267, 295), (270, 317), (720, 0)],
  [(831, 299), (855, 315), (262, 279), (267, 283), (272, 287), (277, 297), (278, 303), (279, 307), (280, 313), (281, 317), (282, 321), (697, 0)],
  [(741, 439), (783, 417), (827, 449), (855, 315), (857, 295), (854, 313), (856, 283), (720, 316), (265, 279), (275, 287), (285, 297), (294, 303), (297, 307), (300, 311), (307, 321), (715, 0)],
  [(831, 299), (855, 315), (318, 419), (329, 421), (333, 423), (344, 425), (345, 427), (354, 437), (356, 441), (357, 443), (358, 445), (359, 447), (361, 451), (363, 459), (854, 313), (858, 318), (266, 279), (271, 283), (276, 287), (286, 297), (295, 303), (298, 307), (306, 317), (308, 321), (697, 0)],
  [(741, 439), (791, 455), (827, 449), (859, 431), (326, 419), (343, 423), (353, 427), (369, 437), (381, 443), (386, 447), (698, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(741, 439), (859, 431), (319, 419), (334, 423), (346, 427), (365, 443), (366, 447), (368, 457), (703, 0)],
  [(825, 593), (425, 565), (442, 569), (455, 573), (468, 579), (474, 581), (488, 597), (815, 0)],
  [(791, 455), (821, 595), (859, 431), (860, 459), (861, 437), (862, 587), (392, 559), (400, 561), (413, 563), (419, 565), (451, 579), (452, 581), (453, 583), (454, 585), (456, 589), (745, 0)],
  [(791, 455), (821, 595), (859, 431), (860, 459), (861, 437), (862, 587), (391, 559), (398, 561), (412, 563), (417, 565), (438, 579), (439, 581), (440, 583), (441, 585), (443, 589), (745, 0)],
  [(821, 595), (863, 573), (864, 569), (714, 584), (414, 563), (434, 567), (449, 571), (461, 575), (479, 583), (483, 591), (851, 196), (143, 185), (844, 0)],
  [(825, 593), (863, 573), (864, 569), (406, 561), (426, 565), (463, 575), (469, 579), (475, 581), (482, 585), (490, 597), (699, 0)],
  [(821, 595), (863, 573), (864, 569), (866, 589), (714, 584), (393, 559), (467, 579), (865, 0)],
  [(751, 227), (792, 221), (141, 187), (142, 191), (143, 197), (144, 201), (145, 205), (146, 211), (147, 215), (148, 229), (696, 0)],
  [(751, 227), (779, 223), (780, 189), (785, 203), (786, 199), (792, 221), (806, 225), (807, 219), (868, 185), (512, 647), (532, 657), (550, 661), (563, 665), (583, 671), (591, 679), (594, 685), (595, 687), (596, 689), (781, 209), (737, 212), (154, 187), (176, 191), (236, 211), (243, 229), (696, 0)],
  [(868, 185), (217, 207), (218, 209), (219, 213), (220, 215), (853, 0)],
  [(751, 227), (792, 221), (868, 185), (870, 205), (853, 206), (152, 187), (173, 191), (186, 197), (202, 201), (227, 211), (232, 229), (696, 0)],
  [(779, 223), (786, 199), (792, 221), (806, 225), (807, 219), (110, 139), (114, 143), (123, 157), (124, 163), (125, 167), (126, 181), (723, 0)],
  [(741, 439), (783, 417), (806, 225), (807, 219), (860, 459), (861, 437), (795, 422), (327, 421), (336, 441), (719, 0)],
  [(741, 439), (754, 123), (755, 135), (783, 417), (791, 455), (827, 449), (859, 431), (860, 459), (861, 437), (19, 103), (20, 107), (22, 111), (25, 119), (28, 129), (29, 131), (721, 0)],
  [(754, 123), (755, 135), (783, 417), (791, 455), (797, 127), (859, 431), (860, 459), (861, 437), (321, 419), (337, 423), (349, 427), (374, 441), (377, 447), (796, 115), (874, 101), (799, 94), (8, 107), (752, 0)],
  [(791, 455), (806, 225), (807, 219), (859, 431), (860, 459), (861, 437), (875, 443), (784, 441), (805, 0)],
  [(741, 439), (783, 417), (791, 455), (859, 431), (860, 459), (861, 437), (875, 443), (876, 422), (327, 421), (336, 441), (338, 447), (340, 451), (712, 172), (111, 139), (116, 143), (131, 163), (134, 167), (140, 175), (713, 0)],
  [(779, 223), (786, 199), (792, 221), (806, 225), (807, 219), (109, 139), (113, 143), (119, 163), (120, 167), (121, 181), (723, 0)],
  [(875, 443), (122, 151), (127, 155), (133, 171), (134, 173), (135, 175), (136, 177), (137, 179), (873, 0)],
  [(779, 223), (786, 199), (792, 221), (806, 225), (807, 219), (112, 139), (117, 143), (132, 163), (723, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(741, 439), (783, 417), (791, 455), (859, 431), (860, 459), (861, 437), (875, 443), (876, 422), (878, 149), (327, 421), (336, 441), (338, 447), (340, 451), (879, 167), (880, 177), (712, 172), (877, 170), (139, 0)],
  [(821, 595), (863, 573), (864, 569), (403, 561), (422, 565), (466, 579), (473, 585), (478, 597), (753, 0)],
  [(779, 223), (780, 189), (785, 203), (786, 199), (792, 221), (868, 185), (202, 207), (203, 209), (204, 213), (205, 215), (737, 0)],
  [(868, 185), (186, 207), (187, 209), (188, 213), (189, 215), (853, 0)],
  [(806, 225), (807, 219), (512, 647), (532, 657), (550, 661), (563, 665), (583, 671), (591, 679), (594, 685), (595, 687), (596, 689), (870, 205), (884, 197), (883, 201), (781, 209), (869, 206), (871, 212), (228, 0)],
  [(751, 227), (779, 223), (785, 203), (786, 199), (792, 221), (806, 225), (807, 219), (868, 185), (118, 143), (130, 161), (138, 167), (724, 0)],
  [(751, 227), (779, 223), (785, 203), (786, 199), (792, 221), (806, 225), (807, 219), (868, 185), (512, 647), (532, 657), (550, 661), (563, 665), (583, 671), (591, 679), (594, 685), (595, 687), (596, 689), (870, 205), (884, 197), (885, 214), (883, 201), (155, 187), (177, 191), (229, 207), (234, 209), (237, 211), (249, 229), (872, 153), (886, 181), (881, 156), (115, 143), (128, 161), (129, 167), (724, 0)],
  [(863, 573), (864, 569), (867, 560), (843, 578), (402, 0)],
  [(801, 667), (812, 655), (814, 659), (820, 681), (821, 595), (824, 669), (825, 593), (826, 683), (863, 573), (864, 569), (888, 564), (421, 579), (731, 678), (813, 647), (551, 661), (564, 665), (598, 687), (599, 689), (732, 0)],
  [(402, 561), (421, 565), (466, 581), (472, 597), (867, 0)],
  [(654, 753), (663, 757), (688, 771), (693, 781), (838, 0)],
  [(863, 573), (864, 569), (842, 771), (891, 775), (852, 750), (643, 753), (644, 757), (648, 781), (838, 0)],
  [(821, 595), (825, 593), (837, 761), (863, 573), (864, 569), (604, 737), (612, 743), (613, 751), (614, 755), (617, 763), (618, 771), (620, 775), (867, 564), (730, 584), (424, 0)],
  [(801, 667), (821, 595), (825, 593), (836, 741), (837, 761), (863, 573), (864, 569), (890, 579), (608, 737), (656, 755), (677, 765), (681, 779), (813, 647), (739, 0)],
  [(836, 741), (837, 761), (863, 573), (864, 569), (890, 579), (888, 564), (893, 739), (894, 763), (424, 585), (852, 742), (605, 737), (634, 755), (833, 0)],
  [(613, 739), (633, 743), (646, 763), (892, 0)],
  [(638, 767), (639, 771), (641, 775), (895, 0)],
  [(821, 595), (825, 593), (837, 761), (863, 573), (864, 569), (890, 579), (888, 564), (893, 739), (896, 751), (424, 585), (897, 743), (892, 762), (608, 737), (656, 755), (678, 771), (680, 775), (735, 0)],
  [(836, 741), (863, 573), (864, 569), (890, 579), (888, 564), (898, 766), (424, 585), (609, 737), (647, 751), (657, 755), (683, 771), (685, 775), (835, 0)],
  [(619, 739), (640, 743), (653, 753), (662, 757), (679, 763), (684, 767), (687, 771), (691, 779), (692, 781), (734, 0)]
]

def hintsAtPart8 : Array (List (ℕ × ℕ)) := #[
  [(502, 645), (535, 657), (557, 663), (587, 671), (588, 675), (594, 677), (889, 0)],
  [(498, 645), (525, 657), (545, 663), (548, 671), (549, 675), (550, 677), (889, 0)],
  [(499, 645), (555, 663), (889, 0)],
  [(801, 667), (812, 655), (814, 659), (820, 681), (821, 595), (824, 669), (825, 593), (826, 683), (863, 573), (864, 569), (890, 579), (500, 645), (530, 657), (556, 663), (582, 675), (583, 677), (584, 679), (731, 0)],
  [(615, 739), (635, 743), (650, 753), (659, 757), (665, 763), (666, 767), (667, 771), (668, 779), (669, 781), (734, 0)],
  [(806, 225), (807, 219), (859, 431), (861, 437), (875, 443), (317, 419), (332, 423), (793, 0)],
  [(741, 439), (825, 593), (859, 431), (860, 459), (862, 587), (866, 589), (875, 443), (890, 579), (512, 647), (532, 657), (550, 661), (563, 665), (583, 671), (591, 679), (594, 685), (595, 687), (596, 689), (884, 197), (883, 201), (847, 457), (906, 427), (830, 565), (887, 418), (867, 560), (316, 423), (322, 447), (389, 559), (395, 563), (397, 567), (399, 571), (401, 575), (404, 583), (407, 591), (704, 0)],
  [(824, 669), (825, 593), (826, 683), (863, 573), (864, 569), (890, 579), (900, 773), (905, 759), (901, 685), (902, 661), (904, 671), (907, 677), (823, 564), (903, 665), (396, 561), (899, 688), (504, 645), (559, 663), (889, 0)],
  [(824, 669), (825, 593), (826, 683), (863, 573), (864, 569), (890, 579), (900, 773), (905, 759), (901, 685), (902, 661), (904, 671), (907, 677), (908, 656), (823, 564), (527, 665), (537, 689), (396, 561), (899, 0)],
  [(754, 123), (755, 135), (15, 95), (28, 101), (47, 105), (63, 109), (76, 113), (90, 119), (98, 125), (104, 137), (695, 0)],
  [(751, 227), (754, 123), (779, 223), (780, 189), (785, 203), (786, 199), (792, 221), (806, 225), (807, 219), (868, 185), (766, 205), (778, 201), (717, 208), (187, 197), (234, 215), (781, 0)],
  [(754, 123), (791, 455), (797, 127), (821, 595), (825, 593), (859, 431), (860, 459), (861, 437), (863, 573), (864, 569), (910, 129), (3, 93), (21, 101), (33, 103), (39, 105), (51, 107), (56, 111), (57, 115), (58, 117), (59, 119), (61, 125), (64, 131), (65, 133), (709, 596), (410, 561), (430, 565), (486, 585), (760, 0)],
  [(754, 123), (791, 455), (797, 127), (821, 595), (825, 593), (859, 431), (860, 459), (861, 437), (863, 573), (864, 569), (910, 129), (6, 93), (55, 107), (70, 111), (86, 117), (105, 131), (709, 596), (410, 561), (430, 565), (486, 585), (760, 0)],
  [(754, 123), (755, 135), (791, 455), (797, 127), (821, 595), (825, 593), (859, 431), (860, 459), (861, 437), (863, 573), (864, 569), (910, 129), (912, 109), (913, 137), (695, 112), (4, 93), (52, 107), (67, 111), (72, 117), (77, 131), (709, 596), (410, 561), (430, 565), (486, 585), (760, 0)],
  [(912, 109), (34, 113), (37, 137), (911, 0)],
  [(912, 109), (915, 103), (914, 124), (74, 113), (102, 137), (911, 0)],
  [(754, 123), (791, 455), (797, 127), (821, 595), (825, 593), (859, 431), (860, 459), (861, 437), (863, 573), (864, 569), (910, 129), (916, 94), (0, 93), (7, 103), (8, 107), (9, 111), (11, 117), (13, 125), (16, 131), (709, 596), (410, 561), (430, 565), (486, 585), (760, 0)],
  [(917, 132), (17, 95), (78, 113), (107, 137), (782, 0)],
  [(791, 455), (797, 127), (859, 431), (860, 459), (861, 437), (910, 129), (410, 561), (430, 565), (486, 585), (760, 0)],
  [(791, 455), (797, 127), (859, 431), (860, 459), (861, 437), (910, 129), (919, 597), (760, 584), (867, 580), (473, 0)]
]

def hintsAtPart9 : Array (List (ℕ × ℕ)) := #[
  [(741, 439), (754, 123), (755, 135), (783, 417), (791, 455), (797, 127), (859, 431), (860, 459), (861, 437), (866, 589), (890, 579), (910, 129), (918, 118), (5, 93), (35, 103), (53, 107), (68, 111), (85, 117), (88, 125), (91, 131), (92, 133), (919, 597), (920, 564), (390, 559), (411, 563), (416, 567), (418, 571), (420, 575), (422, 581), (423, 583), (427, 591), (830, 426), (848, 419), (348, 441), (728, 0)],
  [(863, 573), (864, 569), (890, 579), (921, 560), (396, 565), (403, 581), (410, 597), (843, 676), (907, 0)],
  [(754, 123), (755, 135), (912, 109), (922, 114), (10, 95), (71, 113), (80, 119), (82, 125), (84, 137), (695, 0)],
  [(821, 595), (825, 593), (863, 573), (864, 569), (890, 579), (1, 93), (19, 103), (20, 107), (22, 111), (23, 115), (24, 117), (29, 131), (30, 133), (882, 581), (919, 597), (902, 661), (904, 671), (907, 677), (909, 674), (813, 647), (531, 657), (562, 665), (589, 687), (590, 689), (732, 0)],
  [(821, 595), (825, 593), (863, 573), (864, 569), (890, 579), (924, 101), (923, 104), (2, 93), (32, 103), (38, 107), (40, 111), (41, 115), (42, 117), (48, 131), (49, 133), (919, 597), (902, 661), (904, 671), (907, 677), (909, 674), (813, 647), (531, 657), (562, 665), (589, 687), (590, 689), (732, 0)],
  [(754, 123), (797, 127), (821, 595), (863, 573), (864, 569), (890, 579), (910, 129), (924, 101), (925, 580), (923, 104), (403, 561), (422, 565), (473, 585), (478, 597), (2, 93), (32, 103), (38, 107), (40, 111), (41, 115), (42, 117), (48, 131), (49, 133), (733, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 841 then (if i < 781 then (if i < 761 then hintsAtPart0[i-741]?.getD [] else hintsAtPart1[i-761]?.getD []) else (if i < 801 then hintsAtPart2[i-781]?.getD [] else (if i < 821 then hintsAtPart3[i-801]?.getD [] else hintsAtPart4[i-821]?.getD []))) else (if i < 881 then (if i < 861 then hintsAtPart5[i-841]?.getD [] else hintsAtPart6[i-861]?.getD []) else (if i < 901 then hintsAtPart7[i-881]?.getD [] else (if i < 921 then hintsAtPart8[i-901]?.getD [] else hintsAtPart9[i-921]?.getD []))))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (741+i)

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
theorem allSeedsChunk736 : (List.range' 736 5).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 741) : testSeed i = true := by
  have partition : List.range 741 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 16) ++ (List.range' 624 16) ++ (List.range' 640 16) ++ (List.range' 656 16) ++ (List.range' 672 16) ++ (List.range' 688 16) ++ (List.range' 704 16) ++ (List.range' 720 16) ++ (List.range' 736 5) := by decide +kernel
  have all : (List.range 741).all testSeed = true := by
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
theorem allRupChunk180 : (List.range' 180 6).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 186) : testRup i = true := by
  have partition : List.range 186 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 12) ++ (List.range' 156 12) ++ (List.range' 168 12) ++ (List.range' 180 6) := by decide +kernel
  have all : (List.range 186).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144, allRupChunk156, allRupChunk168, allRupChunk180]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 741 926 allSeeds
  · intro j lo hi
    have check := allRup (j-741) (by omega)
    have e : 741+(j-741) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30690_aux

theorem PEqualNP.Outside.L_lib_30690 :
    let N : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [4, 15], [5, 16], [17, 18], [7, 8], [8, 19], [20, 21], [0, 10], [0, 22], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7, 18], [6, 7], [8, 9], [9, 10, 21], [9, 10], [0, 1]]
    ∀ M : List (List ℕ), M.length = 23 →
      (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 21 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30690_aux.verified M hM
