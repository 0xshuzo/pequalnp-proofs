import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30673_aux
def base : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 5], [5, 15], [16, 17], [7, 18], [19, 20], [9, 10], [10, 21], [0, 22], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [5, 6], [6, 7, 17], [6, 7], [7, 8], [8, 9, 20], [8, 9], [0, 10], [0, 1]]
def n : ℕ := 23
def s : ℕ := 11
def t : ℕ := 15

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
  [93, 105],
  [93, 109],
  [93, 113],
  [93, 117],
  [93, 119],
  [93, 123],
  [93, 129],
  [93, 137],
  [95, 103],
  [95, 105],
  [95, 107],
  [95, 109],
  [95, 111],
  [95, 113],
  [95, 115],
  [95, 117],
  [95, 119],
  [95, 121],
  [95, 123]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [95, 125],
  [95, 127],
  [95, 129],
  [95, 131],
  [95, 133],
  [95, 135],
  [95, 137],
  [103, 105],
  [103, 109],
  [103, 113],
  [103, 115],
  [103, 117],
  [103, 119],
  [103, 121],
  [103, 123],
  [103, 125],
  [103, 129],
  [103, 137],
  [105, 107],
  [105, 111]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [105, 115],
  [105, 117],
  [105, 119],
  [105, 121],
  [105, 123],
  [105, 125],
  [105, 127],
  [105, 131],
  [105, 133],
  [105, 135],
  [107, 109],
  [107, 113],
  [107, 119],
  [107, 129],
  [107, 137],
  [109, 111],
  [109, 115],
  [109, 117],
  [109, 119],
  [109, 121]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [109, 123],
  [109, 125],
  [109, 127],
  [109, 131],
  [109, 133],
  [109, 135],
  [111, 113],
  [111, 119],
  [111, 121],
  [111, 129],
  [111, 137],
  [113, 115],
  [113, 117],
  [113, 119],
  [113, 121],
  [113, 123],
  [113, 125],
  [113, 127],
  [113, 131],
  [113, 133]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [113, 135],
  [115, 117],
  [115, 119],
  [115, 123],
  [115, 129],
  [115, 137],
  [117, 119],
  [117, 121],
  [117, 125],
  [117, 127],
  [117, 129],
  [117, 131],
  [117, 133],
  [117, 135],
  [117, 137],
  [119, 121],
  [119, 123],
  [119, 125],
  [119, 127],
  [119, 129]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [119, 131],
  [119, 133],
  [119, 135],
  [119, 137],
  [121, 123],
  [121, 125],
  [121, 127],
  [121, 129],
  [121, 133],
  [121, 137],
  [123, 125],
  [123, 127],
  [123, 129],
  [123, 131],
  [123, 133],
  [123, 135],
  [123, 137],
  [125, 127],
  [125, 129],
  [125, 137]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [127, 129],
  [127, 137],
  [129, 131],
  [129, 133],
  [129, 135],
  [131, 137],
  [133, 137],
  [135, 137],
  [139, 143],
  [139, 151],
  [139, 153],
  [139, 155],
  [139, 157],
  [139, 161],
  [139, 163],
  [139, 165],
  [139, 169],
  [139, 171],
  [139, 173],
  [139, 175]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [139, 177],
  [139, 179],
  [139, 181],
  [143, 151],
  [143, 153],
  [143, 155],
  [143, 157],
  [143, 159],
  [143, 161],
  [143, 163],
  [143, 165],
  [143, 169],
  [143, 171],
  [143, 173],
  [143, 175],
  [143, 177],
  [143, 179],
  [143, 181],
  [143, 183],
  [151, 153]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [151, 155],
  [151, 157],
  [151, 161],
  [151, 167],
  [151, 171],
  [151, 179],
  [151, 181],
  [153, 155],
  [153, 157],
  [153, 161],
  [153, 163],
  [153, 165],
  [153, 169],
  [153, 173],
  [153, 175],
  [153, 177],
  [153, 181],
  [155, 157],
  [155, 169],
  [155, 171]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [155, 173],
  [155, 175],
  [155, 177],
  [155, 181],
  [157, 161],
  [157, 163],
  [157, 165],
  [157, 167],
  [157, 169],
  [157, 171],
  [157, 173],
  [157, 175],
  [157, 177],
  [157, 179],
  [157, 181],
  [161, 163],
  [161, 165],
  [161, 169],
  [161, 171],
  [161, 173]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [161, 175],
  [161, 177],
  [161, 181],
  [163, 167],
  [163, 171],
  [163, 179],
  [163, 181],
  [165, 167],
  [165, 171],
  [165, 179],
  [165, 181],
  [167, 173],
  [167, 175],
  [167, 177],
  [169, 179],
  [169, 181],
  [171, 173],
  [171, 175],
  [171, 177],
  [171, 179]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [171, 181],
  [173, 179],
  [173, 181],
  [175, 179],
  [175, 181],
  [177, 179],
  [177, 181],
  [179, 181],
  [185, 187],
  [185, 191],
  [185, 197],
  [185, 201],
  [185, 205],
  [185, 209],
  [185, 211],
  [185, 217],
  [185, 219],
  [185, 221],
  [185, 229],
  [187, 189]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [187, 199],
  [187, 203],
  [187, 209],
  [187, 217],
  [187, 225],
  [187, 227],
  [189, 191],
  [189, 197],
  [189, 201],
  [189, 205],
  [189, 211],
  [189, 217],
  [189, 221],
  [189, 229],
  [191, 199],
  [191, 203],
  [191, 209],
  [191, 217],
  [191, 219],
  [191, 223]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [191, 225],
  [191, 227],
  [197, 199],
  [197, 203],
  [197, 209],
  [197, 211],
  [197, 217],
  [197, 225],
  [197, 227],
  [199, 201],
  [199, 205],
  [199, 211],
  [199, 221],
  [199, 229],
  [201, 203],
  [201, 209],
  [201, 211],
  [201, 217],
  [201, 225],
  [201, 227]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [203, 205],
  [203, 209],
  [203, 211],
  [203, 217],
  [203, 219],
  [203, 221],
  [203, 229],
  [205, 209],
  [205, 217],
  [205, 225],
  [205, 227],
  [209, 211],
  [209, 219],
  [209, 221],
  [209, 225],
  [209, 227],
  [209, 229],
  [211, 217],
  [211, 219],
  [211, 221]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [211, 223],
  [211, 227],
  [217, 219],
  [217, 221],
  [217, 225],
  [217, 227],
  [217, 229],
  [219, 229],
  [221, 225],
  [221, 227],
  [223, 229],
  [225, 229],
  [227, 229],
  [415, 417],
  [415, 421],
  [415, 423],
  [415, 431],
  [415, 437],
  [415, 441],
  [415, 443]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [415, 451],
  [415, 455],
  [415, 459],
  [417, 419],
  [417, 423],
  [417, 427],
  [417, 431],
  [417, 439],
  [417, 445],
  [417, 451],
  [417, 455],
  [419, 421],
  [419, 437],
  [419, 441],
  [419, 443],
  [419, 459],
  [421, 423],
  [421, 427],
  [421, 431],
  [421, 439]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [421, 445],
  [421, 451],
  [421, 455],
  [423, 437],
  [423, 439],
  [423, 441],
  [423, 443],
  [423, 459],
  [427, 437],
  [427, 441],
  [427, 443],
  [427, 459],
  [431, 437],
  [431, 439],
  [431, 441],
  [431, 443],
  [431, 459],
  [437, 439],
  [437, 445],
  [437, 451]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [437, 455],
  [439, 441],
  [439, 443],
  [439, 451],
  [439, 455],
  [439, 459],
  [441, 445],
  [441, 451],
  [441, 455],
  [443, 445],
  [443, 451],
  [443, 455],
  [445, 459],
  [451, 459],
  [455, 459],
  [559, 561],
  [559, 565],
  [559, 569],
  [559, 573],
  [559, 579]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [559, 583],
  [559, 585],
  [559, 589],
  [559, 591],
  [559, 597],
  [561, 575],
  [561, 581],
  [565, 575],
  [565, 579],
  [565, 581],
  [565, 593],
  [569, 575],
  [569, 579],
  [569, 581],
  [569, 583],
  [569, 589],
  [573, 575],
  [573, 579],
  [573, 581],
  [573, 583]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [573, 589],
  [575, 583],
  [575, 585],
  [575, 589],
  [575, 591],
  [575, 597],
  [579, 581],
  [579, 583],
  [579, 589],
  [579, 597],
  [581, 583],
  [581, 589],
  [581, 591],
  [581, 597],
  [583, 593],
  [583, 597],
  [589, 593],
  [589, 597],
  [783, 785],
  [783, 789]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [783, 799],
  [783, 803],
  [783, 811],
  [783, 813],
  [783, 815],
  [783, 819],
  [783, 821],
  [783, 823],
  [783, 827],
  [785, 787],
  [785, 791],
  [785, 801],
  [785, 807],
  [785, 813],
  [785, 815],
  [785, 825],
  [787, 789],
  [787, 799],
  [787, 803],
  [787, 811]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [787, 813],
  [787, 815],
  [787, 819],
  [787, 821],
  [787, 823],
  [787, 827],
  [789, 791],
  [789, 801],
  [789, 807],
  [789, 809],
  [789, 813],
  [789, 815],
  [789, 825],
  [791, 799],
  [791, 801],
  [791, 803],
  [791, 805],
  [791, 807],
  [791, 809],
  [791, 811]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [791, 819],
  [791, 821],
  [791, 823],
  [791, 825],
  [791, 827],
  [799, 801],
  [799, 807],
  [799, 811],
  [799, 813],
  [799, 815],
  [799, 825],
  [801, 803],
  [801, 805],
  [801, 811],
  [801, 813],
  [801, 815],
  [801, 819],
  [801, 821],
  [801, 823],
  [801, 827]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [803, 807],
  [803, 811],
  [803, 813],
  [803, 815],
  [803, 825],
  [805, 807],
  [805, 813],
  [805, 815],
  [805, 825],
  [807, 811],
  [807, 813],
  [807, 815],
  [807, 819],
  [807, 821],
  [807, 823],
  [807, 827],
  [809, 813],
  [809, 815],
  [809, 819],
  [809, 823]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [811, 825],
  [813, 819],
  [813, 821],
  [813, 823],
  [813, 825],
  [813, 827],
  [815, 819],
  [815, 821],
  [815, 823],
  [815, 825],
  [815, 827],
  [819, 821],
  [819, 825],
  [821, 823],
  [821, 825],
  [823, 825],
  [825, 827],
  [921, 923],
  [921, 927],
  [921, 933]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [921, 941],
  [921, 943],
  [921, 947],
  [921, 955],
  [921, 957],
  [921, 959],
  [921, 965],
  [923, 925],
  [923, 929],
  [923, 933],
  [923, 941],
  [923, 945],
  [923, 951],
  [923, 953],
  [923, 957],
  [923, 963],
  [925, 927],
  [925, 933],
  [925, 941],
  [925, 943]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [925, 947],
  [925, 949],
  [925, 951],
  [925, 953],
  [925, 955],
  [925, 957],
  [925, 959],
  [925, 965],
  [927, 929],
  [927, 933],
  [927, 941],
  [927, 945],
  [927, 951],
  [927, 953],
  [927, 957],
  [927, 963],
  [929, 941],
  [929, 949],
  [929, 953],
  [929, 955]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [929, 959],
  [929, 965],
  [931, 933],
  [931, 951],
  [931, 957],
  [933, 941],
  [933, 943],
  [933, 945],
  [933, 947],
  [933, 949],
  [933, 955],
  [933, 963],
  [933, 965],
  [941, 945],
  [941, 951],
  [941, 955],
  [941, 957],
  [941, 959],
  [941, 963],
  [943, 945]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [943, 951],
  [943, 957],
  [943, 963],
  [945, 947],
  [945, 955],
  [945, 957],
  [945, 959],
  [945, 965],
  [947, 951],
  [947, 957],
  [947, 963],
  [949, 951],
  [949, 957],
  [951, 955],
  [951, 959],
  [951, 965],
  [953, 955],
  [953, 959],
  [955, 957],
  [955, 963]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [957, 959],
  [957, 963],
  [957, 965],
  [959, 963],
  [963, 965],
  [969, 971],
  [969, 975],
  [969, 979],
  [969, 983],
  [969, 991],
  [969, 997],
  [969, 1001],
  [969, 1003],
  [971, 973],
  [971, 983],
  [971, 989],
  [971, 993],
  [971, 995],
  [971, 1011],
  [973, 975]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [973, 979],
  [973, 983],
  [973, 991],
  [973, 995],
  [973, 997],
  [973, 1001],
  [973, 1003],
  [975, 989],
  [975, 993],
  [975, 995],
  [975, 1011],
  [979, 989],
  [979, 993],
  [979, 995],
  [979, 1011],
  [983, 989],
  [983, 991],
  [983, 993],
  [983, 995],
  [983, 1011]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [989, 991],
  [989, 995],
  [989, 997],
  [989, 1001],
  [989, 1003],
  [991, 993],
  [991, 995],
  [991, 1011],
  [993, 995],
  [993, 997],
  [993, 1001],
  [993, 1003],
  [995, 997],
  [995, 1001],
  [995, 1003],
  [995, 1005],
  [995, 1011],
  [997, 1011],
  [1001, 1011],
  [1003, 1011]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [94, 102, 104, 106, 108, 110, 112, 116, 120, 122, 124, 126, 128, 130, 132, 136],
  [186, 190, 196, 200, 204, 208, 210, 216, 218, 220, 228],
  [560, 564, 568, 572, 578, 580, 582, 584, 588, 590, 596],
  [970, 974, 978, 982, 990, 992, 996, 1000, 1002, 1004, 1010],
  [92, 102, 106, 110, 114, 116, 118, 124, 126, 130, 132, 134, 564, 568, 572, 580, 582, 588, 596],
  [94, 104, 108, 112, 116, 118, 120, 122, 124, 128, 136],
  [94, 102, 104, 108, 112, 116, 118, 120, 122, 126, 128, 136],
  [94, 114, 118, 120, 184, 188, 196, 198, 200, 202, 204, 208, 216, 218, 220, 222, 224, 226, 228],
  [186, 190, 196, 200, 204, 210, 218, 220, 224, 228],
  [94, 104, 108, 112, 114, 120, 126, 128, 130, 136, 184, 188, 198, 202, 208, 210, 216, 224, 226],
  [186, 190, 196, 200, 204, 208, 210, 216, 220, 228],
  [94, 114, 118, 120, 136, 184, 188, 196, 198, 200, 202, 204, 208, 216, 218, 220, 222, 224, 226],
  [94, 102, 104, 108, 112, 116, 118, 122, 124, 128, 132, 136],
  [92, 102, 104, 106, 110, 116, 122, 124, 126, 128, 130, 134, 568, 572, 574, 578, 580, 592, 596],
  [414, 418, 422, 426, 430, 438, 444, 450, 454],
  [560, 564, 568, 572, 578, 582, 588, 590, 596],
  [138, 142, 152, 156, 160, 166, 170, 178, 180],
  [138, 142, 150, 152, 156, 162, 164, 168, 170, 172, 174, 176, 180],
  [138, 142, 152, 156, 160, 162, 164, 172, 176, 178, 180],
  [138, 142, 150, 152, 156, 162, 168, 170, 172, 176, 416, 420, 430, 436, 440, 442, 450, 454, 458]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [138, 142, 160, 164, 172, 784, 788, 798, 800, 802, 806, 810, 812, 814, 818, 820, 822, 824, 826],
  [782, 786, 790, 800, 806, 812, 814, 818, 822, 824],
  [970, 974, 978, 982, 990, 994, 996, 1000, 1002],
  [782, 786, 790, 800, 806, 810, 812, 814, 818, 820, 824],
  [142, 150, 152, 154, 156, 168, 170, 172, 174, 176, 178, 414, 416, 420, 436, 438, 440, 442, 458],
  [92, 102, 104, 106, 108, 110, 112, 116, 122, 124, 126, 128, 130, 132, 134, 136, 574, 578, 580],
  [920, 924, 928, 932, 944, 950, 954, 956, 958, 962],
  [920, 924, 928, 932, 940, 944, 950, 952, 956, 962],
  [94, 108, 112, 114, 118, 120, 132, 136, 184, 188, 196, 198, 202, 208, 216, 218, 220, 222, 226],
  [790, 812, 814, 818, 820, 822, 920, 922, 924, 926, 930, 940, 942, 944, 946, 948, 954, 962, 964],
  [102, 120, 122, 124, 126, 782, 784, 786, 798, 800, 802, 804, 806, 808, 818, 820, 822, 824, 826],
  [142, 152, 160, 164, 172, 176, 178, 920, 922, 926, 932, 940, 944, 948, 950, 952, 956, 962, 964],
  [138, 150, 152, 154, 156, 158, 162, 168, 170, 172, 174, 176, 178, 180, 558, 574, 578, 580, 596],
  [138, 142, 152, 162, 166, 168, 170, 178, 180, 922, 926, 932, 940, 942, 946, 954, 956, 958, 964],
  [138, 150, 152, 154, 156, 158, 162, 168, 170, 172, 174, 176, 178, 180, 182, 558, 574, 578, 580],
  [150, 152, 154, 156, 168, 170, 172, 174, 176, 178, 180, 968, 970, 972, 988, 990, 992, 994, 1010],
  [142, 150, 152, 156, 162, 168, 170, 172, 174, 176, 178, 180, 968, 972, 982, 988, 992, 994, 1010],
  [138, 142, 156, 162, 164, 168, 172, 176, 180, 784, 788, 798, 802, 804, 810, 814, 818, 822, 826],
  [782, 786, 790, 800, 806, 808, 812, 814, 820, 824],
  [163]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [824, 822, 806, 812, 814, 818, 800, 142, 160, 138, 172, 164, 784, 788, 798, 802, 810, 820],
  [954, 932, 818, 820, 822, 812, 790, 922, 926, 940, 942, 946, 964, 152, 142, 178, 138, 170, 180, 168, 166, 814, 958],
  [927],
  [923, 956, 932, 944, 954, 920, 958, 962],
  [950, 924, 160, 172, 178, 152, 944, 164, 932, 176, 920, 956, 962, 142, 954, 958],
  [951, 956, 142, 152, 138, 170, 178, 180, 168, 166, 954, 922, 932, 958],
  [956, 166, 142, 152, 138, 170, 178, 180, 168, 954, 932, 958, 160, 172, 944, 164, 920, 962],
  [791, 164, 812, 814, 818, 142, 160, 138, 172, 822, 820],
  [957, 924, 820, 822, 818, 814, 812, 790, 922, 954, 944, 920, 962],
  [924, 950, 172, 178, 152, 944, 164, 932, 160, 920, 962, 142, 954, 958, 138, 170, 180, 168, 820, 822, 818, 814, 812, 922],
  [950, 922, 160, 172, 178, 152, 944, 164, 932, 920, 142, 962, 954, 822, 820, 818, 812, 138, 170, 180, 168, 814, 958],
  [922, 164, 820, 822, 818, 814, 812, 944, 920, 962, 160, 172, 178, 152, 954, 932, 142, 138, 170, 180, 168, 958],
  [165, 180, 138, 142, 160, 178, 170, 152],
  [963, 166, 822, 820, 818, 812, 932, 954, 922, 790, 152, 142, 178, 138, 170, 180, 168, 814, 958],
  [921, 940, 822, 820, 818, 812, 932, 166, 922, 790, 964, 152, 142, 178, 138, 170, 180, 168, 954, 814, 958],
  [940, 964, 822, 820, 818, 812, 932, 166, 922, 954, 152, 142, 178, 138, 170, 180, 814, 958, 160],
  [941, 962, 822, 818, 814, 812, 922, 820, 160, 172, 178, 152, 954, 932, 142, 138, 170, 180, 168, 958],
  [166, 922, 822, 818, 814, 812, 820, 160, 178, 152, 954, 932, 142, 138, 170, 180, 958],
  [167, 164, 138, 142, 160, 152, 178, 180],
  [923]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [137, 118, 116, 92, 564, 568, 572, 580, 582, 588, 596],
  [1011],
  [996, 1000, 978, 990, 970, 982, 1002, 974],
  [111, 104, 116, 118, 102, 94, 128, 124, 122, 136],
  [809, 786, 800, 806, 824, 818, 822, 782],
  [786, 782, 800, 806, 818, 822, 824, 122, 124, 102, 120, 126, 784, 798, 802, 820, 826],
  [789, 790, 800, 806, 812, 814, 818, 822, 824],
  [164, 802, 800, 806, 812, 814, 818, 822, 138, 172, 160, 142, 784, 798, 824, 820],
  [165, 142, 170, 180, 138, 160, 152],
  [811, 812, 800, 806, 824, 814, 818, 822],
  [787, 142, 806, 812, 814, 818, 822, 138, 172, 160, 800, 164, 824],
  [142, 790, 806, 812, 814, 818, 822, 138, 172, 160, 824, 800, 170, 180, 152],
  [812, 814, 172, 818, 160, 138, 142, 822, 806, 824, 800, 170, 180, 152],
  [178, 142, 138, 160, 152, 180, 170, 156],
  [127],
  [124, 102, 122, 808, 786, 784, 798, 800, 802, 782, 806, 804, 818, 820, 822, 824, 826],
  [102, 122, 808, 786, 784, 798, 800, 802, 782, 806, 804, 818, 820, 822, 824, 826],
  [216, 196, 200, 204, 208, 210, 186, 218, 220, 94, 112, 114, 120, 128, 130, 136, 104, 108, 188, 202, 184, 224, 226],
  [196, 184, 200, 204, 210, 218, 220, 224, 208, 94, 112, 114, 120, 128, 130, 136, 104, 108, 188, 202, 186, 226],
  [185]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [114, 108, 120, 94, 200, 204, 208, 196, 220, 228, 128, 112, 136, 104, 216, 210, 186],
  [108, 112, 94, 128, 104, 136, 120, 200, 204, 208, 196, 220, 228, 216, 210, 186],
  [109, 198, 120, 94, 216, 188, 200, 202, 204, 208, 196, 218, 220, 222, 224, 226, 228],
  [228, 104, 120, 94, 200, 204, 208, 196, 220, 128, 216, 136, 210, 186],
  [114, 108, 128, 120, 136, 104, 94, 208, 210, 200, 204, 220, 186, 216, 196],
  [782, 798, 800, 824, 806, 818, 822, 122, 124, 120, 102, 784, 802, 820, 786],
  [160, 180, 152, 138, 170, 142, 812, 818, 814, 822, 806, 824, 800],
  [180, 138, 152, 142, 164, 170, 812, 818, 814, 822, 806, 824, 800],
  [152, 170, 180, 138, 142, 812, 818, 814, 822, 806, 824, 800],
  [820, 172, 806, 800, 138, 818, 822, 812, 814, 160, 142, 164, 824],
  [153, 142, 800, 824, 806, 814, 818, 822, 138, 812],
  [142, 812, 180, 138, 818, 814, 822, 806, 824, 800],
  [581],
  [559],
  [115, 108, 136, 120, 118, 94, 116, 102, 122],
  [209, 190, 196, 200, 220, 224, 218],
  [121],
  [227, 216, 200, 208, 204, 196, 220, 190],
  [583, 572, 568, 92, 106, 102, 116, 122, 134, 110, 128, 130, 124, 104, 596],
  [572, 568, 124, 92, 106, 102, 116, 122, 134, 110, 128, 130, 104, 596, 132, 118, 114, 588]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [989],
  [973],
  [201, 108, 136, 94, 104, 130, 114, 128, 112],
  [198, 202, 118, 210, 216, 208, 94, 224, 226, 136, 108, 104, 130, 114, 128, 112],
  [202, 226, 128, 94, 114, 130, 104, 108, 112, 208, 210, 224, 136, 118, 216],
  [203],
  [115],
  [596, 574, 116, 578, 122, 92, 102, 568, 134, 110, 128, 130, 124, 104, 106, 572, 132, 118],
  [589, 116, 122, 92, 102, 134, 110, 128, 130, 124, 104, 106, 118, 132],
  [813, 806, 122, 800, 102, 818, 822, 824],
  [806, 824, 122, 800, 818, 822, 102, 138, 180, 142],
  [933, 812, 814, 790, 818, 820, 822],
  [954, 812, 814, 818, 820, 822, 790, 170, 152, 178, 166, 142, 138, 160, 180],
  [821],
  [955],
  [160, 178, 814, 790, 818, 822, 152, 170, 142, 138, 812, 180],
  [161],
  [170, 152, 180, 138, 164, 142, 790, 814, 822, 818, 812],
  [152, 818, 138, 142, 164, 790, 814, 822, 180, 812],
  [801, 156, 180, 138, 142, 164, 168, 172, 176, 814, 818, 822]
]

def rowsAtPart39 : Array (List ℕ) := #[
  [789],
  [825, 142, 138, 180, 164, 168, 172, 176, 156, 814, 818, 822],
  [142, 138, 180, 164, 814, 818, 822, 812, 790],
  [165],
  [142, 812, 818, 814, 822, 138, 152, 180],
  [125],
  [135],
  [597, 180, 138, 150, 156, 174, 168, 172, 154, 170, 182, 158, 176, 178, 152],
  [578, 596, 138, 180, 150, 156, 176, 158, 172, 168, 154, 174, 170, 178, 152],
  [579, 132, 116, 102, 92, 130, 118, 106, 110],
  [227],
  [93],
  [133, 112, 94, 122, 136, 118, 116],
  [155],
  [175],
  [151],
  [133],
  [111, 102, 116, 118, 136, 94, 122],
  [109, 579],
  [107, 94, 116, 122, 108, 136, 118, 102]
]

def rowsAtPart40 : Array (List ℕ) := #[
  [94, 102, 116, 122, 136, 118, 579, 110],
  [103],
  [178, 152, 138, 180, 156, 168, 170, 578],
  [818, 822, 138, 814, 180, 142, 122, 168, 172, 176, 156],
  [819],
  [790, 812, 814, 806, 138, 180, 142],
  [812, 814, 806, 180, 138, 142],
  [211, 94, 118, 108, 112, 136],
  [216, 208, 94, 108, 136, 104, 112, 130, 128, 118],
  [208, 94, 118, 136, 104, 128, 108, 112, 130],
  [123],
  [209],
  [815],
  [583, 106, 116, 130, 110, 128, 104],
  [95],
  [799],
  [803],
  [983, 180, 156, 170, 152, 168, 178, 172, 176],
  [993],
  [969, 1002, 970, 978, 990, 994, 982]
]

def rowsAtPart41 : Array (List ℕ) := #[
  [117],
  [415, 416, 152, 170, 142, 172, 168, 176, 156, 440, 436, 430, 442, 138, 458],
  [454, 450, 422, 430, 138, 152, 170, 142, 172, 168, 176, 156, 440, 436, 442, 416, 458],
  [417],
  [441, 422, 430, 414, 438, 454, 450],
  [118, 136, 579],
  [177],
  [180, 142, 152, 170, 138, 156],
  [119],
  [437],
  [445, 440, 454, 138, 152, 156, 142, 430, 170, 450],
  [459, 438, 430, 414, 454, 422, 450, 444],
  [438, 454, 430, 414, 422, 450, 138, 152, 156, 142, 170],
  [454, 414, 138, 152, 156, 142, 430, 450, 170, 422],
  [414, 142, 152, 156, 170, 178, 138, 430, 450, 422],
  [142, 170, 152, 156, 430, 138, 178, 450, 422],
  [812, 142, 138, 180, 152],
  [813],
  [423, 170, 156, 152, 168, 172, 142, 178],
  [431, 170, 156, 152, 168, 172, 142, 178]
]

def rowsAtPart42 : Array (List ℕ) := #[
  [142, 152, 138],
  [152, 138],
  [138],
  [994, 990],
  [990],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 420 then (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 140 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []) else (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])))) else (if i < 300 then (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []))) else (if i < 360 then (if i < 320 then rowsAtPart15[i-300]?.getD [] else (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD [])) else (if i < 380 then rowsAtPart18[i-360]?.getD [] else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD []))))) else (if i < 640 then (if i < 520 then (if i < 460 then (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD []) else (if i < 480 then rowsAtPart23[i-460]?.getD [] else (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD []))) else (if i < 580 then (if i < 540 then rowsAtPart26[i-520]?.getD [] else (if i < 560 then rowsAtPart27[i-540]?.getD [] else rowsAtPart28[i-560]?.getD [])) else (if i < 600 then rowsAtPart29[i-580]?.getD [] else (if i < 620 then rowsAtPart30[i-600]?.getD [] else rowsAtPart31[i-620]?.getD [])))) else (if i < 740 then (if i < 680 then (if i < 660 then rowsAtPart32[i-640]?.getD [] else rowsAtPart33[i-660]?.getD []) else (if i < 700 then rowsAtPart34[i-680]?.getD [] else (if i < 720 then rowsAtPart35[i-700]?.getD [] else rowsAtPart36[i-720]?.getD []))) else (if i < 800 then (if i < 760 then rowsAtPart37[i-740]?.getD [] else (if i < 780 then rowsAtPart38[i-760]?.getD [] else rowsAtPart39[i-780]?.getD [])) else (if i < 820 then rowsAtPart40[i-800]?.getD [] else (if i < 840 then rowsAtPart41[i-820]?.getD [] else rowsAtPart42[i-840]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 2, 0, 1),
  (1, 2, 0, 6),
  (1, 2, 0, 8),
  (1, 2, 0, 10),
  (1, 2, 0, 12),
  (1, 2, 0, 13),
  (1, 2, 0, 15),
  (1, 2, 0, 18),
  (1, 2, 0, 22),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 10),
  (1, 2, 1, 11),
  (1, 2, 1, 12),
  (1, 2, 1, 13),
  (1, 2, 1, 14),
  (1, 2, 1, 15)
]

def keysAtPart1 : Array (Key) := #[
  (1, 2, 1, 16),
  (1, 2, 1, 17),
  (1, 2, 1, 18),
  (1, 2, 1, 19),
  (1, 2, 1, 20),
  (1, 2, 1, 21),
  (1, 2, 1, 22),
  (1, 2, 5, 6),
  (1, 2, 5, 8),
  (1, 2, 5, 10),
  (1, 2, 5, 11),
  (1, 2, 5, 12),
  (1, 2, 5, 13),
  (1, 2, 5, 14),
  (1, 2, 5, 15),
  (1, 2, 5, 16),
  (1, 2, 5, 18),
  (1, 2, 5, 22),
  (1, 2, 6, 7),
  (1, 2, 6, 9)
]

def keysAtPart2 : Array (Key) := #[
  (1, 2, 6, 11),
  (1, 2, 6, 12),
  (1, 2, 6, 13),
  (1, 2, 6, 14),
  (1, 2, 6, 15),
  (1, 2, 6, 16),
  (1, 2, 6, 17),
  (1, 2, 6, 19),
  (1, 2, 6, 20),
  (1, 2, 6, 21),
  (1, 2, 7, 8),
  (1, 2, 7, 10),
  (1, 2, 7, 13),
  (1, 2, 7, 18),
  (1, 2, 7, 22),
  (1, 2, 8, 9),
  (1, 2, 8, 11),
  (1, 2, 8, 12),
  (1, 2, 8, 13),
  (1, 2, 8, 14)
]

def keysAtPart3 : Array (Key) := #[
  (1, 2, 8, 15),
  (1, 2, 8, 16),
  (1, 2, 8, 17),
  (1, 2, 8, 19),
  (1, 2, 8, 20),
  (1, 2, 8, 21),
  (1, 2, 9, 10),
  (1, 2, 9, 13),
  (1, 2, 9, 14),
  (1, 2, 9, 18),
  (1, 2, 9, 22),
  (1, 2, 10, 11),
  (1, 2, 10, 12),
  (1, 2, 10, 13),
  (1, 2, 10, 14),
  (1, 2, 10, 15),
  (1, 2, 10, 16),
  (1, 2, 10, 17),
  (1, 2, 10, 19),
  (1, 2, 10, 20)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 10, 21),
  (1, 2, 11, 12),
  (1, 2, 11, 13),
  (1, 2, 11, 15),
  (1, 2, 11, 18),
  (1, 2, 11, 22),
  (1, 2, 12, 13),
  (1, 2, 12, 14),
  (1, 2, 12, 16),
  (1, 2, 12, 17),
  (1, 2, 12, 18),
  (1, 2, 12, 19),
  (1, 2, 12, 20),
  (1, 2, 12, 21),
  (1, 2, 12, 22),
  (1, 2, 13, 14),
  (1, 2, 13, 15),
  (1, 2, 13, 16),
  (1, 2, 13, 17),
  (1, 2, 13, 18)
]

def keysAtPart5 : Array (Key) := #[
  (1, 2, 13, 19),
  (1, 2, 13, 20),
  (1, 2, 13, 21),
  (1, 2, 13, 22),
  (1, 2, 14, 15),
  (1, 2, 14, 16),
  (1, 2, 14, 17),
  (1, 2, 14, 18),
  (1, 2, 14, 20),
  (1, 2, 14, 22),
  (1, 2, 15, 16),
  (1, 2, 15, 17),
  (1, 2, 15, 18),
  (1, 2, 15, 19),
  (1, 2, 15, 20),
  (1, 2, 15, 21),
  (1, 2, 15, 22),
  (1, 2, 16, 17),
  (1, 2, 16, 18),
  (1, 2, 16, 22)
]

def keysAtPart6 : Array (Key) := #[
  (1, 2, 17, 18),
  (1, 2, 17, 22),
  (1, 2, 18, 19),
  (1, 2, 18, 20),
  (1, 2, 18, 21),
  (1, 2, 19, 22),
  (1, 2, 20, 22),
  (1, 2, 21, 22),
  (1, 3, 0, 2),
  (1, 3, 0, 6),
  (1, 3, 0, 7),
  (1, 3, 0, 8),
  (1, 3, 0, 9),
  (1, 3, 0, 11),
  (1, 3, 0, 12),
  (1, 3, 0, 13),
  (1, 3, 0, 15),
  (1, 3, 0, 16),
  (1, 3, 0, 17),
  (1, 3, 0, 18)
]

def keysAtPart7 : Array (Key) := #[
  (1, 3, 0, 19),
  (1, 3, 0, 20),
  (1, 3, 0, 21),
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 11),
  (1, 3, 2, 12),
  (1, 3, 2, 13),
  (1, 3, 2, 15),
  (1, 3, 2, 16),
  (1, 3, 2, 17),
  (1, 3, 2, 18),
  (1, 3, 2, 19),
  (1, 3, 2, 20),
  (1, 3, 2, 21),
  (1, 3, 2, 22),
  (1, 3, 6, 7)
]

def keysAtPart8 : Array (Key) := #[
  (1, 3, 6, 8),
  (1, 3, 6, 9),
  (1, 3, 6, 11),
  (1, 3, 6, 14),
  (1, 3, 6, 16),
  (1, 3, 6, 20),
  (1, 3, 6, 21),
  (1, 3, 7, 8),
  (1, 3, 7, 9),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 7, 13),
  (1, 3, 7, 15),
  (1, 3, 7, 17),
  (1, 3, 7, 18),
  (1, 3, 7, 19),
  (1, 3, 7, 21),
  (1, 3, 8, 9),
  (1, 3, 8, 15),
  (1, 3, 8, 16)
]

def keysAtPart9 : Array (Key) := #[
  (1, 3, 8, 17),
  (1, 3, 8, 18),
  (1, 3, 8, 19),
  (1, 3, 8, 21),
  (1, 3, 9, 11),
  (1, 3, 9, 12),
  (1, 3, 9, 13),
  (1, 3, 9, 14),
  (1, 3, 9, 15),
  (1, 3, 9, 16),
  (1, 3, 9, 17),
  (1, 3, 9, 18),
  (1, 3, 9, 19),
  (1, 3, 9, 20),
  (1, 3, 9, 21),
  (1, 3, 11, 12),
  (1, 3, 11, 13),
  (1, 3, 11, 15),
  (1, 3, 11, 16),
  (1, 3, 11, 17)
]

def keysAtPart10 : Array (Key) := #[
  (1, 3, 11, 18),
  (1, 3, 11, 19),
  (1, 3, 11, 21),
  (1, 3, 12, 14),
  (1, 3, 12, 16),
  (1, 3, 12, 20),
  (1, 3, 12, 21),
  (1, 3, 13, 14),
  (1, 3, 13, 16),
  (1, 3, 13, 20),
  (1, 3, 13, 21),
  (1, 3, 14, 17),
  (1, 3, 14, 18),
  (1, 3, 14, 19),
  (1, 3, 15, 20),
  (1, 3, 15, 21),
  (1, 3, 16, 17),
  (1, 3, 16, 18),
  (1, 3, 16, 19),
  (1, 3, 16, 20)
]

def keysAtPart11 : Array (Key) := #[
  (1, 3, 16, 21),
  (1, 3, 17, 20),
  (1, 3, 17, 21),
  (1, 3, 18, 20),
  (1, 3, 18, 21),
  (1, 3, 19, 20),
  (1, 3, 19, 21),
  (1, 3, 20, 21),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 6),
  (1, 4, 0, 8),
  (1, 4, 0, 10),
  (1, 4, 0, 12),
  (1, 4, 0, 13),
  (1, 4, 0, 16),
  (1, 4, 0, 17),
  (1, 4, 0, 18),
  (1, 4, 0, 22),
  (1, 4, 1, 2)
]

def keysAtPart12 : Array (Key) := #[
  (1, 4, 1, 7),
  (1, 4, 1, 9),
  (1, 4, 1, 12),
  (1, 4, 1, 16),
  (1, 4, 1, 20),
  (1, 4, 1, 21),
  (1, 4, 2, 3),
  (1, 4, 2, 6),
  (1, 4, 2, 8),
  (1, 4, 2, 10),
  (1, 4, 2, 13),
  (1, 4, 2, 16),
  (1, 4, 2, 18),
  (1, 4, 2, 22),
  (1, 4, 3, 7),
  (1, 4, 3, 9),
  (1, 4, 3, 12),
  (1, 4, 3, 16),
  (1, 4, 3, 17),
  (1, 4, 3, 19)
]

def keysAtPart13 : Array (Key) := #[
  (1, 4, 3, 20),
  (1, 4, 3, 21),
  (1, 4, 6, 7),
  (1, 4, 6, 9),
  (1, 4, 6, 12),
  (1, 4, 6, 13),
  (1, 4, 6, 16),
  (1, 4, 6, 20),
  (1, 4, 6, 21),
  (1, 4, 7, 8),
  (1, 4, 7, 10),
  (1, 4, 7, 13),
  (1, 4, 7, 18),
  (1, 4, 7, 22),
  (1, 4, 8, 9),
  (1, 4, 8, 12),
  (1, 4, 8, 13),
  (1, 4, 8, 16),
  (1, 4, 8, 20),
  (1, 4, 8, 21)
]

def keysAtPart14 : Array (Key) := #[
  (1, 4, 9, 10),
  (1, 4, 9, 12),
  (1, 4, 9, 13),
  (1, 4, 9, 16),
  (1, 4, 9, 17),
  (1, 4, 9, 18),
  (1, 4, 9, 22),
  (1, 4, 10, 12),
  (1, 4, 10, 16),
  (1, 4, 10, 20),
  (1, 4, 10, 21),
  (1, 4, 12, 13),
  (1, 4, 12, 17),
  (1, 4, 12, 18),
  (1, 4, 12, 20),
  (1, 4, 12, 21),
  (1, 4, 12, 22),
  (1, 4, 13, 16),
  (1, 4, 13, 17),
  (1, 4, 13, 18)
]

def keysAtPart15 : Array (Key) := #[
  (1, 4, 13, 19),
  (1, 4, 13, 21),
  (1, 4, 16, 17),
  (1, 4, 16, 18),
  (1, 4, 16, 20),
  (1, 4, 16, 21),
  (1, 4, 16, 22),
  (1, 4, 17, 22),
  (1, 4, 18, 20),
  (1, 4, 18, 21),
  (1, 4, 19, 22),
  (1, 4, 20, 22),
  (1, 4, 21, 22),
  (1, 9, 0, 1),
  (1, 9, 0, 3),
  (1, 9, 0, 4),
  (1, 9, 0, 8),
  (1, 9, 0, 11),
  (1, 9, 0, 13),
  (1, 9, 0, 14)
]

def keysAtPart16 : Array (Key) := #[
  (1, 9, 0, 18),
  (1, 9, 0, 20),
  (1, 9, 0, 22),
  (1, 9, 1, 2),
  (1, 9, 1, 4),
  (1, 9, 1, 6),
  (1, 9, 1, 8),
  (1, 9, 1, 12),
  (1, 9, 1, 15),
  (1, 9, 1, 18),
  (1, 9, 1, 20),
  (1, 9, 2, 3),
  (1, 9, 2, 11),
  (1, 9, 2, 13),
  (1, 9, 2, 14),
  (1, 9, 2, 22),
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 8),
  (1, 9, 3, 12)
]

def keysAtPart17 : Array (Key) := #[
  (1, 9, 3, 15),
  (1, 9, 3, 18),
  (1, 9, 3, 20),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 4, 13),
  (1, 9, 4, 14),
  (1, 9, 4, 22),
  (1, 9, 6, 11),
  (1, 9, 6, 13),
  (1, 9, 6, 14),
  (1, 9, 6, 22),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 8, 14),
  (1, 9, 8, 22),
  (1, 9, 11, 12),
  (1, 9, 11, 15),
  (1, 9, 11, 18)
]

def keysAtPart18 : Array (Key) := #[
  (1, 9, 11, 20),
  (1, 9, 12, 13),
  (1, 9, 12, 14),
  (1, 9, 12, 18),
  (1, 9, 12, 20),
  (1, 9, 12, 22),
  (1, 9, 13, 15),
  (1, 9, 13, 18),
  (1, 9, 13, 20),
  (1, 9, 14, 15),
  (1, 9, 14, 18),
  (1, 9, 14, 20),
  (1, 9, 15, 22),
  (1, 9, 18, 22),
  (1, 9, 20, 22),
  (1, 12, 3, 4),
  (1, 12, 3, 6),
  (1, 12, 3, 8),
  (1, 12, 3, 10),
  (1, 12, 3, 13)
]

def keysAtPart19 : Array (Key) := #[
  (1, 12, 3, 15),
  (1, 12, 3, 16),
  (1, 12, 3, 18),
  (1, 12, 3, 19),
  (1, 12, 3, 22),
  (1, 12, 4, 11),
  (1, 12, 4, 14),
  (1, 12, 6, 11),
  (1, 12, 6, 13),
  (1, 12, 6, 14),
  (1, 12, 6, 20),
  (1, 12, 8, 11),
  (1, 12, 8, 13),
  (1, 12, 8, 14),
  (1, 12, 8, 15),
  (1, 12, 8, 18),
  (1, 12, 10, 11),
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 10, 15)
]

def keysAtPart20 : Array (Key) := #[
  (1, 12, 10, 18),
  (1, 12, 11, 15),
  (1, 12, 11, 16),
  (1, 12, 11, 18),
  (1, 12, 11, 19),
  (1, 12, 11, 22),
  (1, 12, 13, 14),
  (1, 12, 13, 15),
  (1, 12, 13, 18),
  (1, 12, 13, 22),
  (1, 12, 14, 15),
  (1, 12, 14, 18),
  (1, 12, 14, 19),
  (1, 12, 14, 22),
  (1, 12, 15, 20),
  (1, 12, 15, 22),
  (1, 12, 18, 20),
  (1, 12, 18, 22),
  (1, 17, 0, 1),
  (1, 17, 0, 3)
]

def keysAtPart21 : Array (Key) := #[
  (1, 17, 0, 8),
  (1, 17, 0, 10),
  (1, 17, 0, 14),
  (1, 17, 0, 15),
  (1, 17, 0, 16),
  (1, 17, 0, 18),
  (1, 17, 0, 19),
  (1, 17, 0, 20),
  (1, 17, 0, 22),
  (1, 17, 1, 2),
  (1, 17, 1, 4),
  (1, 17, 1, 9),
  (1, 17, 1, 12),
  (1, 17, 1, 15),
  (1, 17, 1, 16),
  (1, 17, 1, 21),
  (1, 17, 2, 3),
  (1, 17, 2, 8),
  (1, 17, 2, 10),
  (1, 17, 2, 14)
]

def keysAtPart22 : Array (Key) := #[
  (1, 17, 2, 15),
  (1, 17, 2, 16),
  (1, 17, 2, 18),
  (1, 17, 2, 19),
  (1, 17, 2, 20),
  (1, 17, 2, 22),
  (1, 17, 3, 4),
  (1, 17, 3, 9),
  (1, 17, 3, 12),
  (1, 17, 3, 13),
  (1, 17, 3, 15),
  (1, 17, 3, 16),
  (1, 17, 3, 21),
  (1, 17, 4, 8),
  (1, 17, 4, 9),
  (1, 17, 4, 10),
  (1, 17, 4, 11),
  (1, 17, 4, 12),
  (1, 17, 4, 13),
  (1, 17, 4, 14)
]

def keysAtPart23 : Array (Key) := #[
  (1, 17, 4, 18),
  (1, 17, 4, 19),
  (1, 17, 4, 20),
  (1, 17, 4, 21),
  (1, 17, 4, 22),
  (1, 17, 8, 9),
  (1, 17, 8, 12),
  (1, 17, 8, 14),
  (1, 17, 8, 15),
  (1, 17, 8, 16),
  (1, 17, 8, 21),
  (1, 17, 9, 10),
  (1, 17, 9, 11),
  (1, 17, 9, 14),
  (1, 17, 9, 15),
  (1, 17, 9, 16),
  (1, 17, 9, 18),
  (1, 17, 9, 19),
  (1, 17, 9, 20),
  (1, 17, 9, 22)
]

def keysAtPart24 : Array (Key) := #[
  (1, 17, 10, 12),
  (1, 17, 10, 14),
  (1, 17, 10, 15),
  (1, 17, 10, 16),
  (1, 17, 10, 21),
  (1, 17, 11, 12),
  (1, 17, 11, 15),
  (1, 17, 11, 16),
  (1, 17, 11, 21),
  (1, 17, 12, 14),
  (1, 17, 12, 15),
  (1, 17, 12, 16),
  (1, 17, 12, 18),
  (1, 17, 12, 19),
  (1, 17, 12, 20),
  (1, 17, 12, 22),
  (1, 17, 13, 15),
  (1, 17, 13, 16),
  (1, 17, 13, 18),
  (1, 17, 13, 20)
]

def keysAtPart25 : Array (Key) := #[
  (1, 17, 14, 21),
  (1, 17, 15, 18),
  (1, 17, 15, 19),
  (1, 17, 15, 20),
  (1, 17, 15, 21),
  (1, 17, 15, 22),
  (1, 17, 16, 18),
  (1, 17, 16, 19),
  (1, 17, 16, 20),
  (1, 17, 16, 21),
  (1, 17, 16, 22),
  (1, 17, 18, 19),
  (1, 17, 18, 21),
  (1, 17, 19, 20),
  (1, 17, 19, 21),
  (1, 17, 20, 21),
  (1, 17, 21, 22),
  (1, 20, 0, 1),
  (1, 20, 0, 3),
  (1, 20, 0, 6)
]

def keysAtPart26 : Array (Key) := #[
  (1, 20, 0, 10),
  (1, 20, 0, 11),
  (1, 20, 0, 13),
  (1, 20, 0, 17),
  (1, 20, 0, 18),
  (1, 20, 0, 19),
  (1, 20, 0, 22),
  (1, 20, 1, 2),
  (1, 20, 1, 4),
  (1, 20, 1, 6),
  (1, 20, 1, 10),
  (1, 20, 1, 12),
  (1, 20, 1, 15),
  (1, 20, 1, 16),
  (1, 20, 1, 18),
  (1, 20, 1, 21),
  (1, 20, 2, 3),
  (1, 20, 2, 6),
  (1, 20, 2, 10),
  (1, 20, 2, 11)
]

def keysAtPart27 : Array (Key) := #[
  (1, 20, 2, 13),
  (1, 20, 2, 14),
  (1, 20, 2, 15),
  (1, 20, 2, 16),
  (1, 20, 2, 17),
  (1, 20, 2, 18),
  (1, 20, 2, 19),
  (1, 20, 2, 22),
  (1, 20, 3, 4),
  (1, 20, 3, 6),
  (1, 20, 3, 10),
  (1, 20, 3, 12),
  (1, 20, 3, 15),
  (1, 20, 3, 16),
  (1, 20, 3, 18),
  (1, 20, 3, 21),
  (1, 20, 4, 10),
  (1, 20, 4, 14),
  (1, 20, 4, 16),
  (1, 20, 4, 17)
]

def keysAtPart28 : Array (Key) := #[
  (1, 20, 4, 19),
  (1, 20, 4, 22),
  (1, 20, 5, 6),
  (1, 20, 5, 15),
  (1, 20, 5, 18),
  (1, 20, 6, 10),
  (1, 20, 6, 11),
  (1, 20, 6, 12),
  (1, 20, 6, 13),
  (1, 20, 6, 14),
  (1, 20, 6, 17),
  (1, 20, 6, 21),
  (1, 20, 6, 22),
  (1, 20, 10, 12),
  (1, 20, 10, 15),
  (1, 20, 10, 17),
  (1, 20, 10, 18),
  (1, 20, 10, 19),
  (1, 20, 10, 21),
  (1, 20, 11, 12)
]

def keysAtPart29 : Array (Key) := #[
  (1, 20, 11, 15),
  (1, 20, 11, 18),
  (1, 20, 11, 21),
  (1, 20, 12, 13),
  (1, 20, 12, 17),
  (1, 20, 12, 18),
  (1, 20, 12, 19),
  (1, 20, 12, 22),
  (1, 20, 13, 15),
  (1, 20, 13, 18),
  (1, 20, 13, 21),
  (1, 20, 14, 15),
  (1, 20, 14, 18),
  (1, 20, 15, 17),
  (1, 20, 15, 19),
  (1, 20, 15, 22),
  (1, 20, 16, 17),
  (1, 20, 16, 19),
  (1, 20, 17, 18),
  (1, 20, 17, 21)
]

def keysAtPart30 : Array (Key) := #[
  (1, 20, 18, 19),
  (1, 20, 18, 21),
  (1, 20, 18, 22),
  (1, 20, 19, 21),
  (1, 20, 21, 22),
  (1, 21, 1, 2),
  (1, 21, 1, 4),
  (1, 21, 1, 6),
  (1, 21, 1, 8),
  (1, 21, 1, 12),
  (1, 21, 1, 15),
  (1, 21, 1, 17),
  (1, 21, 1, 18),
  (1, 21, 2, 3),
  (1, 21, 2, 8),
  (1, 21, 2, 11),
  (1, 21, 2, 13),
  (1, 21, 2, 14),
  (1, 21, 2, 22),
  (1, 21, 3, 4)
]

def keysAtPart31 : Array (Key) := #[
  (1, 21, 3, 6),
  (1, 21, 3, 8),
  (1, 21, 3, 12),
  (1, 21, 3, 14),
  (1, 21, 3, 15),
  (1, 21, 3, 17),
  (1, 21, 3, 18),
  (1, 21, 4, 11),
  (1, 21, 4, 13),
  (1, 21, 4, 14),
  (1, 21, 4, 22),
  (1, 21, 6, 11),
  (1, 21, 6, 13),
  (1, 21, 6, 14),
  (1, 21, 6, 22),
  (1, 21, 8, 11),
  (1, 21, 8, 12),
  (1, 21, 8, 13),
  (1, 21, 8, 14),
  (1, 21, 8, 22)
]

def keysAtPart32 : Array (Key) := #[
  (1, 21, 11, 12),
  (1, 21, 11, 14),
  (1, 21, 11, 15),
  (1, 21, 11, 17),
  (1, 21, 11, 18),
  (1, 21, 12, 13),
  (1, 21, 12, 14),
  (1, 21, 12, 22),
  (1, 21, 13, 14),
  (1, 21, 13, 15),
  (1, 21, 13, 17),
  (1, 21, 13, 18),
  (1, 21, 14, 15),
  (1, 21, 14, 17),
  (1, 21, 14, 18),
  (1, 21, 14, 19),
  (1, 21, 14, 22),
  (1, 21, 15, 22),
  (1, 21, 17, 22),
  (1, 21, 18, 22)
]

def keysAtPart33 : Array (Key) := #[
  (2, 2107397, 0, 0),
  (2, 3689109, 0, 0),
  (2, 3283625, 0, 0),
  (2, 3230378, 0, 0),
  (2, 3881657, 0, 0),
  (2, 3803813, 0, 0),
  (2, 3738245, 0, 0),
  (2, 26650, 0, 0),
  (2, 2710165, 0, 0),
  (2, 5131610, 0, 0),
  (2, 3820181, 0, 0),
  (2, 4220954, 0, 0),
  (2, 2771589, 0, 0),
  (2, 5270790, 0, 0),
  (2, 4942506, 0, 0),
  (2, 3365545, 0, 0),
  (2, 3230389, 0, 0),
  (2, 5262602, 0, 0),
  (2, 3816117, 0, 0),
  (2, 7630090, 0, 0)
]

def keysAtPart34 : Array (Key) := #[
  (2, 141365, 0, 0),
  (2, 4877610, 0, 0),
  (2, 7940778, 0, 0),
  (2, 5385514, 0, 0),
  (2, 6323211, 0, 0),
  (2, 26630, 0, 0),
  (2, 5336234, 0, 0),
  (2, 5925034, 0, 0),
  (2, 5270810, 0, 0),
  (2, 6455087, 0, 0),
  (2, 8142791, 0, 0),
  (2, 1714356, 0, 0),
  (2, 4220942, 0, 0),
  (2, 5123914, 0, 0),
  (2, 26638, 0, 0),
  (2, 4226063, 0, 0),
  (2, 4222219, 0, 0),
  (2, 5590474, 0, 0),
  (2, 5655850, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 340 then (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0)))) else (if i < 240 then (if i < 200 then (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0)) else (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0))) else (if i < 280 then (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0)) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0)))))) else (if i < 520 then (if i < 420 then (if i < 380 then (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0)) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0))) else (if i < 460 then (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else keysAtPart22[i-440]?.getD (3,0,0,0)) else (if i < 480 then keysAtPart23[i-460]?.getD (3,0,0,0) else (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else keysAtPart25[i-500]?.getD (3,0,0,0))))) else (if i < 600 then (if i < 560 then (if i < 540 then keysAtPart26[i-520]?.getD (3,0,0,0) else keysAtPart27[i-540]?.getD (3,0,0,0)) else (if i < 580 then keysAtPart28[i-560]?.getD (3,0,0,0) else keysAtPart29[i-580]?.getD (3,0,0,0))) else (if i < 640 then (if i < 620 then keysAtPart30[i-600]?.getD (3,0,0,0) else keysAtPart31[i-620]?.getD (3,0,0,0)) else (if i < 660 then keysAtPart32[i-640]?.getD (3,0,0,0) else (if i < 680 then keysAtPart33[i-660]?.getD (3,0,0,0) else keysAtPart34[i-680]?.getD (3,0,0,0)))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(134, 139), (149, 143), (170, 153), (185, 157), (195, 161), (203, 167), (204, 171), (205, 179), (206, 181), (676, 0)],
  [(680, 826), (428, 783), (445, 787), (464, 791), (681, 0)],
  [(699, 163), (693, 956), (524, 921), (545, 925), (564, 931), (585, 945), (592, 949), (601, 963), (689, 0)],
  [(518, 921), (536, 925), (548, 929), (549, 933), (550, 941), (551, 945), (552, 951), (553, 953), (554, 957), (555, 963), (687, 0)],
  [(527, 925), (528, 929), (532, 951), (686, 0)],
  [(702, 927), (686, 928), (703, 923), (556, 941), (557, 949), (558, 953), (561, 965), (691, 0)],
  [(699, 163), (702, 927), (574, 941), (580, 943), (588, 947), (595, 965), (693, 0)],
  [(699, 163), (702, 927), (676, 156), (703, 923), (192, 177), (705, 951), (704, 924), (538, 941), (539, 943), (540, 947), (547, 965), (693, 0)],
  [(430, 785), (446, 789), (453, 799), (454, 801), (455, 803), (457, 807), (459, 811), (463, 825), (700, 0)],
  [(702, 927), (564, 931), (576, 941), (581, 943), (589, 947), (592, 949), (602, 965), (689, 0)],
  [(707, 791), (708, 957), (704, 176), (706, 166), (213, 0)],
  [(702, 927), (709, 924), (538, 941), (541, 949), (543, 953), (545, 957), (547, 965), (706, 166), (691, 176), (213, 0)],
  [(702, 927), (707, 791), (710, 950), (542, 925), (563, 931), (574, 941), (580, 943), (588, 947), (591, 949), (595, 965), (689, 0)],
  [(186, 157), (207, 167), (676, 0)],
  [(702, 927), (578, 941), (582, 943), (590, 947), (604, 965), (701, 0)],
  [(702, 927), (521, 943), (522, 947), (701, 0)],
  [(702, 927), (676, 156), (712, 165), (188, 169), (190, 173), (707, 791), (713, 963), (714, 921), (711, 944), (579, 943), (583, 947), (701, 0)],
  [(520, 921), (573, 945), (712, 165), (711, 0)],
  [(676, 156), (712, 165), (188, 169), (190, 173), (707, 791), (713, 963), (716, 941), (715, 964), (526, 921), (587, 945), (711, 0)],
  [(699, 163), (187, 157), (211, 173), (213, 177), (678, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(517, 921), (527, 925), (528, 929), (529, 933), (530, 941), (531, 945), (532, 951), (533, 953), (534, 957), (535, 963), (687, 0)],
  [(37, 103), (54, 107), (70, 111), (85, 115), (119, 125), (121, 127), (125, 131), (126, 133), (127, 135), (664, 0)],
  [(618, 971), (630, 975), (634, 979), (639, 983), (647, 991), (656, 995), (657, 997), (658, 1001), (659, 1003), (682, 0)],
  [(721, 1011), (682, 994), (648, 993), (655, 1005), (663, 0)],
  [(55, 109), (66, 113), (68, 121), (665, 0)],
  [(458, 791), (496, 813), (497, 815), (681, 0)],
  [(724, 809), (690, 804), (456, 791), (486, 813), (487, 815), (681, 0)],
  [(419, 783), (436, 787), (681, 0)],
  [(707, 791), (726, 789), (700, 810), (422, 783), (439, 787), (681, 0)],
  [(209, 179), (712, 0)],
  [(422, 783), (439, 787), (459, 791), (681, 0)],
  [(429, 785), (437, 799), (438, 803), (443, 821), (727, 0)],
  [(726, 789), (729, 811), (728, 165), (730, 787), (681, 782), (418, 785), (420, 799), (421, 803), (426, 821), (700, 0)],
  [(728, 165), (731, 790), (461, 821), (707, 0)],
  [(712, 165), (676, 166), (718, 0)],
  [(21, 95), (46, 105), (62, 109), (77, 113), (89, 117), (98, 119), (106, 121), (111, 123), (117, 125), (120, 129), (121, 137), (665, 0)],
  [(734, 127), (690, 120), (18, 95), (43, 105), (59, 109), (74, 113), (87, 117), (95, 119), (107, 129), (108, 133), (109, 137), (672, 0)],
  [(734, 127), (735, 124), (20, 95), (45, 105), (61, 109), (76, 113), (88, 117), (97, 119), (105, 121), (118, 129), (119, 137), (666, 0)],
  [(734, 127), (669, 198), (254, 191), (273, 229), (661, 0)],
  [(737, 216), (257, 191), (306, 229), (668, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(228, 187), (229, 191), (230, 197), (231, 201), (232, 205), (233, 209), (234, 211), (235, 217), (236, 219), (237, 221), (238, 229), (661, 0)],
  [(734, 127), (739, 185), (670, 190), (246, 189), (254, 199), (255, 203), (258, 219), (259, 223), (260, 225), (261, 227), (667, 118), (669, 130), (100, 0)],
  [(734, 127), (740, 114), (30, 103), (81, 117), (82, 119), (83, 123), (666, 0)],
  [(739, 185), (56, 115), (58, 119), (667, 0)],
  [(739, 185), (670, 190), (246, 189), (254, 199), (255, 203), (258, 219), (259, 223), (260, 225), (261, 227), (742, 109), (741, 112), (71, 115), (73, 119), (667, 0)],
  [(734, 127), (739, 185), (743, 228), (253, 189), (273, 199), (286, 203), (307, 219), (310, 223), (311, 225), (312, 227), (671, 118), (73, 113), (100, 131), (669, 0)],
  [(734, 127), (725, 826), (464, 791), (505, 813), (510, 815), (681, 0)],
  [(732, 172), (190, 157), (221, 179), (733, 0)],
  [(699, 163), (746, 160), (162, 151), (184, 157), (197, 169), (199, 173), (200, 175), (201, 177), (677, 0)],
  [(746, 160), (747, 164), (196, 0)],
  [(707, 791), (729, 811), (730, 787), (726, 789), (681, 782), (418, 785), (420, 799), (421, 803), (700, 0)],
  [(169, 161), (171, 165), (173, 173), (730, 787), (749, 820), (426, 783), (461, 791), (681, 0)],
  [(699, 163), (750, 153), (748, 170), (189, 157), (198, 161), (208, 165), (216, 173), (218, 177), (219, 179), (678, 0)],
  [(386, 561), (389, 565), (393, 569), (398, 573), (406, 579), (410, 583), (411, 589), (412, 591), (413, 597), (675, 0)],
  [(752, 581), (375, 561), (376, 565), (377, 569), (378, 573), (379, 579), (380, 583), (381, 585), (382, 589), (383, 591), (384, 597), (662, 0)],
  [(734, 127), (40, 105), (71, 113), (84, 129), (666, 0)],
  [(242, 187), (287, 205), (291, 211), (296, 229), (668, 0)],
  [(18, 95), (33, 103), (43, 105), (59, 109), (74, 113), (87, 117), (95, 119), (104, 123), (105, 125), (107, 129), (108, 133), (109, 137), (672, 0)],
  [(245, 187), (301, 211), (312, 229), (670, 0)],
  [(734, 127), (752, 581), (401, 575), (407, 579), (414, 593), (673, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(734, 127), (752, 581), (758, 583), (664, 564), (387, 575), (388, 579), (390, 593), (673, 0)],
  [(615, 971), (627, 975), (631, 979), (635, 983), (640, 991), (641, 995), (642, 997), (643, 1001), (644, 1003), (682, 0)],
  [(613, 971), (619, 975), (620, 979), (621, 983), (622, 991), (623, 995), (624, 997), (625, 1001), (626, 1003), (682, 0)],
  [(734, 127), (739, 185), (756, 121), (248, 189), (269, 199), (274, 203), (275, 209), (276, 211), (277, 217), (278, 225), (279, 227), (669, 0)],
  [(734, 127), (739, 185), (756, 121), (762, 201), (669, 188), (239, 187), (247, 197), (249, 205), (252, 221), (744, 0)],
  [(756, 121), (762, 201), (763, 198), (240, 187), (262, 197), (270, 205), (272, 221), (744, 0)],
  [(241, 187), (255, 191), (263, 197), (274, 201), (280, 205), (281, 209), (282, 211), (283, 217), (284, 219), (285, 221), (286, 229), (661, 0)],
  [(756, 121), (15, 95), (30, 103), (56, 109), (81, 117), (82, 119), (83, 123), (85, 137), (754, 0)],
  [(734, 127), (752, 581), (766, 115), (673, 592), (759, 588), (416, 0)],
  [(395, 569), (400, 573), (403, 575), (408, 579), (417, 597), (767, 0)],
  [(423, 783), (433, 785), (440, 787), (468, 799), (482, 803), (486, 805), (496, 809), (502, 821), (505, 827), (736, 0)],
  [(769, 813), (751, 814), (424, 783), (434, 785), (441, 787), (469, 799), (483, 803), (487, 805), (497, 809), (507, 821), (510, 827), (736, 0)],
  [(702, 927), (719, 923), (519, 921), (537, 925), (562, 931), (565, 941), (566, 943), (567, 945), (568, 947), (569, 949), (570, 955), (571, 963), (572, 965), (689, 0)],
  [(719, 923), (771, 933), (717, 958), (525, 921), (546, 925), (560, 929), (577, 941), (586, 945), (594, 951), (597, 953), (600, 957), (603, 963), (687, 0)],
  [(426, 783), (443, 787), (461, 791), (477, 801), (493, 807), (502, 813), (507, 815), (511, 819), (513, 823), (514, 825), (681, 0)],
  [(523, 921), (544, 925), (559, 929), (570, 933), (575, 941), (584, 945), (593, 951), (596, 953), (598, 957), (599, 963), (687, 0)],
  [(773, 821), (774, 955), (712, 165), (772, 166), (718, 0)],
  [(699, 163), (133, 139), (148, 143), (162, 151), (169, 153), (184, 157), (196, 165), (197, 169), (198, 171), (199, 173), (200, 175), (201, 177), (202, 181), (677, 0)],
  [(699, 163), (776, 161), (775, 178), (165, 151), (193, 157), (214, 169), (221, 173), (223, 175), (225, 177), (677, 0)],
  [(699, 163), (776, 161), (777, 170), (189, 157), (216, 173), (218, 177), (219, 179), (678, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(699, 163), (431, 785), (447, 789), (465, 799), (471, 803), (472, 805), (473, 811), (479, 827), (697, 0)],
  [(773, 821), (419, 783), (436, 787), (446, 791), (447, 801), (448, 807), (449, 809), (450, 813), (451, 815), (452, 825), (698, 0)],
  [(699, 163), (780, 789), (435, 785), (470, 799), (484, 803), (488, 805), (500, 811), (516, 827), (697, 0)],
  [(699, 163), (773, 821), (776, 161), (780, 789), (778, 152), (168, 157), (172, 169), (173, 173), (175, 177), (779, 801), (781, 825), (749, 806), (432, 785), (466, 799), (480, 803), (485, 805), (489, 811), (495, 827), (697, 0)],
  [(776, 161), (135, 139), (150, 143), (171, 153), (208, 171), (210, 181), (728, 0)],
  [(783, 165), (778, 790), (454, 801), (457, 807), (463, 825), (751, 0)],
  [(734, 127), (756, 121), (20, 95), (35, 103), (45, 105), (61, 109), (76, 113), (88, 117), (97, 119), (110, 123), (118, 129), (119, 137), (666, 0)],
  [(756, 121), (785, 125), (25, 95), (49, 105), (65, 109), (80, 113), (93, 117), (102, 119), (115, 123), (124, 129), (127, 137), (665, 0)],
  [(699, 163), (752, 581), (753, 559), (405, 575), (409, 579), (694, 0)],
  [(699, 163), (752, 581), (753, 559), (692, 574), (385, 561), (387, 565), (391, 569), (396, 573), (401, 583), (402, 585), (403, 589), (404, 591), (662, 0)],
  [(734, 127), (752, 581), (766, 115), (785, 125), (786, 135), (388, 565), (392, 569), (397, 573), (407, 583), (408, 589), (409, 597), (664, 0)],
  [(261, 191), (268, 197), (279, 201), (290, 205), (295, 209), (305, 217), (309, 221), (757, 0)],
  [(756, 121), (785, 125), (0, 95), (1, 105), (2, 109), (3, 113), (4, 117), (5, 119), (6, 123), (7, 129), (8, 137), (665, 0)],
  [(756, 121), (785, 125), (48, 105), (64, 109), (123, 129), (665, 0)],
  [(699, 163), (783, 165), (131, 139), (145, 143), (160, 151), (167, 153), (177, 157), (178, 169), (179, 171), (180, 173), (181, 175), (182, 177), (183, 181), (677, 0)],
  [(776, 161), (139, 139), (154, 143), (174, 153), (191, 157), (212, 167), (217, 171), (223, 179), (224, 181), (676, 0)],
  [(776, 161), (129, 139), (143, 143), (159, 153), (161, 157), (163, 167), (164, 171), (165, 179), (166, 181), (676, 0)],
  [(24, 95), (79, 113), (92, 117), (101, 119), (114, 123), (126, 137), (792, 0)],
  [(785, 125), (39, 105), (69, 129), (723, 0)],
  [(791, 93), (796, 133), (28, 103), (50, 107), (55, 111), (57, 117), (58, 119), (63, 131), (789, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(756, 121), (785, 125), (38, 105), (51, 113), (53, 129), (665, 0)],
  [(734, 127), (752, 581), (756, 121), (766, 115), (785, 125), (786, 135), (791, 93), (796, 133), (388, 565), (392, 569), (397, 573), (407, 583), (408, 589), (409, 597), (798, 109), (799, 107), (664, 130), (47, 105), (78, 113), (122, 129), (665, 0)],
  [(756, 121), (785, 125), (9, 95), (27, 105), (28, 109), (29, 113), (31, 117), (32, 119), (34, 123), (36, 129), (37, 137), (665, 0)],
  [(776, 161), (793, 155), (794, 175), (795, 151), (733, 142), (147, 159), (153, 173), (155, 177), (158, 183), (788, 596), (787, 0)],
  [(783, 165), (801, 103), (779, 801), (781, 825), (770, 806), (457, 791), (490, 813), (782, 0)],
  [(773, 821), (425, 783), (442, 787), (460, 791), (476, 801), (492, 807), (498, 809), (501, 813), (506, 815), (512, 825), (698, 0)],
  [(773, 821), (783, 165), (804, 819), (782, 822), (427, 783), (444, 787), (478, 801), (499, 809), (515, 825), (698, 0)],
  [(804, 819), (805, 790), (454, 801), (462, 823), (463, 825), (751, 0)],
  [(739, 185), (756, 121), (765, 203), (766, 115), (790, 227), (796, 133), (250, 189), (265, 197), (271, 199), (291, 209), (297, 217), (298, 219), (299, 221), (300, 223), (688, 0)],
  [(756, 121), (765, 203), (766, 115), (790, 227), (807, 211), (762, 201), (764, 224), (244, 187), (267, 197), (289, 205), (308, 221), (744, 0)],
  [(739, 185), (756, 121), (765, 203), (766, 115), (790, 227), (807, 211), (808, 216), (762, 201), (243, 187), (251, 189), (266, 197), (288, 205), (302, 219), (303, 221), (304, 225), (738, 0)],
  [(766, 115), (19, 95), (44, 105), (60, 109), (75, 113), (96, 119), (112, 129), (113, 131), (116, 137), (762, 201), (809, 208), (256, 191), (264, 197), (292, 219), (293, 221), (294, 225), (755, 0)],
  [(256, 191), (264, 197), (275, 201), (292, 219), (293, 221), (294, 225), (755, 0)],
  [(756, 121), (773, 821), (785, 125), (801, 103), (804, 819), (810, 123), (424, 783), (434, 785), (441, 787), (469, 799), (475, 801), (483, 803), (491, 807), (508, 823), (509, 825), (745, 0)],
  [(785, 125), (786, 135), (791, 93), (801, 103), (810, 123), (394, 569), (399, 573), (415, 597), (758, 0)],
  [(734, 127), (752, 581), (766, 115), (785, 125), (786, 135), (791, 93), (796, 133), (801, 103), (810, 123), (10, 105), (11, 107), (12, 109), (13, 111), (14, 113), (16, 117), (17, 119), (22, 129), (23, 131), (26, 137), (768, 589), (789, 579), (813, 583), (685, 574), (387, 565), (391, 569), (396, 573), (405, 597), (664, 0)],
  [(773, 821), (804, 819), (812, 815), (420, 783), (437, 787), (453, 791), (465, 801), (466, 807), (467, 811), (468, 813), (470, 825), (683, 0)],
  [(773, 821), (804, 819), (812, 815), (421, 783), (438, 787), (455, 791), (471, 801), (480, 807), (481, 811), (482, 813), (484, 825), (683, 0)],
  [(721, 1011), (760, 989), (761, 973), (793, 155), (794, 175), (795, 151), (608, 969), (614, 971), (636, 991), (637, 993), (638, 995), (695, 0)],
  [(616, 971), (628, 975), (632, 979), (637, 983), (645, 991), (648, 995), (649, 997), (650, 1001), (651, 1003), (682, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(606, 975), (610, 997), (611, 1001), (682, 0)],
  [(811, 209), (814, 95), (41, 105), (57, 109), (72, 113), (86, 119), (90, 129), (91, 131), (94, 137), (809, 0)],
  [(699, 163), (795, 151), (314, 421), (320, 451), (321, 455), (679, 0)],
  [(699, 163), (795, 151), (821, 415), (679, 420), (331, 419), (337, 427), (339, 439), (340, 445), (674, 0)],
  [(313, 415), (323, 419), (324, 423), (325, 427), (326, 431), (327, 439), (328, 445), (329, 451), (330, 455), (674, 0)],
  [(333, 419), (349, 427), (366, 445), (674, 0)],
  [(801, 103), (810, 123), (814, 95), (820, 117), (797, 111), (800, 0)],
  [(776, 161), (140, 139), (155, 143), (175, 153), (192, 157), (213, 167), (218, 171), (225, 179), (226, 181), (676, 0)],
  [(699, 163), (776, 161), (783, 165), (794, 175), (795, 151), (826, 177), (733, 178), (214, 169), (221, 173), (677, 0)],
  [(734, 127), (756, 121), (785, 125), (796, 133), (801, 103), (810, 123), (814, 95), (820, 117), (42, 105), (52, 107), (58, 109), (67, 111), (73, 113), (99, 129), (100, 131), (103, 137), (660, 0)],
  [(317, 415), (332, 419), (343, 423), (348, 427), (352, 431), (357, 439), (358, 445), (359, 451), (360, 455), (674, 0)],
  [(699, 163), (795, 151), (823, 417), (826, 177), (829, 437), (340, 421), (369, 443), (372, 459), (827, 180), (215, 169), (222, 173), (679, 0)],
  [(335, 419), (351, 427), (674, 0)],
  [(823, 417), (826, 177), (829, 437), (824, 441), (827, 180), (830, 445), (215, 169), (222, 173), (831, 459), (822, 442), (334, 419), (350, 427), (674, 0)],
  [(699, 163), (795, 151), (823, 417), (826, 177), (829, 437), (827, 180), (832, 438), (215, 169), (222, 173), (339, 421), (361, 441), (362, 443), (365, 459), (679, 0)],
  [(793, 155), (794, 175), (795, 151), (823, 417), (826, 177), (829, 437), (827, 180), (833, 454), (215, 169), (222, 173), (342, 421), (364, 439), (368, 441), (371, 443), (374, 459), (684, 0)],
  [(823, 417), (826, 177), (829, 437), (827, 180), (834, 414), (215, 169), (222, 173), (318, 441), (319, 443), (322, 459), (821, 0)],
  [(804, 819), (812, 815), (784, 822), (806, 806), (494, 0)],
  [(756, 121), (773, 821), (785, 125), (801, 103), (804, 819), (810, 123), (815, 799), (816, 803), (423, 783), (433, 785), (440, 787), (474, 801), (490, 807), (503, 823), (504, 825), (745, 0)],
  [(793, 155), (794, 175), (795, 151), (823, 417), (826, 177), (829, 437), (315, 415), (336, 421), (344, 439), (345, 441), (346, 443), (347, 459), (684, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(793, 155), (794, 175), (795, 151), (823, 417), (826, 177), (829, 437), (316, 415), (338, 421), (353, 439), (354, 441), (355, 443), (356, 459), (684, 0)],
  [(793, 155), (794, 175), (795, 151), (823, 417), (826, 177), (829, 437), (837, 813), (836, 180), (194, 157), (215, 169), (220, 171), (222, 173), (227, 179), (838, 423), (839, 431), (835, 450), (320, 415), (341, 421), (363, 439), (367, 441), (370, 443), (373, 459), (684, 0)],
  [(752, 581), (791, 93), (793, 155), (794, 175), (795, 151), (820, 117), (826, 177), (828, 119), (840, 142), (146, 157), (147, 159), (151, 169), (152, 171), (153, 173), (156, 179), (157, 181), (158, 183), (802, 578), (787, 597), (388, 565), (392, 569), (397, 573), (407, 583), (408, 589), (825, 136), (720, 0)],
  [(804, 819), (810, 123), (812, 815), (826, 177), (837, 813), (841, 152), (144, 143), (168, 157), (172, 169), (173, 173), (176, 181), (803, 822), (806, 806), (494, 0)],
  [(699, 163), (721, 1011), (760, 989), (761, 973), (794, 175), (795, 151), (818, 993), (826, 177), (842, 138), (128, 143), (130, 153), (132, 157), (136, 169), (137, 171), (138, 173), (141, 179), (142, 181), (817, 983), (696, 968), (605, 971), (607, 979), (612, 1003), (819, 0)],
  [(843, 994), (617, 971), (629, 975), (633, 979), (638, 983), (652, 997), (653, 1001), (654, 1003), (722, 0)],
  [(699, 163), (721, 1011), (760, 989), (761, 973), (794, 175), (795, 151), (818, 993), (826, 177), (842, 138), (844, 990), (128, 143), (130, 153), (132, 157), (136, 169), (137, 171), (138, 173), (141, 179), (142, 181), (609, 969), (636, 983), (646, 995), (696, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 779 then (if i < 739 then (if i < 719 then hintsAtPart0[i-699]?.getD [] else hintsAtPart1[i-719]?.getD []) else (if i < 759 then hintsAtPart2[i-739]?.getD [] else hintsAtPart3[i-759]?.getD [])) else (if i < 819 then (if i < 799 then hintsAtPart4[i-779]?.getD [] else hintsAtPart5[i-799]?.getD []) else (if i < 839 then hintsAtPart6[i-819]?.getD [] else hintsAtPart7[i-839]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (699+i)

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
theorem allSeedsChunk688 : (List.range' 688 11).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 699) : testSeed i = true := by
  have partition : List.range 699 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 16) ++ (List.range' 624 16) ++ (List.range' 640 16) ++ (List.range' 656 16) ++ (List.range' 672 16) ++ (List.range' 688 11) := by decide +kernel
  have all : (List.range 699).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576, allSeedsChunk592, allSeedsChunk608, allSeedsChunk624, allSeedsChunk640, allSeedsChunk656, allSeedsChunk672, allSeedsChunk688]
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
theorem allRupChunk144 : (List.range' 144 3).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 147) : testRup i = true := by
  have partition : List.range 147 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 3) := by decide +kernel
  have all : (List.range 147).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 699 845 allSeeds
  · intro j lo hi
    have check := allRup (j-699) (by omega)
    have e : 699+(j-699) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30673_aux

theorem PEqualNP.Outside.L_lib_30673 :
    let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 5], [5, 15], [16, 17], [7, 18], [19, 20], [9, 10], [10, 21], [0, 22], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [5, 6], [6, 7, 17], [6, 7], [7, 8], [8, 9, 20], [8, 9], [0, 10], [0, 1]]
    ∀ M : List (List ℕ), M.length = 23 →
      (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 15 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30673_aux.verified M hM
