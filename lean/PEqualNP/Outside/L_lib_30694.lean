import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30694_aux
def base : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 15], [5, 16], [6, 17], [7, 18], [8, 19], [9, 20], [0, 10], [0, 21], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [0, 1]]
def n : ℕ := 22
def s : ℕ := 11
def t : ℕ := 14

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
  [89, 91],
  [89, 101],
  [89, 105],
  [89, 109],
  [89, 111],
  [89, 115],
  [89, 121],
  [89, 125],
  [89, 129],
  [89, 131],
  [91, 99],
  [91, 101],
  [91, 103],
  [91, 105],
  [91, 107],
  [91, 109],
  [91, 111],
  [91, 113],
  [91, 117],
  [91, 119]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [91, 121],
  [91, 123],
  [91, 125],
  [91, 127],
  [91, 129],
  [99, 101],
  [99, 105],
  [99, 109],
  [99, 111],
  [99, 115],
  [99, 125],
  [99, 129],
  [99, 131],
  [101, 103],
  [101, 105],
  [101, 107],
  [101, 109],
  [101, 111],
  [101, 113],
  [101, 115]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [101, 117],
  [101, 119],
  [101, 121],
  [101, 123],
  [101, 125],
  [101, 127],
  [101, 129],
  [101, 131],
  [103, 105],
  [103, 109],
  [103, 111],
  [103, 115],
  [103, 125],
  [103, 129],
  [103, 131],
  [105, 107],
  [105, 109],
  [105, 111],
  [105, 113],
  [105, 115]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [105, 117],
  [105, 119],
  [105, 121],
  [105, 123],
  [105, 125],
  [105, 127],
  [105, 129],
  [105, 131],
  [107, 109],
  [107, 111],
  [107, 115],
  [107, 117],
  [107, 121],
  [107, 125],
  [107, 129],
  [107, 131],
  [109, 113],
  [109, 117],
  [109, 119],
  [109, 121]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [109, 123],
  [109, 125],
  [109, 127],
  [109, 129],
  [111, 113],
  [111, 117],
  [111, 119],
  [111, 121],
  [111, 123],
  [111, 125],
  [111, 127],
  [111, 129],
  [113, 115],
  [113, 121],
  [113, 125],
  [113, 129],
  [113, 131],
  [115, 117],
  [115, 119],
  [115, 121]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [115, 123],
  [115, 125],
  [115, 127],
  [115, 129],
  [117, 121],
  [117, 123],
  [117, 125],
  [117, 129],
  [117, 131],
  [119, 121],
  [119, 125],
  [119, 129],
  [119, 131],
  [121, 123],
  [121, 125],
  [121, 129],
  [121, 131],
  [123, 125],
  [123, 129],
  [123, 131]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [125, 127],
  [125, 129],
  [125, 131],
  [127, 129],
  [127, 131],
  [129, 131],
  [133, 137],
  [133, 143],
  [133, 145],
  [133, 147],
  [133, 149],
  [133, 151],
  [133, 155],
  [133, 159],
  [133, 161],
  [133, 165],
  [133, 167],
  [133, 169],
  [133, 171],
  [133, 173]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [137, 143],
  [137, 145],
  [137, 147],
  [137, 149],
  [137, 151],
  [137, 153],
  [137, 155],
  [137, 157],
  [137, 159],
  [137, 161],
  [137, 165],
  [137, 167],
  [137, 169],
  [137, 171],
  [137, 173],
  [137, 175],
  [143, 155],
  [143, 159],
  [143, 165],
  [145, 155]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [145, 159],
  [147, 155],
  [147, 159],
  [147, 165],
  [149, 155],
  [149, 159],
  [151, 155],
  [151, 159],
  [151, 165],
  [153, 155],
  [153, 159],
  [155, 157],
  [155, 161],
  [155, 165],
  [155, 167],
  [155, 169],
  [155, 171],
  [155, 173],
  [157, 159],
  [159, 161]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [159, 165],
  [159, 167],
  [159, 169],
  [159, 171],
  [159, 173],
  [161, 165],
  [165, 167],
  [165, 171],
  [177, 179],
  [177, 183],
  [177, 189],
  [177, 193],
  [177, 197],
  [177, 201],
  [177, 207],
  [177, 213],
  [177, 217],
  [177, 219],
  [179, 181],
  [179, 191]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [179, 195],
  [179, 201],
  [179, 205],
  [179, 207],
  [179, 211],
  [179, 215],
  [181, 183],
  [181, 189],
  [181, 193],
  [181, 197],
  [181, 207],
  [181, 213],
  [181, 217],
  [181, 219],
  [183, 191],
  [183, 195],
  [183, 201],
  [183, 205],
  [183, 211],
  [183, 215]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [189, 191],
  [189, 195],
  [189, 201],
  [189, 205],
  [189, 211],
  [189, 215],
  [189, 219],
  [191, 193],
  [191, 197],
  [191, 201],
  [191, 205],
  [191, 207],
  [191, 213],
  [191, 217],
  [191, 219],
  [193, 195],
  [193, 201],
  [193, 205],
  [193, 211],
  [193, 215]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [195, 197],
  [195, 201],
  [195, 207],
  [195, 213],
  [195, 217],
  [195, 219],
  [197, 201],
  [197, 205],
  [197, 207],
  [197, 211],
  [197, 215],
  [199, 205],
  [199, 207],
  [201, 207],
  [201, 211],
  [201, 213],
  [201, 215],
  [201, 217],
  [201, 219],
  [203, 205]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [203, 207],
  [205, 207],
  [205, 211],
  [205, 213],
  [205, 215],
  [205, 217],
  [205, 219],
  [207, 211],
  [207, 213],
  [207, 215],
  [207, 217],
  [211, 213],
  [211, 217],
  [211, 219],
  [213, 215],
  [215, 217],
  [215, 219],
  [265, 267],
  [265, 271],
  [265, 275]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [265, 281],
  [265, 285],
  [265, 289],
  [265, 293],
  [265, 295],
  [265, 299],
  [265, 303],
  [265, 307],
  [267, 269],
  [267, 281],
  [267, 283],
  [267, 287],
  [267, 289],
  [267, 303],
  [267, 305],
  [269, 271],
  [269, 275],
  [269, 281],
  [269, 285],
  [269, 293]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [269, 295],
  [269, 299],
  [269, 303],
  [269, 307],
  [271, 281],
  [271, 283],
  [271, 287],
  [271, 289],
  [271, 303],
  [271, 305],
  [275, 281],
  [275, 283],
  [275, 287],
  [275, 289],
  [275, 303],
  [275, 305],
  [281, 283],
  [281, 287],
  [281, 289],
  [281, 291]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [281, 295],
  [281, 299],
  [281, 303],
  [281, 307],
  [283, 285],
  [283, 293],
  [283, 295],
  [283, 299],
  [283, 303],
  [283, 307],
  [285, 287],
  [285, 289],
  [285, 293],
  [285, 303],
  [285, 305],
  [287, 293],
  [287, 295],
  [287, 299],
  [287, 307],
  [289, 293]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [289, 295],
  [289, 299],
  [289, 303],
  [289, 305],
  [289, 307],
  [293, 299],
  [293, 303],
  [293, 305],
  [295, 303],
  [295, 305],
  [299, 303],
  [299, 305],
  [303, 305],
  [303, 307],
  [305, 307],
  [353, 355],
  [353, 359],
  [353, 363],
  [353, 367],
  [353, 373]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [353, 381],
  [353, 383],
  [353, 387],
  [353, 391],
  [353, 395],
  [355, 357],
  [355, 361],
  [355, 363],
  [355, 365],
  [355, 367],
  [355, 375],
  [355, 377],
  [355, 379],
  [355, 383],
  [355, 385],
  [355, 387],
  [355, 391],
  [357, 359],
  [357, 363],
  [357, 367]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [357, 373],
  [357, 381],
  [357, 383],
  [357, 387],
  [357, 391],
  [357, 395],
  [359, 361],
  [359, 365],
  [359, 375],
  [359, 377],
  [359, 379],
  [359, 385],
  [361, 363],
  [361, 367],
  [361, 373],
  [361, 381],
  [361, 383],
  [361, 387],
  [361, 391],
  [361, 395]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [363, 365],
  [363, 375],
  [363, 377],
  [363, 379],
  [363, 385],
  [365, 367],
  [365, 373],
  [365, 381],
  [365, 383],
  [365, 387],
  [365, 391],
  [365, 395],
  [367, 373],
  [367, 375],
  [367, 377],
  [367, 379],
  [367, 385],
  [367, 395],
  [373, 375],
  [373, 377]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [373, 379],
  [373, 381],
  [373, 385],
  [373, 387],
  [373, 391],
  [375, 377],
  [375, 381],
  [375, 383],
  [375, 387],
  [375, 391],
  [375, 395],
  [377, 381],
  [377, 383],
  [377, 387],
  [377, 391],
  [377, 395],
  [379, 381],
  [379, 383],
  [379, 387],
  [379, 391]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [379, 395],
  [381, 385],
  [381, 395],
  [383, 385],
  [385, 387],
  [385, 391],
  [385, 395],
  [387, 395],
  [391, 395],
  [399, 401],
  [399, 405],
  [399, 409],
  [399, 413],
  [399, 421],
  [399, 425],
  [399, 429],
  [399, 433],
  [399, 437],
  [401, 403],
  [401, 405]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [401, 409],
  [401, 413],
  [401, 419],
  [401, 421],
  [401, 423],
  [401, 425],
  [401, 429],
  [401, 433],
  [401, 437],
  [401, 439],
  [403, 405],
  [403, 409],
  [403, 413],
  [403, 429],
  [403, 433],
  [403, 437],
  [405, 419],
  [405, 421],
  [405, 423],
  [405, 425]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [405, 439],
  [407, 413],
  [407, 437],
  [409, 419],
  [409, 421],
  [409, 423],
  [409, 425],
  [409, 439],
  [411, 413],
  [411, 437],
  [413, 419],
  [413, 421],
  [413, 423],
  [413, 425],
  [413, 427],
  [413, 431],
  [413, 435],
  [413, 439],
  [419, 421],
  [419, 425]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [419, 429],
  [419, 433],
  [419, 437],
  [421, 423],
  [421, 429],
  [421, 433],
  [421, 437],
  [421, 439],
  [423, 425],
  [423, 429],
  [423, 433],
  [423, 437],
  [425, 429],
  [425, 433],
  [425, 437],
  [425, 439],
  [427, 437],
  [429, 439],
  [431, 437],
  [433, 439]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [435, 437],
  [437, 439],
  [443, 463],
  [443, 465],
  [447, 463],
  [447, 465],
  [451, 463],
  [451, 465],
  [455, 463],
  [455, 465],
  [459, 463],
  [459, 465],
  [463, 465],
  [463, 469],
  [463, 471],
  [463, 475],
  [463, 479],
  [465, 467],
  [465, 471],
  [465, 475]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [465, 479],
  [535, 537],
  [535, 541],
  [535, 545],
  [535, 549],
  [535, 565],
  [535, 569],
  [535, 571],
  [537, 539],
  [537, 541],
  [537, 543],
  [537, 545],
  [537, 547],
  [537, 549],
  [537, 551],
  [537, 555],
  [537, 559],
  [537, 561],
  [537, 563],
  [537, 565]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [537, 567],
  [537, 569],
  [537, 571],
  [539, 541],
  [539, 545],
  [539, 547],
  [539, 549],
  [539, 557],
  [539, 561],
  [539, 565],
  [539, 569],
  [539, 571],
  [541, 543],
  [541, 545],
  [541, 547],
  [541, 549],
  [541, 551],
  [541, 555],
  [541, 557],
  [541, 559]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [541, 563],
  [541, 565],
  [541, 567],
  [541, 569],
  [541, 571],
  [543, 545],
  [543, 549],
  [543, 565],
  [543, 569],
  [543, 571],
  [545, 547],
  [545, 549],
  [545, 555],
  [545, 557],
  [545, 559],
  [545, 561],
  [545, 563],
  [545, 567],
  [545, 569],
  [545, 571]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [547, 549],
  [547, 557],
  [547, 559],
  [547, 561],
  [547, 565],
  [547, 571],
  [549, 555],
  [549, 557],
  [549, 559],
  [549, 561],
  [549, 563],
  [549, 565],
  [549, 567],
  [549, 569],
  [549, 571],
  [551, 557],
  [551, 561],
  [555, 557],
  [555, 561],
  [555, 565]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [555, 569],
  [555, 571],
  [557, 559],
  [557, 565],
  [557, 569],
  [557, 571],
  [559, 561],
  [559, 565],
  [559, 569],
  [559, 571],
  [561, 565],
  [561, 569],
  [561, 571],
  [563, 565],
  [563, 569],
  [563, 571],
  [565, 567],
  [565, 569],
  [565, 571],
  [567, 569]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [567, 571],
  [569, 571],
  [705, 707],
  [705, 711],
  [705, 721],
  [705, 725],
  [705, 729],
  [705, 733],
  [705, 735],
  [705, 739],
  [705, 741],
  [705, 745],
  [705, 747],
  [707, 709],
  [707, 719],
  [707, 723],
  [707, 727],
  [707, 735],
  [707, 739],
  [707, 743]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [709, 711],
  [709, 721],
  [709, 725],
  [709, 729],
  [709, 733],
  [709, 735],
  [709, 741],
  [709, 745],
  [709, 747],
  [711, 719],
  [711, 723],
  [711, 727],
  [711, 735],
  [711, 739],
  [711, 743],
  [719, 721],
  [719, 725],
  [719, 729],
  [719, 733],
  [719, 735]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [719, 741],
  [719, 745],
  [719, 747],
  [721, 723],
  [721, 727],
  [721, 735],
  [721, 739],
  [721, 743],
  [723, 725],
  [723, 729],
  [723, 733],
  [723, 735],
  [723, 741],
  [723, 745],
  [723, 747],
  [725, 727],
  [725, 735],
  [725, 739],
  [725, 743],
  [727, 729]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [727, 733],
  [727, 735],
  [727, 739],
  [727, 741],
  [727, 745],
  [727, 747],
  [729, 735],
  [729, 739],
  [729, 743],
  [733, 735],
  [733, 739],
  [733, 743],
  [735, 739],
  [735, 741],
  [735, 743],
  [735, 745],
  [735, 747],
  [739, 741],
  [739, 745],
  [739, 747]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [741, 743],
  [743, 745],
  [743, 747],
  [837, 841],
  [837, 845],
  [837, 849],
  [837, 861],
  [837, 865],
  [837, 869],
  [837, 873],
  [837, 877],
  [841, 845],
  [841, 849],
  [841, 857],
  [841, 859],
  [841, 861],
  [841, 865],
  [841, 869],
  [841, 873],
  [841, 877]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [845, 857],
  [845, 861],
  [845, 865],
  [845, 873],
  [845, 877],
  [849, 857],
  [849, 859],
  [849, 861],
  [849, 865],
  [849, 873],
  [849, 877],
  [857, 859],
  [857, 869],
  [857, 873],
  [859, 861],
  [859, 865],
  [859, 877],
  [861, 869],
  [861, 873],
  [865, 869]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [865, 873],
  [869, 873],
  [869, 877],
  [873, 877],
  [90, 100, 104, 108, 110, 114, 120, 124, 128, 130],
  [178, 182, 188, 192, 196, 200, 204, 206, 212, 216, 218],
  [354, 358, 362, 366, 372, 376, 380, 382, 386, 390, 394],
  [400, 404, 408, 412, 418, 422, 428, 432, 436, 438],
  [536, 540, 544, 548, 556, 560, 564, 568, 570],
  [706, 710, 718, 720, 724, 728, 732, 734, 738, 740, 744, 746],
  [132, 136, 142, 146, 150, 154, 158, 166, 170],
  [90, 100, 104, 108, 110, 114, 124, 128, 130, 176, 180, 190, 194, 200, 204, 206, 210, 214],
  [90, 98, 100, 108, 110, 114, 118, 120, 122, 130, 264, 268, 280, 282, 288, 292, 302, 304],
  [266, 270, 274, 280, 284, 292, 294, 298, 302, 304, 306],
  [354, 358, 362, 366, 372, 380, 382, 386, 390, 394],
  [352, 354, 358, 362, 366, 372, 374, 376, 378, 382, 386, 390, 394],
  [266, 270, 274, 280, 284, 292, 294, 298, 304, 306],
  [90, 98, 100, 112, 114, 116, 118, 120, 130, 264, 268, 280, 282, 284, 286, 298, 302, 304],
  [90, 100, 104, 108, 116, 120, 124, 128, 130],
  [178, 182, 188, 190, 192, 194, 196, 204, 206, 210, 212, 214, 216, 218]
]

def rowsAtPart39 : Array (List ℕ) := #[
  [178, 182, 188, 190, 192, 196, 198, 202, 206, 210, 212, 214, 216, 218],
  [266, 270, 274, 280, 284, 288, 292, 294, 298, 302, 306, 352, 356, 360, 364, 374, 378, 384],
  [90, 100, 104, 108, 110, 114, 118, 124, 128, 130, 176, 180, 190, 194, 200, 204, 210, 214],
  [116, 118, 176, 178, 180, 188, 190, 192, 194, 196, 198, 200, 202, 210, 212, 214, 216, 218],
  [88, 98, 102, 106, 112, 116, 118, 120, 122, 126, 540, 544, 548, 550, 554, 564, 568, 570],
  [404, 408, 412, 418, 420, 428, 432, 436, 438, 534, 538, 542, 546, 554, 556, 558, 562, 566],
  [132, 142, 144, 146, 148, 150, 152, 154, 156, 164, 166, 168, 170, 172, 174, 534, 554, 556],
  [836, 840, 844, 848, 858, 868, 872],
  [90, 98, 100, 104, 108, 110, 114, 118, 120, 122, 124, 130, 352, 356, 366, 376, 380, 390],
  [90, 100, 104, 112, 116, 120, 124, 352, 356, 362, 366, 372, 374, 378, 382, 386, 390, 394],
  [90, 100, 104, 108, 112, 116, 120, 128, 130, 264, 268, 274, 282, 286, 290, 294, 298, 302],
  [90, 98, 100, 102, 106, 116, 118, 120, 122, 124, 126, 400, 412, 418, 420, 422, 436, 438],
  [400, 404, 408, 412, 420, 424, 428, 432, 436],
  [408, 412, 418, 420, 432, 436, 534, 536, 538, 542, 546, 554, 556, 558, 560, 562, 566, 570],
  [90, 104, 108, 110, 114, 118, 124, 128, 130, 176, 180, 188, 190, 194, 200, 204, 210, 214],
  [132, 136, 142, 144, 146, 148, 150, 152, 156, 160, 164, 166, 168, 170, 172],
  [98, 100, 102, 104, 116, 118, 120, 122, 124, 126, 352, 354, 356, 372, 374, 376, 378, 394],
  [90, 104, 108, 112, 114, 116, 120, 124, 128, 130, 704, 708, 718, 722, 726, 734, 738, 742],
  [706, 710, 720, 724, 728, 732, 734, 740, 744, 746],
  [442, 446, 450, 454, 458, 462, 466, 470, 474, 478]
]

def rowsAtPart40 : Array (List ℕ) := #[
  [412, 418, 420, 432, 436, 438, 534, 536, 538, 540, 542, 546, 554, 556, 558, 560, 562, 566],
  [90, 98, 102, 110, 114, 118, 120, 122, 126, 130, 836, 840, 848, 856, 860, 864, 872, 876],
  [398, 402, 406, 410, 418, 422, 426, 430, 434, 438, 840, 844, 848, 860, 864, 868, 872, 876],
  [264, 282, 286, 288, 302, 534, 536, 538, 540, 544, 548, 554, 556, 558, 560, 562, 568, 570],
  [418, 420, 534, 536, 538, 540, 542, 544, 546, 554, 556, 558, 560, 562, 564, 566, 568, 570],
  [266, 270, 274, 286, 290, 294, 298, 302, 306, 836, 840, 844, 848, 856, 860, 864, 868, 876],
  [132, 136, 154, 158, 164, 706, 710, 718, 720, 722, 724, 728, 732, 738, 740, 742, 744, 746],
  [98, 100, 102, 104, 106, 116, 118, 120, 122, 124, 126, 128, 398, 400, 418, 420, 422, 438],
  [88, 98, 100, 102, 106, 112, 116, 118, 120, 122, 126, 544, 548, 550, 554, 564, 568, 570],
  [462, 464, 534, 536, 538, 540, 542, 544, 546, 548, 554, 556, 558, 560, 562, 564, 566, 568],
  [442, 446, 450, 454, 458, 464, 468, 470, 474, 478],
  [534, 538, 542, 554, 556, 558, 562, 566, 570, 836, 844, 848, 856, 858, 860, 868, 872, 876],
  [136, 142, 144, 146, 148, 150, 154, 158, 164, 166, 168, 170, 172, 398, 402, 420, 424, 438],
  [352, 374, 376, 534, 536, 538, 540, 542, 544, 548, 554, 556, 558, 560, 562, 564, 566, 570],
  [90, 98, 100, 102, 112, 114, 116, 118, 120, 122, 126, 130, 836, 840, 856, 858, 872, 876],
  [399],
  [436, 432, 400, 408, 412, 428, 404, 418, 422],
  [465],
  [463],
  [571]
]

def rowsAtPart41 : Array (List ℕ) := #[
  [207, 118, 178, 116, 188, 190, 192, 194, 196, 198, 200, 202, 176, 214, 216, 218],
  [205, 210, 190, 192, 182, 198, 178, 188, 214, 216, 218],
  [211],
  [865],
  [177, 214, 216, 192, 182, 178, 190, 204, 188, 218],
  [207, 118, 116, 188, 190, 192, 178, 200, 176, 214, 216, 218],
  [861],
  [419],
  [119],
  [423],
  [205, 214, 192, 182, 190, 178, 188, 216, 218],
  [545, 534, 436, 420, 412, 432, 536, 540, 438, 554, 556, 560],
  [539, 548, 102, 112, 116, 98, 122, 126, 120, 106, 540, 544, 554, 88],
  [559, 544, 102, 112, 116, 98, 122, 126, 120, 106, 540, 88, 554],
  [541, 844, 836, 876, 848, 856, 858, 868, 872],
  [537, 556, 554, 558, 836, 844, 848, 856, 858, 868, 872, 876],
  [561, 544, 102, 112, 116, 98, 122, 126, 120, 106, 540, 554, 88, 548],
  [545, 554, 420, 412, 432, 540, 438, 436],
  [555],
  [375]
]

def rowsAtPart42 : Array (List ℕ) := #[
  [377],
  [353],
  [877],
  [545, 556, 844, 836, 848, 858, 868, 872],
  [107, 116, 120, 104, 90, 100, 124],
  [127, 116, 120, 104, 90, 100, 124],
  [116, 550, 120, 104, 90, 100, 544, 112, 124, 98, 122, 564, 88, 548, 568],
  [117, 104, 120, 100, 114, 90, 110, 124],
  [557, 104, 120, 90, 100, 116, 112, 124, 98, 122, 88],
  [125, 564, 112, 102, 98, 122, 550, 120, 540, 544, 548, 568],
  [113],
  [564, 560, 556, 544, 540, 558, 536, 548, 538],
  [548, 868, 844, 556, 848, 858, 836, 872, 88, 116, 98, 122, 126, 120, 106, 102],
  [421],
  [549],
  [107],
  [88, 102, 100, 568, 98, 116, 544, 122, 120, 550, 564, 124, 90],
  [89],
  [537, 122, 104, 116, 124, 90, 100, 544, 564, 98, 120],
  [568, 122, 564, 120, 104, 116, 124, 90, 100, 98, 544]
]

def rowsAtPart43 : Array (List ℕ) := #[
  [122, 98, 564, 120, 104, 116, 124, 90, 100, 544],
  [123, 100, 120, 124, 90, 104, 116],
  [99, 100, 120, 124, 90, 104, 116],
  [869, 858, 120, 126, 98, 90, 100, 130, 102, 114, 836, 116, 872, 122],
  [841, 868, 836, 556, 858, 872, 116, 98, 122, 126, 120, 102],
  [858, 872, 836, 556, 116, 98, 122, 126, 120, 102, 90, 100, 130, 114],
  [872, 836, 98, 110, 114, 126, 130, 120, 122, 102, 90, 556, 116, 100],
  [387, 102, 100, 124, 122, 120, 98, 116, 104, 126],
  [379],
  [383, 394, 104, 122, 120, 98, 116, 102, 124, 126, 372, 100],
  [355, 382, 120, 124, 100, 386, 90, 116, 104, 372, 394],
  [394, 372, 100, 104, 122, 120, 98, 116, 102, 124, 126, 90],
  [413, 128, 124, 116, 120, 98, 126, 122, 100, 102, 104],
  [540, 438, 412, 436, 432, 404, 428, 408, 556, 102, 98, 122, 116, 120, 126, 104, 124, 90, 100],
  [438, 128, 102, 98, 122, 116, 120, 126, 104, 124, 90, 100, 556],
  [439],
  [547],
  [560, 536, 432, 538, 436, 408, 412, 556, 558, 540],
  [122, 98, 568, 120, 116, 564, 544, 540, 550, 104, 124, 100],
  [123]
]

def rowsAtPart44 : Array (List ℕ) := #[
  [395, 130, 104, 90, 124, 100, 98, 120, 108, 110, 114],
  [103, 90, 120, 124, 104, 100, 116],
  [90, 556, 104, 124, 100, 116, 120],
  [556, 124, 116, 120, 104, 540, 100],
  [124, 104, 100, 120, 116, 540],
  [557, 125, 120],
  [564, 544, 120, 540, 125, 560, 558, 538],
  [281, 104, 100, 116, 120, 90, 130, 128, 108],
  [385],
  [365],
  [537, 98, 126, 120, 116, 102],
  [569],
  [100, 98, 116, 564, 120, 124, 550, 544, 540],
  [98, 116, 120, 564, 550, 540, 544, 124],
  [116, 120, 124, 564, 550, 540, 544],
  [120, 550, 564, 540, 544, 560, 558, 538],
  [219, 114, 110, 124, 128, 104, 90, 108, 130],
  [193, 190, 110, 124, 114, 104, 214, 90, 108, 130, 128, 204, 200, 188],
  [194, 206, 188, 190, 214, 204, 124, 100, 110, 114, 104, 108, 200, 90, 130, 128, 176],
  [206, 176, 204, 200, 190, 214, 124, 100, 110, 114, 104, 108, 90, 130, 128, 188]
]

def rowsAtPart45 : Array (List ℕ) := #[
  [176, 190, 188, 116, 200, 214, 204, 124, 100, 110, 114, 104, 108, 90, 130, 128],
  [190, 200, 214, 188, 116, 204, 124, 100, 110, 114, 104, 108, 90, 130, 128],
  [200, 204, 188, 214, 116, 124, 100, 110, 114, 104, 108, 90, 130, 128],
  [204, 188, 214, 116, 124, 100, 110, 114, 104, 108, 90, 130, 128],
  [188, 214, 116, 124, 100, 110, 114, 104, 108, 90, 130, 128],
  [214, 124, 114, 128, 110, 104, 90, 130, 108, 100, 116],
  [121],
  [129],
  [116, 90, 104, 124, 100],
  [90, 104, 100, 124],
  [104, 124, 100],
  [541, 102, 116, 98, 126, 100],
  [544, 564, 556, 540, 126, 102, 116, 98],
  [401, 566, 556, 540, 536, 558, 534, 560, 538, 542, 562],
  [99],
  [539],
  [544, 558, 282, 288, 540, 302, 556, 264, 286, 560, 126, 102, 116],
  [361],
  [537],
  [544, 564, 560, 540]
]

def rowsAtPart46 : Array (List ℕ) := #[
  [357],
  [117],
  [564, 544, 540],
  [265],
  [289],
  [707, 104, 114, 90, 108, 130, 124],
  [719],
  [285, 280, 110, 90, 130, 114, 304, 108, 302, 100],
  [268, 282, 304, 302, 280, 100, 110, 90, 130, 114, 108],
  [269],
  [745, 104, 90, 108, 130, 114, 124],
  [705],
  [711, 108, 90, 130, 114, 124, 104],
  [727],
  [283],
  [721, 114, 130, 90, 108, 104, 124],
  [739],
  [873, 298, 294, 274, 286, 290, 302, 306, 266, 270],
  [557, 100, 90, 102, 124],
  [544, 286, 540, 556, 302, 126, 102]
]

def rowsAtPart47 : Array (List ℕ) := #[
  [437, 872, 844, 840, 848, 868],
  [872, 400, 100, 124, 102, 126, 110, 114, 130, 90],
  [280, 302, 100, 110, 90, 130, 114, 108],
  [302, 100, 124, 102, 126, 110, 114, 130, 90, 108],
  [303],
  [111],
  [130, 100, 108, 90, 280],
  [100, 90, 108, 280],
  [287],
  [540, 544, 126, 102],
  [733, 90, 130, 114, 104, 108, 124],
  [723],
  [741, 108, 114, 130, 90, 124, 104],
  [709],
  [124, 108, 114, 130, 90, 742, 734],
  [108, 742, 130, 114, 90, 734],
  [109],
  [734, 706, 744, 710, 720, 732, 740, 114, 90, 130],
  [161, 706, 746, 744, 742, 710, 720, 724, 728, 732, 740],
  [136, 164, 132, 706, 158, 710, 720, 724, 728, 732, 740, 742, 744, 746]
]

def rowsAtPart48 : Array (List ℕ) := #[
  [556, 144, 102, 132, 126, 148, 150, 152, 142, 156, 164, 166, 168, 170, 172, 174, 146, 154],
  [557, 126, 102],
  [137, 142, 126, 132, 150, 102, 156, 164, 154],
  [143, 706, 746, 744, 742, 710, 720, 724, 728, 732, 740],
  [159, 102, 126],
  [164, 154, 132, 102, 126, 706, 710, 720, 724, 728, 732, 740, 742, 744, 746],
  [154, 132, 102, 126, 706, 710, 720, 724, 728, 732, 740, 742, 744, 746],
  [132, 706, 710, 720, 724, 728, 732, 740, 742, 744, 746, 102, 126],
  [437, 154, 136, 148, 150, 142, 158, 144, 166, 168, 170, 172, 146, 164],
  [424, 154, 136, 148, 150, 142, 158, 144, 166, 168, 170, 172, 146, 164],
  [104, 124, 90],
  [124, 90],
  [90],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 480 then (if i < 240 then (if i < 120 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 80 then rowsAtPart3[i-60]?.getD [] else (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []))) else (if i < 180 then (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])) else (if i < 200 then rowsAtPart9[i-180]?.getD [] else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD [])))) else (if i < 360 then (if i < 300 then (if i < 260 then rowsAtPart12[i-240]?.getD [] else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD [])) else (if i < 320 then rowsAtPart15[i-300]?.getD [] else (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []))) else (if i < 420 then (if i < 380 then rowsAtPart18[i-360]?.getD [] else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD [])) else (if i < 440 then rowsAtPart21[i-420]?.getD [] else (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []))))) else (if i < 720 then (if i < 600 then (if i < 540 then (if i < 500 then rowsAtPart24[i-480]?.getD [] else (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD [])) else (if i < 560 then rowsAtPart27[i-540]?.getD [] else (if i < 580 then rowsAtPart28[i-560]?.getD [] else rowsAtPart29[i-580]?.getD []))) else (if i < 660 then (if i < 620 then rowsAtPart30[i-600]?.getD [] else (if i < 640 then rowsAtPart31[i-620]?.getD [] else rowsAtPart32[i-640]?.getD [])) else (if i < 680 then rowsAtPart33[i-660]?.getD [] else (if i < 700 then rowsAtPart34[i-680]?.getD [] else rowsAtPart35[i-700]?.getD [])))) else (if i < 840 then (if i < 780 then (if i < 740 then rowsAtPart36[i-720]?.getD [] else (if i < 760 then rowsAtPart37[i-740]?.getD [] else rowsAtPart38[i-760]?.getD [])) else (if i < 800 then rowsAtPart39[i-780]?.getD [] else (if i < 820 then rowsAtPart40[i-800]?.getD [] else rowsAtPart41[i-820]?.getD []))) else (if i < 900 then (if i < 860 then rowsAtPart42[i-840]?.getD [] else (if i < 880 then rowsAtPart43[i-860]?.getD [] else rowsAtPart44[i-880]?.getD [])) else (if i < 940 then (if i < 920 then rowsAtPart45[i-900]?.getD [] else rowsAtPart46[i-920]?.getD []) else (if i < 960 then rowsAtPart47[i-940]?.getD [] else rowsAtPart48[i-960]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 2, 0, 1),
  (1, 2, 0, 6),
  (1, 2, 0, 8),
  (1, 2, 0, 10),
  (1, 2, 0, 11),
  (1, 2, 0, 13),
  (1, 2, 0, 16),
  (1, 2, 0, 18),
  (1, 2, 0, 20),
  (1, 2, 0, 21),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 10),
  (1, 2, 1, 11),
  (1, 2, 1, 12),
  (1, 2, 1, 14),
  (1, 2, 1, 15)
]

def keysAtPart1 : Array (Key) := #[
  (1, 2, 1, 16),
  (1, 2, 1, 17),
  (1, 2, 1, 18),
  (1, 2, 1, 19),
  (1, 2, 1, 20),
  (1, 2, 5, 6),
  (1, 2, 5, 8),
  (1, 2, 5, 10),
  (1, 2, 5, 11),
  (1, 2, 5, 13),
  (1, 2, 5, 18),
  (1, 2, 5, 20),
  (1, 2, 5, 21),
  (1, 2, 6, 7),
  (1, 2, 6, 8),
  (1, 2, 6, 9),
  (1, 2, 6, 10),
  (1, 2, 6, 11),
  (1, 2, 6, 12),
  (1, 2, 6, 13)
]

def keysAtPart2 : Array (Key) := #[
  (1, 2, 6, 14),
  (1, 2, 6, 15),
  (1, 2, 6, 16),
  (1, 2, 6, 17),
  (1, 2, 6, 18),
  (1, 2, 6, 19),
  (1, 2, 6, 20),
  (1, 2, 6, 21),
  (1, 2, 7, 8),
  (1, 2, 7, 10),
  (1, 2, 7, 11),
  (1, 2, 7, 13),
  (1, 2, 7, 18),
  (1, 2, 7, 20),
  (1, 2, 7, 21),
  (1, 2, 8, 9),
  (1, 2, 8, 10),
  (1, 2, 8, 11),
  (1, 2, 8, 12),
  (1, 2, 8, 13)
]

def keysAtPart3 : Array (Key) := #[
  (1, 2, 8, 14),
  (1, 2, 8, 15),
  (1, 2, 8, 16),
  (1, 2, 8, 17),
  (1, 2, 8, 18),
  (1, 2, 8, 19),
  (1, 2, 8, 20),
  (1, 2, 8, 21),
  (1, 2, 9, 10),
  (1, 2, 9, 11),
  (1, 2, 9, 13),
  (1, 2, 9, 14),
  (1, 2, 9, 16),
  (1, 2, 9, 18),
  (1, 2, 9, 20),
  (1, 2, 9, 21),
  (1, 2, 10, 12),
  (1, 2, 10, 14),
  (1, 2, 10, 15),
  (1, 2, 10, 16)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 10, 17),
  (1, 2, 10, 18),
  (1, 2, 10, 19),
  (1, 2, 10, 20),
  (1, 2, 11, 12),
  (1, 2, 11, 14),
  (1, 2, 11, 15),
  (1, 2, 11, 16),
  (1, 2, 11, 17),
  (1, 2, 11, 18),
  (1, 2, 11, 19),
  (1, 2, 11, 20),
  (1, 2, 12, 13),
  (1, 2, 12, 16),
  (1, 2, 12, 18),
  (1, 2, 12, 20),
  (1, 2, 12, 21),
  (1, 2, 13, 14),
  (1, 2, 13, 15),
  (1, 2, 13, 16)
]

def keysAtPart5 : Array (Key) := #[
  (1, 2, 13, 17),
  (1, 2, 13, 18),
  (1, 2, 13, 19),
  (1, 2, 13, 20),
  (1, 2, 14, 16),
  (1, 2, 14, 17),
  (1, 2, 14, 18),
  (1, 2, 14, 20),
  (1, 2, 14, 21),
  (1, 2, 15, 16),
  (1, 2, 15, 18),
  (1, 2, 15, 20),
  (1, 2, 15, 21),
  (1, 2, 16, 17),
  (1, 2, 16, 18),
  (1, 2, 16, 20),
  (1, 2, 16, 21),
  (1, 2, 17, 18),
  (1, 2, 17, 20),
  (1, 2, 17, 21)
]

def keysAtPart6 : Array (Key) := #[
  (1, 2, 18, 19),
  (1, 2, 18, 20),
  (1, 2, 18, 21),
  (1, 2, 19, 20),
  (1, 2, 19, 21),
  (1, 2, 20, 21),
  (1, 3, 0, 2),
  (1, 3, 0, 5),
  (1, 3, 0, 6),
  (1, 3, 0, 7),
  (1, 3, 0, 8),
  (1, 3, 0, 9),
  (1, 3, 0, 11),
  (1, 3, 0, 13),
  (1, 3, 0, 14),
  (1, 3, 0, 16),
  (1, 3, 0, 17),
  (1, 3, 0, 18),
  (1, 3, 0, 19),
  (1, 3, 0, 20)
]

def keysAtPart7 : Array (Key) := #[
  (1, 3, 2, 5),
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 11),
  (1, 3, 2, 12),
  (1, 3, 2, 13),
  (1, 3, 2, 14),
  (1, 3, 2, 16),
  (1, 3, 2, 17),
  (1, 3, 2, 18),
  (1, 3, 2, 19),
  (1, 3, 2, 20),
  (1, 3, 2, 21),
  (1, 3, 5, 11),
  (1, 3, 5, 13),
  (1, 3, 5, 16),
  (1, 3, 6, 11)
]

def keysAtPart8 : Array (Key) := #[
  (1, 3, 6, 13),
  (1, 3, 7, 11),
  (1, 3, 7, 13),
  (1, 3, 7, 16),
  (1, 3, 8, 11),
  (1, 3, 8, 13),
  (1, 3, 9, 11),
  (1, 3, 9, 13),
  (1, 3, 9, 16),
  (1, 3, 10, 11),
  (1, 3, 10, 13),
  (1, 3, 11, 12),
  (1, 3, 11, 14),
  (1, 3, 11, 16),
  (1, 3, 11, 17),
  (1, 3, 11, 18),
  (1, 3, 11, 19),
  (1, 3, 11, 20),
  (1, 3, 12, 13),
  (1, 3, 13, 14)
]

def keysAtPart9 : Array (Key) := #[
  (1, 3, 13, 16),
  (1, 3, 13, 17),
  (1, 3, 13, 18),
  (1, 3, 13, 19),
  (1, 3, 13, 20),
  (1, 3, 14, 16),
  (1, 3, 16, 17),
  (1, 3, 16, 19),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 6),
  (1, 4, 0, 8),
  (1, 4, 0, 10),
  (1, 4, 0, 12),
  (1, 4, 0, 15),
  (1, 4, 0, 18),
  (1, 4, 0, 20),
  (1, 4, 0, 21),
  (1, 4, 1, 2),
  (1, 4, 1, 7)
]

def keysAtPart10 : Array (Key) := #[
  (1, 4, 1, 9),
  (1, 4, 1, 12),
  (1, 4, 1, 14),
  (1, 4, 1, 15),
  (1, 4, 1, 17),
  (1, 4, 1, 19),
  (1, 4, 2, 3),
  (1, 4, 2, 6),
  (1, 4, 2, 8),
  (1, 4, 2, 10),
  (1, 4, 2, 15),
  (1, 4, 2, 18),
  (1, 4, 2, 20),
  (1, 4, 2, 21),
  (1, 4, 3, 7),
  (1, 4, 3, 9),
  (1, 4, 3, 12),
  (1, 4, 3, 14),
  (1, 4, 3, 17),
  (1, 4, 3, 19)
]

def keysAtPart11 : Array (Key) := #[
  (1, 4, 6, 7),
  (1, 4, 6, 9),
  (1, 4, 6, 12),
  (1, 4, 6, 14),
  (1, 4, 6, 17),
  (1, 4, 6, 19),
  (1, 4, 6, 21),
  (1, 4, 7, 8),
  (1, 4, 7, 10),
  (1, 4, 7, 12),
  (1, 4, 7, 14),
  (1, 4, 7, 15),
  (1, 4, 7, 18),
  (1, 4, 7, 20),
  (1, 4, 7, 21),
  (1, 4, 8, 9),
  (1, 4, 8, 12),
  (1, 4, 8, 14),
  (1, 4, 8, 17),
  (1, 4, 8, 19)
]

def keysAtPart12 : Array (Key) := #[
  (1, 4, 9, 10),
  (1, 4, 9, 12),
  (1, 4, 9, 15),
  (1, 4, 9, 18),
  (1, 4, 9, 20),
  (1, 4, 9, 21),
  (1, 4, 10, 12),
  (1, 4, 10, 14),
  (1, 4, 10, 15),
  (1, 4, 10, 17),
  (1, 4, 10, 19),
  (1, 4, 11, 14),
  (1, 4, 11, 15),
  (1, 4, 12, 15),
  (1, 4, 12, 17),
  (1, 4, 12, 18),
  (1, 4, 12, 19),
  (1, 4, 12, 20),
  (1, 4, 12, 21),
  (1, 4, 13, 14)
]

def keysAtPart13 : Array (Key) := #[
  (1, 4, 13, 15),
  (1, 4, 14, 15),
  (1, 4, 14, 17),
  (1, 4, 14, 18),
  (1, 4, 14, 19),
  (1, 4, 14, 20),
  (1, 4, 14, 21),
  (1, 4, 15, 17),
  (1, 4, 15, 18),
  (1, 4, 15, 19),
  (1, 4, 15, 20),
  (1, 4, 17, 18),
  (1, 4, 17, 20),
  (1, 4, 17, 21),
  (1, 4, 18, 19),
  (1, 4, 19, 20),
  (1, 4, 19, 21),
  (1, 6, 0, 1),
  (1, 6, 0, 3),
  (1, 6, 0, 5)
]

def keysAtPart14 : Array (Key) := #[
  (1, 6, 0, 8),
  (1, 6, 0, 10),
  (1, 6, 0, 12),
  (1, 6, 0, 14),
  (1, 6, 0, 15),
  (1, 6, 0, 17),
  (1, 6, 0, 19),
  (1, 6, 0, 21),
  (1, 6, 1, 2),
  (1, 6, 1, 8),
  (1, 6, 1, 9),
  (1, 6, 1, 11),
  (1, 6, 1, 12),
  (1, 6, 1, 19),
  (1, 6, 1, 20),
  (1, 6, 2, 3),
  (1, 6, 2, 5),
  (1, 6, 2, 8),
  (1, 6, 2, 10),
  (1, 6, 2, 14)
]

def keysAtPart15 : Array (Key) := #[
  (1, 6, 2, 15),
  (1, 6, 2, 17),
  (1, 6, 2, 19),
  (1, 6, 2, 21),
  (1, 6, 3, 8),
  (1, 6, 3, 9),
  (1, 6, 3, 11),
  (1, 6, 3, 12),
  (1, 6, 3, 19),
  (1, 6, 3, 20),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 19),
  (1, 6, 5, 20),
  (1, 6, 8, 9),
  (1, 6, 8, 11),
  (1, 6, 8, 12),
  (1, 6, 8, 13)
]

def keysAtPart16 : Array (Key) := #[
  (1, 6, 8, 15),
  (1, 6, 8, 17),
  (1, 6, 8, 19),
  (1, 6, 8, 21),
  (1, 6, 9, 10),
  (1, 6, 9, 14),
  (1, 6, 9, 15),
  (1, 6, 9, 17),
  (1, 6, 9, 19),
  (1, 6, 9, 21),
  (1, 6, 10, 11),
  (1, 6, 10, 12),
  (1, 6, 10, 14),
  (1, 6, 10, 19),
  (1, 6, 10, 20),
  (1, 6, 11, 14),
  (1, 6, 11, 15),
  (1, 6, 11, 17),
  (1, 6, 11, 21),
  (1, 6, 12, 14)
]

def keysAtPart17 : Array (Key) := #[
  (1, 6, 12, 15),
  (1, 6, 12, 17),
  (1, 6, 12, 19),
  (1, 6, 12, 20),
  (1, 6, 12, 21),
  (1, 6, 14, 17),
  (1, 6, 14, 19),
  (1, 6, 14, 20),
  (1, 6, 15, 19),
  (1, 6, 15, 20),
  (1, 6, 17, 19),
  (1, 6, 17, 20),
  (1, 6, 19, 20),
  (1, 6, 19, 21),
  (1, 6, 20, 21),
  (1, 8, 0, 1),
  (1, 8, 0, 3),
  (1, 8, 0, 5),
  (1, 8, 0, 7),
  (1, 8, 0, 10)
]

def keysAtPart18 : Array (Key) := #[
  (1, 8, 0, 14),
  (1, 8, 0, 15),
  (1, 8, 0, 17),
  (1, 8, 0, 19),
  (1, 8, 0, 21),
  (1, 8, 1, 2),
  (1, 8, 1, 4),
  (1, 8, 1, 5),
  (1, 8, 1, 6),
  (1, 8, 1, 7),
  (1, 8, 1, 11),
  (1, 8, 1, 12),
  (1, 8, 1, 13),
  (1, 8, 1, 15),
  (1, 8, 1, 16),
  (1, 8, 1, 17),
  (1, 8, 1, 19),
  (1, 8, 2, 3),
  (1, 8, 2, 5),
  (1, 8, 2, 7)
]

def keysAtPart19 : Array (Key) := #[
  (1, 8, 2, 10),
  (1, 8, 2, 14),
  (1, 8, 2, 15),
  (1, 8, 2, 17),
  (1, 8, 2, 19),
  (1, 8, 2, 21),
  (1, 8, 3, 4),
  (1, 8, 3, 6),
  (1, 8, 3, 11),
  (1, 8, 3, 12),
  (1, 8, 3, 13),
  (1, 8, 3, 16),
  (1, 8, 4, 5),
  (1, 8, 4, 7),
  (1, 8, 4, 10),
  (1, 8, 4, 14),
  (1, 8, 4, 15),
  (1, 8, 4, 17),
  (1, 8, 4, 19),
  (1, 8, 4, 21)
]

def keysAtPart20 : Array (Key) := #[
  (1, 8, 5, 6),
  (1, 8, 5, 11),
  (1, 8, 5, 12),
  (1, 8, 5, 13),
  (1, 8, 5, 16),
  (1, 8, 6, 7),
  (1, 8, 6, 10),
  (1, 8, 6, 14),
  (1, 8, 6, 15),
  (1, 8, 6, 17),
  (1, 8, 6, 19),
  (1, 8, 6, 21),
  (1, 8, 7, 10),
  (1, 8, 7, 11),
  (1, 8, 7, 12),
  (1, 8, 7, 13),
  (1, 8, 7, 16),
  (1, 8, 7, 21),
  (1, 8, 10, 11),
  (1, 8, 10, 12)
]

def keysAtPart21 : Array (Key) := #[
  (1, 8, 10, 13),
  (1, 8, 10, 14),
  (1, 8, 10, 16),
  (1, 8, 10, 17),
  (1, 8, 10, 19),
  (1, 8, 11, 12),
  (1, 8, 11, 14),
  (1, 8, 11, 15),
  (1, 8, 11, 17),
  (1, 8, 11, 19),
  (1, 8, 11, 21),
  (1, 8, 12, 14),
  (1, 8, 12, 15),
  (1, 8, 12, 17),
  (1, 8, 12, 19),
  (1, 8, 12, 21),
  (1, 8, 13, 14),
  (1, 8, 13, 15),
  (1, 8, 13, 17),
  (1, 8, 13, 19)
]

def keysAtPart22 : Array (Key) := #[
  (1, 8, 13, 21),
  (1, 8, 14, 16),
  (1, 8, 14, 21),
  (1, 8, 15, 16),
  (1, 8, 16, 17),
  (1, 8, 16, 19),
  (1, 8, 16, 21),
  (1, 8, 17, 21),
  (1, 8, 19, 21),
  (1, 9, 1, 2),
  (1, 9, 1, 4),
  (1, 9, 1, 6),
  (1, 9, 1, 8),
  (1, 9, 1, 12),
  (1, 9, 1, 14),
  (1, 9, 1, 16),
  (1, 9, 1, 18),
  (1, 9, 1, 20),
  (1, 9, 2, 3),
  (1, 9, 2, 4)
]

def keysAtPart23 : Array (Key) := #[
  (1, 9, 2, 6),
  (1, 9, 2, 8),
  (1, 9, 2, 11),
  (1, 9, 2, 12),
  (1, 9, 2, 13),
  (1, 9, 2, 14),
  (1, 9, 2, 16),
  (1, 9, 2, 18),
  (1, 9, 2, 20),
  (1, 9, 2, 21),
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 8),
  (1, 9, 3, 16),
  (1, 9, 3, 18),
  (1, 9, 3, 20),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 4, 13),
  (1, 9, 4, 14)
]

def keysAtPart24 : Array (Key) := #[
  (1, 9, 4, 21),
  (1, 9, 5, 8),
  (1, 9, 5, 20),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 9, 6, 14),
  (1, 9, 6, 21),
  (1, 9, 7, 8),
  (1, 9, 7, 20),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 8, 14),
  (1, 9, 8, 15),
  (1, 9, 8, 17),
  (1, 9, 8, 19),
  (1, 9, 8, 21),
  (1, 9, 11, 12),
  (1, 9, 11, 14)
]

def keysAtPart25 : Array (Key) := #[
  (1, 9, 11, 16),
  (1, 9, 11, 18),
  (1, 9, 11, 20),
  (1, 9, 12, 13),
  (1, 9, 12, 16),
  (1, 9, 12, 18),
  (1, 9, 12, 20),
  (1, 9, 12, 21),
  (1, 9, 13, 14),
  (1, 9, 13, 16),
  (1, 9, 13, 18),
  (1, 9, 13, 20),
  (1, 9, 14, 16),
  (1, 9, 14, 18),
  (1, 9, 14, 20),
  (1, 9, 14, 21),
  (1, 9, 15, 20),
  (1, 9, 16, 21),
  (1, 9, 17, 20),
  (1, 9, 18, 21)
]

def keysAtPart26 : Array (Key) := #[
  (1, 9, 19, 20),
  (1, 9, 20, 21),
  (1, 10, 1, 11),
  (1, 10, 1, 12),
  (1, 10, 3, 11),
  (1, 10, 3, 12),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 11, 12),
  (1, 10, 11, 14),
  (1, 10, 11, 15),
  (1, 10, 11, 17),
  (1, 10, 11, 19),
  (1, 10, 12, 13),
  (1, 10, 12, 15),
  (1, 10, 12, 17)
]

def keysAtPart27 : Array (Key) := #[
  (1, 10, 12, 19),
  (1, 12, 3, 4),
  (1, 12, 3, 6),
  (1, 12, 3, 8),
  (1, 12, 3, 10),
  (1, 12, 3, 18),
  (1, 12, 3, 20),
  (1, 12, 3, 21),
  (1, 12, 4, 5),
  (1, 12, 4, 6),
  (1, 12, 4, 7),
  (1, 12, 4, 8),
  (1, 12, 4, 9),
  (1, 12, 4, 10),
  (1, 12, 4, 11),
  (1, 12, 4, 13),
  (1, 12, 4, 15),
  (1, 12, 4, 16),
  (1, 12, 4, 17),
  (1, 12, 4, 18)
]

def keysAtPart28 : Array (Key) := #[
  (1, 12, 4, 19),
  (1, 12, 4, 20),
  (1, 12, 4, 21),
  (1, 12, 5, 6),
  (1, 12, 5, 8),
  (1, 12, 5, 9),
  (1, 12, 5, 10),
  (1, 12, 5, 14),
  (1, 12, 5, 16),
  (1, 12, 5, 18),
  (1, 12, 5, 20),
  (1, 12, 5, 21),
  (1, 12, 6, 7),
  (1, 12, 6, 8),
  (1, 12, 6, 9),
  (1, 12, 6, 10),
  (1, 12, 6, 11),
  (1, 12, 6, 13),
  (1, 12, 6, 14),
  (1, 12, 6, 15)
]

def keysAtPart29 : Array (Key) := #[
  (1, 12, 6, 17),
  (1, 12, 6, 18),
  (1, 12, 6, 19),
  (1, 12, 6, 20),
  (1, 12, 6, 21),
  (1, 12, 7, 8),
  (1, 12, 7, 10),
  (1, 12, 7, 18),
  (1, 12, 7, 20),
  (1, 12, 7, 21),
  (1, 12, 8, 9),
  (1, 12, 8, 10),
  (1, 12, 8, 13),
  (1, 12, 8, 14),
  (1, 12, 8, 15),
  (1, 12, 8, 16),
  (1, 12, 8, 17),
  (1, 12, 8, 19),
  (1, 12, 8, 20),
  (1, 12, 8, 21)
]

def keysAtPart30 : Array (Key) := #[
  (1, 12, 9, 10),
  (1, 12, 9, 14),
  (1, 12, 9, 15),
  (1, 12, 9, 16),
  (1, 12, 9, 18),
  (1, 12, 9, 21),
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 10, 15),
  (1, 12, 10, 16),
  (1, 12, 10, 17),
  (1, 12, 10, 18),
  (1, 12, 10, 19),
  (1, 12, 10, 20),
  (1, 12, 10, 21),
  (1, 12, 11, 14),
  (1, 12, 11, 16),
  (1, 12, 13, 14),
  (1, 12, 13, 16),
  (1, 12, 13, 18)
]

def keysAtPart31 : Array (Key) := #[
  (1, 12, 13, 20),
  (1, 12, 13, 21),
  (1, 12, 14, 15),
  (1, 12, 14, 18),
  (1, 12, 14, 20),
  (1, 12, 14, 21),
  (1, 12, 15, 16),
  (1, 12, 15, 18),
  (1, 12, 15, 20),
  (1, 12, 15, 21),
  (1, 12, 16, 18),
  (1, 12, 16, 20),
  (1, 12, 16, 21),
  (1, 12, 17, 18),
  (1, 12, 17, 20),
  (1, 12, 17, 21),
  (1, 12, 18, 19),
  (1, 12, 18, 20),
  (1, 12, 18, 21),
  (1, 12, 19, 20)
]

def keysAtPart32 : Array (Key) := #[
  (1, 12, 19, 21),
  (1, 12, 20, 21),
  (1, 16, 0, 1),
  (1, 16, 0, 3),
  (1, 16, 0, 8),
  (1, 16, 0, 10),
  (1, 16, 0, 12),
  (1, 16, 0, 14),
  (1, 16, 0, 15),
  (1, 16, 0, 17),
  (1, 16, 0, 18),
  (1, 16, 0, 20),
  (1, 16, 0, 21),
  (1, 16, 1, 2),
  (1, 16, 1, 7),
  (1, 16, 1, 9),
  (1, 16, 1, 11),
  (1, 16, 1, 15),
  (1, 16, 1, 17),
  (1, 16, 1, 19)
]

def keysAtPart33 : Array (Key) := #[
  (1, 16, 2, 3),
  (1, 16, 2, 8),
  (1, 16, 2, 10),
  (1, 16, 2, 12),
  (1, 16, 2, 14),
  (1, 16, 2, 15),
  (1, 16, 2, 18),
  (1, 16, 2, 20),
  (1, 16, 2, 21),
  (1, 16, 3, 7),
  (1, 16, 3, 9),
  (1, 16, 3, 11),
  (1, 16, 3, 15),
  (1, 16, 3, 17),
  (1, 16, 3, 19),
  (1, 16, 7, 8),
  (1, 16, 7, 10),
  (1, 16, 7, 12),
  (1, 16, 7, 14),
  (1, 16, 7, 15)
]

def keysAtPart34 : Array (Key) := #[
  (1, 16, 7, 18),
  (1, 16, 7, 20),
  (1, 16, 7, 21),
  (1, 16, 8, 9),
  (1, 16, 8, 11),
  (1, 16, 8, 15),
  (1, 16, 8, 17),
  (1, 16, 8, 19),
  (1, 16, 9, 10),
  (1, 16, 9, 12),
  (1, 16, 9, 14),
  (1, 16, 9, 15),
  (1, 16, 9, 18),
  (1, 16, 9, 20),
  (1, 16, 9, 21),
  (1, 16, 10, 11),
  (1, 16, 10, 15),
  (1, 16, 10, 17),
  (1, 16, 10, 19),
  (1, 16, 11, 12)
]

def keysAtPart35 : Array (Key) := #[
  (1, 16, 11, 14),
  (1, 16, 11, 15),
  (1, 16, 11, 17),
  (1, 16, 11, 18),
  (1, 16, 11, 20),
  (1, 16, 11, 21),
  (1, 16, 12, 15),
  (1, 16, 12, 17),
  (1, 16, 12, 19),
  (1, 16, 14, 15),
  (1, 16, 14, 17),
  (1, 16, 14, 19),
  (1, 16, 15, 17),
  (1, 16, 15, 18),
  (1, 16, 15, 19),
  (1, 16, 15, 20),
  (1, 16, 15, 21),
  (1, 16, 17, 18),
  (1, 16, 17, 20),
  (1, 16, 17, 21)
]

def keysAtPart36 : Array (Key) := #[
  (1, 16, 18, 19),
  (1, 16, 19, 20),
  (1, 16, 19, 21),
  (1, 19, 0, 2),
  (1, 19, 0, 4),
  (1, 19, 0, 6),
  (1, 19, 0, 12),
  (1, 19, 0, 14),
  (1, 19, 0, 16),
  (1, 19, 0, 18),
  (1, 19, 0, 20),
  (1, 19, 2, 4),
  (1, 19, 2, 6),
  (1, 19, 2, 10),
  (1, 19, 2, 11),
  (1, 19, 2, 12),
  (1, 19, 2, 14),
  (1, 19, 2, 16),
  (1, 19, 2, 18),
  (1, 19, 2, 20)
]

def keysAtPart37 : Array (Key) := #[
  (1, 19, 4, 10),
  (1, 19, 4, 12),
  (1, 19, 4, 14),
  (1, 19, 4, 18),
  (1, 19, 4, 20),
  (1, 19, 6, 10),
  (1, 19, 6, 11),
  (1, 19, 6, 12),
  (1, 19, 6, 14),
  (1, 19, 6, 18),
  (1, 19, 6, 20),
  (1, 19, 10, 11),
  (1, 19, 10, 16),
  (1, 19, 10, 18),
  (1, 19, 11, 12),
  (1, 19, 11, 14),
  (1, 19, 11, 20),
  (1, 19, 12, 16),
  (1, 19, 12, 18),
  (1, 19, 14, 16)
]

def keysAtPart38 : Array (Key) := #[
  (1, 19, 14, 18),
  (1, 19, 16, 18),
  (1, 19, 16, 20),
  (1, 19, 18, 20),
  (2, 3485018, 0, 0),
  (2, 666261, 0, 0),
  (2, 338261, 0, 0),
  (2, 3485013, 0, 0),
  (2, 703145, 0, 0),
  (2, 600597, 0, 0),
  (2, 699061, 0, 0),
  (2, 3419482, 0, 0),
  (2, 2337914, 0, 0),
  (2, 80469, 0, 0),
  (2, 342357, 0, 0),
  (2, 3849899, 0, 0),
  (2, 604757, 0, 0),
  (2, 1970053, 0, 0),
  (2, 703141, 0, 0),
  (2, 14357, 0, 0)
]

def keysAtPart39 : Array (Key) := #[
  (2, 4173290, 0, 0),
  (2, 1124949, 0, 0),
  (2, 3452250, 0, 0),
  (2, 4145127, 0, 0),
  (2, 3419462, 0, 0),
  (2, 3480913, 0, 0),
  (2, 4169713, 0, 0),
  (2, 330581, 0, 0),
  (2, 2600314, 0, 0),
  (2, 3845797, 0, 0),
  (2, 961189, 0, 0),
  (2, 3161349, 0, 0),
  (2, 2796202, 0, 0),
  (2, 1318209, 0, 0),
  (2, 3452186, 0, 0),
  (2, 2107402, 0, 0),
  (2, 3161607, 0, 0),
  (2, 690917, 0, 0),
  (2, 731797, 0, 0),
  (2, 2796203, 0, 0)
]

def keysAtPart40 : Array (Key) := #[
  (2, 3415297, 0, 0),
  (2, 2861242, 0, 0),
  (2, 2796715, 0, 0),
  (2, 793217, 0, 0),
  (2, 7169, 0, 0),
  (2, 3057834, 0, 0),
  (2, 108565, 0, 0),
  (2, 2112519, 0, 0),
  (2, 3419398, 0, 0),
  (2, 2103297, 0, 0),
  (2, 1387860, 0, 0),
  (2, 1384273, 0, 0),
  (2, 2075636, 0, 0),
  (2, 1055233, 0, 0),
  (2, 1314565, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 400 then (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 140 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))))) else (if i < 300 then (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))) else (if i < 340 then (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0)) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0)))))) else (if i < 600 then (if i < 500 then (if i < 440 then (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0)) else (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else (if i < 480 then keysAtPart23[i-460]?.getD (3,0,0,0) else keysAtPart24[i-480]?.getD (3,0,0,0)))) else (if i < 540 then (if i < 520 then keysAtPart25[i-500]?.getD (3,0,0,0) else keysAtPart26[i-520]?.getD (3,0,0,0)) else (if i < 560 then keysAtPart27[i-540]?.getD (3,0,0,0) else (if i < 580 then keysAtPart28[i-560]?.getD (3,0,0,0) else keysAtPart29[i-580]?.getD (3,0,0,0))))) else (if i < 700 then (if i < 640 then (if i < 620 then keysAtPart30[i-600]?.getD (3,0,0,0) else keysAtPart31[i-620]?.getD (3,0,0,0)) else (if i < 660 then keysAtPart32[i-640]?.getD (3,0,0,0) else (if i < 680 then keysAtPart33[i-660]?.getD (3,0,0,0) else keysAtPart34[i-680]?.getD (3,0,0,0)))) else (if i < 760 then (if i < 720 then keysAtPart35[i-700]?.getD (3,0,0,0) else (if i < 740 then keysAtPart36[i-720]?.getD (3,0,0,0) else keysAtPart37[i-740]?.getD (3,0,0,0))) else (if i < 780 then keysAtPart38[i-760]?.getD (3,0,0,0) else (if i < 800 then keysAtPart39[i-780]?.getD (3,0,0,0) else keysAtPart40[i-800]?.getD (3,0,0,0)))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(449, 401), (450, 405), (451, 409), (452, 413), (453, 421), (454, 425), (455, 429), (456, 433), (457, 437), (792, 0)],
  [(767, 438), (507, 421), (515, 425), (792, 0)],
  [(523, 443), (525, 447), (527, 451), (529, 455), (531, 459), (532, 463), (537, 467), (538, 471), (539, 475), (540, 479), (799, 0)],
  [(817, 465), (522, 443), (524, 447), (526, 451), (528, 455), (530, 459), (533, 469), (534, 471), (535, 475), (536, 479), (810, 0)],
  [(817, 465), (818, 463), (547, 535), (562, 537), (571, 539), (584, 541), (589, 543), (599, 545), (605, 547), (614, 549), (621, 555), (625, 557), (629, 559), (632, 561), (635, 563), (638, 565), (640, 567), (641, 569), (809, 0)],
  [(210, 181), (267, 211), (268, 213), (783, 0)],
  [(247, 197), (259, 203), (261, 207), (263, 213), (780, 0)],
  [(204, 179), (218, 183), (224, 189), (238, 193), (249, 197), (254, 201), (262, 205), (267, 207), (271, 213), (272, 217), (273, 219), (765, 0)],
  [(727, 837), (736, 841), (742, 845), (748, 849), (755, 859), (759, 869), (760, 873), (787, 0)],
  [(192, 197), (193, 201), (194, 207), (195, 213), (765, 0)],
  [(242, 195), (248, 197), (252, 199), (260, 203), (820, 0)],
  [(726, 837), (735, 841), (741, 845), (747, 849), (754, 859), (757, 869), (758, 873), (787, 0)],
  [(462, 401), (476, 405), (483, 409), (490, 413), (498, 421), (499, 425), (500, 429), (501, 433), (502, 437), (792, 0)],
  [(19, 91), (41, 101), (61, 105), (78, 109), (86, 111), (98, 115), (109, 121), (110, 125), (111, 129), (112, 131), (764, 0)],
  [(464, 401), (478, 405), (485, 409), (492, 413), (503, 421), (508, 425), (509, 429), (510, 433), (511, 437), (792, 0)],
  [(822, 211), (251, 199), (821, 0)],
  [(827, 419), (564, 539), (585, 543), (590, 547), (594, 559), (596, 563), (597, 567), (800, 0)],
  [(819, 571), (548, 537), (567, 557), (568, 561), (569, 565), (570, 569), (768, 0)],
  [(819, 571), (556, 537), (608, 549), (622, 557), (626, 561), (627, 565), (628, 569), (768, 0)],
  [(819, 571), (826, 861), (542, 535), (563, 539), (572, 543), (577, 555), (578, 557), (579, 559), (580, 563), (582, 567), (811, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(819, 571), (826, 861), (541, 535), (548, 539), (550, 543), (558, 563), (560, 567), (811, 0)],
  [(819, 571), (828, 119), (616, 551), (630, 565), (631, 569), (784, 0)],
  [(543, 535), (551, 537), (593, 557), (595, 561), (831, 0)],
  [(819, 571), (555, 537), (577, 541), (592, 545), (606, 549), (617, 557), (618, 561), (619, 565), (620, 569), (768, 0)],
  [(370, 355), (388, 359), (401, 363), (413, 367), (418, 373), (425, 377), (426, 381), (427, 383), (428, 387), (429, 391), (430, 395), (766, 0)],
  [(371, 355), (389, 359), (402, 363), (414, 367), (419, 373), (431, 381), (432, 383), (433, 387), (434, 391), (435, 395), (774, 0)],
  [(840, 377), (355, 355), (356, 359), (357, 363), (358, 367), (359, 373), (360, 381), (361, 383), (362, 387), (363, 391), (364, 395), (766, 0)],
  [(730, 837), (739, 841), (744, 845), (750, 849), (756, 859), (762, 869), (763, 873), (787, 0)],
  [(819, 571), (826, 861), (838, 555), (842, 877), (543, 535), (564, 539), (585, 543), (594, 559), (596, 563), (597, 567), (787, 840), (811, 856), (733, 0)],
  [(68, 109), (69, 111), (70, 115), (74, 129), (75, 131), (764, 0)],
  [(82, 109), (90, 111), (102, 115), (123, 129), (124, 131), (764, 0)],
  [(819, 571), (828, 119), (838, 555), (844, 107), (845, 127), (808, 102), (49, 109), (50, 111), (51, 115), (53, 129), (54, 131), (764, 0)],
  [(77, 109), (107, 129), (108, 131), (764, 0)],
  [(593, 545), (607, 549), (615, 551), (623, 565), (624, 569), (846, 0)],
  [(819, 571), (828, 119), (838, 555), (7, 89), (73, 107), (106, 117), (120, 127), (784, 0)],
  [(17, 91), (38, 101), (58, 105), (76, 109), (84, 111), (92, 115), (93, 121), (94, 125), (95, 129), (96, 131), (764, 0)],
  [(819, 571), (838, 555), (839, 375), (840, 377), (841, 353), (768, 568), (546, 535), (588, 543), (634, 563), (639, 567), (813, 0)],
  [(819, 571), (826, 861), (838, 555), (842, 877), (850, 113), (787, 840), (843, 545), (733, 857), (834, 541), (832, 539), (833, 559), (836, 561), (835, 537), (851, 564), (545, 535), (587, 543), (633, 563), (636, 567), (811, 0)],
  [(827, 419), (829, 423), (463, 401), (477, 405), (484, 409), (491, 413), (504, 429), (505, 433), (506, 437), (816, 0)],
  [(819, 571), (827, 419), (838, 555), (853, 421), (544, 535), (553, 537), (566, 539), (575, 541), (586, 543), (591, 545), (600, 547), (607, 557), (608, 559), (609, 561), (610, 563), (611, 565), (612, 567), (613, 569), (804, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(14, 91), (35, 101), (55, 105), (71, 117), (72, 121), (73, 125), (844, 0)],
  [(819, 571), (828, 119), (838, 555), (850, 113), (854, 549), (855, 107), (846, 104), (808, 126), (65, 0)],
  [(0, 91), (1, 101), (2, 105), (3, 109), (4, 111), (5, 115), (6, 121), (7, 125), (8, 129), (9, 131), (764, 0)],
  [(850, 113), (854, 549), (857, 89), (554, 551), (561, 569), (846, 0)],
  [(819, 571), (850, 113), (854, 549), (857, 89), (858, 537), (846, 550), (848, 557), (576, 541), (616, 561), (768, 0)],
  [(850, 113), (854, 549), (857, 89), (858, 537), (859, 568), (848, 557), (570, 539), (583, 541), (628, 559), (631, 561), (851, 0)],
  [(80, 109), (88, 111), (100, 115), (118, 129), (119, 131), (764, 0)],
  [(27, 109), (28, 111), (29, 115), (31, 129), (32, 131), (764, 0)],
  [(828, 119), (842, 877), (850, 113), (737, 841), (752, 857), (814, 0)],
  [(854, 549), (855, 107), (857, 89), (731, 845), (732, 849), (852, 0)],
  [(828, 119), (842, 877), (850, 113), (863, 869), (864, 841), (814, 856), (740, 845), (745, 849), (787, 0)],
  [(823, 865), (826, 861), (828, 119), (842, 877), (865, 858), (734, 841), (746, 849), (751, 857), (801, 0)],
  [(828, 119), (839, 375), (840, 377), (841, 353), (375, 355), (383, 357), (423, 373), (438, 379), (447, 395), (796, 0)],
  [(840, 377), (372, 355), (390, 359), (403, 363), (415, 367), (420, 373), (436, 381), (437, 383), (438, 387), (439, 391), (440, 395), (766, 0)],
  [(828, 119), (839, 375), (840, 377), (841, 353), (868, 379), (373, 355), (382, 357), (796, 0)],
  [(839, 375), (841, 353), (850, 113), (868, 379), (365, 357), (367, 363), (369, 367), (376, 391), (789, 0)],
  [(828, 119), (839, 375), (840, 377), (841, 353), (868, 379), (867, 387), (869, 383), (870, 355), (796, 356), (377, 359), (378, 363), (379, 367), (384, 391), (775, 0)],
  [(815, 399), (827, 419), (828, 119), (829, 423), (853, 421), (855, 107), (461, 401), (497, 439), (807, 0)],
  [(827, 419), (838, 555), (850, 113), (853, 421), (854, 549), (855, 107), (857, 89), (837, 545), (832, 539), (833, 559), (860, 564), (545, 535), (587, 543), (604, 547), (633, 563), (636, 567), (785, 0)],
  [(815, 399), (827, 419), (828, 119), (829, 423), (853, 421), (855, 107), (872, 413), (807, 400), (459, 405), (460, 409), (466, 429), (467, 433), (468, 437), (873, 540), (573, 545), (581, 565), (860, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(853, 421), (469, 401), (480, 405), (487, 409), (497, 413), (515, 425), (517, 429), (519, 433), (521, 437), (792, 0)],
  [(854, 549), (552, 537), (565, 539), (574, 541), (590, 545), (601, 557), (602, 559), (603, 561), (604, 565), (851, 0)],
  [(819, 571), (827, 419), (838, 555), (853, 421), (854, 549), (875, 439), (876, 547), (837, 545), (851, 564), (545, 535), (587, 543), (633, 563), (636, 567), (793, 0)],
  [(819, 571), (828, 119), (838, 555), (850, 113), (854, 549), (855, 107), (857, 89), (859, 90), (12, 103), (23, 127), (784, 0)],
  [(21, 91), (43, 101), (63, 105), (105, 117), (113, 121), (117, 125), (861, 0)],
  [(828, 119), (840, 377), (841, 353), (879, 123), (385, 357), (417, 367), (442, 381), (448, 391), (788, 0)],
  [(49, 109), (50, 111), (51, 115), (53, 129), (54, 131), (764, 0)],
  [(828, 119), (840, 377), (841, 353), (875, 439), (879, 123), (845, 127), (862, 99), (881, 103), (874, 128), (83, 109), (91, 111), (103, 115), (125, 131), (880, 395), (871, 372), (380, 357), (412, 367), (421, 381), (424, 391), (788, 0)],
  [(815, 399), (827, 419), (828, 119), (829, 423), (838, 555), (850, 113), (853, 421), (854, 549), (855, 107), (857, 89), (875, 439), (876, 547), (879, 123), (882, 90), (10, 99), (12, 103), (23, 127), (24, 129), (807, 400), (872, 413), (459, 405), (460, 409), (466, 429), (467, 433), (468, 437), (837, 545), (832, 539), (833, 559), (836, 561), (877, 536), (541, 535), (550, 543), (558, 563), (560, 567), (785, 0)],
  [(879, 123), (883, 556), (593, 545), (615, 551), (623, 565), (624, 569), (878, 98), (10, 91), (862, 0)],
  [(850, 113), (854, 549), (879, 123), (578, 541), (593, 545), (615, 551), (623, 565), (624, 569), (30, 99), (52, 103), (849, 0)],
  [(819, 571), (828, 119), (838, 555), (850, 113), (854, 549), (855, 107), (857, 89), (879, 123), (30, 99), (52, 103), (106, 117), (120, 127), (885, 557), (851, 536), (554, 551), (561, 569), (784, 0)],
  [(850, 113), (280, 265), (297, 269), (310, 275), (316, 283), (317, 287), (319, 291), (320, 295), (321, 299), (322, 303), (790, 0)],
  [(840, 377), (374, 355), (391, 359), (404, 363), (416, 367), (422, 373), (441, 381), (443, 383), (444, 387), (445, 391), (446, 395), (766, 0)],
  [(840, 377), (368, 355), (387, 359), (400, 363), (405, 367), (406, 373), (407, 381), (408, 383), (409, 387), (410, 391), (411, 395), (766, 0)],
  [(819, 571), (828, 119), (838, 555), (850, 113), (854, 549), (855, 107), (857, 89), (879, 123), (549, 541), (551, 545), (554, 551), (559, 565), (561, 569), (784, 0)],
  [(854, 549), (561, 537), (570, 539), (583, 541), (598, 545), (624, 557), (628, 559), (631, 561), (637, 565), (851, 0)],
  [(857, 89), (879, 123), (891, 569), (884, 104), (13, 91), (48, 103), (856, 0)],
  [(819, 571), (828, 119), (838, 555), (850, 113), (854, 549), (855, 107), (857, 89), (879, 123), (891, 569), (892, 100), (33, 103), (45, 127), (784, 0)],
  [(893, 98), (10, 91), (25, 101), (26, 105), (862, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(886, 125), (894, 116), (18, 91), (40, 101), (60, 105), (85, 111), (97, 115), (847, 0)],
  [(822, 211), (828, 119), (197, 177), (213, 181), (226, 189), (234, 191), (245, 195), (258, 201), (266, 205), (276, 215), (794, 0)],
  [(822, 211), (828, 119), (191, 177), (208, 181), (235, 195), (794, 0)],
  [(822, 211), (896, 219), (897, 193), (771, 180), (198, 179), (206, 183), (209, 197), (211, 213), (212, 217), (765, 0)],
  [(896, 219), (897, 193), (898, 194), (200, 179), (215, 183), (240, 197), (243, 213), (244, 217), (765, 0)],
  [(828, 119), (896, 219), (897, 193), (899, 206), (203, 179), (270, 217), (825, 0)],
  [(896, 219), (897, 193), (900, 176), (188, 179), (189, 183), (196, 217), (824, 0)],
  [(896, 219), (901, 190), (199, 179), (214, 183), (227, 193), (228, 197), (231, 207), (232, 213), (233, 217), (765, 0)],
  [(822, 211), (896, 219), (902, 200), (201, 179), (216, 183), (229, 191), (236, 193), (241, 195), (246, 197), (253, 207), (255, 213), (257, 217), (779, 0)],
  [(896, 219), (903, 204), (202, 179), (217, 183), (230, 191), (237, 193), (265, 217), (830, 0)],
  [(822, 211), (828, 119), (904, 188), (190, 177), (207, 181), (220, 191), (221, 195), (222, 201), (223, 205), (782, 0)],
  [(20, 91), (42, 101), (62, 105), (79, 109), (87, 111), (99, 115), (104, 117), (114, 125), (115, 129), (116, 131), (896, 219), (905, 214), (205, 179), (219, 183), (225, 189), (239, 193), (250, 197), (256, 201), (264, 205), (269, 207), (274, 213), (275, 217), (765, 0)],
  [(850, 113), (857, 89), (879, 123), (906, 121), (24, 91), (31, 99), (46, 101), (66, 105), (107, 117), (121, 125), (848, 557), (882, 0)],
  [(850, 113), (857, 89), (879, 123), (906, 121), (862, 99), (882, 556), (848, 0)],
  [(906, 121), (908, 116), (85, 111), (97, 115), (847, 0)],
  [(819, 571), (828, 119), (838, 555), (850, 113), (854, 549), (855, 107), (857, 89), (879, 123), (891, 569), (906, 121), (909, 90), (10, 99), (12, 103), (18, 117), (23, 127), (884, 540), (573, 545), (576, 551), (581, 565), (808, 0)],
  [(819, 571), (828, 119), (838, 555), (850, 113), (854, 549), (855, 107), (857, 89), (879, 123), (891, 569), (906, 121), (573, 545), (576, 551), (581, 565), (808, 0)],
  [(819, 571), (838, 555), (850, 113), (854, 549), (855, 107), (857, 89), (879, 123), (891, 569), (906, 121), (836, 561), (890, 537), (768, 0)],
  [(827, 419), (838, 555), (853, 421), (875, 439), (876, 547), (459, 405), (460, 409), (461, 413), (466, 429), (467, 433), (468, 437), (785, 0)],
  [(10, 91), (25, 101), (26, 105), (30, 125), (909, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(819, 571), (854, 549), (891, 569), (548, 537), (563, 541), (564, 545), (567, 557), (568, 561), (569, 565), (768, 0)],
  [(819, 571), (838, 555), (854, 549), (891, 569), (906, 121), (914, 99), (915, 539), (890, 537), (912, 564), (545, 535), (633, 563), (803, 0)],
  [(840, 377), (366, 355), (386, 359), (392, 363), (393, 367), (394, 373), (395, 381), (396, 383), (397, 387), (398, 391), (399, 395), (766, 0)],
  [(906, 121), (915, 539), (549, 541), (551, 545), (554, 551), (556, 559), (557, 561), (559, 565), (895, 0)],
  [(819, 571), (854, 549), (891, 569), (906, 121), (915, 539), (918, 537), (768, 556), (615, 551), (622, 559), (895, 0)],
  [(840, 377), (365, 355), (377, 359), (378, 363), (379, 367), (380, 373), (381, 381), (382, 383), (383, 387), (384, 391), (385, 395), (766, 0)],
  [(18, 91), (40, 101), (60, 105), (106, 125), (909, 0)],
  [(850, 113), (854, 549), (879, 123), (891, 569), (906, 121), (914, 99), (921, 117), (919, 560), (616, 551), (893, 124), (52, 103), (849, 0)],
  [(839, 375), (841, 353), (868, 379), (888, 385), (889, 365), (917, 361), (920, 357), (277, 267), (278, 271), (279, 275), (280, 281), (281, 285), (282, 289), (283, 293), (284, 295), (285, 299), (286, 303), (287, 307), (781, 0)],
  [(292, 267), (307, 271), (313, 275), (318, 281), (331, 285), (339, 293), (340, 295), (341, 299), (342, 303), (343, 305), (344, 307), (773, 0)],
  [(850, 113), (906, 121), (907, 129), (921, 117), (642, 705), (653, 709), (654, 719), (655, 723), (656, 727), (657, 735), (658, 739), (659, 743), (797, 0)],
  [(654, 707), (669, 711), (675, 721), (676, 725), (677, 729), (678, 733), (679, 735), (680, 741), (681, 745), (682, 747), (798, 0)],
  [(828, 119), (879, 123), (906, 121), (914, 99), (923, 265), (924, 289), (298, 269), (324, 283), (332, 293), (772, 0)],
  [(828, 119), (850, 113), (879, 123), (906, 121), (914, 99), (921, 117), (923, 265), (924, 289), (927, 285), (772, 292), (335, 287), (345, 299), (777, 0)],
  [(839, 375), (841, 353), (868, 379), (888, 385), (889, 365), (917, 361), (920, 357), (924, 289), (288, 267), (295, 271), (296, 275), (297, 281), (298, 285), (299, 293), (300, 295), (301, 299), (302, 303), (303, 307), (781, 0)],
  [(850, 113), (906, 121), (907, 129), (921, 117), (926, 719), (651, 705), (667, 709), (693, 723), (704, 727), (715, 735), (718, 739), (721, 743), (797, 0)],
  [(926, 719), (642, 707), (643, 711), (644, 721), (645, 725), (646, 729), (647, 733), (648, 735), (649, 739), (650, 741), (651, 745), (652, 747), (769, 0)],
  [(850, 113), (906, 121), (907, 129), (921, 117), (926, 719), (931, 705), (660, 709), (670, 723), (671, 727), (672, 735), (673, 739), (674, 743), (797, 0)],
  [(926, 719), (656, 707), (671, 711), (684, 721), (695, 725), (699, 729), (700, 733), (701, 735), (702, 739), (703, 741), (704, 745), (705, 747), (769, 0)],
  [(839, 375), (841, 353), (868, 379), (888, 385), (889, 365), (917, 361), (920, 357), (924, 289), (290, 267), (305, 271), (311, 275), (316, 281), (324, 285), (325, 293), (326, 295), (327, 299), (328, 303), (329, 307), (781, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(850, 113), (906, 121), (907, 129), (921, 117), (926, 719), (931, 705), (933, 727), (661, 709), (683, 723), (685, 735), (686, 739), (687, 743), (797, 0)],
  [(658, 707), (673, 711), (686, 721), (697, 725), (707, 729), (710, 733), (712, 735), (717, 741), (718, 745), (719, 747), (798, 0)],
  [(823, 865), (826, 861), (842, 877), (729, 837), (738, 841), (743, 845), (749, 849), (753, 857), (761, 869), (805, 0)],
  [(578, 541), (593, 545), (623, 565), (922, 0)],
  [(838, 555), (850, 113), (854, 549), (855, 107), (857, 89), (879, 123), (906, 121), (914, 99), (921, 117), (923, 265), (924, 289), (934, 283), (833, 559), (836, 561), (916, 0)],
  [(815, 399), (823, 865), (826, 861), (827, 419), (829, 423), (842, 877), (875, 439), (475, 403), (482, 407), (489, 411), (516, 427), (518, 431), (520, 435), (802, 0)],
  [(815, 399), (823, 865), (826, 861), (827, 419), (828, 119), (829, 423), (842, 877), (853, 421), (855, 107), (875, 439), (879, 123), (906, 121), (914, 99), (921, 117), (938, 557), (866, 836), (723, 841), (724, 845), (725, 849), (728, 869), (940, 437), (791, 412), (472, 403), (481, 407), (488, 411), (494, 427), (495, 431), (496, 435), (802, 0)],
  [(839, 375), (841, 353), (868, 379), (888, 385), (889, 365), (917, 361), (920, 357), (924, 289), (929, 269), (934, 283), (928, 304), (294, 267), (309, 271), (315, 275), (334, 285), (347, 293), (349, 295), (351, 299), (354, 307), (781, 0)],
  [(914, 99), (915, 539), (918, 537), (921, 117), (938, 557), (942, 280), (911, 541), (289, 267), (304, 271), (310, 275), (317, 287), (319, 291), (320, 295), (321, 299), (323, 307), (939, 544), (937, 873), (543, 535), (585, 543), (594, 559), (595, 561), (596, 563), (597, 567), (941, 400), (913, 0)],
  [(293, 267), (308, 271), (314, 275), (322, 281), (333, 285), (346, 293), (348, 295), (350, 299), (352, 305), (353, 307), (776, 0)],
  [(921, 117), (16, 91), (37, 101), (57, 105), (89, 125), (908, 0)],
  [(906, 121), (907, 129), (921, 117), (944, 303), (945, 111), (942, 114), (59, 105), (101, 125), (778, 0)],
  [(921, 117), (946, 130), (67, 105), (122, 125), (908, 0)],
  [(839, 375), (841, 353), (868, 379), (888, 385), (889, 365), (917, 361), (920, 357), (924, 289), (944, 303), (291, 267), (306, 271), (312, 275), (317, 281), (330, 285), (335, 293), (336, 295), (337, 299), (338, 307), (781, 0)],
  [(944, 303), (948, 287), (922, 564), (939, 556), (623, 0)],
  [(850, 113), (906, 121), (907, 129), (921, 117), (926, 719), (931, 705), (933, 727), (936, 739), (664, 709), (690, 723), (709, 735), (711, 743), (797, 0)],
  [(926, 719), (936, 739), (655, 707), (670, 711), (683, 721), (688, 725), (689, 729), (690, 733), (691, 735), (692, 741), (693, 745), (694, 747), (769, 0)],
  [(850, 113), (906, 121), (907, 129), (921, 117), (926, 719), (931, 705), (933, 727), (936, 739), (951, 723), (666, 709), (713, 735), (720, 743), (797, 0)],
  [(926, 719), (936, 739), (653, 707), (660, 711), (661, 721), (662, 725), (663, 729), (664, 733), (665, 735), (666, 741), (667, 745), (668, 747), (769, 0)],
  [(850, 113), (906, 121), (907, 129), (921, 117), (926, 719), (931, 705), (933, 727), (936, 739), (944, 303), (945, 111), (951, 723), (953, 709), (797, 104), (34, 101), (48, 103), (65, 127), (943, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(906, 121), (907, 129), (921, 117), (944, 303), (945, 111), (954, 124), (44, 101), (64, 105), (942, 280), (887, 0)],
  [(921, 117), (15, 91), (36, 101), (56, 105), (81, 125), (908, 0)],
  [(926, 719), (936, 739), (956, 109), (955, 742), (698, 725), (708, 729), (722, 747), (769, 0)],
  [(926, 719), (936, 739), (951, 723), (134, 133), (149, 137), (172, 155), (179, 159), (185, 165), (806, 0)],
  [(926, 719), (936, 739), (951, 723), (958, 161), (806, 154), (156, 143), (159, 145), (161, 147), (164, 149), (166, 151), (169, 153), (171, 157), (174, 167), (175, 169), (176, 171), (177, 173), (795, 0)],
  [(838, 555), (944, 303), (948, 287), (786, 534), (542, 541), (543, 545), (939, 0)],
  [(578, 541), (593, 545), (949, 0)],
  [(141, 145), (142, 147), (143, 149), (145, 153), (151, 167), (152, 169), (153, 171), (154, 173), (155, 175), (961, 557), (960, 0)],
  [(926, 719), (936, 739), (951, 723), (127, 133), (140, 137), (156, 155), (157, 159), (158, 165), (806, 0)],
  [(133, 133), (148, 137), (157, 143), (160, 145), (162, 147), (165, 149), (167, 151), (170, 153), (178, 157), (179, 161), (180, 165), (181, 167), (182, 169), (183, 171), (184, 173), (795, 0)],
  [(926, 719), (936, 739), (951, 723), (964, 159), (963, 143), (806, 136), (144, 151), (147, 157), (962, 0)],
  [(964, 159), (963, 143), (965, 164), (150, 137), (163, 147), (168, 151), (186, 167), (187, 171), (770, 0)],
  [(964, 159), (966, 154), (146, 137), (173, 165), (959, 0)],
  [(815, 399), (853, 421), (875, 439), (475, 403), (514, 425), (812, 0)],
  [(815, 399), (827, 419), (829, 423), (853, 421), (875, 439), (968, 437), (812, 402), (458, 401), (470, 405), (471, 409), (472, 413), (473, 429), (474, 433), (767, 0)],
  [(827, 419), (829, 423), (875, 439), (956, 109), (910, 100), (33, 103), (39, 115), (45, 127), (47, 131), (964, 159), (925, 707), (930, 745), (932, 711), (935, 721), (950, 733), (952, 741), (957, 734), (696, 725), (706, 729), (714, 743), (716, 747), (963, 143), (967, 132), (126, 137), (128, 145), (129, 147), (130, 149), (131, 151), (132, 155), (135, 165), (136, 167), (137, 169), (138, 171), (139, 173), (968, 437), (969, 424), (465, 401), (479, 405), (486, 409), (493, 413), (512, 429), (513, 433), (767, 0)],
  [(944, 303), (945, 111), (956, 109), (970, 104), (34, 101), (48, 103), (59, 115), (65, 127), (67, 131), (943, 0)],
  [(906, 121), (907, 129), (921, 117), (956, 109), (971, 124), (44, 101), (64, 105), (122, 131), (947, 280), (887, 0)],
  [(972, 90), (11, 101), (13, 105), (22, 125), (910, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 895 then (if i < 855 then (if i < 835 then hintsAtPart0[i-815]?.getD [] else hintsAtPart1[i-835]?.getD []) else (if i < 875 then hintsAtPart2[i-855]?.getD [] else hintsAtPart3[i-875]?.getD [])) else (if i < 935 then (if i < 915 then hintsAtPart4[i-895]?.getD [] else hintsAtPart5[i-915]?.getD []) else (if i < 955 then hintsAtPart6[i-935]?.getD [] else hintsAtPart7[i-955]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (815+i)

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
theorem allSeedsChunk800 : (List.range' 800 15).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 815) : testSeed i = true := by
  have partition : List.range 815 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 16) ++ (List.range' 624 16) ++ (List.range' 640 16) ++ (List.range' 656 16) ++ (List.range' 672 16) ++ (List.range' 688 16) ++ (List.range' 704 16) ++ (List.range' 720 16) ++ (List.range' 736 16) ++ (List.range' 752 16) ++ (List.range' 768 16) ++ (List.range' 784 16) ++ (List.range' 800 15) := by decide +kernel
  have all : (List.range 815).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576, allSeedsChunk592, allSeedsChunk608, allSeedsChunk624, allSeedsChunk640, allSeedsChunk656, allSeedsChunk672, allSeedsChunk688, allSeedsChunk704, allSeedsChunk720, allSeedsChunk736, allSeedsChunk752, allSeedsChunk768, allSeedsChunk784, allSeedsChunk800]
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
theorem allRupChunk156 : (List.range' 156 3).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 159) : testRup i = true := by
  have partition : List.range 159 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 12) ++ (List.range' 156 3) := by decide +kernel
  have all : (List.range 159).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144, allRupChunk156]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 815 973 allSeeds
  · intro j lo hi
    have check := allRup (j-815) (by omega)
    have e : 815+(j-815) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30694_aux

theorem PEqualNP.Outside.L_lib_30694 :
    let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 15], [5, 16], [6, 17], [7, 18], [8, 19], [9, 20], [0, 10], [0, 21], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [0, 1]]
    ∀ M : List (List ℕ), M.length = 22 →
      (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 14 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30694_aux.verified M hM
