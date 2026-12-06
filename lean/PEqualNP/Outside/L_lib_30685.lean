import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30685_aux
def base : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [4, 14], [5, 15], [6, 7], [7, 16], [8, 17], [9, 10], [10, 18], [0, 19], [1, 2, 12], [1, 2], [2, 3], [4, 5], [5, 6], [7, 8], [8, 9], [0, 10], [0, 1]]
def n : ℕ := 20
def s : ℕ := 3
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
  [41, 63],
  [47, 63],
  [49, 63],
  [51, 63],
  [53, 63],
  [55, 63],
  [57, 63],
  [59, 63],
  [63, 65],
  [63, 69],
  [63, 71],
  [63, 73],
  [63, 75],
  [63, 77],
  [81, 83],
  [81, 93],
  [81, 97],
  [81, 101],
  [81, 107],
  [81, 111]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [81, 113],
  [81, 119],
  [83, 91],
  [83, 93],
  [83, 95],
  [83, 97],
  [83, 99],
  [83, 105],
  [83, 107],
  [83, 109],
  [83, 111],
  [83, 113],
  [83, 115],
  [83, 117],
  [91, 93],
  [91, 97],
  [91, 101],
  [91, 107],
  [91, 111],
  [91, 113]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [91, 119],
  [93, 95],
  [93, 97],
  [93, 99],
  [93, 101],
  [93, 105],
  [93, 107],
  [93, 109],
  [93, 111],
  [93, 113],
  [93, 115],
  [93, 117],
  [93, 119],
  [95, 97],
  [95, 101],
  [95, 107],
  [95, 111],
  [95, 113],
  [95, 119],
  [97, 99]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [97, 101],
  [97, 105],
  [97, 107],
  [97, 109],
  [97, 111],
  [97, 113],
  [97, 115],
  [97, 117],
  [97, 119],
  [99, 101],
  [99, 107],
  [99, 111],
  [99, 113],
  [99, 119],
  [101, 105],
  [101, 107],
  [101, 109],
  [101, 111],
  [101, 113],
  [101, 115]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [101, 117],
  [105, 107],
  [105, 109],
  [105, 111],
  [105, 113],
  [105, 119],
  [107, 109],
  [107, 111],
  [107, 113],
  [107, 115],
  [107, 117],
  [107, 119],
  [109, 111],
  [109, 113],
  [109, 119],
  [111, 113],
  [111, 115],
  [111, 117],
  [111, 119],
  [113, 115]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [113, 117],
  [113, 119],
  [115, 119],
  [117, 119],
  [161, 163],
  [161, 167],
  [161, 173],
  [161, 175],
  [161, 177],
  [161, 181],
  [161, 187],
  [161, 189],
  [161, 193],
  [161, 199],
  [163, 165],
  [163, 167],
  [163, 175],
  [163, 179],
  [163, 183],
  [163, 185]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [163, 187],
  [163, 189],
  [163, 195],
  [163, 197],
  [165, 167],
  [165, 173],
  [165, 175],
  [165, 177],
  [165, 179],
  [165, 181],
  [165, 185],
  [165, 187],
  [165, 189],
  [165, 193],
  [165, 199],
  [167, 173],
  [167, 175],
  [167, 177],
  [167, 179],
  [167, 181]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [167, 183],
  [167, 185],
  [167, 193],
  [167, 195],
  [167, 197],
  [167, 199],
  [173, 175],
  [173, 177],
  [173, 179],
  [173, 183],
  [173, 187],
  [173, 189],
  [173, 195],
  [173, 197],
  [175, 177],
  [175, 179],
  [175, 181],
  [175, 185],
  [175, 187],
  [175, 189]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [175, 195],
  [175, 197],
  [175, 199],
  [177, 179],
  [177, 183],
  [177, 185],
  [177, 187],
  [177, 189],
  [177, 195],
  [177, 197],
  [179, 181],
  [179, 187],
  [179, 189],
  [179, 193],
  [179, 199],
  [181, 183],
  [181, 185],
  [181, 187],
  [181, 189],
  [181, 195]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [181, 197],
  [183, 185],
  [183, 187],
  [183, 189],
  [183, 193],
  [183, 199],
  [185, 187],
  [185, 189],
  [185, 199],
  [187, 193],
  [187, 195],
  [187, 197],
  [187, 199],
  [189, 193],
  [189, 195],
  [189, 197],
  [189, 199],
  [193, 195],
  [193, 197],
  [195, 199]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [197, 199],
  [241, 243],
  [241, 247],
  [241, 251],
  [241, 257],
  [241, 261],
  [241, 265],
  [241, 267],
  [241, 269],
  [241, 275],
  [241, 279],
  [243, 245],
  [243, 247],
  [243, 249],
  [243, 259],
  [243, 261],
  [243, 263],
  [243, 265],
  [243, 275],
  [243, 277]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [243, 279],
  [245, 247],
  [245, 251],
  [245, 257],
  [245, 261],
  [245, 265],
  [245, 267],
  [245, 269],
  [245, 279],
  [247, 249],
  [247, 257],
  [247, 259],
  [247, 261],
  [247, 263],
  [247, 265],
  [247, 275],
  [247, 277],
  [247, 279],
  [249, 251],
  [249, 257]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [249, 261],
  [249, 265],
  [249, 267],
  [249, 269],
  [249, 279],
  [251, 257],
  [251, 259],
  [251, 261],
  [251, 263],
  [251, 265],
  [251, 275],
  [251, 277],
  [251, 279],
  [257, 259],
  [257, 263],
  [257, 265],
  [257, 267],
  [257, 269],
  [257, 275],
  [257, 277]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [257, 279],
  [259, 261],
  [259, 265],
  [259, 267],
  [259, 269],
  [259, 279],
  [261, 263],
  [261, 265],
  [261, 267],
  [261, 269],
  [261, 275],
  [261, 277],
  [263, 265],
  [263, 267],
  [263, 269],
  [263, 275],
  [263, 279],
  [265, 267],
  [265, 269],
  [265, 275]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [265, 277],
  [265, 279],
  [267, 275],
  [267, 277],
  [267, 279],
  [269, 275],
  [269, 277],
  [269, 279],
  [275, 279],
  [277, 279],
  [321, 323],
  [321, 327],
  [321, 331],
  [321, 335],
  [321, 347],
  [321, 349],
  [321, 355],
  [321, 359],
  [323, 325],
  [323, 331]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [323, 335],
  [323, 343],
  [323, 345],
  [323, 349],
  [323, 355],
  [323, 357],
  [323, 359],
  [325, 327],
  [325, 331],
  [325, 335],
  [325, 347],
  [325, 349],
  [325, 355],
  [325, 359],
  [327, 343],
  [327, 345],
  [327, 357],
  [327, 359],
  [329, 355],
  [331, 343]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [331, 345],
  [331, 357],
  [331, 359],
  [333, 355],
  [335, 343],
  [335, 345],
  [335, 357],
  [335, 359],
  [343, 347],
  [343, 349],
  [343, 355],
  [343, 359],
  [345, 347],
  [345, 349],
  [345, 355],
  [345, 359],
  [347, 357],
  [347, 359],
  [349, 357],
  [349, 359]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [351, 355],
  [353, 355],
  [355, 357],
  [355, 359],
  [357, 359],
  [403, 405],
  [403, 409],
  [403, 413],
  [403, 417],
  [403, 423],
  [403, 431],
  [403, 433],
  [405, 407],
  [405, 411],
  [405, 415],
  [405, 419],
  [405, 425],
  [405, 427],
  [405, 429],
  [405, 435]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [405, 437],
  [407, 409],
  [407, 413],
  [407, 417],
  [407, 423],
  [407, 431],
  [407, 433],
  [409, 411],
  [409, 415],
  [409, 419],
  [409, 425],
  [409, 427],
  [409, 429],
  [409, 435],
  [409, 437],
  [411, 413],
  [411, 417],
  [411, 423],
  [411, 431],
  [411, 433]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [413, 415],
  [413, 419],
  [413, 425],
  [413, 427],
  [413, 429],
  [413, 435],
  [413, 437],
  [415, 417],
  [415, 423],
  [415, 431],
  [415, 433],
  [417, 419],
  [417, 425],
  [417, 427],
  [417, 429],
  [417, 435],
  [417, 437],
  [419, 423],
  [419, 431],
  [419, 433]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [423, 425],
  [423, 427],
  [423, 429],
  [423, 435],
  [423, 437],
  [425, 431],
  [425, 433],
  [425, 437],
  [427, 431],
  [427, 433],
  [429, 431],
  [429, 433],
  [431, 435],
  [431, 437],
  [433, 435],
  [433, 437],
  [487, 489],
  [487, 493],
  [487, 497],
  [487, 501]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [487, 503],
  [487, 511],
  [487, 513],
  [487, 519],
  [489, 493],
  [489, 495],
  [489, 497],
  [489, 501],
  [489, 503],
  [489, 507],
  [489, 511],
  [489, 513],
  [489, 519],
  [491, 493],
  [491, 497],
  [491, 501],
  [491, 503],
  [491, 511],
  [491, 513],
  [491, 519]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [493, 495],
  [493, 497],
  [493, 501],
  [493, 503],
  [493, 507],
  [493, 509],
  [493, 511],
  [493, 513],
  [493, 519],
  [495, 497],
  [495, 501],
  [495, 503],
  [495, 511],
  [495, 513],
  [495, 519],
  [497, 501],
  [497, 503],
  [497, 507],
  [497, 509],
  [497, 511]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [497, 513],
  [497, 519],
  [499, 519],
  [501, 507],
  [501, 509],
  [501, 511],
  [501, 513],
  [501, 519],
  [503, 507],
  [503, 509],
  [503, 511],
  [503, 513],
  [507, 511],
  [507, 513],
  [507, 519],
  [509, 511],
  [509, 513],
  [509, 519],
  [511, 513],
  [511, 519]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [513, 519],
  [515, 519],
  [517, 519],
  [601, 603],
  [601, 607],
  [601, 617],
  [601, 621],
  [601, 627],
  [601, 629],
  [601, 633],
  [601, 639],
  [603, 605],
  [603, 615],
  [603, 619],
  [603, 623],
  [603, 625],
  [603, 635],
  [603, 637],
  [605, 607],
  [605, 617]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [605, 621],
  [605, 627],
  [605, 629],
  [605, 633],
  [605, 639],
  [607, 615],
  [607, 619],
  [607, 623],
  [607, 625],
  [607, 635],
  [607, 637],
  [615, 617],
  [615, 621],
  [615, 627],
  [615, 629],
  [615, 633],
  [615, 639],
  [617, 619],
  [617, 623],
  [617, 625]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [617, 635],
  [617, 637],
  [619, 621],
  [619, 627],
  [619, 629],
  [619, 633],
  [619, 639],
  [621, 623],
  [621, 625],
  [621, 635],
  [621, 637],
  [623, 627],
  [623, 629],
  [623, 633],
  [623, 639],
  [625, 627],
  [625, 629],
  [625, 633],
  [625, 639],
  [627, 635]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [627, 637],
  [629, 635],
  [629, 637],
  [633, 635],
  [633, 637],
  [635, 639],
  [637, 639],
  [641, 643],
  [641, 647],
  [641, 651],
  [641, 661],
  [641, 667],
  [641, 669],
  [641, 679],
  [643, 645],
  [643, 659],
  [643, 661],
  [643, 663],
  [643, 665],
  [643, 675]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [643, 677],
  [645, 647],
  [645, 651],
  [645, 661],
  [645, 667],
  [645, 669],
  [645, 679],
  [647, 659],
  [647, 661],
  [647, 663],
  [647, 665],
  [647, 675],
  [647, 677],
  [651, 659],
  [651, 661],
  [651, 663],
  [651, 665],
  [651, 667],
  [651, 675],
  [651, 677]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [659, 661],
  [659, 667],
  [659, 669],
  [659, 679],
  [661, 663],
  [661, 665],
  [661, 667],
  [661, 669],
  [661, 675],
  [661, 677],
  [661, 679],
  [663, 667],
  [663, 669],
  [663, 679],
  [665, 667],
  [665, 669],
  [665, 679],
  [667, 669],
  [667, 675],
  [667, 677]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [667, 679],
  [669, 675],
  [669, 677],
  [675, 679],
  [677, 679],
  [82, 92, 96, 100, 106, 108, 110, 112, 118],
  [162, 166, 172, 174, 176, 178, 180, 184, 186, 188, 192, 194, 196, 198],
  [242, 246, 250, 256, 258, 260, 266, 268, 274, 276, 278],
  [322, 326, 330, 334, 346, 348, 354, 356, 358],
  [488, 492, 496, 500, 502, 510, 512, 518],
  [642, 646, 650, 660, 666, 668, 678],
  [602, 606, 614, 616, 620, 626, 628, 632, 638],
  [80, 90, 94, 98, 104, 106, 108, 114, 116, 492, 496, 500, 502, 510, 512, 518],
  [62, 80, 82, 90, 92, 94, 96, 98, 100, 104, 108, 110, 112, 114, 116, 118],
  [40, 46, 48, 50, 52, 54, 56, 58, 64, 68, 70, 72, 74, 76],
  [82, 96, 100, 106, 112, 118, 160, 164, 172, 174, 178, 182, 184, 188, 194, 196],
  [486, 488, 492, 506, 510, 512, 640, 650, 658, 660, 662, 664, 668, 674, 676, 678],
  [240, 250, 256, 258, 260, 262, 264, 268, 274, 276, 278, 486, 488, 492, 506, 510],
  [320, 330, 334, 342, 344, 348, 354, 356, 358, 486, 488, 492, 496, 506, 510, 512],
  [322, 326, 330, 334, 346, 348, 354, 356, 404, 408, 412, 416, 422, 424, 430, 432]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [402, 406, 410, 414, 418, 424, 426, 428, 434, 436],
  [320, 342, 344, 354, 356, 486, 488, 490, 492, 494, 496, 506, 508, 510, 512, 518],
  [320, 342, 344, 354, 356, 358, 486, 488, 490, 492, 494, 496, 506, 508, 510, 512],
  [82, 92, 96, 100, 104, 106, 108, 112, 118, 160, 164, 174, 178, 182, 194, 196],
  [162, 166, 172, 174, 176, 180, 186, 188, 192, 198],
  [162, 166, 172, 176, 180, 186, 188, 198, 240, 244, 248, 258, 262, 264, 274, 276],
  [162, 166, 172, 180, 184, 186, 188, 198, 240, 244, 248, 256, 258, 262, 274, 276],
  [160, 166, 172, 174, 178, 184, 188, 194, 196, 488, 496, 500, 502, 506, 512, 518],
  [322, 326, 330, 334, 346, 348, 354, 358],
  [486, 488, 492, 496, 500, 506, 508, 510, 512, 518],
  [106, 108, 160, 162, 164, 172, 174, 176, 178, 180, 182, 184, 192, 194, 196, 198],
  [242, 246, 250, 256, 266, 268, 274, 320, 324, 328, 332, 342, 344, 350, 356, 358],
  [166, 172, 186, 188, 240, 242, 244, 248, 256, 258, 260, 262, 264, 274, 276, 278],
  [82, 92, 96, 100, 104, 106, 110, 112, 118],
  [486, 488, 490, 492, 506, 508, 510, 512, 518, 640, 658, 660, 662, 664, 674, 676],
  [240, 256, 258, 260, 262, 264, 274, 276, 278, 486, 488, 490, 492, 506, 508, 510],
  [488, 492, 500, 502, 510, 512, 518, 640, 646, 650, 658, 664, 666, 668, 674, 676],
  [320, 324, 328, 332, 342, 350, 352, 356, 642, 646, 650, 664, 666, 668, 674, 678],
  [240, 246, 250, 258, 264, 266, 268, 274, 276, 488, 492, 496, 500, 502, 510, 518],
  [242, 246, 250, 256, 260, 264, 266, 268, 278]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [242, 246, 250, 256, 258, 260, 264, 266, 268, 274, 276, 404, 408, 412, 422, 430],
  [322, 326, 330, 334, 344, 346, 348, 354, 404, 408, 412, 416, 422, 430, 432, 436],
  [80, 90, 94, 98, 104, 108, 110, 114, 116, 492, 496, 500, 502, 506, 512, 518],
  [82, 96, 100, 104, 106, 108, 110, 112, 118, 600, 604, 614, 618, 622, 634, 636],
  [90, 92, 94, 96, 106, 108, 110, 112, 114, 320, 322, 324, 342, 344, 356, 358],
  [82, 90, 92, 94, 96, 104, 106, 108, 110, 112, 114, 320, 324, 342, 356, 358],
  [486, 488, 496, 500, 506, 508, 510, 512, 518, 600, 614, 618, 622, 624, 634, 636],
  [82, 92, 96, 100, 106, 108, 110, 118, 240, 244, 250, 258, 262, 264, 274, 276],
  [422, 424, 486, 488, 490, 492, 494, 496, 498, 500, 506, 508, 510, 512, 514, 516],
  [602, 606, 616, 620, 626, 628, 632, 638],
  [82, 90, 92, 100, 104, 106, 108, 110, 112, 118, 640, 644, 658, 662, 674, 676],
  [109],
  [99, 82, 104, 106, 110, 112, 118],
  [93, 98, 104, 110, 492, 496, 500, 502, 506, 512, 518],
  [81, 92, 106, 104, 82, 110, 112, 118],
  [97, 98, 104, 80, 110, 492, 496, 500, 502, 506, 512, 518],
  [82, 110, 104, 492, 496, 500, 502, 506, 512, 518, 106, 112, 118],
  [110, 104, 492, 496, 500, 502, 506, 512, 518, 106, 112, 118],
  [104, 106, 492, 496, 500, 502, 510, 512, 518, 112, 118],
  [106, 502, 118, 492, 496, 500, 112, 510, 512, 518]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [63],
  [107],
  [641],
  [643, 492, 506, 508, 510, 512, 518, 486, 488, 490],
  [663],
  [501, 658, 512, 510, 506, 492, 660, 650, 664, 668, 674, 676, 678],
  [677],
  [659],
  [647, 510, 512, 518, 486, 488, 490, 506, 508, 492],
  [675],
  [488, 510, 492, 512, 664, 660, 506, 650, 668, 678],
  [119, 500, 496, 492, 502, 506, 512, 518],
  [510, 506, 492, 512, 664, 660, 650, 668, 678],
  [113, 500, 496, 492, 502, 506, 512, 518],
  [194, 196, 178, 174, 104, 96, 82, 112, 118, 92, 100, 160, 164],
  [195],
  [161],
  [323, 488, 486, 492, 496, 506, 510, 512],
  [357],
  [334, 348, 330, 354, 358, 488, 342, 320, 486, 492, 496, 506, 510, 512]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [495],
  [500, 518, 492, 486, 506, 510, 488, 512, 496],
  [518, 344, 486, 354, 342, 492, 320, 496, 506, 510, 512, 488],
  [344, 320, 358, 486, 354, 342, 492, 488, 496, 506, 510, 512],
  [320, 342, 358, 488, 354, 486, 492, 496, 506, 510, 512],
  [321],
  [486, 506, 358, 488, 492, 496, 354, 510, 512],
  [487],
  [507],
  [354, 518, 488, 492, 496, 510, 512],
  [664, 350, 352, 324, 328, 332, 342, 512, 488, 518, 490, 510, 508, 492],
  [518, 488, 512, 510, 492, 496],
  [665],
  [424, 490, 488, 492, 496, 498, 500, 508, 510, 512, 514, 516],
  [354, 408, 422, 412, 416, 404, 430, 432, 436, 492, 496, 488, 510, 512],
  [275, 242, 246, 250, 264, 266, 268],
  [263, 358, 350, 344, 342, 324, 328, 332],
  [269, 256, 274, 262, 488, 490, 492, 508, 510],
  [267, 240, 274, 276, 264, 262, 258, 488, 256, 490, 492, 508, 510],
  [240, 258, 274, 276, 264, 488, 256, 490, 492, 508, 510, 250, 242, 324, 328, 332, 342, 344, 350, 358]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [241, 358, 350, 344, 342, 332, 324, 328],
  [250, 242, 488, 256, 490, 492, 508, 510, 274, 324, 328, 332, 342, 344, 350, 358, 266],
  [251, 256, 274, 262, 240, 488, 490, 492, 508, 510],
  [256, 266, 274, 490, 492, 508, 510, 324, 328, 332, 342, 344, 350, 358, 488],
  [197],
  [513, 276, 258, 250, 240, 268, 266, 264, 246, 274],
  [667, 492, 510, 512],
  [489],
  [181, 92, 118, 104, 112, 96, 100, 82],
  [165],
  [83, 496, 512, 510, 492],
  [179],
  [177, 118, 82, 100, 112, 96],
  [491],
  [509],
  [512, 492, 510, 518],
  [189],
  [187],
  [496, 512, 518, 174, 172, 184, 166, 500],
  [512, 500, 174, 172, 184, 166, 518]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [167],
  [511, 184, 172, 174],
  [261, 274, 496, 510, 250, 268, 266, 264, 246, 492, 500, 502, 518],
  [259, 260, 266, 246, 264, 250, 268, 242],
  [257, 258, 250, 513, 268, 266, 264, 246, 274],
  [242, 246, 250, 268, 266, 264, 513, 510, 500, 518],
  [246, 268, 250, 513, 266, 264, 510, 500, 518],
  [247, 172],
  [185, 244, 172, 240, 248, 258, 262, 264, 274, 276],
  [175, 244, 172, 240, 248, 258, 262, 264, 274, 276],
  [518, 184, 172, 512, 174],
  [260, 268, 242, 250, 264, 266, 276, 274, 258, 256, 172, 240],
  [268, 266, 242, 250, 274, 256, 172, 240, 258, 264, 276],
  [269, 242, 240, 258, 256, 172, 264, 274, 276],
  [257, 513],
  [267, 492, 510],
  [247, 276, 274, 264, 258, 240, 256, 492, 510],
  [277, 513, 510, 518],
  [269, 492, 510],
  [251, 492, 510]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [246, 274, 510, 513, 518],
  [274, 513, 510, 518],
  [513],
  [275],
  [172, 244, 500, 518, 240, 248, 258, 262, 264, 276],
  [83, 324, 358, 344, 322, 342],
  [110, 82, 518, 502, 500, 492, 496],
  [249, 324, 358, 328, 332, 342, 344, 350],
  [257, 172, 518, 500],
  [245, 350, 358, 324, 328, 332, 342, 344],
  [243, 175],
  [259],
  [241, 256, 264, 268, 250, 246, 266, 242],
  [111, 174],
  [325],
  [343],
  [276, 244, 184, 162, 198, 180, 240, 172, 256, 264, 250, 242],
  [279, 184, 162, 198, 180, 172],
  [240, 264, 256, 172, 276, 250, 268, 242, 184, 162, 198, 180],
  [265, 172, 184, 162, 198, 180]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [240, 276, 184, 162, 198, 180, 172, 256, 242],
  [241],
  [355, 246, 242, 256, 250, 268, 266],
  [115],
  [95],
  [91],
  [511, 119],
  [417],
  [431],
  [423],
  [92, 112, 110, 644, 344, 358, 322],
  [627, 614, 82, 112, 118, 110, 96, 100, 604, 618, 622, 634, 104],
  [615],
  [619],
  [405],
  [645],
  [113, 276, 262, 264, 244, 250],
  [409],
  [433],
  [413]
]

def rowsAtPart39 : Array (List ℕ) := #[
  [607, 96, 104, 110, 112, 82, 118, 100],
  [635],
  [629, 104, 110, 112, 82, 118, 100, 96],
  [622, 604, 96, 100, 104, 110, 112, 82, 118, 636],
  [623],
  [359],
  [605],
  [96, 118, 112, 110, 82, 636, 104],
  [118, 82, 112, 110, 104, 636],
  [82, 110, 104, 112, 636],
  [322, 83],
  [511, 110, 104, 112],
  [518, 510, 624, 600, 636],
  [110, 112, 624, 600, 636, 104],
  [519, 176, 162, 172, 180, 198, 264, 242],
  [112, 624, 600, 636, 104],
  [518, 113, 624, 600, 636],
  [175, 262, 276, 248, 244, 264],
  [637],
  [519]
]

def rowsAtPart40 : Array (List ℕ) := #[
  [625],
  [601],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 400 then (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 140 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []) else (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])))) else (if i < 300 then (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []))) else (if i < 340 then (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD []) else (if i < 360 then rowsAtPart17[i-340]?.getD [] else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD []))))) else (if i < 600 then (if i < 500 then (if i < 440 then (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD []) else (if i < 460 then rowsAtPart22[i-440]?.getD [] else (if i < 480 then rowsAtPart23[i-460]?.getD [] else rowsAtPart24[i-480]?.getD []))) else (if i < 540 then (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD []) else (if i < 560 then rowsAtPart27[i-540]?.getD [] else (if i < 580 then rowsAtPart28[i-560]?.getD [] else rowsAtPart29[i-580]?.getD [])))) else (if i < 700 then (if i < 640 then (if i < 620 then rowsAtPart30[i-600]?.getD [] else rowsAtPart31[i-620]?.getD []) else (if i < 660 then rowsAtPart32[i-640]?.getD [] else (if i < 680 then rowsAtPart33[i-660]?.getD [] else rowsAtPart34[i-680]?.getD []))) else (if i < 760 then (if i < 720 then rowsAtPart35[i-700]?.getD [] else (if i < 740 then rowsAtPart36[i-720]?.getD [] else rowsAtPart37[i-740]?.getD [])) else (if i < 780 then rowsAtPart38[i-760]?.getD [] else (if i < 800 then rowsAtPart39[i-780]?.getD [] else rowsAtPart40[i-800]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 0, 11),
  (1, 1, 3, 11),
  (1, 1, 4, 11),
  (1, 1, 5, 11),
  (1, 1, 6, 11),
  (1, 1, 7, 11),
  (1, 1, 8, 11),
  (1, 1, 9, 11),
  (1, 1, 11, 12),
  (1, 1, 11, 14),
  (1, 1, 11, 15),
  (1, 1, 11, 16),
  (1, 1, 11, 17),
  (1, 1, 11, 18),
  (1, 2, 0, 1),
  (1, 2, 0, 6),
  (1, 2, 0, 8),
  (1, 2, 0, 10),
  (1, 2, 0, 13),
  (1, 2, 0, 15)
]

def keysAtPart1 : Array (Key) := #[
  (1, 2, 0, 16),
  (1, 2, 0, 19),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 12),
  (1, 2, 1, 13),
  (1, 2, 1, 14),
  (1, 2, 1, 15),
  (1, 2, 1, 16),
  (1, 2, 1, 17),
  (1, 2, 1, 18),
  (1, 2, 5, 6),
  (1, 2, 5, 8),
  (1, 2, 5, 10),
  (1, 2, 5, 13),
  (1, 2, 5, 15),
  (1, 2, 5, 16)
]

def keysAtPart2 : Array (Key) := #[
  (1, 2, 5, 19),
  (1, 2, 6, 7),
  (1, 2, 6, 8),
  (1, 2, 6, 9),
  (1, 2, 6, 10),
  (1, 2, 6, 12),
  (1, 2, 6, 13),
  (1, 2, 6, 14),
  (1, 2, 6, 15),
  (1, 2, 6, 16),
  (1, 2, 6, 17),
  (1, 2, 6, 18),
  (1, 2, 6, 19),
  (1, 2, 7, 8),
  (1, 2, 7, 10),
  (1, 2, 7, 13),
  (1, 2, 7, 15),
  (1, 2, 7, 16),
  (1, 2, 7, 19),
  (1, 2, 8, 9)
]

def keysAtPart3 : Array (Key) := #[
  (1, 2, 8, 10),
  (1, 2, 8, 12),
  (1, 2, 8, 13),
  (1, 2, 8, 14),
  (1, 2, 8, 15),
  (1, 2, 8, 16),
  (1, 2, 8, 17),
  (1, 2, 8, 18),
  (1, 2, 8, 19),
  (1, 2, 9, 10),
  (1, 2, 9, 13),
  (1, 2, 9, 15),
  (1, 2, 9, 16),
  (1, 2, 9, 19),
  (1, 2, 10, 12),
  (1, 2, 10, 13),
  (1, 2, 10, 14),
  (1, 2, 10, 15),
  (1, 2, 10, 16),
  (1, 2, 10, 17)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 10, 18),
  (1, 2, 12, 13),
  (1, 2, 12, 14),
  (1, 2, 12, 15),
  (1, 2, 12, 16),
  (1, 2, 12, 19),
  (1, 2, 13, 14),
  (1, 2, 13, 15),
  (1, 2, 13, 16),
  (1, 2, 13, 17),
  (1, 2, 13, 18),
  (1, 2, 13, 19),
  (1, 2, 14, 15),
  (1, 2, 14, 16),
  (1, 2, 14, 19),
  (1, 2, 15, 16),
  (1, 2, 15, 17),
  (1, 2, 15, 18),
  (1, 2, 15, 19),
  (1, 2, 16, 17)
]

def keysAtPart5 : Array (Key) := #[
  (1, 2, 16, 18),
  (1, 2, 16, 19),
  (1, 2, 17, 19),
  (1, 2, 18, 19),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 6),
  (1, 4, 0, 7),
  (1, 4, 0, 8),
  (1, 4, 0, 10),
  (1, 4, 0, 13),
  (1, 4, 0, 14),
  (1, 4, 0, 16),
  (1, 4, 0, 19),
  (1, 4, 1, 2),
  (1, 4, 1, 3),
  (1, 4, 1, 7),
  (1, 4, 1, 9),
  (1, 4, 1, 11),
  (1, 4, 1, 12)
]

def keysAtPart6 : Array (Key) := #[
  (1, 4, 1, 13),
  (1, 4, 1, 14),
  (1, 4, 1, 17),
  (1, 4, 1, 18),
  (1, 4, 2, 3),
  (1, 4, 2, 6),
  (1, 4, 2, 7),
  (1, 4, 2, 8),
  (1, 4, 2, 9),
  (1, 4, 2, 10),
  (1, 4, 2, 12),
  (1, 4, 2, 13),
  (1, 4, 2, 14),
  (1, 4, 2, 16),
  (1, 4, 2, 19),
  (1, 4, 3, 6),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 9),
  (1, 4, 3, 10)
]

def keysAtPart7 : Array (Key) := #[
  (1, 4, 3, 11),
  (1, 4, 3, 12),
  (1, 4, 3, 16),
  (1, 4, 3, 17),
  (1, 4, 3, 18),
  (1, 4, 3, 19),
  (1, 4, 6, 7),
  (1, 4, 6, 8),
  (1, 4, 6, 9),
  (1, 4, 6, 11),
  (1, 4, 6, 13),
  (1, 4, 6, 14),
  (1, 4, 6, 17),
  (1, 4, 6, 18),
  (1, 4, 7, 8),
  (1, 4, 7, 9),
  (1, 4, 7, 10),
  (1, 4, 7, 12),
  (1, 4, 7, 13),
  (1, 4, 7, 14)
]

def keysAtPart8 : Array (Key) := #[
  (1, 4, 7, 17),
  (1, 4, 7, 18),
  (1, 4, 7, 19),
  (1, 4, 8, 9),
  (1, 4, 8, 11),
  (1, 4, 8, 12),
  (1, 4, 8, 13),
  (1, 4, 8, 14),
  (1, 4, 8, 17),
  (1, 4, 8, 18),
  (1, 4, 9, 10),
  (1, 4, 9, 13),
  (1, 4, 9, 14),
  (1, 4, 9, 16),
  (1, 4, 9, 19),
  (1, 4, 10, 11),
  (1, 4, 10, 12),
  (1, 4, 10, 13),
  (1, 4, 10, 14),
  (1, 4, 10, 17)
]

def keysAtPart9 : Array (Key) := #[
  (1, 4, 10, 18),
  (1, 4, 11, 12),
  (1, 4, 11, 13),
  (1, 4, 11, 14),
  (1, 4, 11, 16),
  (1, 4, 11, 19),
  (1, 4, 12, 13),
  (1, 4, 12, 14),
  (1, 4, 12, 19),
  (1, 4, 13, 16),
  (1, 4, 13, 17),
  (1, 4, 13, 18),
  (1, 4, 13, 19),
  (1, 4, 14, 16),
  (1, 4, 14, 17),
  (1, 4, 14, 18),
  (1, 4, 14, 19),
  (1, 4, 16, 17),
  (1, 4, 16, 18),
  (1, 4, 17, 19)
]

def keysAtPart10 : Array (Key) := #[
  (1, 4, 18, 19),
  (1, 6, 0, 1),
  (1, 6, 0, 3),
  (1, 6, 0, 5),
  (1, 6, 0, 8),
  (1, 6, 0, 10),
  (1, 6, 0, 12),
  (1, 6, 0, 13),
  (1, 6, 0, 14),
  (1, 6, 0, 17),
  (1, 6, 0, 19),
  (1, 6, 1, 2),
  (1, 6, 1, 3),
  (1, 6, 1, 4),
  (1, 6, 1, 9),
  (1, 6, 1, 10),
  (1, 6, 1, 11),
  (1, 6, 1, 12),
  (1, 6, 1, 17),
  (1, 6, 1, 18)
]

def keysAtPart11 : Array (Key) := #[
  (1, 6, 1, 19),
  (1, 6, 2, 3),
  (1, 6, 2, 5),
  (1, 6, 2, 8),
  (1, 6, 2, 10),
  (1, 6, 2, 12),
  (1, 6, 2, 13),
  (1, 6, 2, 14),
  (1, 6, 2, 19),
  (1, 6, 3, 4),
  (1, 6, 3, 8),
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 3, 11),
  (1, 6, 3, 12),
  (1, 6, 3, 17),
  (1, 6, 3, 18),
  (1, 6, 3, 19),
  (1, 6, 4, 5),
  (1, 6, 4, 8)
]

def keysAtPart12 : Array (Key) := #[
  (1, 6, 4, 10),
  (1, 6, 4, 12),
  (1, 6, 4, 13),
  (1, 6, 4, 14),
  (1, 6, 4, 19),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 17),
  (1, 6, 5, 18),
  (1, 6, 5, 19),
  (1, 6, 8, 9),
  (1, 6, 8, 11),
  (1, 6, 8, 12),
  (1, 6, 8, 13),
  (1, 6, 8, 14),
  (1, 6, 8, 17),
  (1, 6, 8, 18)
]

def keysAtPart13 : Array (Key) := #[
  (1, 6, 8, 19),
  (1, 6, 9, 10),
  (1, 6, 9, 12),
  (1, 6, 9, 13),
  (1, 6, 9, 14),
  (1, 6, 9, 19),
  (1, 6, 10, 11),
  (1, 6, 10, 12),
  (1, 6, 10, 13),
  (1, 6, 10, 14),
  (1, 6, 10, 17),
  (1, 6, 10, 18),
  (1, 6, 11, 12),
  (1, 6, 11, 13),
  (1, 6, 11, 14),
  (1, 6, 11, 17),
  (1, 6, 11, 19),
  (1, 6, 12, 13),
  (1, 6, 12, 14),
  (1, 6, 12, 17)
]

def keysAtPart14 : Array (Key) := #[
  (1, 6, 12, 18),
  (1, 6, 12, 19),
  (1, 6, 13, 17),
  (1, 6, 13, 18),
  (1, 6, 13, 19),
  (1, 6, 14, 17),
  (1, 6, 14, 18),
  (1, 6, 14, 19),
  (1, 6, 17, 19),
  (1, 6, 18, 19),
  (1, 8, 0, 1),
  (1, 8, 0, 3),
  (1, 8, 0, 5),
  (1, 8, 0, 7),
  (1, 8, 0, 13),
  (1, 8, 0, 14),
  (1, 8, 0, 17),
  (1, 8, 0, 19),
  (1, 8, 1, 2),
  (1, 8, 1, 5)
]

def keysAtPart15 : Array (Key) := #[
  (1, 8, 1, 7),
  (1, 8, 1, 11),
  (1, 8, 1, 12),
  (1, 8, 1, 14),
  (1, 8, 1, 17),
  (1, 8, 1, 18),
  (1, 8, 1, 19),
  (1, 8, 2, 3),
  (1, 8, 2, 5),
  (1, 8, 2, 7),
  (1, 8, 2, 13),
  (1, 8, 2, 14),
  (1, 8, 2, 17),
  (1, 8, 2, 19),
  (1, 8, 3, 11),
  (1, 8, 3, 12),
  (1, 8, 3, 18),
  (1, 8, 3, 19),
  (1, 8, 4, 17),
  (1, 8, 5, 11)
]

def keysAtPart16 : Array (Key) := #[
  (1, 8, 5, 12),
  (1, 8, 5, 18),
  (1, 8, 5, 19),
  (1, 8, 6, 17),
  (1, 8, 7, 11),
  (1, 8, 7, 12),
  (1, 8, 7, 18),
  (1, 8, 7, 19),
  (1, 8, 11, 13),
  (1, 8, 11, 14),
  (1, 8, 11, 17),
  (1, 8, 11, 19),
  (1, 8, 12, 13),
  (1, 8, 12, 14),
  (1, 8, 12, 17),
  (1, 8, 12, 19),
  (1, 8, 13, 18),
  (1, 8, 13, 19),
  (1, 8, 14, 18),
  (1, 8, 14, 19)
]

def keysAtPart17 : Array (Key) := #[
  (1, 8, 15, 17),
  (1, 8, 16, 17),
  (1, 8, 17, 18),
  (1, 8, 17, 19),
  (1, 8, 18, 19),
  (1, 10, 1, 2),
  (1, 10, 1, 4),
  (1, 10, 1, 6),
  (1, 10, 1, 8),
  (1, 10, 1, 11),
  (1, 10, 1, 15),
  (1, 10, 1, 16),
  (1, 10, 2, 3),
  (1, 10, 2, 5),
  (1, 10, 2, 7),
  (1, 10, 2, 9),
  (1, 10, 2, 12),
  (1, 10, 2, 13),
  (1, 10, 2, 14),
  (1, 10, 2, 17)
]

def keysAtPart18 : Array (Key) := #[
  (1, 10, 2, 18),
  (1, 10, 3, 4),
  (1, 10, 3, 6),
  (1, 10, 3, 8),
  (1, 10, 3, 11),
  (1, 10, 3, 15),
  (1, 10, 3, 16),
  (1, 10, 4, 5),
  (1, 10, 4, 7),
  (1, 10, 4, 9),
  (1, 10, 4, 12),
  (1, 10, 4, 13),
  (1, 10, 4, 14),
  (1, 10, 4, 17),
  (1, 10, 4, 18),
  (1, 10, 5, 6),
  (1, 10, 5, 8),
  (1, 10, 5, 11),
  (1, 10, 5, 15),
  (1, 10, 5, 16)
]

def keysAtPart19 : Array (Key) := #[
  (1, 10, 6, 7),
  (1, 10, 6, 9),
  (1, 10, 6, 12),
  (1, 10, 6, 13),
  (1, 10, 6, 14),
  (1, 10, 6, 17),
  (1, 10, 6, 18),
  (1, 10, 7, 8),
  (1, 10, 7, 11),
  (1, 10, 7, 15),
  (1, 10, 7, 16),
  (1, 10, 8, 9),
  (1, 10, 8, 12),
  (1, 10, 8, 13),
  (1, 10, 8, 14),
  (1, 10, 8, 17),
  (1, 10, 8, 18),
  (1, 10, 9, 11),
  (1, 10, 9, 15),
  (1, 10, 9, 16)
]

def keysAtPart20 : Array (Key) := #[
  (1, 10, 11, 12),
  (1, 10, 11, 13),
  (1, 10, 11, 14),
  (1, 10, 11, 17),
  (1, 10, 11, 18),
  (1, 10, 12, 15),
  (1, 10, 12, 16),
  (1, 10, 12, 18),
  (1, 10, 13, 15),
  (1, 10, 13, 16),
  (1, 10, 14, 15),
  (1, 10, 14, 16),
  (1, 10, 15, 17),
  (1, 10, 15, 18),
  (1, 10, 16, 17),
  (1, 10, 16, 18),
  (1, 12, 3, 4),
  (1, 12, 3, 6),
  (1, 12, 3, 8),
  (1, 12, 3, 10)
]

def keysAtPart21 : Array (Key) := #[
  (1, 12, 3, 11),
  (1, 12, 3, 15),
  (1, 12, 3, 16),
  (1, 12, 3, 19),
  (1, 12, 4, 6),
  (1, 12, 4, 7),
  (1, 12, 4, 8),
  (1, 12, 4, 10),
  (1, 12, 4, 11),
  (1, 12, 4, 13),
  (1, 12, 4, 15),
  (1, 12, 4, 16),
  (1, 12, 4, 19),
  (1, 12, 5, 6),
  (1, 12, 5, 8),
  (1, 12, 5, 10),
  (1, 12, 5, 11),
  (1, 12, 5, 15),
  (1, 12, 5, 16),
  (1, 12, 5, 19)
]

def keysAtPart22 : Array (Key) := #[
  (1, 12, 6, 7),
  (1, 12, 6, 8),
  (1, 12, 6, 10),
  (1, 12, 6, 11),
  (1, 12, 6, 13),
  (1, 12, 6, 14),
  (1, 12, 6, 15),
  (1, 12, 6, 16),
  (1, 12, 6, 19),
  (1, 12, 7, 8),
  (1, 12, 7, 10),
  (1, 12, 7, 11),
  (1, 12, 7, 15),
  (1, 12, 7, 16),
  (1, 12, 7, 19),
  (1, 12, 8, 10),
  (1, 12, 8, 11),
  (1, 12, 8, 13),
  (1, 12, 8, 14),
  (1, 12, 8, 15)
]

def keysAtPart23 : Array (Key) := #[
  (1, 12, 8, 16),
  (1, 12, 8, 19),
  (1, 12, 9, 19),
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 10, 15),
  (1, 12, 10, 16),
  (1, 12, 10, 19),
  (1, 12, 11, 13),
  (1, 12, 11, 14),
  (1, 12, 11, 15),
  (1, 12, 11, 16),
  (1, 12, 13, 15),
  (1, 12, 13, 16),
  (1, 12, 13, 19),
  (1, 12, 14, 15),
  (1, 12, 14, 16),
  (1, 12, 14, 19),
  (1, 12, 15, 16),
  (1, 12, 15, 19)
]

def keysAtPart24 : Array (Key) := #[
  (1, 12, 16, 19),
  (1, 12, 17, 19),
  (1, 12, 18, 19),
  (1, 15, 0, 1),
  (1, 15, 0, 3),
  (1, 15, 0, 8),
  (1, 15, 0, 10),
  (1, 15, 0, 13),
  (1, 15, 0, 14),
  (1, 15, 0, 16),
  (1, 15, 0, 19),
  (1, 15, 1, 2),
  (1, 15, 1, 7),
  (1, 15, 1, 9),
  (1, 15, 1, 11),
  (1, 15, 1, 12),
  (1, 15, 1, 17),
  (1, 15, 1, 18),
  (1, 15, 2, 3),
  (1, 15, 2, 8)
]

def keysAtPart25 : Array (Key) := #[
  (1, 15, 2, 10),
  (1, 15, 2, 13),
  (1, 15, 2, 14),
  (1, 15, 2, 16),
  (1, 15, 2, 19),
  (1, 15, 3, 7),
  (1, 15, 3, 9),
  (1, 15, 3, 11),
  (1, 15, 3, 12),
  (1, 15, 3, 17),
  (1, 15, 3, 18),
  (1, 15, 7, 8),
  (1, 15, 7, 10),
  (1, 15, 7, 13),
  (1, 15, 7, 14),
  (1, 15, 7, 16),
  (1, 15, 7, 19),
  (1, 15, 8, 9),
  (1, 15, 8, 11),
  (1, 15, 8, 12)
]

def keysAtPart26 : Array (Key) := #[
  (1, 15, 8, 17),
  (1, 15, 8, 18),
  (1, 15, 9, 10),
  (1, 15, 9, 13),
  (1, 15, 9, 14),
  (1, 15, 9, 16),
  (1, 15, 9, 19),
  (1, 15, 10, 11),
  (1, 15, 10, 12),
  (1, 15, 10, 17),
  (1, 15, 10, 18),
  (1, 15, 11, 13),
  (1, 15, 11, 14),
  (1, 15, 11, 16),
  (1, 15, 11, 19),
  (1, 15, 12, 13),
  (1, 15, 12, 14),
  (1, 15, 12, 16),
  (1, 15, 12, 19),
  (1, 15, 13, 17)
]

def keysAtPart27 : Array (Key) := #[
  (1, 15, 13, 18),
  (1, 15, 14, 17),
  (1, 15, 14, 18),
  (1, 15, 16, 17),
  (1, 15, 16, 18),
  (1, 15, 17, 19),
  (1, 15, 18, 19),
  (1, 16, 0, 1),
  (1, 16, 0, 3),
  (1, 16, 0, 5),
  (1, 16, 0, 10),
  (1, 16, 0, 13),
  (1, 16, 0, 14),
  (1, 16, 0, 19),
  (1, 16, 1, 2),
  (1, 16, 1, 9),
  (1, 16, 1, 10),
  (1, 16, 1, 11),
  (1, 16, 1, 12),
  (1, 16, 1, 17)
]

def keysAtPart28 : Array (Key) := #[
  (1, 16, 1, 18),
  (1, 16, 2, 3),
  (1, 16, 2, 5),
  (1, 16, 2, 10),
  (1, 16, 2, 13),
  (1, 16, 2, 14),
  (1, 16, 2, 19),
  (1, 16, 3, 9),
  (1, 16, 3, 10),
  (1, 16, 3, 11),
  (1, 16, 3, 12),
  (1, 16, 3, 17),
  (1, 16, 3, 18),
  (1, 16, 5, 9),
  (1, 16, 5, 10),
  (1, 16, 5, 11),
  (1, 16, 5, 12),
  (1, 16, 5, 13),
  (1, 16, 5, 17),
  (1, 16, 5, 18)
]

def keysAtPart29 : Array (Key) := #[
  (1, 16, 9, 10),
  (1, 16, 9, 13),
  (1, 16, 9, 14),
  (1, 16, 9, 19),
  (1, 16, 10, 11),
  (1, 16, 10, 12),
  (1, 16, 10, 13),
  (1, 16, 10, 14),
  (1, 16, 10, 17),
  (1, 16, 10, 18),
  (1, 16, 10, 19),
  (1, 16, 11, 13),
  (1, 16, 11, 14),
  (1, 16, 11, 19),
  (1, 16, 12, 13),
  (1, 16, 12, 14),
  (1, 16, 12, 19),
  (1, 16, 13, 14),
  (1, 16, 13, 17),
  (1, 16, 13, 18)
]

def keysAtPart30 : Array (Key) := #[
  (1, 16, 13, 19),
  (1, 16, 14, 17),
  (1, 16, 14, 18),
  (1, 16, 17, 19),
  (1, 16, 18, 19),
  (2, 648538, 0, 0),
  (2, 1046506, 0, 0),
  (2, 1009578, 0, 0),
  (2, 943786, 0, 0),
  (2, 422569, 0, 0),
  (2, 550314, 0, 0),
  (2, 615914, 0, 0),
  (2, 422585, 0, 0),
  (2, 1038331, 0, 0),
  (2, 521213, 0, 0),
  (2, 599322, 0, 0),
  (2, 106590, 0, 0),
  (2, 41054, 0, 0),
  (2, 106846, 0, 0),
  (2, 419498, 0, 0)
]

def keysAtPart31 : Array (Key) := #[
  (2, 946859, 0, 0),
  (2, 647678, 0, 0),
  (2, 123390, 0, 0),
  (2, 619866, 0, 0),
  (2, 648682, 0, 0),
  (2, 583018, 0, 0),
  (2, 586858, 0, 0),
  (2, 447209, 0, 0),
  (2, 681642, 0, 0),
  (2, 648542, 0, 0),
  (2, 24600, 0, 0),
  (2, 221610, 0, 0),
  (2, 57448, 0, 0),
  (2, 636250, 0, 0),
  (2, 647294, 0, 0),
  (2, 57470, 0, 0),
  (2, 422825, 0, 0),
  (2, 684458, 0, 0),
  (2, 488105, 0, 0),
  (2, 619946, 0, 0)
]

def keysAtPart32 : Array (Key) := #[
  (2, 489386, 0, 0),
  (2, 161450, 0, 0),
  (2, 447161, 0, 0),
  (2, 652570, 0, 0),
  (2, 254456, 0, 0),
  (2, 258554, 0, 0),
  (2, 648478, 0, 0),
  (2, 583002, 0, 0),
  (2, 518142, 0, 0),
  (2, 615786, 0, 0),
  (2, 652410, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 320 then (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0)))) else (if i < 240 then (if i < 200 then (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0)) else (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0))) else (if i < 280 then (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0)) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0))))) else (if i < 480 then (if i < 400 then (if i < 360 then (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0)) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0))) else (if i < 440 then (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0)) else (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0)))) else (if i < 560 then (if i < 520 then (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else keysAtPart25[i-500]?.getD (3,0,0,0)) else (if i < 540 then keysAtPart26[i-520]?.getD (3,0,0,0) else keysAtPart27[i-540]?.getD (3,0,0,0))) else (if i < 600 then (if i < 580 then keysAtPart28[i-560]?.getD (3,0,0,0) else keysAtPart29[i-580]?.getD (3,0,0,0)) else (if i < 620 then keysAtPart30[i-600]?.getD (3,0,0,0) else (if i < 640 then keysAtPart31[i-620]?.getD (3,0,0,0) else keysAtPart32[i-640]?.getD (3,0,0,0)))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(29, 83), (47, 93), (63, 97), (76, 101), (82, 105), (86, 107), (92, 111), (93, 113), (94, 119), (633, 0)],
  [(651, 109), (43, 93), (59, 97), (69, 101), (605, 0)],
  [(651, 109), (15, 81), (34, 91), (41, 95), (50, 115), (51, 117), (642, 0)],
  [(651, 109), (16, 97), (17, 101), (605, 0)],
  [(651, 109), (35, 91), (53, 95), (66, 115), (67, 117), (642, 0)],
  [(651, 109), (652, 99), (653, 93), (654, 81), (655, 97), (605, 100), (36, 91), (54, 95), (79, 115), (80, 117), (642, 0)],
  [(651, 109), (656, 82), (14, 81), (22, 91), (24, 95), (26, 99), (32, 115), (33, 117), (642, 0)],
  [(651, 109), (609, 488), (429, 507), (657, 110), (19, 81), (38, 91), (56, 95), (71, 99), (96, 115), (97, 117), (612, 0)],
  [(651, 109), (658, 104), (27, 83), (45, 93), (61, 97), (74, 101), (83, 111), (605, 0)],
  [(0, 41), (1, 47), (2, 49), (3, 51), (4, 53), (5, 55), (6, 57), (7, 59), (8, 65), (9, 69), (10, 71), (11, 73), (12, 75), (13, 77), (614, 0)],
  [(651, 109), (660, 63), (18, 81), (28, 83), (37, 91), (46, 93), (55, 95), (62, 97), (70, 99), (75, 101), (81, 105), (87, 111), (88, 113), (89, 115), (90, 117), (91, 119), (613, 0)],
  [(547, 643), (548, 647), (549, 651), (550, 661), (551, 667), (552, 669), (553, 679), (610, 0)],
  [(662, 641), (555, 659), (556, 661), (557, 663), (558, 665), (559, 675), (560, 677), (634, 0)],
  [(557, 643), (569, 647), (575, 651), (584, 661), (591, 667), (592, 669), (593, 679), (610, 0)],
  [(662, 641), (664, 663), (419, 487), (427, 489), (616, 0)],
  [(560, 643), (572, 647), (579, 651), (589, 661), (599, 667), (602, 669), (604, 679), (610, 0)],
  [(555, 643), (567, 647), (573, 651), (580, 661), (581, 667), (582, 669), (583, 679), (610, 0)],
  [(662, 641), (664, 663), (666, 677), (667, 659), (568, 661), (570, 665), (571, 675), (634, 0)],
  [(559, 643), (571, 647), (578, 651), (588, 661), (598, 667), (601, 669), (603, 679), (610, 0)],
  [(662, 641), (664, 663), (666, 677), (667, 659), (669, 675), (616, 486), (665, 501), (418, 497), (420, 503), (423, 519), (609, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(651, 109), (21, 81), (40, 91), (58, 95), (73, 99), (85, 105), (98, 111), (102, 115), (103, 117), (642, 0)],
  [(651, 109), (661, 107), (666, 677), (667, 659), (669, 675), (670, 488), (665, 501), (426, 497), (428, 503), (432, 519), (671, 119), (659, 112), (20, 81), (39, 91), (57, 95), (72, 99), (84, 105), (99, 115), (100, 117), (612, 0)],
  [(651, 109), (20, 81), (39, 91), (57, 95), (72, 99), (84, 105), (95, 111), (99, 115), (100, 117), (642, 0)],
  [(651, 109), (661, 107), (623, 182), (118, 163), (140, 167), (149, 173), (164, 177), (175, 181), (181, 185), (182, 187), (183, 189), (184, 193), (185, 199), (606, 0)],
  [(122, 163), (143, 167), (152, 173), (160, 175), (168, 177), (179, 181), (190, 187), (194, 189), (197, 193), (199, 199), (624, 0)],
  [(104, 163), (105, 167), (106, 173), (107, 175), (108, 177), (109, 181), (110, 187), (111, 189), (112, 193), (113, 199), (624, 0)],
  [(290, 321), (299, 331), (300, 335), (301, 343), (302, 345), (303, 349), (304, 355), (305, 357), (306, 359), (618, 0)],
  [(305, 323), (316, 327), (321, 331), (326, 335), (336, 347), (338, 349), (342, 355), (344, 359), (628, 0)],
  [(678, 357), (677, 323), (618, 344), (315, 327), (332, 347), (608, 0)],
  [(425, 489), (440, 493), (449, 497), (450, 501), (451, 503), (452, 511), (453, 513), (454, 519), (609, 0)],
  [(609, 502), (629, 508), (469, 0)],
  [(678, 357), (680, 495), (681, 500), (435, 491), (464, 509), (621, 0)],
  [(678, 357), (680, 495), (682, 518), (439, 491), (477, 509), (622, 0)],
  [(683, 344), (320, 331), (325, 335), (333, 349), (679, 0)],
  [(678, 357), (290, 323), (291, 327), (292, 331), (293, 335), (294, 347), (295, 349), (296, 355), (297, 359), (608, 0)],
  [(678, 357), (685, 321), (677, 323), (684, 342), (314, 327), (319, 331), (324, 335), (328, 347), (329, 349), (608, 0)],
  [(416, 489), (417, 493), (418, 497), (419, 501), (420, 503), (421, 511), (422, 513), (423, 519), (609, 0)],
  [(429, 489), (444, 493), (457, 497), (463, 501), (468, 503), (472, 511), (473, 513), (474, 519), (609, 0)],
  [(678, 357), (680, 495), (685, 321), (687, 487), (688, 507), (681, 500), (686, 358), (435, 491), (464, 509), (331, 343), (335, 345), (621, 0)],
  [(662, 641), (664, 663), (666, 677), (667, 659), (669, 675), (678, 357), (685, 321), (687, 487), (688, 507), (634, 660), (663, 643), (668, 647), (574, 651), (586, 667), (587, 669), (590, 679), (637, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(687, 487), (688, 507), (689, 354), (681, 500), (312, 325), (318, 329), (323, 333), (330, 343), (340, 351), (341, 353), (435, 491), (464, 509), (663, 643), (668, 647), (690, 664), (576, 651), (585, 661), (594, 667), (595, 669), (596, 679), (610, 0)],
  [(558, 643), (570, 647), (576, 651), (585, 661), (594, 667), (595, 669), (596, 679), (610, 0)],
  [(680, 495), (687, 487), (688, 507), (648, 422), (349, 403), (364, 407), (377, 411), (388, 415), (397, 419), (401, 427), (402, 429), (403, 435), (404, 437), (620, 0)],
  [(687, 487), (688, 507), (677, 323), (686, 358), (317, 327), (322, 331), (327, 335), (335, 345), (337, 347), (339, 349), (641, 0)],
  [(258, 257), (270, 261), (288, 279), (639, 0)],
  [(678, 357), (685, 321), (216, 243), (233, 247), (248, 251), (254, 257), (273, 267), (274, 269), (275, 275), (631, 0)],
  [(687, 487), (688, 507), (208, 241), (264, 259), (269, 261), (278, 265), (286, 277), (287, 279), (635, 0)],
  [(687, 487), (688, 507), (268, 261), (284, 279), (635, 0)],
  [(678, 357), (685, 321), (687, 487), (688, 507), (696, 263), (697, 269), (698, 267), (631, 246), (232, 261), (237, 279), (617, 0)],
  [(678, 357), (685, 321), (201, 243), (202, 247), (203, 251), (204, 257), (207, 267), (208, 269), (209, 275), (631, 0)],
  [(678, 357), (685, 321), (696, 263), (700, 241), (697, 269), (631, 246), (231, 259), (234, 265), (236, 277), (699, 0)],
  [(687, 487), (688, 507), (246, 259), (247, 261), (249, 265), (251, 277), (252, 279), (635, 0)],
  [(687, 487), (688, 507), (696, 263), (700, 241), (697, 269), (702, 251), (701, 242), (214, 259), (215, 261), (217, 265), (219, 277), (220, 279), (617, 0)],
  [(123, 163), (144, 167), (153, 173), (161, 175), (169, 177), (180, 181), (191, 187), (195, 189), (198, 193), (200, 199), (624, 0)],
  [(431, 489), (447, 493), (460, 497), (466, 501), (471, 503), (478, 511), (480, 519), (638, 0)],
  [(688, 507), (692, 665), (577, 651), (586, 661), (597, 669), (600, 679), (672, 0)],
  [(661, 107), (688, 507), (424, 493), (426, 497), (427, 501), (428, 503), (430, 511), (431, 513), (432, 519), (671, 119), (673, 113), (659, 0)],
  [(675, 195), (676, 161), (704, 197), (129, 165), (156, 175), (170, 179), (674, 0)],
  [(675, 195), (704, 197), (114, 163), (124, 167), (125, 173), (126, 175), (127, 177), (128, 179), (129, 181), (130, 185), (131, 187), (132, 189), (133, 193), (134, 199), (606, 0)],
  [(651, 109), (661, 107), (678, 357), (685, 321), (687, 487), (688, 507), (707, 489), (22, 91), (23, 93), (24, 95), (25, 97), (30, 111), (31, 113), (32, 115), (677, 323), (691, 518), (439, 491), (462, 499), (467, 501), (477, 509), (481, 515), (482, 517), (693, 424), (356, 405), (370, 409), (382, 413), (392, 417), (400, 423), (405, 431), (406, 433), (407, 437), (694, 354), (312, 325), (330, 343), (334, 345), (343, 359), (644, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(117, 163), (138, 167), (148, 173), (155, 175), (163, 177), (170, 181), (171, 187), (172, 189), (173, 193), (174, 199), (624, 0)],
  [(661, 107), (675, 195), (676, 161), (704, 197), (709, 165), (711, 179), (147, 173), (154, 175), (164, 183), (165, 185), (167, 189), (615, 0)],
  [(707, 489), (433, 493), (434, 497), (435, 501), (436, 503), (437, 511), (438, 513), (439, 519), (609, 0)],
  [(707, 489), (445, 493), (458, 497), (464, 501), (469, 503), (475, 511), (476, 513), (477, 519), (609, 0)],
  [(662, 641), (664, 663), (666, 677), (667, 659), (669, 675), (687, 487), (688, 507), (692, 665), (707, 489), (713, 491), (714, 509), (706, 667), (691, 496), (634, 660), (668, 647), (455, 501), (456, 503), (574, 651), (587, 669), (636, 0)],
  [(651, 109), (661, 107), (675, 195), (676, 161), (704, 197), (709, 165), (711, 179), (121, 163), (151, 173), (159, 175), (167, 177), (178, 181), (183, 183), (187, 185), (193, 193), (196, 199), (630, 0)],
  [(651, 109), (661, 107), (675, 195), (676, 161), (704, 197), (709, 165), (711, 179), (120, 163), (150, 173), (158, 175), (166, 177), (177, 181), (182, 183), (186, 185), (189, 193), (192, 199), (630, 0)],
  [(675, 195), (676, 161), (687, 487), (688, 507), (704, 197), (707, 489), (711, 179), (714, 509), (716, 189), (627, 502), (443, 493), (470, 511), (629, 0)],
  [(718, 496), (441, 493), (459, 511), (715, 0)],
  [(651, 109), (661, 107), (675, 195), (676, 161), (704, 197), (709, 165), (711, 179), (115, 163), (135, 173), (136, 175), (137, 177), (139, 181), (140, 183), (141, 185), (142, 193), (145, 199), (630, 0)],
  [(675, 195), (676, 161), (688, 507), (704, 197), (707, 489), (711, 179), (716, 189), (720, 167), (459, 497), (465, 501), (470, 503), (478, 513), (479, 519), (627, 0)],
  [(707, 489), (205, 241), (261, 259), (271, 277), (638, 0)],
  [(253, 257), (265, 279), (639, 0)],
  [(204, 241), (259, 277), (705, 0)],
  [(707, 489), (695, 275), (447, 493), (460, 497), (471, 503), (722, 261), (723, 259), (724, 257), (639, 278), (210, 241), (289, 277), (638, 0)],
  [(707, 489), (447, 493), (460, 497), (471, 503), (725, 242), (201, 241), (214, 259), (218, 275), (219, 277), (638, 0)],
  [(716, 189), (717, 187), (720, 167), (202, 241), (212, 243), (221, 245), (229, 249), (230, 257), (231, 259), (232, 261), (233, 263), (234, 265), (235, 275), (236, 277), (237, 279), (632, 0)],
  [(716, 189), (717, 187), (720, 167), (119, 163), (165, 177), (176, 181), (188, 199), (625, 0)],
  [(716, 189), (717, 187), (720, 167), (116, 163), (154, 177), (156, 181), (162, 199), (625, 0)],
  [(720, 167), (721, 511), (719, 500), (715, 492), (442, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(707, 489), (713, 491), (714, 509), (727, 247), (607, 278), (705, 513), (228, 245), (244, 249), (276, 263), (728, 185), (729, 175), (721, 511), (730, 518), (448, 493), (461, 497), (462, 499), (467, 501), (481, 515), (482, 517), (693, 424), (356, 405), (370, 409), (382, 413), (400, 423), (405, 431), (640, 0)],
  [(678, 357), (685, 321), (707, 489), (713, 491), (714, 509), (727, 247), (731, 260), (705, 513), (224, 245), (240, 249), (266, 263), (728, 185), (729, 175), (721, 511), (730, 518), (448, 493), (461, 497), (462, 499), (467, 501), (481, 515), (482, 517), (693, 424), (356, 405), (370, 409), (382, 413), (392, 417), (400, 423), (405, 431), (406, 433), (407, 437), (694, 354), (312, 325), (318, 329), (323, 333), (330, 343), (334, 345), (340, 351), (343, 359), (631, 0)],
  [(716, 189), (717, 187), (720, 167), (227, 245), (243, 249), (269, 261), (274, 263), (287, 279), (632, 0)],
  [(230, 247), (245, 251), (253, 259), (255, 265), (256, 267), (257, 269), (258, 275), (724, 0)],
  [(707, 489), (713, 491), (714, 509), (207, 241), (256, 257), (263, 259), (273, 263), (277, 265), (282, 275), (283, 277), (698, 0)],
  [(687, 487), (688, 507), (707, 489), (713, 491), (714, 509), (232, 261), (233, 263), (237, 279), (635, 0)],
  [(219, 243), (236, 247), (251, 251), (259, 257), (271, 261), (280, 265), (283, 267), (286, 269), (289, 279), (639, 0)],
  [(707, 489), (713, 491), (714, 509), (257, 257), (274, 263), (285, 275), (697, 0)],
  [(707, 489), (713, 491), (714, 509), (203, 241), (245, 257), (248, 263), (250, 275), (702, 0)],
  [(447, 493), (466, 501), (734, 257), (737, 277), (735, 267), (738, 269), (739, 251), (726, 264), (217, 243), (262, 259), (267, 261), (281, 279), (607, 0)],
  [(447, 493), (734, 257), (737, 277), (740, 246), (202, 241), (231, 259), (234, 265), (736, 0)],
  [(447, 493), (478, 511), (480, 519), (735, 267), (738, 269), (739, 251), (741, 274), (218, 243), (235, 247), (279, 265), (695, 0)],
  [(218, 243), (235, 247), (250, 251), (279, 265), (282, 267), (285, 269), (695, 0)],
  [(720, 167), (742, 513), (743, 275), (728, 185), (729, 175), (719, 0)],
  [(651, 109), (661, 107), (678, 357), (685, 321), (22, 91), (23, 93), (24, 95), (25, 97), (30, 111), (31, 113), (32, 115), (644, 0)],
  [(651, 109), (661, 107), (688, 507), (742, 513), (671, 119), (673, 113), (656, 104), (45, 93), (61, 97), (74, 101), (605, 0)],
  [(678, 357), (685, 321), (743, 275), (213, 243), (229, 247), (238, 251), (239, 257), (242, 267), (243, 269), (631, 0)],
  [(204, 241), (223, 245), (239, 249), (253, 259), (254, 263), (255, 265), (259, 277), (744, 0)],
  [(678, 357), (685, 321), (743, 275), (211, 243), (221, 247), (222, 251), (223, 257), (226, 267), (227, 269), (631, 0)],
  [(743, 275), (201, 241), (211, 245), (213, 249), (214, 259), (216, 263), (217, 265), (219, 277), (146, 173), (729, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(214, 243), (231, 247), (246, 251), (261, 261), (262, 265), (263, 267), (264, 269), (723, 0)],
  [(205, 261), (210, 279), (639, 0)],
  [(675, 195), (676, 161), (704, 197), (709, 165), (711, 179), (30, 83), (48, 93), (64, 97), (77, 101), (83, 105), (95, 113), (98, 119), (674, 0)],
  [(678, 357), (298, 323), (307, 327), (308, 331), (309, 335), (310, 347), (311, 349), (312, 355), (313, 359), (608, 0)],
  [(678, 357), (301, 323), (314, 327), (319, 331), (324, 335), (328, 347), (329, 349), (330, 355), (331, 359), (608, 0)],
  [(716, 189), (717, 187), (720, 167), (743, 275), (751, 259), (733, 269), (732, 266), (242, 249), (273, 263), (626, 0)],
  [(716, 189), (717, 187), (720, 167), (743, 275), (751, 259), (210, 241), (228, 245), (244, 249), (260, 257), (276, 263), (289, 277), (626, 0)],
  [(743, 275), (751, 259), (756, 244), (732, 266), (226, 0)],
  [(716, 189), (717, 187), (720, 167), (743, 275), (751, 259), (206, 241), (225, 245), (241, 249), (255, 257), (272, 263), (280, 277), (626, 0)],
  [(716, 189), (717, 187), (720, 167), (743, 275), (751, 259), (759, 265), (733, 269), (758, 250), (222, 245), (238, 249), (248, 263), (626, 0)],
  [(201, 243), (202, 247), (203, 251), (204, 257), (206, 265), (207, 267), (208, 269), (752, 0)],
  [(678, 357), (685, 321), (743, 275), (754, 325), (755, 343), (318, 329), (323, 333), (334, 345), (340, 351), (343, 359), (631, 0)],
  [(651, 109), (661, 107), (32, 83), (50, 93), (66, 97), (79, 101), (96, 111), (99, 113), (102, 119), (605, 0)],
  [(651, 109), (661, 107), (24, 83), (41, 93), (53, 97), (54, 101), (56, 111), (57, 113), (58, 119), (605, 0)],
  [(651, 109), (661, 107), (22, 83), (34, 93), (35, 97), (36, 101), (38, 111), (39, 113), (40, 119), (605, 0)],
  [(688, 507), (742, 513), (446, 493), (459, 497), (465, 501), (470, 503), (479, 519), (671, 0)],
  [(348, 403), (363, 407), (376, 411), (387, 415), (391, 419), (392, 425), (393, 427), (394, 429), (395, 435), (396, 437), (620, 0)],
  [(350, 403), (365, 407), (378, 411), (389, 415), (398, 419), (405, 425), (408, 427), (410, 429), (412, 435), (413, 437), (620, 0)],
  [(349, 403), (364, 407), (377, 411), (388, 415), (397, 419), (400, 425), (401, 427), (402, 429), (403, 435), (404, 437), (620, 0)],
  [(651, 109), (661, 107), (662, 641), (664, 663), (666, 677), (667, 659), (669, 675), (678, 357), (685, 321), (754, 325), (755, 343), (763, 115), (764, 95), (765, 91), (745, 83), (644, 96), (60, 101), (61, 105), (68, 119), (650, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(651, 109), (661, 107), (487, 601), (540, 637), (643, 0)],
  [(492, 603), (505, 607), (511, 617), (512, 621), (513, 627), (514, 629), (515, 633), (516, 639), (649, 0)],
  [(772, 615), (493, 603), (506, 607), (517, 617), (522, 621), (523, 627), (524, 629), (525, 633), (526, 639), (611, 0)],
  [(345, 403), (352, 407), (353, 411), (354, 415), (355, 419), (356, 425), (357, 427), (358, 429), (359, 435), (360, 437), (620, 0)],
  [(554, 643), (561, 647), (562, 651), (563, 661), (564, 667), (565, 669), (566, 679), (610, 0)],
  [(651, 109), (661, 107), (743, 275), (751, 259), (761, 241), (31, 83), (49, 93), (65, 97), (78, 101), (95, 111), (101, 119), (647, 0)],
  [(346, 403), (361, 407), (367, 411), (368, 415), (369, 419), (370, 425), (371, 427), (372, 429), (373, 435), (374, 437), (620, 0)],
  [(351, 403), (366, 407), (379, 411), (390, 415), (399, 419), (406, 425), (409, 427), (411, 429), (414, 435), (415, 437), (620, 0)],
  [(347, 403), (362, 407), (375, 411), (380, 415), (381, 419), (382, 425), (383, 427), (384, 429), (385, 435), (386, 437), (620, 0)],
  [(651, 109), (661, 107), (772, 615), (773, 619), (484, 601), (498, 605), (507, 623), (509, 635), (510, 637), (643, 0)],
  [(772, 615), (496, 603), (509, 607), (520, 617), (529, 621), (539, 627), (541, 629), (543, 633), (545, 639), (611, 0)],
  [(651, 109), (661, 107), (772, 615), (773, 619), (781, 635), (488, 601), (502, 605), (532, 623), (542, 637), (643, 0)],
  [(651, 109), (661, 107), (772, 615), (773, 619), (781, 635), (780, 607), (782, 629), (643, 600), (771, 627), (483, 603), (485, 617), (486, 621), (489, 633), (490, 639), (611, 0)],
  [(772, 615), (494, 603), (507, 607), (518, 617), (527, 621), (531, 627), (532, 629), (533, 633), (534, 639), (611, 0)],
  [(678, 357), (767, 417), (768, 431), (769, 423), (774, 405), (777, 409), (778, 433), (779, 413), (306, 323), (317, 327), (322, 331), (327, 335), (335, 345), (337, 347), (339, 349), (343, 355), (619, 424), (641, 436), (407, 0)],
  [(772, 615), (491, 603), (498, 607), (499, 617), (500, 621), (501, 627), (502, 629), (503, 633), (504, 639), (611, 0)],
  [(651, 109), (661, 107), (678, 357), (685, 321), (754, 325), (755, 343), (763, 115), (764, 95), (765, 91), (784, 623), (785, 359), (786, 605), (645, 92), (783, 100), (44, 0)],
  [(651, 109), (661, 107), (662, 641), (664, 663), (666, 677), (667, 659), (669, 675), (765, 91), (775, 645), (787, 96), (42, 93), (60, 101), (650, 0)],
  [(651, 109), (661, 107), (678, 357), (685, 321), (754, 325), (755, 343), (763, 115), (764, 95), (765, 91), (785, 359), (788, 118), (52, 93), (68, 97), (645, 0)],
  [(678, 357), (754, 325), (755, 343), (785, 359), (745, 344), (315, 327), (320, 331), (325, 335), (332, 347), (333, 349), (334, 355), (608, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(661, 107), (688, 507), (742, 513), (446, 493), (459, 497), (465, 501), (470, 503), (479, 519), (766, 119), (657, 0)],
  [(687, 487), (688, 507), (707, 489), (714, 509), (742, 513), (772, 615), (773, 619), (781, 635), (784, 623), (715, 492), (441, 497), (442, 501), (646, 0)],
  [(678, 357), (685, 321), (687, 487), (688, 507), (707, 489), (742, 513), (755, 343), (785, 359), (789, 82), (791, 511), (790, 322), (792, 518), (299, 331), (300, 335), (302, 345), (303, 349), (304, 355), (448, 493), (461, 497), (618, 0)],
  [(685, 321), (687, 487), (688, 507), (707, 489), (716, 189), (717, 187), (720, 167), (742, 513), (743, 275), (751, 259), (754, 325), (755, 343), (761, 241), (785, 359), (448, 493), (461, 497), (479, 511), (727, 247), (684, 354), (735, 267), (738, 269), (739, 251), (318, 329), (323, 333), (334, 345), (340, 351), (762, 256), (696, 263), (747, 249), (749, 245), (259, 277), (625, 0)],
  [(761, 241), (793, 110), (30, 83), (48, 93), (64, 97), (77, 101), (98, 119), (753, 174), (708, 181), (712, 177), (116, 163), (146, 173), (157, 185), (162, 199), (750, 243), (727, 247), (757, 279), (759, 265), (794, 519), (792, 510), (465, 501), (748, 257), (760, 276), (251, 251), (271, 261), (283, 267), (286, 269), (639, 0)],
  [(651, 109), (688, 507), (742, 513), (763, 115), (764, 95), (765, 91), (20, 81), (72, 99), (84, 105), (95, 111), (100, 117), (792, 510), (446, 493), (459, 497), (465, 501), (470, 503), (642, 0)],
  [(743, 275), (751, 259), (761, 241), (146, 173), (729, 0)],
  [(772, 615), (497, 603), (510, 607), (521, 617), (530, 621), (540, 627), (542, 629), (544, 633), (546, 639), (611, 0)],
  [(685, 321), (687, 487), (688, 507), (707, 489), (713, 491), (714, 509), (742, 513), (743, 275), (754, 325), (755, 343), (775, 645), (785, 359), (798, 637), (448, 493), (461, 497), (479, 511), (677, 323), (684, 354), (710, 83), (735, 267), (739, 251), (318, 329), (323, 333), (334, 345), (340, 351), (696, 263), (703, 256), (747, 249), (749, 245), (255, 265), (259, 277), (776, 113), (797, 175), (753, 111), (770, 92), (789, 104), (45, 0)],
  [(772, 615), (495, 603), (508, 607), (519, 617), (528, 621), (535, 627), (536, 629), (537, 633), (538, 639), (611, 0)],
  [(772, 615), (483, 603), (484, 607), (485, 617), (486, 621), (487, 627), (488, 629), (489, 633), (490, 639), (611, 0)],
  [(798, 637), (799, 519), (800, 625), (801, 601), (792, 510), (796, 113), (446, 493), (459, 497), (465, 501), (470, 503), (795, 104), (27, 83), (83, 111), (746, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 731 then (if i < 691 then (if i < 671 then hintsAtPart0[i-651]?.getD [] else hintsAtPart1[i-671]?.getD []) else (if i < 711 then hintsAtPart2[i-691]?.getD [] else hintsAtPart3[i-711]?.getD [])) else (if i < 771 then (if i < 751 then hintsAtPart4[i-731]?.getD [] else hintsAtPart5[i-751]?.getD []) else (if i < 791 then hintsAtPart6[i-771]?.getD [] else hintsAtPart7[i-791]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (651+i)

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
theorem allSeedsChunk640 : (List.range' 640 11).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 651) : testSeed i = true := by
  have partition : List.range 651 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 16) ++ (List.range' 624 16) ++ (List.range' 640 11) := by decide +kernel
  have all : (List.range 651).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576, allSeedsChunk592, allSeedsChunk608, allSeedsChunk624, allSeedsChunk640]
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
theorem allRupChunk144 : (List.range' 144 8).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 152) : testRup i = true := by
  have partition : List.range 152 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 8) := by decide +kernel
  have all : (List.range 152).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 651 802 allSeeds
  · intro j lo hi
    have check := allRup (j-651) (by omega)
    have e : 651+(j-651) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30685_aux

theorem PEqualNP.Outside.L_lib_30685 :
    let N : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [4, 14], [5, 15], [6, 7], [7, 16], [8, 17], [9, 10], [10, 18], [0, 19], [1, 2, 12], [1, 2], [2, 3], [4, 5], [5, 6], [7, 8], [8, 9], [0, 10], [0, 1]]
    ∀ M : List (List ℕ), M.length = 20 →
      (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 11 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30685_aux.verified M hM
