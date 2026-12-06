import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29279_aux
def base : List (List ℕ) := [[11, 12], [2, 3], [3, 4], [4, 13], [5, 6], [6, 7], [7, 14], [8, 15], [9, 10], [0, 10], [0, 16], [1, 2, 12], [1, 2], [4, 5], [7, 8], [8, 9], [0, 1]]
def n : ℕ := 17
def s : ℕ := 3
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
  [35, 43],
  [35, 45],
  [35, 47],
  [35, 49],
  [35, 51],
  [35, 55],
  [35, 57],
  [35, 59],
  [35, 63],
  [35, 67],
  [43, 45],
  [43, 47],
  [43, 49],
  [43, 51],
  [43, 53],
  [43, 57],
  [43, 59],
  [43, 61],
  [43, 63],
  [43, 67]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [45, 47],
  [45, 51],
  [45, 53],
  [45, 55],
  [45, 57],
  [45, 59],
  [45, 63],
  [45, 67],
  [47, 49],
  [47, 53],
  [47, 57],
  [47, 59],
  [47, 61],
  [49, 51],
  [49, 53],
  [49, 55],
  [49, 57],
  [49, 59],
  [49, 61],
  [49, 63]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [49, 67],
  [51, 53],
  [51, 57],
  [51, 61],
  [53, 55],
  [53, 57],
  [53, 59],
  [53, 61],
  [53, 63],
  [53, 67],
  [55, 57],
  [55, 59],
  [55, 61],
  [57, 59],
  [57, 61],
  [57, 63],
  [57, 67],
  [59, 61],
  [61, 63],
  [61, 67]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [71, 79],
  [71, 81],
  [71, 83],
  [71, 85],
  [71, 89],
  [71, 95],
  [71, 97],
  [71, 101],
  [79, 85],
  [79, 89],
  [79, 91],
  [79, 101],
  [81, 83],
  [81, 89],
  [81, 91],
  [81, 95],
  [81, 101],
  [83, 85],
  [83, 89],
  [83, 91]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [83, 93],
  [83, 97],
  [83, 101],
  [85, 93],
  [85, 95],
  [85, 101],
  [89, 91],
  [89, 95],
  [89, 97],
  [89, 101],
  [91, 93],
  [91, 97],
  [91, 101],
  [93, 95],
  [95, 97],
  [95, 101],
  [97, 101],
  [137, 139],
  [137, 143],
  [137, 153]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [137, 157],
  [137, 159],
  [137, 163],
  [137, 165],
  [137, 169],
  [139, 141],
  [139, 143],
  [139, 151],
  [139, 153],
  [139, 155],
  [139, 157],
  [139, 159],
  [139, 161],
  [139, 163],
  [139, 165],
  [139, 167],
  [139, 169],
  [141, 143],
  [141, 157],
  [141, 163]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [141, 169],
  [143, 151],
  [143, 153],
  [143, 155],
  [143, 157],
  [143, 159],
  [143, 161],
  [143, 165],
  [143, 167],
  [143, 169],
  [151, 153],
  [151, 157],
  [151, 159],
  [151, 163],
  [151, 165],
  [151, 169],
  [153, 157],
  [153, 159],
  [153, 161],
  [153, 163]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [153, 165],
  [153, 167],
  [153, 169],
  [155, 157],
  [155, 163],
  [155, 169],
  [157, 159],
  [157, 161],
  [157, 163],
  [157, 165],
  [157, 167],
  [157, 169],
  [159, 161],
  [159, 163],
  [159, 165],
  [159, 167],
  [159, 169],
  [161, 163],
  [161, 165],
  [161, 169]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [163, 165],
  [163, 167],
  [163, 169],
  [165, 167],
  [165, 169],
  [167, 169],
  [205, 207],
  [205, 211],
  [205, 215],
  [205, 221],
  [205, 225],
  [205, 231],
  [205, 237],
  [207, 209],
  [207, 213],
  [207, 223],
  [207, 229],
  [207, 235],
  [209, 211],
  [209, 215]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [209, 221],
  [209, 225],
  [209, 231],
  [209, 237],
  [211, 213],
  [211, 221],
  [211, 223],
  [211, 225],
  [211, 229],
  [211, 235],
  [211, 237],
  [213, 215],
  [213, 221],
  [213, 225],
  [213, 231],
  [213, 237],
  [215, 221],
  [215, 223],
  [215, 229],
  [215, 235]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [221, 223],
  [221, 227],
  [221, 229],
  [221, 231],
  [221, 235],
  [223, 225],
  [223, 231],
  [223, 237],
  [225, 229],
  [225, 231],
  [225, 235],
  [229, 231],
  [229, 237],
  [231, 235],
  [231, 237],
  [235, 237],
  [239, 241],
  [239, 247],
  [239, 251],
  [239, 259]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [239, 261],
  [239, 263],
  [239, 267],
  [239, 271],
  [241, 243],
  [241, 247],
  [241, 251],
  [241, 257],
  [241, 261],
  [241, 267],
  [243, 247],
  [243, 251],
  [243, 259],
  [243, 261],
  [243, 263],
  [243, 267],
  [243, 271],
  [247, 257],
  [247, 259],
  [247, 261]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [247, 263],
  [247, 271],
  [251, 257],
  [251, 259],
  [251, 261],
  [251, 263],
  [251, 271],
  [257, 259],
  [257, 261],
  [257, 263],
  [257, 267],
  [257, 271],
  [259, 261],
  [259, 267],
  [261, 263],
  [261, 267],
  [261, 271],
  [263, 267],
  [267, 271],
  [273, 281]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [273, 283],
  [273, 287],
  [273, 299],
  [273, 303],
  [273, 305],
  [275, 277],
  [275, 281],
  [275, 283],
  [275, 287],
  [275, 303],
  [277, 283],
  [277, 287],
  [277, 297],
  [277, 299],
  [277, 303],
  [277, 305],
  [279, 283],
  [279, 287],
  [279, 303],
  [281, 283]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [281, 287],
  [281, 295],
  [281, 297],
  [281, 299],
  [281, 303],
  [281, 305],
  [283, 295],
  [283, 297],
  [283, 299],
  [283, 305],
  [287, 295],
  [287, 297],
  [287, 299],
  [287, 305],
  [295, 299],
  [295, 303],
  [295, 305],
  [297, 303],
  [299, 303],
  [303, 305]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [309, 311],
  [309, 313],
  [309, 315],
  [309, 319],
  [309, 323],
  [309, 331],
  [309, 333],
  [309, 335],
  [309, 337],
  [311, 313],
  [311, 317],
  [311, 321],
  [311, 329],
  [311, 331],
  [311, 333],
  [311, 339],
  [313, 315],
  [313, 319],
  [313, 323],
  [313, 331]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [313, 335],
  [313, 337],
  [315, 317],
  [315, 321],
  [315, 329],
  [315, 331],
  [315, 333],
  [315, 335],
  [315, 339],
  [317, 319],
  [317, 323],
  [317, 329],
  [317, 331],
  [317, 339],
  [319, 329],
  [319, 331],
  [319, 333],
  [319, 339],
  [321, 323],
  [321, 331]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [321, 335],
  [323, 329],
  [323, 331],
  [323, 333],
  [323, 335],
  [323, 339],
  [329, 331],
  [329, 333],
  [329, 335],
  [329, 337],
  [331, 333],
  [331, 335],
  [331, 339],
  [333, 335],
  [333, 339],
  [335, 339],
  [337, 339],
  [343, 345],
  [343, 349],
  [343, 355]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [343, 359],
  [343, 365],
  [343, 367],
  [343, 371],
  [345, 347],
  [345, 351],
  [345, 355],
  [345, 359],
  [345, 363],
  [345, 367],
  [345, 371],
  [347, 349],
  [347, 359],
  [347, 365],
  [347, 371],
  [349, 351],
  [349, 355],
  [349, 359],
  [349, 363],
  [349, 367]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [349, 371],
  [351, 359],
  [351, 365],
  [351, 367],
  [351, 371],
  [353, 359],
  [353, 371],
  [355, 359],
  [355, 363],
  [355, 365],
  [355, 367],
  [355, 371],
  [357, 359],
  [357, 371],
  [359, 363],
  [359, 365],
  [359, 367],
  [359, 369],
  [363, 365],
  [363, 367]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [363, 371],
  [365, 367],
  [365, 371],
  [367, 371],
  [369, 371],
  [477, 479],
  [477, 483],
  [477, 487],
  [477, 497],
  [477, 501],
  [477, 503],
  [477, 509],
  [479, 481],
  [479, 485],
  [479, 495],
  [479, 497],
  [479, 499],
  [479, 501],
  [479, 507],
  [479, 509]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [481, 483],
  [481, 487],
  [481, 497],
  [481, 503],
  [481, 509],
  [483, 485],
  [483, 495],
  [483, 497],
  [483, 499],
  [483, 501],
  [483, 507],
  [483, 509],
  [485, 487],
  [485, 497],
  [485, 503],
  [485, 509],
  [487, 495],
  [487, 497],
  [487, 499],
  [487, 501]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [487, 507],
  [487, 509],
  [495, 497],
  [495, 501],
  [495, 503],
  [495, 509],
  [497, 499],
  [497, 507],
  [499, 503],
  [499, 509],
  [501, 503],
  [501, 507],
  [503, 507],
  [507, 509],
  [549, 555],
  [549, 559],
  [549, 563],
  [549, 571],
  [549, 575],
  [551, 555]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [551, 559],
  [551, 563],
  [551, 571],
  [551, 575],
  [553, 555],
  [553, 559],
  [553, 563],
  [553, 571],
  [553, 575],
  [555, 557],
  [555, 561],
  [555, 567],
  [555, 569],
  [555, 571],
  [555, 573],
  [557, 559],
  [557, 563],
  [557, 571],
  [557, 575],
  [559, 561]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [559, 567],
  [559, 569],
  [559, 571],
  [559, 573],
  [561, 563],
  [561, 571],
  [561, 575],
  [563, 567],
  [563, 569],
  [563, 571],
  [563, 573],
  [567, 569],
  [567, 571],
  [567, 575],
  [569, 571],
  [569, 575],
  [571, 573],
  [571, 575],
  [573, 575],
  [70, 78, 80, 82, 84, 88, 92, 94, 96, 100]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [138, 142, 152, 156, 158, 162, 164, 168],
  [206, 210, 214, 220, 224, 230, 236],
  [478, 482, 486, 496, 500, 502, 508],
  [138, 142, 156, 158, 162, 168, 204, 208, 212, 220, 222, 228, 234],
  [94, 136, 138, 140, 150, 152, 154, 156, 158, 160, 164, 166, 168],
  [70, 80, 84, 88, 92, 96, 100],
  [70, 84, 88, 90, 94, 100, 136, 140, 150, 154, 160, 164, 166],
  [70, 90, 94, 100, 136, 140, 150, 152, 154, 156, 160, 164, 166],
  [138, 142, 158, 162, 204, 208, 212, 220, 222, 224, 228, 234, 236],
  [138, 142, 152, 156, 158, 162, 164, 344, 348, 354, 358, 364, 370],
  [42, 46, 50, 54, 58, 60, 62, 342, 350, 354, 358, 362, 370],
  [70, 90, 94, 136, 140, 150, 152, 154, 156, 160, 164, 166, 168],
  [34, 42, 46, 50, 56, 60, 62, 274, 282, 286, 296, 302, 304],
  [34, 42, 46, 50, 54, 56, 60, 62, 310, 312, 314, 318, 322, 328, 332, 334],
  [308, 310, 312, 314, 318, 322, 328, 330, 334, 338],
  [150, 154, 164, 166, 308, 310, 312, 314, 322, 328, 330, 332, 338],
  [242, 246, 250, 256, 262, 266, 308, 312, 316, 320, 328, 332, 338],
  [78, 80, 82, 94, 96, 238, 240, 242, 256, 258, 260, 262, 270],
  [238, 242, 246, 250, 258, 262, 266, 310, 314, 318, 322, 330, 334, 336],
  [238, 242, 246, 250, 256, 260, 266]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [138, 142, 152, 156, 160, 162, 164, 168],
  [138, 142, 162, 164, 476, 480, 484, 494, 496, 498, 500, 506, 508],
  [138, 142, 152, 156, 160, 162, 168, 204, 208, 212, 222, 226, 234],
  [42, 44, 46, 48, 50, 54, 58, 60, 62, 66, 562, 566, 574],
  [34, 42, 44, 46, 48, 52, 56, 58, 60, 240, 258, 266, 270],
  [478, 482, 486, 496, 502, 508],
  [138, 142, 150, 152, 160, 162, 164, 168, 272, 276, 280, 294, 302],
  [138, 142, 160, 162, 164, 168, 476, 480, 484, 494, 496, 498, 506],
  [138, 142, 156, 160, 162, 164, 168, 476, 480, 484, 494, 498, 506],
  [250, 256, 266, 308, 310, 312, 314, 316, 320, 328, 330, 332, 338],
  [246, 250, 256, 266, 308, 310, 312, 316, 320, 328, 330, 332, 338],
  [34, 42, 44, 48, 58, 60, 240, 250, 256, 258, 260, 266, 270],
  [150, 152, 164, 166, 272, 274, 276, 278, 280, 294, 296, 298, 304],
  [42, 46, 50, 58, 60, 62, 272, 274, 282, 286, 294, 302, 304],
  [34, 42, 44, 48, 56, 60, 240, 250, 256, 258, 262, 266, 270],
  [34, 42, 44, 48, 52, 56, 60, 240, 250, 258, 262, 266, 270],
  [42, 44, 46, 48, 50, 54, 56, 60, 62, 66, 562, 568, 574],
  [150, 152, 154, 156, 164, 166, 168, 548, 550, 552, 566, 568, 570],
  [42, 46, 50, 54, 58, 62, 66, 554, 558, 562, 566, 570, 574],
  [142, 150, 152, 156, 162, 164, 342, 344, 348, 358, 362, 364, 370]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [286, 302, 342, 344, 346, 348, 350, 352, 356, 362, 364, 366, 368],
  [34, 42, 46, 50, 54, 58, 60, 62, 310, 312, 314, 318, 322, 330, 332, 334],
  [42, 46, 50, 54, 56, 60, 62, 342, 350, 354, 358, 364, 370],
  [42, 46, 50, 54, 56, 60, 62, 66, 554, 558, 562, 568, 574],
  [34, 42, 44, 46, 48, 52, 58, 60, 240, 258, 260, 266, 270],
  [42, 46, 50, 54, 56, 62, 66, 554, 558, 562, 568, 570, 574],
  [80, 84, 88, 94, 96, 100, 548, 554, 558, 562, 566, 568, 574],
  [70, 88, 92, 94, 100, 136, 140, 150, 152, 154, 158, 164, 166],
  [78, 80, 82, 84, 88, 94, 96, 342, 344, 358, 362, 364, 370],
  [282, 286, 298, 302, 304, 548, 550, 552, 556, 560, 566, 568, 572],
  [42, 46, 50, 54, 56, 62, 342, 350, 354, 358, 364, 366, 370],
  [34, 44, 48, 58, 60, 240, 246, 250, 256, 258, 260, 266, 270],
  [242, 246, 250, 256, 258, 262, 266, 342, 346, 350, 354, 362, 366],
  [42, 46, 50, 54, 58, 62, 342, 350, 354, 358, 362, 366, 370],
  [34, 44, 48, 52, 56, 60, 240, 246, 250, 258, 262, 266, 270],
  [57, 562, 574, 566],
  [259],
  [334, 330, 314, 318, 322, 310, 242, 238, 246, 266, 250, 262],
  [151],
  [335, 328, 164, 310, 154, 308, 312, 166, 330, 338]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [283, 164, 152, 166],
  [34, 46, 296, 56, 42, 60, 282, 274, 286, 302, 304, 250, 240, 48, 44, 262, 266, 270],
  [46, 44, 272, 58, 42, 60, 274, 286, 294, 302, 304, 296, 56, 250, 240, 48, 282, 262, 266, 270],
  [44, 60, 240, 42, 56, 250, 48, 262, 266, 270, 272, 58, 274, 286, 294, 302, 304, 296, 282],
  [60, 42, 296, 56, 282, 274, 286, 302, 304, 240, 250, 48, 262, 266, 270, 272, 58, 294],
  [42, 48, 574, 58, 562, 566, 570, 554, 296, 282, 274, 286, 302, 304, 240, 250, 558, 262, 266, 270, 272, 294],
  [49, 296, 282, 304, 274, 286, 302],
  [559, 570, 168, 164, 154, 152, 166, 156, 566],
  [570, 574, 168, 164, 154, 152, 166, 566, 62, 66, 58, 42, 46, 50, 54, 562, 156],
  [571, 286, 282, 302, 298, 304],
  [575, 286, 282, 302, 298, 304],
  [563, 286, 282, 302, 298, 304],
  [57, 270, 260, 266, 240],
  [53, 554, 558, 568, 562, 574],
  [67, 48, 240, 56, 60, 52, 246, 250, 262, 266, 270],
  [45, 66, 558, 56, 42, 574, 46, 60, 562, 568, 554],
  [48, 46, 568, 42, 56, 574, 60, 562, 246, 240, 250, 262, 266, 270, 558, 554],
  [46, 558, 60, 56, 42, 574, 562, 568, 554, 246, 240, 250, 262, 266, 270],
  [47, 42, 240, 60, 250, 266, 270, 246, 260],
  [263]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [343, 354, 152, 156, 158, 162, 138, 142, 164, 358, 364, 370],
  [354, 358, 142, 156, 162, 164, 152, 362, 364, 370, 46, 50, 58, 60, 62, 42, 54, 158, 138],
  [358, 362, 142, 156, 162, 164, 152, 364, 370, 46, 50, 58, 60, 62, 42, 54, 158, 138],
  [367, 50, 46, 58, 60, 62, 42, 54],
  [95],
  [143],
  [163],
  [362, 370, 50, 58, 60, 62, 42, 54, 358, 46, 156, 164, 152, 158, 138],
  [370, 58, 152, 156, 158, 138, 358, 50, 164, 60, 62, 42, 54, 46],
  [303, 166, 164, 152],
  [287, 166, 164, 152],
  [58, 54, 152, 156, 158, 138, 358, 50, 164, 60, 62, 42, 364, 46],
  [371, 302, 286],
  [54, 62, 46, 60, 42, 50, 350, 342, 358, 364, 354, 152, 156, 158, 138, 164],
  [100, 88, 70, 136, 140, 152, 154, 158, 164, 166, 156, 160],
  [241],
  [266, 56, 60, 46, 42, 52, 48, 44, 58, 34],
  [101, 238, 242, 256, 260, 270],
  [83, 136, 166, 140, 152, 154, 156, 160, 164],
  [70, 100, 136, 140, 152, 154, 158, 164, 166, 156, 160]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [138, 166, 158, 164, 152, 156, 60, 46, 42, 58, 370, 358, 50, 62],
  [167],
  [267, 101],
  [238, 242, 256, 260, 101],
  [359, 242, 256, 266, 246, 250],
  [51, 58, 256, 60, 250, 266, 260, 246, 270],
  [58, 42, 256, 60, 250, 260, 246, 270, 164, 152, 156, 138, 158, 358, 46, 266],
  [42, 60, 256, 266, 250, 270, 260, 246, 164, 152, 156, 138, 158, 358, 46],
  [60, 46, 256, 250, 260, 246, 270, 164, 152, 156, 138, 158, 358, 266],
  [367, 362, 156, 164, 342, 358, 152],
  [355, 362, 156, 164, 342, 358, 152],
  [362, 350, 156, 164, 342, 266, 256, 242, 246, 250, 152],
  [363, 358, 152, 156, 158, 164, 138],
  [364, 354, 84, 88, 96, 80, 78, 156, 164, 266, 256, 242, 246, 250, 152, 158, 138, 82],
  [355, 156, 164, 152],
  [61, 56, 350, 364, 366, 354, 370, 342, 358],
  [47, 260, 250, 266, 270, 246],
  [256, 260, 266, 138, 250, 158, 246, 164, 152, 156, 60, 46, 358, 42, 342, 350],
  [62, 50, 342, 46, 138, 42, 60, 350, 364, 358, 152, 156, 158, 164],
  [63, 270, 266, 246, 250]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [260, 42, 60, 250, 246, 342, 46, 138, 266, 350, 364, 358, 152, 156, 158, 164],
  [261, 246, 88, 96, 80, 78, 158, 138, 266, 164, 156, 364, 152, 250, 84, 82],
  [256, 60, 266, 260, 246, 158, 138, 164, 152, 156, 250, 358, 342, 350],
  [60, 246, 250, 266, 260, 342, 138, 350, 364, 358, 152, 156, 158, 164],
  [61, 350, 364, 366, 354, 370, 342, 358],
  [246, 250, 266, 342, 138, 364, 358, 152, 156, 158, 164, 88, 96, 80, 78, 84, 82],
  [247, 156, 138, 164, 152, 158, 82, 101],
  [251, 260, 138, 164, 152, 156, 82, 158, 101],
  [359, 156, 152, 164],
  [61, 366, 370, 354, 362, 358, 350, 342],
  [59, 270, 246, 250, 266],
  [53, 366, 370, 354, 342, 350, 358, 362],
  [51, 270, 246, 250, 266],
  [342, 250, 266, 246, 158, 138, 164, 152, 156, 260, 88, 96, 80, 78, 84, 82],
  [343, 156, 138, 152, 158, 164],
  [251, 156, 164, 152, 138, 82, 158, 101],
  [156, 152, 164, 138, 158, 82, 101],
  [365, 246, 266, 250, 242, 256],
  [261, 342, 250, 266, 362, 82, 84, 88, 96, 80, 78, 358, 370],
  [43, 270, 250, 246, 266]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [247, 101],
  [315, 312, 256, 250, 246, 310, 308, 266, 328, 330, 338],
  [312, 328, 256, 250, 246, 310, 308, 266, 330, 338, 318, 164, 154],
  [79, 164, 136, 140, 154, 160],
  [70, 84, 100, 88, 136, 140, 154, 160, 164],
  [71, 242, 270, 238, 260, 256],
  [83],
  [161],
  [137],
  [266, 250, 84, 88, 156, 138, 246, 164, 152],
  [267, 78, 96, 80],
  [251, 78, 96, 80],
  [138, 152, 88, 156, 164, 84],
  [271],
  [63, 256, 266, 250],
  [47, 266, 250],
  [555, 566, 286, 304, 298, 302, 282, 568],
  [205],
  [169, 100, 70],
  [235]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [70, 154, 164, 156, 158, 152, 140, 168],
  [313, 330, 238, 246, 242, 250, 314, 334, 310, 266],
  [323, 242, 266, 256, 246, 250],
  [329, 332, 62, 34, 42, 50, 46, 58, 54, 322, 60, 312],
  [330, 310, 62, 34, 42, 50, 46, 58, 54, 322, 332, 312, 314, 334, 60, 164, 308, 154],
  [331, 332, 242, 256, 246, 250, 312, 316, 308, 266, 328],
  [321, 332, 34, 42, 50, 46, 58, 54, 322, 62, 312, 330, 60, 164, 308, 154],
  [332, 308, 42, 54, 312, 60, 164, 34, 154, 266, 242, 256, 246, 250, 316],
  [308, 316, 250, 246, 256, 312, 164, 154, 42, 54, 60, 34, 242, 266],
  [309, 60, 62, 34, 42, 50, 46, 58, 54],
  [312, 330, 154, 164, 250, 246, 256, 42, 54, 60, 34, 242, 266],
  [330, 238, 246, 242, 250, 266, 154, 164, 256, 42, 54, 60, 34],
  [246, 331, 250, 266, 60, 42, 34, 54],
  [247, 71],
  [563, 164, 152, 156, 154, 168],
  [574, 566, 246, 250, 266, 60, 152, 168, 164, 154, 570, 54, 156],
  [566, 54, 152, 164, 154, 168, 570, 246, 250, 266, 60, 156],
  [54, 60, 250, 266, 154, 164, 246, 152, 168, 570, 156],
  [60, 570, 250, 154, 164, 246, 152, 168, 266, 156],
  [567, 66, 62, 50, 42, 46, 54, 56]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [570, 164, 152, 156, 154, 168, 250, 246, 266],
  [139],
  [231, 158],
  [229],
  [215, 168, 156, 158],
  [223],
  [159],
  [211],
  [209],
  [305, 164, 152, 168],
  [568, 298, 304, 302, 286, 282, 296, 266, 246, 250, 274, 272, 294],
  [281, 246, 266, 250],
  [294, 272, 266, 246, 250, 554, 164, 152, 168],
  [67, 266, 250, 246],
  [569, 266, 58, 46, 42, 62, 50, 66],
  [299, 554, 246, 250, 266, 164, 152, 168],
  [559, 298, 282, 304, 302, 286],
  [566, 558, 266, 574, 562, 246, 250, 554, 570],
  [61, 567],
  [554, 570, 250, 266, 154, 164, 574, 562, 246, 152, 168]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [299, 164, 152, 168],
  [88, 70, 164, 154, 100, 140, 152],
  [251, 164, 154, 140, 152],
  [247, 152, 164, 154, 140],
  [555, 286, 304, 298, 302, 282],
  [157],
  [152, 164, 260],
  [220, 168],
  [479, 164],
  [477],
  [487, 164],
  [507],
  [483, 164],
  [164, 500, 496, 508],
  [165],
  [169],
  [497],
  [495],
  [508],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 360 then (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])))) else (if i < 260 then (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD [])) else (if i < 300 then (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []) else (if i < 320 then rowsAtPart15[i-300]?.getD [] else (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []))))) else (if i < 540 then (if i < 440 then (if i < 400 then (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD []) else (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD [])) else (if i < 480 then (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []) else (if i < 500 then rowsAtPart24[i-480]?.getD [] else (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD [])))) else (if i < 620 then (if i < 580 then (if i < 560 then rowsAtPart27[i-540]?.getD [] else rowsAtPart28[i-560]?.getD []) else (if i < 600 then rowsAtPart29[i-580]?.getD [] else rowsAtPart30[i-600]?.getD [])) else (if i < 660 then (if i < 640 then rowsAtPart31[i-620]?.getD [] else rowsAtPart32[i-640]?.getD []) else (if i < 680 then rowsAtPart33[i-660]?.getD [] else (if i < 700 then rowsAtPart34[i-680]?.getD [] else rowsAtPart35[i-700]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 6),
  (1, 1, 0, 7),
  (1, 1, 0, 8),
  (1, 1, 0, 10),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 14),
  (1, 1, 0, 16),
  (1, 1, 4, 5),
  (1, 1, 4, 6),
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 4, 9),
  (1, 1, 4, 11),
  (1, 1, 4, 12),
  (1, 1, 4, 13),
  (1, 1, 4, 14),
  (1, 1, 4, 16)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 5, 6),
  (1, 1, 5, 8),
  (1, 1, 5, 9),
  (1, 1, 5, 10),
  (1, 1, 5, 11),
  (1, 1, 5, 12),
  (1, 1, 5, 14),
  (1, 1, 5, 16),
  (1, 1, 6, 7),
  (1, 1, 6, 9),
  (1, 1, 6, 11),
  (1, 1, 6, 12),
  (1, 1, 6, 13),
  (1, 1, 7, 8),
  (1, 1, 7, 9),
  (1, 1, 7, 10),
  (1, 1, 7, 11),
  (1, 1, 7, 12),
  (1, 1, 7, 13),
  (1, 1, 7, 14)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 7, 16),
  (1, 1, 8, 9),
  (1, 1, 8, 11),
  (1, 1, 8, 13),
  (1, 1, 9, 10),
  (1, 1, 9, 11),
  (1, 1, 9, 12),
  (1, 1, 9, 13),
  (1, 1, 9, 14),
  (1, 1, 9, 16),
  (1, 1, 10, 11),
  (1, 1, 10, 12),
  (1, 1, 10, 13),
  (1, 1, 11, 12),
  (1, 1, 11, 13),
  (1, 1, 11, 14),
  (1, 1, 11, 16),
  (1, 1, 12, 13),
  (1, 1, 13, 14),
  (1, 1, 13, 16)
]

def keysAtPart3 : Array (Key) := #[
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 10),
  (1, 2, 1, 13),
  (1, 2, 1, 14),
  (1, 2, 1, 16),
  (1, 2, 5, 8),
  (1, 2, 5, 10),
  (1, 2, 5, 11),
  (1, 2, 5, 16),
  (1, 2, 6, 7),
  (1, 2, 6, 10),
  (1, 2, 6, 11),
  (1, 2, 6, 13),
  (1, 2, 6, 16),
  (1, 2, 7, 8),
  (1, 2, 7, 10),
  (1, 2, 7, 11)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 7, 12),
  (1, 2, 7, 14),
  (1, 2, 7, 16),
  (1, 2, 8, 12),
  (1, 2, 8, 13),
  (1, 2, 8, 16),
  (1, 2, 10, 11),
  (1, 2, 10, 13),
  (1, 2, 10, 14),
  (1, 2, 10, 16),
  (1, 2, 11, 12),
  (1, 2, 11, 14),
  (1, 2, 11, 16),
  (1, 2, 12, 13),
  (1, 2, 13, 14),
  (1, 2, 13, 16),
  (1, 2, 14, 16),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 8)
]

def keysAtPart5 : Array (Key) := #[
  (1, 4, 0, 10),
  (1, 4, 0, 11),
  (1, 4, 0, 13),
  (1, 4, 0, 14),
  (1, 4, 0, 16),
  (1, 4, 1, 2),
  (1, 4, 1, 3),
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
  (1, 4, 2, 3),
  (1, 4, 2, 10),
  (1, 4, 2, 13)
]

def keysAtPart6 : Array (Key) := #[
  (1, 4, 2, 16),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 9),
  (1, 4, 3, 10),
  (1, 4, 3, 11),
  (1, 4, 3, 12),
  (1, 4, 3, 14),
  (1, 4, 3, 15),
  (1, 4, 3, 16),
  (1, 4, 7, 8),
  (1, 4, 7, 10),
  (1, 4, 7, 11),
  (1, 4, 7, 13),
  (1, 4, 7, 14),
  (1, 4, 7, 16),
  (1, 4, 8, 10),
  (1, 4, 8, 11),
  (1, 4, 8, 12),
  (1, 4, 8, 13)
]

def keysAtPart7 : Array (Key) := #[
  (1, 4, 8, 14),
  (1, 4, 8, 15),
  (1, 4, 8, 16),
  (1, 4, 9, 10),
  (1, 4, 9, 13),
  (1, 4, 9, 16),
  (1, 4, 10, 11),
  (1, 4, 10, 12),
  (1, 4, 10, 13),
  (1, 4, 10, 14),
  (1, 4, 10, 15),
  (1, 4, 10, 16),
  (1, 4, 11, 12),
  (1, 4, 11, 13),
  (1, 4, 11, 14),
  (1, 4, 11, 15),
  (1, 4, 11, 16),
  (1, 4, 12, 13),
  (1, 4, 12, 14),
  (1, 4, 12, 16)
]

def keysAtPart8 : Array (Key) := #[
  (1, 4, 13, 14),
  (1, 4, 13, 15),
  (1, 4, 13, 16),
  (1, 4, 14, 15),
  (1, 4, 14, 16),
  (1, 4, 15, 16),
  (1, 6, 0, 1),
  (1, 6, 0, 3),
  (1, 6, 0, 5),
  (1, 6, 0, 8),
  (1, 6, 0, 10),
  (1, 6, 0, 13),
  (1, 6, 0, 16),
  (1, 6, 1, 2),
  (1, 6, 1, 4),
  (1, 6, 1, 9),
  (1, 6, 1, 12),
  (1, 6, 1, 15),
  (1, 6, 2, 3),
  (1, 6, 2, 5)
]

def keysAtPart9 : Array (Key) := #[
  (1, 6, 2, 8),
  (1, 6, 2, 10),
  (1, 6, 2, 13),
  (1, 6, 2, 16),
  (1, 6, 3, 4),
  (1, 6, 3, 8),
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 3, 12),
  (1, 6, 3, 15),
  (1, 6, 3, 16),
  (1, 6, 4, 5),
  (1, 6, 4, 8),
  (1, 6, 4, 10),
  (1, 6, 4, 13),
  (1, 6, 4, 16),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 12),
  (1, 6, 5, 15)
]

def keysAtPart10 : Array (Key) := #[
  (1, 6, 8, 9),
  (1, 6, 8, 11),
  (1, 6, 8, 12),
  (1, 6, 8, 13),
  (1, 6, 8, 15),
  (1, 6, 9, 10),
  (1, 6, 9, 13),
  (1, 6, 9, 16),
  (1, 6, 10, 12),
  (1, 6, 10, 13),
  (1, 6, 10, 15),
  (1, 6, 12, 13),
  (1, 6, 12, 16),
  (1, 6, 13, 15),
  (1, 6, 13, 16),
  (1, 6, 15, 16),
  (1, 7, 0, 1),
  (1, 7, 0, 4),
  (1, 7, 0, 6),
  (1, 7, 0, 10)
]

def keysAtPart11 : Array (Key) := #[
  (1, 7, 0, 11),
  (1, 7, 0, 12),
  (1, 7, 0, 14),
  (1, 7, 0, 16),
  (1, 7, 1, 2),
  (1, 7, 1, 4),
  (1, 7, 1, 6),
  (1, 7, 1, 9),
  (1, 7, 1, 11),
  (1, 7, 1, 14),
  (1, 7, 2, 4),
  (1, 7, 2, 6),
  (1, 7, 2, 10),
  (1, 7, 2, 11),
  (1, 7, 2, 12),
  (1, 7, 2, 14),
  (1, 7, 2, 16),
  (1, 7, 4, 9),
  (1, 7, 4, 10),
  (1, 7, 4, 11)
]

def keysAtPart12 : Array (Key) := #[
  (1, 7, 4, 12),
  (1, 7, 4, 16),
  (1, 7, 6, 9),
  (1, 7, 6, 10),
  (1, 7, 6, 11),
  (1, 7, 6, 12),
  (1, 7, 6, 16),
  (1, 7, 9, 10),
  (1, 7, 9, 11),
  (1, 7, 9, 12),
  (1, 7, 9, 14),
  (1, 7, 9, 16),
  (1, 7, 10, 11),
  (1, 7, 10, 14),
  (1, 7, 11, 12),
  (1, 7, 11, 14),
  (1, 7, 11, 16),
  (1, 7, 12, 14),
  (1, 7, 14, 16),
  (1, 8, 0, 4)
]

def keysAtPart13 : Array (Key) := #[
  (1, 8, 0, 5),
  (1, 8, 0, 7),
  (1, 8, 0, 13),
  (1, 8, 0, 15),
  (1, 8, 0, 16),
  (1, 8, 1, 2),
  (1, 8, 1, 4),
  (1, 8, 1, 5),
  (1, 8, 1, 7),
  (1, 8, 1, 15),
  (1, 8, 2, 5),
  (1, 8, 2, 7),
  (1, 8, 2, 12),
  (1, 8, 2, 13),
  (1, 8, 2, 15),
  (1, 8, 2, 16),
  (1, 8, 3, 5),
  (1, 8, 3, 7),
  (1, 8, 3, 15),
  (1, 8, 4, 5)
]

def keysAtPart14 : Array (Key) := #[
  (1, 8, 4, 7),
  (1, 8, 4, 11),
  (1, 8, 4, 12),
  (1, 8, 4, 13),
  (1, 8, 4, 15),
  (1, 8, 4, 16),
  (1, 8, 5, 11),
  (1, 8, 5, 12),
  (1, 8, 5, 13),
  (1, 8, 5, 16),
  (1, 8, 7, 11),
  (1, 8, 7, 12),
  (1, 8, 7, 13),
  (1, 8, 7, 16),
  (1, 8, 11, 13),
  (1, 8, 11, 15),
  (1, 8, 11, 16),
  (1, 8, 12, 15),
  (1, 8, 13, 15),
  (1, 8, 15, 16)
]

def keysAtPart15 : Array (Key) := #[
  (1, 9, 1, 2),
  (1, 9, 1, 3),
  (1, 9, 1, 4),
  (1, 9, 1, 6),
  (1, 9, 1, 8),
  (1, 9, 1, 12),
  (1, 9, 1, 13),
  (1, 9, 1, 14),
  (1, 9, 1, 15),
  (1, 9, 2, 3),
  (1, 9, 2, 5),
  (1, 9, 2, 7),
  (1, 9, 2, 11),
  (1, 9, 2, 12),
  (1, 9, 2, 13),
  (1, 9, 2, 16),
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 8),
  (1, 9, 3, 12)
]

def keysAtPart16 : Array (Key) := #[
  (1, 9, 3, 14),
  (1, 9, 3, 15),
  (1, 9, 4, 5),
  (1, 9, 4, 7),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 4, 13),
  (1, 9, 4, 14),
  (1, 9, 4, 16),
  (1, 9, 5, 6),
  (1, 9, 5, 8),
  (1, 9, 5, 11),
  (1, 9, 5, 12),
  (1, 9, 5, 16),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 9, 6, 16),
  (1, 9, 7, 8),
  (1, 9, 7, 12)
]

def keysAtPart17 : Array (Key) := #[
  (1, 9, 7, 14),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 8, 14),
  (1, 9, 8, 16),
  (1, 9, 11, 12),
  (1, 9, 11, 13),
  (1, 9, 11, 14),
  (1, 9, 11, 15),
  (1, 9, 12, 13),
  (1, 9, 12, 14),
  (1, 9, 12, 16),
  (1, 9, 13, 14),
  (1, 9, 13, 16),
  (1, 9, 14, 16),
  (1, 9, 15, 16),
  (1, 10, 1, 2),
  (1, 10, 1, 4),
  (1, 10, 1, 7)
]

def keysAtPart18 : Array (Key) := #[
  (1, 10, 1, 9),
  (1, 10, 1, 12),
  (1, 10, 1, 13),
  (1, 10, 1, 15),
  (1, 10, 2, 3),
  (1, 10, 2, 5),
  (1, 10, 2, 7),
  (1, 10, 2, 9),
  (1, 10, 2, 11),
  (1, 10, 2, 13),
  (1, 10, 2, 15),
  (1, 10, 3, 4),
  (1, 10, 3, 9),
  (1, 10, 3, 12),
  (1, 10, 3, 15),
  (1, 10, 4, 5),
  (1, 10, 4, 7),
  (1, 10, 4, 9),
  (1, 10, 4, 11),
  (1, 10, 4, 13)
]

def keysAtPart19 : Array (Key) := #[
  (1, 10, 4, 15),
  (1, 10, 5, 9),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 5, 15),
  (1, 10, 6, 9),
  (1, 10, 6, 15),
  (1, 10, 7, 9),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 7, 15),
  (1, 10, 8, 9),
  (1, 10, 8, 15),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 9, 14),
  (1, 10, 11, 12),
  (1, 10, 11, 13)
]

def keysAtPart20 : Array (Key) := #[
  (1, 10, 11, 15),
  (1, 10, 12, 13),
  (1, 10, 12, 15),
  (1, 10, 13, 15),
  (1, 10, 14, 15),
  (1, 14, 0, 1),
  (1, 14, 0, 3),
  (1, 14, 0, 5),
  (1, 14, 0, 10),
  (1, 14, 0, 12),
  (1, 14, 0, 13),
  (1, 14, 0, 16),
  (1, 14, 1, 2),
  (1, 14, 1, 4),
  (1, 14, 1, 9),
  (1, 14, 1, 10),
  (1, 14, 1, 11),
  (1, 14, 1, 12),
  (1, 14, 1, 15),
  (1, 14, 1, 16)
]

def keysAtPart21 : Array (Key) := #[
  (1, 14, 2, 3),
  (1, 14, 2, 5),
  (1, 14, 2, 10),
  (1, 14, 2, 13),
  (1, 14, 2, 16),
  (1, 14, 3, 4),
  (1, 14, 3, 9),
  (1, 14, 3, 10),
  (1, 14, 3, 11),
  (1, 14, 3, 12),
  (1, 14, 3, 15),
  (1, 14, 3, 16),
  (1, 14, 4, 5),
  (1, 14, 4, 10),
  (1, 14, 4, 13),
  (1, 14, 4, 16),
  (1, 14, 5, 9),
  (1, 14, 5, 10),
  (1, 14, 5, 11),
  (1, 14, 5, 12)
]

def keysAtPart22 : Array (Key) := #[
  (1, 14, 5, 15),
  (1, 14, 5, 16),
  (1, 14, 9, 10),
  (1, 14, 9, 12),
  (1, 14, 9, 13),
  (1, 14, 9, 16),
  (1, 14, 10, 11),
  (1, 14, 10, 15),
  (1, 14, 11, 13),
  (1, 14, 11, 16),
  (1, 14, 12, 13),
  (1, 14, 12, 15),
  (1, 14, 13, 15),
  (1, 14, 15, 16),
  (1, 16, 2, 5),
  (1, 16, 2, 7),
  (1, 16, 2, 9),
  (1, 16, 2, 13),
  (1, 16, 2, 15),
  (1, 16, 3, 5)
]

def keysAtPart23 : Array (Key) := #[
  (1, 16, 3, 7),
  (1, 16, 3, 9),
  (1, 16, 3, 13),
  (1, 16, 3, 15),
  (1, 16, 4, 5),
  (1, 16, 4, 7),
  (1, 16, 4, 9),
  (1, 16, 4, 13),
  (1, 16, 4, 15),
  (1, 16, 5, 6),
  (1, 16, 5, 8),
  (1, 16, 5, 11),
  (1, 16, 5, 12),
  (1, 16, 5, 13),
  (1, 16, 5, 14),
  (1, 16, 6, 7),
  (1, 16, 6, 9),
  (1, 16, 6, 13),
  (1, 16, 6, 15),
  (1, 16, 7, 8)
]

def keysAtPart24 : Array (Key) := #[
  (1, 16, 7, 11),
  (1, 16, 7, 12),
  (1, 16, 7, 13),
  (1, 16, 7, 14),
  (1, 16, 8, 9),
  (1, 16, 8, 13),
  (1, 16, 8, 15),
  (1, 16, 9, 11),
  (1, 16, 9, 12),
  (1, 16, 9, 13),
  (1, 16, 9, 14),
  (1, 16, 11, 12),
  (1, 16, 11, 13),
  (1, 16, 11, 15),
  (1, 16, 12, 13),
  (1, 16, 12, 15),
  (1, 16, 13, 14),
  (1, 16, 13, 15),
  (1, 16, 14, 15),
  (2, 95738, 0, 0)
]

def keysAtPart25 : Array (Key) := #[
  (2, 93546, 0, 0),
  (2, 91562, 0, 0),
  (2, 79274, 0, 0),
  (2, 76906, 0, 0),
  (2, 8216, 0, 0),
  (2, 87386, 0, 0),
  (2, 77082, 0, 0),
  (2, 75802, 0, 0),
  (2, 10346, 0, 0),
  (2, 28010, 0, 0),
  (2, 30044, 0, 0),
  (2, 10266, 0, 0),
  (2, 26973, 0, 0),
  (2, 27997, 0, 0),
  (2, 89439, 0, 0),
  (2, 81183, 0, 0),
  (2, 76971, 0, 0),
  (2, 24824, 0, 0),
  (2, 76458, 0, 0),
  (2, 79018, 0, 0)
]

def keysAtPart26 : Array (Key) := #[
  (2, 95594, 0, 0),
  (2, 24682, 0, 0),
  (2, 79210, 0, 0),
  (2, 95740, 0, 0),
  (2, 15101, 0, 0),
  (2, 75178, 0, 0),
  (2, 94698, 0, 0),
  (2, 94314, 0, 0),
  (2, 95338, 0, 0),
  (2, 81087, 0, 0),
  (2, 81071, 0, 0),
  (2, 12477, 0, 0),
  (2, 81439, 0, 0),
  (2, 29020, 0, 0),
  (2, 10429, 0, 0),
  (2, 10941, 0, 0),
  (2, 93692, 0, 0),
  (2, 14367, 0, 0),
  (2, 87388, 0, 0),
  (2, 26088, 0, 0)
]

def keysAtPart27 : Array (Key) := #[
  (2, 96639, 0, 0),
  (2, 30045, 0, 0),
  (2, 27996, 0, 0),
  (2, 93532, 0, 0),
  (2, 13053, 0, 0),
  (2, 85340, 0, 0),
  (2, 91480, 0, 0),
  (2, 78874, 0, 0),
  (2, 26104, 0, 0),
  (2, 22879, 0, 0),
  (2, 19804, 0, 0),
  (2, 12461, 0, 0),
  (2, 75947, 0, 0),
  (2, 21852, 0, 0),
  (2, 10925, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 280 then (if i < 140 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 100 then (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)) else (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)))) else (if i < 200 then (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))) else (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0))))) else (if i < 420 then (if i < 340 then (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0))) else (if i < 380 then (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0)) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0)))) else (if i < 480 then (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0))) else (if i < 520 then (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else keysAtPart25[i-500]?.getD (3,0,0,0)) else (if i < 540 then keysAtPart26[i-520]?.getD (3,0,0,0) else keysAtPart27[i-540]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(15, 43), (24, 45), (30, 47), (36, 49), (42, 51), (50, 55), (53, 59), (54, 61), (55, 63), (56, 67), (523, 0)],
  [(219, 239), (232, 243), (238, 247), (243, 251), (247, 257), (252, 261), (253, 267), (519, 0)],
  [(556, 259), (518, 336), (308, 309), (321, 313), (349, 329), (356, 339), (514, 0)],
  [(107, 139), (121, 143), (130, 153), (131, 157), (132, 159), (133, 163), (134, 165), (135, 169), (500, 0)],
  [(558, 151), (327, 315), (344, 323), (353, 333), (515, 0)],
  [(558, 151), (260, 273), (267, 275), (270, 277), (276, 279), (279, 281), (286, 295), (287, 297), (288, 299), (289, 305), (532, 0)],
  [(556, 259), (535, 52), (41, 51), (48, 63), (512, 0)],
  [(561, 34), (4, 51), (8, 63), (533, 0)],
  [(556, 259), (562, 46), (2, 35), (29, 53), (535, 0)],
  [(563, 44), (1, 35), (20, 47), (21, 51), (26, 63), (512, 0)],
  [(555, 57), (564, 60), (32, 47), (43, 51), (52, 55), (58, 63), (59, 67), (538, 0)],
  [(3, 35), (12, 43), (28, 47), (33, 51), (36, 57), (38, 61), (39, 63), (512, 0)],
  [(558, 151), (455, 549), (460, 551), (465, 553), (481, 569), (537, 0)],
  [(558, 151), (567, 559), (538, 554), (454, 549), (459, 551), (464, 553), (472, 569), (537, 0)],
  [(457, 549), (462, 551), (467, 553), (477, 557), (485, 561), (492, 567), (494, 569), (496, 573), (549, 0)],
  [(458, 549), (463, 551), (468, 553), (478, 557), (486, 561), (493, 567), (495, 569), (498, 573), (549, 0)],
  [(456, 549), (461, 551), (466, 553), (476, 557), (484, 561), (487, 567), (488, 569), (490, 573), (549, 0)],
  [(556, 259), (6, 35), (15, 43), (24, 45), (30, 47), (36, 49), (45, 53), (53, 59), (54, 61), (544, 0)],
  [(14, 43), (22, 45), (29, 47), (34, 49), (41, 51), (44, 55), (45, 57), (47, 61), (48, 63), (49, 67), (536, 0)],
  [(556, 259), (9, 35), (27, 45), (554, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(21, 51), (23, 55), (26, 63), (543, 0)],
  [(556, 259), (573, 53), (574, 67), (575, 45), (535, 34), (4, 51), (5, 55), (8, 63), (536, 0)],
  [(576, 48), (33, 51), (35, 55), (39, 63), (40, 67), (543, 0)],
  [(556, 259), (2, 35), (20, 45), (28, 49), (29, 53), (30, 57), (31, 59), (535, 262), (531, 256), (249, 0)],
  [(221, 239), (234, 243), (240, 247), (245, 251), (249, 257), (254, 261), (257, 267), (519, 0)],
  [(357, 345), (358, 349), (509, 0)],
  [(580, 343), (510, 350), (365, 345), (375, 349), (509, 0)],
  [(558, 151), (581, 354), (359, 343), (366, 345), (376, 349), (539, 0)],
  [(362, 343), (383, 351), (390, 355), (396, 359), (399, 363), (403, 371), (510, 0)],
  [(65, 71), (75, 81), (84, 85), (87, 89), (93, 93), (94, 97), (95, 101), (505, 0)],
  [(558, 151), (584, 95), (98, 137), (106, 139), (117, 141), (122, 153), (123, 155), (124, 157), (125, 159), (126, 161), (127, 165), (128, 167), (129, 169), (504, 0)],
  [(558, 151), (584, 95), (102, 137), (113, 139), (119, 141), (139, 153), (144, 155), (148, 157), (153, 159), (157, 161), (160, 165), (161, 167), (162, 169), (504, 0)],
  [(585, 143), (586, 163), (582, 364), (361, 343), (382, 351), (389, 355), (510, 0)],
  [(585, 143), (586, 163), (587, 362), (368, 345), (378, 349), (388, 355), (398, 365), (509, 0)],
  [(558, 151), (263, 273), (269, 275), (274, 277), (278, 279), (284, 281), (295, 295), (297, 297), (298, 299), (299, 305), (532, 0)],
  [(558, 151), (261, 273), (268, 275), (271, 277), (277, 279), (280, 281), (290, 295), (291, 297), (292, 299), (293, 305), (532, 0)],
  [(585, 143), (586, 163), (583, 367), (588, 370), (500, 168), (363, 343), (370, 345), (374, 347), (380, 349), (384, 351), (386, 353), (393, 357), (400, 363), (404, 369), (165, 167), (589, 303), (590, 287), (540, 0)],
  [(363, 343), (370, 345), (374, 347), (380, 349), (384, 351), (386, 353), (393, 357), (400, 363), (402, 365), (403, 367), (404, 369), (540, 0)],
  [(585, 143), (586, 163), (591, 58), (500, 168), (53, 57), (165, 167), (542, 370), (589, 303), (590, 287), (592, 0)],
  [(558, 151), (584, 95), (507, 90), (547, 92), (90, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(216, 239), (224, 243), (225, 247), (226, 251), (227, 257), (228, 261), (229, 267), (519, 0)],
  [(556, 259), (595, 241), (524, 270), (223, 239), (236, 243), (241, 247), (246, 251), (251, 257), (256, 261), (519, 0)],
  [(556, 259), (579, 263), (584, 95), (595, 241), (71, 79), (76, 81), (82, 83), (96, 97), (517, 0)],
  [(558, 151), (584, 95), (62, 71), (77, 85), (78, 89), (79, 91), (82, 101), (506, 0)],
  [(558, 151), (584, 95), (594, 88), (507, 90), (86, 0)],
  [(556, 259), (579, 263), (584, 95), (585, 143), (586, 163), (595, 241), (588, 54), (500, 168), (5, 35), (23, 45), (35, 49), (44, 53), (50, 57), (104, 137), (120, 141), (145, 155), (159, 161), (596, 266), (598, 83), (222, 239), (235, 243), (250, 257), (255, 261), (258, 271), (597, 101), (599, 70), (60, 79), (61, 81), (66, 97), (517, 0)],
  [(585, 143), (586, 163), (115, 139), (141, 153), (150, 157), (155, 159), (163, 165), (165, 169), (500, 0)],
  [(222, 239), (235, 243), (250, 257), (255, 261), (258, 271), (597, 0)],
  [(597, 270), (602, 267), (241, 247), (246, 251), (519, 0)],
  [(556, 259), (579, 263), (360, 343), (372, 347), (381, 351), (387, 355), (394, 363), (396, 367), (552, 0)],
  [(556, 259), (595, 241), (4, 35), (13, 43), (21, 45), (33, 49), (531, 0)],
  [(556, 259), (595, 241), (601, 167), (605, 51), (589, 303), (590, 287), (592, 371), (600, 62), (8, 35), (26, 45), (39, 49), (531, 0)],
  [(556, 259), (579, 263), (595, 241), (606, 58), (572, 57), (7, 35), (25, 45), (37, 49), (534, 0)],
  [(556, 259), (595, 241), (607, 42), (0, 35), (10, 45), (12, 49), (16, 59), (551, 0)],
  [(558, 151), (585, 143), (586, 163), (369, 345), (379, 349), (401, 365), (403, 371), (539, 0)],
  [(558, 151), (585, 143), (586, 163), (366, 345), (376, 349), (389, 365), (391, 371), (539, 0)],
  [(556, 259), (558, 151), (579, 263), (585, 143), (586, 163), (601, 167), (604, 359), (589, 303), (590, 287), (609, 367), (610, 355), (592, 371), (552, 346), (364, 345), (371, 349), (373, 365), (539, 0)],
  [(585, 143), (586, 163), (368, 345), (378, 349), (388, 355), (398, 365), (400, 371), (509, 0)],
  [(584, 95), (585, 143), (586, 163), (601, 167), (604, 359), (589, 303), (590, 287), (612, 363), (592, 371), (580, 343), (548, 344), (611, 350), (365, 0)],
  [(359, 343), (387, 359), (388, 363), (610, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(17, 43), (32, 47), (43, 51), (52, 55), (58, 63), (550, 0)],
  [(595, 241), (11, 43), (32, 61), (578, 0)],
  [(608, 270), (612, 363), (236, 243), (611, 0)],
  [(601, 167), (614, 355), (589, 303), (590, 287), (593, 54), (592, 371), (51, 59), (600, 0)],
  [(556, 259), (579, 263), (595, 241), (8, 35), (18, 43), (26, 45), (39, 49), (48, 53), (55, 57), (58, 61), (535, 0)],
  [(556, 259), (579, 263), (595, 241), (617, 256), (251, 271), (572, 57), (619, 63), (618, 50), (4, 35), (21, 45), (33, 49), (41, 53), (535, 0)],
  [(233, 243), (248, 257), (614, 355), (613, 0)],
  [(612, 363), (611, 242), (236, 271), (608, 46), (616, 0)],
  [(556, 259), (579, 263), (595, 241), (622, 256), (251, 271), (572, 57), (616, 47), (620, 42), (0, 35), (10, 45), (12, 49), (14, 53), (554, 0)],
  [(54, 57), (615, 0)],
  [(584, 95), (601, 167), (612, 363), (614, 355), (621, 261), (589, 303), (590, 287), (609, 367), (592, 371), (548, 344), (365, 351), (623, 60), (624, 0)],
  [(217, 239), (230, 243), (237, 257), (239, 261), (603, 0)],
  [(218, 239), (231, 243), (242, 257), (603, 0)],
  [(601, 167), (360, 343), (367, 345), (372, 347), (377, 349), (381, 351), (385, 353), (392, 357), (394, 363), (395, 365), (396, 367), (397, 369), (589, 303), (590, 287), (540, 0)],
  [(17, 43), (32, 47), (43, 51), (52, 55), (57, 59), (58, 63), (553, 0)],
  [(556, 259), (579, 263), (595, 241), (7, 35), (16, 43), (25, 45), (37, 49), (46, 53), (53, 57), (57, 61), (535, 0)],
  [(14, 43), (29, 47), (41, 51), (44, 55), (46, 59), (48, 63), (553, 0)],
  [(556, 259), (579, 263), (595, 241), (4, 35), (13, 43), (21, 45), (33, 49), (41, 53), (42, 57), (43, 61), (535, 0)],
  [(556, 259), (579, 263), (595, 241), (601, 167), (614, 355), (628, 359), (589, 303), (590, 287), (612, 363), (625, 364), (592, 371), (609, 367), (382, 351), (629, 61), (631, 53), (622, 256), (251, 271), (572, 57), (616, 47), (619, 63), (630, 59), (632, 51), (600, 42), (0, 35), (10, 45), (12, 49), (554, 0)],
  [(585, 143), (586, 163), (357, 345), (358, 349), (359, 355), (360, 359), (361, 365), (363, 371), (509, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(244, 261), (627, 0)],
  [(556, 259), (579, 263), (614, 355), (628, 359), (634, 343), (71, 79), (76, 81), (85, 85), (89, 89), (96, 97), (602, 267), (626, 247), (635, 251), (612, 363), (625, 364), (633, 260), (609, 367), (373, 347), (382, 351), (233, 243), (248, 257), (552, 0)],
  [(556, 259), (579, 263), (361, 343), (373, 347), (382, 351), (389, 355), (398, 363), (401, 367), (552, 0)],
  [(556, 259), (579, 263), (584, 95), (233, 243), (239, 247), (248, 257), (637, 365), (548, 344), (364, 347), (365, 351), (366, 355), (369, 367), (552, 0)],
  [(556, 259), (579, 263), (595, 241), (0, 35), (10, 45), (12, 49), (14, 53), (15, 57), (17, 61), (554, 0)],
  [(217, 239), (230, 243), (237, 257), (239, 261), (603, 0)],
  [(322, 317), (323, 321), (326, 333), (530, 0)],
  [(601, 167), (641, 315), (559, 335), (514, 322), (330, 317), (338, 321), (343, 333), (529, 0)],
  [(558, 151), (584, 95), (601, 167), (60, 71), (68, 85), (69, 89), (70, 91), (71, 101), (506, 0)],
  [(558, 151), (584, 95), (601, 167), (643, 79), (506, 90), (74, 81), (79, 83), (90, 93), (91, 97), (499, 0)],
  [(556, 259), (579, 263), (584, 95), (595, 241), (60, 79), (61, 81), (62, 83), (66, 97), (517, 0)],
  [(62, 71), (72, 81), (77, 85), (78, 89), (80, 93), (81, 97), (82, 101), (505, 0)],
  [(585, 143), (586, 163), (112, 139), (138, 153), (147, 157), (152, 159), (158, 165), (159, 169), (500, 0)],
  [(585, 143), (586, 163), (97, 139), (99, 153), (100, 157), (101, 159), (103, 165), (104, 169), (500, 0)],
  [(585, 143), (586, 163), (601, 167), (646, 83), (647, 161), (648, 137), (628, 359), (589, 303), (590, 287), (520, 168), (592, 371), (120, 141), (145, 155), (156, 159), (643, 79), (612, 363), (634, 343), (636, 101), (594, 70), (61, 81), (66, 97), (633, 260), (638, 0)],
  [(556, 259), (579, 263), (584, 95), (595, 241), (646, 83), (222, 239), (235, 243), (250, 257), (255, 261), (258, 271), (517, 0)],
  [(556, 259), (579, 263), (584, 95), (595, 241), (646, 83), (218, 239), (231, 243), (242, 257), (244, 261), (246, 271), (517, 0)],
  [(556, 259), (579, 263), (584, 95), (585, 143), (586, 163), (595, 241), (601, 167), (646, 83), (647, 161), (648, 137), (628, 359), (589, 303), (590, 287), (520, 168), (592, 371), (120, 141), (145, 155), (156, 159), (643, 79), (612, 363), (634, 343), (636, 101), (594, 70), (61, 81), (66, 97), (650, 267), (651, 251), (638, 261), (649, 246), (217, 239), (230, 243), (237, 257), (241, 271), (517, 0)],
  [(223, 239), (236, 243), (241, 247), (246, 251), (251, 257), (256, 261), (258, 267), (519, 0)],
  [(556, 259), (579, 263), (595, 241), (653, 271), (8, 35), (18, 43), (26, 45), (39, 49), (55, 57), (58, 61), (534, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(556, 259), (579, 263), (595, 241), (653, 271), (2, 35), (11, 43), (20, 45), (28, 49), (29, 53), (30, 57), (32, 61), (535, 0)],
  [(454, 549), (459, 551), (464, 553), (469, 557), (470, 561), (474, 573), (549, 0)],
  [(166, 207), (167, 211), (168, 215), (169, 221), (170, 225), (171, 231), (172, 237), (501, 0)],
  [(601, 167), (647, 161), (648, 137), (120, 141), (142, 153), (145, 155), (151, 157), (156, 159), (164, 165), (599, 0)],
  [(177, 207), (189, 211), (199, 215), (204, 221), (210, 225), (213, 231), (215, 237), (501, 0)],
  [(558, 151), (584, 95), (601, 167), (647, 161), (648, 137), (511, 90), (599, 100), (92, 0)],
  [(579, 263), (317, 319), (318, 323), (557, 0)],
  [(579, 263), (304, 309), (318, 313), (330, 317), (338, 321), (341, 329), (343, 333), (345, 339), (516, 0)],
  [(312, 311), (324, 315), (334, 319), (346, 331), (348, 335), (541, 0)],
  [(558, 151), (601, 167), (541, 318), (663, 329), (337, 339), (515, 0)],
  [(579, 263), (339, 321), (352, 339), (516, 0)],
  [(311, 311), (323, 315), (340, 335), (664, 0)],
  [(579, 263), (653, 271), (654, 63), (655, 47), (662, 323), (630, 59), (632, 51), (663, 329), (665, 331), (666, 321), (516, 338), (315, 311), (328, 315), (355, 335), (664, 0)],
  [(667, 332), (314, 311), (336, 319), (347, 329), (350, 331), (354, 339), (642, 0)],
  [(300, 311), (301, 313), (302, 315), (303, 319), (304, 323), (305, 331), (306, 333), (307, 335), (541, 0)],
  [(653, 271), (654, 63), (655, 47), (630, 59), (632, 51), (669, 309), (668, 316), (310, 311), (329, 319), (331, 329), (333, 339), (642, 0)],
  [(670, 312), (309, 311), (316, 315), (320, 335), (661, 0)],
  [(579, 263), (595, 241), (653, 271), (305, 309), (313, 311), (319, 313), (325, 315), (332, 317), (335, 319), (339, 321), (342, 323), (346, 329), (350, 333), (351, 335), (352, 339), (655, 47), (619, 63), (632, 51), (513, 56), (572, 260), (233, 243), (248, 257), (516, 0)],
  [(653, 271), (217, 239), (230, 243), (237, 257), (239, 261), (645, 0)],
  [(558, 151), (601, 167), (456, 549), (461, 551), (466, 553), (487, 567), (488, 569), (489, 571), (537, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(556, 259), (595, 241), (601, 167), (653, 271), (655, 47), (674, 563), (619, 63), (630, 59), (632, 51), (639, 43), (555, 57), (568, 66), (9, 35), (27, 45), (40, 49), (49, 53), (524, 0)],
  [(558, 151), (601, 167), (675, 574), (458, 549), (463, 551), (468, 553), (495, 569), (537, 0)],
  [(579, 263), (595, 241), (653, 271), (655, 47), (674, 563), (676, 566), (639, 43), (471, 555), (480, 559), (491, 569), (493, 575), (577, 56), (6, 35), (572, 260), (672, 331), (220, 239), (233, 243), (248, 257), (671, 0)],
  [(556, 259), (595, 241), (653, 271), (655, 47), (677, 54), (630, 59), (639, 43), (5, 35), (23, 45), (35, 49), (44, 53), (50, 57), (524, 0)],
  [(471, 555), (480, 559), (487, 563), (491, 569), (492, 571), (493, 575), (545, 0)],
  [(558, 151), (601, 167), (653, 271), (674, 563), (655, 47), (678, 60), (619, 63), (630, 59), (632, 51), (639, 43), (52, 55), (54, 57), (59, 67), (679, 567), (568, 574), (458, 549), (463, 551), (468, 553), (495, 569), (537, 0)],
  [(584, 95), (647, 161), (648, 137), (105, 141), (108, 153), (109, 155), (110, 157), (111, 159), (114, 165), (116, 169), (643, 79), (660, 70), (674, 563), (61, 81), (63, 85), (64, 89), (66, 97), (67, 101), (673, 247), (650, 267), (651, 251), (680, 570), (457, 549), (473, 555), (482, 559), (492, 567), (494, 569), (497, 575), (546, 0)],
  [(585, 143), (586, 163), (657, 205), (659, 235), (681, 139), (182, 209), (194, 213), (203, 221), (206, 223), (209, 225), (211, 229), (214, 237), (508, 0)],
  [(176, 207), (188, 211), (198, 215), (202, 221), (208, 225), (211, 231), (212, 237), (501, 0)],
  [(585, 143), (586, 163), (657, 205), (659, 235), (681, 139), (683, 229), (179, 209), (191, 213), (196, 221), (197, 223), (503, 0)],
  [(175, 207), (186, 211), (197, 215), (200, 221), (205, 225), (206, 231), (207, 237), (501, 0)],
  [(585, 143), (586, 163), (647, 161), (681, 139), (137, 153), (146, 157), (154, 165), (156, 169), (520, 0)],
  [(585, 143), (586, 163), (657, 205), (659, 235), (681, 139), (683, 229), (685, 223), (686, 159), (178, 209), (184, 213), (185, 221), (187, 225), (190, 237), (508, 0)],
  [(687, 211), (173, 207), (179, 215), (180, 221), (181, 225), (182, 231), (183, 237), (501, 0)],
  [(558, 151), (585, 143), (586, 163), (647, 161), (681, 139), (264, 273), (275, 277), (285, 281), (296, 295), (299, 303), (526, 0)],
  [(653, 271), (569, 571), (570, 575), (571, 563), (655, 47), (619, 63), (630, 59), (632, 51), (639, 43), (533, 60), (52, 55), (54, 57), (59, 67), (679, 567), (656, 555), (538, 558), (455, 549), (460, 551), (465, 553), (475, 557), (479, 561), (483, 573), (549, 0)],
  [(579, 263), (595, 241), (653, 271), (259, 273), (266, 275), (279, 283), (280, 287), (281, 295), (282, 297), (283, 299), (284, 303), (285, 305), (630, 59), (639, 43), (566, 49), (569, 571), (570, 575), (571, 563), (690, 568), (472, 555), (481, 559), (491, 567), (565, 0)],
  [(558, 151), (585, 143), (586, 163), (601, 167), (647, 161), (653, 271), (681, 139), (655, 47), (691, 281), (689, 305), (560, 283), (589, 303), (590, 287), (619, 63), (630, 59), (632, 51), (639, 43), (526, 276), (265, 275), (272, 297), (273, 299), (533, 60), (569, 571), (570, 575), (571, 563), (690, 568), (52, 55), (59, 67), (481, 559), (491, 567), (538, 0)],
  [(556, 259), (579, 263), (595, 241), (653, 271), (9, 35), (19, 43), (27, 45), (40, 49), (49, 53), (56, 57), (59, 61), (535, 0)],
  [(556, 259), (595, 241), (653, 271), (472, 555), (481, 559), (488, 563), (491, 567), (494, 571), (495, 575), (538, 54), (555, 57), (5, 35), (23, 45), (35, 49), (44, 53), (52, 61), (524, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(262, 273), (294, 295), (692, 0)],
  [(455, 549), (460, 551), (465, 553), (475, 557), (479, 561), (480, 567), (481, 569), (483, 573), (549, 0)],
  [(579, 263), (595, 241), (653, 271), (555, 57), (655, 47), (693, 67), (619, 63), (630, 59), (632, 51), (639, 43), (538, 54), (694, 569), (52, 61), (577, 0)],
  [(17, 43), (32, 47), (43, 51), (52, 55), (54, 57), (58, 63), (59, 67), (679, 0)],
  [(579, 263), (595, 241), (601, 167), (653, 271), (655, 47), (693, 67), (689, 305), (695, 299), (560, 283), (589, 303), (590, 287), (619, 63), (630, 59), (632, 51), (639, 43), (696, 559), (694, 569), (697, 566), (698, 61), (577, 56), (6, 35), (50, 55), (572, 260), (672, 331), (220, 239), (233, 243), (248, 257), (671, 0)],
  [(558, 151), (585, 143), (586, 163), (647, 161), (681, 139), (262, 273), (273, 277), (283, 281), (294, 295), (298, 303), (526, 0)],
  [(558, 151), (584, 95), (601, 167), (647, 161), (648, 137), (686, 159), (644, 84), (547, 92), (83, 0)],
  [(556, 259), (579, 263), (584, 95), (595, 241), (646, 83), (647, 161), (648, 137), (653, 271), (218, 239), (231, 243), (242, 257), (244, 261), (643, 79), (597, 101), (645, 71), (701, 88), (73, 81), (88, 97), (517, 0)],
  [(556, 259), (579, 263), (584, 95), (595, 241), (646, 83), (647, 161), (648, 137), (653, 271), (217, 239), (230, 243), (237, 257), (239, 261), (640, 101), (673, 71), (643, 79), (701, 88), (73, 81), (88, 97), (517, 0)],
  [(471, 567), (472, 569), (656, 0)],
  [(556, 259), (579, 263), (584, 95), (595, 241), (601, 167), (646, 83), (647, 161), (648, 137), (653, 271), (118, 141), (136, 153), (143, 155), (149, 165), (151, 169), (560, 283), (589, 303), (590, 287), (643, 79), (702, 251), (703, 247), (689, 305), (700, 299), (569, 571), (570, 575), (571, 563), (704, 555), (699, 266), (222, 239), (235, 243), (250, 257), (255, 261), (602, 101), (645, 71), (701, 88), (73, 81), (88, 97), (517, 0)],
  [(585, 143), (586, 163), (646, 83), (681, 139), (686, 159), (705, 157), (500, 168), (636, 101), (658, 70), (63, 85), (64, 89), (652, 0)],
  [(585, 143), (586, 163), (657, 205), (659, 235), (681, 139), (683, 229), (685, 223), (686, 159), (687, 211), (688, 209), (705, 157), (682, 231), (503, 212), (684, 215), (174, 207), (193, 225), (195, 237), (501, 0)],
  [(585, 143), (586, 163), (681, 139), (405, 477), (412, 481), (413, 485), (414, 495), (415, 497), (416, 499), (417, 501), (418, 507), (419, 509), (521, 0)],
  [(405, 479), (406, 483), (407, 487), (408, 497), (409, 501), (410, 503), (411, 509), (502, 0)],
  [(585, 143), (586, 163), (681, 139), (709, 477), (421, 481), (432, 485), (436, 495), (437, 497), (438, 499), (439, 501), (440, 507), (441, 509), (521, 0)],
  [(418, 479), (430, 483), (440, 487), (447, 497), (451, 501), (452, 503), (453, 509), (502, 0)],
  [(585, 143), (586, 163), (681, 139), (709, 477), (711, 507), (420, 481), (425, 485), (426, 495), (427, 497), (428, 499), (429, 501), (431, 509), (521, 0)],
  [(585, 143), (586, 163), (681, 139), (709, 477), (711, 507), (708, 479), (710, 487), (712, 483), (502, 502), (423, 481), (434, 485), (444, 495), (448, 499), (521, 0)],
  [(585, 143), (586, 163), (647, 161), (657, 205), (659, 235), (681, 139), (685, 223), (688, 209), (705, 157), (140, 153), (164, 169), (707, 220), (192, 213), (201, 227), (522, 0)]
]

def hintsAtPart8 : Array (List (ℕ × ℕ)) := #[
  [(601, 167), (646, 83), (647, 161), (648, 137), (681, 139), (686, 159), (705, 157), (714, 165), (120, 141), (142, 153), (145, 155), (636, 101), (706, 260), (702, 251), (703, 247), (599, 70), (255, 267), (63, 85), (64, 89), (649, 0)],
  [(585, 143), (586, 163), (647, 161), (681, 139), (705, 157), (709, 477), (711, 507), (714, 165), (715, 169), (422, 481), (433, 485), (442, 495), (446, 499), (528, 0)],
  [(714, 165), (716, 497), (443, 501), (445, 509), (713, 0)],
  [(714, 165), (716, 497), (708, 479), (710, 487), (712, 483), (713, 500), (525, 502), (450, 0)],
  [(585, 143), (586, 163), (647, 161), (681, 139), (709, 477), (711, 507), (714, 165), (715, 169), (716, 497), (717, 495), (718, 508), (424, 481), (435, 485), (449, 499), (527, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 635 then (if i < 595 then (if i < 575 then hintsAtPart0[i-555]?.getD [] else hintsAtPart1[i-575]?.getD []) else (if i < 615 then hintsAtPart2[i-595]?.getD [] else hintsAtPart3[i-615]?.getD [])) else (if i < 675 then (if i < 655 then hintsAtPart4[i-635]?.getD [] else hintsAtPart5[i-655]?.getD []) else (if i < 695 then hintsAtPart6[i-675]?.getD [] else (if i < 715 then hintsAtPart7[i-695]?.getD [] else hintsAtPart8[i-715]?.getD []))))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (555+i)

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
theorem allSeedsChunk544 : (List.range' 544 11).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 555) : testSeed i = true := by
  have partition : List.range 555 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 11) := by decide +kernel
  have all : (List.range 555).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544]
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
theorem allRupChunk156 : (List.range' 156 9).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 165) : testRup i = true := by
  have partition : List.range 165 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 12) ++ (List.range' 156 9) := by decide +kernel
  have all : (List.range 165).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144, allRupChunk156]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 555 719 allSeeds
  · intro j lo hi
    have check := allRup (j-555) (by omega)
    have e : 555+(j-555) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29279_aux

theorem PEqualNP.Outside.L_lib_29279 :
    let N : List (List ℕ) := [[11, 12], [2, 3], [3, 4], [4, 13], [5, 6], [6, 7], [7, 14], [8, 15], [9, 10], [0, 10], [0, 16], [1, 2, 12], [1, 2], [4, 5], [7, 8], [8, 9], [0, 1]]
    ∀ M : List (List ℕ), M.length = 17 →
      (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 15 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29279_aux.verified M hM
