import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29810_aux
def base : List (List ℕ) := [[1, 5], [2, 10], [4, 11], [0, 7], [6, 12], [1, 2], [0, 3], [0, 8], [5, 9], [0, 5], [2, 4], [4, 6], [6, 13], [3, 6]]
def n : ℕ := 14
def s : ℕ := 3
def t : ℕ := 5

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
  [5, 13],
  [5, 15],
  [5, 17],
  [5, 19],
  [5, 21],
  [5, 23],
  [5, 25],
  [5, 27],
  [9, 13],
  [9, 15],
  [9, 17],
  [9, 23],
  [13, 15],
  [13, 17],
  [13, 19],
  [13, 21],
  [13, 23],
  [13, 25],
  [13, 27]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [15, 21],
  [15, 23],
  [15, 25],
  [15, 27],
  [17, 21],
  [17, 23],
  [17, 25],
  [17, 27],
  [19, 23],
  [21, 23],
  [23, 25],
  [23, 27],
  [29, 43],
  [35, 39],
  [35, 43],
  [35, 51],
  [37, 39],
  [37, 41],
  [37, 43],
  [37, 47]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [37, 51],
  [39, 41],
  [39, 43],
  [39, 45],
  [39, 47],
  [39, 51],
  [39, 53],
  [39, 55],
  [41, 43],
  [41, 45],
  [41, 47],
  [41, 51],
  [41, 53],
  [41, 55],
  [43, 47],
  [43, 51],
  [43, 53],
  [43, 55],
  [45, 51],
  [47, 51]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [51, 53],
  [51, 55],
  [57, 67],
  [57, 77],
  [59, 63],
  [59, 71],
  [59, 73],
  [59, 75],
  [59, 77],
  [59, 81],
  [59, 83],
  [63, 67],
  [63, 69],
  [63, 77],
  [67, 71],
  [67, 81],
  [67, 83],
  [69, 71],
  [69, 73],
  [69, 75]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [69, 77],
  [69, 81],
  [69, 83],
  [71, 77],
  [73, 77],
  [75, 77],
  [77, 81],
  [77, 83],
  [113, 117],
  [113, 119],
  [113, 123],
  [113, 127],
  [113, 129],
  [113, 131],
  [113, 135],
  [113, 139],
  [115, 117],
  [115, 119],
  [115, 127],
  [115, 129]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [115, 131],
  [115, 135],
  [115, 139],
  [117, 119],
  [117, 123],
  [117, 127],
  [117, 129],
  [117, 131],
  [117, 133],
  [117, 139],
  [119, 123],
  [119, 133],
  [119, 135],
  [123, 127],
  [123, 129],
  [123, 131],
  [123, 135],
  [123, 139],
  [127, 133],
  [127, 135]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [129, 133],
  [129, 135],
  [131, 133],
  [131, 135],
  [131, 139],
  [133, 135],
  [133, 139],
  [135, 139],
  [171, 173],
  [171, 177],
  [171, 183],
  [171, 185],
  [171, 187],
  [171, 189],
  [171, 191],
  [171, 193],
  [171, 195],
  [173, 177],
  [173, 189],
  [177, 183]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [177, 185],
  [177, 187],
  [177, 189],
  [177, 191],
  [177, 193],
  [177, 195],
  [183, 187],
  [183, 189],
  [183, 193],
  [183, 195],
  [185, 187],
  [185, 189],
  [185, 193],
  [185, 195],
  [187, 189],
  [187, 191],
  [187, 193],
  [187, 195],
  [189, 191],
  [189, 193]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [189, 195],
  [191, 193],
  [191, 195],
  [193, 195],
  [255, 257],
  [255, 265],
  [255, 275],
  [257, 261],
  [257, 265],
  [257, 273],
  [257, 275],
  [257, 277],
  [257, 279],
  [261, 265],
  [261, 275],
  [265, 273],
  [265, 275],
  [265, 277],
  [265, 279],
  [273, 275]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [275, 277],
  [275, 279],
  [281, 287],
  [281, 293],
  [281, 295],
  [281, 297],
  [281, 299],
  [281, 303],
  [281, 305],
  [281, 307],
  [287, 291],
  [287, 293],
  [287, 303],
  [287, 305],
  [287, 307],
  [291, 293],
  [291, 295],
  [291, 297],
  [291, 299],
  [291, 303]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [291, 305],
  [291, 307],
  [293, 295],
  [293, 297],
  [293, 299],
  [293, 303],
  [293, 305],
  [293, 307],
  [295, 303],
  [295, 305],
  [295, 307],
  [297, 303],
  [297, 305],
  [297, 307],
  [299, 303],
  [299, 305],
  [299, 307],
  [303, 305],
  [303, 307],
  [305, 307]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [309, 311],
  [309, 313],
  [309, 319],
  [309, 325],
  [309, 327],
  [309, 329],
  [309, 333],
  [309, 335],
  [311, 313],
  [311, 319],
  [311, 325],
  [311, 327],
  [311, 333],
  [313, 315],
  [313, 323],
  [313, 329],
  [313, 333],
  [313, 335],
  [315, 319],
  [315, 325]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [315, 327],
  [319, 323],
  [319, 329],
  [319, 333],
  [319, 335],
  [323, 325],
  [323, 327],
  [325, 329],
  [325, 333],
  [325, 335],
  [327, 329],
  [327, 333],
  [327, 335],
  [337, 341],
  [337, 343],
  [337, 351],
  [337, 353],
  [337, 355],
  [337, 359],
  [339, 341]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [339, 343],
  [339, 351],
  [339, 353],
  [339, 355],
  [339, 359],
  [341, 343],
  [341, 347],
  [341, 351],
  [341, 353],
  [341, 355],
  [341, 357],
  [341, 359],
  [343, 347],
  [343, 357],
  [343, 359],
  [347, 351],
  [347, 353],
  [347, 355],
  [347, 359],
  [351, 357]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [351, 359],
  [353, 357],
  [353, 359],
  [355, 357],
  [355, 359],
  [357, 359],
  [365, 369],
  [365, 379],
  [365, 381],
  [365, 383],
  [365, 387],
  [367, 369],
  [367, 379],
  [367, 381],
  [367, 383],
  [367, 387],
  [369, 379],
  [369, 381],
  [369, 383],
  [369, 385]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [379, 381],
  [379, 383],
  [379, 385],
  [379, 387],
  [381, 385],
  [381, 387],
  [383, 385],
  [383, 387],
  [385, 387],
  [256, 264, 274],
  [254, 272, 286, 292, 294, 296, 298, 302, 304, 306],
  [62, 68, 70, 72, 74, 76, 80, 82, 254, 256],
  [62, 70, 72, 74, 80, 82, 254, 256, 264, 272],
  [8, 16, 20, 112, 116, 118, 126, 130, 134, 138],
  [4, 12, 22, 176, 182, 184, 186, 188, 192, 194],
  [36, 38, 40, 50, 170, 182, 184, 186, 192, 194],
  [14, 16, 28, 34, 36, 40, 46, 50, 52, 54],
  [254, 260, 272, 276, 278, 368, 378, 380, 382, 386],
  [254, 260, 272, 276, 340, 342, 350, 352, 354, 358],
  [170, 176, 182, 184, 186, 188, 192, 340, 346, 358]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [170, 176, 186, 188, 192, 194],
  [4, 8, 12, 20, 22, 182, 184, 186, 192, 194],
  [4, 8, 16, 18, 20, 22, 24, 26, 364, 378],
  [8, 14, 16, 20, 24, 26, 364, 368, 382, 386],
  [116, 122, 134, 138, 170, 176, 182, 184, 186, 188],
  [116, 122, 134, 170, 176, 182, 184, 186, 188, 194],
  [36, 38, 44, 46, 52, 54, 364, 366, 378, 386],
  [254, 256, 260, 272, 276, 342, 350, 352, 354, 358],
  [34, 36, 42, 44, 46, 52, 54, 254, 264, 274],
  [34, 36, 40, 42, 44, 46, 50, 52, 54, 254],
  [36, 38, 44, 46, 50, 52, 54, 364, 366, 378],
  [4, 8, 20, 22, 112, 118, 126, 128, 130, 138],
  [112, 114, 118, 126, 128, 130, 132, 138, 290, 302],
  [254, 256, 260, 272, 274, 276, 278, 378, 380, 382],
  [170, 176, 182, 188, 192, 194],
  [116, 118, 126, 128, 130, 134, 138, 254, 260, 272],
  [290, 294, 296, 304, 306, 364, 366, 382, 384, 386],
  [4, 12, 20, 22, 176, 182, 184, 186, 192, 194],
  [38, 40, 50, 170, 176, 182, 184, 186, 192, 194],
  [170, 182, 184, 186, 188, 194, 290, 292, 302, 304]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [290, 296, 298, 304, 306, 364, 366, 378, 384, 386],
  [56, 58, 62, 68, 70, 76, 80, 82],
  [254, 264, 272, 286, 294, 296, 298, 302, 304, 306],
  [308, 310, 314, 322, 328, 332, 334],
  [254, 260, 264, 272, 308, 310, 318, 328],
  [256, 260, 264, 280, 290, 292, 308, 312, 318],
  [170, 182, 188, 190, 192, 194, 290, 292, 296, 298, 312, 318, 324, 326],
  [4, 8, 12, 16, 20, 24, 182, 186, 190, 194, 310, 312, 318, 324, 328, 332],
  [8, 12, 20, 22, 58, 66, 68, 76, 172, 182, 184, 186, 192, 194],
  [8, 16, 18, 20, 24, 26, 364, 368, 378, 386],
  [254, 256, 260, 272, 274, 276, 342, 350, 352, 354],
  [254, 264, 272, 274, 286, 294, 296, 298, 304, 306],
  [38, 56, 58, 62, 68, 70, 72, 74, 80, 82],
  [290, 302, 304, 306, 364, 366, 378, 380, 382, 384],
  [112, 114, 122, 132, 254, 264, 272, 276, 286, 294, 296, 298, 302, 306],
  [36, 38, 42, 44, 46, 52, 54, 364, 366, 386],
  [112, 114, 122, 132, 138, 254, 264, 272, 276, 278, 286, 294, 296, 298, 302],
  [36, 38, 40, 44, 46, 52, 54, 170, 182, 190, 312, 318, 324, 326, 328, 332, 334],
  [4, 8, 12, 20, 22, 24, 26, 182, 184, 186],
  [254, 264, 272, 278, 286, 294, 296, 298, 302, 304, 336, 338, 346, 356]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [290, 294, 296, 298, 304, 336, 338, 342, 356, 358],
  [170, 182, 186, 188, 190, 290, 292, 296, 304, 306, 312, 318, 324, 332, 334],
  [170, 182, 184, 186, 188, 290, 292, 302, 304, 306],
  [255],
  [302, 304, 272, 306, 364, 366, 378, 380, 382, 384],
  [183],
  [328, 326, 260, 272, 318, 36, 46, 40, 44, 52, 54, 170, 38, 190, 312, 324, 264, 334],
  [281, 272],
  [291, 272],
  [318, 312, 272, 36, 46, 40, 44, 52, 54, 170, 38, 190, 260, 264, 256, 292],
  [319],
  [191],
  [261],
  [39],
  [313, 272, 264],
  [293, 272, 264],
  [357, 276, 272],
  [359, 298, 272, 278, 356, 286, 302, 304, 296, 294, 264],
  [339, 256, 276, 272],
  [378, 16, 278, 272, 276, 8, 20, 22, 24, 26, 4, 18]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [379, 42, 36, 46, 44, 54, 52],
  [386, 364, 278, 272, 378, 54, 46, 36, 44, 276, 52],
  [13, 364, 386, 368, 382],
  [17, 186, 192, 176, 184, 194, 188],
  [4, 12, 186, 194, 310, 312, 324, 328, 332, 192, 176, 184, 188],
  [379, 26, 14, 20, 24, 16, 8],
  [386, 378, 278, 272, 276, 54, 46, 36, 44, 52],
  [343, 296, 272, 278, 264, 298, 294, 302, 304, 286],
  [304, 302, 272, 338, 278, 264, 276, 378, 380, 366, 364, 382, 384],
  [337, 276, 272],
  [69, 256, 264],
  [378, 50, 46, 36, 52, 44, 54, 278, 272, 276],
  [77],
  [185],
  [15, 186],
  [186, 43, 12],
  [187],
  [257, 386, 378, 368, 382, 380],
  [19, 188, 176, 192, 194],
  [310, 328, 4, 194, 12, 192, 176, 188, 272, 264]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [339, 276, 272],
  [21, 188, 176, 194, 192],
  [113, 272],
  [123, 8, 20, 18, 16],
  [81, 68, 12, 22, 8, 194, 172, 192, 20],
  [58, 68, 22, 12, 8, 194, 172, 192, 20],
  [68, 12, 22, 256, 8, 194, 172, 192, 20],
  [387, 256, 276, 278, 274, 272],
  [381, 24, 20, 26, 16, 18, 8],
  [5, 274, 272, 278, 276, 256],
  [27, 188, 176, 194, 192],
  [12, 22, 256, 8, 194, 192, 176, 188],
  [279],
  [22, 192, 272, 4, 276, 8, 20, 194],
  [23, 274, 256],
  [135, 4, 20, 8, 22],
  [129, 170, 194, 176, 188],
  [123, 4, 20, 8, 22],
  [193, 116, 122, 138, 134],
  [116, 138, 272, 4, 276, 8, 20, 22]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [138, 118, 20, 4, 128, 8, 22, 272, 276],
  [343, 192, 188, 170, 176],
  [347, 274, 256],
  [353, 188, 192, 170, 176],
  [341, 274, 256],
  [192, 352, 274, 256, 8, 20],
  [193, 4, 20, 8, 22, 272, 276],
  [274, 8, 256, 20],
  [117, 4, 20, 276, 8, 22, 272],
  [305, 132, 264, 272, 276, 122, 114],
  [302, 342, 338, 336, 356, 304, 272, 264, 170, 188],
  [4, 22, 332, 334, 272, 264, 276, 8, 20, 324],
  [171, 12, 20, 8, 256],
  [189, 12, 20, 8, 256],
  [192, 194, 8, 22, 256, 20],
  [303, 170, 188, 334, 332, 312, 324],
  [135, 298, 264, 302, 272, 276, 286, 294, 296],
  [194, 22, 8, 256, 20],
  [138, 122, 264, 302, 272, 276, 286, 294, 296, 298, 170, 176, 188],
  [22, 8, 256, 20]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [8, 20, 256],
  [176, 276, 256, 272, 274, 342, 170, 188, 134, 122, 116],
  [327],
  [325],
  [313],
  [273],
  [264, 170, 188, 304, 256, 194],
  [292, 170, 188, 194, 192, 304],
  [342, 276, 256, 274, 298, 304, 296, 294],
  [383, 296, 304, 306, 298],
  [378, 306, 304, 298, 296, 256, 274, 276],
  [177, 256, 304],
  [188, 12, 4, 22, 176, 306, 292, 304, 302],
  [41, 366, 364, 386],
  [306, 274, 304, 296, 298, 256, 386],
  [379, 170, 176, 194, 192],
  [381, 46, 42, 170, 176, 194, 192],
  [46, 42, 386, 176, 194, 192, 170, 256, 274],
  [47, 192, 170, 194],
  [189, 274, 386, 256]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [170, 292, 304, 302, 188, 176, 343],
  [274, 386, 304, 256, 298, 296],
  [171, 264, 256],
  [20, 194, 176, 192, 256],
  [40, 194, 264, 176, 192, 256],
  [194, 192, 276, 264, 176, 386, 256],
  [192, 264, 304, 276, 386, 256],
  [386, 298, 256, 304, 296],
  [265, 387],
  [387, 256, 304],
  [264, 256, 304],
  [41, 276],
  [303, 384, 386, 366, 364, 382],
  [379, 194, 304, 188, 170],
  [293, 256],
  [306, 302, 304, 256],
  [307, 256],
  [256, 304],
  [303],
  [385, 257]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [380, 378, 306, 304, 382, 386],
  [23, 379],
  [195, 306, 304],
  [170, 379, 304, 306],
  [379, 306, 304],
  [382, 22, 188, 176, 192, 386, 306, 304],
  [5, 364, 378, 386, 368],
  [22, 192, 176, 386, 188, 306, 304],
  [171, 306, 386, 304],
  [306, 386, 304],
  [307],
  [304],
  [277],
  [133],
  [115],
  [123],
  [170, 134, 138, 116],
  [131],
  [116, 134, 138],
  [117]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [138],
  [171, 21],
  [176, 170],
  [170],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 260 then (if i < 120 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 80 then rowsAtPart3[i-60]?.getD [] else (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []))) else (if i < 180 then (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])) else (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD [])))) else (if i < 380 then (if i < 320 then (if i < 280 then rowsAtPart13[i-260]?.getD [] else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD [])) else (if i < 340 then rowsAtPart16[i-320]?.getD [] else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []))) else (if i < 440 then (if i < 400 then rowsAtPart19[i-380]?.getD [] else (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD [])) else (if i < 480 then (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []) else (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 4),
  (1, 0, 2, 6),
  (1, 0, 2, 7),
  (1, 0, 2, 8),
  (1, 0, 2, 9),
  (1, 0, 2, 10),
  (1, 0, 2, 11),
  (1, 0, 2, 12),
  (1, 0, 2, 13),
  (1, 0, 4, 6),
  (1, 0, 4, 7),
  (1, 0, 4, 8),
  (1, 0, 4, 11),
  (1, 0, 6, 7),
  (1, 0, 6, 8),
  (1, 0, 6, 9),
  (1, 0, 6, 10),
  (1, 0, 6, 11),
  (1, 0, 6, 12),
  (1, 0, 6, 13)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 7, 10),
  (1, 0, 7, 11),
  (1, 0, 7, 12),
  (1, 0, 7, 13),
  (1, 0, 8, 10),
  (1, 0, 8, 11),
  (1, 0, 8, 12),
  (1, 0, 8, 13),
  (1, 0, 9, 11),
  (1, 0, 10, 11),
  (1, 0, 11, 12),
  (1, 0, 11, 13),
  (1, 1, 0, 7),
  (1, 1, 3, 5),
  (1, 1, 3, 7),
  (1, 1, 3, 11),
  (1, 1, 4, 5),
  (1, 1, 4, 6),
  (1, 1, 4, 7),
  (1, 1, 4, 9)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 4, 11),
  (1, 1, 5, 6),
  (1, 1, 5, 7),
  (1, 1, 5, 8),
  (1, 1, 5, 9),
  (1, 1, 5, 11),
  (1, 1, 5, 12),
  (1, 1, 5, 13),
  (1, 1, 6, 7),
  (1, 1, 6, 8),
  (1, 1, 6, 9),
  (1, 1, 6, 11),
  (1, 1, 6, 12),
  (1, 1, 6, 13),
  (1, 1, 7, 9),
  (1, 1, 7, 11),
  (1, 1, 7, 12),
  (1, 1, 7, 13),
  (1, 1, 8, 11),
  (1, 1, 9, 11)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 11, 12),
  (1, 1, 11, 13),
  (1, 2, 0, 5),
  (1, 2, 0, 10),
  (1, 2, 1, 3),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 10),
  (1, 2, 1, 12),
  (1, 2, 1, 13),
  (1, 2, 3, 5),
  (1, 2, 3, 6),
  (1, 2, 3, 10),
  (1, 2, 5, 7),
  (1, 2, 5, 12),
  (1, 2, 5, 13),
  (1, 2, 6, 7),
  (1, 2, 6, 8),
  (1, 2, 6, 9)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 6, 10),
  (1, 2, 6, 12),
  (1, 2, 6, 13),
  (1, 2, 7, 10),
  (1, 2, 8, 10),
  (1, 2, 9, 10),
  (1, 2, 10, 12),
  (1, 2, 10, 13),
  (1, 4, 0, 2),
  (1, 4, 0, 3),
  (1, 4, 0, 5),
  (1, 4, 0, 7),
  (1, 4, 0, 8),
  (1, 4, 0, 9),
  (1, 4, 0, 11),
  (1, 4, 0, 13),
  (1, 4, 1, 2),
  (1, 4, 1, 3),
  (1, 4, 1, 7),
  (1, 4, 1, 8)
]

def keysAtPart5 : Array (Key) := #[
  (1, 4, 1, 9),
  (1, 4, 1, 11),
  (1, 4, 1, 13),
  (1, 4, 2, 3),
  (1, 4, 2, 5),
  (1, 4, 2, 7),
  (1, 4, 2, 8),
  (1, 4, 2, 9),
  (1, 4, 2, 10),
  (1, 4, 2, 13),
  (1, 4, 3, 5),
  (1, 4, 3, 10),
  (1, 4, 3, 11),
  (1, 4, 5, 7),
  (1, 4, 5, 8),
  (1, 4, 5, 9),
  (1, 4, 5, 11),
  (1, 4, 5, 13),
  (1, 4, 7, 10),
  (1, 4, 7, 11)
]

def keysAtPart6 : Array (Key) := #[
  (1, 4, 8, 10),
  (1, 4, 8, 11),
  (1, 4, 9, 10),
  (1, 4, 9, 11),
  (1, 4, 9, 13),
  (1, 4, 10, 11),
  (1, 4, 10, 13),
  (1, 4, 11, 13),
  (1, 6, 1, 2),
  (1, 6, 1, 4),
  (1, 6, 1, 7),
  (1, 6, 1, 8),
  (1, 6, 1, 9),
  (1, 6, 1, 10),
  (1, 6, 1, 11),
  (1, 6, 1, 12),
  (1, 6, 1, 13),
  (1, 6, 2, 4),
  (1, 6, 2, 10),
  (1, 6, 4, 7)
]

def keysAtPart7 : Array (Key) := #[
  (1, 6, 4, 8),
  (1, 6, 4, 9),
  (1, 6, 4, 10),
  (1, 6, 4, 11),
  (1, 6, 4, 12),
  (1, 6, 4, 13),
  (1, 6, 7, 9),
  (1, 6, 7, 10),
  (1, 6, 7, 12),
  (1, 6, 7, 13),
  (1, 6, 8, 9),
  (1, 6, 8, 10),
  (1, 6, 8, 12),
  (1, 6, 8, 13),
  (1, 6, 9, 10),
  (1, 6, 9, 11),
  (1, 6, 9, 12),
  (1, 6, 9, 13),
  (1, 6, 10, 11),
  (1, 6, 10, 12)
]

def keysAtPart8 : Array (Key) := #[
  (1, 6, 10, 13),
  (1, 6, 11, 12),
  (1, 6, 11, 13),
  (1, 6, 12, 13),
  (1, 9, 1, 2),
  (1, 9, 1, 6),
  (1, 9, 1, 11),
  (1, 9, 2, 4),
  (1, 9, 2, 6),
  (1, 9, 2, 10),
  (1, 9, 2, 11),
  (1, 9, 2, 12),
  (1, 9, 2, 13),
  (1, 9, 4, 6),
  (1, 9, 4, 11),
  (1, 9, 6, 10),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 9, 10, 11)
]

def keysAtPart9 : Array (Key) := #[
  (1, 9, 11, 12),
  (1, 9, 11, 13),
  (1, 10, 0, 3),
  (1, 10, 0, 6),
  (1, 10, 0, 7),
  (1, 10, 0, 8),
  (1, 10, 0, 9),
  (1, 10, 0, 11),
  (1, 10, 0, 12),
  (1, 10, 0, 13),
  (1, 10, 3, 5),
  (1, 10, 3, 6),
  (1, 10, 3, 11),
  (1, 10, 3, 12),
  (1, 10, 3, 13),
  (1, 10, 5, 6),
  (1, 10, 5, 7),
  (1, 10, 5, 8),
  (1, 10, 5, 9),
  (1, 10, 5, 11)
]

def keysAtPart10 : Array (Key) := #[
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 6, 7),
  (1, 10, 6, 8),
  (1, 10, 6, 9),
  (1, 10, 6, 11),
  (1, 10, 6, 12),
  (1, 10, 6, 13),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 8, 11),
  (1, 10, 8, 12),
  (1, 10, 8, 13),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 11, 12),
  (1, 10, 11, 13),
  (1, 10, 12, 13)
]

def keysAtPart11 : Array (Key) := #[
  (1, 11, 0, 1),
  (1, 11, 0, 2),
  (1, 11, 0, 5),
  (1, 11, 0, 8),
  (1, 11, 0, 9),
  (1, 11, 0, 10),
  (1, 11, 0, 12),
  (1, 11, 0, 13),
  (1, 11, 1, 2),
  (1, 11, 1, 5),
  (1, 11, 1, 8),
  (1, 11, 1, 9),
  (1, 11, 1, 12),
  (1, 11, 2, 3),
  (1, 11, 2, 7),
  (1, 11, 2, 10),
  (1, 11, 2, 12),
  (1, 11, 2, 13),
  (1, 11, 3, 5),
  (1, 11, 3, 8)
]

def keysAtPart12 : Array (Key) := #[
  (1, 11, 3, 9),
  (1, 11, 5, 7),
  (1, 11, 5, 10),
  (1, 11, 5, 12),
  (1, 11, 5, 13),
  (1, 11, 7, 8),
  (1, 11, 7, 9),
  (1, 11, 8, 10),
  (1, 11, 8, 12),
  (1, 11, 8, 13),
  (1, 11, 9, 10),
  (1, 11, 9, 12),
  (1, 11, 9, 13),
  (1, 12, 0, 2),
  (1, 12, 0, 3),
  (1, 12, 0, 7),
  (1, 12, 0, 8),
  (1, 12, 0, 9),
  (1, 12, 0, 11),
  (1, 12, 1, 2)
]

def keysAtPart13 : Array (Key) := #[
  (1, 12, 1, 3),
  (1, 12, 1, 7),
  (1, 12, 1, 8),
  (1, 12, 1, 9),
  (1, 12, 1, 11),
  (1, 12, 2, 3),
  (1, 12, 2, 5),
  (1, 12, 2, 7),
  (1, 12, 2, 8),
  (1, 12, 2, 9),
  (1, 12, 2, 10),
  (1, 12, 2, 11),
  (1, 12, 3, 5),
  (1, 12, 3, 10),
  (1, 12, 3, 11),
  (1, 12, 5, 7),
  (1, 12, 5, 8),
  (1, 12, 5, 9),
  (1, 12, 5, 11),
  (1, 12, 7, 10)
]

def keysAtPart14 : Array (Key) := #[
  (1, 12, 7, 11),
  (1, 12, 8, 10),
  (1, 12, 8, 11),
  (1, 12, 9, 10),
  (1, 12, 9, 11),
  (1, 12, 10, 11),
  (1, 13, 0, 2),
  (1, 13, 0, 7),
  (1, 13, 0, 8),
  (1, 13, 0, 9),
  (1, 13, 0, 11),
  (1, 13, 1, 2),
  (1, 13, 1, 7),
  (1, 13, 1, 8),
  (1, 13, 1, 9),
  (1, 13, 1, 11),
  (1, 13, 2, 7),
  (1, 13, 2, 8),
  (1, 13, 2, 9),
  (1, 13, 2, 10)
]

def keysAtPart15 : Array (Key) := #[
  (1, 13, 7, 8),
  (1, 13, 7, 9),
  (1, 13, 7, 10),
  (1, 13, 7, 11),
  (1, 13, 8, 10),
  (1, 13, 8, 11),
  (1, 13, 9, 10),
  (1, 13, 9, 11),
  (1, 13, 10, 11),
  (2, 14234, 0, 0),
  (2, 15324, 0, 0),
  (2, 16344, 0, 0),
  (2, 15256, 0, 0),
  (2, 15053, 0, 0),
  (2, 14233, 0, 0),
  (2, 13195, 0, 0),
  (2, 15965, 0, 0),
  (2, 3020, 0, 0),
  (2, 11212, 0, 0),
  (2, 6043, 0, 0)
]

def keysAtPart16 : Array (Key) := #[
  (2, 13851, 0, 0),
  (2, 13193, 0, 0),
  (2, 201, 0, 0),
  (2, 2637, 0, 0),
  (2, 1947, 0, 0),
  (2, 10139, 0, 0),
  (2, 2251, 0, 0),
  (2, 11208, 0, 0),
  (2, 14236, 0, 0),
  (2, 16348, 0, 0),
  (2, 203, 0, 0),
  (2, 13257, 0, 0),
  (2, 14283, 0, 0),
  (2, 968, 0, 0),
  (2, 13467, 0, 0),
  (2, 15308, 0, 0),
  (2, 3659, 0, 0),
  (2, 13209, 0, 0),
  (2, 13211, 0, 0),
  (2, 10123, 0, 0)
]

def keysAtPart17 : Array (Key) := #[
  (2, 3275, 0, 0),
  (2, 15579, 0, 0),
  (2, 15260, 0, 0),
  (2, 13531, 0, 0),
  (2, 15244, 0, 0),
  (2, 16266, 0, 0),
  (2, 15499, 0, 0),
  (2, 10889, 0, 0),
  (2, 13197, 0, 0),
  (2, 2253, 0, 0),
  (2, 9160, 0, 0),
  (2, 13212, 0, 0),
  (2, 15323, 0, 0),
  (2, 1995, 0, 0),
  (2, 11164, 0, 0),
  (2, 2123, 0, 0),
  (2, 2972, 0, 0),
  (2, 2187, 0, 0),
  (2, 905, 0, 0),
  (2, 7068, 0, 0)
]

def keysAtPart18 : Array (Key) := #[
  (2, 11339, 0, 0),
  (2, 3723, 0, 0),
  (2, 1931, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))))) else (if i < 280 then (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0)))) else (if i < 320 then (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0)) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(164, 257), (165, 265), (166, 275), (309, 0)],
  [(363, 255), (353, 290), (190, 287), (195, 293), (196, 295), (197, 297), (198, 299), (310, 0)],
  [(130, 171), (139, 177), (146, 187), (147, 189), (148, 193), (149, 195), (320, 0)],
  [(363, 255), (365, 183), (357, 332), (226, 309), (232, 311), (344, 0)],
  [(363, 255), (182, 287), (183, 293), (184, 295), (185, 297), (186, 299), (187, 303), (188, 305), (189, 307), (310, 0)],
  [(363, 255), (190, 287), (195, 293), (196, 295), (197, 297), (198, 299), (199, 303), (200, 305), (201, 307), (310, 0)],
  [(367, 281), (368, 291), (345, 308), (223, 325), (224, 327), (225, 329), (227, 335), (366, 0)],
  [(222, 309), (229, 311), (238, 315), (241, 323), (242, 329), (243, 333), (244, 335), (343, 0)],
  [(134, 171), (143, 177), (155, 187), (158, 189), (161, 193), (162, 195), (320, 0)],
  [(167, 257), (173, 265), (174, 275), (309, 0)],
  [(363, 255), (33, 35), (36, 37), (41, 41), (42, 43), (43, 45), (44, 47), (45, 51), (46, 53), (47, 55), (329, 0)],
  [(363, 255), (370, 319), (372, 261), (221, 309), (228, 311), (235, 329), (344, 0)],
  [(363, 255), (191, 287), (202, 295), (203, 297), (204, 299), (205, 303), (206, 305), (207, 307), (342, 0)],
  [(363, 255), (372, 261), (270, 341), (273, 343), (279, 351), (281, 353), (283, 355), (285, 359), (318, 0)],
  [(363, 255), (258, 337), (264, 339), (278, 347), (359, 0)],
  [(363, 255), (372, 261), (259, 341), (260, 343), (261, 351), (262, 353), (263, 355), (264, 359), (318, 0)],
  [(363, 255), (372, 261), (322, 364), (286, 369), (288, 381), (289, 383), (290, 387), (317, 0)],
  [(373, 39), (287, 365), (292, 367), (303, 387), (355, 0)],
  [(363, 255), (372, 261), (373, 39), (326, 366), (291, 369), (293, 381), (294, 383), (317, 0)],
  [(9, 9), (13, 15), (14, 17), (16, 21), (18, 25), (19, 27), (323, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(365, 183), (3, 5), (14, 13), (25, 23), (314, 0)],
  [(365, 183), (370, 319), (371, 191), (383, 17), (314, 22), (12, 9), (29, 21), (30, 25), (347, 0)],
  [(287, 365), (296, 369), (301, 383), (303, 387), (323, 0)],
  [(363, 255), (372, 261), (381, 364), (286, 369), (288, 381), (289, 383), (317, 0)],
  [(363, 255), (254, 337), (260, 339), (272, 347), (273, 357), (359, 0)],
  [(363, 255), (372, 261), (368, 291), (376, 357), (364, 306), (194, 287), (210, 295), (213, 297), (216, 299), (377, 359), (387, 343), (360, 336), (253, 341), (255, 351), (256, 353), (257, 355), (318, 0)],
  [(363, 255), (372, 261), (253, 341), (254, 343), (255, 351), (256, 353), (257, 355), (258, 359), (318, 0)],
  [(363, 255), (72, 63), (77, 71), (78, 73), (79, 75), (81, 81), (82, 83), (309, 274), (312, 272), (179, 0)],
  [(373, 39), (386, 386), (290, 365), (295, 367), (330, 0)],
  [(373, 39), (63, 57), (68, 59), (73, 63), (80, 69), (83, 71), (84, 73), (85, 75), (86, 81), (87, 83), (352, 0)],
  [(131, 171), (140, 177), (150, 187), (151, 189), (152, 193), (153, 195), (320, 0)],
  [(365, 183), (393, 185), (2, 5), (10, 9), (13, 13), (20, 21), (21, 23), (22, 25), (23, 27), (358, 0)],
  [(365, 183), (393, 185), (394, 15), (32, 29), (34, 35), (38, 37), (48, 41), (54, 47), (55, 51), (56, 53), (57, 55), (316, 16), (3, 5), (11, 9), (24, 21), (25, 23), (26, 25), (27, 27), (358, 0)],
  [(365, 183), (132, 171), (141, 177), (154, 189), (156, 193), (157, 195), (334, 0)],
  [(363, 255), (372, 261), (169, 273), (171, 277), (172, 279), (317, 0)],
  [(365, 183), (393, 185), (396, 187), (4, 5), (15, 13), (28, 23), (314, 0)],
  [(363, 255), (370, 319), (372, 261), (393, 185), (396, 187), (374, 313), (344, 308), (223, 325), (226, 333), (384, 0)],
  [(363, 255), (372, 261), (259, 341), (260, 343), (261, 351), (262, 353), (263, 355), (264, 359), (318, 0)],
  [(365, 183), (393, 185), (396, 187), (5, 5), (16, 13), (29, 23), (314, 0)],
  [(363, 255), (372, 261), (88, 117), (89, 119), (91, 127), (92, 129), (93, 131), (94, 135), (95, 139), (335, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(90, 113), (104, 117), (110, 119), (113, 127), (115, 131), (116, 135), (117, 139), (313, 0)],
  [(365, 183), (392, 77), (393, 185), (396, 187), (69, 59), (75, 67), (348, 0)],
  [(365, 183), (392, 77), (393, 185), (396, 187), (404, 81), (348, 66), (62, 57), (71, 63), (74, 71), (76, 83), (341, 0)],
  [(363, 255), (392, 77), (404, 81), (405, 58), (64, 63), (65, 71), (66, 73), (67, 75), (70, 83), (311, 0)],
  [(363, 255), (372, 261), (303, 379), (305, 381), (307, 383), (333, 0)],
  [(288, 365), (297, 369), (300, 379), (305, 387), (349, 0)],
  [(363, 255), (372, 261), (0, 9), (2, 15), (3, 17), (4, 19), (5, 21), (7, 25), (8, 27), (407, 387), (385, 379), (408, 381), (333, 382), (289, 365), (298, 369), (349, 0)],
  [(365, 183), (393, 185), (396, 187), (8, 5), (19, 13), (31, 23), (314, 0)],
  [(365, 183), (393, 185), (396, 187), (401, 21), (334, 170), (314, 4), (128, 173), (406, 68), (390, 264), (175, 273), (176, 275), (177, 277), (178, 279), (409, 0)],
  [(172, 257), (178, 265), (181, 275), (309, 0)],
  [(365, 183), (393, 185), (396, 187), (412, 279), (321, 12), (394, 15), (14, 17), (15, 19), (18, 25), (19, 27), (379, 378), (385, 0)],
  [(363, 255), (372, 261), (412, 279), (12, 9), (21, 15), (25, 17), (28, 19), (29, 21), (30, 25), (31, 27), (309, 264), (385, 379), (408, 381), (175, 273), (177, 277), (333, 382), (407, 387), (289, 365), (298, 369), (349, 0)],
  [(94, 113), (112, 119), (119, 127), (121, 129), (123, 131), (127, 139), (331, 0)],
  [(365, 183), (393, 185), (396, 187), (106, 117), (114, 123), (121, 135), (325, 0)],
  [(90, 113), (110, 119), (113, 127), (114, 129), (115, 131), (117, 139), (331, 0)],
  [(365, 183), (393, 185), (396, 187), (135, 171), (144, 177), (159, 189), (324, 0)],
  [(365, 183), (393, 185), (396, 187), (415, 135), (417, 123), (418, 193), (413, 194), (136, 171), (145, 177), (160, 189), (324, 0)],
  [(402, 113), (419, 116), (105, 127), (107, 131), (331, 0)],
  [(365, 183), (393, 185), (396, 187), (265, 341), (272, 347), (274, 359), (319, 0)],
  [(363, 255), (372, 261), (266, 341), (272, 343), (275, 351), (276, 353), (277, 355), (278, 359), (309, 264), (175, 273), (177, 277), (318, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(365, 183), (393, 185), (396, 187), (268, 341), (276, 347), (282, 359), (319, 0)],
  [(363, 255), (372, 261), (265, 343), (267, 351), (268, 353), (269, 355), (271, 359), (309, 264), (175, 273), (177, 277), (327, 0)],
  [(363, 255), (365, 183), (372, 261), (393, 185), (396, 187), (412, 279), (309, 264), (414, 23), (422, 347), (424, 341), (175, 273), (177, 277), (409, 5), (413, 194), (136, 171), (145, 177), (160, 189), (319, 358), (421, 343), (280, 351), (284, 355), (350, 0)],
  [(365, 183), (393, 185), (396, 187), (135, 171), (144, 177), (159, 189), (163, 195), (415, 135), (417, 123), (416, 129), (325, 116), (103, 119), (109, 139), (420, 0)],
  [(412, 279), (309, 264), (414, 23), (175, 273), (177, 277), (409, 5), (426, 193), (413, 194), (425, 352), (136, 171), (145, 177), (160, 189), (423, 0)],
  [(103, 119), (106, 129), (109, 139), (420, 0)],
  [(363, 255), (193, 287), (209, 295), (212, 297), (215, 299), (217, 303), (219, 307), (402, 113), (354, 0)],
  [(365, 183), (393, 185), (396, 187), (412, 279), (368, 291), (375, 293), (362, 306), (194, 287), (210, 295), (213, 297), (216, 299), (360, 358), (377, 0)],
  [(365, 183), (370, 319), (371, 191), (396, 187), (368, 291), (374, 313), (375, 293), (376, 357), (389, 337), (400, 339), (417, 123), (426, 193), (428, 117), (413, 194), (419, 138), (136, 171), (145, 177), (160, 189), (102, 115), (126, 133), (421, 343), (429, 305), (430, 302), (211, 297), (218, 307), (361, 0)],
  [(370, 319), (372, 261), (129, 177), (133, 189), (135, 193), (136, 195), (427, 274), (411, 22), (176, 265), (179, 273), (6, 5), (367, 281), (368, 291), (374, 313), (375, 293), (345, 308), (220, 311), (225, 329), (399, 0)],
  [(365, 183), (370, 319), (371, 191), (372, 261), (396, 187), (138, 173), (159, 193), (160, 195), (427, 274), (176, 265), (179, 273), (390, 69), (367, 281), (368, 291), (374, 313), (375, 293), (406, 22), (345, 308), (6, 5), (25, 17), (30, 25), (220, 311), (223, 325), (225, 329), (226, 333), (347, 0)],
  [(396, 187), (427, 274), (176, 265), (179, 273), (180, 277), (390, 69), (413, 4), (1, 13), (406, 172), (432, 171), (433, 189), (137, 177), (320, 0)],
  [(365, 183), (370, 319), (371, 191), (396, 187), (199, 291), (205, 293), (211, 297), (217, 305), (218, 307), (361, 0)],
  [(363, 255), (412, 279), (94, 113), (101, 115), (116, 123), (125, 133), (127, 139), (356, 0)],
  [(363, 255), (365, 183), (370, 319), (372, 261), (393, 185), (396, 187), (427, 274), (434, 192), (176, 265), (179, 273), (180, 277), (135, 171), (144, 177), (159, 189), (367, 281), (368, 291), (374, 313), (375, 293), (402, 113), (426, 4), (345, 308), (3, 17), (4, 19), (223, 325), (226, 333), (227, 335), (403, 123), (435, 303), (339, 304), (193, 287), (209, 295), (212, 297), (215, 299), (219, 307), (436, 135), (325, 116), (96, 115), (108, 133), (354, 0)],
  [(363, 255), (365, 183), (393, 185), (396, 187), (412, 279), (402, 113), (436, 135), (324, 116), (96, 115), (108, 133), (356, 0)],
  [(363, 255), (370, 319), (372, 261), (427, 274), (437, 194), (176, 265), (179, 273), (180, 277), (136, 171), (145, 177), (160, 189), (163, 193), (367, 281), (368, 291), (374, 313), (375, 293), (402, 113), (376, 357), (378, 339), (389, 337), (421, 343), (345, 308), (223, 325), (226, 333), (227, 335), (431, 4), (435, 303), (3, 17), (4, 19), (430, 304), (403, 123), (193, 287), (209, 295), (212, 297), (215, 299), (219, 307), (438, 138), (102, 115), (126, 133), (354, 0)],
  [(363, 255), (365, 183), (370, 319), (371, 191), (372, 261), (396, 187), (427, 274), (439, 22), (176, 265), (179, 273), (180, 277), (6, 5), (17, 13), (25, 17), (28, 19), (30, 25), (367, 281), (368, 291), (374, 313), (375, 293), (402, 113), (376, 357), (378, 339), (389, 337), (432, 171), (433, 189), (403, 123), (345, 308), (220, 311), (223, 325), (225, 329), (226, 333), (227, 335), (347, 194), (435, 303), (145, 177), (163, 193), (421, 343), (430, 304), (193, 287), (209, 295), (212, 297), (215, 299), (219, 307), (438, 138), (102, 115), (126, 133), (354, 0)],
  [(363, 255), (365, 183), (372, 261), (393, 185), (396, 187), (422, 347), (424, 341), (325, 194), (163, 193), (319, 358), (423, 353), (280, 351), (284, 355), (350, 0)],
  [(224, 309), (231, 311), (240, 315), (246, 323), (250, 329), (251, 333), (252, 335), (343, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(223, 309), (230, 311), (239, 315), (245, 323), (247, 329), (248, 333), (249, 335), (343, 0)],
  [(221, 309), (228, 311), (233, 315), (234, 323), (235, 329), (236, 333), (237, 335), (343, 0)],
  [(169, 257), (175, 265), (179, 275), (309, 0)],
  [(365, 183), (370, 319), (371, 191), (372, 261), (393, 185), (396, 187), (443, 325), (444, 313), (445, 273), (367, 281), (368, 291), (375, 293), (339, 302), (345, 308), (211, 297), (218, 307), (226, 333), (227, 335), (361, 0)],
  [(365, 183), (370, 319), (371, 191), (393, 185), (396, 187), (442, 327), (443, 325), (444, 313), (445, 273), (368, 291), (339, 302), (211, 297), (214, 299), (346, 0)],
  [(363, 255), (372, 261), (445, 273), (368, 291), (376, 357), (378, 339), (389, 337), (360, 358), (280, 351), (282, 353), (284, 355), (350, 0)],
  [(445, 273), (289, 365), (294, 367), (301, 379), (306, 385), (307, 387), (368, 291), (340, 0)],
  [(363, 255), (372, 261), (412, 279), (445, 273), (449, 383), (368, 291), (407, 387), (333, 380), (288, 365), (293, 367), (304, 385), (340, 0)],
  [(412, 279), (445, 273), (129, 171), (142, 189), (144, 193), (145, 195), (368, 291), (446, 264), (447, 292), (176, 275), (177, 277), (202, 295), (203, 297), (204, 299), (207, 307), (407, 387), (449, 383), (450, 378), (287, 365), (292, 367), (302, 385), (336, 0)],
  [(365, 183), (393, 185), (396, 187), (445, 273), (368, 291), (362, 170), (135, 193), (136, 195), (314, 0)],
  [(373, 39), (37, 37), (48, 43), (49, 45), (50, 47), (52, 53), (53, 55), (355, 0)],
  [(365, 183), (373, 39), (393, 185), (396, 187), (412, 279), (445, 273), (449, 383), (309, 264), (414, 23), (451, 177), (368, 291), (177, 277), (409, 5), (450, 378), (287, 365), (292, 367), (296, 369), (302, 385), (453, 41), (382, 13), (336, 294), (395, 43), (202, 293), (208, 303), (452, 188), (133, 171), (159, 193), (160, 195), (338, 50), (40, 37), (58, 45), (59, 47), (60, 53), (61, 55), (355, 0)],
  [(365, 183), (373, 39), (393, 185), (396, 187), (287, 365), (292, 367), (296, 369), (301, 383), (303, 387), (382, 13), (453, 41), (395, 43), (338, 50), (40, 37), (58, 45), (59, 47), (60, 53), (61, 55), (355, 0)],
  [(365, 183), (373, 39), (393, 185), (396, 187), (288, 365), (293, 367), (300, 379), (305, 387), (453, 41), (338, 50), (40, 37), (58, 45), (60, 53), (61, 55), (326, 0)],
  [(363, 255), (365, 183), (372, 261), (373, 39), (393, 185), (396, 187), (412, 279), (445, 273), (455, 379), (456, 381), (309, 264), (177, 277), (333, 382), (289, 365), (294, 367), (453, 41), (338, 50), (40, 37), (58, 45), (60, 53), (61, 55), (326, 0)],
  [(365, 183), (373, 39), (393, 185), (396, 187), (39, 37), (50, 41), (59, 51), (315, 0)],
  [(365, 183), (373, 39), (393, 185), (396, 187), (133, 171), (142, 177), (159, 193), (160, 195), (458, 47), (457, 42), (38, 37), (48, 41), (55, 51), (315, 0)],
  [(365, 183), (393, 185), (396, 187), (445, 273), (421, 192), (368, 291), (163, 195), (339, 0)],
  [(365, 183), (393, 185), (396, 187), (412, 279), (445, 273), (309, 264), (414, 23), (451, 177), (459, 189), (454, 306), (177, 277), (207, 293), (210, 295), (218, 303), (409, 5), (448, 342), (460, 170), (135, 193), (136, 195), (314, 12), (401, 21), (9, 9), (413, 0)],
  [(370, 319), (372, 261), (393, 185), (396, 187), (443, 325), (444, 313), (445, 273), (129, 177), (133, 189), (135, 193), (136, 195), (367, 281), (368, 291), (375, 293), (401, 21), (345, 308), (440, 8), (220, 311), (225, 329), (226, 333), (0, 5), (9, 13), (384, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(365, 183), (393, 185), (396, 187), (440, 8), (0, 5), (9, 13), (12, 23), (337, 0)],
  [(365, 183), (370, 319), (371, 191), (372, 261), (373, 39), (393, 185), (396, 187), (444, 313), (445, 273), (462, 171), (375, 293), (338, 50), (458, 47), (40, 37), (58, 45), (60, 53), (61, 55), (369, 0)],
  [(412, 279), (445, 273), (462, 171), (464, 40), (455, 379), (458, 47), (37, 37), (49, 45), (52, 53), (53, 55), (386, 0)],
  [(370, 319), (372, 261), (443, 325), (444, 313), (445, 273), (451, 177), (462, 171), (367, 281), (368, 291), (375, 293), (376, 357), (378, 339), (389, 337), (465, 194), (345, 308), (160, 189), (226, 333), (227, 335), (421, 343), (435, 303), (430, 0)],
  [(461, 274), (176, 265), (180, 277), (462, 171), (466, 192), (159, 189), (163, 195), (446, 0)],
  [(412, 279), (445, 273), (168, 257), (176, 275), (177, 277), (407, 0)],
  [(370, 319), (372, 261), (373, 39), (412, 279), (443, 325), (444, 313), (445, 273), (290, 365), (295, 367), (303, 379), (305, 381), (307, 383), (308, 385), (468, 265), (451, 177), (367, 281), (368, 291), (309, 274), (375, 293), (462, 171), (180, 277), (345, 308), (378, 339), (226, 333), (227, 335), (388, 302), (435, 188), (159, 193), (160, 195), (458, 47), (464, 40), (37, 37), (49, 45), (51, 51), (52, 53), (53, 55), (330, 0)],
  [(309, 274), (462, 171), (469, 387), (180, 277), (466, 192), (159, 189), (163, 195), (446, 0)],
  [(412, 279), (445, 273), (37, 37), (48, 43), (49, 45), (50, 47), (51, 51), (52, 53), (53, 55), (380, 379), (391, 0)],
  [(199, 291), (208, 295), (211, 297), (217, 305), (218, 307), (336, 0)],
  [(365, 183), (393, 185), (396, 187), (445, 273), (287, 365), (292, 367), (301, 383), (302, 385), (303, 387), (368, 291), (472, 303), (339, 292), (202, 295), (203, 297), (207, 307), (336, 0)],
  [(203, 297), (204, 299), (206, 305), (467, 386), (469, 0)],
  [(365, 183), (393, 185), (396, 187), (412, 279), (445, 273), (451, 177), (469, 387), (470, 264), (474, 293), (368, 291), (176, 275), (177, 277), (414, 23), (459, 189), (409, 5), (362, 170), (452, 12), (135, 193), (136, 195), (16, 21), (463, 0)],
  [(213, 297), (216, 299), (219, 305), (467, 386), (469, 0)],
  [(476, 307), (469, 387), (470, 264), (475, 302), (176, 275), (211, 297), (214, 299), (454, 0)],
  [(363, 255), (445, 273), (192, 287), (208, 295), (211, 297), (214, 299), (217, 305), (218, 307), (477, 256), (168, 265), (170, 275), (351, 0)],
  [(299, 369), (302, 379), (304, 381), (306, 383), (308, 387), (397, 0)],
  [(445, 273), (478, 303), (477, 256), (368, 291), (397, 368), (479, 385), (286, 365), (291, 367), (353, 0)],
  [(12, 9), (21, 15), (25, 17), (29, 21), (30, 25), (31, 27), (385, 0)],
  [(365, 183), (393, 185), (396, 187), (445, 273), (478, 303), (136, 171), (160, 189), (477, 256), (368, 291), (168, 265), (362, 292), (375, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(482, 195), (473, 188), (142, 177), (159, 193), (455, 0)],
  [(365, 183), (393, 185), (396, 187), (287, 365), (296, 369), (301, 383), (303, 387), (481, 23), (482, 195), (483, 170), (394, 15), (382, 13), (129, 177), (133, 189), (135, 193), (314, 4), (383, 17), (401, 21), (410, 27), (0, 9), (7, 25), (323, 0)],
  [(365, 183), (393, 185), (396, 187), (482, 195), (484, 379), (394, 15), (383, 17), (401, 21), (410, 27), (480, 380), (288, 365), (297, 369), (382, 13), (314, 4), (0, 9), (7, 25), (323, 0)],
  [(0, 9), (3, 17), (4, 19), (5, 21), (7, 25), (8, 27), (349, 0)],
  [(365, 183), (393, 185), (396, 187), (445, 273), (477, 256), (482, 195), (484, 379), (485, 382), (171, 277), (401, 21), (289, 365), (298, 369), (486, 5), (314, 12), (413, 8), (9, 0)],
  [(393, 185), (396, 187), (129, 177), (133, 189), (135, 193), (136, 195), (484, 379), (487, 22), (383, 17), (398, 19), (401, 21), (410, 27), (12, 9), (30, 25), (408, 381), (480, 382), (289, 365), (298, 369), (349, 0)],
  [(363, 255), (365, 183), (373, 39), (393, 185), (396, 187), (445, 273), (478, 303), (477, 256), (482, 195), (488, 171), (368, 291), (168, 265), (170, 275), (171, 277), (375, 293), (471, 41), (339, 188), (142, 177), (159, 193), (338, 50), (458, 47), (35, 35), (40, 37), (55, 43), (58, 45), (60, 53), (61, 55), (328, 0)],
  [(412, 279), (445, 273), (478, 303), (194, 287), (201, 291), (210, 295), (213, 297), (216, 299), (219, 305), (476, 256), (168, 265), (171, 277), (387, 343), (376, 357), (389, 337), (400, 339), (377, 359), (360, 0)],
  [(445, 273), (478, 303), (490, 307), (477, 256), (368, 291), (484, 379), (489, 386), (479, 385), (290, 365), (295, 367), (305, 381), (307, 383), (353, 0)],
  [(171, 257), (177, 265), (180, 275), (309, 0)],
  [(363, 255), (372, 261), (445, 273), (108, 117), (111, 119), (118, 127), (120, 129), (122, 131), (125, 135), (126, 139), (335, 0)],
  [(363, 255), (372, 261), (445, 273), (96, 117), (97, 119), (98, 127), (99, 129), (100, 131), (101, 135), (102, 139), (335, 0)],
  [(363, 255), (372, 261), (445, 273), (104, 117), (110, 119), (113, 127), (114, 129), (115, 131), (116, 135), (117, 139), (335, 0)],
  [(365, 183), (370, 319), (371, 191), (393, 185), (396, 187), (442, 327), (443, 325), (444, 313), (445, 273), (491, 304), (492, 277), (493, 133), (494, 115), (495, 123), (368, 291), (206, 293), (212, 297), (215, 299), (418, 193), (429, 264), (168, 257), (176, 275), (468, 387), (459, 189), (324, 176), (346, 194), (145, 0)],
  [(445, 273), (491, 304), (492, 277), (493, 133), (494, 115), (495, 123), (107, 117), (123, 135), (124, 139), (429, 264), (418, 193), (496, 170), (168, 257), (129, 177), (133, 189), (136, 195), (401, 21), (463, 0)],
  [(445, 273), (491, 304), (492, 277), (493, 133), (494, 115), (495, 123), (496, 170), (418, 193), (429, 264), (129, 177), (133, 189), (136, 195), (168, 257), (401, 21), (463, 0)],
  [(445, 273), (478, 303), (493, 133), (494, 115), (497, 131), (88, 113), (103, 119), (105, 127), (106, 129), (109, 139), (368, 291), (332, 0)],
  [(445, 273), (478, 303), (493, 133), (494, 115), (497, 131), (499, 117), (368, 291), (402, 113), (498, 134), (112, 119), (119, 127), (121, 129), (332, 0)],
  [(129, 177), (133, 189), (135, 193), (136, 195), (401, 0)],
  [(365, 183), (393, 185), (396, 187), (445, 273), (491, 304), (492, 277), (493, 133), (494, 115), (495, 123), (499, 117), (500, 138), (429, 264), (127, 135), (168, 257), (176, 275), (468, 387), (459, 189), (325, 194), (441, 342), (163, 193), (421, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(365, 183), (370, 319), (371, 191), (442, 327), (443, 325), (444, 313), (445, 273), (491, 304), (502, 176), (368, 291), (206, 293), (212, 297), (215, 299), (142, 189), (144, 193), (145, 195), (346, 0)],
  [(445, 273), (491, 304), (492, 277), (493, 133), (494, 115), (495, 123), (503, 170), (429, 264), (129, 177), (135, 193), (136, 195), (501, 21), (168, 257), (463, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 443 then (if i < 403 then (if i < 383 then hintsAtPart0[i-363]?.getD [] else hintsAtPart1[i-383]?.getD []) else (if i < 423 then hintsAtPart2[i-403]?.getD [] else hintsAtPart3[i-423]?.getD [])) else (if i < 483 then (if i < 463 then hintsAtPart4[i-443]?.getD [] else hintsAtPart5[i-463]?.getD []) else (if i < 503 then hintsAtPart6[i-483]?.getD [] else hintsAtPart7[i-503]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (363+i)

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
theorem allSeedsChunk352 : (List.range' 352 11).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 363) : testSeed i = true := by
  have partition : List.range 363 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 11) := by decide +kernel
  have all : (List.range 363).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352]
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
theorem allRupChunk132 : (List.range' 132 10).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 142) : testRup i = true := by
  have partition : List.range 142 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 10) := by decide +kernel
  have all : (List.range 142).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 363 504 allSeeds
  · intro j lo hi
    have check := allRup (j-363) (by omega)
    have e : 363+(j-363) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29810_aux

theorem PEqualNP.Outside.L_lib_29810 :
    let N : List (List ℕ) := [[1, 5], [2, 10], [4, 11], [0, 7], [6, 12], [1, 2], [0, 3], [0, 8], [5, 9], [0, 5], [2, 4], [4, 6], [6, 13], [3, 6]]
    ∀ M : List (List ℕ), M.length = 14 →
      (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 5 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29810_aux.verified M hM
