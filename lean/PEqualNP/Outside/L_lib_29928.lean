import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29928_aux
def base : List (List ℕ) := [[7, 8], [2, 10], [3, 11], [4, 5], [5, 12], [0, 6], [13, 14], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [5, 6], [0, 1, 14], [0, 1]]
def n : ℕ := 15
def s : ℕ := 6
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
  [61, 63],
  [61, 69],
  [61, 71],
  [61, 73],
  [61, 77],
  [61, 81],
  [61, 85],
  [61, 87],
  [63, 71],
  [63, 73],
  [63, 75],
  [63, 77],
  [63, 79],
  [63, 89],
  [69, 71],
  [69, 75],
  [69, 77],
  [69, 79],
  [69, 89],
  [71, 73]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [71, 75],
  [71, 77],
  [71, 79],
  [71, 81],
  [71, 85],
  [71, 87],
  [71, 89],
  [73, 75],
  [73, 77],
  [73, 79],
  [73, 89],
  [75, 77],
  [75, 81],
  [75, 85],
  [75, 87],
  [77, 79],
  [77, 81],
  [77, 85],
  [77, 87],
  [77, 89]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [79, 81],
  [79, 85],
  [79, 87],
  [81, 89],
  [85, 89],
  [87, 89],
  [121, 123],
  [121, 127],
  [121, 133],
  [121, 141],
  [121, 147],
  [123, 125],
  [123, 135],
  [123, 139],
  [125, 127],
  [125, 133],
  [125, 141],
  [125, 147],
  [127, 133],
  [127, 135]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [127, 139],
  [127, 147],
  [133, 135],
  [133, 137],
  [133, 139],
  [133, 149],
  [135, 137],
  [135, 141],
  [135, 147],
  [137, 147],
  [139, 141],
  [139, 147],
  [147, 149],
  [155, 165],
  [155, 169],
  [155, 177],
  [159, 165],
  [159, 169],
  [159, 177],
  [165, 167]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [165, 173],
  [165, 175],
  [165, 177],
  [167, 169],
  [167, 177],
  [169, 173],
  [169, 175],
  [173, 177],
  [175, 177],
  [181, 183],
  [181, 185],
  [181, 187],
  [181, 189],
  [181, 191],
  [181, 195],
  [181, 197],
  [181, 199],
  [181, 201],
  [181, 203],
  [181, 205]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [183, 185],
  [183, 189],
  [183, 195],
  [183, 199],
  [183, 203],
  [183, 205],
  [185, 187],
  [185, 191],
  [185, 197],
  [185, 201],
  [187, 189],
  [187, 195],
  [187, 199],
  [187, 203],
  [187, 205],
  [189, 191],
  [189, 197],
  [189, 201],
  [191, 195],
  [191, 199]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [191, 203],
  [191, 205],
  [195, 197],
  [195, 201],
  [197, 199],
  [197, 203],
  [197, 205],
  [199, 201],
  [201, 203],
  [201, 205],
  [277, 283],
  [277, 285],
  [277, 287],
  [277, 295],
  [277, 297],
  [279, 281],
  [279, 283],
  [279, 285],
  [279, 287],
  [279, 291]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [279, 293],
  [279, 295],
  [279, 297],
  [279, 299],
  [281, 283],
  [281, 287],
  [281, 293],
  [281, 295],
  [281, 297],
  [283, 285],
  [283, 287],
  [283, 291],
  [283, 293],
  [283, 295],
  [283, 299],
  [285, 287],
  [285, 291],
  [285, 293],
  [285, 295],
  [287, 291]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [287, 293],
  [287, 295],
  [287, 297],
  [287, 299],
  [291, 293],
  [291, 295],
  [291, 297],
  [293, 295],
  [293, 297],
  [293, 299],
  [295, 297],
  [295, 299],
  [297, 299],
  [331, 333],
  [331, 343],
  [331, 351],
  [331, 355],
  [331, 357],
  [333, 341],
  [333, 345]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [333, 349],
  [333, 359],
  [341, 343],
  [341, 347],
  [341, 351],
  [341, 355],
  [341, 357],
  [341, 359],
  [343, 345],
  [343, 349],
  [343, 351],
  [343, 359],
  [345, 351],
  [345, 355],
  [345, 357],
  [347, 349],
  [349, 351],
  [349, 355],
  [349, 357],
  [351, 355]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [351, 359],
  [355, 359],
  [357, 359],
  [361, 363],
  [361, 367],
  [361, 381],
  [363, 367],
  [363, 375],
  [363, 379],
  [363, 381],
  [363, 387],
  [367, 377],
  [367, 379],
  [367, 387],
  [375, 377],
  [377, 379],
  [377, 381],
  [377, 387],
  [379, 381],
  [381, 387]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [62, 68, 70, 72, 76, 80, 84, 86],
  [122, 126, 132, 140, 146],
  [154, 158, 166, 172, 174, 176],
  [362, 366, 374, 378, 380, 386],
  [278, 282, 286, 292, 294, 296],
  [332, 340, 342, 348, 350, 354, 356],
  [60, 68, 70, 72, 76, 78, 80, 84, 86, 284, 298],
  [282, 286, 290, 292, 294, 296, 330, 340, 344, 348, 358],
  [154, 158, 166, 172, 174, 182, 186, 190, 194, 198, 200],
  [120, 126, 132, 136, 138, 146, 278, 284, 290, 292, 298],
  [60, 70, 74, 78, 88, 278, 282, 286, 290, 294, 296],
  [62, 68, 70, 72, 80, 84, 86],
  [62, 68, 76, 80, 88, 120, 124, 132, 134, 138, 146],
  [62, 68, 72, 76, 80, 86, 120, 124, 134, 138, 148],
  [180, 194, 198, 276, 278, 280, 282, 286, 290, 292, 294],
  [180, 182, 186, 190, 196, 200],
  [276, 278, 280, 282, 290, 292, 294, 296],
  [332, 342, 346, 350, 354, 356],
  [120, 134, 136, 138, 148, 276, 278, 282, 290, 292, 296],
  [164, 168, 176, 276, 278, 280, 286, 290, 292, 294, 298]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [278, 286, 292, 294, 298, 360, 366, 374, 378, 380, 386],
  [120, 132, 134, 138, 146, 276, 278, 286, 290, 292, 298],
  [286, 290, 292, 298, 330, 340, 342, 344, 348, 354, 356],
  [276, 278, 284, 290, 292, 294, 298, 360, 376, 378, 386],
  [180, 182, 184, 188, 194, 196, 198, 202, 204, 366, 380],
  [362, 366, 376, 380, 386],
  [180, 184, 188, 194, 198, 202, 204, 362, 366, 376, 380],
  [76, 78, 68, 80, 84, 86, 284, 298, 88, 120, 124, 132, 134, 138, 146],
  [81, 278, 296, 282, 286, 290, 294],
  [75],
  [61],
  [125],
  [123, 284, 68, 84, 86, 76, 80, 78, 88, 132, 298, 146],
  [139],
  [127, 298, 68, 86, 84, 76, 78, 88, 132, 80, 146],
  [298, 78, 68, 86, 84, 76, 80, 88, 132, 146, 122],
  [79],
  [299],
  [88, 76, 86, 84, 80, 284, 132, 68, 146],
  [89]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [77],
  [133, 276, 292, 278, 282, 290, 296],
  [363, 292, 278, 286, 294],
  [165],
  [195],
  [169, 158, 182, 166, 154, 190, 186, 198, 200],
  [177, 198, 182, 166, 190, 186, 154, 200],
  [282, 296, 278, 292, 294, 280, 290],
  [281],
  [294, 292, 278, 296, 282],
  [71, 132, 284],
  [127, 292, 278, 276, 290, 286],
  [120, 146, 292, 132, 284, 290, 278, 276, 286],
  [146, 132, 292, 284, 290, 278, 276, 286],
  [292, 296, 278, 282],
  [296, 278, 282],
  [180, 278, 282],
  [177, 182, 198, 190, 186, 200],
  [278, 282],
  [348, 330, 342, 344, 354, 340, 282]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [349],
  [350, 332, 356, 354, 342],
  [351, 282],
  [282, 356, 354, 342],
  [176, 154, 278, 294, 276, 290, 286, 292],
  [387, 366, 198, 202, 204, 184, 188, 362, 180],
  [367, 278, 276, 284, 290, 292, 294],
  [376, 386, 276, 284, 290, 292, 294, 278, 362],
  [386, 278, 292, 286, 294, 276, 284, 290],
  [205],
  [203],
  [197, 387],
  [185],
  [183, 387],
  [189],
  [357, 290, 282, 286, 294, 292, 296],
  [359],
  [343, 282, 290, 292],
  [282, 356, 292, 290],
  [180, 196, 182, 366, 380]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [283],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD []))) else (if i < 240 then (if i < 200 then (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD []) else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD [])) else (if i < 280 then (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []) else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD []))))

def keysAtPart0 : Array (Key) := #[
  (1, 2, 0, 1),
  (1, 2, 0, 4),
  (1, 2, 0, 5),
  (1, 2, 0, 6),
  (1, 2, 0, 8),
  (1, 2, 0, 10),
  (1, 2, 0, 12),
  (1, 2, 0, 13),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 14),
  (1, 2, 4, 5),
  (1, 2, 4, 7),
  (1, 2, 4, 8),
  (1, 2, 4, 9),
  (1, 2, 4, 14),
  (1, 2, 5, 6)
]

def keysAtPart1 : Array (Key) := #[
  (1, 2, 5, 7),
  (1, 2, 5, 8),
  (1, 2, 5, 9),
  (1, 2, 5, 10),
  (1, 2, 5, 12),
  (1, 2, 5, 13),
  (1, 2, 5, 14),
  (1, 2, 6, 7),
  (1, 2, 6, 8),
  (1, 2, 6, 9),
  (1, 2, 6, 14),
  (1, 2, 7, 8),
  (1, 2, 7, 10),
  (1, 2, 7, 12),
  (1, 2, 7, 13),
  (1, 2, 8, 9),
  (1, 2, 8, 10),
  (1, 2, 8, 12),
  (1, 2, 8, 13),
  (1, 2, 8, 14)
]

def keysAtPart2 : Array (Key) := #[
  (1, 2, 9, 10),
  (1, 2, 9, 12),
  (1, 2, 9, 13),
  (1, 2, 10, 14),
  (1, 2, 12, 14),
  (1, 2, 13, 14),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 6),
  (1, 4, 0, 10),
  (1, 4, 0, 13),
  (1, 4, 1, 2),
  (1, 4, 1, 7),
  (1, 4, 1, 9),
  (1, 4, 2, 3),
  (1, 4, 2, 6),
  (1, 4, 2, 10),
  (1, 4, 2, 13),
  (1, 4, 3, 6),
  (1, 4, 3, 7)
]

def keysAtPart3 : Array (Key) := #[
  (1, 4, 3, 9),
  (1, 4, 3, 13),
  (1, 4, 6, 7),
  (1, 4, 6, 8),
  (1, 4, 6, 9),
  (1, 4, 6, 14),
  (1, 4, 7, 8),
  (1, 4, 7, 10),
  (1, 4, 7, 13),
  (1, 4, 8, 13),
  (1, 4, 9, 10),
  (1, 4, 9, 13),
  (1, 4, 13, 14),
  (1, 5, 2, 7),
  (1, 5, 2, 9),
  (1, 5, 2, 13),
  (1, 5, 4, 7),
  (1, 5, 4, 9),
  (1, 5, 4, 13),
  (1, 5, 7, 8)
]

def keysAtPart4 : Array (Key) := #[
  (1, 5, 7, 11),
  (1, 5, 7, 12),
  (1, 5, 7, 13),
  (1, 5, 8, 9),
  (1, 5, 8, 13),
  (1, 5, 9, 11),
  (1, 5, 9, 12),
  (1, 5, 11, 13),
  (1, 5, 12, 13),
  (1, 6, 0, 1),
  (1, 6, 0, 2),
  (1, 6, 0, 3),
  (1, 6, 0, 4),
  (1, 6, 0, 5),
  (1, 6, 0, 7),
  (1, 6, 0, 8),
  (1, 6, 0, 9),
  (1, 6, 0, 10),
  (1, 6, 0, 11),
  (1, 6, 0, 12)
]

def keysAtPart5 : Array (Key) := #[
  (1, 6, 1, 2),
  (1, 6, 1, 4),
  (1, 6, 1, 7),
  (1, 6, 1, 9),
  (1, 6, 1, 11),
  (1, 6, 1, 12),
  (1, 6, 2, 3),
  (1, 6, 2, 5),
  (1, 6, 2, 8),
  (1, 6, 2, 10),
  (1, 6, 3, 4),
  (1, 6, 3, 7),
  (1, 6, 3, 9),
  (1, 6, 3, 11),
  (1, 6, 3, 12),
  (1, 6, 4, 5),
  (1, 6, 4, 8),
  (1, 6, 4, 10),
  (1, 6, 5, 7),
  (1, 6, 5, 9)
]

def keysAtPart6 : Array (Key) := #[
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 7, 8),
  (1, 6, 7, 10),
  (1, 6, 8, 9),
  (1, 6, 8, 11),
  (1, 6, 8, 12),
  (1, 6, 9, 10),
  (1, 6, 10, 11),
  (1, 6, 10, 12),
  (1, 9, 3, 6),
  (1, 9, 3, 7),
  (1, 9, 3, 8),
  (1, 9, 3, 12),
  (1, 9, 3, 13),
  (1, 9, 4, 5),
  (1, 9, 4, 6),
  (1, 9, 4, 7),
  (1, 9, 4, 8),
  (1, 9, 4, 10)
]

def keysAtPart7 : Array (Key) := #[
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 4, 13),
  (1, 9, 4, 14),
  (1, 9, 5, 6),
  (1, 9, 5, 8),
  (1, 9, 5, 11),
  (1, 9, 5, 12),
  (1, 9, 5, 13),
  (1, 9, 6, 7),
  (1, 9, 6, 8),
  (1, 9, 6, 10),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 6, 14),
  (1, 9, 7, 8),
  (1, 9, 7, 10),
  (1, 9, 7, 11),
  (1, 9, 7, 12),
  (1, 9, 8, 10)
]

def keysAtPart8 : Array (Key) := #[
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 8, 14),
  (1, 9, 10, 11),
  (1, 9, 10, 12),
  (1, 9, 10, 13),
  (1, 9, 11, 12),
  (1, 9, 11, 13),
  (1, 9, 11, 14),
  (1, 9, 12, 13),
  (1, 9, 12, 14),
  (1, 9, 13, 14),
  (1, 11, 0, 1),
  (1, 11, 0, 6),
  (1, 11, 0, 10),
  (1, 11, 0, 12),
  (1, 11, 0, 13),
  (1, 11, 1, 5),
  (1, 11, 1, 7)
]

def keysAtPart9 : Array (Key) := #[
  (1, 11, 1, 9),
  (1, 11, 1, 14),
  (1, 11, 5, 6),
  (1, 11, 5, 8),
  (1, 11, 5, 10),
  (1, 11, 5, 12),
  (1, 11, 5, 13),
  (1, 11, 5, 14),
  (1, 11, 6, 7),
  (1, 11, 6, 9),
  (1, 11, 6, 10),
  (1, 11, 6, 14),
  (1, 11, 7, 10),
  (1, 11, 7, 12),
  (1, 11, 7, 13),
  (1, 11, 8, 9),
  (1, 11, 9, 10),
  (1, 11, 9, 12),
  (1, 11, 9, 13),
  (1, 11, 10, 12)
]

def keysAtPart10 : Array (Key) := #[
  (1, 11, 10, 14),
  (1, 11, 12, 14),
  (1, 11, 13, 14),
  (1, 12, 0, 1),
  (1, 12, 0, 3),
  (1, 12, 0, 10),
  (1, 12, 1, 3),
  (1, 12, 1, 7),
  (1, 12, 1, 9),
  (1, 12, 1, 10),
  (1, 12, 1, 13),
  (1, 12, 3, 8),
  (1, 12, 3, 9),
  (1, 12, 3, 13),
  (1, 12, 7, 8),
  (1, 12, 8, 9),
  (1, 12, 8, 10),
  (1, 12, 8, 13),
  (1, 12, 9, 10),
  (1, 12, 10, 13)
]

def keysAtPart11 : Array (Key) := #[
  (2, 15738, 0, 0),
  (2, 13418, 0, 0),
  (2, 14677, 0, 0),
  (2, 9962, 0, 0),
  (2, 14678, 0, 0),
  (2, 13946, 0, 0),
  (2, 16249, 0, 0),
  (2, 15686, 0, 0),
  (2, 6485, 0, 0),
  (2, 13161, 0, 0),
  (2, 13654, 0, 0),
  (2, 15482, 0, 0),
  (2, 13029, 0, 0),
  (2, 11610, 0, 0),
  (2, 7550, 0, 0),
  (2, 6868, 0, 0),
  (2, 15486, 0, 0),
  (2, 13658, 0, 0),
  (2, 11358, 0, 0),
  (2, 8897, 0, 0)
]

def keysAtPart12 : Array (Key) := #[
  (2, 9961, 0, 0),
  (2, 13025, 0, 0),
  (2, 13049, 0, 0),
  (2, 9057, 0, 0),
  (2, 1128, 0, 0),
  (2, 9578, 0, 0),
  (2, 1386, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(232, 62), (0, 61), (8, 71), (9, 73), (226, 0)],
  [(5, 61), (23, 71), (32, 75), (40, 79), (43, 89), (230, 0)],
  [(10, 63), (15, 69), (20, 71), (27, 73), (31, 77), (32, 81), (33, 85), (34, 87), (220, 0)],
  [(0, 63), (1, 69), (2, 71), (3, 73), (4, 77), (5, 81), (6, 85), (7, 87), (220, 0)],
  [(51, 123), (54, 127), (55, 133), (56, 141), (57, 147), (221, 0)],
  [(251, 125), (46, 121), (52, 135), (53, 139), (247, 0)],
  [(53, 123), (60, 127), (64, 133), (70, 141), (71, 147), (221, 0)],
  [(251, 125), (253, 139), (47, 121), (59, 135), (247, 284), (131, 277), (137, 279), (155, 287), (156, 291), (157, 293), (241, 0)],
  [(251, 125), (253, 139), (254, 127), (221, 140), (49, 121), (67, 135), (247, 284), (131, 277), (137, 279), (155, 287), (156, 291), (157, 293), (241, 0)],
  [(12, 63), (17, 69), (22, 71), (29, 73), (35, 77), (40, 81), (41, 85), (42, 87), (220, 0)],
  [(143, 279), (154, 283), (163, 287), (169, 293), (171, 295), (172, 297), (224, 0)],
  [(256, 79), (257, 299), (252, 123), (255, 0)],
  [(13, 63), (18, 69), (26, 71), (30, 73), (39, 77), (43, 81), (44, 85), (45, 87), (220, 0)],
  [(11, 63), (16, 69), (21, 71), (28, 73), (36, 81), (37, 85), (38, 87), (231, 0)],
  [(253, 139), (48, 121), (62, 135), (63, 137), (65, 149), (238, 0)],
  [(257, 299), (203, 361), (206, 367), (207, 375), (208, 379), (209, 381), (210, 387), (240, 0)],
  [(73, 155), (76, 159), (79, 167), (80, 173), (81, 175), (82, 177), (222, 0)],
  [(94, 181), (102, 183), (111, 187), (118, 191), (122, 197), (123, 201), (235, 0)],
  [(264, 195), (85, 173), (86, 175), (228, 0)],
  [(264, 195), (78, 159), (87, 173), (88, 175), (228, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(224, 286), (236, 276), (132, 0)],
  [(135, 279), (144, 283), (145, 287), (146, 293), (147, 295), (148, 297), (224, 0)],
  [(268, 281), (224, 286), (267, 290), (159, 0)],
  [(251, 125), (253, 139), (259, 89), (260, 77), (8, 63), (14, 69), (19, 73), (23, 81), (24, 85), (25, 87), (258, 146), (50, 121), (68, 135), (72, 149), (233, 0)],
  [(253, 139), (257, 299), (47, 121), (58, 133), (59, 135), (61, 147), (241, 0)],
  [(253, 139), (257, 299), (271, 127), (241, 134), (229, 136), (66, 0)],
  [(271, 127), (272, 120), (46, 123), (49, 141), (221, 0)],
  [(253, 139), (269, 294), (133, 277), (158, 285), (161, 287), (165, 291), (261, 133), (273, 146), (50, 121), (68, 135), (69, 137), (72, 149), (238, 0)],
  [(249, 75), (250, 61), (251, 125), (253, 139), (256, 79), (259, 89), (260, 77), (274, 292), (157, 285), (160, 287), (164, 291), (167, 295), (230, 70), (248, 81), (8, 63), (14, 69), (19, 73), (25, 87), (270, 132), (48, 121), (62, 135), (65, 149), (233, 0)],
  [(264, 195), (268, 281), (275, 296), (134, 277), (162, 287), (166, 291), (168, 293), (170, 295), (234, 198), (103, 183), (112, 187), (119, 191), (124, 197), (127, 201), (235, 0)],
  [(75, 155), (84, 167), (266, 0)],
  [(257, 299), (263, 165), (268, 281), (275, 296), (276, 180), (134, 277), (162, 287), (166, 291), (168, 293), (170, 295), (89, 183), (91, 187), (93, 191), (96, 199), (97, 201), (277, 177), (239, 168), (74, 155), (77, 159), (83, 167), (265, 0)],
  [(257, 299), (278, 278), (138, 287), (139, 291), (140, 293), (141, 295), (142, 297), (242, 356), (227, 358), (202, 0)],
  [(180, 333), (189, 343), (195, 347), (196, 351), (197, 355), (198, 357), (237, 0)],
  [(280, 349), (237, 346), (225, 340), (183, 0)],
  [(280, 349), (175, 331), (184, 341), (190, 343), (192, 345), (199, 355), (279, 0)],
  [(257, 299), (280, 349), (278, 278), (282, 351), (138, 287), (139, 291), (140, 293), (281, 332), (173, 331), (178, 341), (179, 345), (242, 0)],
  [(257, 299), (263, 165), (268, 281), (239, 168), (77, 159), (83, 167), (85, 173), (86, 175), (222, 0)],
  [(264, 195), (217, 377), (219, 381), (246, 0)],
  [(257, 299), (204, 361), (211, 377), (212, 379), (213, 387), (243, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(257, 299), (286, 367), (245, 380), (205, 361), (218, 379), (243, 0)],
  [(262, 363), (286, 367), (287, 376), (214, 375), (215, 379), (216, 381), (223, 0)],
  [(99, 181), (105, 183), (114, 187), (121, 191), (126, 197), (129, 201), (235, 0)],
  [(98, 181), (104, 183), (113, 187), (120, 191), (125, 197), (128, 201), (235, 0)],
  [(289, 205), (290, 203), (95, 181), (108, 185), (116, 189), (124, 199), (210, 363), (213, 367), (285, 0)],
  [(90, 181), (100, 183), (106, 187), (107, 191), (108, 197), (109, 201), (235, 0)],
  [(289, 205), (290, 203), (292, 185), (89, 181), (101, 189), (103, 199), (210, 363), (213, 367), (285, 0)],
  [(92, 181), (101, 183), (110, 187), (115, 191), (116, 197), (117, 201), (235, 0)],
  [(280, 349), (177, 331), (186, 341), (194, 345), (202, 359), (227, 0)],
  [(280, 349), (181, 333), (187, 341), (191, 343), (200, 351), (201, 355), (202, 357), (225, 0)],
  [(280, 349), (296, 359), (174, 331), (182, 341), (188, 345), (278, 278), (138, 287), (141, 295), (142, 297), (227, 0)],
  [(280, 349), (296, 359), (278, 278), (297, 343), (138, 287), (141, 295), (142, 297), (283, 354), (176, 331), (185, 341), (193, 345), (227, 0)],
  [(264, 195), (289, 205), (290, 203), (292, 185), (294, 189), (244, 198), (112, 187), (119, 191), (127, 201), (235, 0)],
  [(257, 299), (263, 165), (268, 281), (130, 277), (136, 279), (149, 285), (150, 287), (151, 291), (152, 293), (153, 295), (286, 367), (288, 386), (219, 381), (291, 197), (293, 183), (299, 180), (91, 187), (93, 191), (96, 199), (97, 201), (277, 177), (239, 168), (284, 154), (74, 0)],
  [(300, 283), (278, 278), (138, 287), (139, 291), (140, 293), (141, 295), (142, 297), (298, 356), (295, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 267 then hintsAtPart0[i-247]?.getD [] else (if i < 287 then hintsAtPart1[i-267]?.getD [] else hintsAtPart2[i-287]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (247+i)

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
theorem allSeedsChunk240 : (List.range' 240 7).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 247) : testSeed i = true := by
  have partition : List.range 247 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 7) := by decide +kernel
  have all : (List.range 247).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240]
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
theorem allRupChunk48 : (List.range' 48 7).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 55) : testRup i = true := by
  have partition : List.range 55 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 7) := by decide +kernel
  have all : (List.range 55).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 247 301 allSeeds
  · intro j lo hi
    have check := allRup (j-247) (by omega)
    have e : 247+(j-247) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29928_aux

theorem PEqualNP.Outside.L_lib_29928 :
    let N : List (List ℕ) := [[7, 8], [2, 10], [3, 11], [4, 5], [5, 12], [0, 6], [13, 14], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [5, 6], [0, 1, 14], [0, 1]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 14 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29928_aux.verified M hM
