import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29941_aux
def base : List (List ℕ) := [[5, 13], [2, 7], [3, 10], [0, 4], [0, 5], [6, 12], [1, 14], [2, 8], [3, 9], [2, 3], [3, 11], [3, 4], [1, 6], [5, 6], [1, 2]]
def n : ℕ := 15
def s : ℕ := 0
def t : ℕ := 12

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
  [61, 75],
  [61, 77],
  [61, 83],
  [61, 85],
  [63, 69],
  [63, 71],
  [63, 73],
  [63, 83],
  [63, 87],
  [63, 89],
  [69, 71],
  [69, 73],
  [69, 75],
  [69, 77],
  [69, 79],
  [69, 83],
  [69, 85]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [69, 87],
  [69, 89],
  [71, 73],
  [71, 75],
  [71, 77],
  [71, 79],
  [71, 83],
  [71, 85],
  [71, 87],
  [71, 89],
  [73, 75],
  [73, 77],
  [73, 83],
  [73, 85],
  [75, 77],
  [75, 79],
  [75, 83],
  [75, 87],
  [75, 89],
  [77, 87]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [77, 89],
  [79, 85],
  [79, 89],
  [83, 87],
  [83, 89],
  [85, 87],
  [85, 89],
  [93, 95],
  [93, 111],
  [93, 113],
  [95, 101],
  [95, 103],
  [95, 105],
  [95, 107],
  [95, 109],
  [95, 111],
  [95, 113],
  [95, 117],
  [95, 119],
  [101, 103]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [101, 111],
  [101, 113],
  [101, 117],
  [101, 119],
  [103, 109],
  [103, 111],
  [103, 113],
  [103, 117],
  [103, 119],
  [105, 111],
  [105, 113],
  [105, 119],
  [107, 111],
  [107, 113],
  [107, 119],
  [109, 111],
  [109, 113],
  [109, 117],
  [109, 119],
  [111, 113]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [111, 117],
  [111, 119],
  [113, 117],
  [113, 119],
  [117, 119],
  [123, 125],
  [123, 133],
  [123, 139],
  [123, 141],
  [123, 143],
  [123, 147],
  [123, 149],
  [125, 127],
  [125, 135],
  [125, 137],
  [127, 133],
  [127, 139],
  [127, 141],
  [127, 143],
  [127, 147]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [127, 149],
  [133, 135],
  [133, 137],
  [135, 139],
  [135, 141],
  [135, 143],
  [135, 147],
  [135, 149],
  [137, 141],
  [137, 143],
  [137, 147],
  [137, 149],
  [153, 155],
  [153, 157],
  [153, 159],
  [153, 169],
  [153, 171],
  [153, 173],
  [153, 177],
  [153, 179]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [155, 157],
  [155, 165],
  [155, 167],
  [155, 169],
  [155, 177],
  [155, 179],
  [157, 159],
  [157, 165],
  [157, 169],
  [157, 171],
  [157, 173],
  [157, 177],
  [157, 179],
  [159, 165],
  [159, 167],
  [159, 177],
  [165, 169],
  [165, 171],
  [165, 173],
  [165, 177]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [165, 179],
  [167, 169],
  [167, 171],
  [167, 173],
  [167, 177],
  [167, 179],
  [169, 171],
  [169, 177],
  [169, 179],
  [171, 177],
  [171, 179],
  [173, 177],
  [173, 179],
  [177, 179],
  [181, 185],
  [181, 187],
  [181, 189],
  [181, 191],
  [181, 195],
  [181, 199]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [181, 201],
  [181, 203],
  [181, 205],
  [185, 187],
  [185, 189],
  [185, 191],
  [185, 195],
  [185, 197],
  [185, 199],
  [185, 201],
  [185, 203],
  [185, 205],
  [185, 207],
  [187, 189],
  [187, 191],
  [187, 201],
  [187, 203],
  [187, 205],
  [189, 191],
  [189, 195]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [189, 197],
  [189, 199],
  [189, 201],
  [189, 203],
  [189, 205],
  [189, 207],
  [191, 195],
  [191, 197],
  [191, 199],
  [191, 201],
  [191, 203],
  [191, 205],
  [191, 207],
  [195, 201],
  [195, 203],
  [195, 205],
  [197, 201],
  [197, 203],
  [197, 205],
  [199, 201]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [199, 203],
  [199, 205],
  [199, 207],
  [201, 205],
  [201, 207],
  [203, 205],
  [203, 207],
  [205, 207],
  [271, 283],
  [271, 291],
  [271, 293],
  [271, 295],
  [279, 283],
  [279, 295],
  [279, 299],
  [281, 283],
  [281, 295],
  [281, 299],
  [283, 291],
  [283, 293]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [283, 297],
  [283, 299],
  [291, 297],
  [291, 299],
  [293, 295],
  [293, 297],
  [293, 299],
  [295, 297],
  [295, 299],
  [301, 303],
  [301, 309],
  [301, 311],
  [301, 315],
  [301, 317],
  [301, 325],
  [303, 309],
  [303, 311],
  [303, 313],
  [303, 319],
  [303, 327]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [303, 329],
  [309, 313],
  [309, 315],
  [309, 317],
  [309, 319],
  [309, 325],
  [309, 327],
  [309, 329],
  [311, 313],
  [311, 315],
  [311, 317],
  [311, 325],
  [311, 327],
  [311, 329],
  [313, 315],
  [313, 317],
  [313, 325],
  [315, 319],
  [315, 327],
  [315, 329]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [317, 325],
  [317, 327],
  [317, 329],
  [319, 325],
  [325, 327],
  [325, 329],
  [331, 333],
  [331, 341],
  [331, 345],
  [331, 347],
  [331, 355],
  [333, 341],
  [333, 343],
  [333, 357],
  [333, 359],
  [341, 343],
  [341, 345],
  [341, 347],
  [341, 349],
  [341, 355]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [341, 357],
  [341, 359],
  [343, 345],
  [343, 347],
  [343, 355],
  [345, 349],
  [345, 357],
  [345, 359],
  [347, 357],
  [347, 359],
  [349, 355],
  [355, 357],
  [355, 359],
  [391, 415],
  [395, 399],
  [395, 415],
  [395, 419],
  [399, 409],
  [399, 411],
  [399, 413]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [399, 415],
  [399, 419],
  [409, 415],
  [409, 419],
  [411, 415],
  [411, 419],
  [413, 415],
  [413, 419],
  [415, 419],
  [421, 431],
  [421, 445],
  [427, 429],
  [427, 431],
  [427, 441],
  [427, 443],
  [427, 445],
  [429, 435],
  [429, 437],
  [429, 439],
  [429, 441]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [429, 443],
  [429, 445],
  [431, 435],
  [431, 437],
  [431, 439],
  [431, 441],
  [431, 443],
  [431, 445],
  [431, 447],
  [435, 437],
  [435, 441],
  [435, 443],
  [435, 445],
  [437, 441],
  [437, 443],
  [437, 445],
  [439, 441],
  [439, 443],
  [439, 445],
  [441, 443]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [441, 445],
  [443, 445],
  [445, 447],
  [62, 68, 70, 74, 76, 82, 84],
  [332, 340, 344, 346, 354],
  [302, 308, 310, 314, 316, 324],
  [184, 186, 188, 190, 194, 196, 198, 200, 202, 204],
  [398, 414, 418, 420, 426, 434, 436, 438, 440, 442, 446],
  [62, 68, 74, 76, 78, 82, 84, 124, 132, 146, 148],
  [62, 74, 76, 82, 84, 94, 100, 102, 108, 116, 118],
  [102, 110, 112, 116, 118, 426, 430, 434, 436, 438, 444],
  [428, 430, 434, 438, 440, 442, 444],
  [60, 62, 68, 70, 74, 76, 78, 82, 154, 176, 178],
  [100, 112, 116, 152, 154, 156, 164, 166, 168, 170, 178],
  [300, 308, 310, 312, 326, 328, 434, 436, 438, 440, 444],
  [60, 62, 68, 70, 74, 76, 78, 82, 86, 88, 154, 180, 186, 188, 190, 194, 196, 198, 200, 202, 206],
  [184, 188, 190, 200, 202, 204],
  [180, 184, 186, 188, 190, 194, 196, 198, 200, 202, 206],
  [178, 420, 426, 428, 430, 434, 436, 438, 440, 442, 446],
  [60, 68, 70, 72, 76, 78, 82, 86, 184, 194, 204]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [100, 102, 110, 112, 116, 184, 186, 194, 196, 198, 204],
  [94, 100, 110, 112, 116, 118, 152, 156, 164, 166, 168],
  [428, 430, 440, 442, 444],
  [94, 100, 108, 110, 112, 116, 118, 152, 156, 164, 166],
  [152, 154, 168, 170, 172, 178, 330, 340, 344, 346, 356],
  [330, 340, 342, 356, 358, 434, 436, 438, 440, 442, 444],
  [124, 132, 140, 142, 146, 148, 332, 344, 346, 348, 354],
  [152, 154, 164, 170, 172, 178, 330, 340, 346, 348, 356],
  [94, 100, 110, 112, 116, 152, 156, 164, 166, 168, 178],
  [154, 168, 170, 172, 178, 330, 332, 340, 344, 346, 356],
  [300, 312, 316, 318, 326, 328, 428, 430, 434, 440, 444],
  [60, 72, 76, 78, 82, 86, 88, 428, 430, 434, 444],
  [60, 72, 86, 88, 428, 430, 434, 436, 438, 442, 444],
  [100, 116, 152, 154, 156, 164, 166, 168, 170, 172, 178],
  [300, 308, 312, 326, 328, 430, 434, 436, 438, 440, 444],
  [330, 342, 356, 358, 430, 434, 436, 438, 440, 442, 444],
  [94, 100, 102, 108, 110, 116, 118, 302, 314, 316, 324],
  [60, 68, 70, 72, 82, 86, 88, 434, 436, 438, 444],
  [94, 102, 110, 112, 116, 118],
  [100, 102, 116, 184, 186, 194, 196, 198, 200, 202, 204]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [126, 134, 136, 138, 152, 154, 158, 170, 172, 176, 178],
  [122, 126, 134, 136, 154, 158, 168, 170, 172, 176, 178],
  [60, 68, 72, 76, 78, 82, 86, 184, 190, 194, 204],
  [94, 100, 102, 108, 110, 112, 118, 390, 394, 398, 408, 410, 412, 418],
  [180, 186, 194, 196, 206, 394, 398, 408, 410, 412, 414],
  [330, 332, 344, 346, 356, 394, 408, 410, 412, 414, 418],
  [94, 100, 110, 112, 118, 152, 156, 164, 166, 168, 176],
  [62, 70, 74, 76, 78, 84, 94, 102, 112, 116, 118],
  [94, 102, 108, 110, 112, 116, 186, 190, 194, 196, 204],
  [124, 132, 138, 140, 142, 146, 186, 188, 194, 196, 204, 332, 344, 346, 354, 358],
  [100, 102, 112, 116, 118, 426, 434, 436, 438, 440, 444],
  [92, 100, 104, 106, 108, 112, 116, 118, 154, 156, 170, 180, 188, 190, 194, 196, 198, 202, 206, 282, 290, 294],
  [270, 278, 280, 282, 290, 292, 296, 298],
  [270, 282, 296, 298],
  [152, 164, 166, 168, 270, 278, 280, 290, 292, 296, 298],
  [194, 196, 198, 204, 270, 278, 280, 282, 290, 292, 296],
  [152, 164, 166, 168, 176, 270, 278, 280, 290, 292, 298],
  [92, 100, 104, 106, 108, 116, 118, 154, 156, 170, 172, 180, 188, 190, 194, 196, 198, 206, 282, 290, 292, 294],
  [331],
  [414, 418, 344, 346, 356, 332, 420, 426, 434, 436, 438, 440, 442, 446]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [197],
  [101],
  [441, 444, 102, 110, 112, 118, 438, 116],
  [291],
  [181, 102, 116],
  [185, 282, 104, 118, 92, 106, 180, 172, 156, 108, 116, 194, 198, 154, 170, 292, 294],
  [271, 186, 172, 156, 116, 194, 198, 154, 170, 102, 110, 112, 118],
  [184, 186, 194, 198, 116, 102, 110, 112],
  [282, 270, 112, 104, 116, 118, 106, 108, 180, 156, 188, 92, 194, 198, 202, 206, 154, 170, 190],
  [186, 166, 168, 152, 164, 112, 116, 118, 156, 194, 198, 154, 170, 102, 110, 172],
  [187],
  [445, 178],
  [429, 434, 102, 112, 118, 444, 438, 440, 116],
  [434, 442, 102, 112, 118, 444, 438, 440, 116],
  [442, 438, 440, 102, 112, 118, 444, 116],
  [438, 440, 102, 112, 118, 444, 116],
  [440, 444, 102, 112, 118, 116],
  [75, 434, 436, 438, 444],
  [63, 444, 438, 434, 436],
  [71, 204, 184, 190, 194]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [340, 356, 178, 152, 170, 172, 164, 346, 154, 168],
  [126, 134, 152, 136, 154, 158, 170, 172, 176, 178, 168],
  [127, 354, 344, 188, 194, 204, 332, 346, 358],
  [147, 126, 178, 154, 158, 168, 170, 172, 176],
  [135, 354, 344, 188, 194, 204, 332, 346, 358],
  [347, 440, 442, 444, 438, 434, 436],
  [343],
  [172, 170, 154, 178, 346, 340, 344, 332],
  [309, 108, 116, 94, 118, 102, 110],
  [325, 308, 440, 444, 434, 436, 438],
  [327],
  [60, 70, 154, 176, 178, 428, 430, 442, 72, 434, 436, 438, 86],
  [61, 118, 116, 94, 102, 108],
  [83, 60, 176, 178, 428, 430, 442, 154, 434, 436, 438],
  [117, 164, 166, 152, 156, 168, 176],
  [69, 118, 116, 94, 102, 108],
  [317, 440, 444, 434, 430, 436, 438],
  [313],
  [437, 300, 316, 318, 328],
  [314, 310, 440, 444, 316, 308, 434, 324]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [310, 324, 440, 444, 316, 308, 434],
  [430, 328, 440, 444, 434, 318, 316, 300, 308],
  [340, 170, 178, 168, 164, 346, 172, 154, 152],
  [137, 354, 344, 332, 348, 346],
  [149, 176, 178, 154, 158, 168, 170, 172],
  [127, 354, 344, 348, 332, 346],
  [157, 164, 152, 154, 178, 168, 346],
  [164, 152, 346, 154, 178, 168, 112, 94, 116, 110],
  [159, 170, 168, 112, 154, 178, 156],
  [111, 444, 440],
  [95, 444, 440],
  [171, 168, 94, 116, 112, 156, 110, 178],
  [167, 152, 136, 154, 158, 170, 126, 134, 178, 168],
  [152, 168, 136, 154, 158, 126, 178, 134, 110, 94, 116, 112, 156],
  [325, 444, 440, 434],
  [155, 110, 94, 112],
  [171, 110, 112, 94],
  [283, 164, 166, 152, 168],
  [204, 194, 270, 282, 292, 296],
  [195]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [418, 344, 94, 110, 118, 108, 102, 112, 346, 356, 332, 420, 426, 434, 436, 438, 440, 442, 446],
  [419, 206, 180],
  [308, 430, 440, 444, 438, 436, 434],
  [443],
  [359],
  [357],
  [207],
  [181],
  [117, 112, 110, 426, 94, 346, 332, 344, 434, 436, 438, 440, 420, 446],
  [157, 346],
  [292, 282, 204, 188, 156, 118, 116, 106, 104, 108, 92, 172, 198, 190, 154, 170],
  [282, 116, 188, 156, 118, 204, 106, 104, 108, 92, 172, 198, 190, 154, 170],
  [83, 428, 178, 176, 434, 154, 430, 436, 438],
  [73],
  [439, 434, 60, 86, 76, 78, 88, 82, 444],
  [435],
  [89],
  [444, 428, 76, 62, 70, 68, 60, 430, 82],
  [185, 198, 76, 60, 62, 68, 70, 74, 154, 82],
  [198, 74, 76, 60, 62, 68, 70, 82, 154]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [74, 154, 60, 70, 76, 68, 62, 82],
  [199, 86, 60, 82, 70, 76, 78, 68],
  [184, 86, 60, 82, 70, 76, 78, 68],
  [105, 176, 164, 156, 152, 166, 168],
  [111, 282, 156, 170, 188, 204, 154, 190, 172, 198],
  [107, 176, 164, 156, 168, 152, 166],
  [112, 118, 116, 110, 152, 164, 156, 198, 154, 170, 168, 166, 172],
  [118, 156, 116, 188, 204, 104, 106, 172, 198, 190, 154, 170, 152, 164, 168, 166],
  [179, 70, 82, 60, 76, 68, 62],
  [437, 70, 62, 76, 68, 60, 82],
  [75, 436, 444],
  [70, 68, 60, 82, 76, 62],
  [185, 116, 110, 108, 112, 94, 102],
  [119, 86, 60, 76, 82, 68, 78],
  [199, 86, 60, 76, 82, 68, 78],
  [441, 86, 60],
  [168, 178, 74, 62, 68, 76, 84, 136, 134, 126, 82, 110, 116, 94, 112, 156],
  [169, 112, 94, 116, 110, 108, 118],
  [116, 156, 110, 118, 94, 74, 62, 68, 76, 84, 136, 134, 126, 82, 198, 200, 184, 202, 204],
  [436, 438, 440, 118, 74, 62, 68, 76, 84, 82, 198, 200, 184, 202, 204, 188, 444]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [444, 204, 60, 76, 62, 68, 184, 82],
  [204, 184, 60, 76, 62, 68, 82],
  [184, 68, 76, 62, 60, 82],
  [179, 116, 188, 204, 190, 118, 198],
  [113, 74, 82, 62, 84, 76],
  [437, 78, 60, 82, 76, 86],
  [116, 68, 62, 76, 82, 60],
  [444, 112, 117, 60, 76, 78, 82, 86],
  [68, 62, 76, 82, 60],
  [110, 94, 112, 166, 176, 152, 164, 168, 156],
  [94, 166, 112, 69, 176, 152, 164, 168, 156],
  [199],
  [95],
  [69, 347, 444, 438],
  [440, 340, 444, 438],
  [76, 68, 82, 62, 74, 116],
  [164, 152, 178, 438, 112, 116, 168, 110, 156],
  [77, 441],
  [441, 176, 178, 116, 154],
  [439]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [123, 344, 354, 346, 348, 332],
  [135, 344, 354, 346, 348, 332],
  [437],
  [317, 444, 440],
  [113, 444, 440],
  [179, 110, 112],
  [444, 134, 168, 170, 154, 440],
  [185, 108, 116, 282, 104, 106, 172, 156, 118, 92, 154, 170],
  [191, 102, 116],
  [204, 184, 116, 170, 156, 111, 154, 282, 172],
  [111, 172, 170, 156, 154, 282],
  [188, 190, 172, 116, 282, 104, 106, 108, 156, 118, 92, 154, 170],
  [179],
  [440, 168, 154, 170],
  [103, 170, 156, 154],
  [168, 170, 154, 116, 156],
  [170, 154, 190, 204, 116, 156],
  [154, 190, 156, 116, 204],
  [440, 152, 168, 116, 164, 156],
  [113, 441]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [155, 116],
  [441, 116],
  [116, 204],
  [61],
  [441],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 280 then (if i < 140 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []))) else (if i < 200 then (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])) else (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD [])))) else (if i < 420 then (if i < 340 then (if i < 300 then rowsAtPart14[i-280]?.getD [] else (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD [])) else (if i < 380 then (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []) else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD []))) else (if i < 480 then (if i < 440 then rowsAtPart21[i-420]?.getD [] else (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD [])) else (if i < 520 then (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD []) else (if i < 540 then rowsAtPart26[i-520]?.getD [] else rowsAtPart27[i-540]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 2, 0, 1),
  (1, 2, 0, 4),
  (1, 2, 0, 5),
  (1, 2, 0, 7),
  (1, 2, 0, 8),
  (1, 2, 0, 11),
  (1, 2, 0, 12),
  (1, 2, 1, 4),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 11),
  (1, 2, 1, 13),
  (1, 2, 1, 14),
  (1, 2, 4, 5),
  (1, 2, 4, 6),
  (1, 2, 4, 7),
  (1, 2, 4, 8),
  (1, 2, 4, 9),
  (1, 2, 4, 11),
  (1, 2, 4, 12)
]

def keysAtPart1 : Array (Key) := #[
  (1, 2, 4, 13),
  (1, 2, 4, 14),
  (1, 2, 5, 6),
  (1, 2, 5, 7),
  (1, 2, 5, 8),
  (1, 2, 5, 9),
  (1, 2, 5, 11),
  (1, 2, 5, 12),
  (1, 2, 5, 13),
  (1, 2, 5, 14),
  (1, 2, 6, 7),
  (1, 2, 6, 8),
  (1, 2, 6, 11),
  (1, 2, 6, 12),
  (1, 2, 7, 8),
  (1, 2, 7, 9),
  (1, 2, 7, 11),
  (1, 2, 7, 13),
  (1, 2, 7, 14),
  (1, 2, 8, 13)
]

def keysAtPart2 : Array (Key) := #[
  (1, 2, 8, 14),
  (1, 2, 9, 12),
  (1, 2, 9, 14),
  (1, 2, 11, 13),
  (1, 2, 11, 14),
  (1, 2, 12, 13),
  (1, 2, 12, 14),
  (1, 3, 1, 2),
  (1, 3, 1, 10),
  (1, 3, 1, 11),
  (1, 3, 2, 5),
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 11),
  (1, 3, 2, 13),
  (1, 3, 2, 14),
  (1, 3, 5, 6)
]

def keysAtPart3 : Array (Key) := #[
  (1, 3, 5, 10),
  (1, 3, 5, 11),
  (1, 3, 5, 13),
  (1, 3, 5, 14),
  (1, 3, 6, 9),
  (1, 3, 6, 10),
  (1, 3, 6, 11),
  (1, 3, 6, 13),
  (1, 3, 6, 14),
  (1, 3, 7, 10),
  (1, 3, 7, 11),
  (1, 3, 7, 14),
  (1, 3, 8, 10),
  (1, 3, 8, 11),
  (1, 3, 8, 14),
  (1, 3, 9, 10),
  (1, 3, 9, 11),
  (1, 3, 9, 13),
  (1, 3, 9, 14),
  (1, 3, 10, 11)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 10, 13),
  (1, 3, 10, 14),
  (1, 3, 11, 13),
  (1, 3, 11, 14),
  (1, 3, 13, 14),
  (1, 4, 1, 2),
  (1, 4, 1, 6),
  (1, 4, 1, 9),
  (1, 4, 1, 10),
  (1, 4, 1, 11),
  (1, 4, 1, 13),
  (1, 4, 1, 14),
  (1, 4, 2, 3),
  (1, 4, 2, 7),
  (1, 4, 2, 8),
  (1, 4, 3, 6),
  (1, 4, 3, 9),
  (1, 4, 3, 10),
  (1, 4, 3, 11),
  (1, 4, 3, 13)
]

def keysAtPart5 : Array (Key) := #[
  (1, 4, 3, 14),
  (1, 4, 6, 7),
  (1, 4, 6, 8),
  (1, 4, 7, 9),
  (1, 4, 7, 10),
  (1, 4, 7, 11),
  (1, 4, 7, 13),
  (1, 4, 7, 14),
  (1, 4, 8, 10),
  (1, 4, 8, 11),
  (1, 4, 8, 13),
  (1, 4, 8, 14),
  (1, 5, 1, 2),
  (1, 5, 1, 3),
  (1, 5, 1, 4),
  (1, 5, 1, 9),
  (1, 5, 1, 10),
  (1, 5, 1, 11),
  (1, 5, 1, 13),
  (1, 5, 1, 14)
]

def keysAtPart6 : Array (Key) := #[
  (1, 5, 2, 3),
  (1, 5, 2, 7),
  (1, 5, 2, 8),
  (1, 5, 2, 9),
  (1, 5, 2, 13),
  (1, 5, 2, 14),
  (1, 5, 3, 4),
  (1, 5, 3, 7),
  (1, 5, 3, 9),
  (1, 5, 3, 10),
  (1, 5, 3, 11),
  (1, 5, 3, 13),
  (1, 5, 3, 14),
  (1, 5, 4, 7),
  (1, 5, 4, 8),
  (1, 5, 4, 13),
  (1, 5, 7, 9),
  (1, 5, 7, 10),
  (1, 5, 7, 11),
  (1, 5, 7, 13)
]

def keysAtPart7 : Array (Key) := #[
  (1, 5, 7, 14),
  (1, 5, 8, 9),
  (1, 5, 8, 10),
  (1, 5, 8, 11),
  (1, 5, 8, 13),
  (1, 5, 8, 14),
  (1, 5, 9, 10),
  (1, 5, 9, 13),
  (1, 5, 9, 14),
  (1, 5, 10, 13),
  (1, 5, 10, 14),
  (1, 5, 11, 13),
  (1, 5, 11, 14),
  (1, 5, 13, 14),
  (1, 6, 0, 2),
  (1, 6, 0, 3),
  (1, 6, 0, 4),
  (1, 6, 0, 5),
  (1, 6, 0, 7),
  (1, 6, 0, 9)
]

def keysAtPart8 : Array (Key) := #[
  (1, 6, 0, 10),
  (1, 6, 0, 11),
  (1, 6, 0, 12),
  (1, 6, 2, 3),
  (1, 6, 2, 4),
  (1, 6, 2, 5),
  (1, 6, 2, 7),
  (1, 6, 2, 8),
  (1, 6, 2, 9),
  (1, 6, 2, 10),
  (1, 6, 2, 11),
  (1, 6, 2, 12),
  (1, 6, 2, 13),
  (1, 6, 3, 4),
  (1, 6, 3, 5),
  (1, 6, 3, 10),
  (1, 6, 3, 11),
  (1, 6, 3, 12),
  (1, 6, 4, 5),
  (1, 6, 4, 7)
]

def keysAtPart9 : Array (Key) := #[
  (1, 6, 4, 8),
  (1, 6, 4, 9),
  (1, 6, 4, 10),
  (1, 6, 4, 11),
  (1, 6, 4, 12),
  (1, 6, 4, 13),
  (1, 6, 5, 7),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 7, 10),
  (1, 6, 7, 11),
  (1, 6, 7, 12),
  (1, 6, 8, 10),
  (1, 6, 8, 11),
  (1, 6, 8, 12),
  (1, 6, 9, 10)
]

def keysAtPart10 : Array (Key) := #[
  (1, 6, 9, 11),
  (1, 6, 9, 12),
  (1, 6, 9, 13),
  (1, 6, 10, 12),
  (1, 6, 10, 13),
  (1, 6, 11, 12),
  (1, 6, 11, 13),
  (1, 6, 12, 13),
  (1, 9, 0, 6),
  (1, 9, 0, 10),
  (1, 9, 0, 11),
  (1, 9, 0, 12),
  (1, 9, 4, 6),
  (1, 9, 4, 12),
  (1, 9, 4, 14),
  (1, 9, 5, 6),
  (1, 9, 5, 12),
  (1, 9, 5, 14),
  (1, 9, 6, 10),
  (1, 9, 6, 11)
]

def keysAtPart11 : Array (Key) := #[
  (1, 9, 6, 13),
  (1, 9, 6, 14),
  (1, 9, 10, 13),
  (1, 9, 10, 14),
  (1, 9, 11, 12),
  (1, 9, 11, 13),
  (1, 9, 11, 14),
  (1, 9, 12, 13),
  (1, 9, 12, 14),
  (1, 10, 0, 1),
  (1, 10, 0, 4),
  (1, 10, 0, 5),
  (1, 10, 0, 7),
  (1, 10, 0, 8),
  (1, 10, 0, 12),
  (1, 10, 1, 4),
  (1, 10, 1, 5),
  (1, 10, 1, 6),
  (1, 10, 1, 9),
  (1, 10, 1, 13)
]

def keysAtPart12 : Array (Key) := #[
  (1, 10, 1, 14),
  (1, 10, 4, 6),
  (1, 10, 4, 7),
  (1, 10, 4, 8),
  (1, 10, 4, 9),
  (1, 10, 4, 12),
  (1, 10, 4, 13),
  (1, 10, 4, 14),
  (1, 10, 5, 6),
  (1, 10, 5, 7),
  (1, 10, 5, 8),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 5, 14),
  (1, 10, 6, 7),
  (1, 10, 6, 8),
  (1, 10, 6, 12),
  (1, 10, 7, 9),
  (1, 10, 7, 13),
  (1, 10, 7, 14)
]

def keysAtPart13 : Array (Key) := #[
  (1, 10, 8, 12),
  (1, 10, 8, 13),
  (1, 10, 8, 14),
  (1, 10, 9, 12),
  (1, 10, 12, 13),
  (1, 10, 12, 14),
  (1, 11, 0, 1),
  (1, 11, 0, 5),
  (1, 11, 0, 7),
  (1, 11, 0, 8),
  (1, 11, 0, 12),
  (1, 11, 1, 5),
  (1, 11, 1, 6),
  (1, 11, 1, 13),
  (1, 11, 1, 14),
  (1, 11, 5, 6),
  (1, 11, 5, 7),
  (1, 11, 5, 8),
  (1, 11, 5, 9),
  (1, 11, 5, 12)
]

def keysAtPart14 : Array (Key) := #[
  (1, 11, 5, 13),
  (1, 11, 5, 14),
  (1, 11, 6, 7),
  (1, 11, 6, 8),
  (1, 11, 6, 12),
  (1, 11, 7, 9),
  (1, 11, 7, 13),
  (1, 11, 7, 14),
  (1, 11, 8, 13),
  (1, 11, 8, 14),
  (1, 11, 9, 12),
  (1, 11, 12, 13),
  (1, 11, 12, 14),
  (1, 13, 0, 12),
  (1, 13, 2, 4),
  (1, 13, 2, 12),
  (1, 13, 2, 14),
  (1, 13, 4, 9),
  (1, 13, 4, 10),
  (1, 13, 4, 11)
]

def keysAtPart15 : Array (Key) := #[
  (1, 13, 4, 12),
  (1, 13, 4, 14),
  (1, 13, 9, 12),
  (1, 13, 9, 14),
  (1, 13, 10, 12),
  (1, 13, 10, 14),
  (1, 13, 11, 12),
  (1, 13, 11, 14),
  (1, 13, 12, 14),
  (1, 14, 0, 5),
  (1, 14, 0, 12),
  (1, 14, 3, 4),
  (1, 14, 3, 5),
  (1, 14, 3, 10),
  (1, 14, 3, 11),
  (1, 14, 3, 12),
  (1, 14, 4, 7),
  (1, 14, 4, 8),
  (1, 14, 4, 9),
  (1, 14, 4, 10)
]

def keysAtPart16 : Array (Key) := #[
  (1, 14, 4, 11),
  (1, 14, 4, 12),
  (1, 14, 5, 7),
  (1, 14, 5, 8),
  (1, 14, 5, 9),
  (1, 14, 5, 10),
  (1, 14, 5, 11),
  (1, 14, 5, 12),
  (1, 14, 5, 13),
  (1, 14, 7, 8),
  (1, 14, 7, 10),
  (1, 14, 7, 11),
  (1, 14, 7, 12),
  (1, 14, 8, 10),
  (1, 14, 8, 11),
  (1, 14, 8, 12),
  (1, 14, 9, 10),
  (1, 14, 9, 11),
  (1, 14, 9, 12),
  (1, 14, 10, 11)
]

def keysAtPart17 : Array (Key) := #[
  (1, 14, 10, 12),
  (1, 14, 11, 12),
  (1, 14, 12, 13),
  (2, 25157, 0, 0),
  (2, 28229, 0, 0),
  (2, 26181, 0, 0),
  (2, 8257, 0, 0),
  (2, 12175, 0, 0),
  (2, 24677, 0, 0),
  (2, 25205, 0, 0),
  (2, 27729, 0, 0),
  (2, 24905, 0, 0),
  (2, 4027, 0, 0),
  (2, 10289, 0, 0),
  (2, 26745, 0, 0),
  (2, 28603, 0, 0),
  (2, 9161, 0, 0),
  (2, 28607, 0, 0),
  (2, 12223, 0, 0),
  (2, 12153, 0, 0)
]

def keysAtPart18 : Array (Key) := #[
  (2, 11377, 0, 0),
  (2, 27701, 0, 0),
  (2, 25545, 0, 0),
  (2, 28213, 0, 0),
  (2, 8633, 0, 0),
  (2, 24697, 0, 0),
  (2, 27749, 0, 0),
  (2, 9017, 0, 0),
  (2, 11317, 0, 0),
  (2, 8635, 0, 0),
  (2, 27465, 0, 0),
  (2, 28489, 0, 0),
  (2, 25673, 0, 0),
  (2, 8241, 0, 0),
  (2, 26713, 0, 0),
  (2, 24665, 0, 0),
  (2, 26229, 0, 0),
  (2, 27769, 0, 0),
  (2, 27733, 0, 0),
  (2, 8305, 0, 0)
]

def keysAtPart19 : Array (Key) := #[
  (2, 937, 0, 0),
  (2, 427, 0, 0),
  (2, 12121, 0, 0),
  (2, 20085, 0, 0),
  (2, 24971, 0, 0),
  (2, 8603, 0, 0),
  (2, 19509, 0, 0),
  (2, 26709, 0, 0),
  (2, 11861, 0, 0),
  (2, 11877, 0, 0),
  (2, 26737, 0, 0),
  (2, 27571, 0, 0),
  (2, 27773, 0, 0),
  (2, 24653, 0, 0),
  (2, 27709, 0, 0),
  (2, 11389, 0, 0),
  (2, 19517, 0, 0),
  (2, 25523, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 140 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))))) else (if i < 300 then (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))) else (if i < 340 then (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0)) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(266, 333), (267, 341), (268, 345), (269, 347), (270, 355), (344, 0)],
  [(398, 331), (347, 398), (294, 395), (297, 409), (298, 411), (299, 413), (385, 0)],
  [(167, 185), (180, 189), (187, 191), (196, 201), (197, 203), (198, 205), (356, 0)],
  [(50, 95), (59, 103), (60, 111), (61, 113), (62, 117), (63, 119), (378, 0)],
  [(313, 427), (325, 431), (330, 435), (333, 437), (350, 0)],
  [(209, 271), (218, 283), (222, 297), (223, 299), (393, 0)],
  [(400, 197), (154, 185), (155, 187), (156, 189), (157, 191), (158, 195), (159, 199), (160, 201), (161, 203), (162, 205), (346, 0)],
  [(400, 197), (401, 101), (403, 291), (164, 189), (165, 191), (172, 207), (397, 0)],
  [(400, 197), (401, 101), (403, 291), (208, 283), (210, 293), (211, 295), (404, 181), (378, 94), (47, 93), (52, 105), (53, 107), (54, 109), (405, 185), (360, 204), (184, 189), (191, 191), (207, 207), (397, 0)],
  [(400, 197), (401, 101), (404, 181), (360, 204), (184, 189), (191, 191), (203, 201), (205, 203), (207, 207), (357, 0)],
  [(400, 197), (401, 101), (403, 291), (391, 294), (213, 279), (216, 281), (224, 293), (227, 297), (228, 299), (392, 0)],
  [(401, 101), (403, 291), (404, 181), (378, 94), (407, 184), (406, 271), (353, 178), (47, 93), (52, 105), (53, 107), (54, 109), (164, 189), (165, 191), (170, 203), (172, 207), (153, 177), (408, 282), (212, 279), (215, 281), (219, 293), (221, 299), (396, 0)],
  [(163, 185), (173, 189), (174, 191), (175, 201), (176, 203), (177, 205), (356, 0)],
  [(310, 421), (315, 427), (321, 429), (327, 431), (332, 435), (335, 437), (338, 439), (340, 441), (341, 443), (342, 447), (358, 0)],
  [(401, 101), (311, 427), (317, 437), (390, 0)],
  [(401, 101), (412, 429), (351, 430), (312, 427), (323, 437), (390, 0)],
  [(413, 434), (316, 429), (322, 431), (362, 0)],
  [(401, 101), (414, 442), (314, 427), (331, 435), (334, 437), (390, 0)],
  [(415, 438), (318, 429), (324, 431), (337, 443), (362, 0)],
  [(3, 61), (15, 69), (23, 71), (30, 73), (36, 83), (37, 87), (38, 89), (377, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(0, 61), (7, 69), (8, 71), (9, 73), (10, 83), (11, 87), (12, 89), (377, 0)],
  [(2, 61), (13, 69), (22, 73), (24, 77), (25, 79), (26, 83), (28, 87), (382, 0)],
  [(398, 331), (364, 344), (367, 348), (285, 0)],
  [(380, 138), (381, 122), (87, 0)],
  [(400, 197), (410, 187), (92, 125), (95, 133), (96, 139), (97, 141), (98, 143), (99, 147), (389, 0)],
  [(90, 123), (106, 135), (110, 137), (381, 0)],
  [(400, 197), (410, 187), (93, 125), (101, 133), (103, 139), (104, 141), (105, 143), (106, 147), (389, 0)],
  [(398, 331), (277, 341), (283, 343), (288, 357), (289, 359), (365, 0)],
  [(272, 333), (275, 341), (282, 345), (283, 347), (284, 355), (344, 0)],
  [(398, 331), (344, 354), (290, 349), (291, 357), (369, 168), (115, 153), (136, 165), (367, 0)],
  [(401, 101), (235, 303), (242, 315), (243, 317), (245, 325), (376, 0)],
  [(234, 301), (251, 311), (256, 313), (264, 327), (265, 329), (354, 0)],
  [(239, 303), (246, 309), (252, 311), (258, 315), (261, 317), (264, 325), (345, 0)],
  [(411, 445), (372, 88), (417, 75), (418, 63), (21, 69), (40, 77), (42, 79), (44, 83), (352, 0)],
  [(0, 63), (1, 69), (2, 71), (3, 75), (4, 77), (5, 83), (6, 85), (343, 0)],
  [(26, 71), (32, 73), (43, 87), (431, 0)],
  [(401, 101), (57, 95), (80, 111), (82, 113), (84, 119), (386, 0)],
  [(401, 101), (7, 63), (15, 75), (16, 77), (18, 83), (19, 85), (349, 0)],
  [(430, 327), (233, 301), (243, 309), (250, 311), (255, 313), (262, 329), (354, 0)],
  [(237, 303), (241, 309), (248, 311), (254, 315), (255, 317), (256, 325), (345, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(430, 327), (437, 313), (317, 429), (323, 431), (329, 435), (333, 441), (335, 445), (370, 0)],
  [(430, 327), (437, 313), (345, 302), (229, 301), (238, 319), (240, 329), (438, 437), (354, 438), (318, 429), (324, 431), (370, 0)],
  [(430, 327), (437, 313), (439, 314), (232, 301), (257, 319), (259, 329), (438, 437), (354, 438), (318, 429), (324, 431), (370, 0)],
  [(430, 327), (437, 313), (438, 437), (370, 428), (374, 438), (318, 0)],
  [(420, 356), (273, 333), (286, 345), (427, 0)],
  [(94, 125), (102, 133), (108, 141), (109, 143), (110, 147), (111, 149), (366, 0)],
  [(91, 123), (100, 127), (107, 135), (111, 137), (381, 0)],
  [(92, 125), (95, 133), (97, 141), (98, 143), (99, 147), (100, 149), (366, 0)],
  [(126, 159), (129, 171), (130, 173), (131, 177), (442, 340), (444, 149), (271, 333), (276, 345), (278, 349), (279, 355), (443, 137), (445, 127), (421, 134), (423, 147), (93, 125), (101, 133), (104, 141), (105, 143), (366, 0)],
  [(401, 101), (446, 157), (368, 166), (134, 159), (142, 171), (143, 173), (144, 177), (442, 340), (444, 149), (271, 333), (276, 345), (278, 349), (279, 355), (443, 137), (445, 127), (421, 134), (423, 147), (93, 125), (101, 133), (104, 141), (105, 143), (366, 0)],
  [(401, 101), (114, 153), (133, 165), (134, 167), (135, 177), (353, 116), (434, 0)],
  [(65, 103), (79, 113), (80, 117), (81, 119), (416, 0)],
  [(51, 103), (56, 113), (57, 117), (58, 119), (416, 0)],
  [(401, 101), (116, 153), (137, 165), (142, 167), (368, 0)],
  [(143, 173), (144, 177), (421, 0)],
  [(401, 101), (451, 171), (452, 167), (353, 164), (138, 173), (139, 177), (421, 0)],
  [(430, 327), (437, 313), (234, 301), (245, 309), (251, 311), (260, 317), (263, 319), (265, 329), (438, 437), (441, 430), (354, 438), (324, 0)],
  [(401, 101), (112, 153), (120, 157), (121, 165), (122, 167), (123, 169), (124, 177), (125, 179), (434, 117), (368, 0)],
  [(401, 101), (116, 153), (129, 157), (137, 165), (142, 167), (146, 169), (149, 177), (150, 179), (434, 117), (368, 0)],
  [(403, 291), (208, 271), (212, 279), (215, 281), (219, 293), (220, 297), (221, 299), (394, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(400, 197), (403, 291), (393, 298), (214, 279), (217, 281), (395, 198), (168, 185), (181, 189), (188, 191), (199, 201), (200, 203), (356, 0)],
  [(166, 185), (179, 189), (186, 191), (193, 201), (194, 203), (195, 205), (356, 0)],
  [(401, 101), (399, 414), (293, 391), (295, 395), (300, 399), (302, 409), (304, 411), (306, 413), (383, 0)],
  [(400, 197), (410, 187), (459, 195), (296, 395), (301, 399), (303, 409), (305, 411), (307, 413), (308, 415), (384, 0)],
  [(430, 327), (437, 313), (429, 325), (436, 317), (440, 310), (231, 301), (253, 329), (374, 0)],
  [(430, 327), (437, 313), (320, 429), (326, 431), (331, 435), (334, 437), (337, 439), (339, 441), (341, 445), (436, 317), (462, 308), (230, 301), (244, 319), (247, 329), (370, 0)],
  [(274, 333), (281, 341), (287, 345), (289, 347), (292, 355), (344, 0)],
  [(273, 333), (280, 341), (286, 345), (288, 347), (291, 355), (344, 0)],
  [(400, 197), (410, 187), (459, 195), (172, 185), (185, 189), (192, 191), (202, 199), (204, 201), (206, 203), (207, 205), (346, 0)],
  [(400, 197), (410, 187), (459, 195), (154, 185), (156, 189), (157, 191), (159, 199), (160, 201), (161, 203), (162, 205), (346, 0)],
  [(463, 443), (465, 357), (466, 207), (467, 181), (67, 103), (77, 109), (84, 119), (461, 419), (460, 0)],
  [(113, 153), (120, 155), (127, 165), (128, 169), (132, 179), (446, 0)],
  [(400, 197), (401, 101), (403, 291), (459, 195), (466, 207), (467, 181), (397, 294), (211, 271), (227, 297), (458, 0)],
  [(470, 292), (210, 271), (225, 297), (226, 299), (393, 0)],
  [(463, 443), (5, 61), (433, 0)],
  [(9, 63), (14, 69), (22, 71), (30, 75), (31, 77), (32, 83), (33, 85), (343, 0)],
  [(473, 73), (318, 429), (324, 431), (371, 0)],
  [(463, 443), (316, 429), (322, 431), (330, 441), (332, 445), (362, 0)],
  [(12, 63), (21, 69), (29, 71), (38, 75), (40, 77), (44, 83), (46, 85), (343, 0)],
  [(463, 443), (473, 73), (475, 435), (476, 89), (362, 440), (333, 437), (336, 439), (372, 86), (417, 75), (45, 85), (343, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(400, 197), (410, 187), (459, 195), (466, 207), (467, 181), (476, 89), (164, 189), (165, 191), (169, 201), (170, 203), (343, 84), (41, 79), (45, 87), (355, 0)],
  [(400, 197), (410, 187), (459, 195), (466, 207), (467, 181), (473, 73), (476, 89), (343, 84), (478, 185), (41, 79), (45, 87), (359, 204), (184, 189), (191, 191), (203, 201), (205, 203), (355, 0)],
  [(459, 195), (473, 73), (343, 84), (479, 198), (41, 79), (45, 87), (168, 185), (201, 205), (359, 0)],
  [(459, 195), (473, 73), (168, 185), (201, 205), (359, 0)],
  [(400, 197), (410, 187), (459, 195), (466, 207), (467, 181), (473, 73), (481, 199), (359, 204), (184, 189), (191, 191), (203, 201), (205, 203), (357, 0)],
  [(401, 101), (52, 95), (69, 111), (70, 113), (71, 119), (386, 0)],
  [(48, 93), (69, 105), (72, 107), (75, 109), (80, 117), (81, 119), (471, 0)],
  [(401, 101), (53, 95), (72, 111), (73, 113), (74, 119), (386, 0)],
  [(401, 101), (410, 187), (459, 195), (361, 94), (409, 102), (51, 0)],
  [(457, 283), (484, 111), (486, 112), (49, 93), (76, 109), (471, 0)],
  [(400, 197), (410, 187), (459, 195), (119, 153), (125, 155), (132, 157), (140, 165), (145, 167), (148, 169), (150, 171), (152, 173), (153, 177), (480, 74), (457, 283), (434, 117), (483, 105), (485, 107), (35, 79), (37, 87), (481, 199), (482, 184), (164, 189), (165, 191), (171, 205), (484, 111), (487, 118), (58, 95), (68, 103), (78, 109), (83, 113), (388, 0)],
  [(317, 429), (323, 431), (335, 445), (477, 0)],
  [(475, 435), (476, 89), (3, 61), (34, 77), (35, 79), (36, 83), (37, 87), (417, 438), (474, 0)],
  [(473, 73), (475, 435), (476, 89), (488, 179), (489, 437), (411, 445), (490, 75), (343, 84), (41, 79), (45, 87), (377, 438), (474, 0)],
  [(400, 197), (410, 187), (459, 195), (165, 191), (171, 205), (388, 0)],
  [(410, 187), (459, 195), (473, 73), (58, 95), (68, 103), (78, 109), (81, 111), (83, 113), (84, 117), (492, 185), (407, 198), (188, 191), (201, 205), (382, 0)],
  [(459, 195), (473, 73), (168, 185), (188, 191), (201, 205), (382, 0)],
  [(463, 443), (473, 73), (475, 435), (476, 89), (319, 429), (325, 431), (333, 437), (336, 439), (340, 445), (372, 0)],
  [(343, 70), (455, 155), (456, 171), (25, 79), (448, 159), (453, 152), (117, 173), (118, 177), (381, 122), (423, 147), (444, 149), (85, 125), (86, 133), (348, 0)],
  [(401, 101), (115, 153), (128, 157), (136, 165), (141, 167), (363, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(400, 197), (401, 101), (410, 187), (459, 195), (379, 102), (64, 109), (66, 113), (497, 169), (496, 178), (119, 153), (140, 165), (145, 167), (361, 0)],
  [(398, 331), (426, 343), (459, 195), (463, 443), (464, 359), (465, 357), (475, 435), (449, 111), (450, 95), (365, 340), (375, 430), (425, 347), (271, 333), (276, 345), (278, 349), (279, 355), (309, 421), (312, 427), (328, 447), (469, 157), (422, 127), (424, 135), (443, 137), (498, 116), (82, 113), (468, 0)],
  [(459, 195), (463, 443), (475, 435), (476, 89), (491, 70), (23, 75), (25, 79), (27, 85), (28, 87), (419, 190), (474, 439), (493, 119), (494, 199), (495, 441), (178, 189), (189, 201), (190, 203), (499, 436), (317, 429), (323, 431), (351, 0)],
  [(400, 197), (401, 101), (410, 187), (459, 195), (491, 70), (500, 444), (25, 79), (28, 87), (419, 190), (411, 178), (493, 119), (494, 199), (189, 201), (190, 203), (119, 153), (132, 157), (140, 165), (145, 167), (148, 169), (153, 177), (434, 117), (379, 102), (51, 95), (65, 111), (66, 113), (361, 0)],
  [(400, 197), (410, 187), (459, 195), (466, 207), (467, 181), (501, 204), (184, 189), (191, 191), (201, 199), (203, 201), (205, 203), (357, 0)],
  [(119, 153), (125, 155), (132, 157), (140, 165), (145, 167), (148, 169), (150, 171), (152, 173), (153, 177), (483, 105), (485, 107), (487, 0)],
  [(401, 101), (56, 95), (66, 103), (76, 109), (82, 117), (83, 119), (349, 0)],
  [(473, 73), (475, 435), (476, 89), (317, 429), (323, 431), (335, 445), (371, 0)],
  [(398, 331), (426, 343), (459, 195), (463, 443), (464, 359), (465, 357), (475, 435), (476, 89), (491, 70), (502, 184), (23, 75), (25, 79), (27, 85), (28, 87), (164, 189), (165, 191), (168, 199), (171, 205), (504, 113), (493, 119), (495, 441), (505, 437), (503, 179), (411, 445), (416, 102), (449, 111), (450, 95), (474, 439), (64, 109), (365, 340), (425, 347), (497, 169), (271, 333), (276, 345), (278, 349), (279, 355), (469, 157), (422, 127), (424, 135), (443, 137), (496, 0)],
  [(398, 331), (426, 343), (463, 443), (464, 359), (465, 357), (466, 207), (467, 181), (475, 435), (476, 89), (57, 95), (67, 103), (77, 109), (80, 111), (84, 119), (495, 441), (505, 437), (461, 419), (474, 439), (365, 340), (375, 430), (425, 347), (271, 333), (276, 345), (309, 421), (312, 427), (328, 447), (460, 0)],
  [(401, 101), (491, 70), (506, 116), (25, 79), (28, 87), (57, 95), (80, 111), (82, 113), (84, 119), (507, 444), (411, 178), (119, 153), (132, 157), (140, 165), (145, 167), (148, 169), (153, 177), (386, 0)],
  [(400, 197), (401, 101), (410, 187), (459, 195), (434, 117), (386, 118), (68, 103), (78, 109), (492, 185), (407, 198), (188, 191), (201, 205), (388, 0)],
  [(7, 63), (13, 71), (15, 75), (16, 77), (17, 79), (19, 85), (434, 117), (509, 110), (65, 103), (81, 119), (387, 0)],
  [(168, 185), (181, 189), (188, 191), (199, 201), (200, 203), (201, 205), (356, 0)],
  [(410, 187), (459, 195), (511, 199), (51, 103), (55, 111), (56, 113), (57, 117), (58, 119), (407, 184), (164, 189), (165, 191), (171, 205), (503, 179), (411, 445), (416, 440), (336, 439), (402, 0)],
  [(398, 331), (426, 343), (463, 443), (464, 359), (465, 357), (475, 435), (1, 61), (16, 77), (17, 79), (18, 83), (20, 87), (277, 341), (495, 441), (505, 437), (365, 0)],
  [(398, 331), (426, 343), (463, 443), (464, 359), (465, 357), (475, 435), (365, 436), (317, 429), (323, 431), (351, 0)],
  [(508, 60), (2, 71), (6, 85), (343, 0)],
  [(401, 101), (463, 443), (473, 73), (475, 435), (476, 89), (512, 95), (411, 445), (368, 166), (455, 155), (144, 177), (447, 346), (277, 341), (513, 69), (514, 440), (319, 429), (325, 431), (333, 437), (417, 75), (418, 63), (472, 83), (515, 76), (4, 61), (39, 87), (372, 0)],
  [(4, 61), (39, 87), (495, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(463, 443), (473, 73), (475, 435), (476, 89), (319, 429), (325, 431), (333, 437), (336, 439), (340, 445), (517, 77), (472, 83), (417, 75), (418, 63), (515, 68), (1, 61), (20, 87), (372, 0)],
  [(463, 443), (318, 429), (324, 431), (336, 441), (338, 445), (362, 0)],
  [(85, 125), (86, 133), (88, 141), (89, 143), (90, 147), (91, 149), (366, 0)],
  [(93, 125), (101, 133), (104, 141), (105, 143), (106, 147), (107, 149), (366, 0)],
  [(463, 443), (475, 435), (519, 439), (317, 429), (323, 431), (333, 441), (335, 445), (351, 0)],
  [(430, 327), (437, 313), (475, 435), (519, 439), (522, 437), (233, 301), (243, 309), (250, 311), (262, 329), (354, 0)],
  [(401, 101), (475, 435), (512, 95), (66, 103), (76, 109), (79, 111), (82, 117), (83, 119), (523, 317), (454, 325), (428, 309), (440, 310), (236, 303), (249, 315), (376, 0)],
  [(512, 95), (119, 153), (132, 157), (140, 165), (145, 167), (148, 169), (153, 177), (509, 0)],
  [(398, 331), (426, 343), (463, 443), (464, 359), (465, 357), (475, 435), (512, 95), (519, 439), (522, 437), (449, 111), (524, 113), (514, 340), (375, 430), (425, 347), (525, 179), (271, 333), (276, 345), (278, 349), (279, 355), (309, 421), (312, 427), (328, 447), (469, 157), (443, 137), (445, 127), (520, 123), (468, 117), (448, 159), (453, 152), (117, 173), (118, 177), (381, 0)],
  [(511, 199), (164, 189), (165, 191), (171, 205), (471, 0)],
  [(400, 197), (401, 101), (410, 187), (459, 195), (511, 199), (165, 185), (189, 201), (190, 203), (191, 205), (379, 0)],
  [(400, 197), (401, 101), (410, 187), (459, 195), (511, 199), (48, 93), (65, 103), (69, 105), (72, 107), (75, 109), (81, 119), (528, 191), (471, 188), (182, 201), (183, 203), (379, 0)],
  [(400, 197), (410, 187), (459, 195), (466, 207), (467, 181), (511, 199), (48, 93), (65, 103), (69, 105), (72, 107), (75, 109), (80, 117), (81, 119), (528, 191), (527, 185), (529, 204), (184, 189), (203, 201), (205, 203), (357, 0)],
  [(400, 197), (410, 187), (459, 195), (466, 207), (467, 181), (511, 199), (527, 185), (471, 204), (203, 201), (205, 203), (357, 0)],
  [(400, 197), (401, 101), (410, 187), (459, 195), (511, 199), (512, 95), (119, 153), (125, 155), (132, 157), (140, 165), (145, 167), (148, 169), (150, 171), (152, 173), (153, 177), (457, 283), (434, 117), (483, 105), (485, 107), (530, 111), (509, 112), (49, 93), (66, 103), (76, 109), (83, 119), (528, 191), (527, 185), (531, 188), (182, 201), (183, 203), (184, 205), (379, 0)],
  [(398, 331), (426, 343), (463, 443), (464, 359), (465, 357), (475, 435), (519, 439), (522, 437), (532, 179), (411, 445), (365, 340), (425, 347), (526, 134), (271, 333), (276, 345), (278, 349), (279, 355), (521, 0)],
  [(512, 95), (519, 439), (532, 179), (64, 109), (65, 111), (66, 113), (67, 117), (68, 119), (497, 169), (533, 440), (518, 176), (118, 153), (139, 165), (516, 0)],
  [(401, 101), (532, 179), (533, 440), (518, 176), (118, 153), (139, 165), (144, 167), (151, 173), (373, 0)],
  [(400, 197), (410, 187), (459, 195), (512, 95), (532, 179), (534, 103), (535, 168), (411, 445), (147, 177), (518, 441), (449, 111), (524, 113), (378, 118), (388, 108), (78, 0)],
  [(401, 101), (512, 95), (532, 179), (536, 170), (411, 445), (116, 153), (137, 165), (142, 167), (146, 169), (149, 177), (518, 441), (449, 111), (524, 113), (368, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(519, 439), (532, 179), (411, 445), (449, 111), (524, 113), (516, 0)],
  [(463, 443), (473, 73), (475, 435), (476, 89), (512, 95), (519, 439), (522, 437), (66, 103), (76, 109), (82, 117), (83, 119), (319, 429), (325, 431), (340, 445), (517, 77), (432, 61), (435, 69), (418, 63), (372, 86), (506, 82), (43, 0)],
  [(401, 101), (463, 443), (473, 73), (475, 435), (476, 89), (512, 95), (519, 439), (522, 437), (532, 179), (112, 153), (120, 157), (121, 165), (122, 167), (123, 169), (124, 177), (411, 445), (538, 440), (417, 75), (418, 63), (319, 429), (325, 431), (517, 77), (539, 113), (368, 110), (510, 69), (65, 103), (75, 109), (81, 119), (515, 82), (432, 61), (43, 87), (372, 0)],
  [(401, 101), (532, 179), (539, 113), (540, 155), (518, 176), (118, 153), (131, 157), (139, 165), (144, 167), (147, 169), (149, 171), (353, 0)],
  [(463, 443), (475, 435), (512, 95), (519, 439), (522, 437), (532, 179), (540, 155), (541, 441), (411, 445), (425, 347), (449, 111), (524, 113), (469, 157), (456, 171), (537, 190), (534, 103), (528, 0)],
  [(0, 63), (1, 69), (2, 71), (3, 75), (4, 77), (5, 83), (6, 85), (343, 0)],
  [(475, 435), (519, 439), (522, 437), (543, 61), (340, 445), (517, 77), (495, 86), (418, 63), (20, 69), (43, 83), (508, 0)],
  [(398, 331), (410, 187), (426, 343), (459, 195), (463, 443), (464, 359), (465, 357), (475, 435), (511, 199), (512, 95), (519, 439), (522, 437), (532, 179), (544, 441), (411, 445), (365, 340), (375, 430), (425, 347), (449, 111), (524, 113), (271, 333), (276, 345), (309, 421), (312, 427), (328, 447), (469, 157), (455, 155), (456, 171), (468, 117), (534, 103), (542, 204), (407, 184), (171, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 478 then (if i < 438 then (if i < 418 then hintsAtPart0[i-398]?.getD [] else hintsAtPart1[i-418]?.getD []) else (if i < 458 then hintsAtPart2[i-438]?.getD [] else hintsAtPart3[i-458]?.getD [])) else (if i < 518 then (if i < 498 then hintsAtPart4[i-478]?.getD [] else hintsAtPart5[i-498]?.getD []) else (if i < 538 then hintsAtPart6[i-518]?.getD [] else hintsAtPart7[i-538]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (398+i)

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
theorem allSeedsChunk384 : (List.range' 384 14).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 398) : testSeed i = true := by
  have partition : List.range 398 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 14) := by decide +kernel
  have all : (List.range 398).all testSeed = true := by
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
theorem allRupChunk108 : (List.range' 108 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk120 : (List.range' 120 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk132 : (List.range' 132 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk144 : (List.range' 144 4).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 148) : testRup i = true := by
  have partition : List.range 148 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 4) := by decide +kernel
  have all : (List.range 148).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 398 545 allSeeds
  · intro j lo hi
    have check := allRup (j-398) (by omega)
    have e : 398+(j-398) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29941_aux

theorem PEqualNP.Outside.L_lib_29941 :
    let N : List (List ℕ) := [[5, 13], [2, 7], [3, 10], [0, 4], [0, 5], [6, 12], [1, 14], [2, 8], [3, 9], [2, 3], [3, 11], [3, 4], [1, 6], [5, 6], [1, 2]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 12 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29941_aux.verified M hM
