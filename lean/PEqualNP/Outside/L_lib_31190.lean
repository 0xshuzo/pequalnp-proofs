import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_31190_aux
def base : List (List ℕ) := [[1, 3], [2, 10], [0, 12], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 11], [0, 2], [0, 13], [1, 14], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 1]]
def n : ℕ := 25
def s : ℕ := 5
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
  [51, 63],
  [51, 65],
  [51, 67],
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
  [51, 93],
  [51, 95],
  [51, 97],
  [51, 99],
  [57, 63],
  [57, 65],
  [57, 67]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [57, 73],
  [57, 75],
  [57, 77],
  [57, 79],
  [57, 81],
  [57, 83],
  [57, 85],
  [57, 87],
  [57, 89],
  [57, 91],
  [57, 93],
  [57, 95],
  [57, 97],
  [57, 99],
  [59, 63],
  [59, 65],
  [59, 67],
  [59, 73],
  [59, 75],
  [59, 77]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [59, 79],
  [59, 81],
  [59, 83],
  [59, 85],
  [59, 87],
  [59, 89],
  [59, 91],
  [59, 93],
  [59, 95],
  [59, 97],
  [59, 99],
  [61, 65],
  [61, 67],
  [61, 73],
  [61, 75],
  [61, 77],
  [63, 65],
  [63, 67],
  [63, 73],
  [63, 77]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [63, 79],
  [63, 81],
  [63, 83],
  [63, 85],
  [63, 87],
  [65, 69],
  [65, 75],
  [65, 77],
  [65, 79],
  [65, 81],
  [65, 83],
  [65, 87],
  [65, 99],
  [67, 69],
  [67, 73],
  [67, 75],
  [67, 77],
  [67, 79],
  [67, 81],
  [67, 83]
]

def rowsAtPart4 : Array (List ℕ) := #[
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
  [73, 75],
  [73, 77],
  [73, 79],
  [73, 81],
  [73, 83],
  [73, 85],
  [73, 87],
  [73, 89],
  [73, 91],
  [73, 93]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [73, 95],
  [73, 97],
  [73, 99],
  [75, 79],
  [75, 87],
  [75, 89],
  [75, 91],
  [75, 93],
  [75, 95],
  [75, 97],
  [75, 99],
  [77, 79],
  [77, 83],
  [77, 85],
  [77, 87],
  [79, 83],
  [79, 85],
  [79, 87],
  [103, 107],
  [103, 109]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [103, 111],
  [103, 113],
  [103, 117],
  [103, 119],
  [107, 111],
  [107, 117],
  [107, 119],
  [107, 121],
  [107, 123],
  [107, 127],
  [107, 129],
  [107, 131],
  [107, 133],
  [107, 135],
  [107, 137],
  [107, 139],
  [107, 141],
  [107, 143],
  [107, 145],
  [107, 147]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [107, 149],
  [109, 115],
  [109, 121],
  [109, 123],
  [109, 127],
  [109, 129],
  [109, 131],
  [109, 133],
  [109, 135],
  [109, 137],
  [109, 139],
  [109, 141],
  [109, 143],
  [109, 145],
  [109, 147],
  [109, 149],
  [111, 115],
  [111, 121],
  [111, 123],
  [111, 127]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [111, 129],
  [111, 131],
  [111, 133],
  [111, 135],
  [111, 137],
  [111, 139],
  [111, 141],
  [111, 143],
  [111, 145],
  [111, 147],
  [111, 149],
  [113, 115],
  [113, 121],
  [113, 123],
  [113, 127],
  [113, 129],
  [113, 131],
  [113, 133],
  [113, 135],
  [113, 137]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [113, 139],
  [113, 141],
  [113, 143],
  [113, 145],
  [113, 147],
  [113, 149],
  [115, 119],
  [117, 121],
  [117, 123],
  [117, 127],
  [117, 129],
  [117, 131],
  [117, 133],
  [117, 135],
  [117, 137],
  [117, 139],
  [117, 141],
  [117, 143],
  [117, 145],
  [117, 147]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [117, 149],
  [119, 121],
  [119, 123],
  [119, 127],
  [119, 129],
  [119, 131],
  [119, 133],
  [119, 135],
  [119, 137],
  [119, 139],
  [119, 141],
  [119, 143],
  [119, 145],
  [119, 147],
  [119, 149],
  [121, 129],
  [121, 131],
  [121, 133],
  [121, 135],
  [121, 147]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [123, 127],
  [123, 129],
  [123, 131],
  [123, 133],
  [123, 135],
  [123, 143],
  [123, 145],
  [123, 147],
  [127, 129],
  [127, 131],
  [127, 133],
  [127, 135],
  [127, 137],
  [127, 139],
  [127, 141],
  [127, 143],
  [127, 145],
  [127, 147],
  [127, 149],
  [129, 137]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [129, 139],
  [129, 141],
  [129, 143],
  [129, 145],
  [131, 137],
  [131, 139],
  [131, 141],
  [131, 143],
  [131, 145],
  [133, 137],
  [133, 139],
  [133, 141],
  [133, 143],
  [133, 145],
  [141, 145],
  [143, 149],
  [145, 149],
  [147, 149],
  [301, 303],
  [301, 317]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [301, 319],
  [301, 325],
  [301, 327],
  [301, 329],
  [301, 331],
  [301, 333],
  [301, 335],
  [303, 307],
  [303, 309],
  [303, 317],
  [303, 321],
  [303, 323],
  [303, 329],
  [303, 331],
  [303, 333],
  [303, 335],
  [303, 337],
  [307, 325],
  [307, 327],
  [309, 325]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [309, 327],
  [317, 325],
  [317, 327],
  [319, 323],
  [321, 325],
  [321, 327],
  [323, 325],
  [323, 327],
  [323, 329],
  [323, 331],
  [323, 333],
  [323, 335],
  [325, 329],
  [325, 331],
  [325, 333],
  [325, 335],
  [325, 337],
  [325, 339],
  [325, 341],
  [325, 343]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [325, 345],
  [325, 347],
  [325, 349],
  [327, 329],
  [327, 331],
  [327, 333],
  [327, 335],
  [327, 337],
  [451, 465],
  [451, 471],
  [451, 473],
  [451, 475],
  [451, 477],
  [451, 479],
  [451, 481],
  [451, 483],
  [451, 485],
  [451, 487],
  [451, 489],
  [451, 491]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [451, 493],
  [451, 495],
  [451, 497],
  [451, 499],
  [457, 465],
  [459, 465],
  [461, 465],
  [465, 471],
  [465, 473],
  [465, 475],
  [465, 477],
  [465, 479],
  [465, 481],
  [465, 483],
  [465, 485],
  [465, 487],
  [465, 489],
  [465, 491],
  [465, 493],
  [465, 495]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [465, 497],
  [465, 499],
  [501, 507],
  [501, 509],
  [501, 511],
  [501, 513],
  [501, 517],
  [501, 519],
  [501, 525],
  [501, 527],
  [501, 529],
  [501, 531],
  [501, 533],
  [501, 535],
  [501, 537],
  [501, 539],
  [501, 541],
  [501, 543],
  [501, 545],
  [501, 547]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [501, 549],
  [507, 513],
  [507, 515],
  [507, 517],
  [507, 519],
  [507, 525],
  [507, 527],
  [507, 529],
  [507, 531],
  [507, 533],
  [507, 535],
  [507, 537],
  [507, 539],
  [507, 541],
  [507, 543],
  [507, 545],
  [507, 547],
  [507, 549],
  [509, 513],
  [509, 515]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [509, 517],
  [509, 519],
  [509, 525],
  [509, 527],
  [509, 529],
  [509, 531],
  [509, 533],
  [509, 535],
  [509, 537],
  [509, 539],
  [509, 541],
  [509, 543],
  [509, 545],
  [509, 547],
  [509, 549],
  [511, 515],
  [511, 517],
  [511, 539],
  [511, 545],
  [511, 547]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [511, 549],
  [513, 515],
  [513, 517],
  [513, 519],
  [513, 539],
  [513, 545],
  [515, 519],
  [515, 525],
  [515, 527],
  [515, 529],
  [515, 531],
  [515, 533],
  [515, 537],
  [517, 537],
  [517, 539],
  [517, 541],
  [517, 543],
  [517, 545],
  [517, 547],
  [517, 549]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [519, 539],
  [519, 545],
  [519, 547],
  [519, 549],
  [525, 539],
  [525, 545],
  [525, 547],
  [525, 549],
  [527, 539],
  [527, 545],
  [527, 547],
  [527, 549],
  [529, 539],
  [529, 545],
  [529, 547],
  [529, 549],
  [531, 539],
  [531, 545],
  [531, 547],
  [531, 549]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [533, 539],
  [533, 545],
  [533, 547],
  [533, 549],
  [537, 549],
  [553, 557],
  [553, 559],
  [553, 563],
  [553, 567],
  [553, 569],
  [557, 565],
  [559, 565],
  [561, 565],
  [563, 565],
  [565, 567],
  [565, 575],
  [565, 579],
  [565, 581],
  [565, 583],
  [565, 585]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [565, 587],
  [565, 589],
  [565, 591],
  [565, 593],
  [565, 595],
  [565, 597],
  [565, 599],
  [1205, 1209],
  [1205, 1219],
  [1205, 1221],
  [1205, 1223],
  [1207, 1211],
  [1207, 1219],
  [1207, 1221],
  [1207, 1223],
  [1209, 1215],
  [1209, 1221],
  [1209, 1223],
  [1211, 1215],
  [1211, 1221]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [1211, 1223],
  [1215, 1219],
  [1215, 1221],
  [1215, 1223],
  [1219, 1221],
  [1219, 1223],
  [1221, 1223],
  [1206, 1208, 1210, 1218, 1220, 1222],
  [1210, 1218, 1220, 1222],
  [1206, 1214, 1220, 1222],
  [58, 62, 64, 66, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 1206, 1210, 1218],
  [50, 56, 58, 62, 64, 66, 72, 74, 76, 78],
  [62, 64, 66, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 1206, 1208, 1210, 1218],
  [50, 56, 58, 60, 62, 66, 68, 72, 74, 76, 78, 80, 82],
  [50, 56, 58, 62, 64, 66, 72, 74, 82, 84, 86],
  [50, 56, 58, 60, 62, 66, 68, 72, 86, 88, 90, 92, 94, 96, 98],
  [506, 508, 510, 512, 516, 518, 524, 526, 528, 530, 532, 534, 536, 538, 540, 542, 544, 546, 548, 1214, 1220],
  [500, 506, 508, 510, 512, 536, 538, 540, 542, 544, 546, 548],
  [500, 506, 508, 510, 512, 516, 518, 524, 526, 528, 530, 532],
  [102, 106, 114, 120, 122, 126, 128, 130, 132, 134, 136, 138, 140, 142, 144, 146, 148]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [450, 456, 458, 460, 470, 472, 474, 476, 478, 480, 482, 484, 486, 488, 490, 492, 494, 496, 498],
  [56, 58, 60, 62, 66, 68, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 1214, 1222],
  [50, 56, 58, 60, 62, 72, 86, 88, 90, 92, 94, 96, 98],
  [512, 514, 516, 518, 524, 526, 528, 530, 532, 534, 536, 538, 540, 542, 544, 546, 548, 1206, 1208, 1210, 1220],
  [500, 506, 508, 512, 514, 516, 544, 546, 548],
  [102, 110, 118, 120, 122, 126, 128, 130, 132, 134, 136, 138, 140, 142, 144, 146, 148],
  [300, 306, 308, 316, 322, 500, 506, 508, 514, 516],
  [106, 108, 110, 112, 116, 118, 122, 128, 130, 132, 134, 136, 138, 140, 142, 144, 146, 148, 302, 320, 326, 464, 470, 476],
  [302, 324, 326, 464, 474, 476],
  [50, 56, 58, 64, 66, 72, 78, 80, 82, 84, 86, 300, 306, 308, 316, 320, 322, 328, 330, 332, 334, 336],
  [302, 316, 318, 324, 326, 328, 330, 332, 334],
  [556, 558, 562, 564, 566, 568],
  [556, 558, 560, 562, 566, 574, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598],
  [106, 108, 110, 112, 116, 118, 120, 122, 136, 138, 140, 148, 302, 326, 328, 330, 332, 334, 342, 344, 346, 464, 476, 478, 480, 482, 484, 492, 494, 496],
  [106, 108, 110, 112, 116, 118, 120, 122, 136, 138, 140, 142, 144, 302, 326, 328, 330, 332, 334, 346, 348, 464, 476, 478, 480, 482, 484, 496, 498],
  [106, 108, 110, 112, 116, 118, 126, 128, 130, 132, 302, 320, 322, 334, 336, 338, 340, 342, 344, 346, 348, 464, 470, 472, 484, 486, 488, 490, 492, 494, 496, 498],
  [300, 302, 450, 464, 552, 564, 1204, 1214],
  [1211],
  [325, 500, 518, 506, 508, 514, 516],
  [316, 306, 324, 300, 308, 302, 500, 506, 508, 514, 516]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [464, 474, 324, 326, 302, 300, 552, 564, 1204, 1214],
  [474, 326, 324, 302, 300, 552, 564, 1204, 1214],
  [475, 552, 300, 302, 564, 1204, 1214],
  [507, 1220, 1208, 1206],
  [517],
  [1207],
  [545],
  [539],
  [515, 536, 500, 508, 506, 546, 512],
  [536, 546, 500, 506, 508, 512],
  [546, 512, 500, 508, 506],
  [512, 500, 508, 506],
  [565],
  [1204, 302, 552, 300, 1214, 326, 324],
  [1205],
  [303, 500, 508, 506],
  [1215],
  [553],
  [300, 500, 506, 508],
  [301]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [148, 110, 116, 118, 122, 128, 130, 132, 134, 136, 138, 140, 142, 144, 146, 302, 326, 464, 120, 126],
  [110, 116, 118, 120, 122, 136, 138, 140, 142, 144, 302, 326, 464, 128, 130, 132, 134, 146, 126],
  [111, 120, 122, 126, 128, 130, 132, 134, 136, 138, 140, 142, 144, 146],
  [102, 106, 120, 122, 126, 128, 130, 132, 134, 136, 138, 140, 142, 144, 146, 148],
  [106, 148, 122, 128, 130, 132, 134, 136, 138, 140, 142, 144, 146, 302, 326, 464, 120, 126],
  [148, 120, 122, 126, 128, 130, 132, 134, 136, 138, 140, 142, 144, 146, 302, 326, 464],
  [120, 122, 136, 138, 140, 142, 144, 302, 326, 464, 126, 128, 130, 132, 134, 146],
  [121, 126, 128, 130, 132, 302, 320, 322, 334, 336, 338, 340, 342, 344, 346, 348, 464],
  [126, 128, 130, 132, 302, 464, 136, 138, 140, 142, 144, 326, 134, 146],
  [127, 140, 138, 136, 142, 144, 302, 326, 464],
  [109, 122, 120, 126, 136, 138, 140, 142, 144, 106],
  [147, 122, 110, 106, 118, 120, 136, 138, 140, 142, 144, 302, 326, 464],
  [113, 122, 120, 126, 136, 138, 140, 142, 144, 146, 106],
  [122, 118, 136, 138, 140, 142, 144, 106, 110, 120, 302, 326, 464],
  [118, 106, 110, 302, 464, 136, 138, 140, 142, 144, 120, 326],
  [106, 110, 136, 138, 140, 142, 144, 120, 302, 464, 326],
  [110, 120, 138, 140, 142, 144, 302, 326, 464, 136],
  [120, 140, 138, 136, 142, 144, 302, 326, 464],
  [140, 144, 464, 138, 136, 142, 302, 326],
  [141, 464, 320, 322, 334, 336, 338, 340, 342, 344, 346, 348, 302]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [139, 132, 128, 130, 126, 302, 320, 322, 334, 336, 338, 340, 342, 344, 346, 348, 464],
  [145, 136, 106, 118, 120, 110, 138, 116, 302, 326, 464],
  [136, 116, 106, 118, 120, 138, 110, 302, 326, 464],
  [116, 118, 110, 106, 126, 128, 130, 132, 302, 464, 326],
  [133, 464, 326, 302],
  [139, 464, 302, 320, 322, 334, 336, 338, 340, 342, 344, 346, 348],
  [145, 464, 302, 326],
  [143, 464, 326, 302],
  [464, 302, 326],
  [465],
  [98, 78, 58, 60, 68, 74, 56, 62, 80, 82, 84, 86, 88, 90, 92, 94, 96, 1222, 50],
  [78, 84, 60, 62, 56, 68, 50, 74, 80, 82, 58, 86, 88, 90, 92, 94, 96, 1222],
  [87],
  [61, 74, 66, 56, 50, 58, 62, 72, 78],
  [65, 60, 58, 56, 62, 50, 66, 72],
  [74, 62, 58, 56, 72, 50, 66, 78],
  [62, 58, 72, 56, 50, 66, 78],
  [303, 58, 66, 50, 56, 78, 72],
  [58, 56, 66, 50, 72, 78],
  [1221, 74, 78, 66, 64, 72, 76, 82, 84, 88, 90, 92, 94, 96, 98, 62, 80]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [59],
  [76, 94, 66, 64, 72, 74, 82, 84, 88, 90, 92, 78, 96, 98, 62, 80],
  [77],
  [51, 84, 72, 64, 82, 66, 78, 62, 80],
  [84, 80, 72, 64, 82, 78, 62, 66],
  [85],
  [57],
  [78, 66, 72],
  [79],
  [547],
  [501, 1208, 1220],
  [1223],
  [73],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 300 then (if i < 140 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []))) else (if i < 220 then (if i < 180 then (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD []) else (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD [])) else (if i < 260 then (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD []) else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD [])))) else (if i < 440 then (if i < 360 then (if i < 320 then rowsAtPart15[i-300]?.getD [] else (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD [])) else (if i < 400 then (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD []) else (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD []))) else (if i < 520 then (if i < 480 then (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []) else (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD [])) else (if i < 560 then (if i < 540 then rowsAtPart26[i-520]?.getD [] else rowsAtPart27[i-540]?.getD []) else (if i < 580 then rowsAtPart28[i-560]?.getD [] else rowsAtPart29[i-580]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 0, 6),
  (1, 1, 0, 7),
  (1, 1, 0, 8),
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
  (1, 1, 0, 21),
  (1, 1, 0, 22),
  (1, 1, 0, 23),
  (1, 1, 0, 24),
  (1, 1, 3, 6),
  (1, 1, 3, 7),
  (1, 1, 3, 8)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 3, 11),
  (1, 1, 3, 12),
  (1, 1, 3, 13),
  (1, 1, 3, 14),
  (1, 1, 3, 15),
  (1, 1, 3, 16),
  (1, 1, 3, 17),
  (1, 1, 3, 18),
  (1, 1, 3, 19),
  (1, 1, 3, 20),
  (1, 1, 3, 21),
  (1, 1, 3, 22),
  (1, 1, 3, 23),
  (1, 1, 3, 24),
  (1, 1, 4, 6),
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 4, 11),
  (1, 1, 4, 12),
  (1, 1, 4, 13)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 4, 14),
  (1, 1, 4, 15),
  (1, 1, 4, 16),
  (1, 1, 4, 17),
  (1, 1, 4, 18),
  (1, 1, 4, 19),
  (1, 1, 4, 20),
  (1, 1, 4, 21),
  (1, 1, 4, 22),
  (1, 1, 4, 23),
  (1, 1, 4, 24),
  (1, 1, 5, 7),
  (1, 1, 5, 8),
  (1, 1, 5, 11),
  (1, 1, 5, 12),
  (1, 1, 5, 13),
  (1, 1, 6, 7),
  (1, 1, 6, 8),
  (1, 1, 6, 11),
  (1, 1, 6, 13)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 6, 14),
  (1, 1, 6, 15),
  (1, 1, 6, 16),
  (1, 1, 6, 17),
  (1, 1, 6, 18),
  (1, 1, 7, 9),
  (1, 1, 7, 12),
  (1, 1, 7, 13),
  (1, 1, 7, 14),
  (1, 1, 7, 15),
  (1, 1, 7, 16),
  (1, 1, 7, 18),
  (1, 1, 7, 24),
  (1, 1, 8, 9),
  (1, 1, 8, 11),
  (1, 1, 8, 12),
  (1, 1, 8, 13),
  (1, 1, 8, 14),
  (1, 1, 8, 15),
  (1, 1, 8, 16)
]

def keysAtPart4 : Array (Key) := #[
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
  (1, 1, 11, 12),
  (1, 1, 11, 13),
  (1, 1, 11, 14),
  (1, 1, 11, 15),
  (1, 1, 11, 16),
  (1, 1, 11, 17),
  (1, 1, 11, 18),
  (1, 1, 11, 19),
  (1, 1, 11, 20),
  (1, 1, 11, 21)
]

def keysAtPart5 : Array (Key) := #[
  (1, 1, 11, 22),
  (1, 1, 11, 23),
  (1, 1, 11, 24),
  (1, 1, 12, 14),
  (1, 1, 12, 18),
  (1, 1, 12, 19),
  (1, 1, 12, 20),
  (1, 1, 12, 21),
  (1, 1, 12, 22),
  (1, 1, 12, 23),
  (1, 1, 12, 24),
  (1, 1, 13, 14),
  (1, 1, 13, 16),
  (1, 1, 13, 17),
  (1, 1, 13, 18),
  (1, 1, 14, 16),
  (1, 1, 14, 17),
  (1, 1, 14, 18),
  (1, 2, 1, 3),
  (1, 2, 1, 4)
]

def keysAtPart6 : Array (Key) := #[
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 3, 5),
  (1, 2, 3, 8),
  (1, 2, 3, 9),
  (1, 2, 3, 10),
  (1, 2, 3, 11),
  (1, 2, 3, 13),
  (1, 2, 3, 14),
  (1, 2, 3, 15),
  (1, 2, 3, 16),
  (1, 2, 3, 17),
  (1, 2, 3, 18),
  (1, 2, 3, 19),
  (1, 2, 3, 20),
  (1, 2, 3, 21),
  (1, 2, 3, 22),
  (1, 2, 3, 23)
]

def keysAtPart7 : Array (Key) := #[
  (1, 2, 3, 24),
  (1, 2, 4, 7),
  (1, 2, 4, 10),
  (1, 2, 4, 11),
  (1, 2, 4, 13),
  (1, 2, 4, 14),
  (1, 2, 4, 15),
  (1, 2, 4, 16),
  (1, 2, 4, 17),
  (1, 2, 4, 18),
  (1, 2, 4, 19),
  (1, 2, 4, 20),
  (1, 2, 4, 21),
  (1, 2, 4, 22),
  (1, 2, 4, 23),
  (1, 2, 4, 24),
  (1, 2, 5, 7),
  (1, 2, 5, 10),
  (1, 2, 5, 11),
  (1, 2, 5, 13)
]

def keysAtPart8 : Array (Key) := #[
  (1, 2, 5, 14),
  (1, 2, 5, 15),
  (1, 2, 5, 16),
  (1, 2, 5, 17),
  (1, 2, 5, 18),
  (1, 2, 5, 19),
  (1, 2, 5, 20),
  (1, 2, 5, 21),
  (1, 2, 5, 22),
  (1, 2, 5, 23),
  (1, 2, 5, 24),
  (1, 2, 6, 7),
  (1, 2, 6, 10),
  (1, 2, 6, 11),
  (1, 2, 6, 13),
  (1, 2, 6, 14),
  (1, 2, 6, 15),
  (1, 2, 6, 16),
  (1, 2, 6, 17),
  (1, 2, 6, 18)
]

def keysAtPart9 : Array (Key) := #[
  (1, 2, 6, 19),
  (1, 2, 6, 20),
  (1, 2, 6, 21),
  (1, 2, 6, 22),
  (1, 2, 6, 23),
  (1, 2, 6, 24),
  (1, 2, 7, 9),
  (1, 2, 8, 10),
  (1, 2, 8, 11),
  (1, 2, 8, 13),
  (1, 2, 8, 14),
  (1, 2, 8, 15),
  (1, 2, 8, 16),
  (1, 2, 8, 17),
  (1, 2, 8, 18),
  (1, 2, 8, 19),
  (1, 2, 8, 20),
  (1, 2, 8, 21),
  (1, 2, 8, 22),
  (1, 2, 8, 23)
]

def keysAtPart10 : Array (Key) := #[
  (1, 2, 8, 24),
  (1, 2, 9, 10),
  (1, 2, 9, 11),
  (1, 2, 9, 13),
  (1, 2, 9, 14),
  (1, 2, 9, 15),
  (1, 2, 9, 16),
  (1, 2, 9, 17),
  (1, 2, 9, 18),
  (1, 2, 9, 19),
  (1, 2, 9, 20),
  (1, 2, 9, 21),
  (1, 2, 9, 22),
  (1, 2, 9, 23),
  (1, 2, 9, 24),
  (1, 2, 10, 14),
  (1, 2, 10, 15),
  (1, 2, 10, 16),
  (1, 2, 10, 17),
  (1, 2, 10, 23)
]

def keysAtPart11 : Array (Key) := #[
  (1, 2, 11, 13),
  (1, 2, 11, 14),
  (1, 2, 11, 15),
  (1, 2, 11, 16),
  (1, 2, 11, 17),
  (1, 2, 11, 21),
  (1, 2, 11, 22),
  (1, 2, 11, 23),
  (1, 2, 13, 14),
  (1, 2, 13, 15),
  (1, 2, 13, 16),
  (1, 2, 13, 17),
  (1, 2, 13, 18),
  (1, 2, 13, 19),
  (1, 2, 13, 20),
  (1, 2, 13, 21),
  (1, 2, 13, 22),
  (1, 2, 13, 23),
  (1, 2, 13, 24),
  (1, 2, 14, 18)
]

def keysAtPart12 : Array (Key) := #[
  (1, 2, 14, 19),
  (1, 2, 14, 20),
  (1, 2, 14, 21),
  (1, 2, 14, 22),
  (1, 2, 15, 18),
  (1, 2, 15, 19),
  (1, 2, 15, 20),
  (1, 2, 15, 21),
  (1, 2, 15, 22),
  (1, 2, 16, 18),
  (1, 2, 16, 19),
  (1, 2, 16, 20),
  (1, 2, 16, 21),
  (1, 2, 16, 22),
  (1, 2, 20, 22),
  (1, 2, 21, 24),
  (1, 2, 22, 24),
  (1, 2, 23, 24),
  (1, 6, 0, 1),
  (1, 6, 0, 8)
]

def keysAtPart13 : Array (Key) := #[
  (1, 6, 0, 9),
  (1, 6, 0, 12),
  (1, 6, 0, 13),
  (1, 6, 0, 14),
  (1, 6, 0, 15),
  (1, 6, 0, 16),
  (1, 6, 0, 17),
  (1, 6, 1, 3),
  (1, 6, 1, 4),
  (1, 6, 1, 8),
  (1, 6, 1, 10),
  (1, 6, 1, 11),
  (1, 6, 1, 14),
  (1, 6, 1, 15),
  (1, 6, 1, 16),
  (1, 6, 1, 17),
  (1, 6, 1, 18),
  (1, 6, 3, 12),
  (1, 6, 3, 13),
  (1, 6, 4, 12)
]

def keysAtPart14 : Array (Key) := #[
  (1, 6, 4, 13),
  (1, 6, 8, 12),
  (1, 6, 8, 13),
  (1, 6, 9, 11),
  (1, 6, 10, 12),
  (1, 6, 10, 13),
  (1, 6, 11, 12),
  (1, 6, 11, 13),
  (1, 6, 11, 14),
  (1, 6, 11, 15),
  (1, 6, 11, 16),
  (1, 6, 11, 17),
  (1, 6, 12, 14),
  (1, 6, 12, 15),
  (1, 6, 12, 16),
  (1, 6, 12, 17),
  (1, 6, 12, 18),
  (1, 6, 12, 19),
  (1, 6, 12, 20),
  (1, 6, 12, 21)
]

def keysAtPart15 : Array (Key) := #[
  (1, 6, 12, 22),
  (1, 6, 12, 23),
  (1, 6, 12, 24),
  (1, 6, 13, 14),
  (1, 6, 13, 15),
  (1, 6, 13, 16),
  (1, 6, 13, 17),
  (1, 6, 13, 18),
  (1, 9, 0, 7),
  (1, 9, 0, 10),
  (1, 9, 0, 11),
  (1, 9, 0, 12),
  (1, 9, 0, 13),
  (1, 9, 0, 14),
  (1, 9, 0, 15),
  (1, 9, 0, 16),
  (1, 9, 0, 17),
  (1, 9, 0, 18),
  (1, 9, 0, 19),
  (1, 9, 0, 20)
]

def keysAtPart16 : Array (Key) := #[
  (1, 9, 0, 21),
  (1, 9, 0, 22),
  (1, 9, 0, 23),
  (1, 9, 0, 24),
  (1, 9, 3, 7),
  (1, 9, 4, 7),
  (1, 9, 5, 7),
  (1, 9, 7, 10),
  (1, 9, 7, 11),
  (1, 9, 7, 12),
  (1, 9, 7, 13),
  (1, 9, 7, 14),
  (1, 9, 7, 15),
  (1, 9, 7, 16),
  (1, 9, 7, 17),
  (1, 9, 7, 18),
  (1, 9, 7, 19),
  (1, 9, 7, 20),
  (1, 9, 7, 21),
  (1, 9, 7, 22)
]

def keysAtPart17 : Array (Key) := #[
  (1, 9, 7, 23),
  (1, 9, 7, 24),
  (1, 10, 0, 3),
  (1, 10, 0, 4),
  (1, 10, 0, 5),
  (1, 10, 0, 6),
  (1, 10, 0, 8),
  (1, 10, 0, 9),
  (1, 10, 0, 12),
  (1, 10, 0, 13),
  (1, 10, 0, 14),
  (1, 10, 0, 15),
  (1, 10, 0, 16),
  (1, 10, 0, 17),
  (1, 10, 0, 18),
  (1, 10, 0, 19),
  (1, 10, 0, 20),
  (1, 10, 0, 21),
  (1, 10, 0, 22),
  (1, 10, 0, 23)
]

def keysAtPart18 : Array (Key) := #[
  (1, 10, 0, 24),
  (1, 10, 3, 6),
  (1, 10, 3, 7),
  (1, 10, 3, 8),
  (1, 10, 3, 9),
  (1, 10, 3, 12),
  (1, 10, 3, 13),
  (1, 10, 3, 14),
  (1, 10, 3, 15),
  (1, 10, 3, 16),
  (1, 10, 3, 17),
  (1, 10, 3, 18),
  (1, 10, 3, 19),
  (1, 10, 3, 20),
  (1, 10, 3, 21),
  (1, 10, 3, 22),
  (1, 10, 3, 23),
  (1, 10, 3, 24),
  (1, 10, 4, 6),
  (1, 10, 4, 7)
]

def keysAtPart19 : Array (Key) := #[
  (1, 10, 4, 8),
  (1, 10, 4, 9),
  (1, 10, 4, 12),
  (1, 10, 4, 13),
  (1, 10, 4, 14),
  (1, 10, 4, 15),
  (1, 10, 4, 16),
  (1, 10, 4, 17),
  (1, 10, 4, 18),
  (1, 10, 4, 19),
  (1, 10, 4, 20),
  (1, 10, 4, 21),
  (1, 10, 4, 22),
  (1, 10, 4, 23),
  (1, 10, 4, 24),
  (1, 10, 5, 7),
  (1, 10, 5, 8),
  (1, 10, 5, 19),
  (1, 10, 5, 22),
  (1, 10, 5, 23)
]

def keysAtPart20 : Array (Key) := #[
  (1, 10, 5, 24),
  (1, 10, 6, 7),
  (1, 10, 6, 8),
  (1, 10, 6, 9),
  (1, 10, 6, 19),
  (1, 10, 6, 22),
  (1, 10, 7, 9),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 7, 14),
  (1, 10, 7, 15),
  (1, 10, 7, 16),
  (1, 10, 7, 18),
  (1, 10, 8, 18),
  (1, 10, 8, 19),
  (1, 10, 8, 20),
  (1, 10, 8, 21),
  (1, 10, 8, 22),
  (1, 10, 8, 23),
  (1, 10, 8, 24)
]

def keysAtPart21 : Array (Key) := #[
  (1, 10, 9, 19),
  (1, 10, 9, 22),
  (1, 10, 9, 23),
  (1, 10, 9, 24),
  (1, 10, 12, 19),
  (1, 10, 12, 22),
  (1, 10, 12, 23),
  (1, 10, 12, 24),
  (1, 10, 13, 19),
  (1, 10, 13, 22),
  (1, 10, 13, 23),
  (1, 10, 13, 24),
  (1, 10, 14, 19),
  (1, 10, 14, 22),
  (1, 10, 14, 23),
  (1, 10, 14, 24),
  (1, 10, 15, 19),
  (1, 10, 15, 22),
  (1, 10, 15, 23),
  (1, 10, 15, 24)
]

def keysAtPart22 : Array (Key) := #[
  (1, 10, 16, 19),
  (1, 10, 16, 22),
  (1, 10, 16, 23),
  (1, 10, 16, 24),
  (1, 10, 18, 24),
  (1, 11, 1, 3),
  (1, 11, 1, 4),
  (1, 11, 1, 6),
  (1, 11, 1, 8),
  (1, 11, 1, 9),
  (1, 11, 3, 7),
  (1, 11, 4, 7),
  (1, 11, 5, 7),
  (1, 11, 6, 7),
  (1, 11, 7, 8),
  (1, 11, 7, 12),
  (1, 11, 7, 14),
  (1, 11, 7, 15),
  (1, 11, 7, 16),
  (1, 11, 7, 17)
]

def keysAtPart23 : Array (Key) := #[
  (1, 11, 7, 18),
  (1, 11, 7, 19),
  (1, 11, 7, 20),
  (1, 11, 7, 21),
  (1, 11, 7, 22),
  (1, 11, 7, 23),
  (1, 11, 7, 24),
  (1, 24, 2, 4),
  (1, 24, 2, 9),
  (1, 24, 2, 10),
  (1, 24, 2, 11),
  (1, 24, 3, 5),
  (1, 24, 3, 9),
  (1, 24, 3, 10),
  (1, 24, 3, 11),
  (1, 24, 4, 7),
  (1, 24, 4, 10),
  (1, 24, 4, 11),
  (1, 24, 5, 7),
  (1, 24, 5, 10)
]

def keysAtPart24 : Array (Key) := #[
  (1, 24, 5, 11),
  (1, 24, 7, 9),
  (1, 24, 7, 10),
  (1, 24, 7, 11),
  (1, 24, 9, 10),
  (1, 24, 9, 11),
  (1, 24, 10, 11),
  (2, 3643, 0, 0),
  (2, 3619, 0, 0),
  (2, 33551220, 0, 0),
  (2, 555, 0, 0),
  (2, 33522210, 0, 0),
  (2, 571, 0, 0),
  (2, 130941, 0, 0),
  (2, 33088034, 0, 0),
  (2, 33296253, 0, 0),
  (2, 33553276, 0, 0),
  (2, 33294461, 0, 0),
  (2, 129917, 0, 0),
  (2, 884, 0, 0)
]

def keysAtPart25 : Array (Key) := #[
  (2, 33553471, 0, 0),
  (2, 33552252, 0, 0),
  (2, 33295485, 0, 0),
  (2, 1083, 0, 0),
  (2, 4191778, 0, 0),
  (2, 33553955, 0, 0),
  (2, 33551970, 0, 0),
  (2, 33545081, 0, 0),
  (2, 33542009, 0, 0),
  (2, 33043042, 0, 0),
  (2, 33295481, 0, 0),
  (2, 33553442, 0, 0),
  (2, 33542525, 0, 0),
  (2, 18620281, 0, 0),
  (2, 8134521, 0, 0),
  (2, 127865, 0, 0),
  (2, 33554296, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 260 then (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0))))) else (if i < 380 then (if i < 320 then (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0))) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0)))) else (if i < 440 then (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0))) else (if i < 480 then (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0)) else (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else keysAtPart25[i-500]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(471, 1207), (478, 1215), (479, 1221), (480, 1223), (489, 0)],
  [(261, 301), (277, 307), (279, 309), (281, 317), (286, 323), (506, 0)],
  [(506, 322), (283, 319), (287, 327), (288, 329), (289, 331), (290, 333), (291, 335), (510, 0)],
  [(508, 476), (516, 450), (312, 0)],
  [(520, 464), (308, 451), (324, 457), (325, 459), (326, 461), (327, 471), (328, 473), (330, 477), (331, 479), (332, 481), (333, 483), (334, 485), (335, 487), (336, 489), (337, 491), (338, 493), (339, 495), (340, 497), (341, 499), (500, 0)],
  [(311, 451), (329, 465), (516, 0)],
  [(517, 1211), (361, 513), (362, 515), (363, 517), (364, 519), (365, 525), (366, 527), (367, 529), (368, 531), (369, 533), (370, 535), (371, 537), (372, 539), (373, 541), (374, 543), (375, 545), (376, 547), (377, 549), (503, 0)],
  [(346, 501), (363, 507), (380, 509), (396, 511), (402, 513), (413, 537), (414, 539), (415, 541), (416, 543), (417, 545), (418, 547), (419, 549), (497, 0)],
  [(517, 1211), (472, 1219), (473, 1221), (474, 1223), (488, 0)],
  [(524, 517), (358, 501), (375, 507), (392, 509), (398, 511), (405, 513), (421, 519), (425, 525), (429, 527), (433, 529), (437, 531), (441, 533), (498, 0)],
  [(524, 517), (355, 501), (372, 507), (389, 509), (397, 511), (404, 513), (420, 519), (424, 525), (428, 527), (432, 529), (436, 531), (440, 533), (498, 0)],
  [(524, 517), (395, 511), (406, 519), (407, 525), (408, 527), (409, 529), (410, 531), (411, 533), (498, 0)],
  [(524, 517), (526, 545), (528, 515), (504, 548), (400, 511), (423, 519), (427, 525), (431, 527), (435, 529), (439, 531), (443, 533), (498, 0)],
  [(524, 517), (526, 545), (529, 536), (412, 515), (444, 549), (504, 0)],
  [(524, 517), (530, 546), (399, 511), (422, 519), (426, 525), (430, 527), (434, 529), (438, 531), (442, 533), (498, 0)],
  [(450, 557), (451, 559), (452, 561), (453, 563), (454, 567), (455, 575), (456, 579), (457, 581), (458, 583), (459, 585), (460, 587), (461, 589), (462, 591), (463, 593), (464, 595), (465, 597), (466, 599), (512, 0)],
  [(532, 565), (521, 474), (522, 0)],
  [(517, 1211), (525, 1207), (467, 1209), (468, 1219), (469, 1221), (470, 1223), (487, 0)],
  [(524, 517), (258, 301), (267, 307), (268, 309), (269, 317), (271, 323), (531, 512), (506, 514), (401, 0)],
  [(517, 1211), (525, 1207), (475, 1209), (481, 1219), (482, 1221), (483, 1223), (487, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(532, 565), (445, 557), (446, 559), (447, 563), (448, 567), (449, 569), (511, 0)],
  [(524, 517), (532, 565), (534, 1205), (536, 1215), (537, 553), (531, 512), (535, 303), (401, 515), (403, 519), (522, 475), (518, 325), (521, 326), (278, 307), (280, 309), (282, 317), (519, 0)],
  [(258, 303), (259, 317), (260, 319), (261, 325), (262, 327), (263, 329), (264, 331), (265, 333), (266, 335), (510, 0)],
  [(532, 565), (534, 1205), (536, 1215), (537, 553), (539, 301), (505, 102), (516, 450), (533, 324), (118, 107), (119, 109), (121, 113), (309, 471), (312, 477), (284, 321), (507, 0)],
  [(532, 565), (534, 1205), (536, 1215), (537, 553), (539, 301), (540, 148), (516, 450), (533, 324), (140, 107), (155, 109), (185, 113), (312, 477), (313, 479), (314, 481), (315, 483), (316, 485), (322, 497), (323, 499), (292, 329), (293, 331), (294, 333), (295, 335), (301, 347), (302, 349), (514, 0)],
  [(120, 103), (124, 107), (156, 115), (170, 149), (499, 0)],
  [(542, 111), (499, 114), (505, 118), (186, 0)],
  [(542, 111), (543, 102), (122, 117), (123, 119), (540, 0)],
  [(542, 111), (544, 106), (118, 103), (126, 119), (505, 0)],
  [(542, 111), (545, 148), (200, 117), (214, 119), (541, 0)],
  [(532, 565), (534, 1205), (536, 1215), (537, 553), (539, 301), (127, 107), (142, 109), (157, 111), (172, 113), (187, 117), (201, 119), (516, 450), (309, 471), (310, 473), (316, 485), (317, 487), (318, 489), (319, 491), (320, 493), (321, 495), (322, 497), (323, 499), (515, 0)],
  [(532, 565), (534, 1205), (536, 1215), (537, 553), (539, 301), (516, 450), (533, 324), (309, 471), (310, 473), (316, 485), (317, 487), (318, 489), (319, 491), (320, 493), (321, 495), (322, 497), (323, 499), (284, 321), (286, 323), (295, 335), (296, 337), (297, 339), (298, 341), (299, 343), (300, 345), (301, 347), (302, 349), (547, 121), (546, 122), (128, 107), (143, 109), (158, 111), (173, 113), (188, 117), (202, 119), (515, 0)],
  [(532, 565), (534, 1205), (536, 1215), (537, 553), (539, 301), (129, 107), (144, 109), (159, 111), (174, 113), (189, 117), (203, 119), (220, 123), (228, 129), (229, 131), (230, 133), (231, 135), (237, 147), (238, 149), (516, 450), (533, 324), (309, 471), (312, 477), (284, 321), (507, 0)],
  [(119, 103), (141, 115), (145, 129), (146, 131), (147, 133), (148, 135), (154, 147), (155, 149), (499, 0)],
  [(532, 565), (534, 1205), (536, 1215), (537, 553), (539, 301), (154, 109), (184, 113), (199, 117), (257, 149), (516, 450), (533, 324), (312, 477), (313, 479), (314, 481), (315, 483), (316, 485), (320, 493), (321, 495), (322, 497), (292, 329), (293, 331), (294, 333), (295, 335), (299, 343), (300, 345), (301, 347), (513, 0)],
  [(121, 103), (171, 115), (175, 129), (176, 131), (177, 133), (178, 135), (185, 149), (499, 0)],
  [(532, 565), (534, 1205), (536, 1215), (537, 553), (539, 301), (549, 127), (551, 147), (516, 450), (533, 324), (550, 109), (552, 113), (312, 477), (313, 479), (314, 481), (315, 483), (316, 485), (322, 497), (323, 499), (292, 329), (293, 331), (294, 333), (295, 335), (301, 347), (302, 349), (514, 116), (190, 129), (191, 131), (192, 133), (193, 135), (546, 0)],
  [(549, 127), (553, 122), (221, 129), (222, 131), (223, 133), (224, 135), (227, 147), (548, 0)],
  [(549, 127), (554, 118), (202, 123), (204, 129), (205, 131), (206, 133), (207, 135), (213, 147), (546, 0)],
  [(549, 127), (555, 106), (125, 117), (126, 119), (128, 123), (130, 129), (131, 131), (132, 133), (133, 135), (139, 147), (541, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(549, 127), (556, 110), (158, 123), (160, 129), (161, 131), (162, 133), (163, 135), (169, 147), (542, 0)],
  [(549, 127), (557, 120), (215, 129), (216, 131), (217, 133), (218, 135), (219, 147), (548, 0)],
  [(532, 565), (534, 1205), (536, 1215), (537, 553), (539, 301), (136, 107), (151, 109), (166, 111), (181, 113), (196, 117), (210, 119), (234, 127), (241, 129), (246, 131), (251, 133), (516, 450), (309, 471), (310, 473), (316, 485), (317, 487), (318, 489), (319, 491), (320, 493), (321, 495), (322, 497), (323, 499), (515, 0)],
  [(532, 565), (534, 1205), (536, 1215), (537, 553), (539, 301), (135, 107), (150, 109), (165, 111), (180, 113), (195, 117), (209, 119), (516, 450), (309, 471), (310, 473), (316, 485), (317, 487), (318, 489), (319, 491), (320, 493), (321, 495), (322, 497), (323, 499), (515, 0)],
  [(532, 565), (534, 1205), (536, 1215), (537, 553), (539, 301), (153, 109), (183, 113), (226, 123), (254, 141), (256, 149), (516, 450), (533, 324), (312, 477), (313, 479), (314, 481), (315, 483), (316, 485), (320, 493), (321, 495), (322, 497), (292, 329), (293, 331), (294, 333), (295, 335), (299, 343), (300, 345), (301, 347), (513, 0)],
  [(532, 565), (534, 1205), (536, 1215), (537, 553), (539, 301), (561, 145), (516, 450), (533, 324), (312, 477), (313, 479), (314, 481), (315, 483), (316, 485), (320, 493), (321, 495), (322, 497), (284, 321), (286, 323), (292, 329), (293, 331), (294, 333), (295, 335), (296, 337), (297, 339), (298, 341), (299, 343), (300, 345), (301, 347), (302, 349), (559, 141), (554, 142), (152, 109), (182, 113), (225, 123), (255, 149), (513, 0)],
  [(532, 565), (534, 1205), (536, 1215), (537, 553), (539, 301), (516, 450), (533, 324), (309, 471), (310, 473), (316, 485), (317, 487), (318, 489), (319, 491), (320, 493), (321, 495), (322, 497), (323, 499), (284, 321), (286, 323), (295, 335), (296, 337), (297, 339), (298, 341), (299, 343), (300, 345), (301, 347), (302, 349), (547, 121), (560, 139), (562, 136), (149, 109), (179, 113), (515, 0)],
  [(132, 107), (162, 111), (192, 117), (206, 119), (217, 121), (249, 137), (250, 139), (562, 0)],
  [(233, 127), (240, 129), (245, 131), (250, 133), (560, 0)],
  [(138, 107), (168, 111), (198, 117), (212, 119), (236, 127), (243, 129), (248, 131), (253, 133), (563, 0)],
  [(137, 107), (167, 111), (197, 117), (211, 119), (235, 127), (242, 129), (247, 131), (252, 133), (563, 0)],
  [(532, 565), (534, 1205), (536, 1215), (537, 553), (539, 301), (564, 133), (566, 145), (567, 143), (516, 450), (533, 324), (309, 471), (310, 473), (316, 485), (317, 487), (318, 489), (319, 491), (320, 493), (321, 495), (322, 497), (323, 499), (284, 321), (286, 323), (295, 335), (296, 337), (297, 339), (298, 341), (299, 343), (300, 345), (301, 347), (302, 349), (559, 141), (565, 139), (558, 136), (134, 107), (149, 109), (164, 111), (179, 113), (194, 117), (208, 119), (232, 127), (239, 129), (244, 131), (515, 0)],
  [(308, 451), (324, 457), (325, 459), (326, 461), (327, 471), (328, 473), (329, 475), (330, 477), (331, 479), (332, 481), (333, 483), (334, 485), (335, 487), (336, 489), (337, 491), (338, 493), (339, 495), (340, 497), (341, 499), (500, 0)],
  [(536, 1215), (502, 72), (74, 67), (91, 77), (501, 0)],
  [(570, 98), (72, 65), (87, 67), (102, 73), (494, 0)],
  [(10, 51), (27, 57), (44, 59), (64, 63), (71, 65), (81, 67), (96, 73), (104, 75), (114, 77), (117, 79), (491, 0)],
  [(51, 65), (55, 77), (491, 0)],
  [(65, 69), (66, 75), (67, 77), (68, 79), (69, 81), (70, 83), (493, 0)],
  [(572, 87), (573, 61), (574, 65), (491, 76), (112, 83), (113, 85), (494, 0)],
  [(572, 87), (575, 74), (54, 61), (89, 69), (105, 89), (106, 91), (107, 93), (108, 95), (109, 97), (110, 99), (495, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(539, 301), (572, 87), (267, 307), (268, 309), (269, 317), (270, 321), (271, 323), (272, 329), (273, 331), (274, 333), (275, 335), (276, 337), (576, 62), (56, 65), (61, 81), (62, 83), (63, 85), (509, 0)],
  [(539, 301), (569, 465), (572, 87), (576, 62), (577, 303), (56, 65), (61, 81), (62, 83), (63, 85), (568, 326), (278, 307), (280, 309), (282, 317), (285, 321), (287, 323), (303, 329), (304, 331), (305, 333), (306, 335), (307, 337), (509, 0)],
  [(517, 1211), (525, 1207), (572, 87), (476, 1209), (484, 1219), (492, 0)],
  [(517, 1211), (525, 1207), (536, 1215), (572, 87), (34, 63), (35, 65), (36, 67), (37, 73), (38, 75), (39, 77), (40, 79), (41, 81), (42, 83), (43, 85), (45, 89), (46, 91), (47, 93), (48, 95), (49, 97), (50, 99), (579, 1221), (489, 1222), (477, 1209), (485, 1219), (492, 0)],
  [(517, 1211), (525, 1207), (536, 1215), (572, 87), (580, 59), (579, 1221), (490, 1218), (489, 1222), (485, 0)],
  [(580, 59), (5, 51), (22, 57), (59, 63), (76, 67), (91, 73), (111, 79), (576, 0)],
  [(582, 77), (4, 75), (11, 89), (12, 91), (13, 93), (14, 95), (15, 97), (16, 99), (581, 0)],
  [(580, 59), (582, 77), (583, 51), (576, 56), (21, 75), (28, 89), (29, 91), (30, 93), (31, 95), (32, 97), (33, 99), (581, 0)],
  [(580, 59), (9, 51), (26, 57), (63, 63), (80, 67), (95, 73), (116, 79), (576, 0)],
  [(585, 85), (17, 63), (18, 65), (19, 67), (20, 73), (23, 79), (24, 81), (25, 83), (584, 0)],
  [(580, 59), (585, 85), (586, 57), (578, 50), (0, 63), (1, 65), (7, 81), (8, 83), (583, 0)],
  [(572, 87), (580, 59), (585, 85), (586, 57), (6, 51), (60, 63), (68, 65), (77, 67), (92, 73), (103, 75), (115, 83), (494, 0)],
  [(539, 301), (359, 501), (376, 507), (393, 509), (538, 0)],
  [(524, 517), (526, 545), (527, 539), (536, 1215), (589, 547), (342, 507), (343, 509), (344, 511), (345, 513), (347, 519), (348, 525), (349, 527), (350, 529), (351, 531), (352, 533), (353, 535), (354, 537), (356, 541), (357, 543), (360, 549), (496, 0)],
  [(517, 1211), (524, 517), (525, 1207), (526, 545), (527, 539), (539, 301), (589, 547), (477, 1209), (486, 1221), (523, 507), (590, 501), (538, 508), (378, 513), (379, 515), (381, 519), (382, 525), (383, 527), (384, 529), (385, 531), (386, 533), (387, 535), (388, 537), (390, 541), (391, 543), (394, 549), (503, 0)],
  [(572, 87), (580, 59), (585, 85), (586, 57), (588, 79), (591, 1223), (3, 51), (53, 61), (58, 63), (88, 69), (90, 75), (93, 81), (94, 83), (97, 89), (98, 91), (99, 93), (100, 95), (101, 97), (571, 0)],
  [(572, 87), (580, 59), (585, 85), (586, 57), (588, 79), (591, 1223), (592, 73), (587, 66), (2, 51), (52, 61), (57, 63), (73, 69), (75, 75), (78, 81), (79, 83), (82, 89), (83, 91), (84, 93), (85, 95), (86, 97), (571, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 557 then (if i < 537 then hintsAtPart0[i-517]?.getD [] else hintsAtPart1[i-537]?.getD []) else (if i < 577 then hintsAtPart2[i-557]?.getD [] else hintsAtPart3[i-577]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (517+i)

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
theorem allSeedsChunk512 : (List.range' 512 5).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 517) : testSeed i = true := by
  have partition : List.range 517 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 5) := by decide +kernel
  have all : (List.range 517).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512]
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
theorem allRupChunk72 : (List.range' 72 5).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 77) : testRup i = true := by
  have partition : List.range 77 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 5) := by decide +kernel
  have all : (List.range 77).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 517 593 allSeeds
  · intro j lo hi
    have check := allRup (j-517) (by omega)
    have e : 517+(j-517) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_31190_aux

theorem PEqualNP.Outside.L_lib_31190 :
    let N : List (List ℕ) := [[1, 3], [2, 10], [0, 12], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 11], [0, 2], [0, 13], [1, 14], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 1]]
    ∀ M : List (List ℕ), M.length = 25 →
      (∀ v : ℕ, v < 25 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 25 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 7 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_31190_aux.verified M hM
