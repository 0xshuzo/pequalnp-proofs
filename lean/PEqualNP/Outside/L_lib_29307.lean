import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29307_aux
def base : List (List ℕ) := [[9, 10], [2, 11], [3, 12], [4, 13], [5, 14], [6, 7], [7, 15], [16, 17], [0, 1], [1, 2, 10], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [7, 8], [0, 8, 17], [0, 8]]
def n : ℕ := 18
def s : ℕ := 2
def t : ℕ := 13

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
  [37, 43],
  [37, 45],
  [37, 49],
  [37, 53],
  [37, 55],
  [37, 57],
  [37, 61],
  [37, 65],
  [37, 67],
  [37, 69],
  [37, 71],
  [43, 45],
  [43, 47],
  [43, 49],
  [43, 53],
  [43, 57],
  [43, 61],
  [43, 65],
  [43, 67],
  [43, 69]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [43, 71],
  [45, 47],
  [45, 51],
  [45, 55],
  [45, 57],
  [45, 65],
  [45, 69],
  [45, 71],
  [47, 49],
  [47, 53],
  [47, 55],
  [47, 57],
  [47, 61],
  [47, 65],
  [47, 67],
  [47, 69],
  [47, 71],
  [49, 51],
  [49, 55],
  [49, 57]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [49, 65],
  [49, 69],
  [49, 71],
  [51, 53],
  [51, 57],
  [51, 61],
  [51, 65],
  [51, 67],
  [51, 69],
  [51, 71],
  [53, 55],
  [53, 57],
  [53, 65],
  [53, 69],
  [53, 71],
  [55, 57],
  [55, 65],
  [55, 67],
  [55, 71],
  [57, 61]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [57, 65],
  [57, 67],
  [57, 69],
  [57, 71],
  [61, 65],
  [61, 69],
  [61, 71],
  [65, 67],
  [65, 69],
  [65, 71],
  [67, 69],
  [67, 71],
  [69, 71],
  [109, 111],
  [109, 121],
  [109, 123],
  [109, 125],
  [109, 127],
  [109, 131],
  [109, 133]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [109, 137],
  [109, 139],
  [109, 141],
  [109, 143],
  [111, 119],
  [111, 123],
  [111, 127],
  [111, 129],
  [111, 133],
  [111, 137],
  [111, 141],
  [111, 143],
  [119, 121],
  [119, 125],
  [119, 127],
  [119, 129],
  [119, 131],
  [119, 133],
  [119, 137],
  [119, 139]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [119, 141],
  [119, 143],
  [121, 123],
  [121, 129],
  [121, 133],
  [121, 137],
  [121, 141],
  [121, 143],
  [123, 125],
  [123, 127],
  [123, 129],
  [123, 131],
  [123, 133],
  [123, 137],
  [123, 139],
  [123, 141],
  [123, 143],
  [125, 129],
  [125, 133],
  [125, 137]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [125, 141],
  [125, 143],
  [127, 129],
  [127, 133],
  [127, 137],
  [127, 141],
  [127, 143],
  [129, 131],
  [129, 133],
  [129, 137],
  [129, 139],
  [129, 143],
  [131, 133],
  [131, 141],
  [131, 143],
  [133, 137],
  [133, 139],
  [133, 141],
  [133, 143],
  [137, 139]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [137, 141],
  [137, 143],
  [139, 141],
  [139, 143],
  [141, 143],
  [145, 147],
  [145, 151],
  [145, 157],
  [145, 161],
  [145, 167],
  [145, 171],
  [145, 175],
  [147, 149],
  [147, 157],
  [147, 159],
  [147, 161],
  [147, 163],
  [147, 165],
  [147, 169],
  [147, 171]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [147, 175],
  [147, 177],
  [149, 151],
  [149, 157],
  [149, 161],
  [149, 167],
  [149, 171],
  [149, 175],
  [151, 157],
  [151, 159],
  [151, 161],
  [151, 163],
  [151, 165],
  [151, 169],
  [151, 171],
  [151, 175],
  [151, 177],
  [151, 179],
  [157, 159],
  [157, 163]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [157, 165],
  [157, 167],
  [157, 169],
  [157, 171],
  [157, 177],
  [157, 179],
  [159, 161],
  [159, 167],
  [159, 171],
  [159, 175],
  [161, 163],
  [161, 165],
  [161, 167],
  [161, 169],
  [161, 171],
  [161, 175],
  [161, 177],
  [161, 179],
  [163, 167],
  [163, 171]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [163, 175],
  [165, 167],
  [165, 171],
  [165, 175],
  [167, 169],
  [167, 171],
  [167, 175],
  [167, 177],
  [167, 179],
  [169, 171],
  [169, 175],
  [171, 175],
  [171, 177],
  [171, 179],
  [175, 177],
  [175, 179],
  [181, 185],
  [181, 189],
  [181, 201],
  [181, 205]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [181, 209],
  [181, 211],
  [181, 213],
  [181, 215],
  [183, 189],
  [183, 205],
  [183, 209],
  [185, 189],
  [185, 197],
  [185, 201],
  [185, 205],
  [185, 207],
  [185, 209],
  [185, 211],
  [185, 213],
  [185, 215],
  [187, 189],
  [187, 205],
  [187, 209],
  [189, 197]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [189, 199],
  [189, 201],
  [189, 203],
  [189, 209],
  [189, 211],
  [189, 213],
  [189, 215],
  [197, 205],
  [197, 209],
  [199, 201],
  [199, 205],
  [199, 209],
  [199, 211],
  [199, 213],
  [201, 205],
  [201, 209],
  [201, 215],
  [203, 205],
  [203, 209],
  [205, 209]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [205, 211],
  [205, 213],
  [205, 215],
  [209, 211],
  [209, 213],
  [209, 215],
  [211, 215],
  [213, 215],
  [217, 219],
  [217, 223],
  [217, 227],
  [217, 233],
  [217, 239],
  [217, 243],
  [219, 223],
  [219, 227],
  [219, 237],
  [219, 239],
  [219, 243],
  [219, 249]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [219, 251],
  [221, 223],
  [221, 227],
  [221, 233],
  [221, 239],
  [221, 243],
  [223, 225],
  [223, 227],
  [223, 233],
  [223, 235],
  [223, 237],
  [223, 239],
  [223, 241],
  [223, 245],
  [223, 249],
  [223, 251],
  [225, 227],
  [225, 233],
  [225, 239],
  [225, 243]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [227, 233],
  [227, 235],
  [227, 237],
  [227, 239],
  [227, 241],
  [227, 245],
  [227, 249],
  [227, 251],
  [233, 235],
  [233, 237],
  [233, 241],
  [233, 243],
  [233, 245],
  [233, 249],
  [233, 251],
  [235, 239],
  [235, 243],
  [235, 249],
  [237, 239],
  [237, 243]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [239, 241],
  [239, 243],
  [239, 245],
  [239, 249],
  [239, 251],
  [241, 243],
  [243, 245],
  [243, 249],
  [243, 251],
  [249, 251],
  [293, 295],
  [293, 299],
  [293, 303],
  [293, 311],
  [293, 315],
  [295, 297],
  [295, 299],
  [295, 301],
  [295, 303],
  [295, 307]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [295, 309],
  [295, 311],
  [295, 313],
  [295, 315],
  [295, 317],
  [295, 319],
  [295, 321],
  [295, 323],
  [297, 299],
  [297, 303],
  [297, 311],
  [297, 315],
  [299, 301],
  [299, 307],
  [299, 309],
  [299, 311],
  [299, 313],
  [299, 317],
  [299, 319],
  [299, 321]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [299, 323],
  [301, 303],
  [301, 307],
  [301, 311],
  [301, 315],
  [303, 307],
  [303, 309],
  [303, 311],
  [303, 313],
  [303, 317],
  [303, 319],
  [303, 321],
  [303, 323],
  [307, 309],
  [307, 311],
  [307, 315],
  [307, 317],
  [307, 319],
  [307, 323],
  [309, 311]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [309, 313],
  [309, 315],
  [309, 321],
  [311, 313],
  [311, 315],
  [311, 317],
  [311, 319],
  [311, 321],
  [311, 323],
  [313, 315],
  [315, 317],
  [315, 319],
  [315, 321],
  [315, 323],
  [321, 323],
  [367, 369],
  [367, 371],
  [367, 373],
  [367, 377],
  [367, 379]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [367, 385],
  [367, 389],
  [367, 391],
  [367, 395],
  [369, 371],
  [369, 373],
  [369, 377],
  [369, 379],
  [369, 383],
  [369, 385],
  [369, 389],
  [369, 391],
  [369, 393],
  [369, 395],
  [371, 373],
  [371, 377],
  [371, 385],
  [371, 391],
  [373, 379],
  [373, 383]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [373, 385],
  [373, 389],
  [373, 395],
  [377, 379],
  [377, 383],
  [377, 385],
  [377, 389],
  [377, 395],
  [379, 383],
  [379, 385],
  [379, 389],
  [379, 391],
  [379, 393],
  [379, 395],
  [383, 385],
  [383, 389],
  [383, 391],
  [383, 395],
  [385, 389],
  [385, 391]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [385, 395],
  [389, 391],
  [389, 395],
  [391, 395],
  [397, 405],
  [397, 409],
  [397, 413],
  [397, 415],
  [397, 417],
  [397, 421],
  [397, 425],
  [397, 427],
  [399, 421],
  [405, 407],
  [405, 411],
  [405, 415],
  [405, 417],
  [405, 421],
  [405, 429],
  [405, 431]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [407, 409],
  [407, 413],
  [407, 417],
  [407, 421],
  [407, 425],
  [407, 427],
  [409, 411],
  [409, 415],
  [409, 417],
  [409, 421],
  [409, 429],
  [409, 431],
  [411, 413],
  [411, 415],
  [411, 417],
  [411, 421],
  [411, 425],
  [411, 427],
  [413, 415],
  [413, 417]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [413, 421],
  [413, 429],
  [413, 431],
  [415, 417],
  [415, 421],
  [415, 425],
  [415, 427],
  [415, 429],
  [415, 431],
  [417, 421],
  [417, 425],
  [417, 427],
  [421, 425],
  [421, 427],
  [421, 429],
  [421, 431],
  [425, 429],
  [425, 431],
  [427, 429],
  [427, 431]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [429, 431],
  [435, 455],
  [435, 459],
  [435, 461],
  [435, 467],
  [437, 455],
  [437, 459],
  [445, 455],
  [445, 459],
  [445, 461],
  [445, 467],
  [449, 455],
  [449, 459],
  [449, 461],
  [449, 467],
  [451, 455],
  [455, 459],
  [455, 461],
  [455, 463],
  [455, 467]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [459, 461],
  [459, 463],
  [459, 467],
  [461, 463],
  [461, 467],
  [463, 467],
  [505, 507],
  [505, 511],
  [505, 527],
  [505, 531],
  [507, 511],
  [507, 519],
  [507, 525],
  [507, 527],
  [507, 531],
  [507, 535],
  [507, 537],
  [507, 539],
  [509, 511],
  [509, 527]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [509, 531],
  [511, 519],
  [511, 521],
  [511, 523],
  [511, 525],
  [511, 529],
  [511, 531],
  [511, 535],
  [511, 537],
  [511, 539],
  [519, 527],
  [519, 531],
  [521, 527],
  [521, 531],
  [521, 535],
  [521, 539],
  [523, 527],
  [523, 531],
  [525, 527],
  [525, 531]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [527, 529],
  [527, 531],
  [527, 535],
  [527, 537],
  [527, 539],
  [529, 531],
  [531, 535],
  [531, 537],
  [531, 539],
  [535, 539],
  [541, 547],
  [541, 551],
  [541, 563],
  [541, 567],
  [543, 547],
  [543, 551],
  [543, 563],
  [543, 567],
  [543, 573],
  [545, 547]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [545, 551],
  [545, 563],
  [545, 567],
  [547, 549],
  [547, 551],
  [547, 559],
  [547, 561],
  [547, 565],
  [547, 569],
  [547, 573],
  [547, 575],
  [549, 551],
  [549, 563],
  [549, 567],
  [551, 559],
  [551, 561],
  [551, 563],
  [551, 565],
  [551, 569],
  [551, 573]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [551, 575],
  [559, 563],
  [559, 567],
  [561, 563],
  [561, 567],
  [563, 565],
  [563, 569],
  [563, 573],
  [563, 575],
  [565, 567],
  [567, 569],
  [567, 573],
  [567, 575],
  [573, 575],
  [615, 617],
  [615, 621],
  [615, 625],
  [615, 633],
  [615, 637],
  [615, 641]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [615, 643],
  [617, 619],
  [617, 623],
  [617, 631],
  [617, 635],
  [617, 637],
  [617, 639],
  [617, 643],
  [617, 645],
  [619, 621],
  [619, 625],
  [619, 633],
  [619, 637],
  [619, 641],
  [619, 643],
  [621, 631],
  [621, 635],
  [621, 639],
  [621, 643],
  [621, 645]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [623, 625],
  [623, 633],
  [623, 641],
  [623, 643],
  [625, 631],
  [625, 635],
  [625, 637],
  [625, 639],
  [625, 643],
  [625, 645],
  [631, 633],
  [631, 637],
  [631, 641],
  [631, 643],
  [633, 635],
  [633, 637],
  [633, 639],
  [633, 643],
  [633, 645],
  [635, 637]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [635, 641],
  [635, 643],
  [637, 643],
  [637, 645],
  [639, 641],
  [639, 643],
  [641, 643],
  [641, 645],
  [643, 645],
  [146, 150, 156, 160, 166, 170, 174],
  [218, 222, 226, 232, 238, 242, 248, 250],
  [366, 368, 372, 376, 378, 382, 384, 388, 390],
  [368, 372, 376, 378, 384, 388, 390],
  [294, 298, 302, 308, 310, 314, 320, 322],
  [506, 510, 520, 526, 530, 534],
  [42, 44, 48, 52, 56, 60, 64, 66, 298, 302, 306, 314, 320, 322],
  [222, 226, 232, 238, 242, 248, 250, 292, 296, 300, 306, 308, 312, 316],
  [36, 42, 46, 50, 54, 60, 68, 70, 110, 120, 124, 128, 136, 138],
  [434, 444, 448, 454, 458, 460, 462],
  [150, 156, 170, 216, 218, 220, 224, 232, 234, 236, 238, 240, 248, 250]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [226, 232, 242, 248, 292, 294, 296, 300, 306, 308, 310, 312, 316, 322],
  [222, 226, 232, 242, 248, 292, 296, 300, 306, 308, 310, 312, 316, 322],
  [292, 296, 300, 306, 308, 312, 316, 318, 322, 546, 550, 562, 566, 572],
  [218, 222, 226, 232, 238, 242, 248],
  [184, 188, 200, 204, 208, 210, 212, 214, 614, 618, 622, 630, 634, 638],
  [616, 620, 624, 632, 636, 640, 642],
  [118, 132, 180, 182, 184, 186, 196, 198, 200, 202, 208, 210, 212, 214],
  [36, 42, 46, 50, 56, 70, 110, 120, 124, 126, 132, 136, 138, 140],
  [180, 184, 188, 198, 204, 208, 214],
  [118, 180, 182, 184, 186, 196, 198, 200, 202, 204, 208, 210, 212, 214],
  [216, 218, 220, 224, 232, 234, 236, 240, 244, 248, 250, 510, 526, 530],
  [110, 118, 120, 124, 130, 136, 138, 396, 410, 414, 416, 420, 428, 430],
  [110, 118, 120, 124, 126, 130, 136, 138, 396, 410, 416, 420, 428, 430],
  [222, 226, 242, 250, 614, 616, 620, 624, 630, 632, 634, 636, 640, 644],
  [144, 148, 158, 162, 164, 168, 176, 434, 444, 448, 454, 458, 462, 466],
  [144, 146, 148, 150, 156, 158, 160, 162, 164, 166, 168, 174, 176, 178],
  [108, 118, 122, 128, 132, 140, 142, 366, 372, 376, 378, 382, 388, 390],
  [366, 368, 378, 382, 384, 388, 504, 518, 520, 524, 530, 534, 536, 538],
  [118, 122, 132, 140, 142, 614, 616, 618, 624, 630, 632, 634, 640, 642],
  [36, 42, 46, 50, 56, 64, 70, 110, 120, 124, 126, 132, 138, 140, 144, 148, 150, 158, 164, 166, 178]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [42, 44, 48, 52, 56, 60, 66, 70, 144, 146, 158, 162, 170, 176, 298, 302, 306, 314, 316, 320],
  [294, 298, 302, 308, 310, 314, 322],
  [132, 136, 504, 506, 508, 510, 518, 520, 522, 524, 526, 534, 536, 538],
  [218, 222, 226, 232, 234, 238, 242, 250],
  [144, 158, 162, 164, 170, 176, 366, 368, 372, 376, 382, 384, 390, 394],
  [36, 42, 56, 68, 110, 118, 120, 122, 124, 126, 132, 136, 138, 142],
  [180, 184, 188, 200, 204, 208, 210, 212],
  [170, 180, 182, 184, 186, 188, 196, 198, 200, 202, 204, 210, 212, 214],
  [216, 218, 220, 222, 224, 232, 234, 236, 238, 240, 244, 248, 250, 530],
  [44, 48, 52, 56, 60, 64, 66, 70, 294, 298, 302, 306, 314, 320],
  [530, 534, 540, 542, 544, 546, 548, 558, 560, 562, 564, 568, 572, 574],
  [298, 302, 308, 310, 314, 320, 404, 408, 412, 414, 420, 424, 426, 430],
  [298, 302, 306, 308, 310, 314, 322, 404, 408, 412, 420, 424, 426, 428],
  [294, 298, 302, 306, 310, 314, 320],
  [144, 156, 158, 162, 164, 170, 174, 176, 366, 368, 376, 382, 384, 394],
  [542, 546, 550, 562, 566, 574],
  [366, 368, 372, 376, 382, 388, 390, 434, 436, 444, 448, 454, 460, 462],
  [108, 118, 122, 126, 128, 142, 366, 372, 376, 382, 384, 388, 390, 392],
  [110, 120, 124, 130, 132, 136, 138, 396, 406, 410, 414, 416, 428, 430],
  [108, 118, 120, 122, 124, 128, 136, 138, 140, 142, 366, 378, 382, 384]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [118, 120, 122, 124, 136, 138, 142, 292, 294, 306, 308, 310, 312, 320],
  [108, 110, 118, 120, 122, 124, 128, 130, 136, 138, 140, 142, 414, 420],
  [150, 156, 158, 160, 166, 170, 174, 176, 292, 296, 306, 308, 312, 322],
  [216, 220, 224, 234, 236, 240, 244, 248, 506, 510, 520, 526, 530, 538],
  [36, 42, 46, 50, 56, 60, 68, 110, 120, 124, 126, 136, 138, 142],
  [110, 120, 124, 128, 130, 136, 138, 396, 406, 410, 414, 420, 428, 430],
  [292, 294, 296, 306, 308, 310, 312, 316, 322, 518, 520, 530, 534, 536],
  [292, 296, 306, 308, 312, 316, 320, 510, 518, 520, 526, 530, 534, 538],
  [146, 150, 156, 160, 166, 170, 178, 216, 220, 224, 234, 236, 240, 248],
  [510, 526, 530, 534, 540, 542, 544, 548, 558, 560, 564, 568, 572, 574],
  [42, 44, 48, 52, 54, 60, 64, 66, 68, 298, 302, 308, 314, 322],
  [454, 458, 460, 504, 506, 508, 518, 520, 522, 524, 528, 534, 536, 538],
  [458, 460, 504, 506, 508, 518, 520, 522, 524, 526, 528, 534, 536, 538],
  [366, 368, 372, 376, 378, 388, 390, 394, 398, 404, 408, 412, 414, 424, 426, 430, 434, 436, 444, 448, 450, 460, 462, 466],
  [144, 156, 158, 160, 164, 170, 174, 176, 178, 366, 368, 378, 382, 384],
  [108, 120, 122, 124, 128, 138, 140, 142, 146, 148, 150, 162, 166, 168, 180, 188, 196, 200, 206, 210, 212, 214, 366, 370, 378, 382, 384, 388],
  [645],
  [539],
  [467],
  [395]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [373, 378, 382, 384, 388, 504, 518, 520, 524, 530, 534, 536],
  [323, 510, 518, 520, 526, 530, 534],
  [293, 308, 320, 322],
  [297, 308, 320, 322],
  [308, 312, 316, 320, 510, 518, 520, 526, 530, 534],
  [309, 320],
  [313, 320, 322],
  [320, 510, 518, 520, 526, 530, 534],
  [510, 518, 534, 520, 526, 530],
  [321],
  [309],
  [294, 298, 302, 310, 314],
  [295, 575],
  [299, 310, 518, 520, 530, 534, 536, 294],
  [310, 314, 518, 520, 530, 534, 536, 294],
  [311, 575],
  [310, 518, 294, 520, 530, 534, 536],
  [310, 520, 294, 536, 530, 534],
  [315, 575],
  [301, 575]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [319, 575],
  [317, 575],
  [307, 575],
  [322, 575],
  [575],
  [323],
  [313],
  [293],
  [297],
  [301],
  [319],
  [521, 530, 534, 547, 572],
  [251],
  [215],
  [143, 405, 414, 416, 420, 428, 430],
  [372, 376, 390, 142, 118, 128, 132, 140, 108, 122, 378, 382, 388],
  [373, 378, 382, 140, 128, 122, 108, 118, 120, 124, 136, 138, 142],
  [378, 382, 388, 390, 140, 132, 128, 122, 108, 118, 120, 124, 136, 138, 142],
  [382, 388, 390, 118, 120, 124, 130, 136, 138, 405, 414, 416, 420, 428, 430],
  [388, 390, 430, 118, 120, 124, 130, 136, 138, 405, 414, 416, 420, 428]
]

def rowsAtPart39 : Array (List ℕ) := #[
  [389, 140, 128, 122, 108, 118, 120, 124, 136, 138, 142],
  [118, 120, 124, 130, 136, 138, 405, 414, 416, 420, 428, 430],
  [120, 124, 130, 136, 138, 405, 414, 416, 420, 428, 430],
  [505, 520, 530, 534],
  [525, 520, 530, 534],
  [537, 520, 530, 534],
  [536, 504, 378, 382, 384, 388, 366, 368, 520, 524, 530, 534],
  [520, 530, 534, 391],
  [547, 521, 530, 534],
  [295, 550, 562, 566, 546],
  [299, 550, 562, 566, 546],
  [303, 550, 562, 566, 546],
  [311, 550, 562, 566, 546],
  [550, 562, 546, 566],
  [551, 521, 530, 534],
  [563, 521, 530, 534],
  [521, 530, 534],
  [315, 530, 534],
  [71, 119],
  [43, 56, 60, 311, 314, 70]
]

def rowsAtPart40 : Array (List ℕ) := #[
  [61, 119],
  [57, 68, 119],
  [65, 42, 56, 119],
  [311, 37, 64, 56, 119],
  [227, 232, 236, 248, 535],
  [232, 236, 248, 316, 294, 306, 310, 535],
  [236, 248, 316, 294, 306, 310, 535],
  [249],
  [317, 294, 306, 310, 119],
  [237],
  [531, 534, 119],
  [294, 306, 119, 310],
  [526, 510, 534, 520, 530],
  [239, 232, 316, 306, 310],
  [245, 218, 238, 232],
  [221, 218, 238, 232],
  [225, 218, 238, 232],
  [241, 218, 238, 232],
  [69, 119],
  [421, 119]
]

def rowsAtPart41 : Array (List ℕ) := #[
  [407, 404, 428, 314, 302, 298, 306, 310, 420],
  [411, 404, 428, 314, 302, 298, 306, 310, 420],
  [430, 414, 428, 416, 306, 310, 119],
  [431, 428, 314, 302, 298, 306, 310, 420],
  [428, 416, 306, 310, 119],
  [429, 295, 310, 420],
  [306, 310, 119],
  [310, 119],
  [47, 119],
  [119],
  [51, 42, 56, 314, 302, 298, 306],
  [129, 42, 36, 56, 68, 110, 120, 124, 138, 136],
  [71, 60, 64, 42, 68, 314, 302, 298],
  [55, 60, 64, 42, 56, 314, 302, 298, 306],
  [60, 64, 42, 36, 56, 68, 314, 302, 298, 306, 110, 120, 124, 138, 136],
  [420, 142, 130, 108, 140, 122, 126, 128, 110, 120, 124, 138, 136],
  [245, 218, 232],
  [221, 218, 232],
  [225, 218, 232],
  [218, 216, 234, 232, 535]
]

def rowsAtPart42 : Array (List ℕ) := #[
  [219, 226, 232, 316, 306],
  [217, 218, 226, 232],
  [232, 535, 316, 306],
  [535, 316, 306],
  [384, 378, 382, 390, 142, 108, 140, 122, 128, 120, 124, 138, 136],
  [189, 196, 200, 204, 208, 210, 212],
  [459, 460, 376, 368, 366, 372, 382, 390, 388],
  [460, 376, 368, 366, 372, 378, 382, 527, 530, 534, 430, 426, 424, 414, 412, 408, 404, 398, 388],
  [461, 157],
  [378, 382, 460, 527, 530, 534, 430, 426, 424, 414, 412, 408, 404, 398, 142, 108, 140, 122, 128, 120, 124, 138, 136],
  [382, 157, 170, 527, 530, 534, 430, 426, 424, 414, 412, 408, 404, 398, 142, 108, 140, 122, 128, 120, 124, 138, 136],
  [383, 390, 388],
  [379, 162, 176, 158, 144, 164, 170, 382, 390],
  [171],
  [149, 156],
  [169, 156],
  [164, 144, 158, 176, 162, 527, 530, 534, 430, 426, 424, 414, 412, 408, 404, 398, 142, 108, 140, 122, 128, 120, 124, 138, 136],
  [165, 156],
  [145, 156],
  [159, 156]
]

def rowsAtPart43 : Array (List ℕ) := #[
  [177, 156],
  [163],
  [458, 156, 164, 144, 158, 176, 528, 522, 518, 508, 506, 526, 536, 524, 504, 520, 534],
  [459, 376, 368, 366, 372, 390, 388],
  [164, 144, 158, 176, 528, 522, 518, 508, 506, 526, 390, 536, 524, 504, 520, 534, 142, 108, 140, 122, 128, 120, 124, 138, 136],
  [165],
  [145],
  [159],
  [177],
  [530, 534, 430, 426, 424, 414, 412, 408, 404, 398, 142, 108, 140, 122, 128, 120, 124, 138, 136],
  [391, 142, 108, 140, 122, 128, 120, 124, 138, 136],
  [534, 430, 426, 424, 414, 412, 408, 404, 398, 142, 108, 140, 122, 128, 120, 124, 138, 136],
  [140, 122, 126, 61, 128, 50, 42, 36, 56, 306, 110, 120, 124, 138, 136],
  [122, 126, 61, 50, 42, 36, 56, 68, 306, 110, 120, 124, 138, 136],
  [126, 61, 50, 42, 36, 56, 68, 306, 110, 120, 124, 138, 136],
  [127, 128, 120, 124, 138, 136],
  [42, 36, 56, 68, 314, 302, 298, 306, 110, 120, 124, 138, 136],
  [108, 142, 132, 140, 122, 128, 120, 124, 138, 136],
  [421, 430, 414, 130, 132, 110, 120, 124, 138, 136],
  [404, 428, 420, 430, 414, 130, 128, 310, 314, 302, 298, 306, 110, 120, 124, 138, 136]
]

def rowsAtPart44 : Array (List ℕ) := #[
  [428, 420, 136, 430, 414, 130, 128, 310, 314, 302, 298, 306, 110, 120, 124, 138],
  [430, 414, 130, 132, 128, 295, 310, 314, 302, 298, 306, 110, 120, 124, 138, 136],
  [431, 310, 314, 302, 298, 306],
  [415, 310, 314, 302, 298, 306],
  [132, 140, 122, 128, 295, 310, 314, 302, 298, 306, 110, 120, 124, 138, 136],
  [140, 122, 128, 295, 310, 314, 302, 298, 306, 110, 120, 124, 138, 136],
  [141, 128, 295, 310, 314, 302, 298, 306, 110, 120, 124, 138, 136],
  [128, 295, 310, 314, 302, 298, 306, 110, 120, 124, 138, 136],
  [413, 410, 129, 430, 414, 110, 120, 124, 138, 136],
  [409, 410, 129, 430, 414, 110, 120, 124, 138, 136],
  [425, 410, 129, 430, 414, 110, 120, 124, 138, 136],
  [404, 310, 430, 414, 314, 302, 298, 306, 110, 120, 124, 138, 136],
  [310, 430, 414, 314, 302, 298, 306, 110, 120, 124, 138, 136],
  [43, 56, 311, 314],
  [37, 60, 42, 314, 302, 298],
  [57, 314, 302, 298],
  [69, 60, 311, 314],
  [120, 124, 56, 42, 314, 302, 298, 306, 36, 68, 136, 138],
  [505, 520, 534],
  [537, 520, 534]
]

def rowsAtPart45 : Array (List ℕ) := #[
  [519, 520, 526, 534],
  [521, 534],
  [317],
  [307],
  [535],
  [521],
  [505],
  [537],
  [385, 388, 382, 121, 390, 132],
  [388, 382, 121, 530, 518, 132],
  [382, 121, 530, 518, 132],
  [383, 390],
  [310, 143, 128, 518, 120, 530],
  [310, 109, 128, 518, 120, 530],
  [61, 50, 42, 56, 109, 120],
  [56, 311, 109, 122, 120, 314, 132],
  [109, 122, 128, 518, 120, 530, 132],
  [60, 124, 138, 136, 311, 56, 120, 314],
  [124, 138, 136, 311, 56, 120, 314],
  [373, 388, 518, 530]
]

def rowsAtPart46 : Array (List ℕ) := #[
  [388, 125, 122, 128, 108, 518, 530, 132],
  [389, 390],
  [142, 384, 376, 122, 132, 128, 108, 372, 390],
  [143, 124, 120, 128, 518, 530],
  [57, 141, 124, 120, 128],
  [141, 124, 120, 128, 518, 530],
  [377, 530],
  [122, 132, 128, 108, 518, 530],
  [310, 138, 136, 124, 110, 120, 128, 518, 530],
  [132, 128, 108, 518, 530],
  [130, 136, 142, 108, 140, 122, 126, 128, 110, 120, 124, 138],
  [128, 108, 530, 518],
  [311, 57, 314],
  [57, 518, 530],
  [129, 518, 530],
  [128, 518, 530],
  [518, 530],
  [519],
  [530],
  [507]
]

def rowsAtPart47 : Array (List ℕ) := #[
  [509],
  [511],
  [523],
  [525],
  [527],
  [529],
  [109],
  [369, 384, 376, 132, 122, 128],
  [384, 376, 382, 174, 156, 132, 122, 128],
  [376, 382, 174, 156, 132, 122, 128],
  [382, 178, 174, 160, 156, 132, 122, 128],
  [383],
  [151, 174, 156, 132, 128],
  [160, 174, 156, 132, 128],
  [65, 70, 60, 311, 314, 56, 146],
  [70, 60, 311, 314, 56, 178, 166, 146, 150, 148, 132],
  [60, 311, 314, 56, 178, 166, 146, 150, 148, 132],
  [311, 314, 56, 178, 166, 146, 150, 148, 132],
  [219, 232],
  [217, 232]
]

def rowsAtPart48 : Array (List ℕ) := #[
  [216, 238, 220, 218, 240, 224, 232, 156, 150],
  [232, 310, 150, 156],
  [617, 622, 630, 634, 638, 184, 188, 200, 204, 208, 210, 212],
  [616, 624, 630, 632, 634, 636, 640, 642, 132],
  [617, 630, 634, 638, 184, 188, 200, 204, 208, 210, 212],
  [630, 632, 634, 636, 638, 640, 642, 184, 188, 200, 204, 208, 210, 212, 132],
  [632, 634, 132, 636, 638, 640, 642, 184, 188, 200, 204, 208, 210, 212],
  [634, 636, 132, 212, 638, 640, 642, 184, 188, 200, 204, 208, 210],
  [636, 638, 132, 212, 210, 640, 642, 184, 188, 200, 204, 208],
  [637, 640, 642, 132],
  [640, 642, 184, 188, 200, 204, 208, 210, 212, 132],
  [642, 184, 188, 200, 204, 208, 210, 212, 178, 150, 132],
  [643, 233],
  [188, 200, 204, 208, 210, 212, 642, 174, 156, 132, 128],
  [200, 204, 128, 208, 210, 212, 642, 174, 156, 132],
  [204, 208, 128, 132, 210, 212, 642, 174, 156],
  [204, 210, 128, 132, 156, 212, 642, 174],
  [210, 212, 642, 174, 156, 132, 128],
  [211],
  [213]
]

def rowsAtPart49 : Array (List ℕ) := #[
  [314, 311, 132, 178, 166, 146, 150, 148],
  [174, 156, 132, 128],
  [136, 132],
  [379, 390],
  [311, 156, 132],
  [156, 128, 132],
  [188, 200, 208, 370, 388, 366, 378, 384, 204, 642, 132],
  [200, 208, 132, 370, 388, 366, 378, 384, 204, 642],
  [208, 370, 132, 642, 388, 366, 378, 384, 204],
  [209, 204],
  [389],
  [366, 378, 132, 642, 208, 204, 384],
  [367, 384, 132],
  [379],
  [384, 204, 642, 132],
  [385, 132],
  [205, 132],
  [189, 200, 204],
  [371, 132],
  [200, 132]
]

def rowsAtPart50 : Array (List ℕ) := #[
  [132],
  [111],
  [121],
  [123],
  [125],
  [127],
  [129],
  [131],
  [137],
  [139],
  [141],
  [143],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 500 then (if i < 240 then (if i < 120 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 80 then rowsAtPart3[i-60]?.getD [] else (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []))) else (if i < 180 then (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])) else (if i < 200 then rowsAtPart9[i-180]?.getD [] else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD [])))) else (if i < 360 then (if i < 300 then (if i < 260 then rowsAtPart12[i-240]?.getD [] else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD [])) else (if i < 320 then rowsAtPart15[i-300]?.getD [] else (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []))) else (if i < 420 then (if i < 380 then rowsAtPart18[i-360]?.getD [] else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD [])) else (if i < 460 then (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD []) else (if i < 480 then rowsAtPart23[i-460]?.getD [] else rowsAtPart24[i-480]?.getD []))))) else (if i < 760 then (if i < 620 then (if i < 560 then (if i < 520 then rowsAtPart25[i-500]?.getD [] else (if i < 540 then rowsAtPart26[i-520]?.getD [] else rowsAtPart27[i-540]?.getD [])) else (if i < 580 then rowsAtPart28[i-560]?.getD [] else (if i < 600 then rowsAtPart29[i-580]?.getD [] else rowsAtPart30[i-600]?.getD []))) else (if i < 680 then (if i < 640 then rowsAtPart31[i-620]?.getD [] else (if i < 660 then rowsAtPart32[i-640]?.getD [] else rowsAtPart33[i-660]?.getD [])) else (if i < 720 then (if i < 700 then rowsAtPart34[i-680]?.getD [] else rowsAtPart35[i-700]?.getD []) else (if i < 740 then rowsAtPart36[i-720]?.getD [] else rowsAtPart37[i-740]?.getD [])))) else (if i < 880 then (if i < 820 then (if i < 780 then rowsAtPart38[i-760]?.getD [] else (if i < 800 then rowsAtPart39[i-780]?.getD [] else rowsAtPart40[i-800]?.getD [])) else (if i < 840 then rowsAtPart41[i-820]?.getD [] else (if i < 860 then rowsAtPart42[i-840]?.getD [] else rowsAtPart43[i-860]?.getD []))) else (if i < 940 then (if i < 900 then rowsAtPart44[i-880]?.getD [] else (if i < 920 then rowsAtPart45[i-900]?.getD [] else rowsAtPart46[i-920]?.getD [])) else (if i < 980 then (if i < 960 then rowsAtPart47[i-940]?.getD [] else rowsAtPart48[i-960]?.getD []) else (if i < 1000 then rowsAtPart49[i-980]?.getD [] else rowsAtPart50[i-1000]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 0, 3),
  (1, 1, 0, 4),
  (1, 1, 0, 6),
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 0, 10),
  (1, 1, 0, 12),
  (1, 1, 0, 14),
  (1, 1, 0, 15),
  (1, 1, 0, 16),
  (1, 1, 0, 17),
  (1, 1, 3, 4),
  (1, 1, 3, 5),
  (1, 1, 3, 6),
  (1, 1, 3, 8),
  (1, 1, 3, 10),
  (1, 1, 3, 12),
  (1, 1, 3, 14),
  (1, 1, 3, 15),
  (1, 1, 3, 16)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 3, 17),
  (1, 1, 4, 5),
  (1, 1, 4, 7),
  (1, 1, 4, 9),
  (1, 1, 4, 10),
  (1, 1, 4, 14),
  (1, 1, 4, 16),
  (1, 1, 4, 17),
  (1, 1, 5, 6),
  (1, 1, 5, 8),
  (1, 1, 5, 9),
  (1, 1, 5, 10),
  (1, 1, 5, 12),
  (1, 1, 5, 14),
  (1, 1, 5, 15),
  (1, 1, 5, 16),
  (1, 1, 5, 17),
  (1, 1, 6, 7),
  (1, 1, 6, 9),
  (1, 1, 6, 10)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 6, 14),
  (1, 1, 6, 16),
  (1, 1, 6, 17),
  (1, 1, 7, 8),
  (1, 1, 7, 10),
  (1, 1, 7, 12),
  (1, 1, 7, 14),
  (1, 1, 7, 15),
  (1, 1, 7, 16),
  (1, 1, 7, 17),
  (1, 1, 8, 9),
  (1, 1, 8, 10),
  (1, 1, 8, 14),
  (1, 1, 8, 16),
  (1, 1, 8, 17),
  (1, 1, 9, 10),
  (1, 1, 9, 14),
  (1, 1, 9, 15),
  (1, 1, 9, 17),
  (1, 1, 10, 12)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 10, 14),
  (1, 1, 10, 15),
  (1, 1, 10, 16),
  (1, 1, 10, 17),
  (1, 1, 12, 14),
  (1, 1, 12, 16),
  (1, 1, 12, 17),
  (1, 1, 14, 15),
  (1, 1, 14, 16),
  (1, 1, 14, 17),
  (1, 1, 15, 16),
  (1, 1, 15, 17),
  (1, 1, 16, 17),
  (1, 3, 0, 1),
  (1, 3, 0, 6),
  (1, 3, 0, 7),
  (1, 3, 0, 8),
  (1, 3, 0, 9),
  (1, 3, 0, 11),
  (1, 3, 0, 12)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 0, 14),
  (1, 3, 0, 15),
  (1, 3, 0, 16),
  (1, 3, 0, 17),
  (1, 3, 1, 5),
  (1, 3, 1, 7),
  (1, 3, 1, 9),
  (1, 3, 1, 10),
  (1, 3, 1, 12),
  (1, 3, 1, 14),
  (1, 3, 1, 16),
  (1, 3, 1, 17),
  (1, 3, 5, 6),
  (1, 3, 5, 8),
  (1, 3, 5, 9),
  (1, 3, 5, 10),
  (1, 3, 5, 11),
  (1, 3, 5, 12),
  (1, 3, 5, 14),
  (1, 3, 5, 15)
]

def keysAtPart5 : Array (Key) := #[
  (1, 3, 5, 16),
  (1, 3, 5, 17),
  (1, 3, 6, 7),
  (1, 3, 6, 10),
  (1, 3, 6, 12),
  (1, 3, 6, 14),
  (1, 3, 6, 16),
  (1, 3, 6, 17),
  (1, 3, 7, 8),
  (1, 3, 7, 9),
  (1, 3, 7, 10),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 7, 14),
  (1, 3, 7, 15),
  (1, 3, 7, 16),
  (1, 3, 7, 17),
  (1, 3, 8, 10),
  (1, 3, 8, 12),
  (1, 3, 8, 14)
]

def keysAtPart6 : Array (Key) := #[
  (1, 3, 8, 16),
  (1, 3, 8, 17),
  (1, 3, 9, 10),
  (1, 3, 9, 12),
  (1, 3, 9, 14),
  (1, 3, 9, 16),
  (1, 3, 9, 17),
  (1, 3, 10, 11),
  (1, 3, 10, 12),
  (1, 3, 10, 14),
  (1, 3, 10, 15),
  (1, 3, 10, 17),
  (1, 3, 11, 12),
  (1, 3, 11, 16),
  (1, 3, 11, 17),
  (1, 3, 12, 14),
  (1, 3, 12, 15),
  (1, 3, 12, 16),
  (1, 3, 12, 17),
  (1, 3, 14, 15)
]

def keysAtPart7 : Array (Key) := #[
  (1, 3, 14, 16),
  (1, 3, 14, 17),
  (1, 3, 15, 16),
  (1, 3, 15, 17),
  (1, 3, 16, 17),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 6),
  (1, 4, 0, 8),
  (1, 4, 0, 11),
  (1, 4, 0, 13),
  (1, 4, 0, 15),
  (1, 4, 1, 2),
  (1, 4, 1, 6),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 9),
  (1, 4, 1, 10),
  (1, 4, 1, 12),
  (1, 4, 1, 13)
]

def keysAtPart8 : Array (Key) := #[
  (1, 4, 1, 15),
  (1, 4, 1, 16),
  (1, 4, 2, 3),
  (1, 4, 2, 6),
  (1, 4, 2, 8),
  (1, 4, 2, 11),
  (1, 4, 2, 13),
  (1, 4, 2, 15),
  (1, 4, 3, 6),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 9),
  (1, 4, 3, 10),
  (1, 4, 3, 12),
  (1, 4, 3, 13),
  (1, 4, 3, 15),
  (1, 4, 3, 16),
  (1, 4, 3, 17),
  (1, 4, 6, 7),
  (1, 4, 6, 9)
]

def keysAtPart9 : Array (Key) := #[
  (1, 4, 6, 10),
  (1, 4, 6, 11),
  (1, 4, 6, 12),
  (1, 4, 6, 13),
  (1, 4, 6, 16),
  (1, 4, 6, 17),
  (1, 4, 7, 8),
  (1, 4, 7, 11),
  (1, 4, 7, 13),
  (1, 4, 7, 15),
  (1, 4, 8, 9),
  (1, 4, 8, 10),
  (1, 4, 8, 11),
  (1, 4, 8, 12),
  (1, 4, 8, 13),
  (1, 4, 8, 15),
  (1, 4, 8, 16),
  (1, 4, 8, 17),
  (1, 4, 9, 11),
  (1, 4, 9, 13)
]

def keysAtPart10 : Array (Key) := #[
  (1, 4, 9, 15),
  (1, 4, 10, 11),
  (1, 4, 10, 13),
  (1, 4, 10, 15),
  (1, 4, 11, 12),
  (1, 4, 11, 13),
  (1, 4, 11, 15),
  (1, 4, 11, 16),
  (1, 4, 11, 17),
  (1, 4, 12, 13),
  (1, 4, 12, 15),
  (1, 4, 13, 15),
  (1, 4, 13, 16),
  (1, 4, 13, 17),
  (1, 4, 15, 16),
  (1, 4, 15, 17),
  (1, 5, 0, 2),
  (1, 5, 0, 4),
  (1, 5, 0, 10),
  (1, 5, 0, 12)
]

def keysAtPart11 : Array (Key) := #[
  (1, 5, 0, 14),
  (1, 5, 0, 15),
  (1, 5, 0, 16),
  (1, 5, 0, 17),
  (1, 5, 1, 4),
  (1, 5, 1, 12),
  (1, 5, 1, 14),
  (1, 5, 2, 4),
  (1, 5, 2, 8),
  (1, 5, 2, 10),
  (1, 5, 2, 12),
  (1, 5, 2, 13),
  (1, 5, 2, 14),
  (1, 5, 2, 15),
  (1, 5, 2, 16),
  (1, 5, 2, 17),
  (1, 5, 3, 4),
  (1, 5, 3, 12),
  (1, 5, 3, 14),
  (1, 5, 4, 8)
]

def keysAtPart12 : Array (Key) := #[
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 4, 11),
  (1, 5, 4, 14),
  (1, 5, 4, 15),
  (1, 5, 4, 16),
  (1, 5, 4, 17),
  (1, 5, 8, 12),
  (1, 5, 8, 14),
  (1, 5, 9, 10),
  (1, 5, 9, 12),
  (1, 5, 9, 14),
  (1, 5, 9, 15),
  (1, 5, 9, 16),
  (1, 5, 10, 12),
  (1, 5, 10, 14),
  (1, 5, 10, 17),
  (1, 5, 11, 12),
  (1, 5, 11, 14),
  (1, 5, 12, 14)
]

def keysAtPart13 : Array (Key) := #[
  (1, 5, 12, 15),
  (1, 5, 12, 16),
  (1, 5, 12, 17),
  (1, 5, 14, 15),
  (1, 5, 14, 16),
  (1, 5, 14, 17),
  (1, 5, 15, 17),
  (1, 5, 16, 17),
  (1, 6, 0, 1),
  (1, 6, 0, 3),
  (1, 6, 0, 5),
  (1, 6, 0, 8),
  (1, 6, 0, 11),
  (1, 6, 0, 13),
  (1, 6, 1, 3),
  (1, 6, 1, 5),
  (1, 6, 1, 10),
  (1, 6, 1, 11),
  (1, 6, 1, 13),
  (1, 6, 1, 16)
]

def keysAtPart14 : Array (Key) := #[
  (1, 6, 1, 17),
  (1, 6, 2, 3),
  (1, 6, 2, 5),
  (1, 6, 2, 8),
  (1, 6, 2, 11),
  (1, 6, 2, 13),
  (1, 6, 3, 4),
  (1, 6, 3, 5),
  (1, 6, 3, 8),
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 3, 11),
  (1, 6, 3, 12),
  (1, 6, 3, 14),
  (1, 6, 3, 16),
  (1, 6, 3, 17),
  (1, 6, 4, 5),
  (1, 6, 4, 8),
  (1, 6, 4, 11),
  (1, 6, 4, 13)
]

def keysAtPart15 : Array (Key) := #[
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 14),
  (1, 6, 5, 16),
  (1, 6, 5, 17),
  (1, 6, 8, 9),
  (1, 6, 8, 10),
  (1, 6, 8, 12),
  (1, 6, 8, 13),
  (1, 6, 8, 14),
  (1, 6, 8, 16),
  (1, 6, 8, 17),
  (1, 6, 9, 11),
  (1, 6, 9, 13),
  (1, 6, 9, 16),
  (1, 6, 10, 11),
  (1, 6, 10, 13)
]

def keysAtPart16 : Array (Key) := #[
  (1, 6, 11, 12),
  (1, 6, 11, 13),
  (1, 6, 11, 14),
  (1, 6, 11, 16),
  (1, 6, 11, 17),
  (1, 6, 12, 13),
  (1, 6, 13, 14),
  (1, 6, 13, 16),
  (1, 6, 13, 17),
  (1, 6, 16, 17),
  (1, 8, 2, 3),
  (1, 8, 2, 5),
  (1, 8, 2, 7),
  (1, 8, 2, 11),
  (1, 8, 2, 13),
  (1, 8, 3, 4),
  (1, 8, 3, 5),
  (1, 8, 3, 6),
  (1, 8, 3, 7),
  (1, 8, 3, 9)
]

def keysAtPart17 : Array (Key) := #[
  (1, 8, 3, 10),
  (1, 8, 3, 11),
  (1, 8, 3, 12),
  (1, 8, 3, 13),
  (1, 8, 3, 14),
  (1, 8, 3, 15),
  (1, 8, 3, 16),
  (1, 8, 3, 17),
  (1, 8, 4, 5),
  (1, 8, 4, 7),
  (1, 8, 4, 11),
  (1, 8, 4, 13),
  (1, 8, 5, 6),
  (1, 8, 5, 9),
  (1, 8, 5, 10),
  (1, 8, 5, 11),
  (1, 8, 5, 12),
  (1, 8, 5, 14),
  (1, 8, 5, 15),
  (1, 8, 5, 16)
]

def keysAtPart18 : Array (Key) := #[
  (1, 8, 5, 17),
  (1, 8, 6, 7),
  (1, 8, 6, 9),
  (1, 8, 6, 11),
  (1, 8, 6, 13),
  (1, 8, 7, 9),
  (1, 8, 7, 10),
  (1, 8, 7, 11),
  (1, 8, 7, 12),
  (1, 8, 7, 14),
  (1, 8, 7, 15),
  (1, 8, 7, 16),
  (1, 8, 7, 17),
  (1, 8, 9, 10),
  (1, 8, 9, 11),
  (1, 8, 9, 13),
  (1, 8, 9, 14),
  (1, 8, 9, 15),
  (1, 8, 9, 17),
  (1, 8, 10, 11)
]

def keysAtPart19 : Array (Key) := #[
  (1, 8, 10, 12),
  (1, 8, 10, 13),
  (1, 8, 10, 16),
  (1, 8, 11, 12),
  (1, 8, 11, 13),
  (1, 8, 11, 14),
  (1, 8, 11, 15),
  (1, 8, 11, 16),
  (1, 8, 11, 17),
  (1, 8, 12, 13),
  (1, 8, 13, 14),
  (1, 8, 13, 15),
  (1, 8, 13, 16),
  (1, 8, 13, 17),
  (1, 8, 16, 17),
  (1, 10, 3, 4),
  (1, 10, 3, 5),
  (1, 10, 3, 6),
  (1, 10, 3, 8),
  (1, 10, 3, 9)
]

def keysAtPart20 : Array (Key) := #[
  (1, 10, 3, 12),
  (1, 10, 3, 14),
  (1, 10, 3, 15),
  (1, 10, 3, 17),
  (1, 10, 4, 5),
  (1, 10, 4, 6),
  (1, 10, 4, 8),
  (1, 10, 4, 9),
  (1, 10, 4, 11),
  (1, 10, 4, 12),
  (1, 10, 4, 14),
  (1, 10, 4, 15),
  (1, 10, 4, 16),
  (1, 10, 4, 17),
  (1, 10, 5, 6),
  (1, 10, 5, 8),
  (1, 10, 5, 12),
  (1, 10, 5, 15),
  (1, 10, 6, 9),
  (1, 10, 6, 11)
]

def keysAtPart21 : Array (Key) := #[
  (1, 10, 6, 12),
  (1, 10, 6, 14),
  (1, 10, 6, 17),
  (1, 10, 8, 9),
  (1, 10, 8, 11),
  (1, 10, 8, 12),
  (1, 10, 8, 14),
  (1, 10, 8, 17),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 9, 14),
  (1, 10, 9, 15),
  (1, 10, 9, 16),
  (1, 10, 9, 17),
  (1, 10, 11, 12),
  (1, 10, 11, 14),
  (1, 10, 11, 15),
  (1, 10, 11, 17),
  (1, 10, 12, 14),
  (1, 10, 12, 15)
]

def keysAtPart22 : Array (Key) := #[
  (1, 10, 12, 17),
  (1, 10, 14, 15),
  (1, 10, 14, 17),
  (1, 10, 15, 17),
  (1, 11, 0, 4),
  (1, 11, 0, 6),
  (1, 11, 0, 8),
  (1, 11, 0, 9),
  (1, 11, 0, 10),
  (1, 11, 0, 12),
  (1, 11, 0, 14),
  (1, 11, 0, 15),
  (1, 11, 1, 12),
  (1, 11, 4, 5),
  (1, 11, 4, 7),
  (1, 11, 4, 9),
  (1, 11, 4, 10),
  (1, 11, 4, 12),
  (1, 11, 4, 16),
  (1, 11, 4, 17)
]

def keysAtPart23 : Array (Key) := #[
  (1, 11, 5, 6),
  (1, 11, 5, 8),
  (1, 11, 5, 10),
  (1, 11, 5, 12),
  (1, 11, 5, 14),
  (1, 11, 5, 15),
  (1, 11, 6, 7),
  (1, 11, 6, 9),
  (1, 11, 6, 10),
  (1, 11, 6, 12),
  (1, 11, 6, 16),
  (1, 11, 6, 17),
  (1, 11, 7, 8),
  (1, 11, 7, 9),
  (1, 11, 7, 10),
  (1, 11, 7, 12),
  (1, 11, 7, 14),
  (1, 11, 7, 15),
  (1, 11, 8, 9),
  (1, 11, 8, 10)
]

def keysAtPart24 : Array (Key) := #[
  (1, 11, 8, 12),
  (1, 11, 8, 16),
  (1, 11, 8, 17),
  (1, 11, 9, 10),
  (1, 11, 9, 12),
  (1, 11, 9, 14),
  (1, 11, 9, 15),
  (1, 11, 9, 16),
  (1, 11, 9, 17),
  (1, 11, 10, 12),
  (1, 11, 10, 14),
  (1, 11, 10, 15),
  (1, 11, 12, 14),
  (1, 11, 12, 15),
  (1, 11, 12, 16),
  (1, 11, 12, 17),
  (1, 11, 14, 16),
  (1, 11, 14, 17),
  (1, 11, 15, 16),
  (1, 11, 15, 17)
]

def keysAtPart25 : Array (Key) := #[
  (1, 11, 16, 17),
  (1, 12, 1, 11),
  (1, 12, 1, 13),
  (1, 12, 1, 14),
  (1, 12, 1, 17),
  (1, 12, 2, 11),
  (1, 12, 2, 13),
  (1, 12, 6, 11),
  (1, 12, 6, 13),
  (1, 12, 6, 14),
  (1, 12, 6, 17),
  (1, 12, 8, 11),
  (1, 12, 8, 13),
  (1, 12, 8, 14),
  (1, 12, 8, 17),
  (1, 12, 9, 11),
  (1, 12, 11, 13),
  (1, 12, 11, 14),
  (1, 12, 11, 15),
  (1, 12, 11, 17)
]

def keysAtPart26 : Array (Key) := #[
  (1, 12, 13, 14),
  (1, 12, 13, 15),
  (1, 12, 13, 17),
  (1, 12, 14, 15),
  (1, 12, 14, 17),
  (1, 12, 15, 17),
  (1, 14, 0, 1),
  (1, 14, 0, 3),
  (1, 14, 0, 11),
  (1, 14, 0, 13),
  (1, 14, 1, 3),
  (1, 14, 1, 7),
  (1, 14, 1, 10),
  (1, 14, 1, 11),
  (1, 14, 1, 13),
  (1, 14, 1, 15),
  (1, 14, 1, 16),
  (1, 14, 1, 17),
  (1, 14, 2, 3),
  (1, 14, 2, 11)
]

def keysAtPart27 : Array (Key) := #[
  (1, 14, 2, 13),
  (1, 14, 3, 7),
  (1, 14, 3, 8),
  (1, 14, 3, 9),
  (1, 14, 3, 10),
  (1, 14, 3, 12),
  (1, 14, 3, 13),
  (1, 14, 3, 15),
  (1, 14, 3, 16),
  (1, 14, 3, 17),
  (1, 14, 7, 11),
  (1, 14, 7, 13),
  (1, 14, 8, 11),
  (1, 14, 8, 13),
  (1, 14, 8, 15),
  (1, 14, 8, 17),
  (1, 14, 9, 11),
  (1, 14, 9, 13),
  (1, 14, 10, 11),
  (1, 14, 10, 13)
]

def keysAtPart28 : Array (Key) := #[
  (1, 14, 11, 12),
  (1, 14, 11, 13),
  (1, 14, 11, 15),
  (1, 14, 11, 16),
  (1, 14, 11, 17),
  (1, 14, 12, 13),
  (1, 14, 13, 15),
  (1, 14, 13, 16),
  (1, 14, 13, 17),
  (1, 14, 15, 17),
  (1, 15, 0, 3),
  (1, 15, 0, 5),
  (1, 15, 0, 11),
  (1, 15, 0, 13),
  (1, 15, 1, 3),
  (1, 15, 1, 5),
  (1, 15, 1, 11),
  (1, 15, 1, 13),
  (1, 15, 1, 16),
  (1, 15, 2, 3)
]

def keysAtPart29 : Array (Key) := #[
  (1, 15, 2, 5),
  (1, 15, 2, 11),
  (1, 15, 2, 13),
  (1, 15, 3, 4),
  (1, 15, 3, 5),
  (1, 15, 3, 9),
  (1, 15, 3, 10),
  (1, 15, 3, 12),
  (1, 15, 3, 14),
  (1, 15, 3, 16),
  (1, 15, 3, 17),
  (1, 15, 4, 5),
  (1, 15, 4, 11),
  (1, 15, 4, 13),
  (1, 15, 5, 9),
  (1, 15, 5, 10),
  (1, 15, 5, 11),
  (1, 15, 5, 12),
  (1, 15, 5, 14),
  (1, 15, 5, 16)
]

def keysAtPart30 : Array (Key) := #[
  (1, 15, 5, 17),
  (1, 15, 9, 11),
  (1, 15, 9, 13),
  (1, 15, 10, 11),
  (1, 15, 10, 13),
  (1, 15, 11, 12),
  (1, 15, 11, 14),
  (1, 15, 11, 16),
  (1, 15, 11, 17),
  (1, 15, 12, 13),
  (1, 15, 13, 14),
  (1, 15, 13, 16),
  (1, 15, 13, 17),
  (1, 15, 16, 17),
  (1, 17, 1, 2),
  (1, 17, 1, 4),
  (1, 17, 1, 6),
  (1, 17, 1, 10),
  (1, 17, 1, 12),
  (1, 17, 1, 14)
]

def keysAtPart31 : Array (Key) := #[
  (1, 17, 1, 15),
  (1, 17, 2, 3),
  (1, 17, 2, 5),
  (1, 17, 2, 9),
  (1, 17, 2, 11),
  (1, 17, 2, 12),
  (1, 17, 2, 13),
  (1, 17, 2, 15),
  (1, 17, 2, 16),
  (1, 17, 3, 4),
  (1, 17, 3, 6),
  (1, 17, 3, 10),
  (1, 17, 3, 12),
  (1, 17, 3, 14),
  (1, 17, 3, 15),
  (1, 17, 4, 9),
  (1, 17, 4, 11),
  (1, 17, 4, 13),
  (1, 17, 4, 15),
  (1, 17, 4, 16)
]

def keysAtPart32 : Array (Key) := #[
  (1, 17, 5, 6),
  (1, 17, 5, 10),
  (1, 17, 5, 14),
  (1, 17, 5, 15),
  (1, 17, 6, 9),
  (1, 17, 6, 11),
  (1, 17, 6, 12),
  (1, 17, 6, 13),
  (1, 17, 6, 15),
  (1, 17, 6, 16),
  (1, 17, 9, 10),
  (1, 17, 9, 12),
  (1, 17, 9, 14),
  (1, 17, 9, 15),
  (1, 17, 10, 11),
  (1, 17, 10, 12),
  (1, 17, 10, 13),
  (1, 17, 10, 15),
  (1, 17, 10, 16),
  (1, 17, 11, 12)
]

def keysAtPart33 : Array (Key) := #[
  (1, 17, 11, 14),
  (1, 17, 11, 15),
  (1, 17, 12, 15),
  (1, 17, 12, 16),
  (1, 17, 13, 14),
  (1, 17, 13, 15),
  (1, 17, 14, 15),
  (1, 17, 14, 16),
  (1, 17, 15, 16),
  (2, 202389, 0, 0),
  (2, 22101, 0, 0),
  (2, 56158, 0, 0),
  (2, 54102, 0, 0),
  (2, 54100, 0, 0),
  (2, 218773, 0, 0),
  (2, 56668, 0, 0),
  (2, 22103, 0, 0),
  (2, 203437, 0, 0),
  (2, 202405, 0, 0),
  (2, 237463, 0, 0)
]

def keysAtPart34 : Array (Key) := #[
  (2, 155231, 0, 0),
  (2, 155223, 0, 0),
  (2, 185943, 0, 0),
  (2, 153173, 0, 0),
  (2, 251092, 0, 0),
  (2, 54613, 0, 0),
  (2, 249807, 0, 0),
  (2, 134317, 0, 0),
  (2, 152277, 0, 0),
  (2, 253903, 0, 0),
  (2, 251799, 0, 0),
  (2, 202381, 0, 0),
  (2, 201869, 0, 0),
  (2, 89943, 0, 0),
  (2, 87717, 0, 0),
  (2, 253935, 0, 0),
  (2, 52046, 0, 0),
  (2, 23070, 0, 0),
  (2, 53071, 0, 0),
  (2, 150701, 0, 0)
]

def keysAtPart35 : Array (Key) := #[
  (2, 171356, 0, 0),
  (2, 119636, 0, 0),
  (2, 233455, 0, 0),
  (2, 87125, 0, 0),
  (2, 170334, 0, 0),
  (2, 68621, 0, 0),
  (2, 120021, 0, 0),
  (2, 237535, 0, 0),
  (2, 253855, 0, 0),
  (2, 187732, 0, 0),
  (2, 221087, 0, 0),
  (2, 185180, 0, 0),
  (2, 119132, 0, 0),
  (2, 185684, 0, 0),
  (2, 137502, 0, 0),
  (2, 120405, 0, 0),
  (2, 51550, 0, 0),
  (2, 121166, 0, 0),
  (2, 198317, 0, 0),
  (2, 6670, 0, 0)
]

def keysAtPart36 : Array (Key) := #[
  (2, 73231, 0, 0),
  (2, 4620, 0, 0),
  (2, 136727, 0, 0),
  (2, 120469, 0, 0),
  (2, 72877, 0, 0),
  (2, 201389, 0, 0),
  (2, 155167, 0, 0),
  (2, 87575, 0, 0),
  (2, 104085, 0, 0),
  (2, 219031, 0, 0),
  (2, 121692, 0, 0),
  (2, 235495, 0, 0),
  (2, 237543, 0, 0),
  (2, 181086, 0, 0),
  (2, 6686, 0, 0),
  (2, 23086, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 360 then (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))))) else (if i < 260 then (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0))) else (if i < 300 then (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0)))))) else (if i < 540 then (if i < 440 then (if i < 400 then (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0)) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0))) else (if i < 480 then (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0)) else (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else (if i < 520 then keysAtPart25[i-500]?.getD (3,0,0,0) else keysAtPart26[i-520]?.getD (3,0,0,0))))) else (if i < 640 then (if i < 580 then (if i < 560 then keysAtPart27[i-540]?.getD (3,0,0,0) else keysAtPart28[i-560]?.getD (3,0,0,0)) else (if i < 600 then keysAtPart29[i-580]?.getD (3,0,0,0) else (if i < 620 then keysAtPart30[i-600]?.getD (3,0,0,0) else keysAtPart31[i-620]?.getD (3,0,0,0)))) else (if i < 680 then (if i < 660 then keysAtPart32[i-640]?.getD (3,0,0,0) else keysAtPart33[i-660]?.getD (3,0,0,0)) else (if i < 700 then keysAtPart34[i-680]?.getD (3,0,0,0) else (if i < 720 then keysAtPart35[i-700]?.getD (3,0,0,0) else keysAtPart36[i-720]?.getD (3,0,0,0)))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(628, 617), (639, 621), (649, 625), (658, 633), (663, 637), (667, 641), (668, 643), (685, 0)],
  [(537, 507), (549, 511), (555, 521), (564, 527), (568, 531), (569, 535), (674, 0)],
  [(504, 435), (510, 445), (514, 449), (519, 455), (522, 459), (524, 461), (525, 463), (678, 0)],
  [(403, 367), (413, 369), (422, 373), (427, 377), (433, 379), (437, 383), (440, 385), (442, 389), (443, 391), (671, 0)],
  [(737, 539), (397, 367), (405, 369), (697, 0)],
  [(347, 295), (360, 299), (372, 303), (378, 307), (388, 311), (393, 315), (394, 321), (713, 0)],
  [(330, 295), (331, 299), (332, 303), (333, 311), (334, 315), (673, 0)],
  [(335, 295), (348, 299), (349, 303), (350, 311), (351, 315), (673, 0)],
  [(737, 539), (741, 323), (742, 293), (743, 297), (727, 306), (339, 295), (353, 299), (365, 303), (374, 311), (375, 315), (673, 0)],
  [(340, 295), (354, 299), (366, 303), (373, 307), (379, 311), (381, 315), (713, 0)],
  [(342, 295), (356, 299), (368, 303), (380, 309), (383, 311), (389, 315), (673, 0)],
  [(745, 309), (741, 323), (746, 313), (744, 316), (344, 295), (357, 299), (369, 303), (385, 311), (390, 315), (673, 0)],
  [(741, 323), (747, 320), (346, 295), (359, 299), (371, 303), (382, 309), (387, 311), (392, 315), (701, 0)],
  [(346, 295), (359, 299), (371, 303), (382, 309), (387, 311), (392, 315), (394, 323), (701, 0)],
  [(749, 321), (745, 0)],
  [(749, 321), (750, 309), (713, 306), (673, 322), (378, 0)],
  [(750, 309), (330, 293), (335, 297), (337, 301), (339, 307), (342, 313), (344, 317), (345, 319), (347, 323), (590, 547), (600, 551), (608, 563), (612, 567), (613, 573), (682, 0)],
  [(750, 309), (331, 293), (348, 297), (353, 307), (356, 313), (357, 317), (360, 323), (726, 0)],
  [(750, 309), (753, 299), (751, 302), (332, 293), (349, 297), (365, 307), (368, 313), (369, 317), (372, 323), (726, 0)],
  [(750, 309), (333, 293), (350, 297), (363, 301), (374, 307), (383, 313), (385, 317), (386, 319), (388, 323), (590, 547), (600, 551), (608, 563), (612, 567), (613, 573), (682, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(750, 309), (754, 314), (334, 293), (351, 297), (375, 307), (389, 313), (390, 317), (393, 323), (726, 0)],
  [(756, 518), (531, 507), (541, 511), (550, 527), (674, 0)],
  [(750, 309), (334, 293), (351, 297), (364, 301), (375, 307), (389, 313), (390, 317), (391, 319), (393, 323), (590, 547), (600, 551), (608, 563), (612, 567), (613, 573), (682, 0)],
  [(749, 321), (337, 295), (352, 299), (361, 303), (362, 307), (363, 311), (364, 315), (713, 0)],
  [(749, 321), (345, 295), (358, 299), (370, 303), (377, 307), (386, 311), (391, 315), (713, 0)],
  [(749, 321), (344, 295), (357, 299), (369, 303), (376, 307), (385, 311), (390, 315), (713, 0)],
  [(339, 295), (353, 299), (365, 303), (374, 311), (375, 315), (751, 0)],
  [(749, 321), (750, 309), (590, 547), (600, 551), (608, 563), (612, 567), (613, 573), (759, 301), (760, 319), (761, 317), (762, 307), (746, 313), (742, 293), (743, 297), (682, 0)],
  [(749, 321), (752, 295), (755, 311), (758, 315), (762, 307), (763, 322), (360, 299), (372, 303), (713, 0)],
  [(749, 321), (347, 295), (360, 299), (372, 303), (378, 307), (388, 311), (393, 315), (713, 0)],
  [(749, 321), (765, 323), (746, 0)],
  [(749, 321), (750, 309), (765, 323), (742, 0)],
  [(749, 321), (750, 309), (765, 323), (743, 0)],
  [(749, 321), (750, 309), (765, 323), (337, 295), (352, 299), (361, 303), (363, 311), (364, 315), (673, 0)],
  [(749, 321), (750, 309), (765, 323), (345, 295), (358, 299), (370, 303), (386, 311), (391, 315), (673, 0)],
  [(764, 575), (542, 511), (552, 527), (570, 541), (574, 543), (579, 545), (583, 549), (585, 559), (586, 561), (587, 565), (588, 569), (729, 0)],
  [(280, 219), (295, 223), (307, 227), (314, 233), (324, 239), (328, 243), (329, 249), (683, 0)],
  [(223, 181), (235, 185), (246, 189), (256, 201), (262, 205), (265, 209), (266, 211), (267, 213), (706, 0)],
  [(91, 111), (101, 119), (107, 121), (121, 125), (134, 131), (141, 137), (143, 139), (444, 397), (454, 411), (691, 0)],
  [(696, 366), (395, 369), (400, 385), (672, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(397, 367), (420, 385), (719, 0)],
  [(776, 373), (775, 376), (398, 367), (425, 385), (719, 0)],
  [(444, 397), (454, 411), (774, 143), (691, 110), (73, 109), (85, 123), (86, 127), (87, 129), (88, 133), (90, 141), (777, 378), (399, 367), (418, 373), (423, 377), (429, 385), (432, 393), (717, 0)],
  [(778, 382), (408, 369), (419, 373), (424, 377), (428, 379), (434, 385), (672, 0)],
  [(401, 367), (430, 379), (435, 383), (438, 385), (719, 0)],
  [(444, 397), (454, 411), (774, 143), (691, 110), (73, 109), (85, 123), (87, 129), (90, 141), (780, 389), (779, 390), (402, 367), (431, 379), (436, 383), (439, 385), (719, 0)],
  [(444, 397), (453, 407), (454, 411), (781, 118), (84, 111), (97, 133), (718, 0)],
  [(526, 507), (527, 511), (528, 527), (674, 0)],
  [(532, 507), (544, 511), (558, 527), (674, 0)],
  [(536, 507), (548, 511), (563, 527), (674, 0)],
  [(737, 539), (697, 518), (531, 507), (541, 511), (550, 527), (674, 0)],
  [(783, 505), (784, 525), (785, 537), (402, 367), (411, 369), (431, 379), (436, 383), (439, 385), (441, 389), (786, 0)],
  [(589, 573), (771, 0)],
  [(750, 309), (764, 575), (765, 323), (766, 313), (767, 293), (768, 297), (769, 301), (770, 319), (339, 307), (344, 317), (715, 542), (682, 572), (578, 0)],
  [(750, 309), (764, 575), (765, 323), (766, 313), (767, 293), (768, 297), (769, 301), (770, 319), (353, 307), (357, 317), (715, 542), (682, 572), (578, 0)],
  [(750, 309), (764, 575), (765, 323), (766, 313), (767, 293), (768, 297), (769, 301), (770, 319), (365, 307), (369, 317), (715, 542), (682, 572), (578, 0)],
  [(750, 309), (764, 575), (765, 323), (766, 313), (767, 293), (768, 297), (769, 301), (770, 319), (374, 307), (385, 317), (715, 542), (682, 572), (578, 0)],
  [(749, 321), (750, 309), (764, 575), (765, 323), (766, 313), (767, 293), (768, 297), (769, 301), (770, 319), (789, 295), (790, 299), (791, 303), (792, 311), (715, 542), (673, 314), (578, 573), (375, 307), (390, 317), (682, 0)],
  [(764, 575), (571, 541), (575, 543), (580, 545), (584, 547), (591, 549), (594, 559), (595, 561), (596, 563), (597, 565), (598, 569), (599, 573), (710, 0)],
  [(764, 575), (572, 541), (576, 543), (581, 545), (592, 549), (601, 559), (603, 561), (605, 565), (606, 569), (607, 573), (542, 511), (552, 527), (729, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(764, 575), (788, 547), (794, 551), (795, 563), (793, 566), (573, 541), (577, 543), (582, 545), (593, 549), (602, 559), (604, 561), (609, 565), (610, 569), (611, 573), (710, 0)],
  [(343, 295), (384, 311), (796, 521), (757, 536), (785, 0)],
  [(10, 37), (20, 43), (36, 47), (49, 51), (63, 57), (66, 61), (72, 69), (84, 111), (92, 121), (93, 125), (94, 127), (98, 137), (99, 139), (101, 143), (724, 0)],
  [(749, 321), (11, 45), (13, 49), (14, 53), (17, 65), (18, 67), (341, 295), (355, 299), (367, 303), (374, 307), (709, 0)],
  [(6, 37), (16, 43), (32, 47), (45, 51), (59, 57), (66, 71), (84, 111), (92, 121), (93, 125), (94, 127), (97, 133), (98, 137), (99, 139), (100, 141), (687, 0)],
  [(5, 37), (15, 43), (31, 47), (44, 51), (55, 55), (59, 61), (63, 71), (84, 111), (92, 121), (93, 125), (95, 129), (98, 137), (99, 139), (677, 0)],
  [(7, 37), (33, 47), (46, 51), (56, 55), (64, 61), (68, 69), (69, 71), (84, 111), (92, 121), (93, 125), (95, 129), (98, 137), (99, 139), (677, 0)],
  [(749, 321), (765, 323), (355, 299), (367, 303), (374, 307), (384, 315), (0, 43), (1, 45), (2, 49), (3, 53), (6, 61), (8, 67), (675, 0)],
  [(772, 251), (270, 217), (275, 219), (282, 221), (287, 223), (296, 225), (301, 235), (303, 239), (304, 241), (305, 245), (566, 531), (708, 0)],
  [(750, 309), (765, 323), (766, 313), (767, 293), (768, 297), (769, 301), (772, 251), (547, 511), (562, 527), (566, 531), (804, 227), (680, 242), (273, 217), (278, 219), (285, 221), (299, 225), (316, 235), (325, 241), (326, 245), (690, 0)],
  [(737, 539), (535, 507), (547, 511), (554, 521), (562, 527), (566, 531), (805, 232), (271, 217), (283, 221), (297, 225), (308, 235), (310, 241), (312, 245), (723, 0)],
  [(772, 251), (279, 219), (294, 223), (306, 227), (313, 233), (317, 235), (323, 239), (327, 243), (703, 0)],
  [(749, 321), (750, 309), (765, 323), (357, 299), (369, 303), (390, 315), (673, 0)],
  [(772, 251), (807, 249), (276, 219), (290, 223), (302, 227), (309, 233), (318, 239), (319, 243), (670, 0)],
  [(737, 539), (529, 505), (534, 507), (540, 509), (546, 511), (551, 519), (553, 521), (557, 523), (559, 525), (561, 527), (567, 537), (97, 133), (98, 137), (702, 0)],
  [(807, 249), (809, 237), (808, 317), (806, 535), (810, 531), (796, 521), (757, 536), (785, 0)],
  [(674, 506), (748, 518), (531, 0)],
  [(750, 309), (765, 323), (766, 313), (767, 293), (768, 297), (769, 301), (807, 249), (291, 223), (303, 227), (321, 243), (681, 0)],
  [(772, 251), (807, 249), (293, 223), (305, 227), (326, 243), (670, 0)],
  [(772, 251), (807, 249), (281, 223), (282, 227), (285, 243), (670, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(772, 251), (807, 249), (286, 223), (296, 227), (299, 243), (670, 0)],
  [(772, 251), (807, 249), (292, 223), (304, 227), (325, 243), (670, 0)],
  [(9, 37), (19, 43), (35, 47), (48, 51), (62, 57), (72, 71), (84, 111), (92, 121), (93, 125), (94, 127), (97, 133), (98, 137), (99, 139), (100, 141), (687, 0)],
  [(449, 397), (463, 407), (475, 411), (484, 415), (489, 417), (494, 429), (495, 431), (84, 111), (92, 121), (93, 125), (96, 131), (97, 133), (98, 137), (99, 139), (718, 0)],
  [(750, 309), (765, 323), (460, 409), (461, 413), (464, 425), (465, 427), (712, 0)],
  [(750, 309), (765, 323), (466, 409), (472, 413), (476, 425), (477, 427), (712, 0)],
  [(749, 321), (750, 309), (84, 111), (92, 121), (93, 125), (96, 131), (97, 133), (98, 137), (99, 139), (811, 294), (819, 421), (336, 299), (338, 303), (343, 315), (782, 405), (820, 407), (821, 411), (718, 396), (445, 409), (446, 413), (450, 425), (451, 427), (711, 0)],
  [(750, 309), (765, 323), (459, 405), (471, 409), (482, 413), (497, 425), (499, 427), (712, 0)],
  [(750, 309), (765, 323), (811, 294), (819, 421), (336, 299), (338, 303), (343, 315), (823, 431), (822, 414), (455, 405), (467, 409), (478, 413), (485, 425), (486, 427), (712, 0)],
  [(749, 321), (750, 309), (458, 405), (470, 409), (481, 413), (487, 415), (496, 425), (498, 427), (500, 431), (336, 299), (338, 303), (343, 315), (711, 0)],
  [(84, 111), (92, 121), (93, 125), (95, 129), (96, 131), (98, 137), (99, 139), (811, 294), (819, 421), (336, 299), (338, 303), (343, 315), (825, 429), (823, 431), (824, 416), (448, 397), (462, 407), (474, 411), (483, 415), (725, 0)],
  [(749, 321), (750, 309), (765, 323), (826, 306), (339, 295), (353, 299), (365, 303), (375, 315), (673, 0)],
  [(750, 309), (765, 323), (12, 43), (21, 45), (28, 49), (29, 53), (30, 55), (32, 61), (33, 65), (34, 67), (35, 69), (827, 310), (355, 299), (367, 303), (384, 315), (730, 0)],
  [(749, 321), (765, 323), (84, 111), (92, 121), (93, 125), (94, 127), (97, 133), (98, 137), (99, 139), (100, 141), (798, 71), (800, 61), (818, 69), (827, 310), (828, 47), (801, 57), (355, 299), (367, 303), (374, 307), (384, 315), (799, 43), (802, 65), (803, 37), (687, 50), (22, 45), (37, 49), (43, 53), (47, 67), (675, 0)],
  [(749, 321), (765, 323), (22, 45), (37, 49), (43, 53), (45, 61), (46, 65), (47, 67), (675, 0)],
  [(829, 119), (110, 123), (122, 127), (128, 133), (131, 143), (705, 0)],
  [(750, 309), (765, 323), (27, 45), (42, 49), (54, 53), (58, 55), (71, 67), (730, 0)],
  [(749, 321), (765, 323), (23, 45), (38, 49), (50, 53), (57, 67), (675, 0)],
  [(749, 321), (765, 323), (832, 71), (830, 51), (833, 55), (831, 129), (677, 46), (21, 45), (28, 49), (29, 53), (34, 67), (675, 0)],
  [(829, 119), (721, 414), (447, 397), (473, 411), (483, 417), (487, 429), (488, 431), (692, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(322, 239), (814, 0)],
  [(284, 239), (815, 0)],
  [(298, 239), (816, 0)],
  [(772, 251), (807, 249), (809, 237), (836, 245), (837, 221), (838, 225), (547, 511), (562, 527), (566, 531), (690, 240), (320, 239), (817, 0)],
  [(750, 309), (766, 313), (767, 293), (768, 297), (769, 301), (772, 251), (807, 249), (274, 223), (277, 239), (278, 243), (676, 0)],
  [(772, 251), (807, 249), (269, 223), (272, 239), (273, 243), (670, 0)],
  [(772, 251), (807, 249), (809, 237), (804, 227), (840, 219), (841, 217), (839, 234), (289, 223), (315, 239), (316, 243), (670, 0)],
  [(737, 539), (807, 249), (809, 237), (535, 507), (547, 511), (554, 521), (562, 527), (566, 531), (842, 232), (271, 217), (283, 221), (297, 225), (308, 235), (310, 241), (312, 245), (723, 0)],
  [(829, 119), (719, 366), (776, 373), (780, 389), (395, 369), (398, 377), (672, 0)],
  [(773, 215), (829, 119), (217, 181), (224, 183), (227, 185), (236, 187), (240, 199), (242, 203), (689, 0)],
  [(502, 435), (506, 437), (508, 445), (512, 449), (516, 455), (521, 463), (716, 0)],
  [(737, 539), (738, 467), (739, 395), (528, 505), (533, 507), (539, 509), (550, 519), (552, 521), (556, 523), (558, 525), (560, 529), (563, 537), (787, 391), (846, 459), (731, 454), (501, 435), (505, 437), (507, 445), (511, 449), (515, 451), (518, 463), (733, 0)],
  [(738, 467), (503, 435), (509, 445), (513, 449), (517, 455), (520, 459), (523, 463), (147, 145), (163, 149), (178, 159), (179, 163), (180, 165), (182, 169), (184, 177), (694, 0)],
  [(829, 119), (552, 521), (776, 373), (780, 389), (787, 391), (844, 384), (400, 367), (409, 369), (425, 377), (847, 0)],
  [(739, 395), (147, 145), (178, 159), (179, 163), (180, 165), (184, 177), (848, 461), (552, 521), (849, 378), (787, 391), (399, 367), (407, 369), (418, 373), (423, 377), (429, 385), (704, 0)],
  [(408, 369), (419, 373), (424, 377), (428, 379), (434, 385), (672, 0)],
  [(739, 395), (399, 367), (407, 369), (418, 373), (423, 377), (429, 385), (704, 0)],
  [(150, 145), (159, 147), (166, 149), (174, 151), (183, 157), (188, 159), (194, 161), (199, 163), (202, 165), (205, 167), (209, 169), (211, 175), (212, 177), (213, 179), (695, 0)],
  [(853, 171), (152, 147), (162, 151), (164, 161), (165, 167), (167, 175), (669, 0)],
  [(853, 171), (158, 147), (173, 151), (193, 161), (204, 167), (210, 175), (669, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(738, 467), (829, 119), (853, 171), (552, 521), (780, 389), (787, 391), (851, 383), (850, 157), (852, 379), (854, 149), (855, 169), (849, 460), (503, 435), (509, 445), (513, 449), (517, 455), (520, 459), (523, 463), (694, 0)],
  [(853, 171), (157, 147), (172, 151), (191, 161), (201, 167), (203, 175), (669, 0)],
  [(853, 171), (145, 147), (146, 151), (148, 161), (149, 167), (151, 175), (669, 0)],
  [(853, 171), (154, 147), (169, 151), (186, 161), (187, 167), (189, 175), (669, 0)],
  [(853, 171), (161, 147), (176, 151), (196, 161), (207, 167), (214, 175), (669, 0)],
  [(853, 171), (156, 147), (171, 151), (179, 157), (190, 161), (198, 167), (200, 175), (669, 0)],
  [(737, 539), (738, 467), (861, 163), (854, 149), (855, 169), (732, 460), (503, 435), (509, 445), (513, 449), (517, 455), (523, 463), (694, 0)],
  [(520, 461), (851, 383), (846, 0)],
  [(737, 539), (829, 119), (853, 171), (861, 163), (780, 389), (851, 383), (852, 379), (776, 373), (844, 384), (400, 367), (409, 369), (425, 377), (863, 459), (732, 460), (862, 156), (848, 0)],
  [(180, 157), (857, 0)],
  [(147, 157), (858, 0)],
  [(178, 157), (859, 0)],
  [(184, 157), (860, 0)],
  [(861, 163), (865, 165), (866, 145), (867, 159), (868, 177), (796, 521), (856, 527), (783, 505), (784, 525), (785, 537), (787, 391), (812, 510), (530, 507), (538, 509), (541, 519), (543, 523), (545, 529), (864, 0)],
  [(829, 119), (402, 367), (431, 379), (436, 383), (439, 385), (719, 0)],
  [(865, 165), (866, 145), (867, 159), (868, 177), (869, 530), (870, 391), (529, 505), (534, 507), (540, 509), (551, 519), (553, 521), (557, 523), (559, 525), (561, 527), (565, 529), (567, 537), (864, 0)],
  [(749, 321), (750, 309), (766, 313), (767, 293), (829, 119), (32, 47), (66, 71), (687, 132), (79, 109), (132, 131), (138, 143), (835, 420), (452, 399), (457, 405), (469, 409), (480, 413), (484, 415), (492, 425), (493, 427), (495, 431), (871, 534), (843, 316), (344, 295), (385, 311), (720, 0)],
  [(829, 119), (831, 129), (872, 140), (137, 133), (144, 143), (705, 0)],
  [(32, 47), (66, 71), (873, 122), (112, 133), (115, 141), (687, 0)],
  [(829, 119), (853, 171), (861, 163), (865, 165), (866, 145), (867, 159), (868, 177), (77, 109), (109, 123), (123, 133), (125, 141), (126, 143), (780, 389), (870, 391), (851, 383), (777, 378), (852, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(830, 51), (831, 129), (875, 127), (874, 61), (834, 64), (33, 47), (56, 55), (69, 71), (677, 0)],
  [(829, 119), (853, 171), (861, 163), (865, 165), (866, 145), (867, 159), (868, 177), (870, 391), (780, 389), (851, 383), (777, 378), (852, 0)],
  [(449, 397), (463, 407), (475, 411), (489, 417), (494, 429), (718, 0)],
  [(749, 321), (750, 309), (820, 407), (821, 411), (725, 396), (445, 409), (446, 413), (450, 425), (451, 427), (711, 0)],
  [(829, 119), (879, 404), (456, 417), (781, 0)],
  [(878, 421), (825, 429), (880, 0)],
  [(495, 421), (500, 429), (823, 0)],
  [(750, 309), (765, 323), (455, 405), (467, 409), (478, 413), (484, 421), (485, 425), (486, 427), (487, 429), (712, 0)],
  [(882, 431), (883, 415), (881, 130), (78, 109), (134, 143), (877, 0)],
  [(829, 119), (344, 317), (882, 431), (883, 415), (884, 132), (843, 535), (79, 109), (132, 131), (138, 143), (721, 420), (452, 399), (457, 405), (469, 409), (480, 413), (492, 425), (493, 427), (871, 0)],
  [(133, 131), (137, 133), (882, 431), (883, 415), (881, 0)],
  [(882, 431), (883, 415), (886, 141), (885, 122), (111, 131), (112, 133), (881, 0)],
  [(829, 119), (446, 397), (479, 417), (480, 421), (481, 429), (127, 131), (691, 0)],
  [(829, 119), (445, 397), (468, 417), (469, 421), (470, 429), (127, 131), (691, 0)],
  [(829, 119), (450, 397), (490, 417), (492, 421), (496, 429), (127, 131), (691, 0)],
  [(749, 321), (750, 309), (829, 119), (751, 294), (887, 128), (127, 131), (128, 133), (878, 421), (825, 429), (821, 411), (888, 413), (889, 409), (890, 425), (711, 426), (451, 397), (491, 417), (691, 0)],
  [(829, 119), (751, 294), (891, 404), (887, 128), (444, 397), (454, 411), (456, 417), (457, 421), (458, 429), (127, 131), (691, 0)],
  [(16, 61), (20, 71), (799, 0)],
  [(750, 309), (765, 323), (1, 45), (2, 49), (3, 53), (4, 55), (7, 65), (8, 67), (9, 69), (730, 0)],
  [(750, 309), (765, 323), (15, 43), (24, 45), (39, 49), (51, 53), (55, 55), (59, 61), (60, 65), (61, 67), (62, 69), (730, 0)]
]

def hintsAtPart8 : Array (List (ℕ × ℕ)) := #[
  [(749, 321), (765, 323), (19, 43), (26, 45), (41, 49), (53, 53), (62, 57), (68, 65), (70, 67), (355, 299), (367, 303), (374, 307), (675, 0)],
  [(876, 110), (73, 109), (85, 123), (87, 129), (88, 133), (90, 141), (91, 143), (877, 0)],
  [(529, 531), (783, 0)],
  [(567, 531), (785, 0)],
  [(531, 507), (541, 511), (551, 531), (674, 0)],
  [(553, 531), (796, 0)],
  [(749, 321), (750, 309), (765, 323), (344, 295), (357, 299), (369, 303), (385, 311), (390, 315), (673, 0)],
  [(749, 321), (750, 309), (765, 323), (339, 295), (353, 299), (365, 303), (374, 311), (375, 315), (673, 0)],
  [(902, 317), (903, 307), (843, 0)],
  [(904, 535), (901, 0)],
  [(904, 535), (905, 521), (898, 0)],
  [(904, 535), (905, 521), (899, 0)],
  [(829, 119), (400, 367), (420, 373), (425, 377), (429, 379), (74, 109), (102, 123), (103, 129), (106, 141), (107, 143), (696, 0)],
  [(737, 539), (829, 119), (853, 171), (861, 163), (865, 165), (866, 145), (867, 159), (868, 177), (904, 535), (905, 521), (906, 505), (907, 537), (74, 109), (102, 123), (103, 129), (106, 141), (107, 143), (784, 525), (787, 391), (852, 379), (908, 385), (740, 373), (775, 376), (398, 367), (406, 369), (697, 0)],
  [(739, 395), (853, 171), (861, 163), (865, 165), (866, 145), (867, 159), (868, 177), (904, 535), (905, 521), (909, 388), (787, 391), (401, 367), (410, 369), (421, 373), (426, 377), (438, 385), (704, 0)],
  [(435, 389), (851, 0)],
  [(750, 309), (765, 323), (766, 313), (767, 293), (768, 297), (902, 317), (903, 307), (904, 535), (905, 521), (907, 537), (91, 111), (116, 123), (121, 125), (138, 133), (141, 137), (143, 139), (144, 141), (797, 315), (726, 294), (336, 299), (338, 303), (884, 0)],
  [(750, 309), (765, 323), (766, 313), (767, 293), (768, 297), (902, 317), (903, 307), (904, 535), (905, 521), (907, 537), (73, 111), (75, 123), (76, 125), (79, 133), (80, 137), (81, 139), (82, 141), (797, 315), (726, 294), (336, 299), (338, 303), (884, 0)],
  [(903, 307), (6, 37), (65, 69), (73, 111), (75, 123), (76, 125), (77, 127), (80, 137), (81, 139), (873, 0)],
  [(829, 119), (903, 307), (355, 299), (367, 303), (73, 111), (76, 125), (77, 127), (80, 137), (81, 139), (83, 143), (893, 43), (830, 51), (914, 61), (894, 37), (896, 69), (705, 0)]
]

def hintsAtPart9 : Array (List (ℕ × ℕ)) := #[
  [(904, 535), (913, 310), (797, 315), (355, 299), (367, 303), (915, 56), (895, 0)],
  [(903, 307), (355, 299), (367, 303), (893, 43), (896, 69), (894, 37), (897, 0)],
  [(903, 307), (355, 299), (367, 303), (893, 43), (917, 60), (6, 37), (65, 69), (897, 0)],
  [(737, 539), (904, 535), (905, 521), (906, 505), (907, 537), (397, 367), (405, 369), (418, 379), (419, 383), (420, 385), (784, 525), (697, 0)],
  [(737, 539), (829, 119), (853, 171), (861, 163), (865, 165), (866, 145), (867, 159), (868, 177), (904, 535), (905, 521), (906, 505), (907, 537), (120, 141), (121, 143), (919, 373), (784, 525), (787, 391), (851, 383), (852, 379), (775, 376), (398, 367), (406, 369), (425, 385), (697, 0)],
  [(739, 395), (853, 171), (861, 163), (865, 165), (866, 145), (867, 159), (868, 177), (401, 367), (410, 369), (421, 373), (426, 377), (435, 383), (438, 385), (704, 0)],
  [(829, 119), (853, 171), (861, 163), (865, 165), (866, 145), (867, 159), (868, 177), (911, 383), (921, 389), (852, 379), (672, 368), (775, 140), (395, 367), (412, 393), (125, 127), (717, 0)],
  [(904, 535), (141, 137), (143, 139), (912, 310), (797, 315), (355, 299), (367, 303), (918, 56), (895, 0)],
  [(5, 37), (15, 43), (31, 47), (44, 51), (55, 55), (59, 61), (62, 69), (63, 71), (90, 111), (140, 137), (142, 139), (677, 0)],
  [(749, 321), (750, 309), (766, 313), (767, 293), (829, 119), (903, 307), (904, 535), (90, 111), (115, 123), (140, 137), (142, 139), (144, 143), (924, 57), (797, 315), (918, 311), (720, 294), (336, 299), (338, 303), (886, 0)],
  [(904, 535), (905, 521), (906, 505), (907, 537), (398, 367), (406, 369), (423, 379), (424, 383), (425, 385), (426, 389), (784, 525), (786, 0)],
  [(829, 119), (853, 171), (861, 163), (865, 165), (866, 145), (867, 159), (868, 177), (904, 535), (905, 521), (926, 377), (787, 391), (911, 383), (921, 389), (852, 379), (910, 121), (919, 373), (920, 125), (923, 143), (925, 141), (775, 0)],
  [(750, 309), (765, 323), (766, 313), (767, 293), (768, 297), (902, 317), (903, 307), (904, 535), (905, 521), (907, 537), (797, 315), (726, 294), (336, 299), (338, 303), (887, 0)],
  [(904, 535), (927, 122), (797, 315), (85, 111), (102, 121), (108, 125), (113, 137), (114, 139), (928, 310), (355, 299), (367, 303), (918, 56), (895, 0)],
  [(904, 535), (835, 420), (452, 399), (457, 405), (469, 409), (480, 413), (484, 415), (492, 425), (493, 427), (495, 431), (871, 0)],
  [(929, 132), (88, 111), (104, 121), (112, 123), (118, 125), (123, 127), (132, 131), (135, 137), (136, 139), (137, 141), (138, 143), (930, 0)],
  [(355, 299), (367, 303), (895, 0)],
  [(750, 309), (765, 323), (766, 313), (767, 293), (768, 297), (902, 317), (903, 307), (904, 535), (905, 521), (907, 537), (15, 43), (24, 45), (39, 49), (51, 53), (55, 55), (59, 61), (60, 65), (61, 67), (62, 69), (797, 315), (932, 311), (726, 294), (336, 299), (338, 303), (730, 0)],
  [(749, 321), (750, 309), (766, 313), (767, 293), (829, 119), (903, 307), (904, 535), (87, 111), (103, 121), (110, 123), (117, 125), (129, 137), (130, 139), (131, 143), (933, 57), (797, 315), (918, 311), (720, 294), (336, 299), (338, 303), (882, 431), (883, 415), (892, 0)],
  [(931, 108), (74, 121), (75, 123), (79, 133), (916, 0)]
]

def hintsAtPart10 : Array (List (ℕ × ℕ)) := #[
  [(934, 129), (935, 0)],
  [(904, 535), (905, 521), (550, 527), (900, 0)],
  [(937, 519), (936, 0)],
  [(938, 530), (534, 0)],
  [(938, 530), (540, 0)],
  [(938, 530), (546, 0)],
  [(938, 530), (557, 0)],
  [(938, 530), (559, 0)],
  [(938, 530), (561, 0)],
  [(938, 530), (565, 0)],
  [(737, 539), (904, 535), (905, 521), (906, 505), (907, 537), (937, 519), (939, 507), (940, 509), (941, 511), (942, 523), (943, 525), (944, 527), (79, 133), (80, 137), (702, 0)],
  [(737, 539), (904, 535), (905, 521), (906, 505), (907, 537), (937, 519), (939, 507), (940, 509), (941, 511), (942, 523), (943, 525), (944, 527), (946, 109), (405, 373), (411, 391), (702, 136), (922, 142), (141, 0)],
  [(737, 539), (739, 395), (853, 171), (861, 163), (865, 165), (866, 145), (867, 159), (868, 177), (904, 535), (905, 521), (906, 505), (907, 537), (937, 519), (939, 507), (940, 509), (941, 511), (942, 523), (943, 525), (944, 527), (946, 109), (947, 369), (702, 136), (714, 366), (141, 143), (397, 373), (402, 391), (922, 0)],
  [(865, 165), (866, 145), (867, 159), (868, 177), (904, 535), (905, 521), (906, 505), (907, 537), (937, 519), (939, 507), (940, 509), (942, 523), (943, 525), (944, 527), (945, 529), (948, 384), (862, 458), (400, 367), (409, 369), (420, 373), (438, 389), (439, 391), (863, 0)],
  [(853, 171), (865, 165), (866, 145), (867, 159), (868, 177), (949, 376), (398, 367), (406, 369), (423, 379), (425, 385), (734, 0)],
  [(436, 391), (911, 0)],
  [(737, 539), (904, 535), (905, 521), (906, 505), (907, 537), (937, 519), (939, 507), (940, 509), (941, 511), (942, 523), (943, 525), (944, 527), (951, 383), (170, 161), (177, 179), (702, 136), (950, 122), (113, 0)],
  [(737, 539), (750, 309), (765, 323), (766, 313), (767, 293), (768, 297), (853, 171), (867, 159), (868, 177), (903, 307), (904, 535), (905, 521), (906, 505), (907, 537), (937, 519), (939, 507), (940, 509), (941, 511), (942, 523), (943, 525), (944, 527), (951, 383), (952, 151), (702, 136), (722, 166), (113, 123), (208, 179), (950, 0)],
  [(749, 321), (853, 171), (861, 163), (866, 145), (867, 159), (868, 177), (902, 317), (903, 307), (17, 43), (25, 45), (40, 49), (52, 53), (67, 67), (355, 299), (367, 303), (700, 0)],
  [(737, 539), (749, 321), (765, 323), (865, 165), (866, 145), (867, 159), (903, 307), (904, 535), (905, 521), (906, 505), (907, 537), (937, 519), (939, 507), (940, 509), (941, 511), (942, 523), (943, 525), (944, 527), (355, 299), (367, 303), (799, 43), (954, 65), (702, 136), (830, 51), (894, 37), (89, 111), (105, 121), (119, 125), (124, 127), (139, 139), (140, 141), (699, 46), (21, 45), (28, 49), (29, 53), (34, 67), (675, 0)]
]

def hintsAtPart11 : Array (List (ℕ × ℕ)) := #[
  [(355, 299), (367, 303), (896, 69), (893, 43), (955, 70), (69, 65), (832, 0)],
  [(737, 539), (865, 165), (866, 145), (867, 159), (903, 307), (904, 535), (905, 521), (906, 505), (907, 537), (937, 519), (939, 507), (940, 509), (941, 511), (942, 523), (943, 525), (944, 527), (355, 299), (367, 303), (893, 43), (956, 60), (702, 136), (830, 51), (6, 37), (32, 47), (64, 65), (66, 71), (89, 111), (105, 121), (119, 125), (124, 127), (139, 139), (140, 141), (699, 0)],
  [(902, 317), (903, 307), (275, 227), (840, 0)],
  [(268, 219), (270, 227), (841, 0)],
  [(772, 251), (807, 249), (809, 237), (853, 171), (679, 234), (289, 223), (301, 227), (316, 243), (670, 0)],
  [(902, 317), (903, 307), (958, 219), (959, 217), (813, 239), (837, 221), (838, 225), (817, 241), (960, 0)],
  [(773, 215), (614, 615), (621, 619), (684, 0)],
  [(737, 539), (829, 119), (904, 535), (905, 521), (906, 505), (907, 537), (937, 519), (939, 507), (940, 509), (941, 511), (942, 523), (943, 525), (944, 527), (685, 620), (702, 136), (615, 615), (629, 619), (113, 123), (140, 141), (141, 143), (698, 0)],
  [(622, 623), (962, 0)],
  [(773, 215), (964, 617), (963, 624), (616, 615), (630, 619), (640, 623), (684, 0)],
  [(965, 630), (623, 617), (635, 621), (644, 625), (685, 0)],
  [(773, 215), (966, 632), (617, 615), (631, 619), (641, 623), (650, 631), (684, 0)],
  [(967, 634), (624, 617), (636, 621), (645, 625), (654, 633), (685, 0)],
  [(737, 539), (829, 119), (904, 535), (905, 521), (906, 505), (907, 537), (937, 519), (939, 507), (940, 509), (941, 511), (942, 523), (943, 525), (944, 527), (618, 615), (625, 617), (632, 619), (646, 625), (651, 631), (655, 633), (659, 635), (702, 136), (113, 123), (140, 141), (141, 143), (698, 0)],
  [(969, 637), (968, 638), (626, 617), (637, 621), (647, 625), (656, 633), (685, 0)],
  [(773, 215), (970, 640), (619, 615), (633, 619), (642, 623), (652, 631), (660, 635), (664, 639), (684, 0)],
  [(736, 645), (772, 251), (620, 615), (627, 617), (638, 621), (648, 625), (653, 631), (657, 633), (661, 635), (662, 637), (666, 641), (288, 223), (300, 227), (311, 243), (693, 0)],
  [(737, 539), (773, 215), (861, 163), (904, 535), (905, 521), (906, 505), (907, 537), (937, 519), (939, 507), (940, 509), (941, 511), (942, 523), (943, 525), (944, 527), (946, 109), (951, 383), (854, 149), (855, 169), (952, 151), (953, 160), (702, 136), (155, 147), (192, 167), (197, 179), (105, 121), (113, 123), (119, 125), (139, 139), (140, 141), (141, 143), (971, 184), (949, 376), (216, 181), (228, 197), (231, 207), (398, 367), (415, 371), (423, 379), (425, 385), (426, 389), (735, 0)],
  [(973, 188), (239, 197), (845, 0)],
  [(773, 215), (974, 200), (218, 181), (229, 185), (241, 189), (249, 199), (688, 0)]
]

def hintsAtPart12 : Array (List (ℕ × ℕ)) := #[
  [(773, 215), (853, 171), (975, 208), (220, 181), (226, 183), (232, 185), (238, 187), (243, 189), (248, 197), (251, 199), (255, 201), (258, 203), (707, 0)],
  [(773, 215), (829, 119), (976, 204), (219, 181), (225, 183), (230, 185), (237, 187), (247, 197), (250, 199), (254, 201), (257, 203), (259, 209), (686, 0)],
  [(773, 215), (221, 181), (233, 185), (244, 189), (252, 199), (260, 205), (263, 209), (688, 0)],
  [(773, 215), (222, 181), (234, 185), (245, 189), (253, 199), (261, 205), (264, 209), (688, 0)],
  [(932, 57), (957, 0)],
  [(978, 211), (979, 213), (854, 149), (952, 151), (953, 160), (977, 642), (155, 147), (192, 167), (197, 179), (972, 233), (961, 310), (384, 315), (980, 0)],
  [(737, 539), (904, 535), (905, 521), (906, 505), (907, 537), (937, 519), (939, 507), (940, 509), (941, 511), (942, 523), (943, 525), (944, 527), (702, 0)],
  [(853, 171), (861, 163), (865, 165), (866, 145), (867, 159), (868, 177), (951, 383), (852, 0)],
  [(355, 299), (367, 303), (384, 315), (854, 149), (982, 136), (895, 57), (129, 129), (981, 174), (160, 147), (175, 151), (206, 167), (215, 179), (957, 0)],
  [(807, 249), (809, 237), (853, 171), (981, 174), (984, 311), (160, 147), (175, 151), (195, 161), (206, 167), (215, 179), (961, 232), (271, 217), (283, 221), (297, 225), (308, 235), (310, 241), (728, 0)],
  [(773, 215), (861, 163), (946, 109), (951, 383), (978, 211), (979, 213), (982, 136), (105, 121), (113, 123), (119, 125), (129, 129), (139, 139), (140, 141), (141, 143), (985, 156), (153, 147), (163, 149), (168, 151), (181, 167), (182, 169), (185, 179), (971, 184), (216, 181), (228, 197), (231, 207), (735, 0)],
  [(978, 211), (979, 213), (986, 188), (239, 197), (845, 0)],
  [(773, 215), (987, 200), (218, 181), (229, 185), (241, 189), (249, 199), (688, 0)],
  [(773, 215), (853, 171), (978, 211), (979, 213), (220, 181), (226, 183), (232, 185), (238, 187), (243, 189), (248, 197), (251, 199), (255, 201), (258, 203), (707, 0)],
  [(441, 391), (921, 0)],
  [(951, 383), (990, 389), (988, 370), (404, 369), (414, 373), (415, 377), (417, 391), (671, 0)],
  [(990, 389), (395, 369), (397, 373), (398, 377), (399, 379), (402, 391), (672, 0)],
  [(431, 391), (983, 0)],
  [(993, 379), (989, 209), (992, 367), (991, 0)],
  [(829, 119), (946, 109), (951, 383), (990, 389), (993, 379), (400, 367), (420, 373), (425, 377), (439, 391), (982, 136), (113, 123), (129, 129), (140, 141), (141, 143), (696, 0)]
]

def hintsAtPart13 : Array (List (ℕ × ℕ)) := #[
  [(773, 215), (829, 119), (978, 211), (979, 213), (219, 181), (225, 183), (230, 185), (237, 187), (247, 197), (250, 199), (254, 201), (257, 203), (259, 209), (686, 0)],
  [(978, 211), (979, 213), (239, 197), (243, 209), (845, 0)],
  [(951, 383), (990, 389), (993, 379), (396, 367), (404, 369), (414, 373), (415, 377), (416, 385), (417, 391), (671, 0)],
  [(773, 215), (861, 163), (946, 109), (951, 383), (978, 211), (979, 213), (990, 389), (993, 379), (982, 136), (995, 385), (996, 205), (998, 371), (105, 121), (113, 123), (119, 125), (129, 129), (139, 139), (140, 141), (141, 143), (992, 367), (989, 209), (994, 642), (997, 189), (985, 156), (620, 615), (634, 619), (643, 623), (653, 631), (661, 635), (665, 639), (153, 147), (163, 149), (168, 151), (181, 167), (182, 169), (684, 184), (216, 181), (228, 197), (231, 207), (735, 0)],
  [(773, 215), (996, 205), (999, 200), (989, 209), (218, 181), (229, 185), (241, 189), (249, 199), (688, 0)],
  [(1000, 132), (88, 0)],
  [(1000, 132), (104, 0)],
  [(1000, 132), (112, 0)],
  [(1000, 132), (118, 0)],
  [(1000, 132), (123, 0)],
  [(1000, 132), (128, 0)],
  [(1000, 132), (132, 0)],
  [(1000, 132), (135, 0)],
  [(1000, 132), (136, 0)],
  [(1000, 132), (137, 0)],
  [(1000, 132), (138, 0)],
  [(946, 109), (1001, 111), (1002, 121), (1003, 123), (1004, 125), (1005, 127), (1006, 129), (1007, 131), (1008, 137), (1009, 139), (1010, 141), (1011, 143), (930, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 876 then (if i < 796 then (if i < 756 then hintsAtPart0[i-736]?.getD [] else (if i < 776 then hintsAtPart1[i-756]?.getD [] else hintsAtPart2[i-776]?.getD [])) else (if i < 836 then (if i < 816 then hintsAtPart3[i-796]?.getD [] else hintsAtPart4[i-816]?.getD []) else (if i < 856 then hintsAtPart5[i-836]?.getD [] else hintsAtPart6[i-856]?.getD []))) else (if i < 936 then (if i < 896 then hintsAtPart7[i-876]?.getD [] else (if i < 916 then hintsAtPart8[i-896]?.getD [] else hintsAtPart9[i-916]?.getD [])) else (if i < 976 then (if i < 956 then hintsAtPart10[i-936]?.getD [] else hintsAtPart11[i-956]?.getD []) else (if i < 996 then hintsAtPart12[i-976]?.getD [] else hintsAtPart13[i-996]?.getD []))))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (736+i)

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
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 736) : testSeed i = true := by
  have partition : List.range 736 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 16) ++ (List.range' 624 16) ++ (List.range' 640 16) ++ (List.range' 656 16) ++ (List.range' 672 16) ++ (List.range' 688 16) ++ (List.range' 704 16) ++ (List.range' 720 16) := by decide +kernel
  have all : (List.range 736).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576, allSeedsChunk592, allSeedsChunk608, allSeedsChunk624, allSeedsChunk640, allSeedsChunk656, allSeedsChunk672, allSeedsChunk688, allSeedsChunk704, allSeedsChunk720]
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
theorem allRupChunk180 : (List.range' 180 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk192 : (List.range' 192 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk204 : (List.range' 204 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk216 : (List.range' 216 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk228 : (List.range' 228 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk240 : (List.range' 240 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk252 : (List.range' 252 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk264 : (List.range' 264 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk276 : (List.range' 276 1).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 277) : testRup i = true := by
  have partition : List.range 277 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 12) ++ (List.range' 156 12) ++ (List.range' 168 12) ++ (List.range' 180 12) ++ (List.range' 192 12) ++ (List.range' 204 12) ++ (List.range' 216 12) ++ (List.range' 228 12) ++ (List.range' 240 12) ++ (List.range' 252 12) ++ (List.range' 264 12) ++ (List.range' 276 1) := by decide +kernel
  have all : (List.range 277).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144, allRupChunk156, allRupChunk168, allRupChunk180, allRupChunk192, allRupChunk204, allRupChunk216, allRupChunk228, allRupChunk240, allRupChunk252, allRupChunk264, allRupChunk276]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 736 1012 allSeeds
  · intro j lo hi
    have check := allRup (j-736) (by omega)
    have e : 736+(j-736) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29307_aux

theorem PEqualNP.Outside.L_lib_29307 :
    let N : List (List ℕ) := [[9, 10], [2, 11], [3, 12], [4, 13], [5, 14], [6, 7], [7, 15], [16, 17], [0, 1], [1, 2, 10], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [7, 8], [0, 8, 17], [0, 8]]
    ∀ M : List (List ℕ), M.length = 18 →
      (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29307_aux.verified M hM
