import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30689_aux
def base : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 16], [17, 18], [19, 20], [7, 8], [8, 21], [9, 10], [22, 23], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5], [5, 6, 18], [5, 6], [6, 7, 20], [6, 7], [8, 9], [0, 10, 23], [0, 10]]
def n : ℕ := 24
def s : ℕ := 13
def t : ℕ := 19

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
  [99, 123],
  [105, 123],
  [109, 123],
  [113, 123],
  [117, 123],
  [121, 123],
  [123, 125],
  [123, 129],
  [123, 131],
  [123, 135],
  [123, 143],
  [145, 147],
  [145, 155],
  [145, 157],
  [145, 161],
  [145, 165],
  [145, 169],
  [145, 173],
  [145, 175],
  [145, 179]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [145, 181],
  [145, 183],
  [145, 185],
  [145, 189],
  [147, 149],
  [147, 155],
  [147, 159],
  [147, 163],
  [147, 169],
  [147, 171],
  [147, 175],
  [147, 187],
  [147, 189],
  [149, 155],
  [149, 157],
  [149, 159],
  [149, 161],
  [149, 165],
  [149, 169],
  [149, 173]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [149, 175],
  [149, 179],
  [149, 181],
  [149, 183],
  [149, 185],
  [149, 189],
  [155, 157],
  [155, 161],
  [155, 163],
  [155, 165],
  [155, 167],
  [155, 169],
  [155, 171],
  [155, 173],
  [155, 175],
  [155, 179],
  [155, 181],
  [155, 183],
  [155, 185],
  [155, 189]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [155, 191],
  [157, 159],
  [157, 163],
  [157, 169],
  [157, 171],
  [157, 175],
  [157, 187],
  [157, 189],
  [159, 161],
  [159, 165],
  [159, 169],
  [159, 173],
  [159, 175],
  [159, 179],
  [159, 181],
  [159, 183],
  [159, 185],
  [159, 189],
  [161, 163],
  [161, 169]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [161, 171],
  [161, 175],
  [161, 187],
  [161, 189],
  [163, 165],
  [163, 169],
  [163, 173],
  [163, 175],
  [163, 179],
  [163, 181],
  [163, 183],
  [163, 185],
  [163, 189],
  [165, 169],
  [165, 171],
  [165, 175],
  [165, 187],
  [165, 189],
  [167, 169],
  [167, 175]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [167, 185],
  [167, 189],
  [169, 171],
  [169, 173],
  [169, 175],
  [169, 179],
  [169, 181],
  [169, 183],
  [169, 185],
  [169, 187],
  [169, 189],
  [171, 173],
  [171, 179],
  [171, 183],
  [173, 175],
  [173, 185],
  [173, 187],
  [173, 189],
  [175, 179],
  [175, 181]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [175, 183],
  [175, 185],
  [175, 187],
  [175, 189],
  [175, 191],
  [179, 181],
  [179, 185],
  [179, 187],
  [179, 189],
  [181, 183],
  [181, 185],
  [181, 187],
  [181, 189],
  [181, 191],
  [183, 185],
  [183, 187],
  [183, 189],
  [185, 187],
  [185, 191],
  [187, 189]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [189, 191],
  [289, 291],
  [289, 295],
  [289, 299],
  [289, 309],
  [289, 317],
  [289, 321],
  [289, 325],
  [289, 327],
  [291, 295],
  [291, 299],
  [291, 307],
  [291, 309],
  [291, 315],
  [291, 321],
  [291, 327],
  [291, 329],
  [291, 331],
  [291, 333],
  [291, 335]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [295, 299],
  [295, 309],
  [295, 327],
  [295, 331],
  [295, 335],
  [299, 307],
  [299, 309],
  [299, 311],
  [299, 313],
  [299, 315],
  [299, 317],
  [299, 321],
  [299, 327],
  [299, 331],
  [299, 333],
  [299, 335],
  [307, 321],
  [307, 327],
  [309, 313],
  [309, 315]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [309, 321],
  [309, 323],
  [309, 327],
  [309, 329],
  [309, 331],
  [309, 335],
  [311, 317],
  [311, 321],
  [311, 325],
  [311, 327],
  [311, 331],
  [313, 321],
  [315, 317],
  [315, 321],
  [315, 325],
  [315, 327],
  [315, 331],
  [317, 321],
  [317, 329],
  [317, 335]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [321, 327],
  [321, 331],
  [321, 333],
  [321, 335],
  [323, 331],
  [325, 329],
  [325, 335],
  [327, 329],
  [327, 333],
  [327, 335],
  [329, 331],
  [331, 335],
  [385, 391],
  [385, 395],
  [385, 399],
  [385, 417],
  [385, 423],
  [385, 427],
  [387, 391],
  [387, 395]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [387, 399],
  [387, 407],
  [387, 417],
  [387, 421],
  [387, 423],
  [387, 425],
  [387, 427],
  [387, 429],
  [387, 431],
  [389, 391],
  [389, 395],
  [389, 399],
  [389, 417],
  [389, 423],
  [389, 427],
  [391, 393],
  [391, 395],
  [391, 397],
  [391, 399],
  [391, 407]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [391, 413],
  [391, 415],
  [391, 419],
  [391, 421],
  [391, 423],
  [391, 425],
  [391, 427],
  [391, 429],
  [391, 431],
  [393, 395],
  [393, 399],
  [393, 417],
  [393, 423],
  [393, 427],
  [395, 397],
  [395, 399],
  [395, 407],
  [395, 409],
  [395, 411],
  [395, 413]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [395, 415],
  [395, 417],
  [395, 419],
  [395, 421],
  [395, 423],
  [395, 425],
  [395, 427],
  [395, 429],
  [395, 431],
  [397, 399],
  [397, 417],
  [397, 423],
  [397, 427],
  [399, 407],
  [399, 409],
  [399, 411],
  [399, 413],
  [399, 415],
  [399, 417],
  [399, 419]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [399, 421],
  [399, 423],
  [399, 425],
  [399, 429],
  [399, 431],
  [407, 409],
  [407, 413],
  [407, 417],
  [407, 423],
  [407, 427],
  [409, 417],
  [409, 421],
  [409, 423],
  [409, 425],
  [409, 427],
  [409, 431],
  [411, 417],
  [411, 423],
  [411, 427],
  [413, 417]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [413, 421],
  [413, 423],
  [413, 425],
  [413, 427],
  [413, 429],
  [413, 431],
  [415, 417],
  [415, 423],
  [415, 427],
  [417, 421],
  [417, 423],
  [417, 425],
  [417, 427],
  [417, 429],
  [417, 431],
  [419, 423],
  [419, 427],
  [419, 429],
  [421, 423],
  [421, 427]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [423, 425],
  [423, 429],
  [423, 431],
  [425, 427],
  [425, 429],
  [427, 429],
  [427, 431],
  [429, 431],
  [485, 487],
  [485, 491],
  [485, 495],
  [485, 499],
  [485, 503],
  [485, 505],
  [485, 509],
  [485, 513],
  [485, 523],
  [485, 525],
  [487, 489],
  [487, 491]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [487, 493],
  [487, 495],
  [487, 497],
  [487, 499],
  [487, 503],
  [487, 505],
  [487, 507],
  [487, 509],
  [487, 511],
  [487, 513],
  [487, 515],
  [487, 517],
  [487, 519],
  [487, 521],
  [487, 523],
  [487, 525],
  [487, 527],
  [489, 491],
  [489, 495],
  [489, 499]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [489, 513],
  [489, 519],
  [489, 523],
  [489, 525],
  [491, 493],
  [491, 497],
  [491, 499],
  [491, 503],
  [491, 505],
  [491, 507],
  [491, 509],
  [491, 511],
  [491, 513],
  [491, 515],
  [491, 517],
  [491, 519],
  [491, 521],
  [491, 525],
  [491, 527],
  [493, 495]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [493, 499],
  [493, 513],
  [493, 523],
  [493, 525],
  [495, 497],
  [495, 503],
  [495, 505],
  [495, 507],
  [495, 509],
  [495, 511],
  [495, 513],
  [495, 515],
  [495, 517],
  [495, 521],
  [497, 499],
  [497, 513],
  [497, 519],
  [497, 523],
  [497, 525],
  [499, 503]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [499, 505],
  [499, 507],
  [499, 509],
  [499, 511],
  [499, 513],
  [499, 515],
  [499, 517],
  [499, 521],
  [503, 505],
  [503, 509],
  [503, 513],
  [503, 517],
  [503, 519],
  [503, 523],
  [503, 525],
  [503, 527],
  [505, 507],
  [505, 513],
  [505, 517],
  [505, 521]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [505, 523],
  [505, 525],
  [507, 509],
  [507, 513],
  [507, 519],
  [507, 523],
  [507, 525],
  [509, 513],
  [509, 517],
  [509, 521],
  [509, 523],
  [509, 525],
  [511, 513],
  [511, 519],
  [511, 523],
  [511, 525],
  [513, 515],
  [513, 517],
  [513, 521],
  [513, 523]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [513, 525],
  [513, 527],
  [515, 523],
  [515, 525],
  [517, 519],
  [517, 523],
  [517, 525],
  [519, 521],
  [521, 523],
  [521, 525],
  [673, 681],
  [673, 683],
  [673, 685],
  [673, 689],
  [673, 693],
  [673, 697],
  [673, 699],
  [673, 703],
  [673, 705],
  [673, 707]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [673, 709],
  [673, 713],
  [673, 719],
  [681, 683],
  [681, 685],
  [681, 687],
  [681, 689],
  [681, 691],
  [681, 693],
  [681, 695],
  [681, 697],
  [681, 699],
  [681, 711],
  [681, 715],
  [681, 717],
  [681, 719],
  [683, 685],
  [683, 687],
  [683, 689],
  [683, 691]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [683, 693],
  [683, 695],
  [683, 697],
  [683, 699],
  [683, 703],
  [683, 707],
  [683, 709],
  [683, 711],
  [683, 713],
  [683, 715],
  [683, 719],
  [685, 687],
  [685, 691],
  [685, 693],
  [685, 695],
  [685, 699],
  [685, 703],
  [685, 705],
  [685, 707],
  [685, 711]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [685, 713],
  [685, 715],
  [685, 719],
  [687, 689],
  [687, 693],
  [687, 697],
  [687, 699],
  [687, 703],
  [687, 705],
  [687, 707],
  [687, 709],
  [687, 713],
  [689, 691],
  [689, 693],
  [689, 695],
  [689, 699],
  [689, 705],
  [689, 707],
  [689, 711],
  [689, 715]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [689, 719],
  [691, 693],
  [691, 697],
  [691, 699],
  [691, 703],
  [691, 705],
  [691, 707],
  [691, 709],
  [691, 713],
  [691, 719],
  [693, 695],
  [693, 697],
  [693, 705],
  [693, 707],
  [693, 709],
  [693, 711],
  [693, 715],
  [693, 717],
  [695, 697],
  [695, 699]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [695, 703],
  [695, 705],
  [695, 707],
  [695, 709],
  [695, 711],
  [695, 713],
  [695, 717],
  [695, 719],
  [697, 699],
  [697, 703],
  [697, 705],
  [697, 707],
  [697, 711],
  [697, 713],
  [697, 715],
  [697, 719],
  [699, 705],
  [699, 707],
  [699, 709],
  [699, 711]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [699, 715],
  [699, 717],
  [699, 719],
  [703, 705],
  [703, 709],
  [703, 711],
  [703, 715],
  [703, 717],
  [703, 719],
  [705, 711],
  [705, 713],
  [705, 715],
  [705, 719],
  [707, 711],
  [707, 715],
  [707, 717],
  [707, 719],
  [709, 711],
  [709, 713],
  [709, 715]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [709, 719],
  [711, 713],
  [711, 719],
  [713, 715],
  [713, 717],
  [713, 719],
  [715, 719],
  [717, 719],
  [769, 781],
  [769, 795],
  [769, 803],
  [769, 805],
  [769, 809],
  [773, 781],
  [773, 783],
  [773, 785],
  [773, 789],
  [773, 795],
  [773, 803],
  [773, 805]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [773, 807],
  [773, 809],
  [773, 811],
  [781, 783],
  [781, 787],
  [781, 793],
  [781, 799],
  [781, 807],
  [781, 811],
  [781, 813],
  [783, 793],
  [783, 795],
  [783, 799],
  [783, 803],
  [783, 805],
  [783, 809],
  [783, 811],
  [785, 793],
  [785, 799],
  [785, 805]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [785, 811],
  [787, 795],
  [787, 803],
  [787, 805],
  [787, 809],
  [789, 793],
  [789, 799],
  [789, 805],
  [789, 811],
  [791, 805],
  [793, 795],
  [793, 803],
  [793, 805],
  [793, 807],
  [793, 809],
  [793, 811],
  [795, 799],
  [795, 805],
  [795, 807],
  [795, 811]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [795, 813],
  [797, 809],
  [799, 803],
  [799, 805],
  [799, 807],
  [799, 809],
  [799, 811],
  [803, 805],
  [803, 807],
  [803, 811],
  [803, 813],
  [805, 809],
  [805, 811],
  [805, 813],
  [807, 809],
  [809, 811],
  [809, 813],
  [809, 815],
  [290, 294, 298, 306, 308, 310, 314, 320, 328, 330, 332],
  [386, 390, 394, 398, 408, 412, 416, 422, 426, 428]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [486, 490, 494, 498, 502, 504, 508, 512, 518, 522, 524],
  [294, 298, 306, 308, 314, 320, 328, 330, 332, 484, 488, 492, 502, 504, 508, 510, 514, 516, 518, 526],
  [98, 104, 108, 112, 116, 120, 124, 128, 130, 134, 142],
  [290, 294, 298, 308, 316, 320, 324, 326, 330],
  [290, 294, 298, 314, 320, 322, 328, 384, 388, 392, 396, 406, 408, 412, 414, 420, 422, 426, 428, 430],
  [144, 148, 154, 158, 162, 168, 170, 174, 180, 184, 186, 188],
  [144, 148, 154, 158, 162, 166, 170, 174, 180, 184, 186, 188],
  [144, 148, 154, 158, 162, 166, 168, 172, 174, 178, 180, 182, 186, 190],
  [386, 390, 394, 398, 406, 410, 416, 420, 424, 426, 428],
  [148, 154, 156, 172, 174, 178, 180, 182, 184, 288, 290, 294, 306, 308, 310, 312, 314, 330, 332, 334],
  [384, 386, 398, 406, 412, 422, 426, 428, 430, 680, 682, 684, 688, 696, 698, 702, 704, 706, 708, 712],
  [672, 682, 686, 690, 696, 704, 710, 714, 716, 718],
  [146, 154, 156, 160, 164, 168, 172, 178, 180, 182, 188, 672, 686, 690, 694, 698, 702, 712, 714, 718],
  [672, 680, 682, 684, 686, 688, 690, 694, 696, 702, 704, 706, 708, 710, 712, 714, 716],
  [122, 144, 146, 148, 154, 156, 158, 160, 162, 164, 166, 168, 172, 178, 180, 182, 184, 186, 188, 190],
  [290, 294, 298, 312, 314, 320, 328, 330, 384, 388, 392, 396, 406, 412, 414, 418, 420, 422, 428, 430],
  [386, 390, 394, 398, 412, 416, 418, 422, 424, 426, 430],
  [144, 148, 154, 158, 162, 168, 174, 178, 182, 186, 188, 190],
  [154, 156, 158, 160, 178, 180, 182, 184, 384, 386, 388, 390, 406, 408, 410, 412, 414, 426, 428, 430],
  [390, 394, 398, 416, 422, 426, 428, 430, 484, 488, 492, 496, 502, 504, 506, 508, 510, 514, 516, 520]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [326, 330, 384, 386, 388, 390, 392, 394, 396, 406, 408, 410, 412, 414, 416, 418, 420, 424, 428, 430],
  [290, 294, 298, 308, 310, 314, 320, 328, 334],
  [144, 148, 156, 162, 166, 168, 170, 174, 178, 180, 184, 188, 190, 290, 294, 298, 308, 316, 326, 330],
  [156, 160, 174, 178, 180, 182, 384, 386, 388, 390, 394, 398, 406, 408, 410, 412, 424, 426, 428, 430],
  [486, 490, 494, 498, 502, 506, 512, 516, 520, 522, 524],
  [672, 680, 682, 686, 690, 694, 702, 704, 706, 710, 712, 714, 718],
  [398, 422, 426, 428, 430, 484, 486, 488, 490, 492, 496, 502, 504, 506, 508, 510, 512, 514, 516, 520],
  [490, 494, 498, 502, 508, 512, 518, 522, 524, 680, 684, 688, 692, 696, 698, 702, 706, 708, 712, 718],
  [148, 156, 160, 164, 172, 174, 180, 182, 486, 490, 494, 498, 502, 504, 506, 514, 520, 522, 524, 526],
  [394, 398, 422, 426, 428, 484, 486, 488, 492, 496, 502, 504, 506, 508, 510, 512, 514, 516, 520, 526],
  [298, 326, 330, 384, 386, 388, 390, 392, 396, 406, 408, 410, 412, 414, 416, 418, 420, 424, 428, 430],
  [146, 156, 160, 164, 166, 170, 172, 174, 178, 180, 184, 188, 672, 682, 686, 690, 696, 710, 714, 718],
  [484, 486, 498, 502, 504, 506, 508, 510, 512, 524, 526, 780, 782, 784, 788, 802, 804, 806, 808, 810],
  [288, 290, 294, 306, 308, 310, 316, 320, 326, 330, 332, 334, 772, 780, 792, 794, 798, 802, 804, 808],
  [768, 772, 782, 786, 790, 792, 794, 798, 802, 808, 810, 812],
  [768, 772, 782, 786, 792, 798, 804, 806, 808, 810, 812],
  [486, 490, 494, 498, 504, 508, 512, 518, 522, 524, 526],
  [768, 772, 782, 786, 792, 796, 798, 804, 806, 810, 812, 814],
  [330, 332, 384, 386, 388, 390, 392, 394, 396, 406, 408, 410, 412, 414, 416, 418, 420, 424, 428, 430],
  [331, 384, 388, 392, 396, 406, 408, 412, 414, 420, 422, 426, 428, 430]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [422, 424, 428, 430, 426, 484, 486, 488, 490, 492, 496, 502, 504, 506, 508, 510, 512, 514, 516, 520],
  [424, 426, 428, 430, 484, 486, 488, 490, 492, 496, 502, 504, 506, 508, 510, 512, 514, 516, 520],
  [426, 428, 430, 484, 488, 492, 496, 502, 504, 506, 508, 510, 514, 516, 520, 486, 490, 512],
  [330, 384, 386, 388, 390, 392, 394, 396, 406, 408, 410, 412, 414, 416, 418, 420, 424, 428, 430],
  [331],
  [427, 386, 390, 394, 406, 410, 416, 420, 424, 428, 430],
  [386, 410, 394, 406, 390, 416, 420, 424, 428, 430],
  [497, 490, 486, 502, 504, 508, 512],
  [499, 490, 430, 426, 484, 488, 502, 504, 506, 508, 510, 516, 486, 428, 512],
  [521, 490, 486, 502, 504, 508, 512, 498],
  [525, 490, 430, 426, 484, 488, 502, 504, 506, 508, 510, 516, 486, 428, 512],
  [493, 490, 486, 502, 506, 512, 516, 498, 520, 524],
  [490, 488, 502, 506, 512, 516, 428, 430, 426, 484, 486, 504, 508, 510],
  [488, 506, 416, 426, 394, 428, 430, 398, 422, 484, 502, 504, 390, 508, 510, 516, 512, 486],
  [506, 486, 502, 512, 516, 416, 426, 394, 428, 430, 398, 422, 484, 504, 390, 508, 510],
  [486, 512, 504, 508, 502, 516, 416, 426, 394, 428, 430, 398, 422, 484, 390, 510],
  [487, 510, 416, 426, 394, 428, 430, 398, 422, 484, 502, 504, 508, 390, 516],
  [510, 516, 416, 426, 394, 428, 430, 398, 422, 484, 502, 504, 508, 390],
  [516, 484, 416, 426, 394, 428, 430, 398, 422, 502, 504, 508, 390],
  [517]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [489, 490, 512, 502, 504, 508, 486],
  [522, 494, 512, 502, 504, 508, 490, 498, 524, 486],
  [429],
  [511, 490, 502, 504, 508, 512, 486],
  [523, 426, 486, 512, 430, 490, 504, 508, 502],
  [485, 522, 502, 504, 508, 490, 512, 486],
  [426, 430, 502, 504, 508, 490, 486, 512],
  [430, 490, 504, 508, 502, 486, 512],
  [431],
  [423],
  [421],
  [485],
  [399],
  [427],
  [407],
  [425],
  [505],
  [502, 416, 394, 390],
  [503],
  [490, 512, 486]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [512, 486, 394],
  [157, 162, 144, 148, 168, 170, 174, 180, 184, 186],
  [179],
  [490, 486, 156, 148, 172, 180, 182, 160, 164, 174],
  [289, 384, 386, 388, 390, 392, 396, 408, 410, 412, 414, 416, 418],
  [307, 384, 386, 388, 390, 392, 396, 408, 410, 412, 414, 416, 418],
  [327, 288, 156, 148, 180, 154, 184, 172, 182, 174, 306],
  [395, 182, 156, 148, 180, 154, 184, 172, 174],
  [391, 328, 314, 294, 312, 290, 298, 320],
  [309, 394],
  [390, 182, 156, 180, 174, 394, 160],
  [289],
  [320, 334, 294, 298, 326, 290, 314, 310, 308],
  [155, 184, 148, 156, 316, 174, 180, 326, 308, 294, 290, 298],
  [184, 334, 148, 156, 174, 180, 308, 294, 290, 298, 326, 182, 306, 312, 314, 310],
  [185],
  [335],
  [311, 320, 294, 298, 308, 326, 290],
  [320, 326, 294, 298, 308, 290],
  [181]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [157],
  [326, 308, 148, 174, 294, 290, 298],
  [308, 298, 290, 294, 148, 174],
  [298, 294, 290, 148, 174],
  [183],
  [811, 808, 294, 320, 326, 316, 310, 306, 308, 332, 780, 802, 804, 290],
  [808, 780, 802, 486, 508, 510, 512, 506, 498, 524, 526, 784, 788, 804, 782, 294, 320, 326, 316, 310, 306, 308, 332, 290],
  [809],
  [813, 798, 294, 320, 326, 310, 308, 772, 792, 290, 804],
  [795],
  [787, 326, 290, 320, 294, 310, 308, 772, 792, 798, 804],
  [781, 786, 792, 798, 804, 812, 772, 810],
  [326, 310, 792, 798, 804, 812, 772, 294, 290, 320, 810, 308],
  [310, 320, 290, 294, 308, 792, 798, 804, 812, 772, 810],
  [320, 308, 294, 290, 792, 798, 804, 812, 772, 810],
  [390, 158, 160, 154, 174],
  [673, 412, 384, 386],
  [705, 172, 164, 168, 154, 188, 146, 160],
  [715, 412, 384, 386],
  [683, 172, 164, 168, 154, 188, 146, 160]
]

def rowsAtPart39 : Array (List ℕ) := #[
  [691, 412, 384, 386],
  [685, 172, 164, 168, 154, 188, 146, 160],
  [695, 412, 384, 386],
  [709, 172, 164, 168, 154, 188, 146, 160],
  [687, 412, 384, 386],
  [712, 698, 690, 694, 686, 702, 714, 172, 164, 168, 154, 188, 146, 160, 672],
  [713],
  [147],
  [165],
  [695, 718, 682, 696, 690, 686, 714, 672, 704],
  [710, 718, 682, 690, 672, 686, 702, 714, 704, 696],
  [173],
  [160, 702, 672, 686, 690, 714, 154, 188, 168, 694],
  [161],
  [703],
  [672, 714, 686, 690, 154, 188, 168],
  [391, 706, 704, 682, 684, 708, 698, 680, 688, 696],
  [174, 390, 154],
  [123],
  [175]
]

def rowsAtPart40 : Array (List ℕ) := #[
  [188, 158, 154],
  [158, 154],
  [154],
  [711, 391],
  [696, 704, 682, 391, 690, 672, 686, 714],
  [704, 682, 690, 686, 672, 714, 391],
  [682, 391, 672, 686, 714, 690],
  [294, 290, 308, 792, 798, 804, 812, 772, 810],
  [487, 298, 294, 320, 308, 314, 332, 306, 328],
  [291],
  [798, 792, 294, 772, 804, 810],
  [799, 486, 294],
  [785, 294],
  [683, 498, 508, 512, 522, 518, 524, 494, 490],
  [693],
  [711, 490],
  [689],
  [673, 490],
  [685],
  [715, 490]
]

def rowsAtPart41 : Array (List ℕ) := #[
  [691, 490],
  [789, 294],
  [773, 294, 512, 510, 508, 506, 498, 524, 526, 486],
  [782, 780, 486, 512, 510, 508, 506, 498, 524, 526, 804, 294],
  [783, 294],
  [804, 294, 512, 510, 508, 506, 498, 524, 526, 486],
  [294, 512, 510, 508, 506, 498, 524, 526, 486],
  [491],
  [391],
  [696],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 420 then (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 140 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []) else (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])))) else (if i < 300 then (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []))) else (if i < 360 then (if i < 320 then rowsAtPart15[i-300]?.getD [] else (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD [])) else (if i < 380 then rowsAtPart18[i-360]?.getD [] else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD []))))) else (if i < 620 then (if i < 520 then (if i < 460 then (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD []) else (if i < 480 then rowsAtPart23[i-460]?.getD [] else (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD []))) else (if i < 560 then (if i < 540 then rowsAtPart26[i-520]?.getD [] else rowsAtPart27[i-540]?.getD []) else (if i < 580 then rowsAtPart28[i-560]?.getD [] else (if i < 600 then rowsAtPart29[i-580]?.getD [] else rowsAtPart30[i-600]?.getD [])))) else (if i < 720 then (if i < 660 then (if i < 640 then rowsAtPart31[i-620]?.getD [] else rowsAtPart32[i-640]?.getD []) else (if i < 680 then rowsAtPart33[i-660]?.getD [] else (if i < 700 then rowsAtPart34[i-680]?.getD [] else rowsAtPart35[i-700]?.getD []))) else (if i < 780 then (if i < 740 then rowsAtPart36[i-720]?.getD [] else (if i < 760 then rowsAtPart37[i-740]?.getD [] else rowsAtPart38[i-760]?.getD [])) else (if i < 800 then rowsAtPart39[i-780]?.getD [] else (if i < 820 then rowsAtPart40[i-800]?.getD [] else rowsAtPart41[i-820]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 2, 1, 13),
  (1, 2, 4, 13),
  (1, 2, 6, 13),
  (1, 2, 8, 13),
  (1, 2, 10, 13),
  (1, 2, 12, 13),
  (1, 2, 13, 14),
  (1, 2, 13, 16),
  (1, 2, 13, 17),
  (1, 2, 13, 19),
  (1, 2, 13, 23),
  (1, 3, 0, 1),
  (1, 3, 0, 5),
  (1, 3, 0, 6),
  (1, 3, 0, 8),
  (1, 3, 0, 10),
  (1, 3, 0, 12),
  (1, 3, 0, 14),
  (1, 3, 0, 15),
  (1, 3, 0, 17)
]

def keysAtPart1 : Array (Key) := #[
  (1, 3, 0, 18),
  (1, 3, 0, 19),
  (1, 3, 0, 20),
  (1, 3, 0, 22),
  (1, 3, 1, 2),
  (1, 3, 1, 5),
  (1, 3, 1, 7),
  (1, 3, 1, 9),
  (1, 3, 1, 12),
  (1, 3, 1, 13),
  (1, 3, 1, 15),
  (1, 3, 1, 21),
  (1, 3, 1, 22),
  (1, 3, 2, 5),
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 2, 10),
  (1, 3, 2, 12),
  (1, 3, 2, 14)
]

def keysAtPart2 : Array (Key) := #[
  (1, 3, 2, 15),
  (1, 3, 2, 17),
  (1, 3, 2, 18),
  (1, 3, 2, 19),
  (1, 3, 2, 20),
  (1, 3, 2, 22),
  (1, 3, 5, 6),
  (1, 3, 5, 8),
  (1, 3, 5, 9),
  (1, 3, 5, 10),
  (1, 3, 5, 11),
  (1, 3, 5, 12),
  (1, 3, 5, 13),
  (1, 3, 5, 14),
  (1, 3, 5, 15),
  (1, 3, 5, 17),
  (1, 3, 5, 18),
  (1, 3, 5, 19),
  (1, 3, 5, 20),
  (1, 3, 5, 22)
]

def keysAtPart3 : Array (Key) := #[
  (1, 3, 5, 23),
  (1, 3, 6, 7),
  (1, 3, 6, 9),
  (1, 3, 6, 12),
  (1, 3, 6, 13),
  (1, 3, 6, 15),
  (1, 3, 6, 21),
  (1, 3, 6, 22),
  (1, 3, 7, 8),
  (1, 3, 7, 10),
  (1, 3, 7, 12),
  (1, 3, 7, 14),
  (1, 3, 7, 15),
  (1, 3, 7, 17),
  (1, 3, 7, 18),
  (1, 3, 7, 19),
  (1, 3, 7, 20),
  (1, 3, 7, 22),
  (1, 3, 8, 9),
  (1, 3, 8, 12)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 8, 13),
  (1, 3, 8, 15),
  (1, 3, 8, 21),
  (1, 3, 8, 22),
  (1, 3, 9, 10),
  (1, 3, 9, 12),
  (1, 3, 9, 14),
  (1, 3, 9, 15),
  (1, 3, 9, 17),
  (1, 3, 9, 18),
  (1, 3, 9, 19),
  (1, 3, 9, 20),
  (1, 3, 9, 22),
  (1, 3, 10, 12),
  (1, 3, 10, 13),
  (1, 3, 10, 15),
  (1, 3, 10, 21),
  (1, 3, 10, 22),
  (1, 3, 11, 12),
  (1, 3, 11, 15)
]

def keysAtPart5 : Array (Key) := #[
  (1, 3, 11, 20),
  (1, 3, 11, 22),
  (1, 3, 12, 13),
  (1, 3, 12, 14),
  (1, 3, 12, 15),
  (1, 3, 12, 17),
  (1, 3, 12, 18),
  (1, 3, 12, 19),
  (1, 3, 12, 20),
  (1, 3, 12, 21),
  (1, 3, 12, 22),
  (1, 3, 13, 14),
  (1, 3, 13, 17),
  (1, 3, 13, 19),
  (1, 3, 14, 15),
  (1, 3, 14, 20),
  (1, 3, 14, 21),
  (1, 3, 14, 22),
  (1, 3, 15, 17),
  (1, 3, 15, 18)
]

def keysAtPart6 : Array (Key) := #[
  (1, 3, 15, 19),
  (1, 3, 15, 20),
  (1, 3, 15, 21),
  (1, 3, 15, 22),
  (1, 3, 15, 23),
  (1, 3, 17, 18),
  (1, 3, 17, 20),
  (1, 3, 17, 21),
  (1, 3, 17, 22),
  (1, 3, 18, 19),
  (1, 3, 18, 20),
  (1, 3, 18, 21),
  (1, 3, 18, 22),
  (1, 3, 18, 23),
  (1, 3, 19, 20),
  (1, 3, 19, 21),
  (1, 3, 19, 22),
  (1, 3, 20, 21),
  (1, 3, 20, 23),
  (1, 3, 21, 22)
]

def keysAtPart7 : Array (Key) := #[
  (1, 3, 22, 23),
  (1, 6, 0, 1),
  (1, 6, 0, 3),
  (1, 6, 0, 5),
  (1, 6, 0, 10),
  (1, 6, 0, 14),
  (1, 6, 0, 16),
  (1, 6, 0, 18),
  (1, 6, 0, 19),
  (1, 6, 1, 3),
  (1, 6, 1, 5),
  (1, 6, 1, 9),
  (1, 6, 1, 10),
  (1, 6, 1, 13),
  (1, 6, 1, 16),
  (1, 6, 1, 19),
  (1, 6, 1, 20),
  (1, 6, 1, 21),
  (1, 6, 1, 22),
  (1, 6, 1, 23)
]

def keysAtPart8 : Array (Key) := #[
  (1, 6, 3, 5),
  (1, 6, 3, 10),
  (1, 6, 3, 19),
  (1, 6, 3, 21),
  (1, 6, 3, 23),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 5, 14),
  (1, 6, 5, 16),
  (1, 6, 5, 19),
  (1, 6, 5, 21),
  (1, 6, 5, 22),
  (1, 6, 5, 23),
  (1, 6, 9, 16),
  (1, 6, 9, 19),
  (1, 6, 10, 12),
  (1, 6, 10, 13)
]

def keysAtPart9 : Array (Key) := #[
  (1, 6, 10, 16),
  (1, 6, 10, 17),
  (1, 6, 10, 19),
  (1, 6, 10, 20),
  (1, 6, 10, 21),
  (1, 6, 10, 23),
  (1, 6, 11, 14),
  (1, 6, 11, 16),
  (1, 6, 11, 18),
  (1, 6, 11, 19),
  (1, 6, 11, 21),
  (1, 6, 12, 16),
  (1, 6, 13, 14),
  (1, 6, 13, 16),
  (1, 6, 13, 18),
  (1, 6, 13, 19),
  (1, 6, 13, 21),
  (1, 6, 14, 16),
  (1, 6, 14, 20),
  (1, 6, 14, 23)
]

def keysAtPart10 : Array (Key) := #[
  (1, 6, 16, 19),
  (1, 6, 16, 21),
  (1, 6, 16, 22),
  (1, 6, 16, 23),
  (1, 6, 17, 21),
  (1, 6, 18, 20),
  (1, 6, 18, 23),
  (1, 6, 19, 20),
  (1, 6, 19, 22),
  (1, 6, 19, 23),
  (1, 6, 20, 21),
  (1, 6, 21, 23),
  (1, 8, 0, 3),
  (1, 8, 0, 5),
  (1, 8, 0, 7),
  (1, 8, 0, 16),
  (1, 8, 0, 19),
  (1, 8, 0, 21),
  (1, 8, 1, 3),
  (1, 8, 1, 5)
]

def keysAtPart11 : Array (Key) := #[
  (1, 8, 1, 7),
  (1, 8, 1, 11),
  (1, 8, 1, 16),
  (1, 8, 1, 18),
  (1, 8, 1, 19),
  (1, 8, 1, 20),
  (1, 8, 1, 21),
  (1, 8, 1, 22),
  (1, 8, 1, 23),
  (1, 8, 2, 3),
  (1, 8, 2, 5),
  (1, 8, 2, 7),
  (1, 8, 2, 16),
  (1, 8, 2, 19),
  (1, 8, 2, 21),
  (1, 8, 3, 4),
  (1, 8, 3, 5),
  (1, 8, 3, 6),
  (1, 8, 3, 7),
  (1, 8, 3, 11)
]

def keysAtPart12 : Array (Key) := #[
  (1, 8, 3, 14),
  (1, 8, 3, 15),
  (1, 8, 3, 17),
  (1, 8, 3, 18),
  (1, 8, 3, 19),
  (1, 8, 3, 20),
  (1, 8, 3, 21),
  (1, 8, 3, 22),
  (1, 8, 3, 23),
  (1, 8, 4, 5),
  (1, 8, 4, 7),
  (1, 8, 4, 16),
  (1, 8, 4, 19),
  (1, 8, 4, 21),
  (1, 8, 5, 6),
  (1, 8, 5, 7),
  (1, 8, 5, 11),
  (1, 8, 5, 12),
  (1, 8, 5, 13),
  (1, 8, 5, 14)
]

def keysAtPart13 : Array (Key) := #[
  (1, 8, 5, 15),
  (1, 8, 5, 16),
  (1, 8, 5, 17),
  (1, 8, 5, 18),
  (1, 8, 5, 19),
  (1, 8, 5, 20),
  (1, 8, 5, 21),
  (1, 8, 5, 22),
  (1, 8, 5, 23),
  (1, 8, 6, 7),
  (1, 8, 6, 16),
  (1, 8, 6, 19),
  (1, 8, 6, 21),
  (1, 8, 7, 11),
  (1, 8, 7, 12),
  (1, 8, 7, 13),
  (1, 8, 7, 14),
  (1, 8, 7, 15),
  (1, 8, 7, 16),
  (1, 8, 7, 17)
]

def keysAtPart14 : Array (Key) := #[
  (1, 8, 7, 18),
  (1, 8, 7, 19),
  (1, 8, 7, 20),
  (1, 8, 7, 22),
  (1, 8, 7, 23),
  (1, 8, 11, 12),
  (1, 8, 11, 14),
  (1, 8, 11, 16),
  (1, 8, 11, 19),
  (1, 8, 11, 21),
  (1, 8, 12, 16),
  (1, 8, 12, 18),
  (1, 8, 12, 19),
  (1, 8, 12, 20),
  (1, 8, 12, 21),
  (1, 8, 12, 23),
  (1, 8, 13, 16),
  (1, 8, 13, 19),
  (1, 8, 13, 21),
  (1, 8, 14, 16)
]

def keysAtPart15 : Array (Key) := #[
  (1, 8, 14, 18),
  (1, 8, 14, 19),
  (1, 8, 14, 20),
  (1, 8, 14, 21),
  (1, 8, 14, 22),
  (1, 8, 14, 23),
  (1, 8, 15, 16),
  (1, 8, 15, 19),
  (1, 8, 15, 21),
  (1, 8, 16, 18),
  (1, 8, 16, 19),
  (1, 8, 16, 20),
  (1, 8, 16, 21),
  (1, 8, 16, 22),
  (1, 8, 16, 23),
  (1, 8, 17, 19),
  (1, 8, 17, 21),
  (1, 8, 17, 22),
  (1, 8, 18, 19),
  (1, 8, 18, 21)
]

def keysAtPart16 : Array (Key) := #[
  (1, 8, 19, 20),
  (1, 8, 19, 22),
  (1, 8, 19, 23),
  (1, 8, 20, 21),
  (1, 8, 20, 22),
  (1, 8, 21, 22),
  (1, 8, 21, 23),
  (1, 8, 22, 23),
  (1, 10, 2, 3),
  (1, 10, 2, 5),
  (1, 10, 2, 7),
  (1, 10, 2, 9),
  (1, 10, 2, 11),
  (1, 10, 2, 12),
  (1, 10, 2, 14),
  (1, 10, 2, 16),
  (1, 10, 2, 21),
  (1, 10, 2, 22),
  (1, 10, 3, 4),
  (1, 10, 3, 5)
]

def keysAtPart17 : Array (Key) := #[
  (1, 10, 3, 6),
  (1, 10, 3, 7),
  (1, 10, 3, 8),
  (1, 10, 3, 9),
  (1, 10, 3, 11),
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
  (1, 10, 4, 5),
  (1, 10, 4, 7),
  (1, 10, 4, 9)
]

def keysAtPart18 : Array (Key) := #[
  (1, 10, 4, 16),
  (1, 10, 4, 19),
  (1, 10, 4, 21),
  (1, 10, 4, 22),
  (1, 10, 5, 6),
  (1, 10, 5, 8),
  (1, 10, 5, 9),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 5, 14),
  (1, 10, 5, 15),
  (1, 10, 5, 16),
  (1, 10, 5, 17),
  (1, 10, 5, 18),
  (1, 10, 5, 19),
  (1, 10, 5, 20),
  (1, 10, 5, 22),
  (1, 10, 5, 23),
  (1, 10, 6, 7)
]

def keysAtPart19 : Array (Key) := #[
  (1, 10, 6, 9),
  (1, 10, 6, 16),
  (1, 10, 6, 21),
  (1, 10, 6, 22),
  (1, 10, 7, 8),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 7, 14),
  (1, 10, 7, 15),
  (1, 10, 7, 16),
  (1, 10, 7, 17),
  (1, 10, 7, 18),
  (1, 10, 7, 20),
  (1, 10, 8, 9),
  (1, 10, 8, 16),
  (1, 10, 8, 19),
  (1, 10, 8, 21),
  (1, 10, 8, 22),
  (1, 10, 9, 11)
]

def keysAtPart20 : Array (Key) := #[
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 9, 14),
  (1, 10, 9, 15),
  (1, 10, 9, 16),
  (1, 10, 9, 17),
  (1, 10, 9, 18),
  (1, 10, 9, 20),
  (1, 10, 11, 12),
  (1, 10, 11, 14),
  (1, 10, 11, 16),
  (1, 10, 11, 18),
  (1, 10, 11, 19),
  (1, 10, 11, 21),
  (1, 10, 11, 22),
  (1, 10, 11, 23),
  (1, 10, 12, 13),
  (1, 10, 12, 16),
  (1, 10, 12, 18),
  (1, 10, 12, 20)
]

def keysAtPart21 : Array (Key) := #[
  (1, 10, 12, 21),
  (1, 10, 12, 22),
  (1, 10, 13, 14),
  (1, 10, 13, 16),
  (1, 10, 13, 19),
  (1, 10, 13, 21),
  (1, 10, 13, 22),
  (1, 10, 14, 16),
  (1, 10, 14, 18),
  (1, 10, 14, 20),
  (1, 10, 14, 21),
  (1, 10, 14, 22),
  (1, 10, 15, 16),
  (1, 10, 15, 19),
  (1, 10, 15, 21),
  (1, 10, 15, 22),
  (1, 10, 16, 17),
  (1, 10, 16, 18),
  (1, 10, 16, 20),
  (1, 10, 16, 21)
]

def keysAtPart22 : Array (Key) := #[
  (1, 10, 16, 22),
  (1, 10, 16, 23),
  (1, 10, 17, 21),
  (1, 10, 17, 22),
  (1, 10, 18, 19),
  (1, 10, 18, 21),
  (1, 10, 18, 22),
  (1, 10, 19, 20),
  (1, 10, 20, 21),
  (1, 10, 20, 22),
  (1, 14, 0, 4),
  (1, 14, 0, 5),
  (1, 14, 0, 6),
  (1, 14, 0, 8),
  (1, 14, 0, 10),
  (1, 14, 0, 12),
  (1, 14, 0, 13),
  (1, 14, 0, 15),
  (1, 14, 0, 16),
  (1, 14, 0, 17)
]

def keysAtPart23 : Array (Key) := #[
  (1, 14, 0, 18),
  (1, 14, 0, 20),
  (1, 14, 0, 23),
  (1, 14, 4, 5),
  (1, 14, 4, 6),
  (1, 14, 4, 7),
  (1, 14, 4, 8),
  (1, 14, 4, 9),
  (1, 14, 4, 10),
  (1, 14, 4, 11),
  (1, 14, 4, 12),
  (1, 14, 4, 13),
  (1, 14, 4, 19),
  (1, 14, 4, 21),
  (1, 14, 4, 22),
  (1, 14, 4, 23),
  (1, 14, 5, 6),
  (1, 14, 5, 7),
  (1, 14, 5, 8),
  (1, 14, 5, 9)
]

def keysAtPart24 : Array (Key) := #[
  (1, 14, 5, 10),
  (1, 14, 5, 11),
  (1, 14, 5, 12),
  (1, 14, 5, 13),
  (1, 14, 5, 15),
  (1, 14, 5, 17),
  (1, 14, 5, 18),
  (1, 14, 5, 19),
  (1, 14, 5, 20),
  (1, 14, 5, 21),
  (1, 14, 5, 23),
  (1, 14, 6, 7),
  (1, 14, 6, 9),
  (1, 14, 6, 10),
  (1, 14, 6, 11),
  (1, 14, 6, 13),
  (1, 14, 6, 15),
  (1, 14, 6, 16),
  (1, 14, 6, 17),
  (1, 14, 6, 19)
]

def keysAtPart25 : Array (Key) := #[
  (1, 14, 6, 20),
  (1, 14, 6, 21),
  (1, 14, 6, 23),
  (1, 14, 7, 8),
  (1, 14, 7, 10),
  (1, 14, 7, 12),
  (1, 14, 7, 13),
  (1, 14, 7, 15),
  (1, 14, 7, 16),
  (1, 14, 7, 17),
  (1, 14, 7, 18),
  (1, 14, 7, 20),
  (1, 14, 8, 9),
  (1, 14, 8, 10),
  (1, 14, 8, 11),
  (1, 14, 8, 13),
  (1, 14, 8, 16),
  (1, 14, 8, 17),
  (1, 14, 8, 19),
  (1, 14, 8, 21)
]

def keysAtPart26 : Array (Key) := #[
  (1, 14, 8, 23),
  (1, 14, 9, 10),
  (1, 14, 9, 12),
  (1, 14, 9, 13),
  (1, 14, 9, 15),
  (1, 14, 9, 16),
  (1, 14, 9, 17),
  (1, 14, 9, 18),
  (1, 14, 9, 20),
  (1, 14, 9, 23),
  (1, 14, 10, 11),
  (1, 14, 10, 12),
  (1, 14, 10, 16),
  (1, 14, 10, 17),
  (1, 14, 10, 18),
  (1, 14, 10, 19),
  (1, 14, 10, 21),
  (1, 14, 10, 22),
  (1, 14, 11, 12),
  (1, 14, 11, 13)
]

def keysAtPart27 : Array (Key) := #[
  (1, 14, 11, 15),
  (1, 14, 11, 16),
  (1, 14, 11, 17),
  (1, 14, 11, 18),
  (1, 14, 11, 19),
  (1, 14, 11, 20),
  (1, 14, 11, 22),
  (1, 14, 11, 23),
  (1, 14, 12, 13),
  (1, 14, 12, 15),
  (1, 14, 12, 16),
  (1, 14, 12, 17),
  (1, 14, 12, 19),
  (1, 14, 12, 20),
  (1, 14, 12, 21),
  (1, 14, 12, 23),
  (1, 14, 13, 16),
  (1, 14, 13, 17),
  (1, 14, 13, 18),
  (1, 14, 13, 19)
]

def keysAtPart28 : Array (Key) := #[
  (1, 14, 13, 21),
  (1, 14, 13, 22),
  (1, 14, 13, 23),
  (1, 14, 15, 16),
  (1, 14, 15, 18),
  (1, 14, 15, 19),
  (1, 14, 15, 21),
  (1, 14, 15, 22),
  (1, 14, 15, 23),
  (1, 14, 16, 19),
  (1, 14, 16, 20),
  (1, 14, 16, 21),
  (1, 14, 16, 23),
  (1, 14, 17, 19),
  (1, 14, 17, 21),
  (1, 14, 17, 22),
  (1, 14, 17, 23),
  (1, 14, 18, 19),
  (1, 14, 18, 20),
  (1, 14, 18, 21)
]

def keysAtPart29 : Array (Key) := #[
  (1, 14, 18, 23),
  (1, 14, 19, 20),
  (1, 14, 19, 23),
  (1, 14, 20, 21),
  (1, 14, 20, 22),
  (1, 14, 20, 23),
  (1, 14, 21, 23),
  (1, 14, 22, 23),
  (1, 16, 0, 6),
  (1, 16, 0, 13),
  (1, 16, 0, 17),
  (1, 16, 0, 18),
  (1, 16, 0, 20),
  (1, 16, 2, 6),
  (1, 16, 2, 7),
  (1, 16, 2, 8),
  (1, 16, 2, 10),
  (1, 16, 2, 13),
  (1, 16, 2, 17),
  (1, 16, 2, 18)
]

def keysAtPart30 : Array (Key) := #[
  (1, 16, 2, 19),
  (1, 16, 2, 20),
  (1, 16, 2, 21),
  (1, 16, 6, 7),
  (1, 16, 6, 9),
  (1, 16, 6, 12),
  (1, 16, 6, 15),
  (1, 16, 6, 19),
  (1, 16, 6, 21),
  (1, 16, 6, 22),
  (1, 16, 7, 12),
  (1, 16, 7, 13),
  (1, 16, 7, 15),
  (1, 16, 7, 17),
  (1, 16, 7, 18),
  (1, 16, 7, 20),
  (1, 16, 7, 21),
  (1, 16, 8, 12),
  (1, 16, 8, 15),
  (1, 16, 8, 18)
]

def keysAtPart31 : Array (Key) := #[
  (1, 16, 8, 21),
  (1, 16, 9, 13),
  (1, 16, 9, 17),
  (1, 16, 9, 18),
  (1, 16, 9, 20),
  (1, 16, 10, 12),
  (1, 16, 10, 15),
  (1, 16, 10, 18),
  (1, 16, 10, 21),
  (1, 16, 11, 18),
  (1, 16, 12, 13),
  (1, 16, 12, 17),
  (1, 16, 12, 18),
  (1, 16, 12, 19),
  (1, 16, 12, 20),
  (1, 16, 12, 21),
  (1, 16, 13, 15),
  (1, 16, 13, 18),
  (1, 16, 13, 19),
  (1, 16, 13, 21)
]

def keysAtPart32 : Array (Key) := #[
  (1, 16, 13, 22),
  (1, 16, 14, 20),
  (1, 16, 15, 17),
  (1, 16, 15, 18),
  (1, 16, 15, 19),
  (1, 16, 15, 20),
  (1, 16, 15, 21),
  (1, 16, 17, 18),
  (1, 16, 17, 19),
  (1, 16, 17, 21),
  (1, 16, 17, 22),
  (1, 16, 18, 20),
  (1, 16, 18, 21),
  (1, 16, 18, 22),
  (1, 16, 19, 20),
  (1, 16, 20, 21),
  (1, 16, 20, 22),
  (1, 16, 20, 23),
  (2, 7417770, 0, 0),
  (2, 9873749, 0, 0)
]

def keysAtPart33 : Array (Key) := #[
  (2, 9872724, 0, 0),
  (2, 7415720, 0, 0),
  (2, 7613093, 0, 0),
  (2, 13810261, 0, 0),
  (2, 1253802, 0, 0),
  (2, 7713461, 0, 0),
  (2, 7711413, 0, 0),
  (2, 5252426, 0, 0),
  (2, 7679658, 0, 0),
  (2, 14696331, 0, 0),
  (2, 1552764, 0, 0),
  (2, 1502546, 0, 0),
  (2, 11577997, 0, 0),
  (2, 8414210, 0, 0),
  (2, 40968, 0, 0),
  (2, 3223978, 0, 0),
  (2, 4503893, 0, 0),
  (2, 1338698, 0, 0),
  (2, 14745103, 0, 0),
  (2, 1505623, 0, 0)
]

def keysAtPart34 : Array (Key) := #[
  (2, 14155391, 0, 0),
  (2, 9514410, 0, 0),
  (2, 14137941, 0, 0),
  (2, 15761071, 0, 0),
  (2, 7678635, 0, 0),
  (2, 4486466, 0, 0),
  (2, 1571199, 0, 0),
  (2, 9876828, 0, 0),
  (2, 15874731, 0, 0),
  (2, 9959775, 0, 0),
  (2, 14155359, 0, 0),
  (2, 5762386, 0, 0),
  (2, 12712463, 0, 0),
  (2, 1486964, 0, 0),
  (2, 7518901, 0, 0),
  (2, 8613194, 0, 0),
  (2, 1486164, 0, 0),
  (2, 1256778, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 340 then (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0)))) else (if i < 240 then (if i < 200 then (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0)) else (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0))) else (if i < 280 then (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0)) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0)))))) else (if i < 520 then (if i < 420 then (if i < 380 then (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0)) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0))) else (if i < 460 then (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else keysAtPart22[i-440]?.getD (3,0,0,0)) else (if i < 480 then keysAtPart23[i-460]?.getD (3,0,0,0) else (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else keysAtPart25[i-500]?.getD (3,0,0,0))))) else (if i < 600 then (if i < 560 then (if i < 540 then keysAtPart26[i-520]?.getD (3,0,0,0) else keysAtPart27[i-540]?.getD (3,0,0,0)) else (if i < 580 then keysAtPart28[i-560]?.getD (3,0,0,0) else keysAtPart29[i-580]?.getD (3,0,0,0))) else (if i < 640 then (if i < 620 then keysAtPart30[i-600]?.getD (3,0,0,0) else keysAtPart31[i-620]?.getD (3,0,0,0)) else (if i < 660 then keysAtPart32[i-640]?.getD (3,0,0,0) else (if i < 680 then keysAtPart33[i-660]?.getD (3,0,0,0) else keysAtPart34[i-680]?.getD (3,0,0,0)))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(680, 326), (155, 291), (162, 295), (172, 299), (177, 307), (182, 309), (189, 311), (195, 315), (200, 321), (207, 329), (658, 0)],
  [(157, 291), (163, 295), (173, 299), (196, 315), (201, 321), (204, 323), (210, 329), (664, 0)],
  [(686, 398), (214, 385), (220, 387), (231, 389), (238, 391), (250, 393), (255, 395), (269, 397), (273, 407), (274, 409), (275, 411), (276, 413), (277, 415), (278, 417), (279, 419), (280, 421), (699, 331), (680, 326), (698, 332), (208, 0)],
  [(700, 422), (224, 387), (244, 391), (264, 395), (281, 399), (288, 407), (297, 411), (310, 417), (318, 421), (668, 0)],
  [(701, 424), (282, 399), (320, 423), (686, 0)],
  [(680, 326), (698, 332), (208, 0)],
  [(157, 291), (163, 295), (173, 299), (184, 309), (190, 311), (196, 315), (201, 321), (210, 329), (211, 335), (681, 0)],
  [(704, 331), (217, 385), (234, 389), (253, 393), (272, 397), (294, 409), (303, 413), (308, 415), (316, 419), (703, 0)],
  [(704, 331), (705, 427), (668, 398), (214, 385), (231, 389), (250, 393), (269, 397), (274, 409), (276, 413), (277, 415), (279, 419), (703, 0)],
  [(384, 495), (394, 499), (396, 519), (397, 523), (398, 525), (660, 0)],
  [(380, 493), (394, 497), (405, 515), (407, 521), (702, 0)],
  [(393, 495), (447, 519), (448, 523), (449, 525), (660, 0)],
  [(383, 493), (398, 497), (443, 515), (449, 521), (702, 0)],
  [(379, 495), (382, 523), (684, 0)],
  [(707, 497), (708, 499), (710, 525), (709, 521), (711, 493), (702, 514), (391, 495), (442, 523), (684, 0)],
  [(712, 490), (364, 493), (365, 497), (373, 515), (376, 521), (679, 0)],
  [(713, 488), (357, 491), (358, 495), (359, 499), (361, 519), (362, 523), (363, 525), (660, 0)],
  [(714, 506), (369, 491), (387, 495), (401, 499), (424, 519), (425, 523), (426, 525), (660, 0)],
  [(338, 489), (340, 493), (342, 497), (346, 507), (350, 515), (353, 521), (679, 0)],
  [(716, 487), (715, 512), (360, 489), (381, 493), (395, 497), (423, 507), (436, 515), (438, 521), (679, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(717, 510), (348, 487), (371, 491), (389, 495), (403, 499), (432, 513), (433, 519), (434, 523), (435, 525), (660, 0)],
  [(351, 487), (374, 491), (392, 495), (406, 499), (411, 503), (418, 505), (428, 509), (437, 513), (444, 519), (445, 523), (446, 525), (660, 0)],
  [(358, 495), (359, 499), (361, 519), (362, 523), (363, 525), (660, 0)],
  [(719, 517), (660, 518), (709, 521), (424, 507), (684, 0)],
  [(227, 387), (247, 391), (267, 395), (283, 399), (304, 413), (313, 417), (317, 419), (321, 423), (324, 425), (325, 427), (327, 431), (676, 0)],
  [(389, 495), (403, 499), (433, 519), (434, 523), (435, 525), (660, 0)],
  [(719, 517), (722, 429), (336, 485), (362, 489), (425, 507), (434, 511), (712, 0)],
  [(330, 495), (331, 499), (337, 525), (721, 0)],
  [(719, 517), (722, 429), (720, 489), (723, 511), (724, 523), (725, 485), (712, 506), (387, 495), (401, 499), (426, 525), (721, 0)],
  [(704, 331), (722, 429), (726, 426), (217, 385), (226, 387), (234, 389), (246, 391), (253, 393), (266, 395), (272, 397), (289, 407), (294, 409), (298, 411), (303, 413), (308, 415), (312, 417), (316, 419), (319, 421), (323, 425), (703, 0)],
  [(722, 429), (228, 387), (248, 391), (268, 395), (284, 399), (295, 409), (305, 413), (314, 417), (322, 423), (326, 427), (659, 0)],
  [(704, 331), (722, 429), (728, 431), (216, 385), (224, 387), (233, 389), (244, 391), (252, 393), (264, 395), (271, 397), (288, 407), (292, 409), (297, 411), (301, 413), (307, 415), (310, 417), (315, 419), (318, 421), (320, 425), (703, 0)],
  [(722, 429), (729, 423), (223, 387), (243, 391), (263, 395), (280, 399), (291, 409), (300, 413), (309, 417), (319, 427), (659, 0)],
  [(728, 431), (328, 487), (329, 491), (332, 503), (333, 505), (334, 509), (335, 513), (727, 0)],
  [(722, 429), (728, 431), (730, 421), (220, 387), (238, 391), (255, 395), (273, 407), (275, 411), (278, 417), (282, 425), (706, 0)],
  [(722, 429), (728, 431), (730, 421), (226, 387), (246, 391), (266, 395), (289, 407), (298, 411), (312, 417), (323, 425), (705, 0)],
  [(722, 429), (729, 423), (732, 399), (733, 427), (221, 387), (239, 391), (256, 395), (285, 409), (286, 413), (287, 417), (659, 0)],
  [(722, 429), (729, 423), (732, 399), (733, 427), (225, 387), (245, 391), (265, 395), (293, 409), (302, 413), (311, 417), (659, 0)],
  [(719, 517), (345, 487), (368, 491), (386, 495), (400, 499), (408, 503), (416, 507), (417, 513), (419, 521), (420, 523), (421, 525), (684, 0)],
  [(719, 517), (722, 429), (728, 431), (729, 423), (731, 485), (732, 399), (733, 427), (736, 505), (718, 508), (347, 487), (370, 491), (388, 495), (402, 499), (422, 507), (427, 513), (429, 521), (430, 523), (431, 525), (684, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(736, 505), (344, 487), (367, 491), (385, 495), (399, 499), (409, 509), (410, 513), (412, 519), (413, 523), (414, 525), (415, 527), (696, 0)],
  [(719, 517), (728, 431), (733, 427), (736, 505), (738, 503), (726, 508), (388, 495), (402, 499), (422, 507), (429, 521), (430, 523), (431, 525), (684, 0)],
  [(719, 517), (722, 429), (729, 423), (731, 485), (732, 399), (733, 427), (736, 505), (738, 503), (739, 490), (357, 489), (364, 493), (365, 497), (369, 507), (370, 509), (371, 511), (373, 515), (376, 521), (378, 527), (689, 0)],
  [(46, 155), (61, 159), (67, 189), (665, 0)],
  [(19, 145), (41, 149), (55, 155), (73, 159), (88, 163), (105, 169), (112, 171), (118, 175), (125, 181), (126, 185), (127, 187), (128, 189), (665, 0)],
  [(736, 505), (738, 503), (739, 512), (390, 495), (404, 499), (423, 507), (436, 515), (438, 521), (439, 523), (440, 525), (441, 527), (688, 0)],
  [(704, 331), (722, 429), (728, 431), (730, 421), (734, 407), (735, 425), (143, 299), (148, 327), (690, 0)],
  [(704, 331), (722, 429), (728, 431), (730, 421), (734, 407), (735, 425), (165, 299), (177, 327), (690, 0)],
  [(704, 331), (155, 291), (162, 295), (172, 299), (182, 309), (189, 311), (195, 315), (200, 321), (207, 329), (208, 333), (658, 0)],
  [(704, 331), (722, 429), (728, 431), (730, 421), (734, 407), (735, 425), (742, 179), (213, 385), (219, 387), (230, 389), (236, 391), (249, 393), (254, 397), (257, 409), (258, 411), (259, 413), (260, 415), (261, 417), (262, 419), (744, 289), (745, 307), (746, 327), (690, 298), (150, 291), (160, 295), (166, 309), (167, 311), (168, 313), (169, 315), (174, 333), (175, 335), (669, 0)],
  [(704, 331), (722, 429), (728, 431), (729, 423), (730, 421), (734, 407), (212, 385), (229, 389), (235, 393), (237, 397), (240, 413), (241, 415), (242, 419), (675, 0)],
  [(722, 429), (728, 431), (729, 423), (730, 421), (733, 427), (734, 407), (738, 503), (152, 291), (161, 295), (166, 299), (178, 313), (179, 315), (180, 321), (181, 323), (183, 329), (748, 391), (737, 416), (215, 385), (232, 389), (251, 393), (270, 397), (290, 409), (299, 413), (306, 415), (664, 0)],
  [(722, 429), (728, 431), (732, 399), (733, 427), (734, 407), (735, 425), (738, 503), (742, 179), (737, 416), (215, 385), (222, 387), (232, 389), (290, 409), (296, 411), (299, 413), (683, 0)],
  [(704, 331), (141, 291), (142, 295), (143, 299), (144, 309), (145, 317), (146, 321), (147, 325), (148, 327), (663, 0)],
  [(704, 331), (681, 328), (198, 317), (205, 325), (663, 0)],
  [(704, 331), (742, 179), (12, 145), (48, 163), (50, 167), (51, 169), (52, 171), (59, 189), (60, 191), (682, 0)],
  [(704, 331), (742, 179), (751, 289), (752, 320), (197, 317), (202, 333), (753, 155), (669, 172), (17, 145), (71, 159), (86, 163), (103, 169), (111, 171), (116, 187), (117, 189), (665, 0)],
  [(742, 179), (22, 145), (44, 149), (58, 155), (76, 159), (91, 163), (100, 167), (108, 169), (115, 173), (121, 175), (130, 181), (134, 183), (137, 187), (138, 191), (667, 0)],
  [(704, 331), (159, 291), (164, 295), (175, 299), (185, 309), (199, 317), (203, 321), (206, 325), (209, 327), (663, 0)],
  [(704, 331), (186, 317), (188, 325), (663, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(704, 331), (756, 335), (757, 311), (752, 314), (192, 317), (194, 325), (663, 0)],
  [(742, 179), (20, 145), (42, 149), (56, 155), (74, 159), (89, 163), (106, 169), (119, 175), (129, 183), (131, 187), (132, 189), (133, 191), (677, 0)],
  [(755, 185), (759, 181), (13, 145), (34, 149), (62, 163), (63, 169), (64, 171), (65, 175), (66, 187), (741, 0)],
  [(755, 185), (756, 335), (759, 181), (760, 157), (758, 320), (176, 307), (187, 311), (191, 313), (193, 315), (197, 317), (754, 182), (753, 155), (21, 145), (75, 159), (90, 163), (107, 169), (113, 171), (135, 187), (136, 189), (665, 0)],
  [(756, 335), (761, 326), (189, 311), (195, 315), (200, 321), (207, 329), (681, 0)],
  [(722, 429), (728, 431), (729, 423), (730, 421), (733, 427), (734, 407), (762, 308), (179, 315), (180, 321), (181, 323), (183, 329), (749, 394), (213, 385), (230, 389), (249, 393), (254, 397), (257, 409), (259, 413), (260, 415), (664, 0)],
  [(755, 185), (759, 181), (21, 145), (43, 149), (57, 155), (75, 159), (90, 163), (107, 169), (113, 171), (120, 175), (135, 187), (136, 189), (665, 0)],
  [(704, 331), (751, 289), (756, 335), (602, 773), (635, 793), (639, 795), (646, 799), (693, 0)],
  [(704, 331), (731, 485), (736, 505), (738, 503), (751, 289), (756, 335), (765, 811), (692, 806), (600, 773), (633, 793), (638, 795), (644, 799), (693, 0)],
  [(592, 769), (601, 773), (615, 783), (624, 787), (634, 793), (641, 797), (645, 799), (651, 805), (654, 807), (655, 811), (656, 813), (657, 815), (697, 0)],
  [(704, 331), (751, 289), (756, 335), (767, 809), (609, 781), (640, 795), (650, 803), (758, 298), (165, 307), (170, 317), (174, 333), (693, 0)],
  [(767, 809), (589, 769), (597, 773), (611, 783), (621, 787), (630, 793), (636, 799), (637, 805), (638, 807), (639, 811), (640, 813), (695, 0)],
  [(704, 331), (751, 289), (756, 335), (767, 809), (769, 795), (604, 781), (622, 803), (758, 298), (165, 307), (170, 317), (174, 333), (693, 0)],
  [(767, 809), (588, 769), (603, 783), (607, 807), (695, 0)],
  [(704, 331), (751, 289), (756, 335), (767, 809), (769, 795), (758, 298), (770, 787), (165, 307), (170, 317), (174, 333), (771, 781), (693, 802), (590, 769), (613, 783), (648, 807), (695, 0)],
  [(756, 335), (772, 326), (172, 299), (195, 315), (207, 329), (681, 0)],
  [(773, 310), (167, 299), (189, 327), (757, 0)],
  [(722, 429), (728, 431), (733, 427), (734, 407), (742, 179), (755, 185), (759, 181), (760, 157), (764, 183), (750, 394), (213, 385), (219, 387), (230, 389), (257, 409), (258, 411), (259, 413), (260, 415), (678, 0)],
  [(722, 429), (728, 431), (729, 423), (732, 399), (733, 427), (734, 407), (450, 681), (451, 683), (452, 685), (453, 689), (455, 697), (456, 699), (457, 703), (458, 705), (459, 707), (460, 709), (461, 713), (670, 0)],
  [(742, 179), (759, 181), (760, 157), (764, 183), (458, 673), (508, 687), (525, 691), (541, 695), (556, 699), (563, 703), (570, 713), (571, 715), (572, 719), (672, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(722, 429), (728, 431), (729, 423), (732, 399), (733, 427), (734, 407), (473, 681), (489, 683), (501, 685), (519, 689), (554, 697), (560, 699), (566, 703), (571, 705), (574, 707), (579, 709), (583, 713), (670, 0)],
  [(742, 179), (759, 181), (760, 157), (764, 183), (451, 673), (477, 687), (479, 691), (481, 695), (483, 699), (484, 703), (488, 713), (489, 715), (490, 719), (672, 0)],
  [(722, 429), (728, 431), (729, 423), (732, 399), (733, 427), (734, 407), (467, 681), (479, 683), (492, 685), (512, 689), (522, 697), (523, 699), (524, 703), (525, 705), (526, 707), (527, 709), (528, 713), (670, 0)],
  [(742, 179), (759, 181), (760, 157), (764, 183), (452, 673), (491, 687), (492, 691), (494, 695), (495, 699), (496, 703), (500, 713), (501, 715), (502, 719), (672, 0)],
  [(722, 429), (728, 431), (729, 423), (732, 399), (733, 427), (734, 407), (469, 681), (481, 683), (494, 685), (514, 689), (538, 697), (539, 699), (540, 703), (541, 705), (542, 707), (543, 709), (545, 713), (670, 0)],
  [(742, 179), (759, 181), (760, 157), (764, 183), (460, 673), (510, 687), (527, 691), (543, 695), (558, 699), (564, 703), (578, 713), (579, 715), (580, 719), (672, 0)],
  [(722, 429), (728, 431), (729, 423), (732, 399), (733, 427), (734, 407), (465, 681), (477, 683), (491, 685), (503, 689), (505, 697), (506, 699), (507, 703), (508, 705), (509, 707), (510, 709), (511, 713), (670, 0)],
  [(742, 179), (759, 181), (760, 157), (764, 183), (777, 705), (779, 683), (781, 685), (783, 709), (672, 718), (475, 681), (520, 689), (555, 697), (576, 707), (582, 711), (587, 717), (673, 0)],
  [(461, 673), (488, 683), (511, 687), (528, 691), (553, 697), (570, 705), (581, 711), (583, 715), (584, 717), (585, 719), (671, 0)],
  [(755, 185), (759, 181), (11, 145), (24, 149), (25, 155), (26, 159), (27, 163), (28, 169), (29, 171), (30, 175), (31, 187), (32, 189), (665, 0)],
  [(755, 185), (759, 181), (15, 145), (37, 149), (49, 155), (69, 159), (84, 163), (93, 169), (94, 171), (95, 175), (96, 187), (97, 189), (665, 0)],
  [(544, 711), (546, 717), (671, 0)],
  [(786, 713), (671, 716), (789, 695), (474, 681), (575, 707), (685, 0)],
  [(755, 185), (759, 181), (17, 145), (39, 149), (53, 155), (71, 159), (86, 163), (103, 169), (111, 171), (114, 175), (116, 187), (117, 189), (665, 0)],
  [(786, 713), (787, 147), (788, 165), (791, 173), (777, 705), (779, 683), (781, 685), (783, 709), (785, 698), (471, 681), (515, 689), (548, 697), (557, 707), (559, 711), (561, 717), (673, 0)],
  [(755, 185), (759, 181), (14, 145), (36, 149), (47, 155), (68, 159), (78, 163), (79, 169), (80, 171), (81, 175), (82, 187), (83, 189), (665, 0)],
  [(457, 673), (484, 683), (507, 687), (524, 691), (549, 697), (563, 705), (565, 711), (566, 715), (567, 717), (568, 719), (671, 0)],
  [(787, 147), (788, 165), (791, 173), (793, 161), (794, 703), (777, 705), (779, 683), (792, 694), (538, 697), (547, 719), (789, 0)],
  [(722, 429), (728, 431), (729, 423), (732, 399), (733, 427), (734, 407), (786, 713), (794, 703), (212, 385), (218, 387), (240, 413), (670, 0)],
  [(755, 185), (759, 181), (760, 157), (764, 183), (791, 173), (793, 161), (750, 394), (775, 158), (747, 148), (35, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(0, 99), (1, 105), (2, 109), (3, 113), (4, 117), (5, 121), (6, 125), (7, 129), (8, 131), (9, 135), (10, 143), (662, 0)],
  [(742, 179), (755, 185), (759, 181), (760, 157), (764, 183), (787, 147), (788, 165), (791, 173), (793, 161), (798, 123), (18, 145), (40, 149), (54, 155), (72, 159), (87, 163), (99, 167), (104, 169), (122, 187), (123, 189), (124, 191), (674, 0)],
  [(755, 185), (759, 181), (793, 161), (794, 703), (799, 175), (775, 390), (212, 385), (218, 387), (240, 413), (776, 673), (778, 715), (780, 691), (782, 695), (784, 687), (792, 168), (16, 145), (38, 149), (85, 163), (98, 167), (102, 171), (109, 187), (666, 0)],
  [(742, 179), (759, 181), (764, 183), (791, 173), (799, 175), (800, 188), (23, 145), (45, 149), (92, 163), (101, 167), (110, 169), (139, 187), (140, 191), (667, 0)],
  [(799, 175), (801, 158), (797, 390), (70, 169), (77, 189), (212, 385), (218, 387), (240, 413), (776, 673), (778, 715), (780, 691), (784, 687), (795, 0)],
  [(472, 681), (487, 683), (499, 685), (518, 689), (552, 697), (559, 699), (569, 705), (573, 707), (577, 709), (796, 0)],
  [(722, 429), (728, 431), (729, 423), (732, 399), (733, 427), (734, 407), (786, 713), (794, 703), (212, 385), (218, 387), (240, 413), (803, 711), (790, 718), (475, 681), (502, 685), (520, 689), (562, 699), (576, 707), (580, 709), (670, 0)],
  [(786, 713), (794, 703), (212, 385), (218, 387), (240, 413), (803, 711), (804, 696), (782, 695), (470, 681), (551, 707), (555, 719), (685, 0)],
  [(742, 179), (755, 185), (759, 181), (760, 157), (787, 147), (788, 165), (791, 173), (793, 161), (799, 175), (802, 154), (803, 711), (805, 704), (50, 167), (52, 171), (59, 189), (550, 697), (572, 719), (691, 0)],
  [(799, 175), (802, 154), (774, 320), (33, 149), (171, 299), (762, 0)],
  [(704, 331), (719, 517), (731, 485), (736, 505), (738, 503), (338, 489), (340, 493), (347, 509), (348, 511), (350, 515), (352, 519), (356, 527), (661, 0)],
  [(704, 331), (719, 517), (731, 485), (736, 505), (738, 503), (759, 181), (760, 157), (764, 183), (788, 165), (791, 173), (793, 161), (799, 175), (802, 154), (149, 295), (150, 299), (151, 307), (152, 309), (153, 315), (154, 321), (156, 329), (158, 333), (33, 149), (808, 487), (743, 490), (357, 489), (364, 493), (370, 509), (371, 511), (373, 515), (375, 519), (378, 527), (661, 0)],
  [(799, 175), (802, 154), (809, 291), (33, 149), (763, 298), (166, 309), (167, 311), (171, 321), (172, 327), (807, 812), (768, 0)],
  [(731, 485), (736, 505), (738, 503), (759, 181), (760, 157), (764, 183), (767, 809), (788, 165), (791, 173), (793, 161), (799, 175), (802, 154), (606, 781), (612, 783), (618, 785), (626, 789), (642, 803), (643, 805), (644, 807), (646, 811), (33, 149), (743, 490), (366, 499), (369, 507), (370, 509), (371, 511), (372, 513), (377, 525), (378, 527), (692, 0)],
  [(595, 773), (617, 793), (618, 799), (619, 805), (620, 811), (810, 0)],
  [(738, 503), (786, 713), (794, 703), (463, 681), (476, 685), (478, 689), (480, 693), (482, 697), (483, 699), (485, 707), (486, 709), (490, 719), (687, 0)],
  [(786, 713), (794, 703), (454, 673), (468, 681), (480, 683), (493, 685), (504, 687), (513, 689), (521, 691), (530, 695), (531, 697), (532, 705), (533, 707), (534, 709), (535, 711), (536, 715), (537, 717), (673, 0)],
  [(722, 429), (728, 431), (729, 423), (732, 399), (733, 427), (734, 407), (759, 181), (760, 157), (764, 183), (786, 713), (793, 161), (794, 703), (799, 175), (472, 681), (487, 683), (499, 685), (518, 689), (552, 697), (559, 699), (569, 705), (573, 707), (577, 709), (803, 391), (750, 394), (213, 385), (219, 387), (259, 413), (670, 0)],
  [(786, 713), (794, 703), (453, 673), (466, 681), (478, 683), (503, 687), (512, 691), (514, 695), (516, 705), (517, 707), (518, 711), (519, 715), (520, 719), (685, 0)],
  [(738, 503), (759, 181), (760, 157), (764, 183), (786, 713), (788, 165), (791, 173), (793, 161), (794, 703), (799, 175), (802, 154), (814, 693), (816, 689), (450, 681), (452, 685), (455, 697), (456, 699), (459, 707), (460, 709), (462, 719), (33, 149), (743, 486), (341, 495), (343, 499), (347, 509), (349, 513), (352, 519), (354, 523), (355, 525), (687, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(786, 713), (794, 703), (452, 673), (464, 681), (476, 683), (491, 687), (492, 691), (494, 695), (497, 705), (498, 707), (499, 711), (501, 715), (502, 719), (685, 0)],
  [(738, 503), (759, 181), (760, 157), (764, 183), (786, 713), (788, 165), (791, 173), (793, 161), (794, 703), (799, 175), (802, 154), (814, 693), (816, 689), (818, 685), (473, 681), (554, 697), (560, 699), (574, 707), (579, 709), (586, 719), (33, 149), (743, 486), (341, 495), (343, 499), (347, 509), (349, 513), (352, 519), (354, 523), (355, 525), (687, 0)],
  [(738, 503), (759, 181), (760, 157), (764, 183), (786, 713), (788, 165), (791, 173), (793, 161), (794, 703), (799, 175), (802, 154), (814, 693), (816, 689), (818, 685), (467, 681), (522, 697), (523, 699), (526, 707), (527, 709), (529, 719), (33, 149), (743, 486), (341, 495), (343, 499), (347, 509), (349, 513), (352, 519), (354, 523), (355, 525), (687, 0)],
  [(596, 773), (625, 793), (626, 799), (627, 805), (628, 811), (810, 0)],
  [(731, 485), (736, 505), (738, 503), (767, 809), (593, 781), (594, 783), (595, 785), (596, 789), (598, 803), (599, 805), (600, 807), (602, 811), (692, 0)],
  [(767, 809), (799, 175), (802, 154), (809, 291), (740, 394), (811, 799), (812, 785), (821, 789), (822, 773), (33, 149), (213, 385), (219, 387), (230, 389), (236, 391), (249, 393), (254, 397), (257, 409), (258, 411), (259, 413), (260, 415), (261, 417), (262, 419), (763, 298), (745, 307), (166, 309), (167, 311), (170, 317), (171, 321), (172, 327), (174, 333), (766, 802), (631, 793), (649, 811), (810, 0)],
  [(594, 773), (610, 793), (612, 799), (614, 805), (616, 811), (810, 0)],
  [(824, 783), (811, 799), (822, 773), (823, 780), (605, 793), (608, 811), (810, 0)],
  [(767, 809), (769, 795), (824, 783), (811, 799), (822, 773), (825, 804), (591, 769), (623, 787), (629, 791), (632, 793), (647, 803), (652, 811), (653, 813), (694, 0)],
  [(704, 331), (722, 429), (728, 431), (730, 421), (734, 407), (735, 425), (339, 487), (366, 499), (369, 507), (370, 509), (371, 511), (372, 513), (377, 525), (378, 527), (740, 394), (826, 294), (213, 385), (219, 387), (230, 389), (236, 391), (249, 393), (254, 397), (257, 409), (258, 411), (259, 413), (260, 415), (261, 417), (262, 419), (160, 299), (162, 327), (690, 0)],
  [(759, 181), (760, 157), (764, 183), (788, 165), (791, 173), (793, 161), (799, 175), (802, 154), (827, 491), (212, 385), (218, 387), (240, 413), (33, 149), (817, 673), (819, 715), (820, 691), (784, 687), (743, 486), (806, 682), (341, 495), (343, 499), (347, 509), (349, 513), (352, 519), (354, 523), (355, 525), (813, 0)],
  [(722, 429), (728, 431), (729, 423), (732, 399), (733, 427), (734, 407), (742, 179), (755, 185), (759, 181), (760, 157), (764, 183), (786, 713), (787, 147), (788, 165), (791, 173), (793, 161), (794, 703), (799, 175), (802, 154), (816, 689), (818, 685), (827, 491), (828, 391), (33, 149), (50, 167), (52, 171), (59, 189), (815, 711), (817, 673), (819, 715), (820, 691), (750, 394), (743, 486), (213, 385), (219, 387), (259, 413), (341, 495), (343, 499), (347, 509), (349, 513), (352, 519), (354, 523), (355, 525), (784, 687), (813, 683), (691, 718), (475, 681), (562, 699), (572, 705), (576, 707), (580, 709), (670, 0)],
  [(786, 713), (794, 703), (827, 491), (829, 696), (815, 711), (817, 673), (819, 715), (820, 691), (470, 681), (482, 683), (505, 687), (538, 695), (550, 705), (551, 707), (555, 719), (685, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 758 then (if i < 718 then hintsAtPart0[i-698]?.getD [] else (if i < 738 then hintsAtPart1[i-718]?.getD [] else hintsAtPart2[i-738]?.getD [])) else (if i < 798 then (if i < 778 then hintsAtPart3[i-758]?.getD [] else hintsAtPart4[i-778]?.getD []) else (if i < 818 then hintsAtPart5[i-798]?.getD [] else hintsAtPart6[i-818]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (698+i)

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
theorem allSeedsChunk688 : (List.range' 688 10).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 698) : testSeed i = true := by
  have partition : List.range 698 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 16) ++ (List.range' 624 16) ++ (List.range' 640 16) ++ (List.range' 656 16) ++ (List.range' 672 16) ++ (List.range' 688 10) := by decide +kernel
  have all : (List.range 698).all testSeed = true := by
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
theorem allRupChunk132 : (List.range' 132 1).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 133) : testRup i = true := by
  have partition : List.range 133 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 1) := by decide +kernel
  have all : (List.range 133).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 698 830 allSeeds
  · intro j lo hi
    have check := allRup (j-698) (by omega)
    have e : 698+(j-698) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30689_aux

theorem PEqualNP.Outside.L_lib_30689 :
    let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 16], [17, 18], [19, 20], [7, 8], [8, 21], [9, 10], [22, 23], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5], [5, 6, 18], [5, 6], [6, 7, 20], [6, 7], [8, 9], [0, 10, 23], [0, 10]]
    ∀ M : List (List ℕ), M.length = 24 →
      (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 19 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30689_aux.verified M hM
