import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29970_aux
def base : List (List ℕ) := [[1, 6], [7, 11], [3, 12], [4, 13], [5, 9], [0, 1], [1, 8], [2, 3], [7, 10], [0, 5], [1, 7], [2, 7], [3, 4], [4, 5]]
def n : ℕ := 14
def s : ℕ := 7
def t : ℕ := 9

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
  [29, 35],
  [29, 39],
  [29, 53],
  [29, 55],
  [33, 35],
  [33, 39],
  [33, 41],
  [33, 45],
  [33, 49],
  [33, 55],
  [35, 37],
  [35, 41],
  [35, 45],
  [35, 49],
  [35, 53],
  [37, 39],
  [37, 41],
  [37, 45],
  [37, 49],
  [37, 55]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [39, 41],
  [39, 45],
  [39, 49],
  [39, 53],
  [41, 53],
  [41, 55],
  [45, 53],
  [45, 55],
  [49, 53],
  [49, 55],
  [53, 55],
  [57, 67],
  [57, 75],
  [57, 83],
  [65, 67],
  [65, 69],
  [65, 71],
  [65, 73],
  [65, 75],
  [65, 77]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [65, 83],
  [67, 69],
  [67, 71],
  [67, 73],
  [67, 77],
  [69, 75],
  [69, 83],
  [71, 75],
  [71, 83],
  [73, 75],
  [73, 83],
  [75, 77],
  [77, 83],
  [113, 115],
  [113, 117],
  [113, 119],
  [113, 135],
  [113, 137],
  [113, 139],
  [115, 119]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [115, 125],
  [115, 129],
  [115, 133],
  [115, 139],
  [117, 119],
  [117, 125],
  [117, 129],
  [117, 133],
  [117, 139],
  [119, 125],
  [119, 129],
  [119, 133],
  [119, 135],
  [119, 137],
  [125, 135],
  [125, 137],
  [125, 139],
  [129, 135],
  [129, 137],
  [129, 139]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [133, 135],
  [133, 137],
  [133, 139],
  [135, 139],
  [137, 139],
  [145, 147],
  [145, 149],
  [145, 153],
  [145, 155],
  [145, 157],
  [145, 159],
  [145, 161],
  [145, 163],
  [145, 165],
  [145, 167],
  [147, 149],
  [147, 153],
  [147, 159],
  [147, 163],
  [147, 165]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [149, 153],
  [149, 155],
  [149, 157],
  [149, 159],
  [149, 161],
  [149, 163],
  [149, 165],
  [149, 167],
  [153, 159],
  [153, 161],
  [153, 163],
  [153, 165],
  [153, 167],
  [155, 159],
  [155, 163],
  [155, 165],
  [157, 159],
  [157, 163],
  [157, 165],
  [159, 161]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [159, 163],
  [159, 165],
  [159, 167],
  [161, 163],
  [161, 165],
  [163, 165],
  [163, 167],
  [165, 167],
  [285, 287],
  [285, 291],
  [285, 307],
  [287, 289],
  [287, 291],
  [287, 303],
  [287, 305],
  [287, 307],
  [289, 291],
  [289, 307],
  [291, 303],
  [291, 305]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [291, 307],
  [303, 307],
  [305, 307],
  [309, 315],
  [309, 319],
  [309, 335],
  [315, 317],
  [315, 321],
  [315, 325],
  [315, 329],
  [315, 333],
  [317, 319],
  [317, 335],
  [319, 321],
  [319, 325],
  [319, 329],
  [319, 333],
  [321, 329],
  [321, 335],
  [325, 329]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [325, 335],
  [329, 335],
  [333, 335],
  [337, 339],
  [337, 347],
  [337, 351],
  [337, 363],
  [339, 349],
  [339, 351],
  [339, 353],
  [339, 355],
  [339, 357],
  [339, 363],
  [347, 349],
  [347, 351],
  [347, 353],
  [347, 355],
  [347, 357],
  [347, 363],
  [349, 351]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [349, 363],
  [351, 353],
  [351, 355],
  [351, 357],
  [351, 359],
  [351, 363],
  [353, 363],
  [355, 363],
  [357, 363],
  [365, 387],
  [367, 369],
  [367, 383],
  [367, 387],
  [367, 389],
  [369, 371],
  [369, 379],
  [369, 383],
  [371, 387],
  [371, 389],
  [377, 387]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [379, 383],
  [379, 387],
  [379, 389],
  [381, 387],
  [383, 387],
  [383, 389],
  [385, 387],
  [366, 368, 382, 386, 388],
  [286, 290, 306],
  [144, 146, 148, 152, 154, 156, 160, 162, 164, 166],
  [144, 148, 152, 158, 162, 164],
  [28, 32, 36, 40, 44, 48, 52, 114, 118, 138],
  [64, 66, 74, 82, 144, 152, 154, 156, 160, 162],
  [144, 148, 158, 160, 162, 164],
  [112, 124, 128, 132, 138, 284, 286, 288, 302, 304],
  [34, 54, 364, 366, 368, 376, 380, 382, 384, 388],
  [112, 118, 124, 128, 132, 138, 284, 288, 302, 304],
  [114, 116, 134, 136, 138, 336, 348, 350, 352, 356],
  [112, 114, 116, 124, 128, 132, 134, 136, 350, 362],
  [112, 124, 128, 132, 284, 286, 288, 302, 304, 306]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [146, 152, 154, 156, 160, 162, 166, 368, 382, 388],
  [32, 34, 36, 38, 52, 54, 152, 156, 158, 160],
  [144, 152, 156, 158, 160, 162, 164, 346, 350, 362],
  [114, 118, 134, 138, 308, 316, 320, 324, 328, 332],
  [284, 288, 290, 302, 304, 366, 368, 378, 386, 388],
  [56, 64, 68, 70, 72, 76, 114, 116, 134, 138],
  [284, 290, 302, 304, 336, 348, 352, 354, 356, 362],
  [284, 290, 302, 304, 306, 336, 348, 352, 354, 356],
  [308, 320, 324, 328, 332, 338, 346, 354, 358, 362],
  [34, 38, 40, 44, 48, 54, 144, 148, 158, 164],
  [66, 68, 70, 72, 76, 82, 144, 148, 158, 162],
  [148, 158, 160, 162, 164, 314, 318, 320, 324, 334],
  [148, 152, 156, 158, 160, 162, 164, 314, 318, 334],
  [284, 302, 304, 336, 346, 348, 352, 354, 356, 362],
  [144, 146, 152, 154, 156, 160, 162, 166, 382, 388],
  [286, 288, 290, 338, 346, 350, 366, 370, 378],
  [146, 152, 154, 156, 160, 166, 368, 382, 386, 388],
  [163, 368, 388, 382, 386],
  [149, 156, 160, 162, 152, 166, 368, 382, 388],
  [147]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [144, 388, 152, 160, 166, 382, 162, 158, 148],
  [339, 304, 290, 284, 302],
  [135, 304, 302, 288, 284],
  [113, 332, 308, 316, 320, 324, 328],
  [351, 332, 324, 320, 308, 328],
  [114, 138, 362, 134, 308, 316, 320, 324, 328, 332],
  [289],
  [303],
  [287, 118, 138, 112, 132, 128, 124],
  [115, 290],
  [117, 304, 284],
  [137, 304, 284],
  [387, 286, 290, 350, 338, 346],
  [383, 284, 304, 290],
  [369, 286, 290, 350, 338, 346],
  [366, 286, 290, 350, 338, 346, 382],
  [159, 382, 388, 368],
  [166, 160, 152, 382, 162, 388, 368, 156],
  [167],
  [148, 144, 162, 158, 152, 382, 388]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [149, 382, 368, 388],
  [152, 160, 162, 388, 368, 382],
  [160, 162, 388, 368, 382],
  [162, 382, 388, 368],
  [286, 350, 387, 290],
  [348, 336, 352, 356, 350, 290, 284, 306, 304],
  [139, 362, 350],
  [315, 362, 114, 138, 134],
  [35, 118, 114, 138],
  [118, 138, 114, 368, 382, 388],
  [362, 350, 114, 134, 116, 136, 368, 382, 388],
  [350, 290, 368, 382, 388],
  [287, 356, 348, 354, 352, 336],
  [351, 362, 304, 348, 352, 336, 356, 284],
  [362, 114, 348, 352, 356, 336, 304, 284],
  [139, 306, 286, 304, 284],
  [115, 306, 286, 304, 284],
  [44, 40, 48, 144, 148, 158, 164, 32, 28, 36, 114, 118, 138],
  [45, 160, 158, 156, 152],
  [39, 32, 52, 36, 44, 114, 118, 138]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [32, 36, 52, 114, 118, 138, 152, 156, 158, 160],
  [33, 164, 158, 144, 148],
  [40, 48, 144, 148, 158, 164, 44, 114, 118, 138, 38],
  [41, 160, 114, 118, 138, 152, 156, 158],
  [36, 144, 148, 158, 164, 114, 118, 138, 152, 156, 160],
  [163, 118, 114, 138],
  [337, 156, 162, 160, 152, 158, 164, 144],
  [347, 114, 284, 304],
  [362, 162, 284, 346, 156, 160, 152, 158, 304, 164, 144],
  [119, 306, 286, 304, 284],
  [363, 138, 114, 136, 134, 116],
  [75, 138, 134, 114, 116],
  [165, 66, 64, 74, 82],
  [329, 164, 162, 148, 158, 160],
  [319, 114, 362, 138, 134],
  [148, 160, 362, 138, 134, 162, 164, 158, 114],
  [160, 158, 284, 162, 164, 114, 304, 138],
  [158, 164, 162, 284, 114, 304, 138],
  [164, 162, 284, 114, 304, 138],
  [67, 138, 114, 116, 134]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [64, 114, 116, 134, 138, 165],
  [291],
  [65, 144, 148, 158, 162],
  [117],
  [135],
  [162, 284, 138, 304],
  [284, 304, 138],
  [285],
  [305],
  [362],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD []))) else (if i < 240 then (if i < 200 then (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD []) else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD [])) else (if i < 280 then (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []) else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD []))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 0, 3),
  (1, 1, 0, 5),
  (1, 1, 0, 12),
  (1, 1, 0, 13),
  (1, 1, 2, 3),
  (1, 1, 2, 5),
  (1, 1, 2, 6),
  (1, 1, 2, 8),
  (1, 1, 2, 10),
  (1, 1, 2, 13),
  (1, 1, 3, 4),
  (1, 1, 3, 6),
  (1, 1, 3, 8),
  (1, 1, 3, 10),
  (1, 1, 3, 12),
  (1, 1, 4, 5),
  (1, 1, 4, 6),
  (1, 1, 4, 8),
  (1, 1, 4, 10),
  (1, 1, 4, 13)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 5, 6),
  (1, 1, 5, 8),
  (1, 1, 5, 10),
  (1, 1, 5, 12),
  (1, 1, 6, 12),
  (1, 1, 6, 13),
  (1, 1, 8, 12),
  (1, 1, 8, 13),
  (1, 1, 10, 12),
  (1, 1, 10, 13),
  (1, 1, 12, 13),
  (1, 2, 0, 5),
  (1, 2, 0, 9),
  (1, 2, 0, 13),
  (1, 2, 4, 5),
  (1, 2, 4, 6),
  (1, 2, 4, 7),
  (1, 2, 4, 8),
  (1, 2, 4, 9),
  (1, 2, 4, 10)
]

def keysAtPart2 : Array (Key) := #[
  (1, 2, 4, 13),
  (1, 2, 5, 6),
  (1, 2, 5, 7),
  (1, 2, 5, 8),
  (1, 2, 5, 10),
  (1, 2, 6, 9),
  (1, 2, 6, 13),
  (1, 2, 7, 9),
  (1, 2, 7, 13),
  (1, 2, 8, 9),
  (1, 2, 8, 13),
  (1, 2, 9, 10),
  (1, 2, 10, 13),
  (1, 4, 0, 1),
  (1, 4, 0, 2),
  (1, 4, 0, 3),
  (1, 4, 0, 11),
  (1, 4, 0, 12),
  (1, 4, 0, 13),
  (1, 4, 1, 3)
]

def keysAtPart3 : Array (Key) := #[
  (1, 4, 1, 6),
  (1, 4, 1, 8),
  (1, 4, 1, 10),
  (1, 4, 1, 13),
  (1, 4, 2, 3),
  (1, 4, 2, 6),
  (1, 4, 2, 8),
  (1, 4, 2, 10),
  (1, 4, 2, 13),
  (1, 4, 3, 6),
  (1, 4, 3, 8),
  (1, 4, 3, 10),
  (1, 4, 3, 11),
  (1, 4, 3, 12),
  (1, 4, 6, 11),
  (1, 4, 6, 12),
  (1, 4, 6, 13),
  (1, 4, 8, 11),
  (1, 4, 8, 12),
  (1, 4, 8, 13)
]

def keysAtPart4 : Array (Key) := #[
  (1, 4, 10, 11),
  (1, 4, 10, 12),
  (1, 4, 10, 13),
  (1, 4, 11, 13),
  (1, 4, 12, 13),
  (1, 5, 2, 3),
  (1, 5, 2, 4),
  (1, 5, 2, 6),
  (1, 5, 2, 7),
  (1, 5, 2, 8),
  (1, 5, 2, 9),
  (1, 5, 2, 10),
  (1, 5, 2, 11),
  (1, 5, 2, 12),
  (1, 5, 2, 13),
  (1, 5, 3, 4),
  (1, 5, 3, 6),
  (1, 5, 3, 9),
  (1, 5, 3, 11),
  (1, 5, 3, 12)
]

def keysAtPart5 : Array (Key) := #[
  (1, 5, 4, 6),
  (1, 5, 4, 7),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 4, 11),
  (1, 5, 4, 12),
  (1, 5, 4, 13),
  (1, 5, 6, 9),
  (1, 5, 6, 10),
  (1, 5, 6, 11),
  (1, 5, 6, 12),
  (1, 5, 6, 13),
  (1, 5, 7, 9),
  (1, 5, 7, 11),
  (1, 5, 7, 12),
  (1, 5, 8, 9),
  (1, 5, 8, 11),
  (1, 5, 8, 12),
  (1, 5, 9, 10)
]

def keysAtPart6 : Array (Key) := #[
  (1, 5, 9, 11),
  (1, 5, 9, 12),
  (1, 5, 9, 13),
  (1, 5, 10, 11),
  (1, 5, 10, 12),
  (1, 5, 11, 12),
  (1, 5, 11, 13),
  (1, 5, 12, 13),
  (1, 10, 2, 3),
  (1, 10, 2, 5),
  (1, 10, 2, 13),
  (1, 10, 3, 4),
  (1, 10, 3, 5),
  (1, 10, 3, 11),
  (1, 10, 3, 12),
  (1, 10, 3, 13),
  (1, 10, 4, 5),
  (1, 10, 4, 13),
  (1, 10, 5, 11),
  (1, 10, 5, 12)
]

def keysAtPart7 : Array (Key) := #[
  (1, 10, 5, 13),
  (1, 10, 11, 13),
  (1, 10, 12, 13),
  (1, 11, 0, 3),
  (1, 11, 0, 5),
  (1, 11, 0, 13),
  (1, 11, 3, 4),
  (1, 11, 3, 6),
  (1, 11, 3, 8),
  (1, 11, 3, 10),
  (1, 11, 3, 12),
  (1, 11, 4, 5),
  (1, 11, 4, 13),
  (1, 11, 5, 6),
  (1, 11, 5, 8),
  (1, 11, 5, 10),
  (1, 11, 5, 12),
  (1, 11, 6, 10),
  (1, 11, 6, 13),
  (1, 11, 8, 10)
]

def keysAtPart8 : Array (Key) := #[
  (1, 11, 8, 13),
  (1, 11, 10, 13),
  (1, 11, 12, 13),
  (1, 12, 0, 1),
  (1, 12, 0, 5),
  (1, 12, 0, 7),
  (1, 12, 0, 13),
  (1, 12, 1, 6),
  (1, 12, 1, 7),
  (1, 12, 1, 8),
  (1, 12, 1, 9),
  (1, 12, 1, 10),
  (1, 12, 1, 13),
  (1, 12, 5, 6),
  (1, 12, 5, 7),
  (1, 12, 5, 8),
  (1, 12, 5, 9),
  (1, 12, 5, 10),
  (1, 12, 5, 13),
  (1, 12, 6, 7)
]

def keysAtPart9 : Array (Key) := #[
  (1, 12, 6, 13),
  (1, 12, 7, 8),
  (1, 12, 7, 9),
  (1, 12, 7, 10),
  (1, 12, 7, 11),
  (1, 12, 7, 13),
  (1, 12, 8, 13),
  (1, 12, 9, 13),
  (1, 12, 10, 13),
  (1, 13, 0, 11),
  (1, 13, 1, 2),
  (1, 13, 1, 9),
  (1, 13, 1, 11),
  (1, 13, 1, 12),
  (1, 13, 2, 3),
  (1, 13, 2, 7),
  (1, 13, 2, 9),
  (1, 13, 3, 11),
  (1, 13, 3, 12),
  (1, 13, 6, 11)
]

def keysAtPart10 : Array (Key) := #[
  (1, 13, 7, 9),
  (1, 13, 7, 11),
  (1, 13, 7, 12),
  (1, 13, 8, 11),
  (1, 13, 9, 11),
  (1, 13, 9, 12),
  (1, 13, 10, 11),
  (2, 9673, 0, 0),
  (2, 8362, 0, 0),
  (2, 15839, 0, 0),
  (2, 9640, 0, 0),
  (2, 7637, 0, 0),
  (2, 3527, 0, 0),
  (2, 8680, 0, 0),
  (2, 6302, 0, 0),
  (2, 10376, 0, 0),
  (2, 6294, 0, 0),
  (2, 1497, 0, 0),
  (2, 8344, 0, 0),
  (2, 14494, 0, 0)
]

def keysAtPart11 : Array (Key) := #[
  (2, 11723, 0, 0),
  (2, 14524, 0, 0),
  (2, 8376, 0, 0),
  (2, 5589, 0, 0),
  (2, 6326, 0, 0),
  (2, 5593, 0, 0),
  (2, 6310, 0, 0),
  (2, 14502, 0, 0),
  (2, 5573, 0, 0),
  (2, 11752, 0, 0),
  (2, 13800, 0, 0),
  (2, 8684, 0, 0),
  (2, 8364, 0, 0),
  (2, 6278, 0, 0),
  (2, 11727, 0, 0),
  (2, 186, 0, 0),
  (2, 9675, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(98, 147), (110, 153), (114, 155), (117, 157), (123, 161), (126, 167), (236, 0)],
  [(95, 147), (101, 155), (220, 0)],
  [(85, 145), (95, 149), (96, 153), (97, 159), (98, 163), (99, 165), (210, 0)],
  [(239, 147), (210, 164), (115, 155), (118, 157), (234, 0)],
  [(163, 337), (167, 349), (169, 353), (170, 355), (171, 357), (172, 363), (226, 0)],
  [(56, 113), (72, 119), (74, 125), (77, 129), (80, 133), (83, 139), (216, 0)],
  [(53, 115), (55, 119), (56, 135), (58, 139), (223, 0)],
  [(168, 339), (174, 347), (182, 355), (184, 359), (185, 363), (228, 0)],
  [(223, 118), (243, 113), (244, 351), (64, 117), (69, 125), (70, 129), (71, 133), (73, 137), (218, 0)],
  [(131, 287), (136, 291), (137, 307), (208, 0)],
  [(133, 287), (138, 291), (141, 307), (208, 0)],
  [(246, 289), (247, 303), (128, 285), (134, 305), (216, 0)],
  [(246, 289), (247, 303), (53, 113), (59, 119), (60, 125), (61, 129), (62, 133), (63, 139), (248, 287), (208, 306), (130, 285), (142, 305), (214, 0)],
  [(246, 289), (247, 303), (54, 113), (64, 119), (65, 125), (66, 129), (67, 133), (68, 139), (216, 0)],
  [(246, 289), (247, 303), (57, 113), (73, 119), (75, 125), (78, 129), (81, 133), (84, 139), (216, 0)],
  [(246, 289), (192, 367), (197, 371), (201, 379), (235, 0)],
  [(246, 289), (247, 303), (191, 367), (196, 369), (200, 379), (204, 387), (205, 389), (224, 0)],
  [(246, 289), (190, 367), (194, 371), (195, 379), (235, 0)],
  [(246, 289), (252, 387), (254, 369), (207, 388), (198, 371), (202, 379), (235, 0)],
  [(239, 147), (108, 153), (113, 155), (116, 157), (119, 161), (120, 163), (122, 167), (220, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(239, 147), (256, 159), (238, 149), (220, 154), (240, 144), (88, 0)],
  [(94, 145), (107, 149), (112, 153), (122, 159), (126, 163), (127, 165), (210, 0)],
  [(258, 167), (210, 164), (240, 160), (124, 0)],
  [(239, 147), (258, 167), (100, 153), (101, 155), (102, 157), (104, 161), (105, 163), (220, 0)],
  [(258, 167), (256, 159), (260, 149), (257, 156), (240, 144), (89, 0)],
  [(256, 159), (260, 149), (261, 152), (87, 145), (111, 165), (213, 0)],
  [(256, 159), (260, 149), (262, 160), (91, 145), (109, 153), (259, 0)],
  [(246, 289), (247, 303), (192, 367), (197, 371), (201, 379), (208, 306), (130, 285), (142, 305), (241, 339), (235, 346), (164, 337), (173, 349), (175, 353), (176, 355), (177, 357), (178, 363), (226, 0)],
  [(246, 289), (247, 303), (249, 115), (250, 117), (251, 137), (227, 354), (242, 135), (187, 363), (217, 138), (58, 113), (76, 125), (79, 129), (82, 133), (218, 0)],
  [(58, 113), (63, 115), (68, 117), (76, 125), (79, 129), (82, 133), (83, 135), (84, 137), (218, 0)],
  [(143, 309), (146, 317), (147, 321), (148, 325), (149, 329), (150, 333), (245, 0)],
  [(0, 29), (4, 33), (10, 37), (11, 41), (12, 45), (13, 49), (14, 53), (211, 0)],
  [(268, 35), (263, 162), (237, 386), (189, 365), (192, 367), (199, 377), (203, 381), (206, 385), (215, 54), (3, 29), (9, 33), (19, 37), (25, 41), (27, 45), (29, 49), (30, 53), (211, 0)],
  [(266, 139), (269, 118), (55, 113), (69, 125), (70, 129), (71, 133), (218, 0)],
  [(246, 289), (247, 303), (249, 115), (263, 162), (237, 386), (264, 286), (128, 285), (134, 305), (135, 307), (242, 135), (250, 117), (251, 137), (270, 362), (166, 337), (180, 349), (186, 353), (188, 357), (265, 0)],
  [(247, 303), (128, 285), (132, 291), (134, 305), (135, 307), (227, 0)],
  [(247, 303), (174, 347), (182, 355), (233, 0)],
  [(246, 289), (247, 303), (250, 117), (251, 137), (273, 351), (242, 135), (266, 139), (217, 0)],
  [(246, 289), (247, 303), (58, 113), (76, 125), (79, 129), (82, 133), (219, 0)],
  [(246, 289), (247, 303), (53, 113), (60, 125), (61, 129), (62, 133), (219, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(211, 52), (268, 35), (23, 39), (30, 55), (229, 0)],
  [(7, 33), (12, 35), (17, 37), (21, 39), (26, 53), (27, 55), (221, 0)],
  [(1, 29), (20, 41), (22, 49), (211, 0)],
  [(268, 35), (278, 45), (279, 39), (221, 54), (3, 29), (25, 41), (29, 49), (211, 0)],
  [(4, 35), (5, 39), (6, 41), (7, 45), (8, 49), (9, 55), (229, 0)],
  [(281, 33), (268, 35), (229, 54), (3, 29), (19, 37), (277, 0)],
  [(6, 33), (16, 37), (24, 53), (280, 0)],
  [(281, 33), (278, 45), (283, 41), (280, 52), (2, 29), (28, 49), (277, 0)],
  [(92, 145), (105, 149), (110, 153), (117, 157), (120, 159), (123, 161), (125, 165), (278, 45), (283, 41), (284, 36), (15, 39), (18, 49), (282, 0)],
  [(164, 347), (165, 351), (166, 363), (222, 0)],
  [(164, 337), (173, 349), (175, 353), (177, 357), (178, 363), (274, 0)],
  [(222, 350), (286, 337), (179, 349), (181, 353), (183, 357), (273, 0)],
  [(246, 289), (247, 303), (55, 113), (69, 125), (70, 129), (71, 133), (219, 0)],
  [(166, 337), (180, 349), (185, 351), (186, 353), (188, 357), (217, 0)],
  [(32, 57), (38, 65), (45, 69), (47, 71), (49, 73), (51, 77), (225, 0)],
  [(93, 145), (111, 153), (115, 155), (118, 157), (124, 161), (125, 163), (212, 0)],
  [(149, 315), (155, 319), (157, 321), (159, 325), (161, 335), (231, 0)],
  [(144, 309), (151, 317), (153, 321), (154, 325), (155, 329), (156, 333), (245, 0)],
  [(213, 144), (293, 329), (267, 315), (294, 319), (87, 153), (89, 157), (232, 334), (145, 309), (152, 317), (158, 321), (160, 325), (162, 333), (245, 0)],
  [(246, 289), (247, 303), (250, 117), (251, 137), (287, 347), (242, 135), (290, 363), (295, 148), (86, 145), (100, 153), (102, 157), (288, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(296, 160), (91, 145), (104, 149), (109, 153), (210, 0)],
  [(239, 147), (258, 167), (297, 158), (90, 145), (103, 149), (108, 153), (113, 155), (116, 157), (119, 161), (209, 0)],
  [(31, 57), (34, 65), (41, 69), (42, 71), (43, 73), (44, 77), (225, 0)],
  [(291, 75), (299, 67), (292, 82), (33, 57), (46, 69), (48, 71), (50, 73), (52, 77), (225, 0)],
  [(246, 289), (247, 303), (129, 285), (132, 287), (139, 305), (140, 307), (242, 135), (250, 117), (275, 139), (276, 115), (289, 119), (299, 67), (285, 163), (298, 164), (93, 145), (106, 149), (121, 159), (300, 64), (35, 69), (36, 71), (37, 73), (39, 77), (40, 83), (230, 0)],
  [(34, 67), (35, 69), (36, 71), (37, 73), (39, 77), (40, 83), (230, 0)],
  [(246, 289), (247, 303), (301, 291), (54, 113), (64, 119), (65, 125), (66, 129), (67, 133), (68, 139), (248, 287), (208, 306), (130, 285), (142, 305), (214, 0)],
  [(246, 289), (247, 303), (301, 291), (56, 113), (72, 119), (74, 125), (77, 129), (80, 133), (83, 139), (248, 287), (208, 306), (130, 285), (142, 305), (214, 0)],
  [(301, 291), (303, 117), (304, 135), (249, 115), (298, 164), (93, 145), (106, 149), (121, 159), (300, 64), (302, 0)],
  [(301, 291), (303, 117), (304, 135), (251, 137), (305, 162), (249, 115), (285, 118), (290, 363), (55, 113), (69, 125), (70, 129), (71, 133), (218, 350), (165, 337), (179, 349), (181, 353), (183, 357), (273, 0)],
  [(301, 291), (128, 287), (130, 307), (208, 0)],
  [(301, 291), (134, 287), (142, 307), (208, 0)],
  [(307, 285), (308, 305), (306, 138), (266, 350), (165, 337), (179, 349), (181, 353), (183, 357), (273, 0)],
  [(247, 303), (301, 291), (307, 285), (308, 305), (309, 362), (241, 339), (253, 383), (166, 337), (178, 347), (180, 349), (185, 351), (186, 353), (187, 355), (188, 357), (272, 287), (254, 369), (255, 366), (271, 388), (193, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 277 then (if i < 257 then hintsAtPart0[i-237]?.getD [] else hintsAtPart1[i-257]?.getD []) else (if i < 297 then hintsAtPart2[i-277]?.getD [] else hintsAtPart3[i-297]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (237+i)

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
theorem allSeedsChunk224 : (List.range' 224 13).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 237) : testSeed i = true := by
  have partition : List.range 237 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 13) := by decide +kernel
  have all : (List.range 237).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224]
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
theorem allRupChunk72 : (List.range' 72 2).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 74) : testRup i = true := by
  have partition : List.range 74 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 2) := by decide +kernel
  have all : (List.range 74).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 237 310 allSeeds
  · intro j lo hi
    have check := allRup (j-237) (by omega)
    have e : 237+(j-237) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29970_aux

theorem PEqualNP.Outside.L_lib_29970 :
    let N : List (List ℕ) := [[1, 6], [7, 11], [3, 12], [4, 13], [5, 9], [0, 1], [1, 8], [2, 3], [7, 10], [0, 5], [1, 7], [2, 7], [3, 4], [4, 5]]
    ∀ M : List (List ℕ), M.length = 14 →
      (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 9 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29970_aux.verified M hM
