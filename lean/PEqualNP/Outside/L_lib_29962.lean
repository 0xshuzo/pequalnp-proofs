import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29962_aux
def base : List (List ℕ) := [[1, 3], [3, 9], [0, 6], [4, 13], [5, 10], [2, 12], [0, 7], [1, 8], [0, 1], [3, 13], [5, 11], [2, 5], [0, 2], [4, 5]]
def n : ℕ := 14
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
  [5, 9],
  [5, 11],
  [5, 19],
  [5, 21],
  [5, 23],
  [5, 25],
  [5, 27],
  [9, 13],
  [9, 15],
  [9, 17],
  [9, 19],
  [9, 21],
  [9, 23],
  [9, 27],
  [11, 13],
  [11, 15],
  [13, 19],
  [13, 21],
  [13, 23],
  [13, 25]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [13, 27],
  [15, 19],
  [15, 21],
  [15, 23],
  [15, 25],
  [15, 27],
  [17, 21],
  [17, 23],
  [17, 27],
  [19, 21],
  [19, 23],
  [19, 27],
  [21, 23],
  [21, 27],
  [23, 27],
  [85, 87],
  [85, 97],
  [85, 99],
  [85, 101],
  [85, 103]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [85, 105],
  [85, 107],
  [87, 95],
  [87, 103],
  [87, 105],
  [87, 109],
  [95, 97],
  [95, 99],
  [95, 101],
  [95, 103],
  [95, 105],
  [95, 107],
  [97, 109],
  [99, 103],
  [99, 105],
  [99, 109],
  [101, 103],
  [101, 105],
  [101, 109],
  [103, 105]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [103, 109],
  [105, 109],
  [107, 109],
  [113, 115],
  [113, 117],
  [113, 125],
  [113, 127],
  [113, 129],
  [113, 131],
  [113, 135],
  [113, 139],
  [115, 117],
  [115, 119],
  [115, 125],
  [115, 135],
  [115, 137],
  [117, 131],
  [117, 137],
  [117, 139],
  [119, 131]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [119, 139],
  [125, 131],
  [125, 137],
  [125, 139],
  [127, 137],
  [131, 135],
  [131, 137],
  [135, 137],
  [135, 139],
  [137, 139],
  [141, 143],
  [141, 153],
  [141, 155],
  [141, 159],
  [143, 147],
  [143, 149],
  [143, 153],
  [143, 161],
  [143, 163],
  [147, 153]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [147, 155],
  [147, 159],
  [149, 153],
  [149, 155],
  [149, 159],
  [153, 161],
  [153, 163],
  [155, 161],
  [155, 163],
  [159, 161],
  [159, 163],
  [253, 261],
  [253, 263],
  [253, 269],
  [253, 273],
  [253, 275],
  [253, 277],
  [261, 263],
  [261, 269],
  [261, 273]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [261, 277],
  [263, 269],
  [263, 273],
  [263, 275],
  [263, 277],
  [269, 277],
  [273, 277],
  [275, 277],
  [281, 283],
  [281, 285],
  [281, 293],
  [281, 295],
  [281, 297],
  [281, 299],
  [283, 305],
  [285, 297],
  [285, 299],
  [285, 305],
  [285, 307],
  [293, 297]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [293, 299],
  [293, 305],
  [293, 307],
  [295, 305],
  [297, 305],
  [299, 305],
  [309, 311],
  [309, 321],
  [309, 323],
  [309, 327],
  [309, 333],
  [311, 315],
  [311, 333],
  [315, 321],
  [315, 323],
  [315, 327],
  [315, 333],
  [321, 333],
  [323, 333],
  [325, 333]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [327, 333],
  [339, 343],
  [339, 345],
  [339, 357],
  [339, 359],
  [343, 349],
  [343, 351],
  [343, 353],
  [343, 355],
  [345, 349],
  [345, 351],
  [345, 353],
  [345, 355],
  [349, 351],
  [349, 353],
  [349, 357],
  [349, 359],
  [351, 357],
  [351, 359],
  [353, 357]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [353, 359],
  [355, 357],
  [355, 359],
  [342, 344, 348, 350, 352, 356, 358],
  [140, 146, 148, 152, 160, 162],
  [4, 8, 12, 14, 16, 18, 20, 22],
  [4, 12, 14, 16, 22, 84, 94, 102, 104, 108],
  [4, 8, 12, 14, 20, 22],
  [4, 12, 14, 16, 18, 20, 22, 84, 94, 108],
  [4, 12, 14, 16, 18, 22, 84, 94, 104, 108],
  [4, 8, 12, 14, 16, 22, 112, 130, 136, 138],
  [86, 98, 100, 102, 112, 116, 118, 124, 134, 136],
  [140, 146, 148, 160, 162],
  [252, 260, 268, 272, 274, 310, 320, 322, 326, 332],
  [252, 260, 262, 276],
  [252, 260, 272, 276, 282, 284, 292, 294, 296, 298],
  [252, 260, 272, 274, 276, 310, 320, 322, 324, 326],
  [142, 152, 154, 158, 160, 162, 252, 260, 262, 268],
  [252, 262, 276],
  [86, 96, 98, 100, 102, 104, 106, 308, 314, 332]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [342, 344, 348, 356, 358],
  [8, 10, 18, 20, 22, 24, 26, 348, 350, 352],
  [260, 262, 272, 274, 276, 338, 348, 350, 352, 354],
  [342, 344, 356, 358],
  [4, 8, 12, 14, 20, 280, 296, 298, 304, 306],
  [114, 116, 124, 126, 128, 130, 134, 136, 252, 260],
  [114, 116, 124, 126, 130, 134, 252, 260, 268, 276],
  [142, 152, 154, 158, 252, 260, 262, 268, 272, 274],
  [8, 14, 16, 18, 20, 26, 280, 284, 292, 304],
  [353],
  [343, 274, 276, 260, 262, 272],
  [351],
  [333, 252, 276],
  [309, 252, 276],
  [315, 272, 274, 252, 260, 268],
  [109, 332, 308, 314],
  [139, 86, 102, 98, 100],
  [115, 86, 102, 98, 100],
  [5, 348],
  [27]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [13, 348],
  [348, 22, 20, 8],
  [349],
  [99, 20, 22],
  [273],
  [101, 22, 20],
  [297, 18, 14, 20, 16, 8],
  [281, 276, 252],
  [87, 22, 18, 14, 16],
  [103, 22, 18, 14, 16],
  [135, 14, 8, 16, 22],
  [112, 136, 102, 98, 100, 86, 14, 8, 16, 22],
  [136, 102, 260, 252, 98, 100, 86, 14, 8, 16, 22],
  [137, 276, 252],
  [285, 20, 8, 14],
  [304, 298, 14, 16, 18, 280, 8, 20],
  [298, 16, 276, 14, 252, 18, 8, 20],
  [23, 276, 252],
  [8, 22, 108, 260, 252, 98, 136],
  [95, 22, 20, 332, 308, 314]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [276, 98, 308, 252],
  [162, 160, 158, 262, 252, 260, 268, 146, 148],
  [162, 160, 262, 252, 260, 268, 146, 148],
  [163, 262, 252, 260, 268, 274],
  [147, 262, 252, 260, 268, 274],
  [143],
  [269],
  [161, 252, 262],
  [252, 262],
  [355, 276],
  [262],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 120 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 80 then rowsAtPart3[i-60]?.getD [] else (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []))) else (if i < 180 then (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])) else (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD []))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 4),
  (1, 0, 2, 5),
  (1, 0, 2, 9),
  (1, 0, 2, 10),
  (1, 0, 2, 11),
  (1, 0, 2, 12),
  (1, 0, 2, 13),
  (1, 0, 4, 6),
  (1, 0, 4, 7),
  (1, 0, 4, 8),
  (1, 0, 4, 9),
  (1, 0, 4, 10),
  (1, 0, 4, 11),
  (1, 0, 4, 13),
  (1, 0, 5, 6),
  (1, 0, 5, 7),
  (1, 0, 6, 9),
  (1, 0, 6, 10),
  (1, 0, 6, 11),
  (1, 0, 6, 12)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 6, 13),
  (1, 0, 7, 9),
  (1, 0, 7, 10),
  (1, 0, 7, 11),
  (1, 0, 7, 12),
  (1, 0, 7, 13),
  (1, 0, 8, 10),
  (1, 0, 8, 11),
  (1, 0, 8, 13),
  (1, 0, 9, 10),
  (1, 0, 9, 11),
  (1, 0, 9, 13),
  (1, 0, 10, 11),
  (1, 0, 10, 13),
  (1, 0, 11, 13),
  (1, 3, 0, 1),
  (1, 3, 0, 6),
  (1, 3, 0, 7),
  (1, 3, 0, 8),
  (1, 3, 0, 9)
]

def keysAtPart2 : Array (Key) := #[
  (1, 3, 0, 10),
  (1, 3, 0, 11),
  (1, 3, 1, 5),
  (1, 3, 1, 9),
  (1, 3, 1, 10),
  (1, 3, 1, 12),
  (1, 3, 5, 6),
  (1, 3, 5, 7),
  (1, 3, 5, 8),
  (1, 3, 5, 9),
  (1, 3, 5, 10),
  (1, 3, 5, 11),
  (1, 3, 6, 12),
  (1, 3, 7, 9),
  (1, 3, 7, 10),
  (1, 3, 7, 12),
  (1, 3, 8, 9),
  (1, 3, 8, 10),
  (1, 3, 8, 12),
  (1, 3, 9, 10)
]

def keysAtPart3 : Array (Key) := #[
  (1, 3, 9, 12),
  (1, 3, 10, 12),
  (1, 3, 11, 12),
  (1, 4, 0, 1),
  (1, 4, 0, 2),
  (1, 4, 0, 6),
  (1, 4, 0, 7),
  (1, 4, 0, 8),
  (1, 4, 0, 9),
  (1, 4, 0, 11),
  (1, 4, 0, 13),
  (1, 4, 1, 2),
  (1, 4, 1, 3),
  (1, 4, 1, 6),
  (1, 4, 1, 11),
  (1, 4, 1, 12),
  (1, 4, 2, 9),
  (1, 4, 2, 12),
  (1, 4, 2, 13),
  (1, 4, 3, 9)
]

def keysAtPart4 : Array (Key) := #[
  (1, 4, 3, 13),
  (1, 4, 6, 9),
  (1, 4, 6, 12),
  (1, 4, 6, 13),
  (1, 4, 7, 12),
  (1, 4, 9, 11),
  (1, 4, 9, 12),
  (1, 4, 11, 12),
  (1, 4, 11, 13),
  (1, 4, 12, 13),
  (1, 5, 0, 1),
  (1, 5, 0, 6),
  (1, 5, 0, 7),
  (1, 5, 0, 9),
  (1, 5, 1, 3),
  (1, 5, 1, 4),
  (1, 5, 1, 6),
  (1, 5, 1, 10),
  (1, 5, 1, 11),
  (1, 5, 3, 6)
]

def keysAtPart5 : Array (Key) := #[
  (1, 5, 3, 7),
  (1, 5, 3, 9),
  (1, 5, 4, 6),
  (1, 5, 4, 7),
  (1, 5, 4, 9),
  (1, 5, 6, 10),
  (1, 5, 6, 11),
  (1, 5, 7, 10),
  (1, 5, 7, 11),
  (1, 5, 9, 10),
  (1, 5, 9, 11),
  (1, 9, 0, 4),
  (1, 9, 0, 5),
  (1, 9, 0, 8),
  (1, 9, 0, 10),
  (1, 9, 0, 11),
  (1, 9, 0, 12),
  (1, 9, 4, 5),
  (1, 9, 4, 8),
  (1, 9, 4, 10)
]

def keysAtPart6 : Array (Key) := #[
  (1, 9, 4, 12),
  (1, 9, 5, 8),
  (1, 9, 5, 10),
  (1, 9, 5, 11),
  (1, 9, 5, 12),
  (1, 9, 8, 12),
  (1, 9, 10, 12),
  (1, 9, 11, 12),
  (1, 10, 0, 1),
  (1, 10, 0, 2),
  (1, 10, 0, 6),
  (1, 10, 0, 7),
  (1, 10, 0, 8),
  (1, 10, 0, 9),
  (1, 10, 1, 12),
  (1, 10, 2, 8),
  (1, 10, 2, 9),
  (1, 10, 2, 12),
  (1, 10, 2, 13),
  (1, 10, 6, 8)
]

def keysAtPart7 : Array (Key) := #[
  (1, 10, 6, 9),
  (1, 10, 6, 12),
  (1, 10, 6, 13),
  (1, 10, 7, 12),
  (1, 10, 8, 12),
  (1, 10, 9, 12),
  (1, 11, 0, 1),
  (1, 11, 0, 6),
  (1, 11, 0, 7),
  (1, 11, 0, 9),
  (1, 11, 0, 12),
  (1, 11, 1, 3),
  (1, 11, 1, 12),
  (1, 11, 3, 6),
  (1, 11, 3, 7),
  (1, 11, 3, 9),
  (1, 11, 3, 12),
  (1, 11, 6, 12),
  (1, 11, 7, 12),
  (1, 11, 8, 12)
]

def keysAtPart8 : Array (Key) := #[
  (1, 11, 9, 12),
  (1, 12, 1, 3),
  (1, 12, 1, 4),
  (1, 12, 1, 10),
  (1, 12, 1, 11),
  (1, 12, 3, 6),
  (1, 12, 3, 7),
  (1, 12, 3, 8),
  (1, 12, 3, 9),
  (1, 12, 4, 6),
  (1, 12, 4, 7),
  (1, 12, 4, 8),
  (1, 12, 4, 9),
  (1, 12, 6, 7),
  (1, 12, 6, 8),
  (1, 12, 6, 10),
  (1, 12, 6, 11),
  (1, 12, 7, 10),
  (1, 12, 7, 11),
  (1, 12, 8, 10)
]

def keysAtPart9 : Array (Key) := #[
  (1, 12, 8, 11),
  (1, 12, 9, 10),
  (1, 12, 9, 11),
  (2, 3549, 0, 0),
  (2, 7261, 0, 0),
  (2, 4062, 0, 0),
  (2, 2510, 0, 0),
  (2, 3294, 0, 0),
  (2, 4046, 0, 0),
  (2, 3022, 0, 0),
  (2, 2526, 0, 0),
  (2, 7277, 0, 0),
  (2, 7197, 0, 0),
  (2, 4838, 0, 0),
  (2, 4038, 0, 0),
  (2, 3046, 0, 0),
  (2, 998, 0, 0),
  (2, 7878, 0, 0),
  (2, 4054, 0, 0),
  (2, 4141, 0, 0)
]

def keysAtPart10 : Array (Key) := #[
  (2, 3165, 0, 0),
  (2, 453, 0, 0),
  (2, 967, 0, 0),
  (2, 3101, 0, 0),
  (2, 1246, 0, 0),
  (2, 8166, 0, 0),
  (2, 3814, 0, 0),
  (2, 4806, 0, 0),
  (2, 6245, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 160 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0))) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(167, 343), (171, 345), (174, 349), (179, 357), (180, 359), (200, 0)],
  [(209, 353), (161, 339), (165, 349), (166, 351), (168, 355), (202, 0)],
  [(166, 343), (170, 345), (173, 349), (177, 357), (178, 359), (200, 0)],
  [(152, 311), (157, 321), (158, 323), (159, 325), (160, 327), (198, 262), (117, 261), (122, 273), (123, 275), (196, 0)],
  [(146, 311), (147, 321), (148, 323), (149, 327), (150, 333), (198, 262), (117, 261), (121, 269), (122, 273), (123, 275), (193, 0)],
  [(151, 311), (153, 321), (154, 323), (155, 327), (156, 333), (193, 0)],
  [(45, 87), (52, 97), (55, 99), (58, 101), (60, 103), (61, 105), (62, 107), (199, 0)],
  [(70, 113), (78, 117), (80, 119), (83, 125), (88, 135), (89, 137), (191, 0)],
  [(63, 113), (71, 117), (72, 119), (73, 125), (74, 135), (75, 137), (191, 0)],
  [(209, 353), (211, 351), (0, 9), (1, 11), (2, 19), (3, 21), (4, 23), (5, 25), (6, 27), (201, 0)],
  [(6, 5), (13, 9), (20, 13), (25, 15), (28, 17), (31, 19), (33, 21), (34, 23), (185, 0)],
  [(209, 353), (211, 351), (219, 27), (7, 9), (14, 11), (16, 19), (17, 21), (18, 23), (19, 25), (201, 0)],
  [(209, 353), (211, 351), (219, 27), (218, 5), (220, 13), (187, 14), (15, 11), (21, 19), (24, 25), (201, 0)],
  [(165, 343), (169, 345), (175, 357), (176, 359), (203, 0)],
  [(222, 349), (37, 85), (47, 95), (53, 103), (54, 105), (55, 109), (218, 5), (220, 13), (221, 8), (8, 15), (9, 17), (186, 0)],
  [(114, 253), (119, 261), (122, 263), (126, 277), (194, 0)],
  [(222, 349), (38, 85), (48, 95), (56, 103), (57, 105), (58, 109), (218, 5), (220, 13), (221, 8), (8, 15), (9, 17), (186, 0)],
  [(219, 27), (132, 281), (135, 285), (139, 293), (144, 305), (208, 0)],
  [(224, 273), (128, 283), (129, 285), (130, 293), (131, 295), (132, 297), (133, 299), (198, 262), (195, 260), (117, 0)],
  [(222, 349), (35, 85), (42, 95), (43, 103), (44, 105), (45, 109), (218, 5), (220, 13), (186, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(222, 349), (39, 85), (49, 95), (59, 105), (60, 109), (218, 5), (220, 13), (189, 0)],
  [(222, 349), (69, 113), (85, 131), (87, 137), (88, 139), (218, 5), (220, 13), (190, 0)],
  [(222, 349), (216, 139), (230, 135), (218, 5), (220, 13), (190, 130), (76, 117), (79, 119), (81, 125), (191, 0)],
  [(217, 115), (230, 135), (231, 112), (64, 117), (65, 125), (66, 127), (67, 129), (68, 131), (205, 0)],
  [(75, 115), (77, 117), (82, 125), (84, 127), (86, 131), (87, 135), (198, 262), (117, 261), (121, 269), (206, 0)],
  [(222, 349), (129, 281), (135, 297), (136, 299), (137, 305), (138, 307), (218, 5), (220, 13), (204, 0)],
  [(219, 27), (222, 349), (226, 297), (234, 285), (218, 5), (220, 13), (208, 292), (204, 306), (142, 0)],
  [(224, 273), (198, 262), (227, 281), (226, 297), (234, 285), (117, 261), (235, 304), (134, 283), (141, 293), (143, 295), (195, 0)],
  [(219, 27), (12, 9), (23, 15), (27, 17), (30, 19), (32, 21), (227, 281), (234, 285), (236, 298), (140, 293), (145, 305), (208, 0)],
  [(222, 349), (218, 5), (220, 13), (221, 20), (22, 15), (26, 17), (29, 19), (228, 87), (229, 103), (232, 100), (38, 85), (48, 95), (57, 105), (186, 0)],
  [(42, 87), (46, 97), (47, 99), (48, 101), (49, 103), (50, 105), (51, 107), (199, 0)],
  [(222, 349), (224, 273), (198, 262), (212, 333), (233, 137), (237, 23), (218, 5), (220, 13), (117, 261), (121, 269), (123, 275), (214, 315), (215, 109), (238, 8), (8, 15), (9, 17), (10, 19), (11, 21), (228, 87), (229, 103), (225, 101), (239, 95), (188, 84), (36, 97), (40, 105), (41, 107), (199, 0)],
  [(192, 140), (90, 143), (91, 153), (92, 155), (197, 0)],
  [(192, 140), (241, 158), (93, 0)],
  [(224, 273), (98, 143), (106, 153), (108, 155), (110, 159), (207, 0)],
  [(224, 273), (94, 143), (99, 153), (100, 155), (101, 159), (207, 0)],
  [(90, 141), (94, 147), (95, 149), (96, 153), (97, 161), (98, 163), (184, 0)],
  [(113, 253), (118, 261), (121, 263), (125, 277), (194, 0)],
  [(224, 273), (245, 143), (246, 269), (105, 153), (107, 155), (109, 159), (198, 276), (120, 261), (127, 275), (207, 0)],
  [(245, 143), (246, 269), (198, 276), (247, 161), (120, 261), (127, 275), (243, 163), (244, 147), (242, 148), (102, 153), (103, 155), (104, 159), (197, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(209, 353), (211, 351), (222, 349), (168, 343), (172, 345), (181, 357), (182, 359), (183, 0)],
  [(209, 353), (211, 351), (222, 349), (224, 273), (248, 252), (111, 261), (115, 275), (116, 277), (210, 343), (249, 355), (202, 338), (162, 345), (163, 357), (164, 359), (183, 0)],
  [(222, 349), (224, 273), (246, 269), (250, 262), (218, 5), (220, 13), (112, 253), (117, 261), (123, 275), (124, 277), (214, 315), (212, 333), (213, 309), (237, 23), (215, 109), (240, 98), (37, 85), (47, 95), (53, 103), (54, 105), (223, 20), (22, 15), (26, 17), (186, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 229 then hintsAtPart0[i-209]?.getD [] else (if i < 249 then hintsAtPart1[i-229]?.getD [] else hintsAtPart2[i-249]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (209+i)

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
theorem allSeedsChunk208 : (List.range' 208 1).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 209) : testSeed i = true := by
  have partition : List.range 209 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 1) := by decide +kernel
  have all : (List.range 209).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208]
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
theorem allRupChunk36 : (List.range' 36 7).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 43) : testRup i = true := by
  have partition : List.range 43 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 7) := by decide +kernel
  have all : (List.range 43).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 209 251 allSeeds
  · intro j lo hi
    have check := allRup (j-209) (by omega)
    have e : 209+(j-209) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29962_aux

theorem PEqualNP.Outside.L_lib_29962 :
    let N : List (List ℕ) := [[1, 3], [3, 9], [0, 6], [4, 13], [5, 10], [2, 12], [0, 7], [1, 8], [0, 1], [3, 13], [5, 11], [2, 5], [0, 2], [4, 5]]
    ∀ M : List (List ℕ), M.length = 14 →
      (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29962_aux.verified M hM
