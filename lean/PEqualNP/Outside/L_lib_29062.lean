import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29062_aux
def base : List (List ℕ) := [[7, 8, 9], [2, 3], [10, 11], [12, 13], [5, 14], [6, 15], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4, 11], [3, 4], [4, 5, 13], [4, 5], [5, 6], [0, 6]]
def n : ℕ := 16
def s : ℕ := 4
def t : ℕ := 10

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
  [33, 49],
  [33, 51],
  [33, 53],
  [33, 55],
  [33, 59],
  [41, 53],
  [43, 49],
  [43, 51],
  [43, 53],
  [43, 55],
  [43, 59],
  [47, 49],
  [47, 51],
  [47, 53],
  [47, 55],
  [47, 59],
  [49, 57],
  [49, 63],
  [51, 57],
  [51, 63]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [53, 57],
  [53, 59],
  [53, 63],
  [55, 57],
  [55, 63],
  [57, 59],
  [59, 63],
  [65, 67],
  [65, 77],
  [65, 81],
  [65, 91],
  [67, 71],
  [67, 75],
  [67, 79],
  [67, 83],
  [67, 89],
  [67, 93],
  [67, 95],
  [71, 77],
  [71, 81]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [71, 83],
  [71, 93],
  [75, 77],
  [75, 81],
  [75, 83],
  [77, 79],
  [77, 83],
  [77, 89],
  [77, 93],
  [77, 95],
  [79, 81],
  [79, 83],
  [79, 91],
  [79, 93],
  [81, 83],
  [81, 89],
  [81, 93],
  [81, 95],
  [83, 89],
  [83, 91]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [91, 93],
  [91, 95],
  [161, 163],
  [161, 167],
  [161, 181],
  [161, 187],
  [163, 165],
  [163, 169],
  [163, 179],
  [163, 183],
  [163, 185],
  [163, 189],
  [165, 167],
  [165, 181],
  [165, 187],
  [167, 169],
  [167, 179],
  [167, 183],
  [167, 185],
  [167, 189]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [169, 181],
  [169, 187],
  [175, 181],
  [177, 181],
  [179, 187],
  [181, 183],
  [181, 189],
  [183, 187],
  [185, 187],
  [187, 189],
  [295, 297],
  [295, 301],
  [295, 311],
  [295, 317],
  [297, 299],
  [297, 303],
  [297, 305],
  [297, 309],
  [297, 311],
  [297, 315]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [297, 319],
  [299, 301],
  [299, 311],
  [299, 317],
  [301, 303],
  [301, 305],
  [301, 309],
  [301, 311],
  [301, 315],
  [301, 319],
  [303, 305],
  [303, 311],
  [303, 313],
  [303, 317],
  [305, 311],
  [305, 315],
  [305, 317],
  [309, 311],
  [309, 313],
  [309, 317]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [311, 315],
  [311, 317],
  [311, 319],
  [313, 315],
  [315, 317],
  [317, 319],
  [353, 355],
  [353, 365],
  [353, 369],
  [353, 377],
  [353, 381],
  [355, 357],
  [355, 363],
  [355, 367],
  [355, 377],
  [355, 379],
  [355, 383],
  [357, 365],
  [357, 367],
  [357, 369]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [357, 377],
  [357, 381],
  [363, 365],
  [363, 367],
  [363, 369],
  [363, 381],
  [365, 367],
  [365, 377],
  [365, 379],
  [365, 383],
  [367, 369],
  [367, 371],
  [367, 377],
  [367, 379],
  [367, 381],
  [369, 377],
  [369, 379],
  [369, 383],
  [371, 377],
  [377, 379]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [377, 381],
  [377, 383],
  [379, 381],
  [381, 383],
  [417, 435],
  [417, 439],
  [417, 441],
  [417, 445],
  [417, 447],
  [419, 439],
  [421, 429],
  [421, 435],
  [421, 439],
  [421, 441],
  [421, 445],
  [421, 447],
  [429, 439],
  [429, 441],
  [431, 435],
  [431, 439]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [431, 441],
  [431, 445],
  [431, 447],
  [433, 447],
  [435, 439],
  [435, 447],
  [439, 441],
  [439, 445],
  [439, 447],
  [441, 445],
  [441, 447],
  [445, 447],
  [483, 485],
  [483, 489],
  [483, 497],
  [483, 499],
  [483, 503],
  [483, 505],
  [483, 509],
  [485, 489]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [485, 495],
  [485, 499],
  [485, 503],
  [485, 505],
  [485, 507],
  [485, 509],
  [487, 489],
  [487, 503],
  [487, 505],
  [487, 509],
  [489, 495],
  [489, 497],
  [489, 499],
  [489, 501],
  [489, 503],
  [489, 507],
  [495, 497],
  [495, 499],
  [495, 503],
  [495, 505]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [495, 509],
  [497, 499],
  [497, 503],
  [497, 505],
  [497, 507],
  [497, 509],
  [499, 503],
  [499, 505],
  [499, 507],
  [499, 509],
  [501, 503],
  [501, 505],
  [501, 509],
  [503, 505],
  [503, 507],
  [503, 509],
  [505, 507],
  [507, 509],
  [296, 300, 304, 310, 312, 316],
  [484, 488, 496, 498, 502, 504, 508]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [354, 362, 364, 368, 370, 376, 378, 380],
  [160, 164, 168, 174, 176, 182, 186, 188],
  [416, 420, 428, 430, 438, 444, 446],
  [416, 420, 430, 438, 440, 446],
  [354, 364, 368, 370, 378, 380],
  [162, 166, 180, 186, 416, 420, 430, 432, 434, 438, 440, 444],
  [294, 300, 304, 308, 314, 316, 416, 430, 434, 438, 440, 446],
  [296, 300, 304, 310, 314, 316],
  [296, 300, 310, 314, 316],
  [66, 70, 76, 80, 82, 90, 92, 416, 420, 430, 440, 446],
  [42, 48, 50, 52, 54, 56, 62, 482, 488, 494, 506, 508],
  [64, 70, 74, 78, 82, 88, 94, 296, 300, 304, 314, 316],
  [440, 444, 446, 482, 484, 486, 494, 496, 498, 500, 502, 506],
  [484, 488, 496, 502, 504, 508],
  [484, 488, 494, 498, 502, 504, 508],
  [48, 50, 52, 54, 58, 416, 418, 428, 430, 440, 444, 446],
  [32, 42, 46, 52, 56, 62],
  [160, 164, 168, 178, 182, 184, 188],
  [294, 298, 302, 304, 308, 314, 318, 488, 498, 502, 504, 508],
  [354, 364, 368, 378, 380]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [354, 364, 366, 368, 376, 380],
  [294, 302, 304, 308, 310, 314, 416, 428, 434, 440, 444, 446],
  [438, 440, 444, 446, 482, 484, 486, 494, 496, 498, 500, 506],
  [66, 70, 76, 78, 80, 90, 416, 420, 434, 440, 444, 446],
  [32, 40, 42, 46, 56, 58, 62, 66, 76, 80, 82, 92, 352, 356, 362, 366, 376, 378, 382],
  [303],
  [485, 308, 304, 314, 318, 294, 298],
  [488, 508, 504, 502, 304, 308, 314, 318, 294, 298],
  [444, 446, 484, 482, 486, 494, 496, 498, 500, 502, 506],
  [446, 482, 484, 486, 494, 496, 498, 500, 502, 506],
  [163],
  [165, 444, 416, 420, 430, 432, 434, 438, 440],
  [167],
  [438, 440, 180, 430, 420, 416, 186, 444],
  [495],
  [509, 446, 440, 444],
  [507],
  [186, 434, 438, 430, 420, 416, 432, 440, 444],
  [447],
  [489]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [483],
  [505],
  [496, 502, 484],
  [502, 484],
  [314, 304, 428, 310, 308, 434, 440, 444, 416],
  [304, 310, 428, 308, 434, 440, 444, 416],
  [67, 78, 70, 74, 88, 296, 300, 304, 314, 316],
  [78, 80, 70, 88, 296, 300, 304, 314, 316, 74, 90, 416, 420, 434, 440, 444],
  [80, 70, 90, 416, 420, 430, 440, 88, 296, 300, 304, 314, 316, 74, 434, 444],
  [63, 440, 444, 430, 416, 418, 428],
  [357],
  [53, 352, 58, 66, 76, 80, 82, 92, 62, 362, 366, 376, 378, 382],
  [33, 52, 50, 58, 416, 418, 428, 430, 440, 444],
  [57, 52, 50, 58, 416, 418, 428, 430, 440, 444],
  [43, 52, 50, 58, 416, 418, 428, 430, 440, 444],
  [52, 50, 58, 416, 418, 428, 430, 440, 444],
  [367],
  [305],
  [444, 440, 308, 310, 484],
  [441]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [435],
  [310, 428, 444, 416],
  [93, 316, 444, 296, 314, 300, 416, 420, 430],
  [58, 352, 76, 80, 82, 66, 362, 376, 378, 382, 416, 428, 444],
  [59],
  [438, 430, 416, 444],
  [353],
  [81, 430, 416, 444],
  [383],
  [67, 296, 300, 314, 316],
  [70, 88, 74, 416, 430, 444],
  [378, 376, 80, 82, 76, 416, 428, 444],
  [376, 82, 80, 76, 416, 428, 444],
  [377],
  [445],
  [315],
  [311, 485],
  [301, 485],
  [309],
  [297, 485]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [310, 300],
  [77, 300],
  [300],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD []))) else (if i < 240 then (if i < 200 then (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD []) else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD [])) else (if i < 280 then (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []) else (if i < 300 then rowsAtPart14[i-280]?.getD [] else (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 0, 10),
  (1, 1, 0, 11),
  (1, 1, 0, 13),
  (1, 1, 4, 10),
  (1, 1, 5, 8),
  (1, 1, 5, 9),
  (1, 1, 5, 10),
  (1, 1, 5, 11),
  (1, 1, 5, 13),
  (1, 1, 7, 8),
  (1, 1, 7, 9),
  (1, 1, 7, 10),
  (1, 1, 7, 11),
  (1, 1, 7, 13),
  (1, 1, 8, 12),
  (1, 1, 8, 15),
  (1, 1, 9, 12),
  (1, 1, 9, 15)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 10, 12),
  (1, 1, 10, 13),
  (1, 1, 10, 15),
  (1, 1, 11, 12),
  (1, 1, 11, 15),
  (1, 1, 12, 13),
  (1, 1, 13, 15),
  (1, 2, 0, 1),
  (1, 2, 0, 6),
  (1, 2, 0, 8),
  (1, 2, 0, 13),
  (1, 2, 1, 3),
  (1, 2, 1, 5),
  (1, 2, 1, 7),
  (1, 2, 1, 9),
  (1, 2, 1, 12),
  (1, 2, 1, 14),
  (1, 2, 1, 15),
  (1, 2, 3, 6),
  (1, 2, 3, 8)
]

def keysAtPart2 : Array (Key) := #[
  (1, 2, 3, 9),
  (1, 2, 3, 14),
  (1, 2, 5, 6),
  (1, 2, 5, 8),
  (1, 2, 5, 9),
  (1, 2, 6, 7),
  (1, 2, 6, 9),
  (1, 2, 6, 12),
  (1, 2, 6, 14),
  (1, 2, 6, 15),
  (1, 2, 7, 8),
  (1, 2, 7, 9),
  (1, 2, 7, 13),
  (1, 2, 7, 14),
  (1, 2, 8, 9),
  (1, 2, 8, 12),
  (1, 2, 8, 14),
  (1, 2, 8, 15),
  (1, 2, 9, 12),
  (1, 2, 9, 13)
]

def keysAtPart3 : Array (Key) := #[
  (1, 2, 13, 14),
  (1, 2, 13, 15),
  (1, 5, 0, 1),
  (1, 5, 0, 3),
  (1, 5, 0, 10),
  (1, 5, 0, 13),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 9),
  (1, 5, 1, 11),
  (1, 5, 1, 12),
  (1, 5, 1, 14),
  (1, 5, 2, 3),
  (1, 5, 2, 10),
  (1, 5, 2, 13),
  (1, 5, 3, 4),
  (1, 5, 3, 9),
  (1, 5, 3, 11),
  (1, 5, 3, 12),
  (1, 5, 3, 14)
]

def keysAtPart4 : Array (Key) := #[
  (1, 5, 4, 10),
  (1, 5, 4, 13),
  (1, 5, 7, 10),
  (1, 5, 8, 10),
  (1, 5, 9, 13),
  (1, 5, 10, 11),
  (1, 5, 10, 14),
  (1, 5, 11, 13),
  (1, 5, 12, 13),
  (1, 5, 13, 14),
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 11),
  (1, 9, 3, 14),
  (1, 9, 4, 5),
  (1, 9, 4, 7),
  (1, 9, 4, 8),
  (1, 9, 4, 10),
  (1, 9, 4, 11),
  (1, 9, 4, 13)
]

def keysAtPart5 : Array (Key) := #[
  (1, 9, 4, 15),
  (1, 9, 5, 6),
  (1, 9, 5, 11),
  (1, 9, 5, 14),
  (1, 9, 6, 7),
  (1, 9, 6, 8),
  (1, 9, 6, 10),
  (1, 9, 6, 11),
  (1, 9, 6, 13),
  (1, 9, 6, 15),
  (1, 9, 7, 8),
  (1, 9, 7, 11),
  (1, 9, 7, 12),
  (1, 9, 7, 14),
  (1, 9, 8, 11),
  (1, 9, 8, 13),
  (1, 9, 8, 14),
  (1, 9, 10, 11),
  (1, 9, 10, 12),
  (1, 9, 10, 14)
]

def keysAtPart6 : Array (Key) := #[
  (1, 9, 11, 13),
  (1, 9, 11, 14),
  (1, 9, 11, 15),
  (1, 9, 12, 13),
  (1, 9, 13, 14),
  (1, 9, 14, 15),
  (1, 11, 0, 1),
  (1, 11, 0, 6),
  (1, 11, 0, 8),
  (1, 11, 0, 12),
  (1, 11, 0, 14),
  (1, 11, 1, 2),
  (1, 11, 1, 5),
  (1, 11, 1, 7),
  (1, 11, 1, 12),
  (1, 11, 1, 13),
  (1, 11, 1, 15),
  (1, 11, 2, 6),
  (1, 11, 2, 7),
  (1, 11, 2, 8)
]

def keysAtPart7 : Array (Key) := #[
  (1, 11, 2, 12),
  (1, 11, 2, 14),
  (1, 11, 5, 6),
  (1, 11, 5, 7),
  (1, 11, 5, 8),
  (1, 11, 5, 14),
  (1, 11, 6, 7),
  (1, 11, 6, 12),
  (1, 11, 6, 13),
  (1, 11, 6, 15),
  (1, 11, 7, 8),
  (1, 11, 7, 9),
  (1, 11, 7, 12),
  (1, 11, 7, 13),
  (1, 11, 7, 14),
  (1, 11, 8, 12),
  (1, 11, 8, 13),
  (1, 11, 8, 15),
  (1, 11, 9, 12),
  (1, 11, 12, 13)
]

def keysAtPart8 : Array (Key) := #[
  (1, 11, 12, 14),
  (1, 11, 12, 15),
  (1, 11, 13, 14),
  (1, 11, 14, 15),
  (1, 13, 0, 9),
  (1, 13, 0, 11),
  (1, 13, 0, 12),
  (1, 13, 0, 14),
  (1, 13, 0, 15),
  (1, 13, 1, 11),
  (1, 13, 2, 6),
  (1, 13, 2, 9),
  (1, 13, 2, 11),
  (1, 13, 2, 12),
  (1, 13, 2, 14),
  (1, 13, 2, 15),
  (1, 13, 6, 11),
  (1, 13, 6, 12),
  (1, 13, 7, 9),
  (1, 13, 7, 11)
]

def keysAtPart9 : Array (Key) := #[
  (1, 13, 7, 12),
  (1, 13, 7, 14),
  (1, 13, 7, 15),
  (1, 13, 8, 15),
  (1, 13, 9, 11),
  (1, 13, 9, 15),
  (1, 13, 11, 12),
  (1, 13, 11, 14),
  (1, 13, 11, 15),
  (1, 13, 12, 14),
  (1, 13, 12, 15),
  (1, 13, 14, 15),
  (1, 15, 1, 2),
  (1, 15, 1, 4),
  (1, 15, 1, 8),
  (1, 15, 1, 9),
  (1, 15, 1, 11),
  (1, 15, 1, 12),
  (1, 15, 1, 14),
  (1, 15, 2, 4)
]

def keysAtPart10 : Array (Key) := #[
  (1, 15, 2, 7),
  (1, 15, 2, 9),
  (1, 15, 2, 11),
  (1, 15, 2, 12),
  (1, 15, 2, 13),
  (1, 15, 2, 14),
  (1, 15, 3, 4),
  (1, 15, 3, 11),
  (1, 15, 3, 12),
  (1, 15, 3, 14),
  (1, 15, 4, 7),
  (1, 15, 4, 8),
  (1, 15, 4, 9),
  (1, 15, 4, 10),
  (1, 15, 4, 11),
  (1, 15, 4, 13),
  (1, 15, 7, 8),
  (1, 15, 7, 9),
  (1, 15, 7, 11),
  (1, 15, 7, 12)
]

def keysAtPart11 : Array (Key) := #[
  (1, 15, 7, 14),
  (1, 15, 8, 9),
  (1, 15, 8, 11),
  (1, 15, 8, 12),
  (1, 15, 8, 13),
  (1, 15, 8, 14),
  (1, 15, 9, 11),
  (1, 15, 9, 12),
  (1, 15, 9, 13),
  (1, 15, 9, 14),
  (1, 15, 10, 11),
  (1, 15, 10, 12),
  (1, 15, 10, 14),
  (1, 15, 11, 12),
  (1, 15, 11, 13),
  (1, 15, 11, 14),
  (1, 15, 12, 13),
  (1, 15, 13, 14),
  (2, 22870, 0, 0),
  (2, 23381, 0, 0)
]

def keysAtPart12 : Array (Key) := #[
  (2, 29562, 0, 0),
  (2, 59861, 0, 0),
  (2, 51445, 0, 0),
  (2, 39093, 0, 0),
  (2, 25434, 0, 0),
  (2, 23477, 0, 0),
  (2, 39601, 0, 0),
  (2, 26966, 0, 0),
  (2, 26710, 0, 0),
  (2, 37045, 0, 0),
  (2, 24787, 0, 0),
  (2, 24918, 0, 0),
  (2, 53296, 0, 0),
  (2, 22869, 0, 0),
  (2, 23253, 0, 0),
  (2, 53491, 0, 0),
  (2, 27474, 0, 0),
  (2, 55893, 0, 0),
  (2, 23121, 0, 0),
  (2, 24922, 0, 0)
]

def keysAtPart13 : Array (Key) := #[
  (2, 20954, 0, 0),
  (2, 53873, 0, 0),
  (2, 55344, 0, 0),
  (2, 53813, 0, 0),
  (2, 45245, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 140 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 100 then (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)) else (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)))) else (if i < 200 then (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))) else (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(95, 297), (104, 301), (110, 305), (111, 311), (112, 313), (113, 317), (238, 0)],
  [(265, 303), (199, 489), (201, 499), (202, 503), (203, 505), (205, 509), (258, 0)],
  [(265, 303), (266, 485), (258, 498), (253, 496), (221, 0)],
  [(252, 440), (166, 417), (173, 421), (177, 429), (180, 431), (186, 439), (242, 0)],
  [(268, 444), (167, 417), (174, 421), (181, 431), (187, 439), (189, 441), (243, 0)],
  [(62, 161), (66, 165), (67, 169), (68, 179), (69, 183), (70, 185), (71, 189), (257, 0)],
  [(270, 163), (72, 167), (73, 181), (74, 187), (245, 0)],
  [(63, 161), (72, 165), (75, 169), (76, 179), (77, 183), (78, 185), (79, 189), (257, 0)],
  [(270, 163), (272, 167), (243, 446), (183, 433), (185, 435), (245, 0)],
  [(200, 485), (210, 489), (216, 497), (217, 499), (218, 503), (219, 505), (220, 509), (239, 0)],
  [(274, 495), (198, 483), (205, 485), (209, 487), (225, 497), (229, 499), (232, 501), (235, 503), (237, 507), (252, 0)],
  [(204, 485), (215, 489), (224, 497), (228, 499), (234, 503), (236, 505), (237, 509), (239, 0)],
  [(271, 165), (273, 180), (64, 161), (80, 169), (82, 175), (83, 177), (85, 183), (86, 189), (241, 0)],
  [(168, 417), (175, 421), (182, 431), (183, 433), (185, 435), (188, 439), (190, 441), (191, 445), (271, 165), (277, 186), (65, 161), (81, 169), (84, 179), (87, 183), (88, 185), (89, 189), (257, 0)],
  [(274, 495), (276, 507), (278, 447), (193, 483), (199, 485), (206, 487), (211, 497), (212, 499), (213, 501), (214, 503), (269, 0)],
  [(279, 489), (192, 485), (194, 497), (195, 499), (196, 503), (197, 505), (198, 509), (239, 0)],
  [(274, 495), (276, 507), (278, 447), (280, 483), (203, 485), (208, 487), (223, 497), (227, 499), (231, 501), (233, 503), (269, 0)],
  [(274, 495), (276, 507), (278, 447), (279, 489), (280, 483), (281, 505), (253, 508), (209, 487), (229, 499), (232, 501), (269, 0)],
  [(274, 495), (279, 489), (281, 505), (282, 496), (221, 499), (225, 509), (254, 0)],
  [(265, 303), (278, 447), (261, 294), (90, 297), (91, 301), (93, 317), (247, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(284, 314), (99, 297), (108, 301), (123, 313), (124, 317), (238, 0)],
  [(27, 65), (34, 83), (37, 95), (251, 0)],
  [(278, 447), (286, 67), (263, 76), (28, 65), (46, 83), (49, 95), (251, 0)],
  [(278, 447), (287, 78), (33, 67), (45, 77), (51, 83), (53, 93), (249, 0)],
  [(278, 447), (17, 49), (19, 51), (22, 53), (24, 55), (26, 59), (255, 0)],
  [(131, 355), (137, 365), (138, 367), (139, 369), (140, 377), (141, 381), (260, 0)],
  [(290, 357), (2, 33), (5, 41), (8, 43), (13, 47), (20, 57), (264, 0)],
  [(278, 447), (0, 49), (3, 55), (255, 0)],
  [(278, 447), (16, 49), (23, 55), (255, 0)],
  [(278, 447), (6, 49), (9, 55), (255, 0)],
  [(274, 495), (276, 507), (278, 447), (279, 489), (280, 483), (289, 63), (292, 33), (293, 57), (294, 43), (275, 509), (256, 46), (11, 49), (14, 55), (250, 0)],
  [(133, 355), (143, 363), (146, 365), (150, 369), (151, 371), (152, 377), (153, 379), (154, 381), (240, 0)],
  [(96, 297), (105, 301), (114, 311), (115, 315), (116, 317), (248, 0)],
  [(274, 495), (276, 507), (278, 447), (280, 483), (297, 305), (283, 502), (207, 487), (222, 497), (226, 499), (230, 501), (262, 438), (165, 417), (176, 429), (184, 435), (285, 0)],
  [(278, 447), (166, 417), (173, 421), (177, 429), (180, 431), (186, 439), (189, 445), (242, 0)],
  [(278, 447), (299, 441), (164, 417), (171, 421), (178, 431), (184, 439), (243, 0)],
  [(297, 305), (299, 441), (300, 435), (285, 308), (97, 297), (106, 301), (118, 313), (119, 317), (238, 0)],
  [(278, 447), (299, 441), (300, 435), (36, 67), (41, 71), (48, 77), (53, 79), (56, 81), (60, 91), (263, 0)],
  [(274, 495), (276, 507), (278, 447), (279, 489), (280, 483), (281, 505), (296, 367), (297, 305), (299, 441), (301, 310), (275, 509), (92, 295), (98, 297), (102, 299), (107, 301), (117, 309), (120, 315), (121, 317), (122, 319), (266, 485), (267, 502), (207, 487), (222, 497), (226, 499), (230, 501), (262, 438), (169, 419), (172, 421), (179, 431), (289, 63), (302, 93), (291, 53), (295, 50), (1, 33), (7, 43), (12, 47), (18, 57), (256, 0)],
  [(4, 33), (10, 43), (15, 47), (21, 53), (25, 57), (26, 63), (256, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(278, 447), (297, 305), (299, 441), (300, 435), (243, 420), (170, 429), (301, 310), (92, 295), (107, 301), (117, 309), (120, 315), (121, 317), (246, 0)],
  [(296, 367), (126, 355), (127, 365), (128, 369), (129, 377), (130, 381), (260, 0)],
  [(297, 305), (29, 65), (39, 71), (43, 75), (50, 79), (54, 83), (55, 89), (57, 95), (305, 438), (176, 429), (301, 310), (98, 297), (107, 301), (120, 315), (121, 317), (251, 0)],
  [(296, 367), (136, 355), (149, 365), (157, 369), (161, 377), (163, 381), (260, 0)],
  [(297, 305), (31, 71), (32, 75), (33, 79), (35, 89), (286, 0)],
  [(297, 305), (299, 441), (300, 435), (305, 438), (307, 81), (172, 421), (176, 429), (301, 310), (98, 297), (107, 301), (120, 315), (121, 317), (288, 90), (30, 65), (52, 79), (59, 83), (61, 95), (251, 0)],
  [(304, 59), (306, 353), (308, 383), (301, 310), (98, 297), (107, 301), (120, 315), (121, 317), (309, 67), (303, 362), (132, 355), (142, 365), (144, 369), (145, 381), (259, 0)],
  [(296, 367), (311, 378), (135, 355), (148, 365), (156, 369), (162, 381), (260, 0)],
  [(134, 355), (147, 365), (155, 369), (158, 371), (159, 379), (160, 381), (244, 0)],
  [(278, 447), (299, 441), (167, 417), (174, 421), (181, 431), (187, 439), (243, 0)],
  [(297, 305), (99, 297), (108, 301), (120, 311), (123, 313), (124, 317), (238, 0)],
  [(297, 305), (315, 315), (92, 295), (102, 299), (117, 309), (122, 319), (266, 0)],
  [(297, 305), (315, 315), (91, 295), (101, 299), (106, 309), (109, 319), (266, 0)],
  [(297, 305), (315, 315), (97, 297), (106, 301), (117, 311), (119, 317), (247, 0)],
  [(297, 305), (315, 315), (318, 309), (90, 295), (94, 299), (100, 319), (266, 0)],
  [(265, 303), (278, 447), (279, 489), (281, 505), (297, 305), (299, 441), (314, 445), (315, 315), (318, 309), (275, 509), (298, 484), (201, 499), (202, 503), (319, 297), (247, 316), (93, 295), (103, 299), (125, 319), (258, 0)],
  [(297, 305), (315, 315), (28, 65), (38, 71), (42, 75), (45, 79), (46, 83), (47, 89), (49, 95), (320, 310), (98, 297), (121, 317), (251, 0)],
  [(274, 495), (276, 507), (278, 447), (279, 489), (280, 483), (281, 505), (297, 305), (299, 441), (313, 377), (314, 445), (315, 315), (318, 309), (320, 310), (321, 77), (275, 509), (92, 295), (102, 299), (122, 319), (316, 485), (267, 502), (207, 487), (222, 497), (226, 499), (230, 501), (262, 438), (165, 417), (176, 429), (179, 431), (307, 81), (312, 82), (40, 71), (44, 75), (58, 89), (310, 0)],
  [(299, 441), (314, 445), (318, 309), (322, 300), (107, 311), (317, 485), (298, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 285 then hintsAtPart0[i-265]?.getD [] else (if i < 305 then hintsAtPart1[i-285]?.getD [] else hintsAtPart2[i-305]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (265+i)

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
theorem allSeedsChunk256 : (List.range' 256 9).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 265) : testSeed i = true := by
  have partition : List.range 265 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 9) := by decide +kernel
  have all : (List.range 265).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256]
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
theorem allRupChunk48 : (List.range' 48 11).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 59) : testRup i = true := by
  have partition : List.range 59 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 11) := by decide +kernel
  have all : (List.range 59).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 265 323 allSeeds
  · intro j lo hi
    have check := allRup (j-265) (by omega)
    have e : 265+(j-265) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29062_aux

theorem PEqualNP.Outside.L_lib_29062 :
    let N : List (List ℕ) := [[7, 8, 9], [2, 3], [10, 11], [12, 13], [5, 14], [6, 15], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4, 11], [3, 4], [4, 5, 13], [4, 5], [5, 6], [0, 6]]
    ∀ M : List (List ℕ), M.length = 16 →
      (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 10 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29062_aux.verified M hM
