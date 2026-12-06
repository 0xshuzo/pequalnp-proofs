import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30022_aux
def base : List (List ℕ) := [[7, 8, 9], [2, 3], [3, 10], [4, 11], [12, 13], [6, 14], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5], [5, 6, 13], [5, 6], [0, 6], [0, 1]]
def n : ℕ := 16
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
  [33, 41],
  [33, 47],
  [33, 49],
  [33, 53],
  [33, 55],
  [41, 43],
  [41, 47],
  [41, 49],
  [41, 53],
  [41, 61],
  [43, 47],
  [43, 49],
  [43, 53],
  [43, 55],
  [47, 49],
  [47, 51],
  [47, 53],
  [47, 55],
  [47, 57],
  [47, 61]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [49, 51],
  [49, 53],
  [49, 55],
  [49, 57],
  [49, 61],
  [51, 53],
  [51, 55],
  [53, 55],
  [53, 57],
  [53, 61],
  [55, 57],
  [55, 61],
  [97, 99],
  [97, 109],
  [97, 123],
  [97, 127],
  [99, 101],
  [99, 107],
  [99, 111],
  [99, 113]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [99, 115],
  [99, 117],
  [99, 121],
  [99, 125],
  [101, 109],
  [101, 123],
  [101, 127],
  [107, 109],
  [107, 123],
  [107, 127],
  [109, 111],
  [109, 113],
  [109, 115],
  [109, 117],
  [109, 121],
  [109, 125],
  [111, 123],
  [111, 127],
  [113, 123],
  [113, 127]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [117, 123],
  [117, 127],
  [121, 123],
  [121, 127],
  [123, 125],
  [125, 127],
  [129, 131],
  [129, 135],
  [129, 141],
  [129, 151],
  [129, 159],
  [131, 139],
  [131, 147],
  [131, 151],
  [131, 157],
  [135, 139],
  [135, 147],
  [135, 157],
  [139, 141],
  [139, 147]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [139, 151],
  [139, 157],
  [139, 159],
  [141, 147],
  [141, 151],
  [141, 157],
  [147, 151],
  [147, 159],
  [151, 157],
  [151, 159],
  [157, 159],
  [161, 163],
  [161, 167],
  [161, 183],
  [161, 187],
  [161, 191],
  [163, 165],
  [163, 169],
  [163, 175],
  [163, 179]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [163, 181],
  [163, 185],
  [165, 167],
  [165, 183],
  [165, 187],
  [165, 191],
  [167, 169],
  [167, 175],
  [167, 179],
  [167, 181],
  [167, 185],
  [169, 183],
  [169, 187],
  [169, 191],
  [175, 183],
  [175, 187],
  [175, 191],
  [179, 183],
  [179, 187],
  [179, 191]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [181, 183],
  [181, 187],
  [181, 191],
  [183, 185],
  [185, 187],
  [185, 191],
  [295, 297],
  [295, 301],
  [295, 303],
  [295, 305],
  [295, 309],
  [295, 313],
  [295, 319],
  [297, 299],
  [297, 301],
  [297, 303],
  [297, 305],
  [297, 311],
  [297, 313],
  [297, 317]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [297, 319],
  [299, 301],
  [299, 303],
  [299, 305],
  [299, 309],
  [299, 313],
  [299, 319],
  [301, 303],
  [301, 305],
  [301, 309],
  [301, 311],
  [301, 313],
  [301, 317],
  [303, 305],
  [303, 309],
  [303, 311],
  [303, 313],
  [303, 319],
  [305, 309],
  [305, 311]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [305, 313],
  [305, 319],
  [309, 311],
  [309, 313],
  [309, 317],
  [309, 319],
  [311, 313],
  [311, 319],
  [313, 317],
  [313, 319],
  [317, 319],
  [353, 355],
  [353, 357],
  [353, 365],
  [353, 367],
  [353, 369],
  [353, 373],
  [353, 377],
  [353, 379],
  [353, 381]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [353, 383],
  [355, 357],
  [355, 367],
  [355, 369],
  [355, 371],
  [355, 373],
  [355, 377],
  [355, 381],
  [357, 365],
  [357, 371],
  [357, 377],
  [357, 379],
  [357, 381],
  [357, 383],
  [365, 367],
  [365, 369],
  [365, 371],
  [365, 373],
  [365, 377],
  [365, 381]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [367, 371],
  [367, 377],
  [367, 379],
  [367, 381],
  [367, 383],
  [369, 371],
  [369, 377],
  [369, 379],
  [369, 381],
  [369, 383],
  [371, 373],
  [371, 377],
  [371, 379],
  [371, 381],
  [371, 383],
  [373, 377],
  [373, 379],
  [373, 381],
  [373, 383],
  [377, 379]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [377, 381],
  [377, 383],
  [381, 383],
  [451, 457],
  [451, 469],
  [451, 473],
  [453, 467],
  [453, 475],
  [453, 479],
  [455, 457],
  [455, 469],
  [455, 473],
  [457, 467],
  [457, 471],
  [457, 475],
  [457, 479],
  [463, 467],
  [463, 475],
  [463, 479],
  [465, 467]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [465, 475],
  [465, 479],
  [467, 469],
  [467, 473],
  [469, 471],
  [469, 473],
  [469, 475],
  [469, 479],
  [471, 473],
  [473, 475],
  [473, 479],
  [130, 134, 138, 140, 150, 158],
  [296, 300, 302, 304, 308, 312, 318],
  [452, 456, 462, 464, 466, 468, 472],
  [40, 46, 48, 52, 54, 128, 130, 138, 140, 146, 156, 158],
  [32, 40, 42, 46, 50, 52, 54, 56, 60],
  [32, 46, 48, 50, 52, 60, 98, 106, 108, 120, 122, 126],
  [96, 100, 106, 110, 112, 114, 116, 120, 124],
  [32, 42, 46, 48, 52, 54, 60],
  [294, 296, 300, 304, 308, 312, 318]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [160, 164, 168, 174, 178, 180, 184],
  [32, 40, 42, 48, 50, 52, 54, 56, 60],
  [296, 300, 302, 308, 312, 318],
  [32, 42, 46, 48, 50, 54, 60],
  [46, 48, 52, 54, 352, 354, 364, 370, 376, 378, 380, 382],
  [352, 356, 366, 368, 370, 372, 376, 380],
  [32, 42, 46, 48, 50, 52, 56, 60, 98, 108, 122, 126],
  [352, 356, 366, 368, 372, 376, 380],
  [128, 138, 146, 150, 156, 294, 296, 300, 302, 304, 308, 318],
  [96, 100, 106, 110, 112, 116, 120, 124],
  [130, 134, 140, 150, 158, 352, 356, 366, 368, 370, 372, 380],
  [294, 296, 298, 302, 304, 308, 310, 312, 316, 466, 474, 478],
  [452, 456, 462, 464, 468, 472],
  [294, 300, 302, 304, 308, 310, 312, 318, 352, 370, 378, 380],
  [294, 298, 302, 304, 308, 310, 316, 318, 456, 466, 472, 474],
  [162, 166, 182, 186, 190, 352, 356, 366, 368, 370, 372, 376],
  [294, 298, 302, 304, 310, 312, 316, 318, 456, 466, 468, 474],
  [294, 300, 302, 304, 310, 312, 318, 352, 370, 372, 378, 380],
  [356, 366, 368, 372, 376, 380, 450, 454, 466, 470, 474, 478],
  [319, 466, 474, 478]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [301, 302, 304, 308, 312, 466, 474, 478],
  [466, 474, 319],
  [467],
  [475],
  [191],
  [163],
  [311],
  [299],
  [48, 52, 40, 42, 54, 56, 352, 354, 364, 370, 376, 378, 380, 382],
  [52, 54, 40, 42, 56, 352, 354, 364, 370, 376, 378, 380, 382],
  [54, 56, 40, 42, 352, 354, 364, 370, 376, 378, 380, 382],
  [109],
  [121, 56, 50, 52, 42, 60, 32, 46, 48],
  [99],
  [125, 106, 60, 46, 52, 48, 120, 50, 32],
  [106, 100, 60, 46, 52, 48, 120, 50, 96, 116, 110, 32],
  [107, 42, 52, 56, 60, 32, 46, 48, 50],
  [127, 106, 46, 52, 48, 120, 50, 60, 32],
  [42, 50, 46, 52, 48, 120, 60, 32, 56],
  [355]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [365],
  [383],
  [379, 352, 380, 370, 366, 376, 368],
  [55],
  [183],
  [167],
  [46, 48, 378, 380, 370, 376, 352],
  [48, 378, 380, 370, 376, 352],
  [357],
  [49],
  [187],
  [352, 380, 370, 376],
  [376, 370, 352],
  [131, 308, 304, 294, 296, 300, 302],
  [147],
  [135, 294, 308, 150, 296, 300, 302, 304, 138],
  [295],
  [157],
  [379],
  [305]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [370, 352, 302, 300, 308, 312],
  [352, 312, 300, 308, 302],
  [456, 312, 316, 302, 308],
  [312, 308, 302, 300],
  [457, 372, 376, 368, 366, 380],
  [353, 316, 308, 302],
  [376, 352],
  [150, 138, 300, 302, 308],
  [52, 40, 56, 130, 128, 138, 140, 158],
  [53],
  [151, 46, 40],
  [301],
  [41],
  [308, 302, 150],
  [377, 312, 302],
  [303],
  [312],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD []))) else (if i < 240 then (if i < 200 then (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD []) else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD [])) else (if i < 280 then (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []) else (if i < 300 then rowsAtPart14[i-280]?.getD [] else (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 0, 4),
  (1, 1, 0, 7),
  (1, 1, 0, 8),
  (1, 1, 0, 10),
  (1, 1, 0, 11),
  (1, 1, 4, 5),
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 4, 10),
  (1, 1, 4, 14),
  (1, 1, 5, 7),
  (1, 1, 5, 8),
  (1, 1, 5, 10),
  (1, 1, 5, 11),
  (1, 1, 7, 8),
  (1, 1, 7, 9),
  (1, 1, 7, 10),
  (1, 1, 7, 11),
  (1, 1, 7, 12),
  (1, 1, 7, 14)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 8, 9),
  (1, 1, 8, 10),
  (1, 1, 8, 11),
  (1, 1, 8, 12),
  (1, 1, 8, 14),
  (1, 1, 9, 10),
  (1, 1, 9, 11),
  (1, 1, 10, 11),
  (1, 1, 10, 12),
  (1, 1, 10, 14),
  (1, 1, 11, 12),
  (1, 1, 11, 14),
  (1, 3, 0, 1),
  (1, 3, 0, 6),
  (1, 3, 0, 13),
  (1, 3, 0, 15),
  (1, 3, 1, 2),
  (1, 3, 1, 5),
  (1, 3, 1, 7),
  (1, 3, 1, 8)
]

def keysAtPart2 : Array (Key) := #[
  (1, 3, 1, 9),
  (1, 3, 1, 10),
  (1, 3, 1, 12),
  (1, 3, 1, 14),
  (1, 3, 2, 6),
  (1, 3, 2, 13),
  (1, 3, 2, 15),
  (1, 3, 5, 6),
  (1, 3, 5, 13),
  (1, 3, 5, 15),
  (1, 3, 6, 7),
  (1, 3, 6, 8),
  (1, 3, 6, 9),
  (1, 3, 6, 10),
  (1, 3, 6, 12),
  (1, 3, 6, 14),
  (1, 3, 7, 13),
  (1, 3, 7, 15),
  (1, 3, 8, 13),
  (1, 3, 8, 15)
]

def keysAtPart3 : Array (Key) := #[
  (1, 3, 10, 13),
  (1, 3, 10, 15),
  (1, 3, 12, 13),
  (1, 3, 12, 15),
  (1, 3, 13, 14),
  (1, 3, 14, 15),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 6),
  (1, 4, 0, 11),
  (1, 4, 0, 15),
  (1, 4, 1, 5),
  (1, 4, 1, 9),
  (1, 4, 1, 11),
  (1, 4, 1, 14),
  (1, 4, 3, 5),
  (1, 4, 3, 9),
  (1, 4, 3, 14),
  (1, 4, 5, 6),
  (1, 4, 5, 9)
]

def keysAtPart4 : Array (Key) := #[
  (1, 4, 5, 11),
  (1, 4, 5, 14),
  (1, 4, 5, 15),
  (1, 4, 6, 9),
  (1, 4, 6, 11),
  (1, 4, 6, 14),
  (1, 4, 9, 11),
  (1, 4, 9, 15),
  (1, 4, 11, 14),
  (1, 4, 11, 15),
  (1, 4, 14, 15),
  (1, 5, 0, 1),
  (1, 5, 0, 3),
  (1, 5, 0, 11),
  (1, 5, 0, 13),
  (1, 5, 0, 15),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 7),
  (1, 5, 1, 9)
]

def keysAtPart5 : Array (Key) := #[
  (1, 5, 1, 10),
  (1, 5, 1, 12),
  (1, 5, 2, 3),
  (1, 5, 2, 11),
  (1, 5, 2, 13),
  (1, 5, 2, 15),
  (1, 5, 3, 4),
  (1, 5, 3, 7),
  (1, 5, 3, 9),
  (1, 5, 3, 10),
  (1, 5, 3, 12),
  (1, 5, 4, 11),
  (1, 5, 4, 13),
  (1, 5, 4, 15),
  (1, 5, 7, 11),
  (1, 5, 7, 13),
  (1, 5, 7, 15),
  (1, 5, 9, 11),
  (1, 5, 9, 13),
  (1, 5, 9, 15)
]

def keysAtPart6 : Array (Key) := #[
  (1, 5, 10, 11),
  (1, 5, 10, 13),
  (1, 5, 10, 15),
  (1, 5, 11, 12),
  (1, 5, 12, 13),
  (1, 5, 12, 15),
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 7),
  (1, 9, 3, 8),
  (1, 9, 3, 10),
  (1, 9, 3, 12),
  (1, 9, 3, 15),
  (1, 9, 4, 5),
  (1, 9, 4, 6),
  (1, 9, 4, 7),
  (1, 9, 4, 8),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 4, 14)
]

def keysAtPart7 : Array (Key) := #[
  (1, 9, 4, 15),
  (1, 9, 5, 6),
  (1, 9, 5, 7),
  (1, 9, 5, 8),
  (1, 9, 5, 10),
  (1, 9, 5, 12),
  (1, 9, 5, 15),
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
  (1, 9, 7, 15),
  (1, 9, 8, 10),
  (1, 9, 8, 11)
]

def keysAtPart8 : Array (Key) := #[
  (1, 9, 8, 12),
  (1, 9, 8, 15),
  (1, 9, 10, 11),
  (1, 9, 10, 12),
  (1, 9, 10, 14),
  (1, 9, 10, 15),
  (1, 9, 11, 12),
  (1, 9, 11, 15),
  (1, 9, 12, 14),
  (1, 9, 12, 15),
  (1, 9, 14, 15),
  (1, 11, 0, 1),
  (1, 11, 0, 2),
  (1, 11, 0, 6),
  (1, 11, 0, 7),
  (1, 11, 0, 8),
  (1, 11, 0, 10),
  (1, 11, 0, 12),
  (1, 11, 0, 13),
  (1, 11, 0, 14)
]

def keysAtPart9 : Array (Key) := #[
  (1, 11, 0, 15),
  (1, 11, 1, 2),
  (1, 11, 1, 7),
  (1, 11, 1, 8),
  (1, 11, 1, 9),
  (1, 11, 1, 10),
  (1, 11, 1, 12),
  (1, 11, 1, 14),
  (1, 11, 2, 6),
  (1, 11, 2, 9),
  (1, 11, 2, 12),
  (1, 11, 2, 13),
  (1, 11, 2, 14),
  (1, 11, 2, 15),
  (1, 11, 6, 7),
  (1, 11, 6, 8),
  (1, 11, 6, 9),
  (1, 11, 6, 10),
  (1, 11, 6, 12),
  (1, 11, 6, 14)
]

def keysAtPart10 : Array (Key) := #[
  (1, 11, 7, 9),
  (1, 11, 7, 12),
  (1, 11, 7, 13),
  (1, 11, 7, 14),
  (1, 11, 7, 15),
  (1, 11, 8, 9),
  (1, 11, 8, 12),
  (1, 11, 8, 13),
  (1, 11, 8, 14),
  (1, 11, 8, 15),
  (1, 11, 9, 10),
  (1, 11, 9, 12),
  (1, 11, 9, 13),
  (1, 11, 9, 14),
  (1, 11, 9, 15),
  (1, 11, 10, 12),
  (1, 11, 10, 13),
  (1, 11, 10, 14),
  (1, 11, 10, 15),
  (1, 11, 12, 13)
]

def keysAtPart11 : Array (Key) := #[
  (1, 11, 12, 14),
  (1, 11, 12, 15),
  (1, 11, 14, 15),
  (1, 14, 1, 4),
  (1, 14, 1, 10),
  (1, 14, 1, 12),
  (1, 14, 2, 9),
  (1, 14, 2, 13),
  (1, 14, 2, 15),
  (1, 14, 3, 4),
  (1, 14, 3, 10),
  (1, 14, 3, 12),
  (1, 14, 4, 9),
  (1, 14, 4, 11),
  (1, 14, 4, 13),
  (1, 14, 4, 15),
  (1, 14, 7, 9),
  (1, 14, 7, 13),
  (1, 14, 7, 15),
  (1, 14, 8, 9)
]

def keysAtPart12 : Array (Key) := #[
  (1, 14, 8, 13),
  (1, 14, 8, 15),
  (1, 14, 9, 10),
  (1, 14, 9, 12),
  (1, 14, 10, 11),
  (1, 14, 10, 12),
  (1, 14, 10, 13),
  (1, 14, 10, 15),
  (1, 14, 11, 12),
  (1, 14, 12, 13),
  (1, 14, 12, 15),
  (2, 18325, 0, 0),
  (2, 38358, 0, 0),
  (2, 6101, 0, 0),
  (2, 3484, 0, 0),
  (2, 24253, 0, 0),
  (2, 18317, 0, 0),
  (2, 24501, 0, 0),
  (2, 19885, 0, 0),
  (2, 38238, 0, 0)
]

def keysAtPart13 : Array (Key) := #[
  (2, 22229, 0, 0),
  (2, 24381, 0, 0),
  (2, 38102, 0, 0),
  (2, 19373, 0, 0),
  (2, 3468, 0, 0),
  (2, 22453, 0, 0),
  (2, 22445, 0, 0),
  (2, 21941, 0, 0),
  (2, 34270, 0, 0),
  (2, 23989, 0, 0),
  (2, 18357, 0, 0),
  (2, 23998, 0, 0),
  (2, 5589, 0, 0),
  (2, 40398, 0, 0),
  (2, 52654, 0, 0),
  (2, 6069, 0, 0),
  (2, 55726, 0, 0),
  (2, 39374, 0, 0),
  (2, 21940, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 140 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 100 then (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)) else (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)))) else (if i < 200 then (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))) else (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(132, 295), (140, 297), (146, 299), (157, 303), (161, 305), (165, 309), (167, 311), (169, 313), (170, 317), (271, 0)],
  [(127, 295), (134, 297), (141, 299), (150, 311), (152, 317), (271, 0)],
  [(279, 478), (228, 453), (235, 457), (238, 463), (241, 465), (247, 469), (250, 473), (253, 0)],
  [(226, 453), (232, 457), (236, 463), (239, 465), (242, 469), (243, 473), (272, 0)],
  [(282, 467), (227, 453), (234, 457), (237, 463), (240, 465), (246, 469), (249, 473), (253, 0)],
  [(95, 161), (105, 165), (113, 169), (116, 175), (119, 179), (122, 181), (125, 185), (260, 0)],
  [(91, 161), (96, 165), (97, 169), (98, 175), (99, 179), (100, 181), (101, 185), (260, 0)],
  [(137, 297), (150, 301), (155, 303), (159, 305), (162, 309), (166, 313), (167, 319), (252, 0)],
  [(133, 297), (141, 301), (142, 303), (143, 305), (144, 309), (145, 313), (146, 319), (252, 0)],
  [(264, 46), (1, 33), (15, 51), (19, 61), (261, 0)],
  [(288, 48), (2, 33), (14, 47), (20, 51), (24, 61), (255, 0)],
  [(289, 52), (3, 33), (16, 47), (21, 49), (25, 51), (29, 61), (263, 0)],
  [(33, 97), (44, 101), (47, 107), (50, 111), (51, 113), (52, 115), (53, 117), (54, 121), (55, 125), (257, 0)],
  [(291, 109), (42, 99), (62, 123), (63, 127), (266, 0)],
  [(32, 97), (36, 101), (37, 107), (38, 111), (39, 113), (40, 115), (41, 117), (42, 121), (43, 125), (257, 0)],
  [(291, 109), (293, 99), (64, 123), (65, 127), (256, 0)],
  [(291, 109), (293, 99), (294, 125), (269, 112), (58, 123), (59, 127), (256, 0)],
  [(291, 109), (293, 99), (48, 123), (49, 127), (266, 0)],
  [(35, 97), (46, 101), (57, 111), (61, 117), (295, 0)],
  [(291, 109), (293, 99), (296, 107), (297, 127), (256, 122), (34, 97), (45, 101), (56, 111), (60, 117), (295, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(171, 353), (181, 357), (182, 367), (183, 369), (184, 371), (185, 373), (186, 377), (187, 381), (265, 0)],
  [(173, 353), (188, 357), (194, 367), (195, 369), (196, 371), (197, 373), (198, 377), (199, 381), (265, 0)],
  [(180, 353), (193, 357), (204, 367), (209, 369), (214, 371), (218, 373), (221, 377), (222, 381), (265, 0)],
  [(191, 357), (216, 373), (265, 0)],
  [(4, 33), (13, 43), (17, 47), (22, 49), (26, 51), (27, 53), (30, 57), (31, 61), (292, 121), (298, 0)],
  [(93, 161), (103, 165), (111, 169), (114, 175), (117, 179), (120, 181), (123, 185), (260, 0)],
  [(92, 161), (102, 165), (106, 169), (107, 175), (108, 179), (109, 181), (110, 185), (260, 0)],
  [(299, 355), (300, 365), (301, 383), (303, 55), (264, 52), (8, 41), (12, 43), (28, 57), (290, 0)],
  [(299, 355), (300, 365), (301, 383), (303, 55), (306, 46), (6, 41), (10, 43), (18, 57), (290, 0)],
  [(299, 355), (300, 365), (301, 383), (303, 55), (172, 353), (189, 371), (190, 377), (191, 379), (192, 381), (307, 48), (7, 41), (11, 43), (23, 57), (290, 0)],
  [(303, 55), (2, 33), (7, 41), (11, 43), (14, 47), (20, 51), (21, 53), (23, 57), (24, 61), (255, 0)],
  [(94, 161), (104, 165), (112, 169), (115, 175), (118, 179), (121, 181), (124, 185), (260, 0)],
  [(309, 49), (307, 378), (202, 367), (207, 369), (302, 0)],
  [(284, 191), (285, 163), (304, 183), (305, 167), (308, 357), (310, 187), (311, 380), (203, 367), (208, 369), (217, 373), (275, 0)],
  [(282, 467), (283, 475), (66, 129), (71, 139), (72, 147), (73, 151), (74, 157), (281, 319), (268, 0)],
  [(72, 131), (76, 135), (79, 139), (83, 141), (86, 151), (87, 159), (251, 0)],
  [(282, 467), (283, 475), (314, 147), (67, 129), (77, 157), (281, 319), (268, 0)],
  [(126, 297), (127, 301), (128, 303), (129, 305), (130, 309), (131, 313), (132, 319), (252, 0)],
  [(74, 131), (77, 135), (81, 139), (85, 141), (88, 151), (90, 159), (251, 0)],
  [(178, 353), (212, 371), (219, 377), (312, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(136, 297), (148, 301), (153, 303), (158, 309), (160, 313), (161, 319), (262, 0)],
  [(282, 467), (283, 475), (286, 311), (316, 295), (318, 379), (319, 305), (312, 376), (281, 319), (220, 381), (273, 0)],
  [(308, 357), (320, 370), (200, 367), (205, 369), (210, 373), (211, 377), (213, 381), (267, 0)],
  [(282, 467), (283, 475), (286, 311), (287, 299), (316, 295), (319, 305), (281, 319), (274, 472), (276, 468), (245, 0)],
  [(282, 467), (283, 475), (308, 357), (319, 305), (321, 352), (281, 319), (174, 367), (175, 369), (176, 373), (177, 377), (179, 381), (252, 296), (139, 317), (322, 456), (223, 451), (229, 455), (233, 471), (235, 479), (278, 0)],
  [(282, 467), (283, 475), (308, 357), (223, 451), (229, 455), (233, 471), (235, 479), (278, 0)],
  [(282, 467), (283, 475), (286, 311), (287, 299), (308, 357), (316, 295), (319, 305), (174, 367), (175, 369), (176, 373), (177, 377), (179, 381), (281, 319), (324, 457), (274, 472), (225, 451), (231, 455), (248, 471), (250, 479), (278, 0)],
  [(308, 357), (312, 370), (200, 367), (205, 369), (210, 373), (213, 381), (267, 0)],
  [(282, 467), (283, 475), (314, 147), (316, 295), (317, 157), (319, 305), (323, 312), (281, 319), (138, 297), (268, 128), (313, 131), (315, 135), (68, 141), (70, 159), (251, 0)],
  [(303, 55), (309, 49), (314, 147), (317, 157), (254, 46), (1, 33), (10, 43), (15, 51), (19, 61), (261, 0)],
  [(303, 55), (309, 49), (3, 33), (12, 43), (16, 47), (25, 51), (29, 61), (263, 0)],
  [(303, 55), (309, 49), (314, 147), (317, 157), (329, 53), (69, 129), (73, 131), (80, 139), (84, 141), (89, 159), (254, 0)],
  [(282, 467), (283, 475), (319, 305), (147, 303), (149, 309), (151, 313), (152, 317), (280, 478), (322, 456), (235, 0)],
  [(303, 55), (309, 49), (329, 53), (0, 33), (5, 43), (6, 47), (9, 61), (258, 0)],
  [(308, 357), (331, 301), (323, 312), (327, 138), (168, 317), (71, 131), (75, 135), (78, 141), (82, 159), (325, 353), (326, 376), (201, 367), (206, 369), (211, 371), (215, 373), (220, 381), (270, 0)],
  [(282, 467), (283, 475), (286, 311), (316, 295), (318, 379), (319, 305), (331, 301), (177, 353), (211, 371), (215, 373), (220, 381), (281, 319), (277, 0)],
  [(316, 295), (319, 305), (331, 301), (135, 297), (154, 309), (156, 313), (157, 319), (259, 0)],
  [(282, 467), (283, 475), (286, 311), (287, 299), (308, 357), (316, 295), (319, 305), (331, 301), (335, 303), (281, 319), (323, 308), (334, 377), (164, 317), (326, 352), (174, 367), (175, 369), (176, 373), (179, 381), (324, 457), (276, 468), (224, 451), (230, 455), (244, 471), (247, 479), (278, 0)],
  [(316, 295), (319, 305), (329, 53), (331, 301), (332, 41), (335, 303), (336, 312), (138, 297), (163, 309), (313, 131), (333, 150), (69, 129), (80, 139), (84, 141), (89, 159), (330, 46), (328, 56), (18, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 299 then hintsAtPart0[i-279]?.getD [] else (if i < 319 then hintsAtPart1[i-299]?.getD [] else hintsAtPart2[i-319]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (279+i)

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
theorem allSeedsChunk272 : (List.range' 272 7).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 279) : testSeed i = true := by
  have partition : List.range 279 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 7) := by decide +kernel
  have all : (List.range 279).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272]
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
  apply replayChecked M hM rowsAt keysAt hintsAt 279 337 allSeeds
  · intro j lo hi
    have check := allRup (j-279) (by omega)
    have e : 279+(j-279) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30022_aux

theorem PEqualNP.Outside.L_lib_30022 :
    let N : List (List ℕ) := [[7, 8, 9], [2, 3], [3, 10], [4, 11], [12, 13], [6, 14], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5], [5, 6, 13], [5, 6], [0, 6], [0, 1]]
    ∀ M : List (List ℕ), M.length = 16 →
      (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30022_aux.verified M hM
