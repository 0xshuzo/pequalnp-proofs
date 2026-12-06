import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29214_aux
def base : List (List ℕ) := [[2, 10], [7, 8], [3, 11], [4, 5], [5, 6], [1, 6], [1, 12], [0, 8, 9], [0, 2, 9], [0, 2], [2, 3], [3, 4], [0, 1]]
def n : ℕ := 13
def s : ℕ := 1
def t : ℕ := 2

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
  [7, 9],
  [7, 13],
  [7, 17],
  [7, 23],
  [7, 25],
  [9, 11],
  [9, 15],
  [9, 19],
  [11, 13],
  [11, 17],
  [11, 23],
  [11, 25],
  [13, 15],
  [13, 19],
  [13, 23],
  [15, 17],
  [15, 23],
  [15, 25],
  [17, 19],
  [17, 23]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [19, 23],
  [19, 25],
  [23, 25],
  [79, 83],
  [79, 93],
  [79, 97],
  [79, 101],
  [81, 83],
  [81, 93],
  [81, 97],
  [81, 101],
  [83, 91],
  [83, 93],
  [83, 95],
  [83, 97],
  [83, 99],
  [83, 103],
  [91, 93],
  [91, 97],
  [91, 101]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [93, 95],
  [93, 97],
  [93, 99],
  [93, 101],
  [93, 103],
  [95, 97],
  [95, 101],
  [97, 99],
  [97, 101],
  [97, 103],
  [99, 101],
  [101, 103],
  [105, 109],
  [105, 111],
  [105, 121],
  [105, 123],
  [105, 125],
  [105, 129],
  [107, 109],
  [107, 111]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [107, 121],
  [109, 125],
  [109, 129],
  [111, 119],
  [111, 123],
  [111, 125],
  [111, 127],
  [111, 129],
  [119, 121],
  [121, 123],
  [121, 125],
  [121, 127],
  [121, 129],
  [125, 129],
  [131, 139],
  [131, 145],
  [131, 149],
  [131, 153],
  [137, 139],
  [137, 145]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [137, 149],
  [137, 153],
  [139, 145],
  [139, 147],
  [139, 149],
  [139, 151],
  [139, 153],
  [139, 155],
  [145, 147],
  [145, 151],
  [145, 153],
  [145, 155],
  [147, 149],
  [147, 153],
  [149, 151],
  [149, 153],
  [149, 155],
  [151, 153],
  [153, 155],
  [157, 165]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [157, 171],
  [157, 175],
  [157, 179],
  [163, 165],
  [163, 171],
  [163, 175],
  [163, 179],
  [165, 167],
  [165, 177],
  [167, 171],
  [167, 175],
  [167, 179],
  [171, 173],
  [171, 177],
  [175, 177],
  [177, 179],
  [241, 243],
  [241, 247],
  [241, 251],
  [241, 255]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [241, 257],
  [241, 259],
  [243, 245],
  [243, 247],
  [243, 251],
  [243, 255],
  [243, 259],
  [245, 247],
  [245, 251],
  [245, 257],
  [245, 259],
  [247, 251],
  [247, 255],
  [247, 257],
  [247, 259],
  [251, 255],
  [251, 257],
  [251, 259],
  [255, 257],
  [255, 259]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [257, 259],
  [261, 283],
  [269, 275],
  [269, 279],
  [269, 283],
  [271, 275],
  [271, 277],
  [271, 279],
  [271, 283],
  [273, 275],
  [273, 279],
  [273, 283],
  [275, 277],
  [275, 283],
  [275, 285],
  [277, 279],
  [277, 283],
  [279, 283],
  [279, 285],
  [283, 285]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [287, 291],
  [287, 303],
  [289, 291],
  [289, 303],
  [291, 297],
  [291, 299],
  [291, 301],
  [291, 305],
  [291, 307],
  [291, 311],
  [297, 303],
  [299, 303],
  [301, 303],
  [303, 305],
  [303, 307],
  [303, 311],
  [319, 321],
  [319, 327],
  [319, 331],
  [319, 333]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [319, 335],
  [321, 323],
  [321, 333],
  [323, 327],
  [323, 331],
  [323, 333],
  [323, 335],
  [327, 329],
  [327, 333],
  [329, 331],
  [331, 333],
  [333, 335],
  [242, 246, 250, 254, 256, 258],
  [318, 322, 326, 330, 332],
  [138, 144, 148, 152, 154, 240, 244, 250, 254],
  [130, 138, 146, 150, 152, 154, 270, 274, 278],
  [6, 10, 14, 18, 130, 138, 146, 152, 154],
  [82, 92, 96, 100, 130, 136, 146, 150, 154],
  [6, 16, 18, 78, 80, 90, 92, 100, 102],
  [78, 80, 90, 92, 98, 102, 276, 278, 282]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [108, 110, 120, 122, 128, 270, 272, 276, 278, 284, 320, 326, 332, 334],
  [318, 322, 328, 332],
  [6, 10, 12, 16, 18, 24, 108, 110, 120, 122, 124, 128, 320, 326, 334],
  [104, 108, 110, 120, 124, 164, 170, 174, 178, 240, 244, 246, 250, 254],
  [156, 162, 166, 170, 176],
  [144, 148, 240, 242, 244, 250, 254, 256, 258],
  [6, 14, 18, 78, 80, 90, 94, 100, 102],
  [82, 94, 96, 100, 130, 136, 144, 150, 154],
  [170, 174, 240, 242, 244, 246, 250, 254, 256],
  [156, 162, 166, 172, 176],
  [8, 12, 16, 22, 24, 318, 322, 326, 330],
  [104, 106, 110, 120, 124, 128],
  [268, 270, 272, 276, 282, 284, 326, 330, 332],
  [138, 144, 148, 240, 244, 250, 254, 256, 258],
  [82, 94, 100, 130, 136, 144, 148, 150, 154],
  [78, 80, 90, 92, 94, 96, 98, 102, 282],
  [286, 288, 296, 298, 300, 304, 306, 310],
  [242, 246, 250, 256, 258],
  [104, 106, 118, 122, 124, 126, 128, 268, 276, 290, 302],
  [80, 92, 96, 100, 240, 246, 250, 254, 258]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [138, 144, 148, 152, 240, 244, 250, 254, 258],
  [240, 242, 246, 254, 256, 258],
  [104, 108, 110, 120, 128, 240, 244, 246, 250, 258, 260, 270, 272, 276, 284],
  [78, 80, 90, 94, 98, 102, 274, 278, 282],
  [6, 18, 22, 78, 80, 90, 92, 94, 102],
  [241],
  [283, 130, 150, 152, 138, 146, 154],
  [278, 282, 94, 78, 90, 98, 102, 80, 92],
  [332, 326, 276, 268, 284, 270, 272, 282],
  [17, 102, 78, 80, 90, 94, 100],
  [323, 276, 122, 128, 108, 110, 120, 278, 284, 270, 272],
  [327],
  [318, 332, 322],
  [149, 283],
  [255],
  [145, 283],
  [245],
  [155, 250, 258],
  [279, 332],
  [270, 276, 332, 282, 154, 152, 150, 130, 138, 146]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [97, 278, 282],
  [278, 94, 282, 100, 154, 150, 136, 130, 144],
  [96, 94, 282, 100, 154, 150, 136, 130, 144],
  [19, 318, 330, 322],
  [94, 100, 282, 154, 150, 136, 130, 144],
  [100, 146, 154, 136, 130, 150, 282, 144],
  [144, 152, 154, 138, 250],
  [101, 282],
  [92, 96, 100, 246, 250, 258, 146, 136, 130, 150],
  [13, 102, 78, 80, 90, 94, 100],
  [333, 24, 12, 16, 8, 22],
  [332, 94, 154, 152, 150, 130, 138, 146, 282, 78, 90, 98, 102, 80],
  [25, 102, 78, 80, 90, 94, 100],
  [15, 333],
  [93, 152, 154, 150, 130, 138, 146, 282],
  [152, 138, 246, 250, 258],
  [97, 136, 154, 148, 144, 150, 130],
  [100, 136, 148, 144, 130, 150, 246, 250, 258, 146],
  [170, 174, 104, 120, 124, 108, 110, 176, 178, 246, 250],
  [171]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [108, 120, 104, 164, 110, 174, 178, 246, 250, 260, 270, 258, 272, 276, 284],
  [120, 104, 110, 164, 174, 178, 246, 250, 260, 270, 258, 272, 276, 284],
  [303],
  [291],
  [137, 258, 250, 246],
  [121, 268, 276],
  [106, 128, 276, 268, 104, 124],
  [128, 124, 270, 246, 250, 258, 104, 272, 276, 284, 268, 260],
  [174, 178, 104, 110, 120, 246, 250, 260, 270, 258, 272, 276, 284, 124, 108],
  [175],
  [179],
  [153, 256, 250, 258],
  [23, 138, 152, 154, 130, 146],
  [6, 14, 136, 146, 154, 130, 150, 282, 152, 138, 18],
  [332, 150, 152, 154, 130, 138, 146, 282, 136, 276],
  [138, 154, 152, 276, 250],
  [251],
  [282, 154, 136, 144, 130, 150, 146],
  [247, 144, 148],
  [7, 333]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [124, 104, 246, 270, 258, 272, 276, 284, 260, 268],
  [104, 258, 270, 246, 260, 272, 276, 284, 268],
  [333, 110, 120, 128, 122, 124, 108, 78, 92, 80, 90, 94, 102],
  [258, 276, 278, 284, 270, 272, 260, 268, 136, 148, 130, 150, 144, 146],
  [139],
  [259],
  [246],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 140 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []))) else (if i < 220 then (if i < 180 then (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD []) else (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD [])) else (if i < 260 then (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD []) else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 3, 4),
  (1, 0, 3, 6),
  (1, 0, 3, 8),
  (1, 0, 3, 11),
  (1, 0, 3, 12),
  (1, 0, 4, 5),
  (1, 0, 4, 7),
  (1, 0, 4, 9),
  (1, 0, 5, 6),
  (1, 0, 5, 8),
  (1, 0, 5, 11),
  (1, 0, 5, 12),
  (1, 0, 6, 7),
  (1, 0, 6, 9),
  (1, 0, 6, 11),
  (1, 0, 7, 8),
  (1, 0, 7, 11),
  (1, 0, 7, 12),
  (1, 0, 8, 9),
  (1, 0, 8, 11)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 9, 11),
  (1, 0, 9, 12),
  (1, 0, 11, 12),
  (1, 3, 0, 2),
  (1, 3, 0, 7),
  (1, 3, 0, 9),
  (1, 3, 0, 11),
  (1, 3, 1, 2),
  (1, 3, 1, 7),
  (1, 3, 1, 9),
  (1, 3, 1, 11),
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 12),
  (1, 3, 6, 7),
  (1, 3, 6, 9),
  (1, 3, 6, 11)
]

def keysAtPart2 : Array (Key) := #[
  (1, 3, 7, 8),
  (1, 3, 7, 9),
  (1, 3, 7, 10),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 8, 9),
  (1, 3, 8, 11),
  (1, 3, 9, 10),
  (1, 3, 9, 11),
  (1, 3, 9, 12),
  (1, 3, 10, 11),
  (1, 3, 11, 12),
  (1, 4, 0, 2),
  (1, 4, 0, 3),
  (1, 4, 0, 8),
  (1, 4, 0, 9),
  (1, 4, 0, 10),
  (1, 4, 0, 12),
  (1, 4, 1, 2),
  (1, 4, 1, 3)
]

def keysAtPart3 : Array (Key) := #[
  (1, 4, 1, 8),
  (1, 4, 2, 10),
  (1, 4, 2, 12),
  (1, 4, 3, 7),
  (1, 4, 3, 9),
  (1, 4, 3, 10),
  (1, 4, 3, 11),
  (1, 4, 3, 12),
  (1, 4, 7, 8),
  (1, 4, 8, 9),
  (1, 4, 8, 10),
  (1, 4, 8, 11),
  (1, 4, 8, 12),
  (1, 4, 10, 12),
  (1, 5, 0, 4),
  (1, 5, 0, 7),
  (1, 5, 0, 9),
  (1, 5, 0, 11),
  (1, 5, 3, 4),
  (1, 5, 3, 7)
]

def keysAtPart4 : Array (Key) := #[
  (1, 5, 3, 9),
  (1, 5, 3, 11),
  (1, 5, 4, 7),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 4, 11),
  (1, 5, 4, 12),
  (1, 5, 7, 8),
  (1, 5, 7, 10),
  (1, 5, 7, 11),
  (1, 5, 7, 12),
  (1, 5, 8, 9),
  (1, 5, 8, 11),
  (1, 5, 9, 10),
  (1, 5, 9, 11),
  (1, 5, 9, 12),
  (1, 5, 10, 11),
  (1, 5, 11, 12),
  (1, 6, 0, 4)
]

def keysAtPart5 : Array (Key) := #[
  (1, 6, 0, 7),
  (1, 6, 0, 9),
  (1, 6, 0, 11),
  (1, 6, 3, 4),
  (1, 6, 3, 7),
  (1, 6, 3, 9),
  (1, 6, 3, 11),
  (1, 6, 4, 5),
  (1, 6, 4, 10),
  (1, 6, 5, 7),
  (1, 6, 5, 9),
  (1, 6, 5, 11),
  (1, 6, 7, 8),
  (1, 6, 7, 10),
  (1, 6, 9, 10),
  (1, 6, 10, 11),
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 8),
  (1, 9, 3, 10)
]

def keysAtPart6 : Array (Key) := #[
  (1, 9, 3, 11),
  (1, 9, 3, 12),
  (1, 9, 4, 5),
  (1, 9, 4, 6),
  (1, 9, 4, 8),
  (1, 9, 4, 10),
  (1, 9, 4, 12),
  (1, 9, 5, 6),
  (1, 9, 5, 8),
  (1, 9, 5, 11),
  (1, 9, 5, 12),
  (1, 9, 6, 8),
  (1, 9, 6, 10),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 8, 10),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 10, 11),
  (1, 9, 10, 12)
]

def keysAtPart7 : Array (Key) := #[
  (1, 9, 11, 12),
  (1, 10, 0, 11),
  (1, 10, 4, 7),
  (1, 10, 4, 9),
  (1, 10, 4, 11),
  (1, 10, 5, 7),
  (1, 10, 5, 8),
  (1, 10, 5, 9),
  (1, 10, 5, 11),
  (1, 10, 6, 7),
  (1, 10, 6, 9),
  (1, 10, 6, 11),
  (1, 10, 7, 8),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 8, 9),
  (1, 10, 8, 11),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 11, 12)
]

def keysAtPart8 : Array (Key) := #[
  (1, 11, 0, 2),
  (1, 11, 0, 8),
  (1, 11, 1, 2),
  (1, 11, 1, 8),
  (1, 11, 2, 5),
  (1, 11, 2, 6),
  (1, 11, 2, 7),
  (1, 11, 2, 9),
  (1, 11, 2, 10),
  (1, 11, 2, 12),
  (1, 11, 5, 8),
  (1, 11, 6, 8),
  (1, 11, 7, 8),
  (1, 11, 8, 9),
  (1, 11, 8, 10),
  (1, 11, 8, 12),
  (1, 12, 3, 4),
  (1, 12, 3, 7),
  (1, 12, 3, 9),
  (1, 12, 3, 10)
]

def keysAtPart9 : Array (Key) := #[
  (1, 12, 3, 11),
  (1, 12, 4, 5),
  (1, 12, 4, 10),
  (1, 12, 5, 7),
  (1, 12, 5, 9),
  (1, 12, 5, 10),
  (1, 12, 5, 11),
  (1, 12, 7, 8),
  (1, 12, 7, 10),
  (1, 12, 8, 9),
  (1, 12, 9, 10),
  (1, 12, 10, 11),
  (2, 682, 0, 0),
  (2, 1707, 0, 0),
  (2, 6866, 0, 0),
  (2, 7507, 0, 0),
  (2, 6483, 0, 0),
  (2, 5451, 0, 0),
  (2, 6387, 0, 0),
  (2, 5363, 0, 0)
]

def keysAtPart10 : Array (Key) := #[
  (2, 3219, 0, 0),
  (2, 1323, 0, 0),
  (2, 2195, 0, 0),
  (2, 6802, 0, 0),
  (2, 5291, 0, 0),
  (2, 706, 0, 0),
  (2, 6515, 0, 0),
  (2, 5323, 0, 0),
  (2, 4738, 0, 0),
  (2, 5419, 0, 0),
  (2, 683, 0, 0),
  (2, 5483, 0, 0),
  (2, 1667, 0, 0),
  (2, 722, 0, 0),
  (2, 5835, 0, 0),
  (2, 6131, 0, 0),
  (2, 5883, 0, 0),
  (2, 1706, 0, 0),
  (2, 7907, 0, 0),
  (2, 2738, 0, 0)
]

def keysAtPart11 : Array (Key) := #[
  (2, 2770, 0, 0),
  (2, 930, 0, 0),
  (2, 3730, 0, 0),
  (2, 5491, 0, 0),
  (2, 4595, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(116, 243), (117, 247), (118, 251), (119, 255), (120, 257), (121, 259), (192, 0)],
  [(148, 271), (153, 275), (157, 279), (195, 0)],
  [(223, 274), (199, 276), (152, 0)],
  [(212, 330), (178, 319), (184, 323), (189, 329), (201, 0)],
  [(2, 7), (15, 15), (18, 19), (206, 0)],
  [(181, 321), (183, 327), (185, 333), (186, 335), (200, 0)],
  [(177, 319), (183, 323), (187, 329), (188, 333), (201, 0)],
  [(231, 327), (201, 328), (193, 330), (189, 0)],
  [(76, 131), (84, 139), (92, 147), (94, 151), (95, 153), (96, 155), (226, 0)],
  [(125, 243), (132, 247), (135, 251), (138, 257), (139, 259), (217, 0)],
  [(75, 131), (82, 139), (88, 147), (89, 151), (90, 153), (91, 155), (226, 0)],
  [(234, 255), (122, 243), (127, 247), (128, 251), (129, 257), (130, 259), (192, 0)],
  [(225, 241), (234, 255), (236, 245), (87, 139), (91, 145), (96, 149), (98, 153), (220, 0)],
  [(231, 327), (143, 269), (147, 271), (150, 273), (155, 277), (157, 283), (158, 285), (228, 0)],
  [(231, 327), (238, 279), (195, 274), (142, 269), (149, 273), (154, 285), (228, 0)],
  [(25, 79), (29, 81), (38, 91), (41, 93), (45, 95), (47, 99), (49, 103), (227, 0)],
  [(240, 97), (207, 82), (23, 79), (27, 81), (31, 91), (32, 93), (35, 99), (36, 103), (215, 0)],
  [(207, 82), (23, 79), (27, 81), (31, 91), (32, 93), (35, 99), (36, 103), (215, 0)],
  [(231, 327), (7, 9), (13, 13), (18, 17), (20, 23), (21, 25), (210, 0)],
  [(231, 327), (241, 278), (242, 96), (238, 332), (25, 79), (29, 81), (38, 91), (41, 93), (49, 103), (179, 319), (185, 323), (190, 331), (229, 17), (243, 19), (198, 6), (0, 9), (1, 13), (3, 23), (4, 25), (210, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(244, 94), (33, 83), (40, 93), (45, 97), (197, 0)],
  [(225, 241), (234, 255), (236, 245), (194, 148), (76, 131), (80, 137), (92, 147), (94, 151), (233, 283), (245, 100), (26, 79), (30, 81), (39, 91), (43, 93), (46, 95), (48, 97), (50, 99), (51, 103), (215, 0)],
  [(26, 79), (30, 81), (39, 91), (43, 93), (46, 95), (48, 97), (50, 99), (51, 103), (215, 0)],
  [(225, 241), (234, 255), (237, 155), (219, 80), (197, 82), (27, 0)],
  [(1, 7), (12, 15), (13, 19), (206, 0)],
  [(231, 327), (179, 319), (185, 323), (190, 331), (210, 0)],
  [(238, 279), (223, 274), (145, 271), (152, 277), (239, 0)],
  [(4, 7), (17, 15), (21, 19), (206, 0)],
  [(6, 9), (12, 13), (15, 17), (16, 23), (17, 25), (250, 0)],
  [(231, 327), (24, 79), (28, 81), (37, 91), (40, 95), (42, 99), (43, 101), (44, 103), (229, 17), (249, 13), (251, 332), (252, 25), (179, 319), (185, 323), (190, 331), (253, 15), (243, 19), (206, 6), (0, 9), (3, 23), (210, 0)],
  [(231, 327), (237, 155), (246, 144), (75, 131), (79, 137), (88, 147), (89, 151), (235, 283), (247, 101), (254, 93), (248, 96), (25, 79), (29, 81), (38, 91), (45, 95), (47, 99), (49, 103), (229, 17), (249, 13), (251, 332), (252, 25), (179, 319), (185, 323), (190, 331), (243, 19), (198, 6), (0, 9), (3, 23), (210, 0)],
  [(34, 83), (45, 95), (48, 101), (214, 0)],
  [(237, 155), (256, 97), (248, 92), (32, 83), (40, 95), (207, 0)],
  [(225, 241), (234, 255), (236, 245), (203, 164), (99, 157), (103, 163), (107, 167), (204, 0)],
  [(100, 157), (104, 163), (109, 167), (112, 173), (113, 177), (209, 0)],
  [(225, 241), (234, 255), (236, 245), (259, 171), (222, 128), (203, 124), (73, 0)],
  [(260, 108), (58, 107), (61, 125), (62, 129), (211, 0)],
  [(161, 287), (163, 289), (170, 297), (171, 299), (172, 301), (173, 305), (174, 307), (175, 311), (216, 0)],
  [(160, 287), (162, 289), (164, 297), (165, 299), (166, 301), (167, 305), (168, 307), (169, 311), (216, 0)],
  [(78, 139), (81, 153), (255, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(262, 303), (263, 291), (54, 105), (60, 107), (68, 119), (69, 123), (70, 125), (71, 127), (72, 129), (218, 0)],
  [(262, 303), (263, 291), (265, 121), (211, 110), (63, 119), (64, 123), (66, 127), (218, 0)],
  [(225, 241), (236, 245), (265, 121), (266, 106), (58, 109), (59, 111), (222, 0)],
  [(259, 171), (261, 164), (258, 176), (108, 0)],
  [(259, 171), (101, 157), (105, 163), (110, 167), (114, 177), (204, 0)],
  [(259, 171), (102, 157), (106, 163), (111, 167), (115, 177), (204, 0)],
  [(225, 241), (234, 255), (236, 245), (86, 139), (90, 145), (95, 149), (213, 0)],
  [(3, 7), (10, 11), (16, 15), (20, 19), (196, 0)],
  [(247, 101), (254, 93), (272, 23), (196, 10), (5, 9), (8, 13), (9, 17), (11, 25), (250, 333), (238, 279), (240, 97), (197, 82), (23, 79), (27, 81), (31, 91), (36, 103), (198, 0)],
  [(238, 279), (247, 101), (254, 93), (240, 97), (197, 82), (23, 79), (27, 81), (31, 91), (35, 99), (36, 103), (199, 0)],
  [(231, 327), (246, 144), (75, 131), (79, 137), (88, 147), (89, 151), (235, 283), (272, 23), (274, 332), (179, 319), (185, 323), (190, 331), (253, 15), (243, 19), (273, 6), (0, 9), (1, 13), (2, 17), (4, 25), (210, 0)],
  [(225, 241), (234, 255), (124, 243), (131, 247), (136, 257), (137, 259), (221, 0)],
  [(247, 101), (245, 0)],
  [(225, 241), (234, 255), (236, 245), (276, 251), (123, 243), (133, 257), (134, 259), (205, 0)],
  [(0, 9), (1, 13), (2, 17), (3, 23), (4, 25), (250, 0)],
  [(269, 175), (270, 179), (276, 251), (265, 121), (267, 128), (62, 109), (67, 111), (268, 0)],
  [(225, 241), (236, 245), (276, 251), (265, 121), (280, 124), (61, 109), (65, 111), (73, 129), (222, 0)],
  [(231, 327), (179, 319), (182, 321), (185, 323), (190, 331), (191, 335), (279, 7), (243, 19), (224, 22), (10, 11), (14, 13), (19, 17), (22, 25), (202, 0)],
  [(231, 327), (276, 251), (265, 121), (278, 247), (257, 100), (281, 104), (26, 79), (30, 81), (39, 91), (43, 93), (46, 95), (51, 103), (52, 109), (53, 111), (55, 123), (56, 125), (57, 129), (230, 323), (282, 333), (232, 318), (176, 321), (180, 335), (200, 0)],
  [(225, 241), (234, 255), (236, 245), (259, 171), (269, 175), (276, 251), (74, 131), (78, 137), (82, 145), (83, 147), (84, 149), (85, 151), (87, 155), (278, 247), (277, 282), (141, 261), (144, 269), (148, 271), (151, 273), (156, 277), (157, 279), (159, 285), (283, 258), (126, 243), (140, 257), (208, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(225, 241), (234, 255), (236, 245), (259, 171), (269, 175), (276, 251), (126, 243), (134, 247), (140, 257), (208, 0)],
  [(276, 251), (284, 139), (285, 259), (237, 155), (255, 152), (264, 137), (77, 131), (90, 145), (93, 147), (95, 149), (97, 151), (277, 282), (141, 261), (144, 269), (148, 271), (151, 273), (156, 277), (157, 279), (159, 285), (283, 0)],
  [(276, 251), (284, 139), (285, 259), (286, 246), (237, 155), (133, 257), (271, 153), (246, 144), (275, 276), (75, 131), (88, 147), (89, 151), (146, 271), (152, 275), (155, 279), (195, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 265 then (if i < 245 then hintsAtPart0[i-225]?.getD [] else hintsAtPart1[i-245]?.getD []) else (if i < 285 then hintsAtPart2[i-265]?.getD [] else hintsAtPart3[i-285]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (225+i)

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
theorem allSeedsChunk224 : (List.range' 224 1).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 225) : testSeed i = true := by
  have partition : List.range 225 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 1) := by decide +kernel
  have all : (List.range 225).all testSeed = true := by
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
theorem allRupChunk60 : (List.range' 60 3).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 63) : testRup i = true := by
  have partition : List.range 63 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 3) := by decide +kernel
  have all : (List.range 63).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 225 287 allSeeds
  · intro j lo hi
    have check := allRup (j-225) (by omega)
    have e : 225+(j-225) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29214_aux

theorem PEqualNP.Outside.L_lib_29214 :
    let N : List (List ℕ) := [[2, 10], [7, 8], [3, 11], [4, 5], [5, 6], [1, 6], [1, 12], [0, 8, 9], [0, 2, 9], [0, 2], [2, 3], [3, 4], [0, 1]]
    ∀ M : List (List ℕ), M.length = 13 →
      (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29214_aux.verified M hM
