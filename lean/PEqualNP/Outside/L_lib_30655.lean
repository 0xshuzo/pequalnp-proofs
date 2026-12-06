import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30655_aux
def base : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 5], [15, 16], [6, 17], [7, 18], [8, 9], [19, 20], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [5, 6, 16], [5, 6], [6, 7], [7, 8], [9, 10, 20], [9, 10]]
def n : ℕ := 21
def s : ℕ := 15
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
  [87, 95],
  [87, 97],
  [87, 99],
  [87, 103],
  [87, 105],
  [87, 107],
  [87, 111],
  [87, 113],
  [87, 115],
  [87, 117],
  [87, 119],
  [87, 125],
  [95, 97],
  [95, 101],
  [95, 105],
  [95, 111],
  [95, 113],
  [95, 115],
  [95, 121],
  [95, 125]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [97, 99],
  [97, 103],
  [97, 105],
  [97, 107],
  [97, 111],
  [97, 113],
  [97, 115],
  [97, 117],
  [97, 119],
  [97, 125],
  [99, 101],
  [99, 105],
  [99, 109],
  [99, 111],
  [99, 113],
  [99, 115],
  [99, 117],
  [99, 121],
  [99, 125],
  [101, 103]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [101, 107],
  [101, 111],
  [101, 113],
  [101, 115],
  [101, 117],
  [101, 119],
  [101, 125],
  [103, 105],
  [103, 111],
  [103, 113],
  [103, 121],
  [105, 107],
  [105, 111],
  [105, 113],
  [105, 115],
  [105, 117],
  [105, 119],
  [105, 125],
  [107, 111],
  [107, 113]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [107, 115],
  [107, 121],
  [109, 125],
  [111, 113],
  [111, 115],
  [111, 117],
  [111, 119],
  [111, 121],
  [111, 123],
  [111, 125],
  [113, 115],
  [113, 117],
  [113, 121],
  [113, 123],
  [113, 125],
  [115, 117],
  [115, 121],
  [115, 123],
  [117, 121],
  [117, 125]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [119, 121],
  [121, 125],
  [123, 125],
  [253, 255],
  [253, 259],
  [253, 263],
  [253, 269],
  [253, 273],
  [253, 281],
  [253, 283],
  [253, 287],
  [253, 293],
  [255, 257],
  [255, 261],
  [255, 263],
  [255, 271],
  [255, 275],
  [255, 277],
  [255, 279],
  [255, 283]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [255, 285],
  [255, 287],
  [255, 291],
  [257, 259],
  [257, 263],
  [257, 269],
  [257, 273],
  [257, 281],
  [257, 283],
  [257, 287],
  [257, 293],
  [259, 261],
  [259, 271],
  [259, 275],
  [259, 277],
  [259, 279],
  [259, 283],
  [259, 285],
  [259, 291],
  [261, 263]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [261, 269],
  [261, 273],
  [261, 281],
  [261, 283],
  [261, 287],
  [261, 293],
  [263, 269],
  [263, 271],
  [263, 273],
  [263, 275],
  [263, 277],
  [263, 279],
  [263, 281],
  [263, 285],
  [263, 287],
  [263, 291],
  [263, 293],
  [269, 271],
  [269, 275],
  [269, 277]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [269, 279],
  [269, 283],
  [269, 285],
  [269, 287],
  [269, 291],
  [271, 273],
  [271, 281],
  [271, 283],
  [271, 287],
  [271, 293],
  [273, 275],
  [273, 277],
  [273, 279],
  [273, 283],
  [273, 285],
  [273, 287],
  [273, 291],
  [275, 281],
  [275, 283],
  [275, 287]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [275, 293],
  [277, 287],
  [277, 293],
  [279, 281],
  [279, 283],
  [279, 287],
  [279, 293],
  [281, 285],
  [281, 287],
  [281, 291],
  [283, 285],
  [283, 291],
  [285, 287],
  [285, 293],
  [287, 291],
  [287, 293],
  [291, 293],
  [295, 297],
  [295, 299],
  [295, 301]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [295, 303],
  [295, 307],
  [295, 315],
  [295, 317],
  [295, 321],
  [295, 323],
  [295, 325],
  [295, 327],
  [295, 331],
  [295, 333],
  [295, 335],
  [297, 299],
  [297, 303],
  [297, 307],
  [297, 319],
  [297, 321],
  [297, 325],
  [297, 331],
  [299, 301],
  [299, 307]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [299, 315],
  [299, 317],
  [299, 321],
  [299, 325],
  [299, 331],
  [299, 333],
  [299, 335],
  [301, 303],
  [301, 307],
  [301, 319],
  [301, 321],
  [301, 325],
  [301, 331],
  [303, 307],
  [303, 315],
  [303, 317],
  [303, 321],
  [303, 325],
  [303, 331],
  [303, 333]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [303, 335],
  [307, 315],
  [307, 317],
  [307, 319],
  [307, 321],
  [307, 323],
  [307, 327],
  [307, 331],
  [307, 333],
  [307, 335],
  [315, 319],
  [315, 321],
  [315, 325],
  [315, 331],
  [317, 319],
  [317, 321],
  [317, 325],
  [317, 331],
  [317, 335],
  [319, 321]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [319, 323],
  [319, 325],
  [319, 327],
  [319, 331],
  [319, 333],
  [319, 335],
  [321, 327],
  [321, 331],
  [321, 333],
  [323, 331],
  [325, 327],
  [325, 333],
  [325, 335],
  [327, 331],
  [327, 335],
  [331, 333],
  [331, 335],
  [333, 335],
  [381, 383],
  [381, 387]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [381, 391],
  [381, 395],
  [381, 403],
  [381, 411],
  [381, 415],
  [381, 417],
  [383, 385],
  [383, 387],
  [383, 389],
  [383, 391],
  [383, 395],
  [383, 401],
  [383, 403],
  [383, 405],
  [383, 411],
  [383, 415],
  [383, 417],
  [383, 419],
  [385, 387],
  [385, 391]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [385, 395],
  [385, 403],
  [385, 409],
  [385, 411],
  [385, 415],
  [387, 389],
  [387, 391],
  [387, 395],
  [387, 401],
  [387, 403],
  [387, 405],
  [387, 407],
  [387, 415],
  [387, 417],
  [387, 419],
  [389, 391],
  [389, 395],
  [389, 407],
  [389, 409],
  [389, 415]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [391, 393],
  [391, 395],
  [391, 401],
  [391, 403],
  [391, 405],
  [391, 407],
  [391, 411],
  [391, 413],
  [391, 417],
  [391, 419],
  [393, 395],
  [393, 415],
  [395, 401],
  [395, 403],
  [395, 405],
  [395, 407],
  [395, 409],
  [395, 411],
  [395, 413],
  [395, 415]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [395, 419],
  [401, 403],
  [401, 409],
  [401, 411],
  [401, 415],
  [401, 419],
  [403, 405],
  [403, 411],
  [403, 415],
  [403, 417],
  [405, 409],
  [405, 411],
  [405, 415],
  [405, 419],
  [407, 411],
  [407, 415],
  [407, 417],
  [409, 411],
  [409, 415],
  [409, 417]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [411, 415],
  [411, 419],
  [413, 415],
  [415, 417],
  [415, 419],
  [417, 419],
  [511, 513],
  [511, 517],
  [511, 521],
  [511, 523],
  [511, 525],
  [511, 537],
  [511, 541],
  [511, 543],
  [511, 545],
  [513, 515],
  [513, 519],
  [513, 523],
  [513, 527],
  [513, 531]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [513, 533],
  [513, 535],
  [513, 537],
  [513, 539],
  [515, 517],
  [515, 521],
  [515, 523],
  [515, 525],
  [515, 541],
  [515, 545],
  [517, 519],
  [517, 523],
  [517, 527],
  [517, 531],
  [517, 533],
  [517, 535],
  [517, 537],
  [517, 539],
  [519, 521],
  [519, 523]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [519, 525],
  [519, 541],
  [519, 545],
  [521, 523],
  [521, 527],
  [521, 531],
  [521, 533],
  [521, 535],
  [521, 537],
  [521, 539],
  [523, 525],
  [523, 531],
  [523, 535],
  [523, 539],
  [523, 541],
  [523, 545],
  [525, 527],
  [525, 531],
  [525, 533],
  [525, 535]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [525, 537],
  [525, 539],
  [527, 533],
  [527, 541],
  [527, 545],
  [531, 533],
  [531, 537],
  [531, 541],
  [531, 543],
  [531, 545],
  [533, 537],
  [533, 541],
  [533, 543],
  [533, 545],
  [535, 537],
  [535, 541],
  [535, 543],
  [535, 545],
  [537, 541],
  [537, 545]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [539, 541],
  [539, 545],
  [673, 675],
  [673, 679],
  [673, 701],
  [673, 703],
  [673, 709],
  [675, 677],
  [675, 687],
  [675, 689],
  [675, 691],
  [675, 693],
  [675, 695],
  [675, 697],
  [675, 707],
  [675, 709],
  [675, 711],
  [675, 713],
  [677, 679],
  [677, 701]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [677, 703],
  [679, 687],
  [679, 689],
  [679, 691],
  [679, 693],
  [679, 695],
  [679, 697],
  [679, 707],
  [679, 709],
  [679, 711],
  [679, 713],
  [687, 689],
  [687, 693],
  [687, 695],
  [687, 701],
  [687, 703],
  [687, 709],
  [687, 713],
  [689, 697],
  [689, 701]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [689, 703],
  [689, 707],
  [689, 709],
  [691, 701],
  [691, 703],
  [691, 709],
  [693, 697],
  [693, 701],
  [693, 703],
  [693, 707],
  [693, 709],
  [695, 697],
  [695, 701],
  [695, 703],
  [695, 707],
  [695, 709],
  [697, 701],
  [697, 703],
  [697, 709],
  [697, 713]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [699, 709],
  [701, 707],
  [701, 709],
  [701, 711],
  [701, 713],
  [703, 707],
  [703, 709],
  [703, 711],
  [703, 713],
  [707, 709],
  [707, 713],
  [709, 711],
  [709, 713],
  [86, 94, 96, 100, 104, 108, 110, 112, 114, 116, 120, 124],
  [254, 258, 262, 268, 272, 280, 282, 286, 292],
  [382, 386, 390, 394, 402, 408, 410, 414, 418],
  [510, 512, 514, 516, 518, 520, 524, 530, 532, 534, 536, 538, 540, 544],
  [512, 516, 520, 524, 532, 536, 540, 542, 544],
  [674, 678, 688, 692, 694, 700, 702, 708, 712],
  [294, 298, 302, 306, 318, 320, 324, 330, 334]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [294, 298, 302, 306, 316, 318, 326, 330, 332],
  [380, 382, 384, 386, 390, 394, 400, 402, 404, 406, 408, 414, 418],
  [298, 302, 306, 316, 322, 326, 330, 332, 334, 380, 384, 388, 392, 402, 404, 408, 412],
  [86, 94, 96, 112, 114, 116, 252, 256, 268, 270, 272, 274, 276, 278, 286, 290, 292],
  [254, 258, 262, 268, 272, 274, 278, 286, 290],
  [86, 96, 100, 104, 106, 110, 116, 120, 122, 124],
  [94, 96, 114, 116, 118, 252, 254, 256, 268, 270, 272, 274, 276, 278, 280, 290, 292],
  [86, 96, 100, 104, 110, 112, 114, 120, 124],
  [386, 390, 394, 402, 410, 414, 416, 418, 510, 514, 518, 522, 526, 530, 532, 534, 538],
  [512, 516, 520, 524, 526, 530, 536, 540, 542, 544],
  [94, 98, 102, 114, 116, 118, 124, 380, 382, 390, 394, 400, 402, 404, 406, 414, 416],
  [86, 96, 100, 104, 108, 110, 112, 116, 120, 122],
  [86, 96, 100, 104, 112, 116, 120, 122],
  [86, 94, 96, 98, 102, 112, 114, 116, 118, 382, 394, 400, 402, 404, 414, 416, 418],
  [306, 324, 330, 334, 380, 382, 384, 386, 388, 392, 400, 402, 404, 406, 410, 412, 416],
  [94, 96, 98, 110, 114, 116, 118, 294, 296, 298, 314, 316, 318, 322, 330, 332, 334],
  [262, 282, 286, 294, 296, 298, 300, 302, 306, 314, 316, 318, 320, 322, 326, 332, 334],
  [510, 512, 516, 520, 524, 530, 532, 534, 540, 544],
  [382, 386, 390, 394, 400, 404, 410, 414, 416],
  [332, 380, 382, 384, 386, 388, 390, 392, 400, 402, 404, 406, 408, 410, 412, 414, 418]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [86, 106, 110, 112, 114, 116, 672, 676, 686, 688, 690, 692, 696, 706, 708, 710, 712],
  [252, 256, 260, 270, 276, 284, 290, 674, 678, 688, 692, 694, 698, 700, 702, 706, 712],
  [294, 298, 302, 314, 316, 320, 326, 332, 334, 674, 678, 686, 696, 700, 702, 706, 708],
  [333],
  [330, 324, 302, 306, 298, 318, 320, 294],
  [395],
  [389, 404, 380, 400, 402, 384, 418],
  [419],
  [390, 386, 404, 400, 382, 414, 416],
  [297],
  [301],
  [315],
  [321],
  [385],
  [401],
  [405],
  [386, 382, 390, 402, 414],
  [317],
  [298, 302, 306, 318, 294, 330, 334],
  [381]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [533],
  [386, 390, 416, 414, 522, 526, 402, 518, 510, 514, 530, 534, 538],
  [117, 120, 100, 110, 86, 104, 124],
  [121, 124, 382, 390, 402, 406, 414, 416],
  [113, 114, 116, 118, 124, 382, 390, 402, 406, 414, 416],
  [95],
  [105, 118, 114, 116, 124, 382, 390, 402, 414, 416],
  [99],
  [96, 100, 104, 110, 86, 120, 116, 124, 114],
  [382, 390, 114, 124, 102, 118, 402, 116, 414, 416],
  [537],
  [517, 520, 410, 402, 416, 414, 386, 530, 534, 390, 524, 540, 544],
  [520, 512, 524, 540, 544, 530, 534, 410, 402, 416, 414, 386, 390],
  [521, 534, 414, 390, 386, 402, 530, 416],
  [513, 534, 390, 402, 416, 414, 386, 530, 410],
  [511, 534, 530, 410, 402, 416, 414, 386, 390],
  [545, 510, 414, 390, 386, 402, 416, 530, 534],
  [523],
  [541, 386, 414, 390, 402, 510, 416, 530, 534],
  [386, 390, 414, 416, 402, 510, 530, 534, 544]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [118, 104, 114, 124, 382, 116, 390, 402, 406, 414, 416],
  [104, 114, 124, 116, 382, 390, 402, 406, 414, 416],
  [114, 116, 124, 382, 390, 402, 414, 416, 406],
  [116, 124, 382, 390, 402, 414, 416, 406],
  [124, 382, 390, 402, 414, 416, 406],
  [125],
  [382, 390, 414, 416, 402],
  [96, 86, 104, 110, 116, 120, 100],
  [534, 530, 416, 402, 390, 414],
  [535],
  [531],
  [675, 708, 112, 86, 116, 110, 106, 672, 688, 690, 692, 696, 686, 114, 710],
  [706, 708, 112, 86, 116, 110, 106, 672, 688, 690, 692, 696, 686, 114, 710, 294, 302, 298, 326, 334, 678, 702],
  [708, 694, 692, 678, 688, 702, 112, 86, 116, 110, 106, 672, 690, 696, 686, 114, 710, 294, 302, 298, 326, 334],
  [694, 698, 270, 276, 284, 290, 252, 256, 688, 692, 678, 260, 702, 112, 86, 116, 110, 106, 672, 690, 696, 686, 114, 710, 294, 302, 298, 326, 334],
  [695, 294, 302, 298, 326, 334],
  [679, 696, 112, 86, 116, 110, 106, 706, 114, 686, 708],
  [693, 696, 302, 298, 326, 334, 708, 686, 706, 294, 674, 678],
  [702, 696, 112, 86, 116, 110, 106, 708, 686, 114, 294, 302, 298, 326, 334, 706, 674],
  [696, 706, 112, 86, 116, 110, 106, 114, 686, 708, 294, 302, 298, 326, 334, 674]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [706, 686, 270, 276, 284, 290, 252, 256, 674, 112, 86, 116, 110, 106, 114, 260, 708, 294, 302, 298, 326, 334],
  [686, 674, 112, 86, 116, 110, 106, 114, 294, 302, 298, 326, 334, 270, 276, 284, 290, 252, 256, 708, 260],
  [674, 708, 270, 276, 284, 290, 252, 256, 112, 86, 116, 110, 106, 114, 294, 302, 298, 326, 334, 260],
  [708, 294, 86, 116, 110, 106, 114, 270, 276, 284, 290, 252, 256, 112, 302, 298, 326, 334, 260],
  [307, 270, 276, 284, 290, 252, 256, 260, 112, 86, 116, 110, 106, 114],
  [256, 260, 276, 284, 290, 252, 692, 270, 112, 86, 116, 110, 106, 114, 294, 302, 298, 326, 334],
  [303, 386, 406, 382, 416, 392, 402, 410, 412],
  [693, 326, 298, 302, 334, 294],
  [113],
  [107],
  [285],
  [293, 290, 276, 86, 116, 110, 114, 294, 302, 298, 326, 334],
  [257],
  [261],
  [271],
  [326, 298, 252, 86, 116, 110, 114, 290, 302, 294, 276, 334],
  [298, 294, 302, 252, 86, 116, 110, 114, 290, 276, 334],
  [417],
  [299, 406, 382, 386, 392, 402, 412, 410],
  [402, 110, 252, 86, 116, 334, 114, 290, 276, 414]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [403],
  [295, 412, 392, 408],
  [330, 306, 382, 334, 392, 406, 410, 412, 386, 294],
  [117],
  [279],
  [275],
  [258, 254, 272, 286, 292, 268, 262],
  [96, 114, 280, 252, 272, 268, 276, 254, 290, 292, 286],
  [334, 298, 110, 114, 252, 86, 290, 276],
  [298, 110, 114, 252, 86, 290, 276],
  [114, 252, 290, 276, 280, 272, 268, 254, 292, 286],
  [115],
  [415, 299],
  [299],
  [253],
  [335],
  [318, 306, 302, 294, 262, 282, 286],
  [391, 324, 330, 306],
  [306, 294, 302, 262, 282, 286],
  [294, 302, 118, 96, 110, 262, 282, 286]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [295],
  [415, 306, 330],
  [306, 330],
  [96, 110, 302, 262, 282, 286],
  [293, 86, 326, 302, 110],
  [290, 86, 307, 286, 110],
  [110, 282, 307, 262, 286],
  [111],
  [291],
  [277],
  [255],
  [263],
  [282, 286],
  [286],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 320 then (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD []))) else (if i < 240 then (if i < 200 then (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD []) else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD [])) else (if i < 280 then (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []) else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD [])))) else (if i < 480 then (if i < 400 then (if i < 360 then (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []) else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD [])) else (if i < 440 then (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD []) else (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []))) else (if i < 560 then (if i < 520 then (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD []) else (if i < 540 then rowsAtPart26[i-520]?.getD [] else rowsAtPart27[i-540]?.getD [])) else (if i < 600 then (if i < 580 then rowsAtPart28[i-560]?.getD [] else rowsAtPart29[i-580]?.getD []) else (if i < 620 then rowsAtPart30[i-600]?.getD [] else rowsAtPart31[i-620]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 9),
  (1, 2, 1, 10),
  (1, 2, 1, 11),
  (1, 2, 1, 13),
  (1, 2, 1, 14),
  (1, 2, 1, 15),
  (1, 2, 1, 16),
  (1, 2, 1, 17),
  (1, 2, 1, 20),
  (1, 2, 5, 6),
  (1, 2, 5, 8),
  (1, 2, 5, 10),
  (1, 2, 5, 13),
  (1, 2, 5, 14),
  (1, 2, 5, 15),
  (1, 2, 5, 18),
  (1, 2, 5, 20)
]

def keysAtPart1 : Array (Key) := #[
  (1, 2, 6, 7),
  (1, 2, 6, 9),
  (1, 2, 6, 10),
  (1, 2, 6, 11),
  (1, 2, 6, 13),
  (1, 2, 6, 14),
  (1, 2, 6, 15),
  (1, 2, 6, 16),
  (1, 2, 6, 17),
  (1, 2, 6, 20),
  (1, 2, 7, 8),
  (1, 2, 7, 10),
  (1, 2, 7, 12),
  (1, 2, 7, 13),
  (1, 2, 7, 14),
  (1, 2, 7, 15),
  (1, 2, 7, 16),
  (1, 2, 7, 18),
  (1, 2, 7, 20),
  (1, 2, 8, 9)
]

def keysAtPart2 : Array (Key) := #[
  (1, 2, 8, 11),
  (1, 2, 8, 13),
  (1, 2, 8, 14),
  (1, 2, 8, 15),
  (1, 2, 8, 16),
  (1, 2, 8, 17),
  (1, 2, 8, 20),
  (1, 2, 9, 10),
  (1, 2, 9, 13),
  (1, 2, 9, 14),
  (1, 2, 9, 18),
  (1, 2, 10, 11),
  (1, 2, 10, 13),
  (1, 2, 10, 14),
  (1, 2, 10, 15),
  (1, 2, 10, 16),
  (1, 2, 10, 17),
  (1, 2, 10, 20),
  (1, 2, 11, 13),
  (1, 2, 11, 14)
]

def keysAtPart3 : Array (Key) := #[
  (1, 2, 11, 15),
  (1, 2, 11, 18),
  (1, 2, 12, 20),
  (1, 2, 13, 14),
  (1, 2, 13, 15),
  (1, 2, 13, 16),
  (1, 2, 13, 17),
  (1, 2, 13, 18),
  (1, 2, 13, 19),
  (1, 2, 13, 20),
  (1, 2, 14, 15),
  (1, 2, 14, 16),
  (1, 2, 14, 18),
  (1, 2, 14, 19),
  (1, 2, 14, 20),
  (1, 2, 15, 16),
  (1, 2, 15, 18),
  (1, 2, 15, 19),
  (1, 2, 16, 18),
  (1, 2, 16, 20)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 17, 18),
  (1, 2, 18, 20),
  (1, 2, 19, 20),
  (1, 6, 0, 1),
  (1, 6, 0, 3),
  (1, 6, 0, 5),
  (1, 6, 0, 8),
  (1, 6, 0, 10),
  (1, 6, 0, 14),
  (1, 6, 0, 15),
  (1, 6, 0, 17),
  (1, 6, 0, 20),
  (1, 6, 1, 2),
  (1, 6, 1, 4),
  (1, 6, 1, 5),
  (1, 6, 1, 9),
  (1, 6, 1, 11),
  (1, 6, 1, 12),
  (1, 6, 1, 13),
  (1, 6, 1, 15)
]

def keysAtPart5 : Array (Key) := #[
  (1, 6, 1, 16),
  (1, 6, 1, 17),
  (1, 6, 1, 19),
  (1, 6, 2, 3),
  (1, 6, 2, 5),
  (1, 6, 2, 8),
  (1, 6, 2, 10),
  (1, 6, 2, 14),
  (1, 6, 2, 15),
  (1, 6, 2, 17),
  (1, 6, 2, 20),
  (1, 6, 3, 4),
  (1, 6, 3, 9),
  (1, 6, 3, 11),
  (1, 6, 3, 12),
  (1, 6, 3, 13),
  (1, 6, 3, 15),
  (1, 6, 3, 16),
  (1, 6, 3, 19),
  (1, 6, 4, 5)
]

def keysAtPart6 : Array (Key) := #[
  (1, 6, 4, 8),
  (1, 6, 4, 10),
  (1, 6, 4, 14),
  (1, 6, 4, 15),
  (1, 6, 4, 17),
  (1, 6, 4, 20),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 5, 14),
  (1, 6, 5, 16),
  (1, 6, 5, 17),
  (1, 6, 5, 19),
  (1, 6, 5, 20),
  (1, 6, 8, 9),
  (1, 6, 8, 11),
  (1, 6, 8, 12)
]

def keysAtPart7 : Array (Key) := #[
  (1, 6, 8, 13),
  (1, 6, 8, 15),
  (1, 6, 8, 16),
  (1, 6, 8, 17),
  (1, 6, 8, 19),
  (1, 6, 9, 10),
  (1, 6, 9, 14),
  (1, 6, 9, 15),
  (1, 6, 9, 17),
  (1, 6, 9, 20),
  (1, 6, 10, 11),
  (1, 6, 10, 12),
  (1, 6, 10, 13),
  (1, 6, 10, 15),
  (1, 6, 10, 16),
  (1, 6, 10, 17),
  (1, 6, 10, 19),
  (1, 6, 11, 14),
  (1, 6, 11, 15),
  (1, 6, 11, 17)
]

def keysAtPart8 : Array (Key) := #[
  (1, 6, 11, 20),
  (1, 6, 12, 17),
  (1, 6, 12, 20),
  (1, 6, 13, 14),
  (1, 6, 13, 15),
  (1, 6, 13, 17),
  (1, 6, 13, 20),
  (1, 6, 14, 16),
  (1, 6, 14, 17),
  (1, 6, 14, 19),
  (1, 6, 15, 16),
  (1, 6, 15, 19),
  (1, 6, 16, 17),
  (1, 6, 16, 20),
  (1, 6, 17, 19),
  (1, 6, 17, 20),
  (1, 6, 19, 20),
  (1, 7, 0, 1),
  (1, 7, 0, 2),
  (1, 7, 0, 3)
]

def keysAtPart9 : Array (Key) := #[
  (1, 7, 0, 4),
  (1, 7, 0, 6),
  (1, 7, 0, 10),
  (1, 7, 0, 11),
  (1, 7, 0, 13),
  (1, 7, 0, 14),
  (1, 7, 0, 15),
  (1, 7, 0, 16),
  (1, 7, 0, 18),
  (1, 7, 0, 19),
  (1, 7, 0, 20),
  (1, 7, 1, 2),
  (1, 7, 1, 4),
  (1, 7, 1, 6),
  (1, 7, 1, 12),
  (1, 7, 1, 13),
  (1, 7, 1, 15),
  (1, 7, 1, 18),
  (1, 7, 2, 3),
  (1, 7, 2, 6)
]

def keysAtPart10 : Array (Key) := #[
  (1, 7, 2, 10),
  (1, 7, 2, 11),
  (1, 7, 2, 13),
  (1, 7, 2, 15),
  (1, 7, 2, 18),
  (1, 7, 2, 19),
  (1, 7, 2, 20),
  (1, 7, 3, 4),
  (1, 7, 3, 6),
  (1, 7, 3, 12),
  (1, 7, 3, 13),
  (1, 7, 3, 15),
  (1, 7, 3, 18),
  (1, 7, 4, 6),
  (1, 7, 4, 10),
  (1, 7, 4, 11),
  (1, 7, 4, 13),
  (1, 7, 4, 15),
  (1, 7, 4, 18),
  (1, 7, 4, 19)
]

def keysAtPart11 : Array (Key) := #[
  (1, 7, 4, 20),
  (1, 7, 6, 10),
  (1, 7, 6, 11),
  (1, 7, 6, 12),
  (1, 7, 6, 13),
  (1, 7, 6, 14),
  (1, 7, 6, 16),
  (1, 7, 6, 18),
  (1, 7, 6, 19),
  (1, 7, 6, 20),
  (1, 7, 10, 12),
  (1, 7, 10, 13),
  (1, 7, 10, 15),
  (1, 7, 10, 18),
  (1, 7, 11, 12),
  (1, 7, 11, 13),
  (1, 7, 11, 15),
  (1, 7, 11, 18),
  (1, 7, 11, 20),
  (1, 7, 12, 13)
]

def keysAtPart12 : Array (Key) := #[
  (1, 7, 12, 14),
  (1, 7, 12, 15),
  (1, 7, 12, 16),
  (1, 7, 12, 18),
  (1, 7, 12, 19),
  (1, 7, 12, 20),
  (1, 7, 13, 16),
  (1, 7, 13, 18),
  (1, 7, 13, 19),
  (1, 7, 14, 18),
  (1, 7, 15, 16),
  (1, 7, 15, 19),
  (1, 7, 15, 20),
  (1, 7, 16, 18),
  (1, 7, 16, 20),
  (1, 7, 18, 19),
  (1, 7, 18, 20),
  (1, 7, 19, 20),
  (1, 9, 1, 2),
  (1, 9, 1, 4)
]

def keysAtPart13 : Array (Key) := #[
  (1, 9, 1, 6),
  (1, 9, 1, 8),
  (1, 9, 1, 12),
  (1, 9, 1, 16),
  (1, 9, 1, 18),
  (1, 9, 1, 19),
  (1, 9, 2, 3),
  (1, 9, 2, 4),
  (1, 9, 2, 5),
  (1, 9, 2, 6),
  (1, 9, 2, 8),
  (1, 9, 2, 11),
  (1, 9, 2, 12),
  (1, 9, 2, 13),
  (1, 9, 2, 16),
  (1, 9, 2, 18),
  (1, 9, 2, 19),
  (1, 9, 2, 20),
  (1, 9, 3, 4),
  (1, 9, 3, 6)
]

def keysAtPart14 : Array (Key) := #[
  (1, 9, 3, 8),
  (1, 9, 3, 12),
  (1, 9, 3, 15),
  (1, 9, 3, 16),
  (1, 9, 3, 18),
  (1, 9, 4, 5),
  (1, 9, 4, 6),
  (1, 9, 4, 8),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 4, 13),
  (1, 9, 4, 14),
  (1, 9, 4, 18),
  (1, 9, 4, 19),
  (1, 9, 4, 20),
  (1, 9, 5, 6),
  (1, 9, 5, 8),
  (1, 9, 5, 14),
  (1, 9, 5, 15),
  (1, 9, 5, 18)
]

def keysAtPart15 : Array (Key) := #[
  (1, 9, 6, 7),
  (1, 9, 6, 8),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 9, 6, 14),
  (1, 9, 6, 16),
  (1, 9, 6, 17),
  (1, 9, 6, 19),
  (1, 9, 6, 20),
  (1, 9, 7, 8),
  (1, 9, 7, 18),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 8, 14),
  (1, 9, 8, 15),
  (1, 9, 8, 16),
  (1, 9, 8, 17),
  (1, 9, 8, 18)
]

def keysAtPart16 : Array (Key) := #[
  (1, 9, 8, 20),
  (1, 9, 11, 12),
  (1, 9, 11, 15),
  (1, 9, 11, 16),
  (1, 9, 11, 18),
  (1, 9, 11, 20),
  (1, 9, 12, 13),
  (1, 9, 12, 16),
  (1, 9, 12, 18),
  (1, 9, 12, 19),
  (1, 9, 13, 15),
  (1, 9, 13, 16),
  (1, 9, 13, 18),
  (1, 9, 13, 20),
  (1, 9, 14, 16),
  (1, 9, 14, 18),
  (1, 9, 14, 19),
  (1, 9, 15, 16),
  (1, 9, 15, 18),
  (1, 9, 15, 19)
]

def keysAtPart17 : Array (Key) := #[
  (1, 9, 16, 18),
  (1, 9, 16, 20),
  (1, 9, 17, 18),
  (1, 9, 18, 19),
  (1, 9, 18, 20),
  (1, 9, 19, 20),
  (1, 12, 3, 4),
  (1, 12, 3, 6),
  (1, 12, 3, 8),
  (1, 12, 3, 9),
  (1, 12, 3, 10),
  (1, 12, 3, 16),
  (1, 12, 3, 18),
  (1, 12, 3, 19),
  (1, 12, 3, 20),
  (1, 12, 4, 5),
  (1, 12, 4, 7),
  (1, 12, 4, 9),
  (1, 12, 4, 11),
  (1, 12, 4, 13)
]

def keysAtPart18 : Array (Key) := #[
  (1, 12, 4, 14),
  (1, 12, 4, 15),
  (1, 12, 4, 16),
  (1, 12, 4, 17),
  (1, 12, 5, 6),
  (1, 12, 5, 8),
  (1, 12, 5, 9),
  (1, 12, 5, 10),
  (1, 12, 5, 18),
  (1, 12, 5, 20),
  (1, 12, 6, 7),
  (1, 12, 6, 9),
  (1, 12, 6, 11),
  (1, 12, 6, 13),
  (1, 12, 6, 14),
  (1, 12, 6, 15),
  (1, 12, 6, 16),
  (1, 12, 6, 17),
  (1, 12, 7, 8),
  (1, 12, 7, 9)
]

def keysAtPart19 : Array (Key) := #[
  (1, 12, 7, 10),
  (1, 12, 7, 18),
  (1, 12, 7, 20),
  (1, 12, 8, 9),
  (1, 12, 8, 11),
  (1, 12, 8, 13),
  (1, 12, 8, 14),
  (1, 12, 8, 15),
  (1, 12, 8, 16),
  (1, 12, 8, 17),
  (1, 12, 9, 10),
  (1, 12, 9, 13),
  (1, 12, 9, 15),
  (1, 12, 9, 17),
  (1, 12, 9, 18),
  (1, 12, 9, 20),
  (1, 12, 10, 11),
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 10, 15)
]

def keysAtPart20 : Array (Key) := #[
  (1, 12, 10, 16),
  (1, 12, 10, 17),
  (1, 12, 11, 14),
  (1, 12, 11, 18),
  (1, 12, 11, 20),
  (1, 12, 13, 14),
  (1, 12, 13, 16),
  (1, 12, 13, 18),
  (1, 12, 13, 19),
  (1, 12, 13, 20),
  (1, 12, 14, 16),
  (1, 12, 14, 18),
  (1, 12, 14, 19),
  (1, 12, 14, 20),
  (1, 12, 15, 16),
  (1, 12, 15, 18),
  (1, 12, 15, 19),
  (1, 12, 15, 20),
  (1, 12, 16, 18),
  (1, 12, 16, 20)
]

def keysAtPart21 : Array (Key) := #[
  (1, 12, 17, 18),
  (1, 12, 17, 20),
  (1, 16, 0, 1),
  (1, 16, 0, 3),
  (1, 16, 0, 14),
  (1, 16, 0, 15),
  (1, 16, 0, 18),
  (1, 16, 1, 2),
  (1, 16, 1, 7),
  (1, 16, 1, 8),
  (1, 16, 1, 9),
  (1, 16, 1, 10),
  (1, 16, 1, 11),
  (1, 16, 1, 12),
  (1, 16, 1, 17),
  (1, 16, 1, 18),
  (1, 16, 1, 19),
  (1, 16, 1, 20),
  (1, 16, 2, 3),
  (1, 16, 2, 14)
]

def keysAtPart22 : Array (Key) := #[
  (1, 16, 2, 15),
  (1, 16, 3, 7),
  (1, 16, 3, 8),
  (1, 16, 3, 9),
  (1, 16, 3, 10),
  (1, 16, 3, 11),
  (1, 16, 3, 12),
  (1, 16, 3, 17),
  (1, 16, 3, 18),
  (1, 16, 3, 19),
  (1, 16, 3, 20),
  (1, 16, 7, 8),
  (1, 16, 7, 10),
  (1, 16, 7, 11),
  (1, 16, 7, 14),
  (1, 16, 7, 15),
  (1, 16, 7, 18),
  (1, 16, 7, 20),
  (1, 16, 8, 12),
  (1, 16, 8, 14)
]

def keysAtPart23 : Array (Key) := #[
  (1, 16, 8, 15),
  (1, 16, 8, 17),
  (1, 16, 8, 18),
  (1, 16, 9, 14),
  (1, 16, 9, 15),
  (1, 16, 9, 18),
  (1, 16, 10, 12),
  (1, 16, 10, 14),
  (1, 16, 10, 15),
  (1, 16, 10, 17),
  (1, 16, 10, 18),
  (1, 16, 11, 12),
  (1, 16, 11, 14),
  (1, 16, 11, 15),
  (1, 16, 11, 17),
  (1, 16, 11, 18),
  (1, 16, 12, 14),
  (1, 16, 12, 15),
  (1, 16, 12, 18),
  (1, 16, 12, 20)
]

def keysAtPart24 : Array (Key) := #[
  (1, 16, 13, 18),
  (1, 16, 14, 17),
  (1, 16, 14, 18),
  (1, 16, 14, 19),
  (1, 16, 14, 20),
  (1, 16, 15, 17),
  (1, 16, 15, 18),
  (1, 16, 15, 19),
  (1, 16, 15, 20),
  (1, 16, 17, 18),
  (1, 16, 17, 20),
  (1, 16, 18, 19),
  (1, 16, 18, 20),
  (2, 1439098, 0, 0),
  (2, 1492394, 0, 0),
  (2, 1414485, 0, 0),
  (2, 1566206, 0, 0),
  (2, 178857, 0, 0),
  (2, 1363306, 0, 0),
  (2, 1356629, 0, 0)
]

def keysAtPart25 : Array (Key) := #[
  (2, 1238186, 0, 0),
  (2, 1375583, 0, 0),
  (2, 177323, 0, 0),
  (2, 114810, 0, 0),
  (2, 1167957, 0, 0),
  (2, 184997, 0, 0),
  (2, 229496, 0, 0),
  (2, 1369434, 0, 0),
  (2, 191150, 0, 0),
  (2, 185001, 0, 0),
  (2, 1278648, 0, 0),
  (2, 1215141, 0, 0),
  (2, 1227429, 0, 0),
  (2, 246522, 0, 0),
  (2, 1344320, 0, 0),
  (2, 237816, 0, 0),
  (2, 426144, 0, 0),
  (2, 1369438, 0, 0),
  (2, 1233578, 0, 0),
  (2, 1572095, 0, 0)
]

def keysAtPart26 : Array (Key) := #[
  (2, 124954, 0, 0),
  (2, 1240426, 0, 0),
  (2, 446698, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 260 then (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0))))) else (if i < 400 then (if i < 320 then (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0))) else (if i < 360 then (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0)) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0)))) else (if i < 460 then (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else keysAtPart22[i-440]?.getD (3,0,0,0))) else (if i < 500 then (if i < 480 then keysAtPart23[i-460]?.getD (3,0,0,0) else keysAtPart24[i-480]?.getD (3,0,0,0)) else (if i < 520 then keysAtPart25[i-500]?.getD (3,0,0,0) else keysAtPart26[i-520]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(189, 295), (205, 299), (219, 303), (228, 307), (244, 319), (248, 321), (251, 325), (255, 331), (257, 335), (499, 0)],
  [(523, 333), (499, 334), (238, 317), (254, 327), (500, 0)],
  [(523, 333), (261, 381), (270, 383), (280, 385), (287, 387), (296, 389), (301, 391), (310, 393), (312, 401), (313, 403), (314, 405), (315, 407), (316, 409), (317, 411), (318, 413), (319, 415), (320, 419), (519, 0)],
  [(525, 395), (268, 383), (285, 387), (295, 391), (297, 407), (298, 409), (299, 415), (501, 0)],
  [(525, 395), (277, 383), (294, 387), (309, 391), (325, 401), (333, 405), (341, 411), (344, 415), (345, 417), (518, 0)],
  [(525, 395), (527, 419), (518, 410), (263, 381), (283, 385), (327, 403), (334, 407), (337, 409), (501, 0)],
  [(177, 295), (191, 299), (192, 303), (193, 307), (194, 319), (195, 321), (196, 325), (197, 331), (524, 0)],
  [(179, 295), (198, 299), (207, 303), (208, 307), (209, 319), (210, 321), (211, 325), (212, 331), (524, 0)],
  [(182, 295), (200, 299), (214, 303), (221, 307), (230, 319), (231, 321), (232, 325), (233, 331), (524, 0)],
  [(523, 333), (184, 295), (202, 299), (216, 303), (224, 307), (235, 317), (239, 319), (246, 327), (247, 331), (500, 0)],
  [(525, 395), (527, 419), (266, 383), (278, 387), (279, 391), (281, 403), (282, 409), (283, 411), (284, 415), (495, 0)],
  [(525, 395), (527, 419), (271, 383), (288, 387), (302, 391), (321, 403), (322, 409), (323, 411), (324, 415), (495, 0)],
  [(525, 395), (527, 419), (273, 383), (290, 387), (304, 391), (326, 403), (330, 409), (331, 411), (332, 415), (495, 0)],
  [(525, 395), (527, 419), (533, 385), (534, 401), (535, 405), (528, 416), (265, 381), (336, 407), (339, 409), (501, 0)],
  [(532, 321), (183, 295), (201, 299), (215, 303), (222, 307), (234, 319), (236, 325), (237, 331), (524, 0)],
  [(523, 333), (532, 321), (537, 317), (499, 324), (500, 326), (250, 0)],
  [(258, 383), (259, 387), (260, 391), (262, 403), (264, 415), (536, 0)],
  [(360, 513), (374, 517), (386, 521), (398, 525), (402, 527), (405, 531), (410, 537), (411, 541), (412, 543), (413, 545), (509, 0)],
  [(525, 395), (527, 419), (540, 533), (536, 382), (508, 410), (274, 0)],
  [(27, 97), (71, 113), (75, 115), (507, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(525, 395), (534, 401), (535, 405), (539, 381), (18, 95), (37, 99), (50, 103), (76, 115), (78, 117), (80, 119), (510, 0)],
  [(525, 395), (534, 401), (535, 405), (539, 381), (16, 95), (34, 99), (49, 103), (510, 0)],
  [(0, 87), (12, 97), (13, 101), (14, 105), (15, 111), (16, 113), (17, 115), (18, 121), (19, 125), (507, 0)],
  [(525, 395), (527, 419), (534, 401), (535, 405), (545, 95), (4, 87), (22, 97), (31, 99), (47, 103), (53, 113), (513, 0)],
  [(545, 95), (2, 87), (20, 97), (30, 101), (31, 105), (32, 109), (33, 111), (34, 113), (35, 115), (36, 117), (37, 121), (38, 125), (493, 0)],
  [(507, 112), (59, 107), (73, 123), (505, 0)],
  [(525, 395), (534, 401), (535, 405), (539, 381), (545, 95), (547, 99), (536, 386), (510, 406), (291, 0)],
  [(540, 533), (351, 511), (362, 513), (376, 517), (388, 521), (400, 525), (406, 531), (414, 535), (418, 541), (419, 545), (517, 0)],
  [(525, 395), (527, 419), (540, 533), (347, 511), (364, 515), (370, 519), (371, 523), (372, 527), (377, 539), (508, 0)],
  [(540, 533), (550, 537), (551, 517), (497, 542), (517, 510), (353, 0)],
  [(348, 511), (365, 515), (378, 519), (383, 523), (384, 527), (389, 539), (541, 0)],
  [(525, 395), (527, 419), (540, 533), (346, 511), (355, 515), (356, 519), (357, 523), (358, 527), (363, 539), (508, 0)],
  [(346, 513), (348, 521), (350, 525), (352, 541), (354, 545), (552, 0)],
  [(369, 515), (382, 519), (395, 523), (404, 527), (421, 539), (541, 0)],
  [(540, 533), (550, 537), (349, 511), (357, 513), (366, 515), (371, 517), (379, 519), (383, 521), (390, 525), (391, 531), (392, 535), (393, 539), (394, 541), (395, 545), (496, 0)],
  [(557, 523), (368, 515), (381, 519), (403, 527), (420, 539), (541, 0)],
  [(525, 395), (527, 419), (540, 533), (557, 523), (536, 382), (553, 521), (558, 541), (274, 411), (554, 513), (552, 524), (367, 515), (380, 519), (396, 527), (401, 539), (508, 0)],
  [(543, 121), (544, 113), (549, 102), (3, 87), (21, 97), (39, 101), (48, 111), (507, 0)],
  [(543, 121), (560, 118), (10, 87), (28, 97), (45, 101), (66, 111), (548, 0)],
  [(561, 104), (56, 119), (546, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(543, 121), (562, 114), (8, 87), (26, 97), (43, 101), (54, 105), (60, 107), (64, 111), (77, 123), (505, 0)],
  [(543, 121), (563, 116), (9, 87), (44, 101), (55, 105), (65, 111), (542, 0)],
  [(11, 87), (29, 97), (46, 101), (57, 105), (62, 109), (69, 111), (74, 113), (79, 117), (81, 121), (82, 123), (511, 0)],
  [(565, 125), (536, 386), (564, 406), (291, 0)],
  [(565, 125), (548, 114), (60, 107), (77, 123), (505, 0)],
  [(566, 382), (267, 387), (274, 411), (555, 511), (556, 545), (559, 0)],
  [(540, 533), (550, 537), (361, 513), (375, 517), (387, 521), (399, 525), (415, 541), (416, 543), (417, 545), (497, 0)],
  [(540, 533), (550, 537), (359, 513), (373, 517), (385, 521), (397, 525), (407, 541), (408, 543), (409, 545), (497, 0)],
  [(427, 677), (434, 707), (437, 713), (520, 0)],
  [(523, 333), (531, 315), (532, 321), (537, 317), (571, 675), (522, 700), (439, 677), (484, 713), (520, 0)],
  [(571, 675), (572, 706), (481, 701), (490, 713), (498, 0)],
  [(573, 708), (435, 675), (482, 701), (489, 707), (492, 713), (521, 0)],
  [(523, 333), (531, 315), (532, 321), (537, 317), (432, 675), (445, 679), (453, 687), (471, 697), (472, 701), (473, 703), (474, 707), (475, 709), (522, 0)],
  [(423, 673), (438, 677), (442, 689), (443, 691), (444, 693), (449, 711), (450, 713), (520, 0)],
  [(523, 333), (531, 315), (532, 321), (537, 317), (467, 701), (468, 703), (522, 0)],
  [(523, 333), (531, 315), (532, 321), (537, 317), (576, 679), (522, 700), (577, 693), (424, 673), (459, 689), (463, 691), (483, 711), (572, 0)],
  [(576, 679), (578, 702), (577, 693), (425, 673), (440, 677), (460, 689), (464, 691), (487, 711), (488, 713), (520, 0)],
  [(575, 695), (579, 696), (446, 679), (458, 689), (466, 693), (476, 701), (477, 703), (479, 713), (498, 0)],
  [(575, 695), (580, 706), (447, 679), (461, 689), (469, 693), (481, 701), (485, 703), (490, 713), (498, 0)],
  [(575, 695), (581, 686), (441, 679), (451, 689), (452, 693), (454, 701), (455, 703), (457, 713), (498, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(582, 674), (422, 673), (428, 687), (429, 689), (430, 691), (431, 693), (433, 697), (436, 711), (571, 0)],
  [(181, 295), (199, 299), (213, 303), (226, 327), (229, 335), (575, 695), (583, 708), (426, 673), (448, 679), (456, 687), (462, 689), (465, 691), (470, 693), (478, 697), (480, 699), (486, 703), (491, 711), (574, 0)],
  [(575, 695), (583, 708), (426, 673), (448, 679), (456, 687), (462, 689), (465, 691), (478, 697), (480, 699), (486, 703), (491, 711), (574, 0)],
  [(527, 419), (533, 385), (534, 401), (535, 405), (539, 381), (213, 307), (217, 325), (218, 331), (220, 335), (526, 389), (514, 0)],
  [(523, 333), (531, 315), (532, 321), (537, 317), (431, 675), (444, 679), (452, 687), (466, 697), (467, 701), (468, 703), (469, 707), (470, 709), (522, 0)],
  [(565, 125), (7, 87), (25, 97), (42, 101), (53, 105), (63, 111), (70, 115), (71, 117), (72, 121), (548, 0)],
  [(565, 125), (588, 113), (5, 87), (23, 97), (40, 101), (51, 105), (58, 111), (60, 115), (61, 121), (507, 0)],
  [(100, 255), (117, 259), (133, 263), (142, 269), (154, 273), (167, 281), (170, 283), (172, 287), (173, 293), (494, 0)],
  [(588, 113), (589, 107), (590, 285), (91, 253), (110, 257), (125, 261), (149, 271), (587, 693), (585, 0)],
  [(92, 255), (103, 259), (104, 263), (105, 269), (106, 273), (107, 281), (108, 283), (109, 287), (110, 293), (494, 0)],
  [(93, 255), (111, 259), (119, 263), (120, 269), (121, 273), (122, 281), (123, 283), (124, 287), (125, 293), (494, 0)],
  [(95, 255), (112, 259), (127, 263), (137, 269), (145, 273), (146, 281), (147, 283), (148, 287), (149, 293), (494, 0)],
  [(588, 113), (589, 107), (590, 285), (592, 257), (593, 261), (594, 271), (587, 693), (585, 0)],
  [(588, 113), (589, 107), (590, 285), (592, 257), (593, 261), (594, 271), (595, 326), (584, 307), (242, 319), (253, 331), (538, 0)],
  [(276, 383), (293, 387), (308, 391), (329, 403), (343, 415), (536, 0)],
  [(527, 419), (533, 385), (534, 401), (535, 405), (539, 381), (597, 417), (199, 307), (203, 325), (204, 331), (206, 335), (526, 389), (514, 0)],
  [(527, 419), (533, 385), (534, 401), (535, 405), (539, 381), (569, 535), (570, 531), (588, 113), (589, 107), (590, 285), (592, 257), (593, 261), (594, 271), (597, 417), (526, 389), (584, 307), (568, 390), (269, 383), (286, 387), (300, 393), (305, 407), (306, 411), (307, 413), (586, 303), (598, 299), (596, 294), (186, 325), (188, 331), (514, 0)],
  [(534, 401), (535, 405), (597, 417), (272, 383), (289, 387), (303, 391), (328, 415), (528, 0)],
  [(523, 333), (527, 419), (533, 385), (534, 401), (535, 405), (537, 317), (539, 381), (600, 403), (178, 299), (180, 303), (181, 307), (185, 323), (187, 327), (188, 331), (190, 335), (526, 389), (502, 0)],
  [(527, 419), (533, 385), (534, 401), (535, 405), (539, 381), (597, 417), (600, 403), (526, 389), (586, 303), (598, 299), (514, 324), (538, 318), (241, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(565, 125), (9, 87), (44, 101), (55, 105), (65, 111), (78, 121), (542, 0)],
  [(98, 255), (115, 259), (131, 263), (140, 269), (152, 273), (163, 281), (164, 283), (165, 287), (166, 293), (494, 0)],
  [(96, 255), (113, 259), (129, 263), (138, 269), (150, 273), (157, 281), (158, 283), (159, 287), (160, 293), (494, 0)],
  [(604, 279), (605, 275), (504, 290), (169, 281), (171, 283), (494, 0)],
  [(545, 95), (588, 113), (592, 257), (594, 271), (603, 117), (604, 279), (605, 275), (503, 86), (506, 118), (10, 0)],
  [(597, 417), (600, 403), (603, 117), (599, 414), (275, 383), (292, 387), (311, 393), (335, 407), (338, 409), (340, 411), (342, 413), (586, 303), (601, 295), (596, 0)],
  [(532, 321), (588, 113), (589, 107), (590, 285), (592, 257), (593, 261), (594, 271), (603, 117), (608, 334), (584, 307), (190, 295), (220, 303), (245, 319), (252, 325), (256, 331), (524, 0)],
  [(527, 419), (533, 385), (534, 401), (535, 405), (539, 381), (588, 113), (589, 107), (590, 285), (592, 257), (593, 261), (594, 271), (597, 417), (600, 403), (603, 117), (607, 96), (526, 389), (1, 87), (24, 111), (584, 307), (609, 298), (203, 325), (204, 331), (206, 335), (599, 414), (275, 383), (292, 387), (311, 393), (335, 407), (340, 411), (342, 413), (514, 0)],
  [(603, 117), (8, 87), (26, 97), (43, 101), (54, 105), (64, 111), (76, 121), (567, 0)],
  [(600, 403), (275, 383), (292, 387), (311, 393), (335, 407), (340, 411), (342, 413), (598, 0)],
  [(527, 419), (533, 385), (534, 401), (535, 405), (539, 381), (569, 535), (570, 531), (597, 417), (600, 403), (199, 307), (203, 325), (204, 331), (206, 335), (612, 415), (526, 389), (568, 390), (269, 383), (286, 387), (300, 393), (305, 407), (306, 411), (307, 413), (514, 0)],
  [(83, 255), (84, 259), (85, 263), (86, 269), (87, 273), (88, 281), (89, 283), (90, 287), (91, 293), (494, 0)],
  [(532, 321), (613, 299), (190, 295), (220, 303), (229, 307), (245, 319), (252, 325), (256, 331), (524, 0)],
  [(523, 333), (529, 297), (530, 301), (531, 315), (532, 321), (537, 317), (613, 299), (615, 335), (538, 330), (249, 323), (253, 327), (516, 0)],
  [(533, 385), (534, 401), (535, 405), (539, 381), (597, 417), (600, 403), (615, 335), (269, 383), (286, 387), (295, 389), (300, 393), (305, 407), (306, 411), (307, 413), (514, 0)],
  [(523, 333), (527, 419), (533, 385), (534, 401), (535, 405), (537, 317), (539, 381), (569, 535), (570, 531), (597, 417), (600, 403), (613, 299), (615, 335), (616, 318), (526, 389), (240, 323), (241, 325), (242, 327), (243, 331), (617, 391), (568, 414), (311, 393), (338, 409), (342, 413), (502, 0)],
  [(523, 333), (529, 297), (531, 315), (537, 317), (545, 95), (547, 99), (603, 117), (611, 115), (613, 299), (615, 335), (618, 306), (223, 319), (225, 323), (227, 331), (515, 0)],
  [(523, 333), (527, 419), (533, 385), (534, 401), (535, 405), (537, 317), (539, 381), (569, 535), (570, 531), (597, 417), (600, 403), (613, 299), (615, 335), (180, 303), (181, 307), (185, 323), (186, 325), (187, 327), (188, 331), (526, 389), (617, 391), (568, 414), (311, 393), (338, 409), (342, 413), (502, 0)],
  [(615, 335), (620, 295), (275, 383), (292, 387), (311, 393), (335, 407), (340, 411), (342, 413), (602, 0)],
  [(569, 535), (570, 531), (597, 417), (600, 403), (615, 335), (620, 295), (621, 415), (568, 390), (269, 383), (286, 387), (300, 393), (305, 407), (306, 411), (307, 413), (602, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(565, 125), (588, 113), (611, 115), (620, 295), (619, 118), (10, 87), (45, 101), (56, 105), (80, 121), (507, 0)],
  [(603, 117), (611, 115), (613, 299), (615, 335), (620, 295), (162, 277), (176, 291), (591, 0)],
  [(588, 113), (589, 107), (590, 285), (592, 257), (593, 261), (594, 271), (603, 117), (604, 279), (605, 275), (611, 115), (614, 253), (584, 276), (97, 255), (114, 259), (130, 263), (139, 269), (151, 273), (504, 0)],
  [(213, 303), (226, 327), (623, 96), (1, 87), (624, 293), (625, 290), (102, 255), (118, 259), (144, 269), (156, 273), (606, 0)],
  [(588, 113), (603, 117), (6, 87), (24, 97), (41, 101), (52, 105), (67, 121), (68, 123), (512, 0)],
  [(102, 255), (118, 259), (135, 263), (144, 269), (156, 273), (169, 281), (171, 283), (174, 287), (176, 293), (494, 0)],
  [(604, 279), (605, 275), (628, 291), (97, 255), (114, 259), (130, 263), (139, 269), (151, 273), (161, 287), (504, 0)],
  [(620, 295), (627, 111), (94, 263), (99, 283), (101, 287), (626, 307), (618, 302), (622, 330), (218, 0)],
  [(611, 115), (614, 253), (628, 291), (629, 277), (630, 255), (126, 269), (128, 273), (132, 281), (134, 287), (136, 293), (610, 0)],
  [(620, 295), (627, 111), (631, 263), (626, 307), (618, 302), (622, 330), (218, 0)],
  [(604, 279), (605, 275), (628, 291), (630, 255), (631, 263), (632, 282), (116, 259), (141, 269), (153, 273), (504, 0)],
  [(545, 95), (592, 257), (594, 271), (603, 117), (604, 279), (605, 275), (611, 115), (613, 299), (614, 253), (615, 335), (627, 111), (628, 291), (629, 277), (630, 255), (633, 286), (608, 86), (143, 269), (155, 273), (168, 281), (175, 293), (1, 97), (10, 119), (506, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 583 then (if i < 543 then hintsAtPart0[i-523]?.getD [] else (if i < 563 then hintsAtPart1[i-543]?.getD [] else hintsAtPart2[i-563]?.getD [])) else (if i < 603 then hintsAtPart3[i-583]?.getD [] else (if i < 623 then hintsAtPart4[i-603]?.getD [] else hintsAtPart5[i-623]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (523+i)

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
theorem allSeedsChunk512 : (List.range' 512 11).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 523) : testSeed i = true := by
  have partition : List.range 523 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 11) := by decide +kernel
  have all : (List.range 523).all testSeed = true := by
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
theorem allRupChunk72 : (List.range' 72 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk84 : (List.range' 84 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk96 : (List.range' 96 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk108 : (List.range' 108 4).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 112) : testRup i = true := by
  have partition : List.range 112 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 4) := by decide +kernel
  have all : (List.range 112).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 523 634 allSeeds
  · intro j lo hi
    have check := allRup (j-523) (by omega)
    have e : 523+(j-523) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30655_aux

theorem PEqualNP.Outside.L_lib_30655 :
    let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 5], [15, 16], [6, 17], [7, 18], [8, 9], [19, 20], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [5, 6, 16], [5, 6], [6, 7], [7, 8], [9, 10, 20], [9, 10]]
    ∀ M : List (List ℕ), M.length = 21 →
      (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 15 ∧ q 0 = 19 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30655_aux.verified M hM
