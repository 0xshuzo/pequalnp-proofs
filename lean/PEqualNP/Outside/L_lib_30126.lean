import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30126_aux

def base : List (List ℕ) := [[3, 10], [0, 7], [4, 5], [2, 4], [5, 11], [1, 6], [0, 1], [0, 8], [3, 9], [0, 3], [2, 3], [5, 12], [6, 13], [5, 6]]
def n : ℕ := 14
def s : ℕ := 1
def t : ℕ := 3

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
  [5, 13],
  [5, 23],
  [5, 25],
  [5, 27],
  [9, 5],
  [9, 11],
  [9, 15],
  [9, 17],
  [9, 19],
  [11, 9],
  [11, 25],
  [13, 5],
  [13, 9],
  [13, 11],
  [13, 15],
  [13, 17],
  [13, 19],
  [13, 23],
  [13, 25]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [13, 27],
  [23, 5],
  [23, 11],
  [23, 13],
  [23, 15],
  [23, 17],
  [23, 19],
  [25, 11],
  [25, 15],
  [25, 17],
  [25, 19],
  [57, 63],
  [57, 71],
  [57, 73],
  [57, 75],
  [57, 79],
  [57, 81],
  [57, 83],
  [59, 63],
  [59, 71]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [59, 73],
  [59, 75],
  [59, 79],
  [59, 81],
  [59, 83],
  [63, 57],
  [63, 59],
  [63, 69],
  [63, 71],
  [63, 73],
  [63, 75],
  [63, 77],
  [63, 79],
  [63, 81],
  [63, 83],
  [69, 63],
  [69, 71],
  [69, 73],
  [69, 75],
  [69, 79]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [69, 81],
  [69, 83],
  [75, 63],
  [75, 79],
  [75, 81],
  [75, 83],
  [79, 59],
  [79, 71],
  [79, 73],
  [79, 75],
  [79, 83],
  [81, 57],
  [81, 63],
  [81, 69],
  [81, 71],
  [81, 73],
  [83, 59],
  [83, 71],
  [83, 73],
  [83, 75]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [83, 79],
  [141, 149],
  [141, 155],
  [141, 157],
  [141, 159],
  [141, 163],
  [141, 165],
  [145, 149],
  [145, 155],
  [145, 157],
  [145, 159],
  [145, 163],
  [145, 165],
  [155, 141],
  [155, 149],
  [155, 163],
  [155, 165],
  [155, 167],
  [157, 141],
  [157, 149]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [157, 161],
  [157, 163],
  [157, 165],
  [157, 167],
  [159, 141],
  [159, 145],
  [159, 149],
  [159, 161],
  [159, 163],
  [159, 165],
  [159, 167],
  [161, 149],
  [161, 155],
  [161, 157],
  [161, 159],
  [161, 163],
  [161, 165],
  [173, 177],
  [173, 185],
  [173, 187]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [173, 191],
  [173, 193],
  [173, 195],
  [179, 173],
  [179, 185],
  [179, 187],
  [179, 189],
  [179, 191],
  [179, 193],
  [179, 195],
  [183, 173],
  [183, 179],
  [183, 189],
  [185, 173],
  [185, 179],
  [185, 189],
  [187, 173],
  [187, 179],
  [187, 189],
  [189, 173]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [189, 177],
  [189, 179],
  [189, 185],
  [189, 187],
  [189, 191],
  [189, 193],
  [189, 195],
  [257, 261],
  [257, 265],
  [257, 275],
  [257, 277],
  [261, 265],
  [261, 275],
  [261, 277],
  [263, 261],
  [263, 265],
  [263, 275],
  [263, 277],
  [265, 257],
  [265, 263]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [265, 275],
  [265, 277],
  [273, 261],
  [273, 265],
  [273, 275],
  [273, 277],
  [275, 257],
  [275, 263],
  [275, 273],
  [279, 261],
  [279, 265],
  [279, 275],
  [279, 277],
  [289, 291],
  [289, 293],
  [289, 295],
  [289, 297],
  [289, 299],
  [289, 307],
  [291, 289]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [291, 293],
  [291, 297],
  [291, 303],
  [291, 305],
  [293, 289],
  [293, 291],
  [293, 295],
  [293, 299],
  [293, 303],
  [293, 305],
  [293, 307],
  [297, 291],
  [297, 293],
  [297, 303],
  [297, 305],
  [297, 307],
  [303, 295],
  [303, 299],
  [303, 307],
  [305, 295]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [305, 299],
  [305, 307],
  [365, 369],
  [369, 365],
  [371, 365],
  [371, 367],
  [371, 369],
  [371, 385],
  [373, 365],
  [373, 367],
  [373, 369],
  [373, 385],
  [385, 365],
  [385, 371],
  [385, 373],
  [4, 8, 10, 14, 16, 18, 22, 24, 26, 140],
  [8, 12, 22, 24, 26, 172, 178, 182, 184, 186],
  [154, 156, 158, 256, 260, 262, 272, 274, 276, 278],
  [172, 178, 188],
  [62, 70, 72, 74, 78, 80, 82, 140, 144, 160]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [364, 366, 368, 384],
  [182, 184, 186, 188, 288, 290, 292, 302, 304, 306],
  [140, 154, 156, 158, 160, 288, 290, 302, 304, 306],
  [62, 78, 80, 82, 140, 144, 154, 156, 158, 160],
  [58, 70, 72, 74, 78, 256, 264, 272, 276, 278],
  [148, 154, 156, 158, 162, 164, 256, 262, 272, 278],
  [140, 160, 162, 164, 288, 290, 294, 296, 298, 306],
  [140, 148, 160, 162, 164, 290, 294, 296, 298, 306],
  [4, 8, 12, 22, 24, 178, 182, 184, 186, 194],
  [58, 70, 72, 74, 82, 256, 264, 272, 274, 276],
  [178, 182, 186, 188, 194, 288, 292, 296, 302, 304],
  [260, 264, 274, 276],
  [4, 10, 14, 16, 18, 140, 148, 162, 164, 166],
  [4, 10, 12, 176, 182, 184, 186, 190, 192, 194, 368, 370, 384],
  [56, 62, 68, 260, 262, 264, 364, 370, 372],
  [62, 68, 172, 182, 184, 186, 188, 190, 192, 194, 370, 372],
  [176, 182, 184, 186, 188, 190, 192, 194, 290, 292, 368, 370],
  [56, 58, 68, 70, 72, 74, 76, 78, 80, 82],
  [183],
  [141, 256, 262, 272, 278]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [148, 154, 156, 158, 256, 262, 272, 278, 288, 290, 302, 304, 306],
  [140, 157, 288, 290, 294, 296, 298, 306],
  [156, 161, 256, 262, 272, 278, 288, 290, 302, 304, 306],
  [140, 155, 160, 290, 294, 296, 298, 306],
  [275, 278, 288, 290, 294, 296, 298, 302, 304, 306],
  [279],
  [154, 156, 158, 260, 272, 274, 276],
  [59, 140, 144, 160],
  [23, 140, 148, 162, 164, 166],
  [4, 8, 12, 22, 24, 189],
  [4, 8, 12, 22, 24, 178],
  [178, 188, 288, 290, 292, 302, 304, 306],
  [5, 172, 178, 184, 186],
  [4, 8, 22, 24, 140, 189],
  [9, 140, 148, 162, 164, 166],
  [273],
  [75, 140, 144, 154, 156, 158, 160],
  [56, 62, 68, 260, 262, 264, 385],
  [4, 10, 12, 56, 62, 68, 176, 184, 186, 190, 192, 194, 260, 262, 264, 370, 372],
  [371]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [56, 62, 68, 260, 264, 364, 372],
  [79, 256, 264, 274, 276],
  [145, 256, 262],
  [161, 256, 262],
  [83, 256, 264, 276],
  [62, 78, 140, 144, 154, 156, 158, 160, 256, 264, 276],
  [13, 140, 148, 162, 164, 166],
  [373],
  [4, 8, 12, 22, 24, 62, 68, 140],
  [4, 62, 68, 140, 148, 162, 164, 166],
  [62, 68, 179],
  [178, 188, 291],
  [140, 160, 162, 164, 288, 290, 296, 303],
  [140, 160, 162, 164, 178, 188, 288, 292, 296],
  [56, 62, 68, 263, 364],
  [56, 62, 68, 140, 162, 164, 188, 288, 292, 296],
  [154, 156, 158, 257],
  [56, 62, 68, 140, 148, 162, 164, 188, 288, 296],
  [56, 62, 68, 140, 148, 162, 164, 188, 288],
  [56, 62, 68, 140, 148, 162, 164, 188]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [81, 140, 148, 162, 164, 166],
  [140, 148, 162, 164, 166, 189],
  [62, 70, 72, 74, 78, 80, 82, 140, 256, 262],
  [257],
  [57, 140, 262],
  [69, 140, 262],
  [56, 62, 68, 155],
  [56, 62, 68, 140, 148, 162, 164, 166],
  [23, 56, 62, 68, 176, 184, 186, 190, 192, 194, 260, 262, 264],
  [79, 261],
  [185],
  [263],
  [159],
  [63],
  [157],
  [187],
  [293],
  [260, 364],
  [261],
  [13, 189]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [189, 264],
  [188],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i-0]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD []))) else (if i < 240 then (if i < 200 then (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD []) else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD [])) else (if i < 280 then (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []) else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD []))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 4),
  (1, 0, 2, 6),
  (1, 0, 2, 11),
  (1, 0, 2, 12),
  (1, 0, 2, 13),
  (1, 0, 4, 2),
  (1, 0, 4, 5),
  (1, 0, 4, 7),
  (1, 0, 4, 8),
  (1, 0, 4, 9),
  (1, 0, 5, 4),
  (1, 0, 5, 12),
  (1, 0, 6, 2),
  (1, 0, 6, 4),
  (1, 0, 6, 5),
  (1, 0, 6, 7),
  (1, 0, 6, 8),
  (1, 0, 6, 9),
  (1, 0, 6, 11),
  (1, 0, 6, 12)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 6, 13),
  (1, 0, 11, 2),
  (1, 0, 11, 5),
  (1, 0, 11, 6),
  (1, 0, 11, 7),
  (1, 0, 11, 8),
  (1, 0, 11, 9),
  (1, 0, 12, 5),
  (1, 0, 12, 7),
  (1, 0, 12, 8),
  (1, 0, 12, 9),
  (1, 2, 0, 3),
  (1, 2, 0, 7),
  (1, 2, 0, 8),
  (1, 2, 0, 9),
  (1, 2, 0, 11),
  (1, 2, 0, 12),
  (1, 2, 0, 13),
  (1, 2, 1, 3),
  (1, 2, 1, 7)
]

def keysAtPart2 : Array (Key) := #[
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 11),
  (1, 2, 1, 12),
  (1, 2, 1, 13),
  (1, 2, 3, 0),
  (1, 2, 3, 1),
  (1, 2, 3, 6),
  (1, 2, 3, 7),
  (1, 2, 3, 8),
  (1, 2, 3, 9),
  (1, 2, 3, 10),
  (1, 2, 3, 11),
  (1, 2, 3, 12),
  (1, 2, 3, 13),
  (1, 2, 6, 3),
  (1, 2, 6, 7),
  (1, 2, 6, 8),
  (1, 2, 6, 9),
  (1, 2, 6, 11)
]

def keysAtPart3 : Array (Key) := #[
  (1, 2, 6, 12),
  (1, 2, 6, 13),
  (1, 2, 9, 3),
  (1, 2, 9, 11),
  (1, 2, 9, 12),
  (1, 2, 9, 13),
  (1, 2, 11, 1),
  (1, 2, 11, 7),
  (1, 2, 11, 8),
  (1, 2, 11, 9),
  (1, 2, 11, 13),
  (1, 2, 12, 0),
  (1, 2, 12, 3),
  (1, 2, 12, 6),
  (1, 2, 12, 7),
  (1, 2, 12, 8),
  (1, 2, 13, 1),
  (1, 2, 13, 7),
  (1, 2, 13, 8),
  (1, 2, 13, 9)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 13, 11),
  (1, 5, 0, 4),
  (1, 5, 0, 7),
  (1, 5, 0, 8),
  (1, 5, 0, 9),
  (1, 5, 0, 11),
  (1, 5, 0, 12),
  (1, 5, 2, 4),
  (1, 5, 2, 7),
  (1, 5, 2, 8),
  (1, 5, 2, 9),
  (1, 5, 2, 11),
  (1, 5, 2, 12),
  (1, 5, 7, 0),
  (1, 5, 7, 4),
  (1, 5, 7, 11),
  (1, 5, 7, 12),
  (1, 5, 7, 13),
  (1, 5, 8, 0),
  (1, 5, 8, 4)
]

def keysAtPart5 : Array (Key) := #[
  (1, 5, 8, 10),
  (1, 5, 8, 11),
  (1, 5, 8, 12),
  (1, 5, 8, 13),
  (1, 5, 9, 0),
  (1, 5, 9, 2),
  (1, 5, 9, 4),
  (1, 5, 9, 10),
  (1, 5, 9, 11),
  (1, 5, 9, 12),
  (1, 5, 9, 13),
  (1, 5, 10, 4),
  (1, 5, 10, 7),
  (1, 5, 10, 8),
  (1, 5, 10, 9),
  (1, 5, 10, 11),
  (1, 5, 10, 12),
  (1, 6, 2, 4),
  (1, 6, 2, 8),
  (1, 6, 2, 9)
]

def keysAtPart6 : Array (Key) := #[
  (1, 6, 2, 11),
  (1, 6, 2, 12),
  (1, 6, 2, 13),
  (1, 6, 5, 2),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 7, 2),
  (1, 6, 7, 5),
  (1, 6, 7, 10),
  (1, 6, 8, 2),
  (1, 6, 8, 5),
  (1, 6, 8, 10),
  (1, 6, 9, 2),
  (1, 6, 9, 5),
  (1, 6, 9, 10),
  (1, 6, 10, 2)
]

def keysAtPart7 : Array (Key) := #[
  (1, 6, 10, 4),
  (1, 6, 10, 5),
  (1, 6, 10, 8),
  (1, 6, 10, 9),
  (1, 6, 10, 11),
  (1, 6, 10, 12),
  (1, 6, 10, 13),
  (1, 9, 2, 4),
  (1, 9, 2, 6),
  (1, 9, 2, 11),
  (1, 9, 2, 12),
  (1, 9, 4, 6),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 5, 4),
  (1, 9, 5, 6),
  (1, 9, 5, 11),
  (1, 9, 5, 12),
  (1, 9, 6, 2),
  (1, 9, 6, 5)
]

def keysAtPart8 : Array (Key) := #[
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 10, 4),
  (1, 9, 10, 6),
  (1, 9, 10, 11),
  (1, 9, 10, 12),
  (1, 9, 11, 2),
  (1, 9, 11, 5),
  (1, 9, 11, 10),
  (1, 9, 13, 4),
  (1, 9, 13, 6),
  (1, 9, 13, 11),
  (1, 9, 13, 12),
  (1, 10, 4, 5),
  (1, 10, 4, 6),
  (1, 10, 4, 7),
  (1, 10, 4, 8),
  (1, 10, 4, 9),
  (1, 10, 4, 13),
  (1, 10, 5, 4)
]

def keysAtPart9 : Array (Key) := #[
  (1, 10, 5, 6),
  (1, 10, 5, 8),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 6, 4),
  (1, 10, 6, 5),
  (1, 10, 6, 7),
  (1, 10, 6, 9),
  (1, 10, 6, 11),
  (1, 10, 6, 12),
  (1, 10, 6, 13),
  (1, 10, 8, 5),
  (1, 10, 8, 6),
  (1, 10, 8, 11),
  (1, 10, 8, 12),
  (1, 10, 8, 13),
  (1, 10, 11, 7),
  (1, 10, 11, 9),
  (1, 10, 11, 13),
  (1, 10, 12, 7)
]

def keysAtPart10 : Array (Key) := #[
  (1, 10, 12, 9),
  (1, 10, 12, 13),
  (1, 13, 0, 2),
  (1, 13, 2, 0),
  (1, 13, 3, 0),
  (1, 13, 3, 1),
  (1, 13, 3, 2),
  (1, 13, 3, 10),
  (1, 13, 4, 0),
  (1, 13, 4, 1),
  (1, 13, 4, 2),
  (1, 13, 4, 10),
  (1, 13, 10, 0),
  (1, 13, 10, 3),
  (1, 13, 10, 4),
  (2, 67, 0, 0),
  (2, 935, 0, 0),
  (2, 962, 0, 0),
  (2, 1063, 0, 0),
  (2, 1095, 0, 0)
]

def keysAtPart11 : Array (Key) := #[
  (2, 1127, 0, 0),
  (2, 1923, 0, 0),
  (2, 1987, 0, 0),
  (2, 1991, 0, 0),
  (2, 2994, 0, 0),
  (2, 7122, 0, 0),
  (2, 7235, 0, 0),
  (2, 7251, 0, 0),
  (2, 9123, 0, 0),
  (2, 9138, 0, 0),
  (2, 9891, 0, 0),
  (2, 10150, 0, 0),
  (2, 14419, 0, 0),
  (2, 15251, 0, 0),
  (2, 16262, 0, 0),
  (2, 16263, 0, 0),
  (2, 16275, 0, 0),
  (2, 16371, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i-0]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(130, 173), (131, 179), (132, 189), (218, 0)],
  [(81, 149), (82, 155), (83, 157), (84, 159), (85, 163), (86, 165), (225, 0)],
  [(239, 141), (222, 160), (115, 163), (116, 165), (225, 0)],
  [(100, 161), (101, 163), (102, 165), (226, 0)],
  [(111, 149), (112, 155), (114, 159), (240, 0)],
  [(94, 149), (95, 163), (96, 165), (227, 0)],
  [(166, 257), (167, 263), (168, 273), (239, 141), (241, 157), (242, 161), (243, 155), (222, 158), (106, 149), (108, 163), (109, 165), (227, 0)],
  [(169, 261), (170, 265), (171, 275), (172, 277), (231, 0)],
  [(245, 279), (231, 264), (158, 257), (159, 263), (217, 0)],
  [(38, 63), (39, 71), (40, 73), (41, 75), (42, 79), (43, 81), (44, 83), (219, 0)],
  [(21, 5), (22, 11), (24, 15), (25, 17), (26, 19), (232, 0)],
  [(238, 183), (141, 179), (142, 185), (143, 187), (146, 195), (228, 0)],
  [(238, 183), (249, 189), (218, 172), (118, 185), (119, 187), (122, 195), (228, 0)],
  [(238, 183), (218, 172), (118, 185), (119, 187), (221, 0)],
  [(238, 183), (0, 9), (1, 13), (2, 23), (3, 25), (4, 27), (216, 0)],
  [(249, 12), (14, 11), (15, 15), (16, 17), (17, 19), (20, 27), (215, 0)],
  [(5, 5), (6, 11), (7, 15), (8, 17), (9, 19), (232, 0)],
  [(162, 261), (163, 265), (164, 275), (165, 277), (231, 0)],
  [(62, 63), (63, 79), (64, 81), (65, 83), (223, 0)],
  [(212, 365), (213, 371), (214, 373), (234, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(238, 183), (257, 385), (234, 364), (233, 368), (202, 0)],
  [(204, 365), (205, 367), (206, 369), (207, 385), (220, 0)],
  [(259, 371), (234, 262), (156, 275), (157, 277), (231, 0)],
  [(255, 273), (66, 59), (67, 71), (68, 73), (69, 75), (70, 83), (229, 0)],
  [(245, 279), (255, 273), (87, 149), (88, 155), (89, 157), (90, 159), (91, 163), (92, 165), (225, 0)],
  [(245, 279), (255, 273), (111, 149), (112, 155), (113, 157), (114, 159), (115, 163), (116, 165), (225, 0)],
  [(245, 279), (255, 273), (76, 59), (77, 71), (78, 73), (79, 75), (80, 79), (224, 0)],
  [(245, 279), (255, 273), (264, 83), (256, 75), (247, 59), (223, 80), (74, 71), (75, 73), (224, 0)],
  [(12, 5), (14, 11), (15, 15), (16, 17), (17, 19), (232, 0)],
  [(208, 365), (209, 367), (210, 369), (211, 385), (220, 0)],
  [(238, 183), (259, 371), (267, 373), (253, 189), (250, 178), (123, 173), (124, 185), (125, 187), (127, 191), (128, 193), (129, 195), (235, 0)],
  [(254, 9), (248, 23), (266, 13), (268, 24), (27, 11), (28, 15), (29, 17), (30, 19), (232, 0)],
  [(238, 183), (259, 371), (267, 373), (123, 173), (124, 185), (125, 187), (126, 189), (127, 191), (128, 193), (129, 195), (235, 0)],
  [(238, 183), (179, 289), (180, 293), (181, 297), (182, 303), (183, 305), (218, 172), (119, 187), (122, 195), (230, 0)],
  [(196, 295), (197, 299), (198, 307), (226, 0)],
  [(238, 183), (218, 172), (271, 291), (119, 187), (122, 195), (272, 303), (230, 304), (199, 295), (200, 299), (201, 307), (226, 0)],
  [(267, 373), (154, 261), (155, 265), (260, 0)],
  [(238, 183), (259, 371), (267, 373), (270, 179), (271, 291), (218, 172), (273, 160), (117, 177), (118, 185), (119, 187), (120, 191), (121, 193), (122, 195), (236, 368), (203, 365), (274, 263), (263, 256), (147, 261), (148, 265), (260, 0)],
  [(147, 261), (148, 265), (149, 275), (150, 277), (231, 0)],
  [(245, 279), (255, 273), (275, 292), (270, 179), (271, 291), (186, 295), (187, 299), (188, 303), (189, 305), (190, 307), (227, 160), (241, 157), (244, 275), (112, 155), (114, 159), (276, 257), (240, 262), (154, 261), (155, 265), (157, 277), (231, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(277, 296), (270, 179), (191, 291), (192, 293), (193, 303), (194, 305), (195, 307), (251, 0)],
  [(238, 183), (245, 279), (255, 273), (259, 371), (278, 288), (270, 179), (173, 291), (174, 293), (175, 295), (176, 297), (177, 299), (178, 307), (218, 172), (227, 160), (117, 177), (118, 185), (119, 187), (120, 191), (121, 193), (122, 195), (112, 155), (113, 157), (114, 159), (236, 368), (276, 257), (203, 365), (225, 262), (274, 0)],
  [(238, 183), (71, 57), (72, 63), (73, 69), (269, 4), (266, 13), (248, 23), (254, 9), (270, 179), (279, 188), (3, 25), (4, 27), (139, 173), (142, 185), (143, 187), (216, 0)],
  [(139, 173), (141, 179), (142, 185), (143, 187), (248, 23), (254, 9), (252, 5), (253, 24), (27, 11), (28, 15), (29, 17), (30, 19), (232, 0)],
  [(262, 145), (263, 161), (219, 0)],
  [(147, 261), (148, 265), (149, 275), (150, 277), (231, 0)],
  [(283, 257), (31, 63), (32, 71), (33, 73), (34, 75), (35, 79), (36, 81), (37, 83), (282, 0)],
  [(283, 257), (55, 63), (56, 71), (57, 73), (58, 75), (59, 79), (60, 81), (61, 83), (282, 0)],
  [(93, 141), (94, 149), (95, 163), (96, 165), (97, 167), (279, 188), (281, 0)],
  [(281, 189), (279, 0)],
  [(259, 371), (267, 373), (21, 5), (22, 11), (23, 13), (258, 0)],
  [(283, 257), (151, 265), (152, 275), (153, 277), (261, 0)],
  [(133, 173), (134, 179), (135, 189), (218, 0)],
  [(154, 261), (155, 265), (156, 275), (157, 277), (231, 0)],
  [(291, 263), (104, 141), (105, 145), (106, 149), (107, 161), (108, 163), (109, 165), (110, 167), (284, 57), (285, 69), (247, 59), (287, 62), (280, 81), (48, 71), (49, 73), (50, 75), (51, 77), (52, 79), (54, 83), (237, 0)],
  [(45, 57), (46, 59), (47, 69), (48, 71), (49, 73), (50, 75), (51, 77), (52, 79), (53, 81), (54, 83), (237, 0)],
  [(291, 263), (293, 63), (98, 141), (99, 149), (101, 163), (102, 165), (103, 167), (284, 57), (285, 69), (287, 0)],
  [(136, 173), (137, 179), (138, 189), (218, 0)],
  [(245, 279), (255, 273), (283, 257), (291, 263), (292, 159), (293, 63), (294, 157), (184, 289), (185, 291), (188, 303), (189, 305), (190, 307), (239, 141), (263, 161), (284, 57), (285, 69), (286, 155), (222, 0)],
  [(245, 279), (255, 273), (259, 371), (267, 373), (283, 257), (291, 263), (292, 159), (293, 63), (294, 157), (239, 141), (284, 57), (285, 69), (286, 155), (234, 264), (160, 275), (161, 277), (246, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(245, 279), (255, 273), (283, 257), (291, 263), (292, 159), (293, 63), (294, 157), (151, 265), (153, 277), (289, 79), (239, 141), (262, 145), (263, 161), (284, 57), (285, 69), (286, 155), (265, 0)],
  [(245, 279), (255, 273), (283, 257), (291, 263), (12, 5), (13, 9), (14, 11), (15, 15), (16, 17), (17, 19), (18, 23), (19, 25), (20, 27), (239, 141), (215, 0)],
  [(245, 279), (255, 273), (259, 371), (267, 373), (283, 257), (290, 185), (291, 263), (293, 63), (295, 187), (298, 261), (139, 173), (140, 177), (141, 179), (144, 191), (145, 193), (146, 195), (299, 13), (239, 141), (284, 57), (285, 69), (252, 5), (288, 23), (258, 10), (10, 9), (11, 25), (249, 0)],
  [(238, 183), (245, 279), (255, 273), (259, 371), (283, 257), (290, 185), (291, 263), (293, 63), (295, 187), (296, 293), (298, 261), (239, 141), (285, 69), (270, 179), (297, 364), (271, 291), (218, 172), (202, 369), (117, 177), (120, 191), (121, 193), (122, 195), (236, 0)],
  [(245, 279), (255, 273), (283, 257), (291, 263), (292, 159), (293, 63), (294, 157), (298, 261), (301, 188), (239, 141), (284, 57), (285, 69), (286, 155), (300, 264), (160, 275), (161, 277), (246, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 278 then (if i < 258 then hintsAtPart0[i-238]?.getD [] else hintsAtPart1[i-258]?.getD []) else (if i < 298 then hintsAtPart2[i-278]?.getD [] else hintsAtPart3[i-298]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (238+i)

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
theorem allSeedsChunk224 : (List.range' 224 14).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 238) : testSeed i = true := by
  have partition : List.range 238 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 14) := by decide +kernel
  have all : (List.range 238).all testSeed = true := by
    simp only [partition, List.all_append, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224]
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
theorem allRupChunk60 : (List.range' 60 5).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 65) : testRup i = true := by
  have partition : List.range 65 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 5) := by decide +kernel
  have all : (List.range 65).all testRup = true := by
    simp only [partition, List.all_append, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)

set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 238 302 allSeeds
  · intro j lo hi
    have check := allRup (j-238) (by omega)
    have e : 238+(j-238) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30126_aux

theorem PEqualNP.Outside.L_lib_30126 : (
  let N : List (List ℕ) := [[3, 10], [0, 7], [4, 5], [2, 4], [5, 11], [1, 6], [0, 1], [0, 8], [3, 9], [0, 3], [2, 3], [5, 12], [6, 13], [5, 6]]
  ∀ M : List (List ℕ), M.length = 14 →
    (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30126_aux.verified M hM
