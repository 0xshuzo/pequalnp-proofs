import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30659_aux
def base : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [4, 14], [5, 15], [16, 17], [7, 18], [8, 9], [9, 10], [10, 19], [0, 1], [1, 2, 12], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7, 17], [6, 7], [7, 8], [0, 10]]
def n : ℕ := 20
def s : ℕ := 8
def t : ℕ := 11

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
  [81, 83],
  [81, 97],
  [81, 101],
  [81, 107],
  [81, 117],
  [83, 91],
  [83, 93],
  [83, 95],
  [83, 97],
  [83, 99],
  [83, 101],
  [83, 105],
  [83, 109],
  [83, 111],
  [83, 113],
  [83, 115],
  [83, 117],
  [83, 119],
  [91, 93],
  [91, 97]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [91, 101],
  [91, 107],
  [91, 111],
  [91, 113],
  [91, 117],
  [93, 97],
  [93, 101],
  [93, 103],
  [93, 107],
  [93, 109],
  [93, 111],
  [93, 117],
  [95, 97],
  [95, 101],
  [95, 107],
  [95, 117],
  [97, 99],
  [97, 101],
  [97, 103],
  [97, 105]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [97, 107],
  [97, 109],
  [97, 111],
  [97, 113],
  [97, 115],
  [97, 117],
  [97, 119],
  [99, 101],
  [99, 107],
  [99, 117],
  [101, 103],
  [101, 105],
  [101, 107],
  [101, 109],
  [101, 111],
  [101, 113],
  [101, 115],
  [101, 117],
  [101, 119],
  [103, 111]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [103, 117],
  [105, 107],
  [105, 117],
  [107, 109],
  [107, 111],
  [107, 113],
  [107, 115],
  [107, 117],
  [107, 119],
  [109, 111],
  [109, 113],
  [109, 117],
  [111, 117],
  [113, 115],
  [113, 117],
  [115, 117],
  [117, 119],
  [161, 163],
  [161, 167],
  [161, 173]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [161, 177],
  [161, 181],
  [161, 187],
  [161, 189],
  [161, 193],
  [161, 197],
  [163, 165],
  [163, 175],
  [163, 179],
  [163, 183],
  [163, 185],
  [163, 193],
  [163, 195],
  [163, 199],
  [165, 167],
  [165, 173],
  [165, 177],
  [165, 181],
  [165, 187],
  [165, 189]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [165, 197],
  [167, 175],
  [167, 179],
  [167, 183],
  [167, 185],
  [167, 193],
  [167, 195],
  [167, 199],
  [173, 175],
  [173, 179],
  [173, 183],
  [173, 185],
  [173, 193],
  [173, 195],
  [173, 199],
  [175, 177],
  [175, 181],
  [175, 187],
  [175, 189],
  [175, 193]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [175, 197],
  [177, 179],
  [177, 183],
  [177, 185],
  [177, 193],
  [177, 195],
  [177, 199],
  [179, 181],
  [179, 187],
  [179, 189],
  [179, 193],
  [179, 197],
  [181, 183],
  [181, 185],
  [181, 193],
  [181, 195],
  [181, 199],
  [183, 187],
  [183, 189],
  [183, 193]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [183, 197],
  [185, 187],
  [185, 189],
  [185, 193],
  [185, 197],
  [187, 193],
  [187, 195],
  [187, 199],
  [189, 193],
  [189, 195],
  [189, 199],
  [193, 195],
  [193, 197],
  [195, 197],
  [197, 199],
  [241, 243],
  [241, 247],
  [241, 251],
  [241, 257],
  [241, 259]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [241, 261],
  [241, 267],
  [241, 269],
  [241, 275],
  [241, 279],
  [243, 245],
  [243, 257],
  [243, 259],
  [243, 261],
  [243, 265],
  [243, 273],
  [243, 279],
  [245, 247],
  [245, 251],
  [245, 257],
  [245, 261],
  [245, 267],
  [245, 269],
  [245, 275],
  [245, 279]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [247, 257],
  [247, 259],
  [247, 261],
  [247, 265],
  [247, 273],
  [247, 279],
  [251, 257],
  [251, 259],
  [251, 261],
  [251, 265],
  [251, 273],
  [251, 279],
  [257, 259],
  [257, 263],
  [257, 265],
  [257, 267],
  [257, 269],
  [257, 273],
  [257, 275],
  [257, 279]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [259, 261],
  [259, 267],
  [259, 269],
  [259, 275],
  [261, 265],
  [261, 267],
  [261, 273],
  [261, 279],
  [265, 267],
  [265, 269],
  [265, 275],
  [267, 273],
  [267, 279],
  [269, 273],
  [269, 279],
  [273, 275],
  [275, 279],
  [281, 285],
  [281, 289],
  [281, 293]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [281, 311],
  [281, 313],
  [281, 317],
  [281, 319],
  [285, 289],
  [285, 293],
  [285, 301],
  [285, 305],
  [285, 311],
  [285, 313],
  [285, 315],
  [285, 317],
  [285, 319],
  [289, 293],
  [289, 301],
  [289, 305],
  [289, 313],
  [289, 317],
  [289, 319],
  [293, 301]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [293, 305],
  [293, 311],
  [293, 317],
  [293, 319],
  [301, 311],
  [301, 313],
  [301, 317],
  [305, 311],
  [305, 313],
  [305, 317],
  [305, 319],
  [311, 313],
  [311, 317],
  [311, 319],
  [313, 315],
  [313, 317],
  [313, 319],
  [315, 319],
  [317, 319],
  [361, 363]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [361, 367],
  [361, 371],
  [361, 375],
  [361, 383],
  [361, 387],
  [361, 389],
  [361, 395],
  [361, 397],
  [363, 365],
  [363, 377],
  [363, 385],
  [363, 395],
  [363, 397],
  [365, 367],
  [365, 371],
  [365, 375],
  [365, 383],
  [365, 387],
  [365, 389],
  [365, 395]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [367, 377],
  [367, 385],
  [367, 395],
  [367, 397],
  [369, 371],
  [369, 377],
  [369, 389],
  [371, 373],
  [371, 377],
  [371, 385],
  [371, 391],
  [371, 397],
  [373, 377],
  [373, 389],
  [375, 377],
  [375, 385],
  [375, 395],
  [375, 397],
  [377, 383],
  [377, 387]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [377, 389],
  [377, 391],
  [377, 393],
  [377, 395],
  [383, 385],
  [383, 395],
  [383, 397],
  [385, 387],
  [385, 389],
  [385, 395],
  [385, 397],
  [387, 395],
  [387, 397],
  [389, 391],
  [389, 395],
  [389, 397],
  [393, 395],
  [395, 397],
  [487, 493],
  [487, 497]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [487, 501],
  [487, 517],
  [489, 491],
  [489, 495],
  [489, 497],
  [489, 499],
  [489, 501],
  [489, 503],
  [489, 507],
  [489, 509],
  [489, 513],
  [489, 515],
  [489, 517],
  [491, 493],
  [491, 497],
  [491, 501],
  [491, 511],
  [491, 517],
  [493, 495],
  [493, 497]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [493, 499],
  [493, 501],
  [493, 503],
  [493, 507],
  [493, 509],
  [493, 513],
  [493, 515],
  [493, 517],
  [495, 497],
  [495, 501],
  [495, 511],
  [495, 517],
  [497, 499],
  [497, 503],
  [497, 507],
  [497, 509],
  [497, 511],
  [497, 513],
  [497, 515],
  [497, 519]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [499, 501],
  [499, 511],
  [499, 517],
  [501, 503],
  [501, 507],
  [501, 509],
  [501, 511],
  [501, 513],
  [501, 515],
  [501, 519],
  [503, 507],
  [503, 511],
  [503, 517],
  [507, 511],
  [507, 513],
  [507, 517],
  [509, 511],
  [509, 517],
  [511, 513],
  [511, 515]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [511, 517],
  [513, 517],
  [515, 517],
  [601, 603],
  [601, 607],
  [601, 617],
  [601, 621],
  [601, 627],
  [601, 629],
  [601, 633],
  [601, 637],
  [603, 605],
  [603, 615],
  [603, 619],
  [603, 623],
  [603, 625],
  [603, 633],
  [603, 635],
  [603, 639],
  [605, 607]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [605, 617],
  [605, 621],
  [605, 627],
  [605, 629],
  [605, 635],
  [605, 637],
  [607, 615],
  [607, 619],
  [607, 623],
  [607, 625],
  [607, 633],
  [607, 635],
  [607, 639],
  [615, 617],
  [615, 621],
  [615, 625],
  [615, 627],
  [615, 629],
  [615, 635],
  [615, 637]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [617, 619],
  [617, 623],
  [617, 625],
  [617, 633],
  [617, 635],
  [617, 639],
  [619, 621],
  [619, 625],
  [619, 627],
  [619, 629],
  [619, 633],
  [619, 637],
  [621, 623],
  [621, 625],
  [621, 633],
  [621, 635],
  [621, 639],
  [623, 627],
  [623, 629],
  [623, 633]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [623, 637],
  [625, 627],
  [625, 629],
  [625, 633],
  [625, 635],
  [625, 637],
  [627, 633],
  [627, 635],
  [627, 639],
  [629, 633],
  [629, 635],
  [629, 639],
  [633, 635],
  [633, 637],
  [635, 637],
  [637, 639],
  [721, 723],
  [721, 727],
  [721, 731],
  [721, 739]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [721, 741],
  [721, 747],
  [721, 749],
  [721, 755],
  [723, 725],
  [723, 729],
  [723, 739],
  [723, 741],
  [723, 745],
  [723, 753],
  [723, 759],
  [725, 727],
  [725, 731],
  [725, 739],
  [725, 741],
  [725, 747],
  [725, 749],
  [725, 755],
  [727, 729],
  [727, 739]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [727, 741],
  [727, 745],
  [727, 753],
  [727, 759],
  [729, 731],
  [729, 741],
  [729, 747],
  [729, 749],
  [729, 755],
  [731, 739],
  [731, 741],
  [731, 745],
  [731, 753],
  [731, 759],
  [739, 741],
  [739, 745],
  [739, 747],
  [739, 749],
  [739, 753],
  [739, 755]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [739, 759],
  [741, 745],
  [741, 747],
  [741, 749],
  [741, 753],
  [741, 755],
  [741, 759],
  [745, 747],
  [745, 749],
  [745, 755],
  [747, 753],
  [747, 759],
  [749, 753],
  [749, 759],
  [753, 755],
  [755, 759],
  [763, 797],
  [765, 777],
  [765, 785],
  [765, 797]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [767, 797],
  [769, 777],
  [769, 785],
  [769, 797],
  [771, 797],
  [773, 777],
  [773, 785],
  [773, 797],
  [775, 797],
  [777, 783],
  [777, 791],
  [777, 793],
  [783, 785],
  [783, 797],
  [785, 791],
  [785, 793],
  [785, 797],
  [787, 797],
  [789, 797],
  [791, 797]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [793, 797],
  [795, 797],
  [162, 166, 172, 174, 176, 178, 180, 184, 186, 188, 192, 194, 196, 198],
  [722, 726, 730, 738, 740, 746, 748, 754],
  [602, 606, 614, 616, 618, 620, 626, 628, 632, 634, 636],
  [488, 492, 496, 500, 506, 510, 516],
  [280, 284, 288, 292, 304, 310, 312, 316, 362, 366, 370, 374, 382, 386, 388, 394],
  [360, 364, 368, 372, 376, 384, 390, 396],
  [80, 90, 92, 94, 96, 98, 104, 108, 110, 112, 114, 116, 118, 500, 502, 506],
  [80, 90, 92, 94, 96, 98, 100, 104, 108, 110, 112, 114, 116, 118, 502, 506],
  [82, 102, 106, 160, 164, 172, 174, 176, 178, 180, 184, 188, 192, 194, 196, 198],
  [162, 166, 172, 176, 180, 186, 188, 192, 194, 196],
  [488, 492, 496, 500, 510, 512, 516],
  [82, 92, 96, 100, 106, 108, 110, 112, 116],
  [82, 90, 92, 102, 106, 108, 110, 114, 116, 720, 724, 738, 740, 744, 752, 758],
  [722, 726, 730, 740, 744, 746, 748, 752, 754],
  [82, 92, 96, 100, 106, 110, 112, 116],
  [82, 90, 92, 102, 106, 108, 110, 114, 240, 244, 256, 258, 260, 264, 272, 278],
  [162, 166, 172, 180, 182, 186, 188, 194, 196, 720, 724, 728, 738, 744, 752, 758],
  [242, 246, 250, 256, 260, 266, 268, 274]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [82, 92, 96, 100, 106, 108, 116, 160, 164, 174, 178, 182, 184, 192, 194, 198],
  [82, 96, 100, 106, 110, 116, 600, 604, 614, 618, 622, 624, 628, 632, 634, 638],
  [82, 96, 100, 106, 108, 110, 116, 600, 604, 614, 618, 622, 624, 632, 634, 638],
  [80, 90, 92, 94, 98, 102, 104, 108, 110, 112, 114, 118, 496, 500, 506, 516],
  [284, 288, 292, 310, 312, 316, 360, 362, 366, 370, 374, 382, 384, 386, 388, 394],
  [82, 90, 94, 102, 106, 108, 110, 114, 280, 284, 292, 300, 304, 312, 316, 318],
  [82, 90, 92, 94, 98, 102, 106, 108, 110, 112, 114, 360, 364, 376, 384, 396],
  [288, 292, 310, 314, 316, 360, 362, 364, 366, 370, 374, 382, 384, 386, 388, 392],
  [82, 90, 92, 94, 102, 106, 108, 110, 112, 114, 280, 284, 300, 304, 316, 318],
  [82, 90, 92, 96, 100, 106, 108, 110, 114, 116],
  [162, 166, 172, 176, 180, 186, 188, 192, 196],
  [602, 606, 616, 620, 624, 626, 628, 632, 636],
  [82, 90, 92, 94, 102, 106, 108, 110, 112, 114, 116, 280, 284, 300, 304, 318],
  [82, 92, 96, 100, 106, 110, 240, 244, 250, 258, 262, 264, 268, 272, 274, 278],
  [82, 90, 92, 100, 102, 106, 108, 110, 114, 240, 244, 256, 258, 264, 272, 278],
  [82, 90, 92, 94, 96, 98, 104, 106, 108, 110, 112, 114, 116, 118, 764, 782],
  [280, 292, 300, 304, 312, 316, 318, 486, 488, 490, 494, 502, 506, 508, 510, 514],
  [486, 488, 490, 492, 494, 498, 502, 506, 508, 510, 512, 514, 518, 776, 784, 796],
  [240, 250, 258, 262, 264, 274, 278, 486, 488, 492, 496, 500, 506, 508, 510, 512],
  [316, 318, 762, 764, 766, 768, 770, 772, 774, 782, 784, 786, 788, 790, 792, 794]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [722, 726, 730, 738, 744, 746, 748, 754, 758, 764, 768, 772, 782, 790, 792, 796],
  [242, 246, 250, 256, 258, 260, 266, 268, 272],
  [602, 606, 616, 620, 626, 628, 634, 636],
  [111, 116, 160, 164, 174, 178, 182, 184, 192, 194, 198],
  [101, 92, 108, 110, 116, 720, 724, 738, 740, 744, 752, 758],
  [117, 496, 500, 506, 516],
  [192, 198, 178, 184, 194, 174, 116, 111, 164, 160],
  [193, 194, 720, 724, 728, 738, 744, 752, 758],
  [195],
  [177, 111],
  [187, 172, 106, 102, 176, 82, 180, 188, 192, 196, 198],
  [175, 172, 176, 180, 186, 188, 192, 196],
  [163, 172, 106, 102, 176, 82, 180, 188, 192, 196, 198],
  [172, 180, 106, 102, 176, 82, 188, 192, 196, 198],
  [173, 111],
  [179],
  [506, 500, 116, 92, 108, 98, 100, 80, 90, 96, 112, 114, 94, 118, 104, 110],
  [500, 116, 92, 108, 98, 100, 80, 90, 96, 112, 114, 94, 118, 104, 110],
  [83],
  [112, 114, 92, 108, 506, 100, 502, 96, 116, 110]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [114, 502, 108, 92, 100, 96, 116, 506, 110],
  [115, 96, 100, 108, 110, 92, 116],
  [503],
  [507],
  [96, 100, 92, 116, 108, 110],
  [176, 180, 192, 172, 188, 196, 102, 106],
  [745],
  [755, 90, 108, 92, 114, 738, 116, 740, 106, 102, 110],
  [759],
  [731, 106, 108, 92, 738, 116, 740, 114, 110],
  [721],
  [725],
  [739],
  [97, 752, 740],
  [634, 632, 618, 628, 614, 116, 110, 108, 100, 96, 106, 604, 600, 622, 624],
  [632, 628, 624, 618, 614, 116, 110, 108, 100, 96, 106, 604, 600, 622],
  [628, 624, 618, 614, 116, 110, 108, 100, 96, 106, 604, 600, 622],
  [624, 622, 110, 108, 100, 96, 106, 604, 600, 614, 618, 116],
  [625],
  [603, 100, 116, 110, 96, 106, 634, 628]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [623],
  [637, 100, 116, 96, 106, 110, 634, 628],
  [109],
  [601],
  [627, 100, 96, 106, 110, 634, 116],
  [619],
  [621, 100, 106, 110, 96, 116],
  [605, 620, 602, 636, 626, 634, 628],
  [100, 110, 602, 636, 626, 634, 96, 106, 628, 116],
  [797, 110, 116, 96, 114, 106, 90, 112, 98, 94, 118, 92, 104],
  [765, 490, 492, 494, 498, 486, 508, 510, 512, 514, 518, 488],
  [509],
  [491],
  [741, 768, 796, 772, 782, 790, 792, 764],
  [197, 111, 116],
  [161],
  [111, 116, 192, 174, 184, 198, 196],
  [107],
  [103],
  [628, 634, 116, 96, 110, 100]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [629, 100, 96, 110, 116],
  [100, 96, 110, 116],
  [96, 110, 116],
  [783, 492, 486, 498, 494, 510, 512, 514, 518, 488],
  [785, 110, 116],
  [499],
  [495],
  [796, 512, 116, 492, 510, 110, 486, 518, 488, 514],
  [740, 110, 116],
  [318, 762, 110, 116, 764, 766, 768, 770, 772, 774, 782, 786, 788, 790, 792, 794],
  [361, 288, 292, 304, 310, 312, 280, 284, 316],
  [371],
  [384, 364, 316, 292, 288, 360, 310, 314, 372, 368, 390, 396],
  [385, 292, 304, 310, 312, 280, 284, 316, 288],
  [395, 292, 316, 288, 314, 310],
  [397, 310, 312, 316, 288, 284, 292],
  [389, 110, 92, 114, 90, 98, 112, 94],
  [364, 288, 316, 310, 360, 292, 384, 396, 110, 92, 114, 90, 98, 112, 94],
  [772, 768, 116, 318, 764, 110, 782, 790, 792],
  [515]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [488, 510, 304, 316, 280, 300, 318, 292, 312],
  [489, 92, 80, 90, 94, 112, 114, 118, 104, 110, 98],
  [97, 312, 304, 316, 280, 300, 318, 292],
  [285, 110],
  [496, 516, 500, 110],
  [97, 512, 310, 316, 110, 360, 292, 384, 288, 510, 486, 518, 488, 492],
  [313, 114, 110, 112, 90, 94, 92],
  [117, 110, 310, 316, 288, 360, 292, 384, 388],
  [110, 310, 388, 316, 288, 360, 292, 384],
  [389],
  [185],
  [175],
  [311, 114, 110, 112, 90, 94, 92],
  [289, 114, 110, 112, 90, 94, 92],
  [267, 110, 92, 100, 114, 90],
  [293, 110, 114, 112, 90, 94, 92],
  [247, 110, 92, 100, 114, 90],
  [265],
  [91],
  [272, 256, 250, 268, 258, 242, 110, 92, 100, 114, 244, 240]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [256, 258, 250, 242, 268, 110, 92, 100, 114, 244, 240],
  [258, 250, 110, 96, 244, 240, 268, 242],
  [250, 268, 242, 110, 96, 244, 240],
  [251, 92, 110, 100, 114],
  [279, 96, 110],
  [243, 92, 110, 100, 114],
  [244, 240, 110, 96],
  [245],
  [240, 278, 256, 250, 110, 258, 242],
  [278, 110, 242, 250, 256, 258],
  [279],
  [192, 111],
  [747, 193],
  [729],
  [193],
  [256, 258, 242],
  [513],
  [500, 240, 250, 496, 258],
  [240, 250, 518, 258, 496],
  [241]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [496, 258],
  [319],
  [497],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 360 then (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])))) else (if i < 260 then (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD [])) else (if i < 300 then (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []) else (if i < 320 then rowsAtPart15[i-300]?.getD [] else (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []))))) else (if i < 540 then (if i < 440 then (if i < 400 then (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD []) else (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD [])) else (if i < 480 then (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []) else (if i < 500 then rowsAtPart24[i-480]?.getD [] else (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD [])))) else (if i < 620 then (if i < 580 then (if i < 560 then rowsAtPart27[i-540]?.getD [] else rowsAtPart28[i-560]?.getD []) else (if i < 600 then rowsAtPart29[i-580]?.getD [] else rowsAtPart30[i-600]?.getD [])) else (if i < 660 then (if i < 640 then rowsAtPart31[i-620]?.getD [] else rowsAtPart32[i-640]?.getD []) else (if i < 680 then rowsAtPart33[i-660]?.getD [] else (if i < 700 then rowsAtPart34[i-680]?.getD [] else rowsAtPart35[i-700]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 2, 0, 1),
  (1, 2, 0, 8),
  (1, 2, 0, 10),
  (1, 2, 0, 13),
  (1, 2, 0, 18),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 10),
  (1, 2, 1, 12),
  (1, 2, 1, 14),
  (1, 2, 1, 15),
  (1, 2, 1, 16),
  (1, 2, 1, 17),
  (1, 2, 1, 18),
  (1, 2, 1, 19),
  (1, 2, 5, 6),
  (1, 2, 5, 8)
]

def keysAtPart1 : Array (Key) := #[
  (1, 2, 5, 10),
  (1, 2, 5, 13),
  (1, 2, 5, 15),
  (1, 2, 5, 16),
  (1, 2, 5, 18),
  (1, 2, 6, 8),
  (1, 2, 6, 10),
  (1, 2, 6, 11),
  (1, 2, 6, 13),
  (1, 2, 6, 14),
  (1, 2, 6, 15),
  (1, 2, 6, 18),
  (1, 2, 7, 8),
  (1, 2, 7, 10),
  (1, 2, 7, 13),
  (1, 2, 7, 18),
  (1, 2, 8, 9),
  (1, 2, 8, 10),
  (1, 2, 8, 11),
  (1, 2, 8, 12)
]

def keysAtPart2 : Array (Key) := #[
  (1, 2, 8, 13),
  (1, 2, 8, 14),
  (1, 2, 8, 15),
  (1, 2, 8, 16),
  (1, 2, 8, 17),
  (1, 2, 8, 18),
  (1, 2, 8, 19),
  (1, 2, 9, 10),
  (1, 2, 9, 13),
  (1, 2, 9, 18),
  (1, 2, 10, 11),
  (1, 2, 10, 12),
  (1, 2, 10, 13),
  (1, 2, 10, 14),
  (1, 2, 10, 15),
  (1, 2, 10, 16),
  (1, 2, 10, 17),
  (1, 2, 10, 18),
  (1, 2, 10, 19),
  (1, 2, 11, 15)
]

def keysAtPart3 : Array (Key) := #[
  (1, 2, 11, 18),
  (1, 2, 12, 13),
  (1, 2, 12, 18),
  (1, 2, 13, 14),
  (1, 2, 13, 15),
  (1, 2, 13, 16),
  (1, 2, 13, 17),
  (1, 2, 13, 18),
  (1, 2, 13, 19),
  (1, 2, 14, 15),
  (1, 2, 14, 16),
  (1, 2, 14, 18),
  (1, 2, 15, 18),
  (1, 2, 16, 17),
  (1, 2, 16, 18),
  (1, 2, 17, 18),
  (1, 2, 18, 19),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 6)
]

def keysAtPart4 : Array (Key) := #[
  (1, 4, 0, 8),
  (1, 4, 0, 10),
  (1, 4, 0, 13),
  (1, 4, 0, 14),
  (1, 4, 0, 16),
  (1, 4, 0, 18),
  (1, 4, 1, 2),
  (1, 4, 1, 7),
  (1, 4, 1, 9),
  (1, 4, 1, 11),
  (1, 4, 1, 12),
  (1, 4, 1, 16),
  (1, 4, 1, 17),
  (1, 4, 1, 19),
  (1, 4, 2, 3),
  (1, 4, 2, 6),
  (1, 4, 2, 8),
  (1, 4, 2, 10),
  (1, 4, 2, 13),
  (1, 4, 2, 14)
]

def keysAtPart5 : Array (Key) := #[
  (1, 4, 2, 18),
  (1, 4, 3, 7),
  (1, 4, 3, 9),
  (1, 4, 3, 11),
  (1, 4, 3, 12),
  (1, 4, 3, 16),
  (1, 4, 3, 17),
  (1, 4, 3, 19),
  (1, 4, 6, 7),
  (1, 4, 6, 9),
  (1, 4, 6, 11),
  (1, 4, 6, 12),
  (1, 4, 6, 16),
  (1, 4, 6, 17),
  (1, 4, 6, 19),
  (1, 4, 7, 8),
  (1, 4, 7, 10),
  (1, 4, 7, 13),
  (1, 4, 7, 14),
  (1, 4, 7, 16)
]

def keysAtPart6 : Array (Key) := #[
  (1, 4, 7, 18),
  (1, 4, 8, 9),
  (1, 4, 8, 11),
  (1, 4, 8, 12),
  (1, 4, 8, 16),
  (1, 4, 8, 17),
  (1, 4, 8, 19),
  (1, 4, 9, 10),
  (1, 4, 9, 13),
  (1, 4, 9, 14),
  (1, 4, 9, 16),
  (1, 4, 9, 18),
  (1, 4, 10, 11),
  (1, 4, 10, 12),
  (1, 4, 10, 16),
  (1, 4, 10, 17),
  (1, 4, 10, 19),
  (1, 4, 11, 13),
  (1, 4, 11, 14),
  (1, 4, 11, 16)
]

def keysAtPart7 : Array (Key) := #[
  (1, 4, 11, 18),
  (1, 4, 12, 13),
  (1, 4, 12, 14),
  (1, 4, 12, 16),
  (1, 4, 12, 18),
  (1, 4, 13, 16),
  (1, 4, 13, 17),
  (1, 4, 13, 19),
  (1, 4, 14, 16),
  (1, 4, 14, 17),
  (1, 4, 14, 19),
  (1, 4, 16, 17),
  (1, 4, 16, 18),
  (1, 4, 17, 18),
  (1, 4, 18, 19),
  (1, 6, 0, 1),
  (1, 6, 0, 3),
  (1, 6, 0, 5),
  (1, 6, 0, 8),
  (1, 6, 0, 9)
]

def keysAtPart8 : Array (Key) := #[
  (1, 6, 0, 10),
  (1, 6, 0, 13),
  (1, 6, 0, 14),
  (1, 6, 0, 17),
  (1, 6, 0, 19),
  (1, 6, 1, 2),
  (1, 6, 1, 8),
  (1, 6, 1, 9),
  (1, 6, 1, 10),
  (1, 6, 1, 12),
  (1, 6, 1, 16),
  (1, 6, 1, 19),
  (1, 6, 2, 3),
  (1, 6, 2, 5),
  (1, 6, 2, 8),
  (1, 6, 2, 10),
  (1, 6, 2, 13),
  (1, 6, 2, 14),
  (1, 6, 2, 17),
  (1, 6, 2, 19)
]

def keysAtPart9 : Array (Key) := #[
  (1, 6, 3, 8),
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 3, 12),
  (1, 6, 3, 16),
  (1, 6, 3, 19),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 12),
  (1, 6, 5, 16),
  (1, 6, 5, 19),
  (1, 6, 8, 9),
  (1, 6, 8, 11),
  (1, 6, 8, 12),
  (1, 6, 8, 13),
  (1, 6, 8, 14),
  (1, 6, 8, 16),
  (1, 6, 8, 17),
  (1, 6, 8, 19)
]

def keysAtPart10 : Array (Key) := #[
  (1, 6, 9, 10),
  (1, 6, 9, 13),
  (1, 6, 9, 14),
  (1, 6, 9, 17),
  (1, 6, 10, 12),
  (1, 6, 10, 13),
  (1, 6, 10, 16),
  (1, 6, 10, 19),
  (1, 6, 12, 13),
  (1, 6, 12, 14),
  (1, 6, 12, 17),
  (1, 6, 13, 16),
  (1, 6, 13, 19),
  (1, 6, 14, 16),
  (1, 6, 14, 19),
  (1, 6, 16, 17),
  (1, 6, 17, 19),
  (1, 7, 0, 2),
  (1, 7, 0, 4),
  (1, 7, 0, 6)
]

def keysAtPart11 : Array (Key) := #[
  (1, 7, 0, 15),
  (1, 7, 0, 16),
  (1, 7, 0, 18),
  (1, 7, 0, 19),
  (1, 7, 2, 4),
  (1, 7, 2, 6),
  (1, 7, 2, 10),
  (1, 7, 2, 12),
  (1, 7, 2, 15),
  (1, 7, 2, 16),
  (1, 7, 2, 17),
  (1, 7, 2, 18),
  (1, 7, 2, 19),
  (1, 7, 4, 6),
  (1, 7, 4, 10),
  (1, 7, 4, 12),
  (1, 7, 4, 16),
  (1, 7, 4, 18),
  (1, 7, 4, 19),
  (1, 7, 6, 10)
]

def keysAtPart12 : Array (Key) := #[
  (1, 7, 6, 12),
  (1, 7, 6, 15),
  (1, 7, 6, 18),
  (1, 7, 6, 19),
  (1, 7, 10, 15),
  (1, 7, 10, 16),
  (1, 7, 10, 18),
  (1, 7, 12, 15),
  (1, 7, 12, 16),
  (1, 7, 12, 18),
  (1, 7, 12, 19),
  (1, 7, 15, 16),
  (1, 7, 15, 18),
  (1, 7, 15, 19),
  (1, 7, 16, 17),
  (1, 7, 16, 18),
  (1, 7, 16, 19),
  (1, 7, 17, 19),
  (1, 7, 18, 19),
  (1, 9, 0, 1)
]

def keysAtPart13 : Array (Key) := #[
  (1, 9, 0, 3),
  (1, 9, 0, 5),
  (1, 9, 0, 7),
  (1, 9, 0, 11),
  (1, 9, 0, 13),
  (1, 9, 0, 14),
  (1, 9, 0, 17),
  (1, 9, 0, 18),
  (1, 9, 1, 2),
  (1, 9, 1, 8),
  (1, 9, 1, 12),
  (1, 9, 1, 17),
  (1, 9, 1, 18),
  (1, 9, 2, 3),
  (1, 9, 2, 5),
  (1, 9, 2, 7),
  (1, 9, 2, 11),
  (1, 9, 2, 13),
  (1, 9, 2, 14),
  (1, 9, 2, 17)
]

def keysAtPart14 : Array (Key) := #[
  (1, 9, 3, 8),
  (1, 9, 3, 12),
  (1, 9, 3, 17),
  (1, 9, 3, 18),
  (1, 9, 4, 5),
  (1, 9, 4, 8),
  (1, 9, 4, 14),
  (1, 9, 5, 6),
  (1, 9, 5, 8),
  (1, 9, 5, 12),
  (1, 9, 5, 15),
  (1, 9, 5, 18),
  (1, 9, 6, 8),
  (1, 9, 6, 14),
  (1, 9, 7, 8),
  (1, 9, 7, 12),
  (1, 9, 7, 17),
  (1, 9, 7, 18),
  (1, 9, 8, 11),
  (1, 9, 8, 13)
]

def keysAtPart15 : Array (Key) := #[
  (1, 9, 8, 14),
  (1, 9, 8, 15),
  (1, 9, 8, 16),
  (1, 9, 8, 17),
  (1, 9, 11, 12),
  (1, 9, 11, 17),
  (1, 9, 11, 18),
  (1, 9, 12, 13),
  (1, 9, 12, 14),
  (1, 9, 12, 17),
  (1, 9, 12, 18),
  (1, 9, 13, 17),
  (1, 9, 13, 18),
  (1, 9, 14, 15),
  (1, 9, 14, 17),
  (1, 9, 14, 18),
  (1, 9, 16, 17),
  (1, 9, 17, 18),
  (1, 12, 3, 6),
  (1, 12, 3, 8)
]

def keysAtPart16 : Array (Key) := #[
  (1, 12, 3, 10),
  (1, 12, 3, 18),
  (1, 12, 4, 5),
  (1, 12, 4, 7),
  (1, 12, 4, 8),
  (1, 12, 4, 9),
  (1, 12, 4, 10),
  (1, 12, 4, 11),
  (1, 12, 4, 13),
  (1, 12, 4, 14),
  (1, 12, 4, 16),
  (1, 12, 4, 17),
  (1, 12, 4, 18),
  (1, 12, 5, 6),
  (1, 12, 5, 8),
  (1, 12, 5, 10),
  (1, 12, 5, 15),
  (1, 12, 5, 18),
  (1, 12, 6, 7),
  (1, 12, 6, 8)
]

def keysAtPart17 : Array (Key) := #[
  (1, 12, 6, 9),
  (1, 12, 6, 10),
  (1, 12, 6, 11),
  (1, 12, 6, 13),
  (1, 12, 6, 14),
  (1, 12, 6, 16),
  (1, 12, 6, 17),
  (1, 12, 6, 18),
  (1, 12, 7, 8),
  (1, 12, 7, 10),
  (1, 12, 7, 15),
  (1, 12, 7, 18),
  (1, 12, 8, 9),
  (1, 12, 8, 11),
  (1, 12, 8, 13),
  (1, 12, 8, 14),
  (1, 12, 8, 15),
  (1, 12, 8, 16),
  (1, 12, 8, 17),
  (1, 12, 8, 19)
]

def keysAtPart18 : Array (Key) := #[
  (1, 12, 9, 10),
  (1, 12, 9, 15),
  (1, 12, 9, 18),
  (1, 12, 10, 11),
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 10, 15),
  (1, 12, 10, 16),
  (1, 12, 10, 17),
  (1, 12, 10, 19),
  (1, 12, 11, 13),
  (1, 12, 11, 15),
  (1, 12, 11, 18),
  (1, 12, 13, 15),
  (1, 12, 13, 16),
  (1, 12, 13, 18),
  (1, 12, 14, 15),
  (1, 12, 14, 18),
  (1, 12, 15, 16),
  (1, 12, 15, 17)
]

def keysAtPart19 : Array (Key) := #[
  (1, 12, 15, 18),
  (1, 12, 16, 18),
  (1, 12, 17, 18),
  (1, 15, 0, 1),
  (1, 15, 0, 3),
  (1, 15, 0, 8),
  (1, 15, 0, 10),
  (1, 15, 0, 13),
  (1, 15, 0, 14),
  (1, 15, 0, 16),
  (1, 15, 0, 18),
  (1, 15, 1, 2),
  (1, 15, 1, 7),
  (1, 15, 1, 9),
  (1, 15, 1, 11),
  (1, 15, 1, 12),
  (1, 15, 1, 16),
  (1, 15, 1, 17),
  (1, 15, 1, 19),
  (1, 15, 2, 3)
]

def keysAtPart20 : Array (Key) := #[
  (1, 15, 2, 8),
  (1, 15, 2, 10),
  (1, 15, 2, 13),
  (1, 15, 2, 14),
  (1, 15, 2, 17),
  (1, 15, 2, 18),
  (1, 15, 3, 7),
  (1, 15, 3, 9),
  (1, 15, 3, 11),
  (1, 15, 3, 12),
  (1, 15, 3, 16),
  (1, 15, 3, 17),
  (1, 15, 3, 19),
  (1, 15, 7, 8),
  (1, 15, 7, 10),
  (1, 15, 7, 12),
  (1, 15, 7, 13),
  (1, 15, 7, 14),
  (1, 15, 7, 17),
  (1, 15, 7, 18)
]

def keysAtPart21 : Array (Key) := #[
  (1, 15, 8, 9),
  (1, 15, 8, 11),
  (1, 15, 8, 12),
  (1, 15, 8, 16),
  (1, 15, 8, 17),
  (1, 15, 8, 19),
  (1, 15, 9, 10),
  (1, 15, 9, 12),
  (1, 15, 9, 13),
  (1, 15, 9, 14),
  (1, 15, 9, 16),
  (1, 15, 9, 18),
  (1, 15, 10, 11),
  (1, 15, 10, 12),
  (1, 15, 10, 16),
  (1, 15, 10, 17),
  (1, 15, 10, 19),
  (1, 15, 11, 13),
  (1, 15, 11, 14),
  (1, 15, 11, 16)
]

def keysAtPart22 : Array (Key) := #[
  (1, 15, 11, 18),
  (1, 15, 12, 13),
  (1, 15, 12, 14),
  (1, 15, 12, 16),
  (1, 15, 12, 17),
  (1, 15, 12, 18),
  (1, 15, 13, 16),
  (1, 15, 13, 17),
  (1, 15, 13, 19),
  (1, 15, 14, 16),
  (1, 15, 14, 17),
  (1, 15, 14, 19),
  (1, 15, 16, 17),
  (1, 15, 16, 18),
  (1, 15, 17, 18),
  (1, 15, 18, 19),
  (1, 18, 0, 1),
  (1, 18, 0, 3),
  (1, 18, 0, 5),
  (1, 18, 0, 9)
]

def keysAtPart23 : Array (Key) := #[
  (1, 18, 0, 10),
  (1, 18, 0, 13),
  (1, 18, 0, 14),
  (1, 18, 0, 17),
  (1, 18, 1, 2),
  (1, 18, 1, 4),
  (1, 18, 1, 9),
  (1, 18, 1, 10),
  (1, 18, 1, 12),
  (1, 18, 1, 16),
  (1, 18, 1, 19),
  (1, 18, 2, 3),
  (1, 18, 2, 5),
  (1, 18, 2, 9),
  (1, 18, 2, 10),
  (1, 18, 2, 13),
  (1, 18, 2, 14),
  (1, 18, 2, 17),
  (1, 18, 3, 4),
  (1, 18, 3, 9)
]

def keysAtPart24 : Array (Key) := #[
  (1, 18, 3, 10),
  (1, 18, 3, 12),
  (1, 18, 3, 16),
  (1, 18, 3, 19),
  (1, 18, 4, 5),
  (1, 18, 4, 10),
  (1, 18, 4, 13),
  (1, 18, 4, 14),
  (1, 18, 4, 17),
  (1, 18, 5, 9),
  (1, 18, 5, 10),
  (1, 18, 5, 12),
  (1, 18, 5, 16),
  (1, 18, 5, 19),
  (1, 18, 9, 10),
  (1, 18, 9, 12),
  (1, 18, 9, 13),
  (1, 18, 9, 14),
  (1, 18, 9, 16),
  (1, 18, 9, 17)
]

def keysAtPart25 : Array (Key) := #[
  (1, 18, 9, 19),
  (1, 18, 10, 12),
  (1, 18, 10, 13),
  (1, 18, 10, 14),
  (1, 18, 10, 16),
  (1, 18, 10, 17),
  (1, 18, 10, 19),
  (1, 18, 12, 13),
  (1, 18, 12, 14),
  (1, 18, 12, 17),
  (1, 18, 13, 16),
  (1, 18, 13, 19),
  (1, 18, 14, 16),
  (1, 18, 14, 19),
  (1, 18, 16, 17),
  (1, 18, 17, 19),
  (1, 19, 1, 18),
  (1, 19, 2, 8),
  (1, 19, 2, 12),
  (1, 19, 2, 18)
]

def keysAtPart26 : Array (Key) := #[
  (1, 19, 3, 18),
  (1, 19, 4, 8),
  (1, 19, 4, 12),
  (1, 19, 4, 18),
  (1, 19, 5, 18),
  (1, 19, 6, 8),
  (1, 19, 6, 12),
  (1, 19, 6, 18),
  (1, 19, 7, 18),
  (1, 19, 8, 11),
  (1, 19, 8, 15),
  (1, 19, 8, 16),
  (1, 19, 11, 12),
  (1, 19, 11, 18),
  (1, 19, 12, 15),
  (1, 19, 12, 16),
  (1, 19, 12, 18),
  (1, 19, 13, 18),
  (1, 19, 14, 18),
  (1, 19, 15, 18)
]

def keysAtPart27 : Array (Key) := #[
  (1, 19, 16, 18),
  (1, 19, 17, 18),
  (2, 1046506, 0, 0),
  (2, 157610, 0, 0),
  (2, 485354, 0, 0),
  (2, 304470, 0, 0),
  (2, 365397, 0, 0),
  (2, 824661, 0, 0),
  (2, 1037305, 0, 0),
  (2, 1038329, 0, 0),
  (2, 1038309, 0, 0),
  (2, 517482, 0, 0),
  (2, 361814, 0, 0),
  (2, 386394, 0, 0),
  (2, 595845, 0, 0),
  (2, 226730, 0, 0),
  (2, 370010, 0, 0),
  (2, 857989, 0, 0),
  (2, 594837, 0, 0),
  (2, 419242, 0, 0)
]

def keysAtPart28 : Array (Key) := #[
  (2, 288090, 0, 0),
  (2, 304410, 0, 0),
  (2, 320794, 0, 0),
  (2, 271622, 0, 0),
  (2, 361300, 0, 0),
  (2, 857925, 0, 0),
  (2, 791813, 0, 0),
  (2, 426832, 0, 0),
  (2, 792325, 0, 0),
  (2, 451962, 0, 0),
  (2, 386410, 0, 0),
  (2, 357738, 0, 0),
  (2, 530181, 0, 0),
  (2, 42330, 0, 0),
  (2, 856965, 0, 0),
  (2, 1045498, 0, 0),
  (2, 857921, 0, 0),
  (2, 267521, 0, 0),
  (2, 124254, 0, 0),
  (2, 787200, 0, 0)
]

def keysAtPart29 : Array (Key) := #[
  (2, 684970, 0, 0),
  (2, 354218, 0, 0),
  (2, 419178, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 300 then (if i < 140 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 100 then (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)) else (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)))) else (if i < 220 then (if i < 180 then (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0)) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))) else (if i < 260 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0)) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0))))) else (if i < 440 then (if i < 360 then (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0))) else (if i < 400 then (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0)) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0)))) else (if i < 520 then (if i < 480 then (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0)) else (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else keysAtPart25[i-500]?.getD (3,0,0,0))) else (if i < 560 then (if i < 540 then keysAtPart26[i-520]?.getD (3,0,0,0) else keysAtPart27[i-540]?.getD (3,0,0,0)) else (if i < 580 then keysAtPart28[i-560]?.getD (3,0,0,0) else keysAtPart29[i-580]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(13, 83), (30, 93), (42, 97), (54, 101), (64, 107), (69, 109), (560, 0)],
  [(10, 83), (20, 91), (50, 103), (52, 107), (56, 115), (554, 0)],
  [(4, 81), (24, 91), (31, 93), (35, 95), (49, 99), (60, 103), (62, 105), (71, 109), (72, 111), (74, 113), (75, 115), (76, 119), (563, 0)],
  [(583, 182), (89, 163), (103, 167), (110, 173), (122, 177), (132, 181), (137, 187), (138, 189), (140, 197), (542, 0)],
  [(91, 163), (105, 167), (112, 173), (134, 181), (139, 183), (145, 187), (148, 189), (152, 197), (558, 0)],
  [(92, 163), (106, 167), (113, 173), (125, 177), (135, 181), (146, 187), (149, 189), (151, 193), (153, 197), (570, 0)],
  [(588, 195), (80, 161), (96, 165), (115, 175), (121, 179), (122, 183), (123, 185), (124, 193), (126, 199), (72, 117), (583, 0)],
  [(588, 195), (82, 161), (98, 165), (117, 175), (128, 179), (141, 185), (550, 0)],
  [(588, 195), (87, 163), (101, 167), (551, 0)],
  [(588, 195), (77, 161), (86, 165), (87, 175), (88, 179), (90, 185), (550, 0)],
  [(588, 195), (590, 187), (592, 163), (591, 175), (551, 166), (78, 161), (94, 165), (102, 179), (104, 185), (550, 0)],
  [(588, 195), (79, 161), (95, 165), (108, 175), (109, 179), (110, 183), (111, 185), (112, 193), (114, 199), (72, 117), (583, 0)],
  [(588, 195), (88, 163), (102, 167), (109, 173), (121, 177), (127, 181), (128, 187), (129, 189), (130, 193), (131, 197), (551, 0)],
  [(548, 502), (327, 489), (342, 493), (353, 497), (371, 511), (372, 517), (545, 0)],
  [(596, 506), (328, 489), (343, 493), (354, 497), (373, 511), (374, 513), (375, 517), (552, 0)],
  [(0, 81), (5, 91), (6, 93), (7, 95), (8, 97), (9, 99), (10, 101), (11, 105), (12, 109), (13, 111), (14, 113), (15, 115), (16, 117), (17, 119), (597, 500), (363, 503), (364, 507), (549, 0)],
  [(598, 83), (553, 106), (3, 81), (21, 91), (34, 95), (48, 99), (61, 105), (68, 119), (549, 0)],
  [(598, 83), (599, 112), (23, 91), (65, 107), (569, 0)],
  [(598, 83), (66, 107), (73, 113), (553, 0)],
  [(327, 489), (342, 493), (353, 497), (363, 501), (370, 507), (371, 511), (372, 517), (545, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(328, 489), (343, 493), (354, 497), (364, 501), (373, 511), (374, 513), (375, 517), (552, 0)],
  [(602, 503), (603, 507), (601, 115), (600, 0)],
  [(588, 195), (598, 83), (593, 198), (93, 163), (107, 167), (147, 187), (551, 0)],
  [(468, 723), (481, 727), (491, 731), (495, 739), (501, 741), (507, 747), (508, 749), (509, 755), (543, 0)],
  [(598, 83), (606, 745), (463, 721), (477, 725), (514, 753), (515, 759), (554, 0)],
  [(470, 723), (483, 727), (493, 731), (500, 739), (506, 741), (511, 747), (513, 749), (515, 755), (543, 0)],
  [(598, 83), (602, 503), (603, 507), (606, 745), (608, 759), (458, 721), (472, 725), (492, 753), (584, 101), (600, 96), (19, 91), (38, 103), (554, 0)],
  [(456, 723), (457, 727), (458, 731), (459, 739), (460, 741), (461, 747), (462, 749), (463, 755), (543, 0)],
  [(464, 723), (471, 727), (472, 731), (473, 739), (474, 741), (475, 747), (476, 749), (477, 755), (543, 0)],
  [(606, 745), (466, 723), (479, 727), (489, 731), (494, 741), (496, 747), (497, 749), (498, 753), (499, 755), (555, 0)],
  [(598, 83), (606, 745), (608, 759), (610, 721), (611, 725), (612, 739), (19, 91), (25, 93), (38, 103), (40, 107), (41, 109), (42, 111), (44, 115), (45, 117), (554, 0)],
  [(598, 83), (561, 638), (398, 603), (412, 607), (425, 617), (436, 621), (448, 627), (455, 637), (544, 0)],
  [(614, 634), (397, 603), (411, 607), (424, 617), (435, 621), (447, 627), (454, 637), (571, 0)],
  [(615, 632), (396, 603), (410, 607), (423, 617), (434, 621), (446, 627), (452, 635), (453, 637), (582, 0)],
  [(598, 83), (616, 628), (449, 633), (450, 635), (451, 639), (562, 0)],
  [(395, 603), (409, 607), (415, 615), (422, 617), (427, 619), (433, 621), (441, 627), (442, 629), (443, 633), (444, 635), (445, 637), (544, 0)],
  [(598, 83), (618, 625), (383, 601), (391, 605), (392, 615), (393, 619), (394, 623), (396, 633), (398, 639), (561, 0)],
  [(618, 625), (394, 603), (408, 607), (421, 617), (432, 621), (437, 627), (438, 629), (439, 633), (440, 637), (571, 0)],
  [(598, 83), (618, 625), (620, 623), (390, 601), (405, 605), (419, 615), (431, 619), (453, 633), (455, 639), (561, 0)],
  [(598, 83), (29, 93), (41, 97), (53, 101), (63, 107), (69, 111), (70, 113), (71, 117), (556, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(618, 625), (383, 603), (384, 607), (385, 617), (386, 621), (387, 627), (388, 629), (389, 633), (390, 637), (571, 0)],
  [(618, 625), (620, 623), (622, 109), (623, 601), (402, 605), (416, 615), (428, 619), (617, 0)],
  [(618, 625), (393, 603), (407, 607), (420, 617), (426, 621), (428, 627), (429, 629), (430, 633), (431, 637), (571, 0)],
  [(618, 625), (620, 623), (622, 109), (623, 601), (625, 619), (401, 605), (414, 615), (617, 0)],
  [(399, 607), (400, 617), (582, 0)],
  [(618, 625), (620, 623), (622, 109), (623, 601), (625, 619), (626, 621), (627, 605), (616, 614), (406, 607), (413, 617), (582, 0)],
  [(598, 83), (622, 109), (519, 765), (533, 783), (575, 0)],
  [(602, 503), (603, 507), (517, 777), (518, 785), (519, 797), (577, 0)],
  [(603, 507), (329, 489), (344, 493), (355, 497), (365, 501), (376, 511), (377, 517), (545, 0)],
  [(603, 507), (322, 489), (333, 493), (334, 497), (335, 501), (336, 511), (337, 517), (545, 0)],
  [(606, 745), (608, 759), (612, 739), (467, 723), (480, 727), (490, 731), (502, 747), (503, 749), (505, 755), (580, 0)],
  [(588, 195), (595, 179), (85, 161), (100, 165), (120, 175), (140, 183), (144, 185), (152, 193), (154, 199), (583, 0)],
  [(588, 195), (77, 163), (78, 167), (79, 173), (80, 177), (81, 181), (82, 187), (83, 189), (84, 193), (85, 197), (551, 0)],
  [(588, 195), (595, 179), (598, 83), (635, 161), (59, 103), (64, 107), (589, 177), (594, 173), (586, 164), (97, 181), (99, 189), (593, 0)],
  [(622, 109), (28, 93), (40, 97), (52, 101), (64, 111), (67, 117), (604, 0)],
  [(622, 109), (27, 93), (38, 97), (50, 101), (59, 111), (60, 117), (604, 0)],
  [(637, 107), (619, 603), (621, 637), (624, 627), (628, 0)],
  [(618, 625), (620, 623), (622, 109), (623, 601), (625, 619), (637, 107), (403, 605), (417, 615), (617, 0)],
  [(618, 625), (620, 623), (622, 109), (623, 601), (625, 619), (637, 107), (640, 629), (639, 634), (404, 605), (418, 615), (616, 0)],
  [(598, 83), (602, 503), (603, 507), (622, 109), (631, 509), (632, 491), (637, 107), (641, 100), (2, 81), (20, 91), (26, 93), (33, 95), (47, 99), (51, 105), (55, 113), (56, 115), (58, 119), (548, 500), (629, 797), (320, 487), (326, 489), (341, 493), (349, 495), (360, 499), (366, 511), (367, 513), (368, 515), (369, 519), (630, 765), (575, 782), (529, 777), (532, 785), (577, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(602, 503), (603, 507), (631, 509), (632, 491), (529, 777), (532, 785), (533, 797), (577, 0)],
  [(612, 739), (622, 109), (637, 107), (638, 103), (518, 765), (522, 769), (526, 773), (532, 783), (534, 791), (535, 793), (536, 797), (642, 96), (633, 741), (19, 91), (25, 93), (44, 115), (613, 752), (607, 755), (609, 731), (469, 723), (482, 727), (510, 747), (512, 749), (543, 0)],
  [(603, 507), (325, 489), (340, 493), (352, 497), (360, 501), (361, 511), (362, 517), (545, 0)],
  [(603, 507), (323, 489), (338, 493), (348, 497), (349, 501), (350, 511), (351, 517), (545, 0)],
  [(598, 83), (602, 503), (603, 507), (606, 745), (608, 759), (610, 721), (611, 725), (612, 739), (622, 109), (631, 509), (632, 491), (637, 107), (638, 103), (645, 499), (646, 495), (642, 96), (644, 785), (630, 765), (643, 783), (19, 91), (25, 93), (44, 115), (577, 776), (521, 769), (525, 773), (530, 791), (531, 793), (633, 741), (554, 752), (607, 755), (609, 731), (469, 723), (482, 727), (510, 747), (512, 749), (543, 0)],
  [(612, 739), (622, 109), (637, 107), (638, 103), (642, 96), (19, 91), (25, 93), (44, 115), (613, 752), (607, 755), (609, 731), (469, 723), (482, 727), (510, 747), (512, 749), (543, 0)],
  [(598, 83), (622, 109), (637, 107), (638, 103), (642, 96), (644, 785), (19, 91), (25, 93), (32, 95), (43, 113), (44, 115), (579, 316), (222, 281), (231, 285), (246, 301), (249, 305), (572, 0)],
  [(259, 363), (260, 367), (261, 371), (262, 375), (263, 383), (264, 387), (265, 389), (266, 395), (546, 0)],
  [(261, 361), (274, 365), (284, 369), (287, 373), (288, 377), (289, 385), (290, 391), (291, 397), (547, 0)],
  [(651, 371), (547, 376), (269, 363), (280, 367), (294, 375), (298, 383), (299, 387), (300, 389), (302, 393), (567, 0)],
  [(651, 371), (270, 363), (281, 367), (295, 375), (304, 383), (307, 387), (308, 389), (309, 395), (546, 0)],
  [(651, 371), (266, 361), (271, 363), (279, 365), (282, 367), (296, 375), (305, 383), (309, 385), (311, 387), (314, 389), (316, 393), (567, 0)],
  [(651, 371), (267, 361), (272, 363), (283, 367), (297, 375), (306, 383), (310, 385), (312, 387), (315, 389), (317, 395), (564, 0)],
  [(598, 83), (622, 109), (637, 107), (638, 103), (265, 361), (278, 365), (300, 377), (308, 385), (315, 397), (566, 0)],
  [(598, 83), (622, 109), (637, 107), (638, 103), (651, 371), (656, 389), (566, 376), (269, 363), (280, 367), (285, 369), (292, 373), (294, 375), (298, 383), (299, 387), (301, 391), (303, 395), (652, 314), (230, 285), (254, 313), (564, 0)],
  [(648, 740), (633, 796), (516, 763), (520, 767), (524, 771), (528, 775), (537, 787), (538, 789), (541, 795), (649, 0)],
  [(603, 507), (331, 489), (346, 493), (358, 497), (368, 501), (379, 511), (382, 517), (545, 0)],
  [(602, 503), (603, 507), (631, 509), (632, 491), (646, 495), (659, 515), (576, 486), (318, 493), (319, 497), (320, 501), (321, 517), (545, 0)],
  [(603, 507), (622, 109), (638, 103), (324, 497), (326, 501), (332, 517), (563, 0)],
  [(603, 507), (622, 109), (638, 103), (1, 81), (19, 91), (25, 93), (32, 95), (36, 99), (39, 105), (42, 111), (43, 113), (44, 115), (46, 119), (661, 489), (660, 510), (356, 497), (366, 501), (380, 517), (563, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(603, 507), (622, 109), (638, 103), (217, 281), (225, 293), (226, 301), (227, 305), (229, 313), (231, 317), (232, 319), (662, 97), (642, 116), (4, 81), (24, 91), (31, 93), (35, 95), (49, 99), (62, 105), (74, 113), (75, 115), (76, 119), (661, 489), (660, 510), (356, 497), (366, 501), (380, 517), (563, 0)],
  [(603, 507), (622, 109), (638, 103), (585, 117), (642, 96), (1, 81), (19, 91), (25, 93), (32, 95), (36, 99), (39, 105), (43, 113), (44, 115), (46, 119), (563, 0)],
  [(631, 509), (632, 491), (645, 499), (646, 495), (651, 371), (659, 515), (19, 91), (25, 93), (32, 95), (36, 99), (43, 113), (44, 115), (45, 117), (663, 285), (630, 765), (643, 783), (656, 389), (647, 796), (523, 769), (527, 773), (539, 791), (540, 793), (658, 318), (223, 281), (250, 305), (256, 313), (257, 315), (655, 397), (654, 395), (657, 364), (268, 363), (273, 367), (275, 375), (276, 383), (277, 387), (546, 0)],
  [(598, 83), (622, 109), (637, 107), (638, 103), (221, 281), (229, 285), (245, 301), (248, 305), (255, 317), (256, 319), (568, 0)],
  [(651, 371), (24, 91), (31, 93), (35, 95), (49, 99), (74, 113), (75, 115), (663, 285), (666, 313), (655, 397), (657, 364), (268, 363), (273, 367), (275, 375), (276, 383), (277, 387), (279, 395), (564, 0)],
  [(651, 371), (663, 285), (667, 117), (642, 96), (19, 91), (25, 93), (32, 95), (36, 99), (43, 113), (44, 115), (666, 313), (655, 397), (657, 364), (268, 363), (273, 367), (275, 375), (276, 383), (277, 387), (279, 395), (564, 0)],
  [(265, 361), (278, 365), (286, 369), (293, 373), (300, 377), (308, 385), (313, 391), (315, 397), (547, 0)],
  [(588, 195), (90, 163), (104, 167), (111, 173), (123, 177), (133, 181), (141, 187), (142, 189), (143, 193), (144, 197), (551, 0)],
  [(588, 195), (87, 163), (101, 167), (108, 173), (115, 177), (116, 181), (117, 187), (118, 189), (119, 193), (120, 197), (551, 0)],
  [(598, 83), (622, 109), (637, 107), (638, 103), (220, 281), (228, 285), (241, 293), (244, 301), (247, 305), (251, 313), (252, 317), (253, 319), (565, 0)],
  [(598, 83), (622, 109), (637, 107), (638, 103), (218, 281), (224, 285), (233, 293), (234, 301), (235, 305), (236, 313), (237, 317), (238, 319), (565, 0)],
  [(598, 83), (622, 109), (637, 107), (638, 103), (161, 241), (176, 245), (195, 257), (201, 259), (205, 261), (208, 265), (211, 273), (212, 279), (557, 0)],
  [(598, 83), (622, 109), (637, 107), (638, 103), (219, 281), (225, 285), (239, 301), (240, 305), (242, 317), (243, 319), (568, 0)],
  [(598, 83), (622, 109), (637, 107), (638, 103), (156, 241), (172, 245), (180, 257), (181, 259), (182, 261), (183, 265), (184, 273), (185, 279), (557, 0)],
  [(169, 243), (183, 247), (189, 251), (194, 257), (204, 261), (208, 267), (209, 269), (210, 275), (559, 0)],
  [(622, 109), (18, 93), (19, 97), (20, 101), (22, 111), (24, 117), (604, 0)],
  [(598, 83), (622, 109), (637, 107), (638, 103), (677, 265), (678, 91), (574, 278), (674, 267), (676, 247), (207, 261), (581, 0)],
  [(678, 91), (679, 272), (674, 267), (676, 247), (206, 261), (215, 275), (559, 0)],
  [(598, 83), (637, 107), (677, 265), (642, 116), (31, 93), (57, 101), (75, 115), (680, 256), (193, 263), (197, 273), (198, 275), (199, 279), (573, 0)],
  [(681, 258), (181, 247), (192, 257), (200, 261), (201, 267), (203, 275), (559, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(598, 83), (622, 109), (637, 107), (638, 103), (677, 265), (678, 91), (157, 241), (173, 245), (186, 257), (187, 259), (188, 261), (190, 273), (191, 279), (557, 0)],
  [(164, 241), (171, 243), (179, 245), (191, 251), (214, 269), (682, 0)],
  [(598, 83), (622, 109), (637, 107), (638, 103), (677, 265), (678, 91), (155, 241), (165, 245), (166, 257), (167, 259), (168, 261), (170, 273), (171, 279), (557, 0)],
  [(598, 83), (622, 109), (637, 107), (638, 103), (677, 265), (678, 91), (642, 116), (684, 279), (31, 93), (57, 101), (75, 115), (683, 251), (685, 243), (682, 268), (196, 257), (202, 259), (213, 273), (574, 0)],
  [(165, 243), (172, 247), (173, 251), (174, 257), (175, 261), (176, 267), (177, 269), (178, 275), (559, 0)],
  [(598, 83), (622, 109), (637, 107), (638, 103), (677, 265), (678, 91), (687, 245), (686, 96), (25, 93), (37, 101), (44, 115), (574, 272), (680, 268), (213, 0)],
  [(688, 240), (156, 247), (160, 261), (161, 267), (162, 269), (163, 275), (559, 0)],
  [(171, 243), (185, 247), (191, 251), (199, 257), (207, 261), (212, 267), (214, 269), (216, 275), (559, 0)],
  [(637, 107), (638, 103), (670, 185), (671, 175), (72, 117), (589, 177), (594, 173), (634, 197), (636, 198), (136, 181), (150, 189), (605, 0)],
  [(588, 195), (606, 745), (608, 759), (610, 721), (611, 725), (612, 739), (486, 729), (510, 753), (587, 0)],
  [(612, 739), (465, 723), (478, 727), (484, 731), (485, 741), (486, 747), (487, 749), (488, 755), (543, 0)],
  [(588, 195), (606, 745), (608, 759), (610, 721), (611, 725), (612, 739), (693, 729), (692, 747), (587, 752), (469, 723), (482, 727), (492, 731), (504, 741), (512, 749), (514, 755), (543, 0)],
  [(598, 83), (622, 109), (637, 107), (638, 103), (677, 265), (678, 91), (687, 245), (690, 279), (694, 193), (691, 111), (689, 250), (157, 241), (188, 261), (190, 273), (686, 96), (25, 93), (44, 115), (557, 0)],
  [(603, 507), (330, 489), (345, 493), (357, 497), (367, 501), (378, 511), (381, 517), (545, 0)],
  [(603, 507), (631, 509), (677, 265), (687, 245), (690, 279), (694, 193), (696, 513), (691, 111), (664, 516), (686, 96), (321, 487), (332, 489), (347, 493), (380, 511), (25, 93), (37, 101), (44, 115), (685, 243), (688, 256), (193, 263), (198, 275), (578, 0)],
  [(631, 509), (632, 491), (645, 499), (646, 495), (659, 515), (678, 91), (687, 245), (694, 193), (696, 513), (697, 500), (691, 111), (320, 487), (326, 489), (341, 493), (366, 511), (663, 285), (686, 96), (630, 765), (643, 783), (25, 93), (32, 95), (43, 113), (44, 115), (45, 117), (666, 313), (672, 311), (673, 289), (675, 293), (647, 796), (523, 769), (527, 773), (539, 791), (540, 793), (658, 318), (223, 281), (250, 305), (258, 317), (650, 361), (653, 385), (665, 0)],
  [(155, 243), (158, 257), (159, 259), (695, 0)],
  [(687, 245), (694, 193), (699, 241), (691, 111), (686, 96), (25, 93), (37, 101), (44, 115), (683, 251), (697, 500), (698, 518), (369, 0)],
  [(669, 389), (694, 193), (223, 281), (232, 285), (238, 289), (243, 293), (250, 305), (253, 311), (256, 313), (258, 317), (691, 111), (650, 361), (653, 385), (668, 0)],
  [(631, 509), (632, 491), (645, 499), (646, 495), (659, 515), (687, 245), (694, 193), (696, 513), (699, 241), (701, 319), (319, 487), (324, 489), (339, 493), (356, 511), (359, 519), (691, 111), (630, 765), (643, 783), (686, 96), (45, 117), (647, 796), (523, 769), (527, 773), (539, 791), (540, 793), (658, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(702, 497), (700, 258), (167, 243), (181, 247), (187, 251), (192, 257), (200, 261), (201, 267), (202, 269), (203, 275), (559, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 643 then (if i < 603 then hintsAtPart0[i-583]?.getD [] else (if i < 623 then hintsAtPart1[i-603]?.getD [] else hintsAtPart2[i-623]?.getD [])) else (if i < 683 then (if i < 663 then hintsAtPart3[i-643]?.getD [] else hintsAtPart4[i-663]?.getD []) else (if i < 703 then hintsAtPart5[i-683]?.getD [] else hintsAtPart6[i-703]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (583+i)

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
theorem allSeedsChunk576 : (List.range' 576 7).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 583) : testSeed i = true := by
  have partition : List.range 583 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 7) := by decide +kernel
  have all : (List.range 583).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576]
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
theorem allRupChunk120 : (List.range' 120 1).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 121) : testRup i = true := by
  have partition : List.range 121 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 1) := by decide +kernel
  have all : (List.range 121).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 583 703 allSeeds
  · intro j lo hi
    have check := allRup (j-583) (by omega)
    have e : 583+(j-583) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30659_aux

theorem PEqualNP.Outside.L_lib_30659 :
    let N : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [4, 14], [5, 15], [16, 17], [7, 18], [8, 9], [9, 10], [10, 19], [0, 1], [1, 2, 12], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7, 17], [6, 7], [7, 8], [0, 10]]
    ∀ M : List (List ℕ), M.length = 20 →
      (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 11 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30659_aux.verified M hM
