import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29507_aux
def base : List (List ℕ) := [[11, 12], [2, 3], [13, 14], [4, 5], [5, 15], [6, 7], [7, 8], [16, 17], [9, 10], [0, 10], [0, 18], [1, 2, 12], [1, 2], [3, 4, 14], [3, 4], [5, 6], [8, 9, 17], [8, 9], [0, 1]]
def n : ℕ := 19
def s : ℕ := 0
def t : ℕ := 1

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
  [153, 155],
  [153, 159],
  [153, 165],
  [153, 169],
  [153, 173],
  [153, 177],
  [153, 181],
  [153, 189],
  [155, 157],
  [155, 167],
  [155, 171],
  [155, 175],
  [155, 177],
  [155, 179],
  [155, 181],
  [155, 185],
  [155, 187],
  [157, 159],
  [157, 165],
  [157, 169]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [157, 171],
  [157, 173],
  [157, 177],
  [157, 187],
  [157, 189],
  [159, 165],
  [159, 167],
  [159, 171],
  [159, 173],
  [159, 175],
  [159, 181],
  [159, 187],
  [159, 189],
  [165, 167],
  [165, 171],
  [165, 173],
  [165, 175],
  [165, 177],
  [165, 179],
  [165, 181]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [165, 185],
  [165, 187],
  [165, 189],
  [167, 169],
  [167, 173],
  [167, 175],
  [167, 181],
  [167, 185],
  [167, 189],
  [169, 171],
  [169, 173],
  [169, 175],
  [169, 177],
  [169, 179],
  [169, 181],
  [169, 187],
  [169, 189],
  [171, 173],
  [171, 175],
  [171, 177]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [171, 181],
  [171, 185],
  [171, 189],
  [173, 175],
  [173, 177],
  [173, 179],
  [173, 181],
  [173, 185],
  [173, 187],
  [175, 177],
  [175, 181],
  [175, 185],
  [175, 187],
  [175, 189],
  [177, 181],
  [177, 187],
  [177, 189],
  [179, 181],
  [181, 185],
  [181, 187]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [181, 189],
  [185, 187],
  [185, 189],
  [187, 189],
  [229, 231],
  [229, 235],
  [229, 239],
  [229, 247],
  [229, 249],
  [229, 251],
  [229, 257],
  [229, 261],
  [229, 263],
  [229, 265],
  [231, 247],
  [231, 253],
  [231, 261],
  [231, 263],
  [235, 247],
  [235, 253]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [235, 261],
  [235, 263],
  [239, 247],
  [239, 253],
  [239, 261],
  [239, 263],
  [247, 249],
  [247, 251],
  [247, 257],
  [247, 263],
  [247, 265],
  [249, 253],
  [249, 261],
  [251, 253],
  [251, 261],
  [251, 263],
  [253, 257],
  [253, 265],
  [257, 261],
  [257, 263]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [261, 263],
  [261, 265],
  [263, 265],
  [305, 307],
  [305, 311],
  [305, 315],
  [305, 319],
  [305, 327],
  [305, 341],
  [307, 309],
  [307, 313],
  [307, 317],
  [307, 327],
  [307, 329],
  [307, 331],
  [307, 335],
  [307, 339],
  [307, 341],
  [309, 311],
  [309, 315]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [309, 319],
  [309, 341],
  [311, 313],
  [311, 317],
  [311, 327],
  [311, 329],
  [311, 331],
  [311, 335],
  [311, 339],
  [311, 341],
  [313, 315],
  [313, 319],
  [313, 341],
  [315, 317],
  [315, 327],
  [315, 329],
  [315, 331],
  [315, 335],
  [315, 339],
  [315, 341]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [317, 319],
  [317, 341],
  [319, 327],
  [319, 329],
  [319, 331],
  [319, 335],
  [319, 339],
  [319, 341],
  [327, 329],
  [327, 333],
  [327, 337],
  [327, 339],
  [327, 341],
  [329, 333],
  [329, 337],
  [329, 341],
  [331, 333],
  [331, 337],
  [331, 341],
  [333, 339]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [333, 341],
  [335, 341],
  [337, 339],
  [337, 341],
  [339, 341],
  [385, 387],
  [385, 391],
  [385, 395],
  [385, 399],
  [385, 403],
  [385, 405],
  [385, 407],
  [385, 413],
  [385, 415],
  [387, 389],
  [387, 393],
  [387, 397],
  [387, 411],
  [389, 391],
  [389, 395]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [389, 399],
  [389, 403],
  [389, 405],
  [389, 407],
  [389, 413],
  [389, 415],
  [391, 393],
  [391, 397],
  [391, 411],
  [393, 395],
  [393, 399],
  [393, 403],
  [393, 405],
  [393, 407],
  [393, 413],
  [393, 415],
  [395, 397],
  [395, 411],
  [397, 399],
  [397, 403]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [397, 405],
  [397, 407],
  [397, 413],
  [397, 415],
  [399, 411],
  [403, 405],
  [403, 407],
  [403, 411],
  [403, 415],
  [405, 411],
  [405, 413],
  [407, 409],
  [407, 411],
  [407, 413],
  [407, 415],
  [411, 413],
  [411, 415],
  [413, 415],
  [463, 469],
  [463, 473]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [463, 477],
  [463, 493],
  [465, 469],
  [465, 473],
  [465, 477],
  [465, 479],
  [465, 483],
  [465, 485],
  [465, 487],
  [465, 489],
  [465, 491],
  [465, 493],
  [467, 473],
  [467, 477],
  [467, 493],
  [469, 473],
  [469, 477],
  [469, 483],
  [469, 485],
  [469, 487]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [469, 489],
  [469, 493],
  [471, 477],
  [471, 493],
  [473, 477],
  [473, 479],
  [473, 483],
  [473, 485],
  [473, 487],
  [473, 489],
  [473, 493],
  [477, 483],
  [477, 485],
  [477, 487],
  [477, 489],
  [477, 493],
  [479, 485],
  [479, 487],
  [483, 485],
  [483, 487]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [483, 493],
  [485, 487],
  [485, 491],
  [485, 493],
  [487, 489],
  [487, 491],
  [487, 493],
  [489, 493],
  [533, 535],
  [533, 545],
  [533, 549],
  [533, 553],
  [533, 563],
  [533, 569],
  [535, 543],
  [535, 547],
  [535, 551],
  [535, 555],
  [535, 557],
  [535, 559]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [535, 563],
  [535, 565],
  [535, 567],
  [543, 545],
  [543, 549],
  [543, 553],
  [543, 569],
  [545, 547],
  [545, 551],
  [545, 555],
  [545, 557],
  [545, 559],
  [545, 563],
  [545, 565],
  [547, 549],
  [547, 553],
  [547, 569],
  [549, 551],
  [549, 555],
  [549, 557]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [549, 559],
  [549, 563],
  [551, 553],
  [551, 563],
  [551, 569],
  [553, 555],
  [553, 557],
  [553, 559],
  [553, 563],
  [553, 567],
  [555, 563],
  [555, 569],
  [557, 563],
  [557, 569],
  [559, 563],
  [559, 569],
  [563, 565],
  [563, 569],
  [565, 567],
  [571, 573]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [571, 577],
  [571, 587],
  [571, 591],
  [571, 599],
  [571, 607],
  [573, 585],
  [573, 587],
  [573, 589],
  [573, 593],
  [573, 595],
  [573, 603],
  [573, 605],
  [577, 585],
  [577, 587],
  [577, 589],
  [577, 593],
  [577, 595],
  [577, 603],
  [577, 605],
  [585, 587]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [585, 591],
  [585, 597],
  [585, 607],
  [587, 589],
  [587, 591],
  [587, 593],
  [587, 595],
  [587, 605],
  [587, 607],
  [589, 591],
  [589, 599],
  [589, 607],
  [591, 593],
  [591, 595],
  [591, 603],
  [591, 605],
  [593, 597],
  [593, 607],
  [595, 597],
  [595, 607]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [597, 603],
  [597, 605],
  [603, 607],
  [605, 607],
  [306, 310, 314, 318, 326, 332, 336, 340],
  [230, 234, 238, 246, 248, 250, 256, 260, 262, 264],
  [572, 576, 586, 590, 592, 598, 602, 606],
  [154, 158, 164, 168, 172, 174, 180, 184, 188],
  [464, 468, 472, 476, 478, 482, 486, 490, 492],
  [468, 472, 476, 478, 484, 490, 492, 532, 542, 546, 550, 556, 558, 562, 564],
  [472, 476, 484, 488, 492, 532, 542, 544, 546, 550, 554, 556, 558, 562, 566],
  [484, 532, 542, 544, 546, 548, 550, 552, 554, 556, 558, 562, 564, 566, 568],
  [534, 544, 548, 552, 562, 568],
  [386, 390, 394, 398, 402, 404, 406, 412, 414, 464, 468, 472, 476, 484, 486],
  [304, 326, 328, 338, 340, 462, 464, 466, 468, 470, 472, 482, 484, 486, 488],
  [306, 310, 314, 318, 328, 332, 336, 340],
  [306, 310, 314, 318, 328, 332, 338, 384, 388, 392, 396, 402, 406, 410, 412],
  [306, 310, 314, 318, 326, 330, 338, 340],
  [464, 468, 472, 476, 484, 486, 492],
  [152, 158, 164, 166, 170, 174, 176, 180, 186, 464, 472, 476, 482, 488, 492]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [154, 158, 164, 166, 168, 170, 172, 176, 180, 184, 186, 188],
  [154, 158, 164, 166, 168, 170, 172, 176, 184, 186, 188],
  [154, 158, 164, 166, 168, 172, 174, 180, 186, 188],
  [306, 310, 314, 318, 326, 332, 336, 384, 388, 392, 396, 404, 406, 410, 414],
  [304, 310, 314, 318, 326, 328, 332, 338, 464, 468, 472, 482, 486, 488, 492],
  [152, 158, 164, 166, 168, 170, 174, 176, 180, 184, 186, 464, 476, 482, 492],
  [230, 234, 238, 250, 256, 260, 264, 304, 308, 312, 316, 328, 330, 334, 338],
  [152, 156, 164, 166, 170, 174, 180, 186, 534, 548, 552, 556, 558, 564, 568],
  [306, 310, 314, 318, 328, 330, 336, 384, 388, 392, 396, 402, 408, 410, 414],
  [152, 158, 166, 170, 174, 176, 178, 186, 464, 468, 472, 476, 484, 488, 492],
  [464, 472, 476, 482, 484, 486, 488, 492, 570, 576, 584, 588, 592, 594, 604],
  [572, 576, 586, 590, 596, 606],
  [462, 464, 476, 482, 484, 486, 492, 570, 584, 586, 588, 592, 594, 602, 604],
  [152, 156, 166, 170, 174, 178, 180, 184, 186, 534, 544, 548, 552, 556, 568],
  [228, 246, 252, 260, 262, 462, 464, 466, 468, 476, 478, 482, 484, 486, 492],
  [230, 234, 238, 248, 250, 256, 262, 264],
  [485],
  [329],
  [340, 338, 306, 314, 318, 326, 310],
  [387, 392, 306, 314, 318, 338, 332, 310, 396, 402, 406, 410, 412]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [392, 394, 306, 314, 318, 338, 332, 396, 402, 406, 410, 412, 310, 398, 404, 414, 464, 468, 472, 476, 486],
  [394, 396, 402, 404, 406, 412, 414, 464, 468, 472, 476, 486, 306, 314, 318, 338, 332, 398, 410, 310],
  [396, 398, 306, 314, 318, 338, 332, 402, 406, 410, 412, 404, 414, 464, 468, 472, 476, 486, 310],
  [398, 402, 404, 406, 412, 414, 464, 468, 472, 476, 486, 306, 314, 318, 338, 332, 410, 310],
  [402, 404, 306, 314, 318, 338, 332, 406, 410, 412, 310, 414, 464, 468, 472, 476, 486],
  [404, 406, 306, 314, 318, 326, 310, 410, 414, 338, 412, 464, 468, 472, 476, 486],
  [406, 410, 306, 314, 318, 338, 310, 412, 326, 414, 464, 468, 472, 476, 486],
  [410, 412, 306, 314, 318, 414, 338, 310, 326, 464, 468, 472, 476, 486],
  [412, 414, 464, 468, 472, 476, 486, 306, 314, 318, 338, 310, 326],
  [414, 476, 306, 314, 318, 464, 468, 472, 310, 486, 338, 326],
  [415, 338, 306, 314, 318, 310, 332],
  [545, 550, 472, 476, 478, 490, 492, 468, 556, 558, 562],
  [546, 532, 472, 476, 478, 490, 492, 542, 550, 556, 558, 562, 468, 488, 554],
  [555],
  [311, 462, 488, 464, 466, 468, 470, 472, 482, 486],
  [307, 462, 488, 464, 486, 466, 468, 470, 472, 482],
  [341, 338, 486, 310, 414, 468, 464, 306, 472, 326, 476],
  [338, 326, 486, 414, 468, 464, 472, 476, 462, 466, 470, 482, 488],
  [339],
  [493, 488, 326, 464, 304, 468, 472, 486, 340]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [489],
  [305],
  [327],
  [533],
  [569, 476, 472, 478, 490, 492, 468],
  [559],
  [493, 340],
  [549, 476, 468, 472, 478, 492, 490],
  [551],
  [552, 544, 548, 568, 562],
  [477],
  [544, 568, 492, 562, 548, 472],
  [465, 545, 562],
  [545, 492, 472, 468],
  [493],
  [165, 156, 170, 174, 166, 534, 544, 548, 552, 556, 568],
  [167],
  [155, 468, 170, 174, 164, 472, 180, 158],
  [468, 472, 170, 174, 164, 180, 158, 172, 184, 188],
  [169, 464, 158, 174, 170, 164, 180, 482, 472]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [472, 170, 158, 174, 180, 164, 172, 184, 188],
  [168, 170, 180, 174, 158, 164, 184, 172, 188],
  [563, 548, 170, 174, 164, 152, 156, 186, 180, 568],
  [229],
  [261],
  [247],
  [173, 464],
  [483],
  [186, 170, 472, 158, 164, 464, 176, 174, 180, 154],
  [170, 174, 180, 164, 158, 472, 464, 176, 468],
  [174, 176, 158, 180, 472, 464, 164, 468],
  [176, 158, 164, 180, 472, 464, 468],
  [177, 548, 563, 568],
  [472, 180, 164, 464, 468],
  [262, 486, 464, 468, 478, 462, 466],
  [341, 250, 256, 230, 234, 238, 264],
  [317],
  [307, 256, 230, 234, 238, 264, 250],
  [335],
  [319, 230, 234, 238, 264, 250, 256]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [313],
  [164, 468, 464, 472],
  [468, 464, 472],
  [563, 165],
  [571, 586, 590, 592, 598, 602, 606],
  [573, 486, 462, 464],
  [605],
  [486, 594, 464, 586, 584, 592, 570, 602, 588],
  [487],
  [595],
  [607, 464],
  [585],
  [590, 598, 586, 602, 464, 606, 572, 592],
  [591, 464],
  [464, 572, 586, 602, 592],
  [186, 180, 563, 548, 174, 156, 170, 568],
  [180, 156, 170, 563, 548, 174, 568],
  [181],
  [184, 188, 170, 172, 164, 158, 168, 186],
  [188, 172, 186, 168, 158, 164, 170]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [189],
  [173],
  [593],
  [586, 572, 464],
  [315, 234, 256, 264, 250, 230, 238],
  [263],
  [464, 472],
  [157],
  [171],
  [473],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 260 then (if i < 120 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 80 then rowsAtPart3[i-60]?.getD [] else (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []))) else (if i < 180 then (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])) else (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD [])))) else (if i < 380 then (if i < 320 then (if i < 280 then rowsAtPart13[i-260]?.getD [] else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD [])) else (if i < 340 then rowsAtPart16[i-320]?.getD [] else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []))) else (if i < 440 then (if i < 400 then rowsAtPart19[i-380]?.getD [] else (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD [])) else (if i < 480 then (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []) else (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 6),
  (1, 4, 0, 8),
  (1, 4, 0, 10),
  (1, 4, 0, 12),
  (1, 4, 0, 14),
  (1, 4, 0, 18),
  (1, 4, 1, 2),
  (1, 4, 1, 7),
  (1, 4, 1, 9),
  (1, 4, 1, 11),
  (1, 4, 1, 12),
  (1, 4, 1, 13),
  (1, 4, 1, 14),
  (1, 4, 1, 16),
  (1, 4, 1, 17),
  (1, 4, 2, 3),
  (1, 4, 2, 6),
  (1, 4, 2, 8)
]

def keysAtPart1 : Array (Key) := #[
  (1, 4, 2, 9),
  (1, 4, 2, 10),
  (1, 4, 2, 12),
  (1, 4, 2, 17),
  (1, 4, 2, 18),
  (1, 4, 3, 6),
  (1, 4, 3, 7),
  (1, 4, 3, 9),
  (1, 4, 3, 10),
  (1, 4, 3, 11),
  (1, 4, 3, 14),
  (1, 4, 3, 17),
  (1, 4, 3, 18),
  (1, 4, 6, 7),
  (1, 4, 6, 9),
  (1, 4, 6, 10),
  (1, 4, 6, 11),
  (1, 4, 6, 12),
  (1, 4, 6, 13),
  (1, 4, 6, 14)
]

def keysAtPart2 : Array (Key) := #[
  (1, 4, 6, 16),
  (1, 4, 6, 17),
  (1, 4, 6, 18),
  (1, 4, 7, 8),
  (1, 4, 7, 10),
  (1, 4, 7, 11),
  (1, 4, 7, 14),
  (1, 4, 7, 16),
  (1, 4, 7, 18),
  (1, 4, 8, 9),
  (1, 4, 8, 10),
  (1, 4, 8, 11),
  (1, 4, 8, 12),
  (1, 4, 8, 13),
  (1, 4, 8, 14),
  (1, 4, 8, 17),
  (1, 4, 8, 18),
  (1, 4, 9, 10),
  (1, 4, 9, 11),
  (1, 4, 9, 12)
]

def keysAtPart3 : Array (Key) := #[
  (1, 4, 9, 14),
  (1, 4, 9, 16),
  (1, 4, 9, 18),
  (1, 4, 10, 11),
  (1, 4, 10, 12),
  (1, 4, 10, 13),
  (1, 4, 10, 14),
  (1, 4, 10, 16),
  (1, 4, 10, 17),
  (1, 4, 11, 12),
  (1, 4, 11, 14),
  (1, 4, 11, 16),
  (1, 4, 11, 17),
  (1, 4, 11, 18),
  (1, 4, 12, 14),
  (1, 4, 12, 17),
  (1, 4, 12, 18),
  (1, 4, 13, 14),
  (1, 4, 14, 16),
  (1, 4, 14, 17)
]

def keysAtPart4 : Array (Key) := #[
  (1, 4, 14, 18),
  (1, 4, 16, 17),
  (1, 4, 16, 18),
  (1, 4, 17, 18),
  (1, 6, 0, 1),
  (1, 6, 0, 3),
  (1, 6, 0, 5),
  (1, 6, 0, 9),
  (1, 6, 0, 10),
  (1, 6, 0, 11),
  (1, 6, 0, 14),
  (1, 6, 0, 16),
  (1, 6, 0, 17),
  (1, 6, 0, 18),
  (1, 6, 1, 9),
  (1, 6, 1, 12),
  (1, 6, 1, 16),
  (1, 6, 1, 17),
  (1, 6, 3, 9),
  (1, 6, 3, 12)
]

def keysAtPart5 : Array (Key) := #[
  (1, 6, 3, 16),
  (1, 6, 3, 17),
  (1, 6, 5, 9),
  (1, 6, 5, 12),
  (1, 6, 5, 16),
  (1, 6, 5, 17),
  (1, 6, 9, 10),
  (1, 6, 9, 11),
  (1, 6, 9, 14),
  (1, 6, 9, 17),
  (1, 6, 9, 18),
  (1, 6, 10, 12),
  (1, 6, 10, 16),
  (1, 6, 11, 12),
  (1, 6, 11, 16),
  (1, 6, 11, 17),
  (1, 6, 12, 14),
  (1, 6, 12, 18),
  (1, 6, 14, 16),
  (1, 6, 14, 17)
]

def keysAtPart6 : Array (Key) := #[
  (1, 6, 16, 17),
  (1, 6, 16, 18),
  (1, 6, 17, 18),
  (1, 8, 0, 1),
  (1, 8, 0, 3),
  (1, 8, 0, 5),
  (1, 8, 0, 7),
  (1, 8, 0, 11),
  (1, 8, 0, 18),
  (1, 8, 1, 2),
  (1, 8, 1, 4),
  (1, 8, 1, 6),
  (1, 8, 1, 11),
  (1, 8, 1, 12),
  (1, 8, 1, 13),
  (1, 8, 1, 15),
  (1, 8, 1, 17),
  (1, 8, 1, 18),
  (1, 8, 2, 3),
  (1, 8, 2, 5)
]

def keysAtPart7 : Array (Key) := #[
  (1, 8, 2, 7),
  (1, 8, 2, 18),
  (1, 8, 3, 4),
  (1, 8, 3, 6),
  (1, 8, 3, 11),
  (1, 8, 3, 12),
  (1, 8, 3, 13),
  (1, 8, 3, 15),
  (1, 8, 3, 17),
  (1, 8, 3, 18),
  (1, 8, 4, 5),
  (1, 8, 4, 7),
  (1, 8, 4, 18),
  (1, 8, 5, 6),
  (1, 8, 5, 11),
  (1, 8, 5, 12),
  (1, 8, 5, 13),
  (1, 8, 5, 15),
  (1, 8, 5, 17),
  (1, 8, 5, 18)
]

def keysAtPart8 : Array (Key) := #[
  (1, 8, 6, 7),
  (1, 8, 6, 18),
  (1, 8, 7, 11),
  (1, 8, 7, 12),
  (1, 8, 7, 13),
  (1, 8, 7, 15),
  (1, 8, 7, 17),
  (1, 8, 7, 18),
  (1, 8, 11, 12),
  (1, 8, 11, 14),
  (1, 8, 11, 16),
  (1, 8, 11, 17),
  (1, 8, 11, 18),
  (1, 8, 12, 14),
  (1, 8, 12, 16),
  (1, 8, 12, 18),
  (1, 8, 13, 14),
  (1, 8, 13, 16),
  (1, 8, 13, 18),
  (1, 8, 14, 17)
]

def keysAtPart9 : Array (Key) := #[
  (1, 8, 14, 18),
  (1, 8, 15, 18),
  (1, 8, 16, 17),
  (1, 8, 16, 18),
  (1, 8, 17, 18),
  (1, 10, 2, 3),
  (1, 10, 2, 5),
  (1, 10, 2, 7),
  (1, 10, 2, 9),
  (1, 10, 2, 11),
  (1, 10, 2, 12),
  (1, 10, 2, 13),
  (1, 10, 2, 16),
  (1, 10, 2, 17),
  (1, 10, 3, 4),
  (1, 10, 3, 6),
  (1, 10, 3, 8),
  (1, 10, 3, 15),
  (1, 10, 4, 5),
  (1, 10, 4, 7)
]

def keysAtPart10 : Array (Key) := #[
  (1, 10, 4, 9),
  (1, 10, 4, 11),
  (1, 10, 4, 12),
  (1, 10, 4, 13),
  (1, 10, 4, 16),
  (1, 10, 4, 17),
  (1, 10, 5, 6),
  (1, 10, 5, 8),
  (1, 10, 5, 15),
  (1, 10, 6, 7),
  (1, 10, 6, 9),
  (1, 10, 6, 11),
  (1, 10, 6, 12),
  (1, 10, 6, 13),
  (1, 10, 6, 16),
  (1, 10, 6, 17),
  (1, 10, 7, 8),
  (1, 10, 7, 15),
  (1, 10, 8, 9),
  (1, 10, 8, 11)
]

def keysAtPart11 : Array (Key) := #[
  (1, 10, 8, 12),
  (1, 10, 8, 13),
  (1, 10, 8, 16),
  (1, 10, 8, 17),
  (1, 10, 9, 15),
  (1, 10, 11, 12),
  (1, 10, 11, 13),
  (1, 10, 11, 15),
  (1, 10, 11, 17),
  (1, 10, 12, 15),
  (1, 10, 12, 16),
  (1, 10, 13, 14),
  (1, 10, 13, 15),
  (1, 10, 13, 16),
  (1, 10, 13, 17),
  (1, 10, 15, 16),
  (1, 10, 15, 17),
  (1, 10, 16, 17),
  (1, 12, 3, 6),
  (1, 12, 3, 8)
]

def keysAtPart12 : Array (Key) := #[
  (1, 12, 3, 10),
  (1, 12, 3, 18),
  (1, 12, 4, 6),
  (1, 12, 4, 8),
  (1, 12, 4, 10),
  (1, 12, 4, 11),
  (1, 12, 4, 13),
  (1, 12, 4, 14),
  (1, 12, 4, 15),
  (1, 12, 4, 16),
  (1, 12, 4, 17),
  (1, 12, 4, 18),
  (1, 12, 5, 8),
  (1, 12, 5, 10),
  (1, 12, 5, 18),
  (1, 12, 6, 8),
  (1, 12, 6, 10),
  (1, 12, 6, 13),
  (1, 12, 6, 14),
  (1, 12, 6, 15)
]

def keysAtPart13 : Array (Key) := #[
  (1, 12, 6, 16),
  (1, 12, 6, 18),
  (1, 12, 7, 10),
  (1, 12, 7, 18),
  (1, 12, 8, 10),
  (1, 12, 8, 11),
  (1, 12, 8, 13),
  (1, 12, 8, 14),
  (1, 12, 8, 15),
  (1, 12, 8, 16),
  (1, 12, 8, 18),
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 10, 15),
  (1, 12, 10, 16),
  (1, 12, 10, 18),
  (1, 12, 11, 14),
  (1, 12, 11, 15),
  (1, 12, 13, 14),
  (1, 12, 13, 15)
]

def keysAtPart14 : Array (Key) := #[
  (1, 12, 13, 18),
  (1, 12, 14, 15),
  (1, 12, 14, 17),
  (1, 12, 14, 18),
  (1, 12, 15, 16),
  (1, 12, 15, 17),
  (1, 12, 15, 18),
  (1, 12, 16, 18),
  (1, 14, 0, 1),
  (1, 14, 0, 6),
  (1, 14, 0, 8),
  (1, 14, 0, 10),
  (1, 14, 0, 15),
  (1, 14, 0, 18),
  (1, 14, 1, 5),
  (1, 14, 1, 7),
  (1, 14, 1, 9),
  (1, 14, 1, 11),
  (1, 14, 1, 12),
  (1, 14, 1, 13)
]

def keysAtPart15 : Array (Key) := #[
  (1, 14, 1, 15),
  (1, 14, 1, 16),
  (1, 14, 1, 17),
  (1, 14, 5, 6),
  (1, 14, 5, 8),
  (1, 14, 5, 10),
  (1, 14, 5, 18),
  (1, 14, 6, 7),
  (1, 14, 6, 9),
  (1, 14, 6, 11),
  (1, 14, 6, 12),
  (1, 14, 6, 13),
  (1, 14, 6, 15),
  (1, 14, 6, 16),
  (1, 14, 7, 8),
  (1, 14, 7, 10),
  (1, 14, 7, 18),
  (1, 14, 8, 9),
  (1, 14, 8, 11),
  (1, 14, 8, 12)
]

def keysAtPart16 : Array (Key) := #[
  (1, 14, 8, 13),
  (1, 14, 8, 15),
  (1, 14, 9, 10),
  (1, 14, 9, 15),
  (1, 14, 9, 18),
  (1, 14, 10, 11),
  (1, 14, 10, 12),
  (1, 14, 10, 13),
  (1, 14, 10, 15),
  (1, 14, 10, 17),
  (1, 14, 11, 15),
  (1, 14, 11, 18),
  (1, 14, 12, 15),
  (1, 14, 12, 18),
  (1, 14, 13, 15),
  (1, 14, 13, 18),
  (1, 14, 15, 16),
  (1, 14, 15, 18),
  (1, 14, 16, 17),
  (1, 15, 0, 1)
]

def keysAtPart17 : Array (Key) := #[
  (1, 15, 0, 3),
  (1, 15, 0, 8),
  (1, 15, 0, 10),
  (1, 15, 0, 14),
  (1, 15, 0, 18),
  (1, 15, 1, 7),
  (1, 15, 1, 8),
  (1, 15, 1, 9),
  (1, 15, 1, 11),
  (1, 15, 1, 12),
  (1, 15, 1, 16),
  (1, 15, 1, 17),
  (1, 15, 3, 7),
  (1, 15, 3, 8),
  (1, 15, 3, 9),
  (1, 15, 3, 11),
  (1, 15, 3, 12),
  (1, 15, 3, 16),
  (1, 15, 3, 17),
  (1, 15, 7, 8)
]

def keysAtPart18 : Array (Key) := #[
  (1, 15, 7, 10),
  (1, 15, 7, 13),
  (1, 15, 7, 18),
  (1, 15, 8, 9),
  (1, 15, 8, 10),
  (1, 15, 8, 11),
  (1, 15, 8, 12),
  (1, 15, 8, 17),
  (1, 15, 8, 18),
  (1, 15, 9, 10),
  (1, 15, 9, 14),
  (1, 15, 9, 18),
  (1, 15, 10, 11),
  (1, 15, 10, 12),
  (1, 15, 10, 16),
  (1, 15, 10, 17),
  (1, 15, 11, 13),
  (1, 15, 11, 18),
  (1, 15, 12, 13),
  (1, 15, 12, 18)
]

def keysAtPart19 : Array (Key) := #[
  (1, 15, 13, 16),
  (1, 15, 13, 17),
  (1, 15, 16, 18),
  (1, 15, 17, 18),
  (2, 176469, 0, 0),
  (2, 45141, 0, 0),
  (2, 176789, 0, 0),
  (2, 144021, 0, 0),
  (2, 86697, 0, 0),
  (2, 111289, 0, 0),
  (2, 178937, 0, 0),
  (2, 507897, 0, 0),
  (2, 228005, 0, 0),
  (2, 473769, 0, 0),
  (2, 400897, 0, 0),
  (2, 174421, 0, 0),
  (2, 371029, 0, 0),
  (2, 119125, 0, 0),
  (2, 211625, 0, 0),
  (2, 187113, 0, 0)
]

def keysAtPart20 : Array (Key) := #[
  (2, 10261, 0, 0),
  (2, 26645, 0, 0),
  (2, 78357, 0, 0),
  (2, 438613, 0, 0),
  (2, 155305, 0, 0),
  (2, 252905, 0, 0),
  (2, 177749, 0, 0),
  (2, 183013, 0, 0),
  (2, 444757, 0, 0),
  (2, 178857, 0, 0),
  (2, 137961, 0, 0),
  (2, 252565, 0, 0),
  (2, 203745, 0, 0),
  (2, 256677, 0, 0),
  (2, 201601, 0, 0),
  (2, 111189, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 140 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))))) else (if i < 300 then (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))) else (if i < 360 then (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0))) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(247, 465), (258, 469), (267, 473), (272, 477), (276, 479), (278, 483), (281, 487), (282, 491), (283, 493), (388, 0)],
  [(133, 307), (145, 311), (155, 315), (163, 319), (168, 327), (173, 333), (174, 337), (175, 341), (384, 0)],
  [(397, 330), (176, 333), (177, 337), (384, 0)],
  [(417, 329), (185, 385), (194, 389), (396, 0)],
  [(416, 485), (417, 329), (419, 387), (393, 390), (186, 385), (198, 389), (396, 0)],
  [(416, 485), (420, 392), (195, 387), (206, 391), (393, 0)],
  [(417, 329), (421, 394), (187, 385), (199, 389), (209, 393), (396, 0)],
  [(416, 485), (422, 396), (196, 387), (207, 391), (216, 395), (393, 0)],
  [(417, 329), (423, 398), (188, 385), (200, 389), (210, 393), (218, 397), (396, 0)],
  [(418, 340), (180, 333), (183, 337), (424, 402), (189, 385), (201, 389), (211, 393), (219, 397), (403, 0)],
  [(417, 329), (418, 340), (425, 404), (180, 333), (190, 385), (202, 389), (212, 393), (220, 397), (225, 403), (396, 0)],
  [(417, 329), (418, 340), (426, 406), (178, 331), (183, 337), (191, 385), (203, 389), (213, 393), (221, 397), (226, 403), (231, 409), (408, 0)],
  [(416, 485), (427, 410), (197, 387), (208, 391), (217, 395), (224, 399), (227, 403), (229, 405), (232, 407), (393, 0)],
  [(418, 340), (428, 412), (180, 333), (183, 337), (192, 385), (204, 389), (214, 393), (222, 397), (230, 405), (233, 407), (235, 411), (403, 0)],
  [(417, 329), (193, 385), (205, 389), (215, 393), (223, 397), (228, 403), (234, 407), (236, 411), (237, 413), (396, 0)],
  [(416, 485), (289, 533), (303, 543), (307, 547), (313, 565), (389, 0)],
  [(416, 485), (431, 545), (389, 564), (390, 566), (338, 0)],
  [(297, 535), (309, 545), (318, 549), (325, 553), (330, 563), (331, 569), (392, 0)],
  [(416, 485), (417, 329), (124, 305), (144, 327), (148, 339), (149, 341), (394, 0)],
  [(416, 485), (417, 329), (123, 305), (132, 327), (136, 339), (137, 341), (394, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(159, 315), (167, 319), (429, 0)],
  [(416, 485), (417, 329), (434, 311), (435, 307), (436, 341), (394, 304), (125, 315), (126, 319), (418, 0)],
  [(136, 307), (148, 311), (158, 315), (166, 319), (171, 327), (179, 333), (182, 337), (184, 341), (384, 0)],
  [(416, 485), (417, 329), (438, 339), (241, 463), (254, 467), (263, 471), (280, 483), (394, 0)],
  [(416, 485), (249, 465), (260, 469), (269, 473), (274, 477), (284, 487), (287, 493), (398, 0)],
  [(438, 339), (123, 307), (124, 311), (125, 315), (126, 319), (127, 327), (128, 341), (418, 0)],
  [(417, 329), (132, 307), (144, 311), (154, 315), (162, 319), (169, 333), (170, 337), (172, 341), (395, 0)],
  [(288, 535), (289, 545), (290, 549), (291, 553), (292, 563), (293, 569), (392, 0)],
  [(433, 555), (440, 489), (443, 533), (306, 543), (316, 547), (324, 551), (333, 557), (335, 559), (337, 563), (432, 0)],
  [(299, 535), (311, 545), (320, 549), (327, 553), (334, 563), (335, 569), (392, 0)],
  [(440, 489), (441, 305), (442, 327), (251, 465), (261, 469), (270, 473), (286, 487), (439, 0)],
  [(433, 555), (440, 489), (443, 533), (445, 559), (304, 543), (314, 547), (317, 551), (319, 557), (321, 563), (432, 0)],
  [(296, 535), (308, 545), (317, 549), (322, 553), (323, 563), (324, 569), (392, 0)],
  [(416, 485), (433, 555), (443, 533), (445, 559), (448, 551), (392, 534), (294, 543), (295, 547), (298, 557), (301, 565), (302, 567), (391, 0)],
  [(416, 485), (417, 329), (438, 339), (440, 489), (441, 305), (442, 327), (240, 463), (244, 465), (253, 467), (256, 469), (262, 471), (264, 473), (271, 483), (273, 487), (275, 493), (394, 340), (434, 311), (159, 315), (167, 319), (180, 333), (404, 0)],
  [(416, 485), (433, 555), (440, 489), (443, 533), (445, 559), (448, 551), (450, 477), (449, 552), (305, 543), (315, 547), (326, 557), (329, 567), (390, 0)],
  [(445, 559), (448, 551), (450, 477), (242, 469), (243, 473), (245, 479), (250, 491), (251, 493), (310, 557), (431, 0)],
  [(416, 485), (443, 533), (445, 559), (448, 551), (450, 477), (303, 543), (307, 547), (310, 557), (312, 563), (313, 565), (452, 465), (398, 486), (277, 479), (285, 491), (389, 0)],
  [(438, 339), (440, 489), (442, 327), (450, 477), (241, 463), (251, 465), (254, 467), (261, 469), (263, 471), (270, 473), (280, 483), (286, 487), (446, 340), (434, 311), (435, 307), (437, 414), (159, 315), (167, 319), (180, 333), (430, 0)],
  [(2, 153), (38, 179), (39, 181), (40, 185), (41, 187), (413, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(9, 155), (26, 159), (33, 165), (43, 169), (44, 173), (45, 175), (46, 181), (47, 185), (48, 189), (387, 0)],
  [(416, 485), (440, 489), (450, 477), (454, 493), (456, 167), (0, 153), (8, 157), (12, 177), (13, 179), (15, 185), (16, 187), (453, 545), (409, 464), (245, 479), (250, 491), (444, 569), (447, 549), (451, 562), (300, 535), (328, 553), (332, 557), (413, 0)],
  [(416, 485), (440, 489), (450, 477), (454, 493), (456, 167), (457, 155), (453, 545), (387, 168), (3, 153), (19, 157), (52, 177), (53, 179), (55, 187), (409, 464), (245, 479), (250, 491), (444, 569), (447, 549), (451, 562), (300, 535), (328, 553), (332, 557), (413, 0)],
  [(440, 489), (450, 477), (454, 493), (456, 167), (3, 153), (52, 177), (55, 187), (399, 0)],
  [(440, 489), (450, 477), (454, 493), (456, 167), (458, 468), (242, 465), (257, 483), (459, 169), (387, 154), (0, 153), (12, 177), (16, 187), (399, 0)],
  [(450, 477), (454, 493), (456, 167), (387, 154), (460, 472), (0, 153), (12, 177), (16, 187), (243, 465), (266, 483), (405, 0)],
  [(445, 559), (456, 167), (300, 535), (328, 553), (332, 557), (336, 565), (407, 0)],
  [(84, 231), (85, 235), (86, 239), (87, 247), (88, 249), (89, 251), (90, 257), (91, 261), (92, 263), (93, 265), (385, 0)],
  [(96, 231), (100, 235), (104, 239), (112, 249), (114, 251), (118, 257), (120, 263), (121, 265), (415, 0)],
  [(94, 231), (98, 235), (102, 239), (106, 249), (107, 251), (108, 257), (109, 263), (110, 265), (415, 0)],
  [(416, 485), (440, 489), (450, 477), (454, 493), (456, 167), (4, 153), (28, 159), (35, 165), (50, 169), (57, 171), (63, 175), (64, 177), (65, 179), (66, 181), (67, 185), (68, 187), (405, 482), (257, 469), (266, 473), (409, 0)],
  [(416, 485), (450, 477), (454, 493), (246, 465), (257, 469), (266, 473), (279, 487), (398, 0)],
  [(440, 489), (450, 477), (454, 493), (456, 167), (467, 483), (466, 173), (399, 152), (459, 169), (7, 189), (402, 0)],
  [(467, 483), (466, 173), (457, 155), (459, 169), (468, 186), (81, 185), (83, 189), (387, 0)],
  [(466, 173), (469, 170), (10, 155), (49, 169), (61, 185), (62, 189), (387, 0)],
  [(456, 167), (466, 173), (470, 174), (11, 155), (51, 169), (58, 171), (71, 185), (72, 187), (73, 189), (400, 0)],
  [(5, 153), (22, 157), (37, 165), (59, 171), (69, 175), (74, 181), (75, 187), (462, 0)],
  [(416, 485), (445, 559), (450, 477), (454, 493), (456, 167), (398, 486), (453, 545), (277, 479), (285, 491), (444, 569), (447, 549), (451, 562), (300, 535), (328, 553), (332, 557), (336, 565), (472, 177), (471, 158), (1, 153), (17, 157), (27, 171), (29, 175), (31, 187), (407, 0)],
  [(416, 485), (450, 477), (454, 493), (463, 229), (464, 261), (465, 247), (467, 483), (414, 252), (95, 231), (99, 235), (103, 239), (111, 249), (113, 251), (116, 257), (117, 265), (385, 0)],
  [(417, 329), (438, 339), (441, 305), (464, 261), (141, 309), (152, 313), (161, 317), (178, 331), (181, 335), (406, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(438, 339), (442, 327), (131, 307), (143, 311), (153, 315), (160, 319), (161, 341), (418, 0)],
  [(417, 329), (438, 339), (441, 305), (464, 261), (476, 317), (129, 309), (130, 313), (134, 331), (135, 335), (406, 0)],
  [(438, 339), (442, 327), (135, 307), (147, 311), (157, 315), (165, 319), (181, 341), (418, 0)],
  [(417, 329), (438, 339), (441, 305), (464, 261), (476, 317), (478, 335), (140, 309), (151, 313), (164, 331), (406, 0)],
  [(438, 339), (442, 327), (130, 307), (142, 311), (150, 315), (151, 319), (152, 341), (418, 0)],
  [(416, 485), (440, 489), (450, 477), (454, 493), (456, 167), (473, 180), (6, 153), (30, 159), (60, 171), (70, 175), (74, 177), (77, 179), (79, 187), (409, 0)],
  [(416, 485), (440, 489), (450, 477), (454, 493), (456, 167), (481, 164), (2, 153), (25, 159), (34, 171), (36, 175), (37, 177), (38, 179), (41, 187), (409, 0)],
  [(456, 167), (300, 535), (312, 545), (321, 549), (328, 553), (332, 557), (337, 569), (18, 157), (34, 171), (36, 175), (455, 0)],
  [(339, 573), (340, 577), (386, 0)],
  [(416, 485), (450, 477), (454, 493), (467, 483), (339, 571), (345, 585), (346, 587), (347, 589), (348, 593), (349, 595), (350, 603), (351, 605), (412, 0)],
  [(351, 573), (358, 577), (367, 587), (375, 591), (381, 597), (383, 607), (411, 0)],
  [(416, 485), (450, 477), (454, 493), (467, 483), (486, 605), (412, 462), (238, 469), (239, 473), (398, 0)],
  [(248, 465), (259, 469), (268, 473), (482, 0)],
  [(349, 573), (356, 577), (366, 587), (373, 591), (378, 597), (379, 607), (411, 0)],
  [(488, 487), (489, 595), (344, 571), (362, 585), (368, 587), (371, 589), (377, 593), (382, 603), (487, 0)],
  [(345, 573), (352, 577), (359, 587), (360, 591), (361, 597), (362, 607), (411, 0)],
  [(488, 487), (489, 595), (491, 585), (386, 576), (484, 571), (354, 589), (487, 0)],
  [(488, 487), (489, 595), (491, 585), (342, 571), (364, 587), (369, 589), (372, 593), (374, 603), (487, 0)],
  [(488, 487), (489, 595), (491, 585), (490, 607), (493, 591), (492, 598), (343, 571), (370, 589), (487, 0)],
  [(445, 559), (456, 167), (300, 535), (328, 553), (332, 557), (336, 565), (483, 165), (407, 152), (0, 155), (1, 159), (3, 169), (4, 173), (7, 189), (402, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(483, 165), (495, 186), (16, 155), (31, 159), (55, 169), (68, 173), (81, 185), (83, 189), (387, 0)],
  [(456, 167), (14, 155), (30, 159), (39, 165), (54, 169), (60, 171), (66, 173), (74, 177), (78, 185), (79, 187), (80, 189), (401, 0)],
  [(456, 167), (497, 181), (461, 174), (11, 155), (69, 177), (400, 0)],
  [(456, 167), (497, 181), (498, 184), (15, 155), (71, 175), (402, 0)],
  [(450, 477), (454, 493), (456, 167), (467, 483), (497, 181), (7, 153), (24, 157), (32, 159), (42, 165), (56, 169), (62, 171), (73, 175), (76, 177), (82, 185), (83, 187), (405, 464), (242, 469), (243, 473), (245, 479), (250, 491), (453, 545), (444, 569), (447, 549), (451, 562), (462, 0)],
  [(450, 477), (454, 493), (497, 181), (4, 153), (21, 157), (35, 165), (57, 171), (63, 175), (68, 187), (466, 464), (242, 469), (243, 473), (245, 479), (250, 491), (453, 545), (444, 569), (447, 549), (451, 562), (462, 0)],
  [(348, 573), (355, 577), (365, 587), (372, 591), (376, 597), (377, 607), (411, 0)],
  [(502, 593), (490, 607), (493, 591), (494, 602), (357, 577), (380, 597), (411, 0)],
  [(417, 329), (438, 339), (441, 305), (464, 261), (476, 317), (478, 335), (480, 313), (139, 309), (156, 331), (406, 0)],
  [(417, 329), (438, 339), (441, 305), (442, 327), (464, 261), (476, 317), (478, 335), (480, 313), (97, 231), (101, 235), (105, 239), (115, 251), (119, 257), (122, 265), (475, 341), (477, 307), (479, 319), (504, 315), (418, 310), (138, 309), (146, 331), (406, 0)],
  [(416, 485), (440, 489), (450, 477), (454, 493), (467, 483), (486, 605), (488, 487), (489, 595), (491, 585), (502, 593), (482, 468), (238, 463), (485, 573), (503, 586), (341, 571), (353, 577), (363, 589), (410, 0)],
  [(500, 189), (501, 173), (17, 159), (18, 165), (19, 169), (20, 171), (23, 187), (499, 0)],
  [(497, 181), (500, 189), (501, 173), (10, 155), (27, 159), (34, 165), (49, 169), (58, 175), (61, 185), (387, 0)],
  [(488, 487), (505, 263), (239, 463), (243, 465), (252, 467), (255, 469), (265, 479), (474, 0)],
  [(450, 477), (454, 493), (497, 181), (500, 189), (501, 173), (507, 157), (508, 171), (509, 473), (506, 464), (242, 469), (245, 479), (250, 491), (453, 545), (444, 569), (447, 549), (451, 562), (483, 165), (496, 174), (29, 159), (51, 169), (72, 187), (499, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 456 then (if i < 436 then hintsAtPart0[i-416]?.getD [] else hintsAtPart1[i-436]?.getD []) else (if i < 476 then hintsAtPart2[i-456]?.getD [] else (if i < 496 then hintsAtPart3[i-476]?.getD [] else hintsAtPart4[i-496]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (416+i)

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
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 416) : testSeed i = true := by
  have partition : List.range 416 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) := by decide +kernel
  have all : (List.range 416).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400]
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
theorem allRupChunk84 : (List.range' 84 11).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 95) : testRup i = true := by
  have partition : List.range 95 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 11) := by decide +kernel
  have all : (List.range 95).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 416 510 allSeeds
  · intro j lo hi
    have check := allRup (j-416) (by omega)
    have e : 416+(j-416) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29507_aux

theorem PEqualNP.Outside.L_lib_29507 :
    let N : List (List ℕ) := [[11, 12], [2, 3], [13, 14], [4, 5], [5, 15], [6, 7], [7, 8], [16, 17], [9, 10], [0, 10], [0, 18], [1, 2, 12], [1, 2], [3, 4, 14], [3, 4], [5, 6], [8, 9, 17], [8, 9], [0, 1]]
    ∀ M : List (List ℕ), M.length = 19 →
      (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29507_aux.verified M hM
