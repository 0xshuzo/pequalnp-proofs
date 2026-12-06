import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29904_aux
def base : List (List ℕ) := [[4, 11], [7, 8], [9, 10], [1, 6], [5, 12], [3, 13], [1, 14], [0, 2, 8], [0, 2], [0, 4, 10], [0, 4], [4, 5], [3, 5], [3, 6], [1, 2]]
def n : ℕ := 15
def s : ℕ := 0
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
  [121, 127],
  [123, 125],
  [123, 133],
  [123, 141],
  [123, 143],
  [123, 147],
  [123, 149],
  [125, 137],
  [127, 133],
  [127, 139],
  [127, 143],
  [127, 147],
  [127, 149],
  [133, 135],
  [133, 137],
  [133, 143],
  [135, 137],
  [135, 149],
  [137, 139],
  [137, 141]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [137, 143],
  [137, 147],
  [137, 149],
  [143, 149],
  [153, 155],
  [153, 159],
  [153, 163],
  [153, 169],
  [153, 175],
  [153, 179],
  [155, 167],
  [155, 173],
  [159, 163],
  [159, 167],
  [159, 173],
  [163, 165],
  [163, 167],
  [163, 171],
  [163, 173],
  [163, 175]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [167, 169],
  [167, 175],
  [167, 179],
  [169, 173],
  [173, 175],
  [173, 179],
  [181, 185],
  [181, 187],
  [181, 189],
  [181, 195],
  [181, 199],
  [181, 205],
  [185, 187],
  [185, 191],
  [185, 195],
  [185, 197],
  [185, 199],
  [185, 201],
  [185, 203],
  [185, 205]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [185, 207],
  [187, 189],
  [187, 191],
  [187, 195],
  [187, 197],
  [187, 199],
  [187, 201],
  [187, 203],
  [187, 207],
  [189, 191],
  [189, 195],
  [189, 197],
  [189, 199],
  [189, 201],
  [189, 203],
  [189, 205],
  [189, 207],
  [191, 205],
  [195, 197],
  [195, 201]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [195, 205],
  [197, 199],
  [197, 205],
  [199, 201],
  [199, 205],
  [201, 205],
  [203, 205],
  [205, 207],
  [249, 251],
  [249, 253],
  [249, 259],
  [249, 261],
  [249, 263],
  [249, 267],
  [249, 269],
  [251, 253],
  [251, 255],
  [251, 259],
  [251, 261],
  [251, 263]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [251, 265],
  [251, 267],
  [251, 269],
  [253, 255],
  [253, 259],
  [253, 261],
  [253, 263],
  [253, 265],
  [253, 267],
  [253, 269],
  [255, 259],
  [255, 263],
  [255, 267],
  [259, 261],
  [259, 263],
  [259, 267],
  [259, 269],
  [261, 263],
  [261, 267],
  [261, 269]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [263, 265],
  [263, 267],
  [263, 269],
  [265, 267],
  [265, 269],
  [267, 269],
  [303, 311],
  [303, 313],
  [303, 323],
  [303, 327],
  [303, 329],
  [311, 315],
  [311, 317],
  [311, 319],
  [311, 325],
  [313, 315],
  [313, 317],
  [313, 319],
  [313, 325],
  [315, 323]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [315, 327],
  [315, 329],
  [317, 323],
  [317, 327],
  [317, 329],
  [319, 323],
  [319, 327],
  [319, 329],
  [323, 325],
  [325, 327],
  [325, 329],
  [331, 337],
  [331, 343],
  [331, 355],
  [331, 357],
  [333, 345],
  [333, 349],
  [335, 337],
  [335, 343],
  [335, 345]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [335, 349],
  [335, 355],
  [335, 357],
  [335, 359],
  [337, 343],
  [337, 345],
  [337, 349],
  [337, 351],
  [337, 355],
  [337, 359],
  [343, 345],
  [343, 349],
  [343, 351],
  [343, 355],
  [343, 357],
  [343, 359],
  [345, 347],
  [345, 349],
  [345, 355],
  [345, 357]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [345, 359],
  [349, 351],
  [349, 355],
  [349, 357],
  [349, 359],
  [351, 355],
  [351, 357],
  [351, 359],
  [355, 357],
  [355, 359],
  [357, 359],
  [363, 365],
  [363, 373],
  [363, 381],
  [363, 383],
  [363, 387],
  [363, 389],
  [365, 377],
  [373, 377],
  [377, 381]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [377, 383],
  [377, 387],
  [377, 389],
  [393, 395],
  [393, 399],
  [393, 405],
  [393, 409],
  [393, 415],
  [393, 419],
  [395, 405],
  [395, 407],
  [395, 413],
  [395, 419],
  [399, 405],
  [399, 407],
  [399, 413],
  [399, 419],
  [405, 409],
  [405, 415],
  [405, 419]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [407, 409],
  [407, 415],
  [407, 419],
  [409, 411],
  [409, 419],
  [413, 415],
  [415, 419],
  [421, 427],
  [421, 429],
  [421, 435],
  [421, 445],
  [427, 429],
  [427, 431],
  [427, 435],
  [427, 437],
  [427, 439],
  [427, 441],
  [427, 443],
  [427, 445],
  [427, 447]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [429, 435],
  [429, 437],
  [429, 439],
  [429, 441],
  [429, 443],
  [429, 445],
  [435, 437],
  [435, 439],
  [435, 445],
  [437, 439],
  [437, 441],
  [437, 445],
  [439, 441],
  [439, 445],
  [441, 445],
  [443, 445],
  [154, 158, 162, 168, 174, 178],
  [184, 186, 188, 194, 198, 204],
  [250, 252, 258, 260, 262, 266, 268],
  [332, 334, 336, 342, 346, 348, 354, 356, 358]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [392, 394, 398, 406, 408, 414, 418],
  [426, 428, 436, 438, 444],
  [394, 398, 408, 414, 418],
  [334, 336, 342, 348, 354, 356, 358],
  [126, 132, 146, 148, 420, 428, 434, 436, 438, 440, 442],
  [248, 250, 254, 258, 260, 262, 266, 268, 392, 406, 414],
  [152, 158, 164, 166, 170, 174, 250, 252, 258, 262, 268],
  [122, 126, 136, 248, 252, 254, 258, 260, 262, 266, 268],
  [248, 252, 254, 258, 260, 262, 264, 266, 268, 362, 376],
  [180, 190, 196, 200, 202, 206, 394, 398, 404, 408, 414],
  [122, 124, 126, 132, 134, 138, 140, 146, 148, 316, 322],
  [310, 312, 322, 326, 328, 426, 434, 436, 438, 440, 444],
  [426, 428, 434, 438, 444],
  [250, 252, 254, 260, 262, 266, 268],
  [186, 194, 196, 204, 248, 250, 252, 258, 260, 262, 266],
  [126, 132, 146, 180, 184, 188, 194, 196, 198, 200, 202],
  [184, 186, 188, 196, 198, 200, 204],
  [248, 250, 258, 260, 262, 264, 266, 392, 404, 406, 418],
  [184, 186, 188, 196, 200, 204],
  [248, 250, 252, 254, 258, 260, 266, 268, 330, 334, 342, 344, 348, 350, 356, 358]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [122, 126, 134, 136, 142, 248, 252, 258, 260, 266, 268],
  [392, 394, 398, 404, 406, 410, 414, 418],
  [120, 132, 138, 142, 146, 148, 426, 428, 434, 436, 440],
  [418, 420, 428, 430, 434, 436, 438, 440, 442, 444, 446],
  [426, 428, 434, 440, 444],
  [152, 162, 166, 248, 250, 254, 258, 260, 262, 264, 268],
  [336, 342, 348, 354, 356, 358, 420, 434, 436, 440, 442],
  [180, 196, 202, 334, 336, 342, 344, 348, 350, 354, 356],
  [152, 166, 172, 248, 250, 252, 254, 258, 260, 264, 268, 330, 334, 342, 344, 348, 350, 354, 358],
  [332, 334, 336, 342, 344, 350, 354, 356, 358],
  [248, 250, 254, 258, 260, 264, 266, 268, 330, 334, 344, 348, 350, 354, 356, 358, 392, 406, 412],
  [124, 126, 132, 140, 142, 146, 148, 302, 314, 316, 318],
  [250, 252, 258, 262, 266, 268],
  [302, 314, 316, 318, 324, 364, 372, 380, 382, 386, 388],
  [249],
  [122, 126, 316, 322, 252, 258, 260, 262, 266, 268],
  [181],
  [199],
  [186, 184, 188, 204],
  [419, 200, 202, 206, 190, 196]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [441],
  [132, 148, 146, 426, 428, 436, 438],
  [153],
  [162, 168, 154, 158, 178, 250, 254, 258, 260, 262, 264, 268],
  [163, 250, 268, 252, 258, 262],
  [267],
  [407],
  [414, 418, 262, 258, 268, 250],
  [418, 250, 262, 258, 268],
  [250, 258, 262, 268],
  [436, 438, 146, 148, 132, 428, 126],
  [438, 428, 146, 148, 132, 126],
  [428, 146, 148, 132, 126],
  [188, 184, 146, 132, 126, 196, 200, 204],
  [189, 419],
  [185, 419],
  [132, 146, 184, 126, 188, 196, 200],
  [133, 258, 262, 268],
  [322, 426, 434, 436, 438, 444, 126, 258, 262, 122, 268],
  [122, 146, 126, 258, 262, 268]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [323, 140, 126, 142, 146, 148, 132, 124],
  [319, 426, 444, 434, 436, 438],
  [327, 140, 126, 142, 146, 148, 132, 124],
  [315, 426, 444, 438, 434, 436],
  [303, 426, 444, 438, 434, 436],
  [146, 126, 258, 262, 268],
  [126, 258, 262, 268],
  [444, 434, 322, 326, 328, 312, 426, 438, 310],
  [434, 438, 146, 148, 120, 138, 132, 426, 322, 326, 328, 312, 142, 310],
  [438, 426, 132, 148, 146, 120, 138, 322, 326, 328, 312, 142, 310],
  [187, 419],
  [419],
  [427],
  [258, 268, 136, 142, 122, 134, 126],
  [268, 136, 142, 122, 134, 126],
  [189, 258, 262, 250, 260, 252],
  [204, 186, 262, 196, 258, 252, 260, 250],
  [205, 132, 126, 146],
  [196, 132, 126, 146, 262, 258, 252, 260, 250],
  [132, 146, 438, 436, 428]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [197],
  [428, 438, 132, 146, 148],
  [325, 438, 146, 120, 138, 148, 132, 142],
  [317, 438, 146, 120, 138, 148, 132, 142],
  [377, 324, 302, 316, 314, 318],
  [438, 252, 258, 260, 262, 268, 254, 264],
  [253],
  [268, 262, 258],
  [439],
  [262, 258, 404, 392],
  [259],
  [405],
  [393],
  [394, 398, 414],
  [163, 348, 350, 344, 342, 334, 330, 354, 358],
  [173],
  [342, 330, 348, 344, 334, 350, 354, 358],
  [413],
  [345],
  [337]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [342, 348, 334, 354, 358],
  [348, 358, 354, 334],
  [358, 334, 354],
  [203],
  [359],
  [421],
  [445, 354],
  [434, 354],
  [354],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])))) else (if i < 280 then (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []))) else (if i < 320 then (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD []) else (if i < 340 then rowsAtPart16[i-320]?.getD [] else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 4, 0, 3),
  (1, 4, 1, 2),
  (1, 4, 1, 6),
  (1, 4, 1, 10),
  (1, 4, 1, 11),
  (1, 4, 1, 13),
  (1, 4, 1, 14),
  (1, 4, 2, 8),
  (1, 4, 3, 6),
  (1, 4, 3, 9),
  (1, 4, 3, 11),
  (1, 4, 3, 13),
  (1, 4, 3, 14),
  (1, 4, 6, 7),
  (1, 4, 6, 8),
  (1, 4, 6, 11),
  (1, 4, 7, 8),
  (1, 4, 7, 14),
  (1, 4, 8, 9),
  (1, 4, 8, 10)
]

def keysAtPart1 : Array (Key) := #[
  (1, 4, 8, 11),
  (1, 4, 8, 13),
  (1, 4, 8, 14),
  (1, 4, 11, 14),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 6),
  (1, 5, 1, 9),
  (1, 5, 1, 12),
  (1, 5, 1, 14),
  (1, 5, 2, 8),
  (1, 5, 2, 11),
  (1, 5, 4, 6),
  (1, 5, 4, 8),
  (1, 5, 4, 11),
  (1, 5, 6, 7),
  (1, 5, 6, 8),
  (1, 5, 6, 10),
  (1, 5, 6, 11),
  (1, 5, 6, 12)
]

def keysAtPart2 : Array (Key) := #[
  (1, 5, 8, 9),
  (1, 5, 8, 12),
  (1, 5, 8, 14),
  (1, 5, 9, 11),
  (1, 5, 11, 12),
  (1, 5, 11, 14),
  (1, 6, 0, 2),
  (1, 6, 0, 3),
  (1, 6, 0, 4),
  (1, 6, 0, 7),
  (1, 6, 0, 9),
  (1, 6, 0, 12),
  (1, 6, 2, 3),
  (1, 6, 2, 5),
  (1, 6, 2, 7),
  (1, 6, 2, 8),
  (1, 6, 2, 9),
  (1, 6, 2, 10),
  (1, 6, 2, 11),
  (1, 6, 2, 12)
]

def keysAtPart3 : Array (Key) := #[
  (1, 6, 2, 13),
  (1, 6, 3, 4),
  (1, 6, 3, 5),
  (1, 6, 3, 7),
  (1, 6, 3, 8),
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 3, 11),
  (1, 6, 3, 13),
  (1, 6, 4, 5),
  (1, 6, 4, 7),
  (1, 6, 4, 8),
  (1, 6, 4, 9),
  (1, 6, 4, 10),
  (1, 6, 4, 11),
  (1, 6, 4, 12),
  (1, 6, 4, 13),
  (1, 6, 5, 12),
  (1, 6, 7, 8),
  (1, 6, 7, 10)
]

def keysAtPart4 : Array (Key) := #[
  (1, 6, 7, 12),
  (1, 6, 8, 9),
  (1, 6, 8, 12),
  (1, 6, 9, 10),
  (1, 6, 9, 12),
  (1, 6, 10, 12),
  (1, 6, 11, 12),
  (1, 6, 12, 13),
  (1, 8, 4, 5),
  (1, 8, 4, 6),
  (1, 8, 4, 9),
  (1, 8, 4, 10),
  (1, 8, 4, 11),
  (1, 8, 4, 13),
  (1, 8, 4, 14),
  (1, 8, 5, 6),
  (1, 8, 5, 7),
  (1, 8, 5, 9),
  (1, 8, 5, 10),
  (1, 8, 5, 11)
]

def keysAtPart5 : Array (Key) := #[
  (1, 8, 5, 12),
  (1, 8, 5, 13),
  (1, 8, 5, 14),
  (1, 8, 6, 7),
  (1, 8, 6, 9),
  (1, 8, 6, 10),
  (1, 8, 6, 11),
  (1, 8, 6, 12),
  (1, 8, 6, 13),
  (1, 8, 6, 14),
  (1, 8, 7, 9),
  (1, 8, 7, 11),
  (1, 8, 7, 13),
  (1, 8, 9, 10),
  (1, 8, 9, 11),
  (1, 8, 9, 13),
  (1, 8, 9, 14),
  (1, 8, 10, 11),
  (1, 8, 10, 13),
  (1, 8, 10, 14)
]

def keysAtPart6 : Array (Key) := #[
  (1, 8, 11, 12),
  (1, 8, 11, 13),
  (1, 8, 11, 14),
  (1, 8, 12, 13),
  (1, 8, 12, 14),
  (1, 8, 13, 14),
  (1, 10, 1, 5),
  (1, 10, 1, 6),
  (1, 10, 1, 11),
  (1, 10, 1, 13),
  (1, 10, 1, 14),
  (1, 10, 5, 7),
  (1, 10, 5, 8),
  (1, 10, 5, 9),
  (1, 10, 5, 12),
  (1, 10, 6, 7),
  (1, 10, 6, 8),
  (1, 10, 6, 9),
  (1, 10, 6, 12),
  (1, 10, 7, 11)
]

def keysAtPart7 : Array (Key) := #[
  (1, 10, 7, 13),
  (1, 10, 7, 14),
  (1, 10, 8, 11),
  (1, 10, 8, 13),
  (1, 10, 8, 14),
  (1, 10, 9, 11),
  (1, 10, 9, 13),
  (1, 10, 9, 14),
  (1, 10, 11, 12),
  (1, 10, 12, 13),
  (1, 10, 12, 14),
  (1, 11, 0, 3),
  (1, 11, 0, 6),
  (1, 11, 0, 12),
  (1, 11, 0, 13),
  (1, 11, 1, 7),
  (1, 11, 1, 9),
  (1, 11, 2, 3),
  (1, 11, 2, 6),
  (1, 11, 2, 7)
]

def keysAtPart8 : Array (Key) := #[
  (1, 11, 2, 9),
  (1, 11, 2, 12),
  (1, 11, 2, 13),
  (1, 11, 2, 14),
  (1, 11, 3, 6),
  (1, 11, 3, 7),
  (1, 11, 3, 9),
  (1, 11, 3, 10),
  (1, 11, 3, 12),
  (1, 11, 3, 14),
  (1, 11, 6, 7),
  (1, 11, 6, 9),
  (1, 11, 6, 10),
  (1, 11, 6, 12),
  (1, 11, 6, 13),
  (1, 11, 6, 14),
  (1, 11, 7, 8),
  (1, 11, 7, 9),
  (1, 11, 7, 12),
  (1, 11, 7, 13)
]

def keysAtPart9 : Array (Key) := #[
  (1, 11, 7, 14),
  (1, 11, 9, 10),
  (1, 11, 9, 12),
  (1, 11, 9, 13),
  (1, 11, 9, 14),
  (1, 11, 10, 12),
  (1, 11, 10, 13),
  (1, 11, 10, 14),
  (1, 11, 12, 13),
  (1, 11, 12, 14),
  (1, 11, 13, 14),
  (1, 12, 1, 2),
  (1, 12, 1, 6),
  (1, 12, 1, 10),
  (1, 12, 1, 11),
  (1, 12, 1, 13),
  (1, 12, 1, 14),
  (1, 12, 2, 8),
  (1, 12, 6, 8),
  (1, 12, 8, 10)
]

def keysAtPart10 : Array (Key) := #[
  (1, 12, 8, 11),
  (1, 12, 8, 13),
  (1, 12, 8, 14),
  (1, 13, 1, 2),
  (1, 13, 1, 4),
  (1, 13, 1, 7),
  (1, 13, 1, 9),
  (1, 13, 1, 12),
  (1, 13, 1, 14),
  (1, 13, 2, 7),
  (1, 13, 2, 8),
  (1, 13, 2, 11),
  (1, 13, 2, 14),
  (1, 13, 4, 7),
  (1, 13, 4, 8),
  (1, 13, 4, 11),
  (1, 13, 4, 14),
  (1, 13, 7, 9),
  (1, 13, 7, 12),
  (1, 13, 7, 14)
]

def keysAtPart11 : Array (Key) := #[
  (1, 13, 8, 9),
  (1, 13, 8, 12),
  (1, 13, 8, 14),
  (1, 13, 9, 10),
  (1, 13, 9, 14),
  (1, 13, 11, 12),
  (1, 13, 12, 14),
  (1, 14, 0, 3),
  (1, 14, 0, 4),
  (1, 14, 0, 7),
  (1, 14, 0, 12),
  (1, 14, 3, 4),
  (1, 14, 3, 5),
  (1, 14, 3, 7),
  (1, 14, 3, 8),
  (1, 14, 3, 9),
  (1, 14, 3, 10),
  (1, 14, 3, 11),
  (1, 14, 3, 12),
  (1, 14, 3, 13)
]

def keysAtPart12 : Array (Key) := #[
  (1, 14, 4, 7),
  (1, 14, 4, 8),
  (1, 14, 4, 9),
  (1, 14, 4, 10),
  (1, 14, 4, 11),
  (1, 14, 4, 12),
  (1, 14, 7, 8),
  (1, 14, 7, 9),
  (1, 14, 7, 12),
  (1, 14, 8, 9),
  (1, 14, 8, 10),
  (1, 14, 8, 12),
  (1, 14, 9, 10),
  (1, 14, 9, 12),
  (1, 14, 10, 12),
  (1, 14, 11, 12),
  (2, 3491, 0, 0),
  (2, 11617, 0, 0),
  (2, 28261, 0, 0),
  (2, 3201, 0, 0)
]

def keysAtPart13 : Array (Key) := #[
  (2, 11425, 0, 0),
  (2, 27873, 0, 0),
  (2, 11683, 0, 0),
  (2, 3459, 0, 0),
  (2, 3991, 0, 0),
  (2, 28341, 0, 0),
  (2, 19045, 0, 0),
  (2, 28373, 0, 0),
  (2, 32469, 0, 0),
  (2, 27939, 0, 0),
  (2, 2321, 0, 0),
  (2, 26737, 0, 0),
  (2, 28001, 0, 0),
  (2, 27877, 0, 0),
  (2, 11893, 0, 0),
  (2, 20375, 0, 0),
  (2, 10465, 0, 0),
  (2, 15925, 0, 0),
  (2, 10977, 0, 0),
  (2, 26357, 0, 0)
]

def keysAtPart14 : Array (Key) := #[
  (2, 26197, 0, 0),
  (2, 10785, 0, 0),
  (2, 31329, 0, 0),
  (2, 16311, 0, 0),
  (2, 27489, 0, 0),
  (2, 24245, 0, 0),
  (2, 3463, 0, 0),
  (2, 18691, 0, 0),
  (2, 22261, 0, 0),
  (2, 2817, 0, 0),
  (2, 30389, 0, 0),
  (2, 915, 0, 0),
  (2, 27237, 0, 0),
  (2, 5011, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 140 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 100 then (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)) else (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)))) else (if i < 220 then (if i < 180 then (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0)) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))) else (if i < 260 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0)) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(88, 251), (89, 253), (90, 259), (91, 261), (92, 263), (93, 267), (94, 269), (258, 0)],
  [(294, 249), (258, 250), (96, 255), (267, 136), (7, 125), (14, 133), (16, 135), (18, 139), (19, 141), (21, 147), (22, 149), (270, 0)],
  [(46, 185), (47, 187), (48, 189), (49, 195), (50, 199), (51, 205), (257, 0)],
  [(56, 185), (65, 187), (72, 189), (81, 197), (83, 201), (84, 205), (278, 0)],
  [(297, 199), (257, 194), (78, 197), (79, 201), (276, 0)],
  [(296, 181), (212, 395), (216, 399), (219, 405), (224, 409), (226, 415), (269, 0)],
  [(236, 427), (243, 429), (250, 437), (252, 439), (254, 445), (261, 0)],
  [(300, 441), (261, 444), (230, 421), (248, 435), (255, 443), (264, 126), (0, 121), (9, 139), (10, 143), (282, 0)],
  [(24, 155), (25, 159), (26, 163), (27, 169), (28, 175), (29, 179), (256, 0)],
  [(294, 249), (302, 153), (256, 174), (285, 166), (41, 0)],
  [(302, 153), (32, 159), (35, 165), (36, 167), (37, 171), (39, 175), (266, 0)],
  [(294, 249), (302, 153), (101, 251), (108, 253), (112, 255), (115, 259), (118, 261), (121, 263), (123, 265), (125, 269), (304, 163), (285, 166), (30, 155), (33, 159), (40, 169), (42, 179), (303, 0)],
  [(210, 395), (214, 399), (220, 409), (221, 415), (222, 419), (262, 0)],
  [(294, 249), (305, 267), (306, 407), (292, 252), (103, 255), (105, 261), (265, 392), (203, 395), (204, 399), (206, 409), (262, 0)],
  [(294, 249), (305, 267), (306, 407), (307, 414), (292, 252), (207, 393), (218, 405), (105, 261), (107, 265), (277, 0)],
  [(294, 249), (305, 267), (306, 407), (308, 418), (292, 252), (208, 393), (226, 415), (103, 255), (105, 261), (265, 0)],
  [(300, 441), (301, 426), (227, 421), (233, 435), (237, 443), (264, 0)],
  [(310, 436), (234, 427), (246, 435), (251, 445), (272, 0)],
  [(300, 441), (311, 438), (235, 427), (247, 435), (253, 445), (284, 0)],
  [(296, 181), (297, 199), (278, 186), (63, 195), (67, 203), (275, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(69, 191), (71, 197), (73, 201), (74, 203), (76, 207), (299, 0)],
  [(53, 191), (55, 197), (57, 201), (58, 203), (60, 207), (299, 0)],
  [(296, 181), (297, 199), (313, 204), (80, 195), (86, 203), (275, 0)],
  [(294, 249), (305, 267), (2, 123), (8, 127), (13, 135), (14, 137), (15, 143), (309, 250), (95, 253), (98, 261), (280, 0)],
  [(300, 441), (305, 267), (309, 250), (95, 253), (98, 261), (295, 316), (132, 311), (136, 313), (143, 327), (144, 329), (271, 0)],
  [(294, 249), (305, 267), (309, 250), (317, 133), (95, 253), (96, 255), (98, 261), (267, 136), (7, 125), (19, 141), (20, 143), (22, 149), (312, 428), (231, 427), (240, 435), (241, 437), (242, 439), (245, 445), (318, 322), (128, 303), (139, 315), (142, 317), (145, 319), (291, 0)],
  [(128, 303), (139, 315), (142, 317), (145, 319), (291, 0)],
  [(300, 441), (133, 311), (137, 313), (145, 323), (146, 327), (147, 329), (271, 0)],
  [(129, 303), (140, 315), (143, 317), (146, 319), (291, 0)],
  [(300, 441), (131, 311), (135, 313), (139, 323), (140, 327), (141, 329), (271, 0)],
  [(300, 441), (126, 311), (127, 313), (128, 323), (129, 327), (130, 329), (271, 0)],
  [(300, 441), (317, 133), (319, 122), (1, 125), (3, 141), (4, 143), (6, 149), (312, 428), (320, 323), (322, 327), (231, 427), (240, 435), (241, 437), (242, 439), (245, 445), (321, 319), (323, 315), (324, 303), (291, 316), (132, 311), (136, 313), (144, 329), (271, 0)],
  [(294, 249), (305, 267), (309, 250), (325, 146), (95, 253), (96, 255), (98, 261), (5, 123), (21, 137), (267, 0)],
  [(300, 441), (272, 428), (271, 436), (241, 0)],
  [(300, 441), (327, 444), (245, 429), (251, 437), (282, 0)],
  [(328, 434), (240, 429), (246, 437), (301, 0)],
  [(62, 191), (64, 197), (66, 201), (67, 203), (68, 207), (299, 0)],
  [(296, 181), (212, 395), (216, 399), (219, 405), (224, 409), (226, 415), (314, 189), (315, 185), (330, 187), (298, 204), (77, 191), (82, 197), (85, 201), (86, 203), (87, 207), (269, 0)],
  [(300, 441), (331, 419), (227, 421), (231, 429), (232, 431), (233, 435), (234, 437), (235, 439), (237, 443), (238, 445), (239, 447), (283, 0)],
  [(294, 249), (305, 267), (326, 262), (106, 253), (117, 261), (280, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(305, 267), (333, 258), (97, 251), (104, 253), (110, 255), (113, 261), (114, 263), (273, 0)],
  [(294, 249), (305, 267), (61, 187), (70, 195), (71, 197), (75, 205), (274, 0)],
  [(294, 249), (305, 267), (335, 189), (274, 194), (298, 184), (54, 0)],
  [(59, 185), (75, 189), (82, 197), (85, 201), (316, 0)],
  [(337, 205), (335, 189), (336, 186), (52, 185), (66, 201), (313, 0)],
  [(332, 427), (301, 148), (6, 123), (12, 127), (17, 135), (22, 137), (23, 143), (337, 205), (334, 268), (102, 251), (109, 253), (116, 259), (119, 261), (122, 263), (335, 189), (338, 196), (55, 185), (64, 187), (298, 0)],
  [(55, 185), (64, 187), (71, 189), (82, 205), (298, 0)],
  [(332, 427), (339, 436), (246, 435), (251, 445), (272, 0)],
  [(332, 427), (134, 311), (138, 313), (148, 323), (149, 327), (150, 329), (329, 0)],
  [(332, 427), (132, 311), (136, 313), (142, 323), (143, 327), (144, 329), (329, 0)],
  [(197, 365), (198, 373), (199, 381), (200, 383), (201, 387), (202, 389), (293, 0)],
  [(294, 249), (305, 267), (332, 427), (317, 133), (326, 126), (0, 121), (9, 139), (10, 143), (11, 147), (12, 149), (341, 428), (342, 325), (343, 317), (240, 435), (241, 437), (245, 445), (321, 319), (323, 315), (324, 303), (344, 377), (268, 362), (191, 365), (192, 373), (193, 381), (194, 383), (195, 387), (196, 389), (293, 0)],
  [(331, 419), (95, 251), (104, 259), (106, 263), (109, 269), (308, 0)],
  [(300, 441), (332, 427), (346, 253), (309, 250), (317, 133), (326, 126), (96, 255), (98, 261), (100, 265), (0, 121), (9, 139), (10, 143), (11, 147), (12, 149), (345, 438), (242, 429), (247, 435), (249, 437), (282, 0)],
  [(300, 441), (332, 427), (242, 429), (247, 435), (253, 445), (284, 0)],
  [(294, 249), (305, 267), (306, 407), (331, 419), (347, 268), (102, 251), (119, 261), (124, 265), (277, 0)],
  [(305, 267), (346, 253), (97, 251), (110, 255), (113, 261), (114, 263), (116, 269), (273, 0)],
  [(306, 407), (331, 419), (205, 393), (209, 395), (213, 399), (217, 409), (218, 415), (260, 0)],
  [(331, 419), (203, 395), (204, 399), (206, 409), (207, 415), (262, 0)],
  [(306, 407), (331, 419), (351, 405), (352, 393), (262, 408), (281, 410), (223, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(294, 249), (302, 153), (346, 253), (350, 259), (351, 405), (352, 393), (36, 167), (38, 173), (349, 262), (99, 251), (111, 255), (117, 261), (120, 265), (122, 269), (288, 0)],
  [(31, 155), (34, 159), (38, 163), (43, 169), (44, 175), (45, 179), (256, 0)],
  [(294, 249), (302, 153), (346, 253), (350, 259), (351, 405), (352, 393), (355, 173), (354, 163), (349, 262), (99, 251), (111, 255), (117, 261), (120, 265), (122, 269), (288, 166), (30, 155), (33, 159), (40, 169), (41, 175), (42, 179), (256, 0)],
  [(211, 395), (215, 399), (225, 415), (353, 0)],
  [(155, 333), (159, 335), (165, 337), (170, 343), (176, 347), (177, 349), (178, 355), (179, 357), (180, 359), (259, 0)],
  [(358, 345), (151, 331), (157, 335), (164, 343), (166, 349), (167, 351), (168, 355), (169, 359), (356, 0)],
  [(358, 345), (359, 337), (263, 356), (154, 331), (186, 351), (356, 0)],
  [(294, 249), (305, 267), (306, 407), (350, 259), (351, 405), (352, 393), (357, 413), (358, 345), (360, 342), (349, 262), (152, 331), (172, 351), (174, 357), (99, 251), (111, 255), (117, 261), (120, 265), (122, 269), (290, 0)],
  [(358, 345), (359, 337), (361, 348), (156, 333), (171, 343), (181, 351), (183, 357), (289, 0)],
  [(58, 185), (67, 187), (74, 189), (86, 205), (298, 0)],
  [(296, 181), (340, 197), (358, 345), (359, 337), (363, 203), (163, 335), (175, 343), (184, 349), (187, 351), (189, 355), (190, 357), (287, 0)],
  [(332, 427), (348, 439), (228, 429), (229, 435), (230, 445), (272, 0)],
  [(300, 441), (359, 337), (364, 359), (365, 421), (248, 435), (251, 437), (255, 443), (362, 334), (158, 343), (160, 349), (162, 357), (286, 0)],
  [(300, 441), (332, 427), (348, 439), (359, 337), (364, 359), (365, 421), (366, 445), (362, 334), (272, 428), (158, 343), (160, 349), (162, 357), (241, 437), (244, 443), (286, 0)],
  [(332, 427), (348, 439), (366, 445), (367, 434), (240, 429), (246, 437), (261, 0)],
  [(294, 249), (305, 267), (346, 253), (350, 259), (351, 405), (352, 393), (358, 345), (364, 359), (368, 354), (349, 262), (153, 331), (161, 335), (173, 343), (182, 349), (185, 351), (188, 357), (99, 251), (111, 255), (117, 261), (122, 269), (279, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 334 then (if i < 314 then hintsAtPart0[i-294]?.getD [] else hintsAtPart1[i-314]?.getD []) else (if i < 354 then hintsAtPart2[i-334]?.getD [] else hintsAtPart3[i-354]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (294+i)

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
theorem allSeedsChunk288 : (List.range' 288 6).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 294) : testSeed i = true := by
  have partition : List.range 294 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 6) := by decide +kernel
  have all : (List.range 294).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288]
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
theorem allRupChunk72 : (List.range' 72 4).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 76) : testRup i = true := by
  have partition : List.range 76 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 4) := by decide +kernel
  have all : (List.range 76).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 294 369 allSeeds
  · intro j lo hi
    have check := allRup (j-294) (by omega)
    have e : 294+(j-294) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29904_aux

theorem PEqualNP.Outside.L_lib_29904 :
    let N : List (List ℕ) := [[4, 11], [7, 8], [9, 10], [1, 6], [5, 12], [3, 13], [1, 14], [0, 2, 8], [0, 2], [0, 4, 10], [0, 4], [4, 5], [3, 5], [3, 6], [1, 2]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29904_aux.verified M hM
