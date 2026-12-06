import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30676_aux
def base : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [4, 17], [5, 18], [6, 19], [7, 20], [8, 9], [9, 10], [10, 21], [0, 22], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [0, 10], [0, 1]]
def n : ℕ := 23
def s : ℕ := 14
def t : ℕ := 16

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
  [231, 233],
  [231, 235],
  [231, 237],
  [231, 239],
  [231, 247],
  [231, 251],
  [231, 255],
  [231, 257],
  [231, 259],
  [231, 261],
  [231, 263],
  [231, 265],
  [231, 271],
  [231, 275],
  [233, 235],
  [233, 239],
  [233, 245],
  [233, 249],
  [233, 267],
  [235, 245]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [235, 247],
  [235, 249],
  [235, 251],
  [235, 255],
  [235, 259],
  [235, 263],
  [235, 265],
  [235, 271],
  [235, 273],
  [235, 275],
  [237, 239],
  [237, 245],
  [237, 249],
  [237, 263],
  [237, 267],
  [237, 273],
  [239, 245],
  [239, 247],
  [239, 249],
  [239, 251]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [239, 255],
  [239, 257],
  [239, 259],
  [239, 261],
  [239, 263],
  [239, 265],
  [239, 271],
  [239, 273],
  [239, 275],
  [245, 247],
  [245, 251],
  [245, 255],
  [245, 257],
  [245, 259],
  [245, 261],
  [245, 263],
  [245, 265],
  [245, 271],
  [245, 275],
  [247, 249]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [247, 253],
  [247, 255],
  [247, 267],
  [247, 273],
  [249, 251],
  [249, 255],
  [249, 257],
  [249, 259],
  [249, 261],
  [249, 263],
  [249, 265],
  [249, 271],
  [249, 275],
  [251, 255],
  [251, 261],
  [251, 267],
  [251, 273],
  [253, 255],
  [253, 259],
  [253, 273]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [255, 259],
  [255, 261],
  [255, 263],
  [255, 265],
  [255, 267],
  [255, 271],
  [255, 273],
  [255, 275],
  [257, 267],
  [259, 263],
  [259, 265],
  [259, 267],
  [259, 271],
  [259, 273],
  [259, 275],
  [261, 263],
  [261, 265],
  [261, 267],
  [261, 271],
  [261, 273]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [261, 275],
  [263, 267],
  [263, 273],
  [265, 267],
  [265, 273],
  [267, 271],
  [267, 273],
  [267, 275],
  [271, 273],
  [273, 275],
  [323, 325],
  [323, 327],
  [323, 329],
  [323, 331],
  [323, 333],
  [323, 335],
  [323, 343],
  [323, 345],
  [323, 349],
  [323, 351]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [323, 353],
  [323, 355],
  [323, 357],
  [323, 359],
  [323, 361],
  [323, 363],
  [323, 365],
  [323, 367],
  [325, 327],
  [325, 331],
  [325, 335],
  [325, 343],
  [325, 347],
  [325, 351],
  [325, 353],
  [325, 359],
  [325, 363],
  [325, 365],
  [327, 329],
  [327, 333]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [327, 343],
  [327, 345],
  [327, 349],
  [327, 351],
  [327, 355],
  [327, 357],
  [327, 361],
  [327, 365],
  [327, 367],
  [329, 331],
  [329, 335],
  [329, 343],
  [329, 347],
  [329, 351],
  [329, 353],
  [329, 359],
  [329, 363],
  [329, 365],
  [331, 333],
  [331, 343]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [331, 345],
  [331, 349],
  [331, 355],
  [331, 357],
  [331, 361],
  [331, 365],
  [331, 367],
  [333, 335],
  [333, 343],
  [333, 347],
  [333, 351],
  [333, 353],
  [333, 359],
  [333, 363],
  [333, 365],
  [335, 343],
  [335, 345],
  [335, 349],
  [335, 355],
  [335, 357]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [335, 361],
  [335, 365],
  [335, 367],
  [343, 345],
  [343, 347],
  [343, 349],
  [343, 351],
  [343, 353],
  [343, 355],
  [343, 357],
  [343, 359],
  [343, 361],
  [343, 363],
  [343, 367],
  [345, 347],
  [345, 351],
  [345, 353],
  [345, 359],
  [345, 363],
  [345, 365]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [347, 349],
  [347, 355],
  [347, 357],
  [347, 361],
  [347, 365],
  [347, 367],
  [349, 351],
  [349, 353],
  [349, 359],
  [349, 363],
  [349, 365],
  [351, 355],
  [351, 357],
  [351, 361],
  [351, 365],
  [351, 367],
  [353, 355],
  [353, 357],
  [353, 361],
  [353, 365]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [353, 367],
  [355, 359],
  [355, 363],
  [355, 365],
  [357, 359],
  [357, 363],
  [357, 365],
  [359, 361],
  [359, 365],
  [359, 367],
  [361, 363],
  [361, 365],
  [363, 365],
  [363, 367],
  [365, 367],
  [415, 417],
  [415, 419],
  [415, 421],
  [415, 425],
  [415, 429]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [415, 439],
  [415, 441],
  [415, 447],
  [415, 449],
  [415, 453],
  [415, 459],
  [417, 419],
  [417, 423],
  [417, 427],
  [417, 431],
  [417, 437],
  [417, 443],
  [417, 445],
  [417, 451],
  [417, 455],
  [419, 421],
  [419, 425],
  [419, 429],
  [419, 439],
  [419, 441]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [419, 447],
  [419, 449],
  [419, 453],
  [419, 459],
  [421, 423],
  [421, 427],
  [421, 431],
  [421, 437],
  [421, 443],
  [421, 445],
  [421, 451],
  [421, 455],
  [423, 425],
  [423, 429],
  [423, 439],
  [423, 441],
  [423, 447],
  [423, 449],
  [423, 453],
  [423, 459]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [425, 427],
  [425, 431],
  [425, 437],
  [425, 443],
  [425, 445],
  [425, 451],
  [425, 455],
  [427, 429],
  [427, 439],
  [427, 441],
  [427, 447],
  [427, 449],
  [427, 453],
  [427, 459],
  [429, 431],
  [429, 437],
  [429, 443],
  [429, 445],
  [429, 451],
  [429, 455]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [431, 439],
  [431, 441],
  [431, 447],
  [431, 449],
  [431, 453],
  [431, 459],
  [437, 439],
  [437, 441],
  [437, 443],
  [437, 445],
  [437, 447],
  [437, 449],
  [437, 453],
  [437, 459],
  [439, 443],
  [439, 445],
  [439, 451],
  [439, 455],
  [441, 443],
  [441, 445]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [441, 451],
  [441, 455],
  [443, 447],
  [443, 449],
  [443, 453],
  [443, 459],
  [445, 447],
  [445, 449],
  [445, 453],
  [445, 459],
  [447, 451],
  [447, 455],
  [449, 451],
  [449, 455],
  [451, 453],
  [451, 459],
  [453, 455],
  [455, 459],
  [559, 561],
  [559, 565]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [559, 569],
  [559, 573],
  [559, 575],
  [559, 581],
  [559, 583],
  [559, 589],
  [559, 593],
  [559, 597],
  [561, 563],
  [561, 575],
  [561, 579],
  [561, 581],
  [561, 583],
  [561, 587],
  [561, 591],
  [563, 565],
  [563, 569],
  [563, 573],
  [563, 575],
  [563, 581]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [563, 583],
  [563, 589],
  [563, 593],
  [563, 597],
  [565, 575],
  [565, 579],
  [565, 581],
  [565, 583],
  [565, 587],
  [565, 591],
  [569, 575],
  [569, 579],
  [569, 581],
  [569, 583],
  [569, 587],
  [569, 591],
  [573, 575],
  [573, 579],
  [573, 581],
  [573, 583]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [573, 587],
  [573, 591],
  [575, 579],
  [575, 581],
  [575, 583],
  [575, 587],
  [575, 589],
  [575, 591],
  [575, 593],
  [575, 597],
  [579, 581],
  [579, 583],
  [579, 589],
  [579, 593],
  [579, 597],
  [581, 585],
  [581, 587],
  [581, 589],
  [581, 591],
  [581, 593]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [581, 597],
  [583, 585],
  [583, 587],
  [583, 589],
  [583, 591],
  [583, 593],
  [583, 597],
  [587, 589],
  [587, 593],
  [587, 597],
  [589, 591],
  [591, 593],
  [591, 597],
  [783, 787],
  [783, 795],
  [783, 797],
  [783, 805],
  [783, 807],
  [783, 811],
  [783, 813]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [783, 815],
  [783, 819],
  [783, 821],
  [783, 823],
  [787, 795],
  [787, 797],
  [787, 799],
  [787, 801],
  [787, 803],
  [787, 805],
  [787, 807],
  [787, 811],
  [787, 813],
  [787, 815],
  [787, 819],
  [787, 821],
  [787, 823],
  [787, 825],
  [787, 827],
  [795, 797]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [795, 801],
  [795, 807],
  [795, 811],
  [795, 821],
  [795, 825],
  [797, 801],
  [797, 805],
  [797, 807],
  [797, 811],
  [797, 813],
  [797, 815],
  [797, 819],
  [797, 821],
  [797, 823],
  [797, 825],
  [801, 805],
  [801, 807],
  [801, 811],
  [801, 813],
  [801, 815]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [801, 819],
  [801, 821],
  [801, 823],
  [805, 807],
  [805, 815],
  [805, 819],
  [805, 821],
  [805, 825],
  [807, 811],
  [807, 813],
  [807, 819],
  [807, 821],
  [807, 823],
  [807, 825],
  [811, 815],
  [811, 819],
  [811, 821],
  [811, 825],
  [813, 815],
  [813, 821]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [813, 825],
  [815, 821],
  [815, 825],
  [819, 821],
  [819, 825],
  [821, 823],
  [821, 825],
  [823, 825],
  [875, 877],
  [875, 879],
  [875, 881],
  [875, 883],
  [875, 891],
  [875, 893],
  [875, 895],
  [875, 901],
  [875, 907],
  [875, 909],
  [875, 911],
  [875, 915]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [875, 917],
  [875, 919],
  [877, 883],
  [877, 893],
  [877, 899],
  [877, 903],
  [877, 911],
  [877, 917],
  [879, 883],
  [879, 891],
  [879, 893],
  [879, 895],
  [879, 899],
  [879, 901],
  [879, 903],
  [879, 907],
  [879, 909],
  [879, 911],
  [879, 915],
  [879, 917]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [879, 919],
  [881, 883],
  [881, 893],
  [881, 899],
  [881, 903],
  [881, 911],
  [881, 917],
  [883, 891],
  [883, 893],
  [883, 895],
  [883, 897],
  [883, 899],
  [883, 901],
  [883, 903],
  [883, 905],
  [883, 907],
  [883, 909],
  [883, 915],
  [883, 917],
  [883, 919]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [891, 893],
  [891, 899],
  [891, 903],
  [891, 905],
  [891, 911],
  [891, 917],
  [893, 895],
  [893, 897],
  [893, 899],
  [893, 901],
  [893, 903],
  [893, 905],
  [893, 907],
  [893, 909],
  [893, 911],
  [893, 915],
  [893, 917],
  [893, 919],
  [895, 899],
  [895, 903]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [895, 905],
  [895, 911],
  [895, 917],
  [897, 911],
  [897, 917],
  [899, 901],
  [899, 907],
  [899, 909],
  [899, 911],
  [899, 915],
  [899, 917],
  [899, 919],
  [901, 903],
  [901, 905],
  [901, 911],
  [901, 917],
  [903, 907],
  [903, 909],
  [903, 911],
  [903, 915]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [903, 917],
  [903, 919],
  [905, 907],
  [905, 909],
  [905, 911],
  [905, 915],
  [905, 917],
  [905, 919],
  [907, 911],
  [907, 917],
  [909, 911],
  [909, 917],
  [911, 915],
  [911, 917],
  [911, 919],
  [915, 917],
  [917, 919],
  [969, 971],
  [969, 975],
  [969, 979]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [969, 983],
  [969, 991],
  [969, 997],
  [969, 999],
  [969, 1003],
  [969, 1007],
  [971, 973],
  [971, 977],
  [971, 989],
  [971, 991],
  [971, 995],
  [971, 997],
  [971, 1001],
  [971, 1005],
  [971, 1011],
  [973, 975],
  [973, 979],
  [973, 983],
  [973, 991],
  [973, 997]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [973, 999],
  [973, 1003],
  [973, 1007],
  [975, 977],
  [975, 989],
  [975, 991],
  [975, 995],
  [975, 997],
  [975, 1001],
  [975, 1005],
  [975, 1011],
  [977, 979],
  [977, 983],
  [977, 991],
  [977, 997],
  [977, 999],
  [977, 1003],
  [977, 1007],
  [979, 989],
  [979, 991]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [979, 995],
  [979, 997],
  [979, 1001],
  [979, 1005],
  [979, 1011],
  [983, 989],
  [983, 991],
  [983, 995],
  [983, 997],
  [983, 1001],
  [983, 1005],
  [983, 1011],
  [989, 991],
  [989, 997],
  [989, 999],
  [989, 1003],
  [989, 1007],
  [989, 1011],
  [991, 999],
  [991, 1001]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [991, 1003],
  [991, 1005],
  [991, 1007],
  [995, 999],
  [995, 1003],
  [995, 1007],
  [997, 999],
  [997, 1001],
  [997, 1003],
  [997, 1005],
  [997, 1007],
  [999, 1001],
  [999, 1005],
  [999, 1011],
  [1001, 1003],
  [1001, 1007],
  [1003, 1005],
  [1003, 1011],
  [1005, 1007],
  [1007, 1011]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [560, 564, 568, 572, 574, 580, 582, 588, 592, 596],
  [970, 974, 978, 982, 990, 996, 998, 1002, 1006, 1010],
  [560, 564, 568, 572, 580, 582, 588, 592, 596],
  [560, 564, 568, 572, 574, 578, 584, 588, 592, 596],
  [230, 234, 238, 244, 248, 254, 258, 260, 266, 272],
  [230, 234, 238, 244, 248, 252, 254, 262, 266, 270, 272],
  [322, 326, 330, 334, 342, 346, 350, 352, 358, 362, 364],
  [322, 326, 330, 334, 342, 344, 354, 358, 362, 364],
  [322, 326, 330, 334, 344, 346, 350, 352, 358, 362, 364],
  [878, 882, 890, 892, 900, 906, 910, 914, 916, 968, 972, 976, 988, 990, 994, 996, 1000, 1004, 1010],
  [322, 326, 330, 334, 344, 346, 350, 352, 358, 362, 416, 420, 424, 428, 440, 446, 448, 452, 458],
  [414, 418, 422, 426, 430, 436, 442, 444, 450, 454],
  [326, 330, 334, 344, 350, 352, 358, 362, 414, 416, 420, 424, 428, 438, 440, 446, 448, 452, 458],
  [558, 562, 574, 578, 580, 582, 586, 590, 874, 882, 890, 892, 894, 898, 906, 910, 914, 916, 918],
  [782, 786, 796, 800, 806, 814, 820, 824],
  [230, 232, 236, 244, 246, 248, 250, 254, 256, 262, 264, 270, 272, 274, 786, 804, 810, 812, 818],
  [230, 234, 238, 244, 252, 254, 258, 260, 266, 270, 324, 328, 332, 342, 348, 354, 356, 364, 366],
  [230, 234, 238, 244, 246, 248, 250, 252, 262, 266, 270, 272],
  [230, 238, 244, 246, 248, 250, 254, 262, 266, 270, 272, 274, 558, 562, 574, 578, 580, 582, 586],
  [558, 574, 578, 580, 582, 586, 782, 794, 796, 798, 800, 802, 806, 814, 818, 820, 822, 824, 826]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [414, 418, 422, 426, 430, 436, 440, 446, 450, 454],
  [234, 238, 244, 254, 258, 260, 266, 270, 322, 324, 328, 332, 342, 344, 348, 354, 356, 364, 366],
  [322, 324, 328, 342, 344, 348, 354, 356, 364, 366, 786, 794, 796, 806, 810, 812, 818, 820, 822],
  [782, 786, 796, 800, 804, 810, 812, 820, 824],
  [414, 418, 422, 426, 430, 438, 442, 444, 450, 454, 458],
  [814, 818, 820, 874, 876, 878, 880, 890, 892, 894, 896, 898, 900, 902, 904, 908, 914, 916, 918],
  [874, 878, 882, 892, 898, 902, 904, 910, 916],
  [970, 974, 978, 982, 988, 998, 1002, 1006],
  [782, 786, 800, 804, 806, 810, 812, 818, 820, 824, 876, 880, 890, 894, 900, 906, 908, 914, 918],
  [324, 328, 332, 342, 348, 354, 356, 360, 364, 366, 874, 878, 882, 896, 898, 902, 904, 910, 914],
  [232, 236, 246, 250, 254, 256, 262, 264, 270, 274, 782, 786, 796, 800, 804, 810, 812, 818, 824],
  [579],
  [815],
  [883, 818, 820],
  [904, 902, 878, 820, 874, 890, 892, 894, 876, 898, 900, 880, 896, 818, 914, 916, 918],
  [591],
  [563],
  [910, 558, 892, 898, 874, 916, 574, 582, 580, 890, 894, 882, 586, 914, 918],
  [820, 878, 880, 874, 890, 892, 894, 876, 898, 900, 902, 896, 904, 914, 916, 918],
  [230, 234, 244, 248, 250, 246, 262, 266, 270, 272, 274, 558, 574, 580, 582, 586, 238]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [231, 246, 250, 262, 264, 270, 274, 782, 786, 796, 800, 804, 810, 812, 818, 824],
  [275],
  [559],
  [265],
  [587],
  [246, 244, 238, 262, 248, 272, 266, 250, 230, 574, 580, 582, 270],
  [244, 230, 238, 262, 248, 270, 266, 272, 250, 574, 580, 582],
  [805, 782, 582, 580, 824, 796, 800, 574, 818],
  [892, 894, 874, 890, 820, 898, 914, 916, 918, 574, 582, 580, 882],
  [361],
  [327, 322, 820, 342, 364, 786, 794, 796, 806, 810, 812, 818, 822],
  [345],
  [811, 822, 582, 580, 820, 796, 806, 794, 818, 574],
  [822, 794, 582, 580, 820, 796, 806, 574, 818, 322, 342, 324, 348, 354, 364, 786, 328, 356, 366],
  [823],
  [583],
  [581],
  [824, 782, 820, 796, 800, 806, 574],
  [357],
  [359, 322, 574, 796, 806, 818, 794, 342, 820, 364, 786]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [354, 348, 342, 322, 364, 820, 574, 796, 806, 818, 794, 786, 328, 324, 326],
  [355],
  [330, 334, 322, 358, 326, 362, 364],
  [795, 574],
  [819, 574],
  [331, 786, 364, 574, 820, 796, 806, 342, 322, 326],
  [325],
  [787, 574],
  [335, 342, 322, 574, 820, 796, 806, 364, 326],
  [342, 330, 322, 574, 820, 796, 806, 326, 364],
  [330, 806, 326, 364, 574, 820, 796, 322],
  [806, 796, 574, 820, 364, 322, 326],
  [796, 820, 574, 364, 322, 326],
  [893, 332, 342, 348, 364, 366, 328],
  [910, 904, 342, 348, 364, 366, 328, 874, 882, 878, 898, 902, 332, 914],
  [911, 820, 786, 800, 804, 810, 812, 818, 806, 782, 824],
  [333],
  [903, 800, 786, 820, 804, 810, 812, 818, 806, 782, 824],
  [909],
  [917, 824, 786, 800, 806, 782, 820, 914]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [907],
  [575],
  [905, 892, 898, 874, 910, 916, 882],
  [892, 898, 916, 874, 910, 882, 902],
  [782, 824, 876, 800, 806, 820, 890, 894, 900, 880, 914, 918],
  [322, 364, 820, 796, 806, 810, 812],
  [237, 244, 266, 248, 270, 230, 272, 250],
  [271],
  [251, 230, 272, 258, 244, 248, 260, 266, 254],
  [238, 230, 244, 248, 272, 266, 260, 258, 254],
  [797, 230, 248, 250, 244, 236, 246, 232, 254, 272, 256, 262],
  [805],
  [263],
  [233, 258, 272, 260, 244, 248, 230, 254],
  [813],
  [820, 824, 800, 782, 796],
  [266, 258, 254, 782, 800, 824, 230, 272, 244, 248, 260, 796],
  [258, 260, 254, 782, 800, 824, 230, 272, 244, 248, 796],
  [259],
  [266, 248, 230, 244, 250, 254, 272]
]

def rowsAtPart39 : Array (List ℕ) := #[
  [248, 244, 230, 250, 254, 272],
  [811],
  [419, 326, 330, 358, 352, 362, 350, 334],
  [449],
  [351, 820, 796],
  [322, 326, 446, 420, 416, 440, 424, 428, 452, 458, 820, 796],
  [326, 820, 420, 414, 416, 424, 440, 428, 446, 452, 458, 438, 796],
  [251],
  [453],
  [429],
  [454, 450, 430, 426, 422, 418, 414, 440, 446],
  [239],
  [327, 260, 244, 254, 234, 266],
  [367],
  [335, 234, 254, 260, 266, 322, 244, 364],
  [329],
  [235],
  [363, 260, 244, 254, 266],
  [349],
  [261]
]

def rowsAtPart40 : Array (List ℕ) := #[
  [254, 362, 322, 334, 364, 244, 266],
  [255],
  [364, 322, 244, 266],
  [455, 322, 326, 362, 330, 346, 350, 334, 352, 358],
  [421],
  [425],
  [417],
  [899, 820, 800, 824, 806, 782],
  [914, 820, 800, 824, 806, 782, 892],
  [915],
  [441],
  [797, 892],
  [447],
  [807, 892],
  [327, 806, 820, 796],
  [439],
  [796, 458, 414, 820, 806],
  [797],
  [414, 806, 820],
  [874, 902, 806, 910, 820, 898]
]

def rowsAtPart41 : Array (List ℕ) := #[
  [1011],
  [973],
  [901],
  [969],
  [891],
  [879],
  [1005],
  [977],
  [1001],
  [249, 824, 782, 800],
  [246, 232, 256, 782, 824, 800],
  [247],
  [323, 244, 230, 266, 252],
  [244, 248, 230],
  [365, 820],
  [322, 820],
  [916, 994, 988, 820, 996, 990],
  [917, 820],
  [991],
  [983, 820]
]

def rowsAtPart42 : Array (List ℕ) := #[
  [997],
  [995],
  [820, 988],
  [821],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 420 then (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 140 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []) else (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])))) else (if i < 300 then (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []))) else (if i < 360 then (if i < 320 then rowsAtPart15[i-300]?.getD [] else (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD [])) else (if i < 380 then rowsAtPart18[i-360]?.getD [] else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD []))))) else (if i < 640 then (if i < 520 then (if i < 460 then (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD []) else (if i < 480 then rowsAtPart23[i-460]?.getD [] else (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD []))) else (if i < 580 then (if i < 540 then rowsAtPart26[i-520]?.getD [] else (if i < 560 then rowsAtPart27[i-540]?.getD [] else rowsAtPart28[i-560]?.getD [])) else (if i < 600 then rowsAtPart29[i-580]?.getD [] else (if i < 620 then rowsAtPart30[i-600]?.getD [] else rowsAtPart31[i-620]?.getD [])))) else (if i < 740 then (if i < 680 then (if i < 660 then rowsAtPart32[i-640]?.getD [] else rowsAtPart33[i-660]?.getD []) else (if i < 700 then rowsAtPart34[i-680]?.getD [] else (if i < 720 then rowsAtPart35[i-700]?.getD [] else rowsAtPart36[i-720]?.getD []))) else (if i < 800 then (if i < 760 then rowsAtPart37[i-740]?.getD [] else (if i < 780 then rowsAtPart38[i-760]?.getD [] else rowsAtPart39[i-780]?.getD [])) else (if i < 820 then rowsAtPart40[i-800]?.getD [] else (if i < 840 then rowsAtPart41[i-820]?.getD [] else rowsAtPart42[i-840]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 5, 0, 1),
  (1, 5, 0, 2),
  (1, 5, 0, 3),
  (1, 5, 0, 4),
  (1, 5, 0, 8),
  (1, 5, 0, 10),
  (1, 5, 0, 12),
  (1, 5, 0, 13),
  (1, 5, 0, 14),
  (1, 5, 0, 15),
  (1, 5, 0, 16),
  (1, 5, 0, 17),
  (1, 5, 0, 20),
  (1, 5, 0, 22),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 7),
  (1, 5, 1, 9),
  (1, 5, 1, 18),
  (1, 5, 2, 7)
]

def keysAtPart1 : Array (Key) := #[
  (1, 5, 2, 8),
  (1, 5, 2, 9),
  (1, 5, 2, 10),
  (1, 5, 2, 12),
  (1, 5, 2, 14),
  (1, 5, 2, 16),
  (1, 5, 2, 17),
  (1, 5, 2, 20),
  (1, 5, 2, 21),
  (1, 5, 2, 22),
  (1, 5, 3, 4),
  (1, 5, 3, 7),
  (1, 5, 3, 9),
  (1, 5, 3, 16),
  (1, 5, 3, 18),
  (1, 5, 3, 21),
  (1, 5, 4, 7),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 10)
]

def keysAtPart2 : Array (Key) := #[
  (1, 5, 4, 12),
  (1, 5, 4, 13),
  (1, 5, 4, 14),
  (1, 5, 4, 15),
  (1, 5, 4, 16),
  (1, 5, 4, 17),
  (1, 5, 4, 20),
  (1, 5, 4, 21),
  (1, 5, 4, 22),
  (1, 5, 7, 8),
  (1, 5, 7, 10),
  (1, 5, 7, 12),
  (1, 5, 7, 13),
  (1, 5, 7, 14),
  (1, 5, 7, 15),
  (1, 5, 7, 16),
  (1, 5, 7, 17),
  (1, 5, 7, 20),
  (1, 5, 7, 22),
  (1, 5, 8, 9)
]

def keysAtPart3 : Array (Key) := #[
  (1, 5, 8, 11),
  (1, 5, 8, 12),
  (1, 5, 8, 18),
  (1, 5, 8, 21),
  (1, 5, 9, 10),
  (1, 5, 9, 12),
  (1, 5, 9, 13),
  (1, 5, 9, 14),
  (1, 5, 9, 15),
  (1, 5, 9, 16),
  (1, 5, 9, 17),
  (1, 5, 9, 20),
  (1, 5, 9, 22),
  (1, 5, 10, 12),
  (1, 5, 10, 15),
  (1, 5, 10, 18),
  (1, 5, 10, 21),
  (1, 5, 11, 12),
  (1, 5, 11, 14),
  (1, 5, 11, 21)
]

def keysAtPart4 : Array (Key) := #[
  (1, 5, 12, 14),
  (1, 5, 12, 15),
  (1, 5, 12, 16),
  (1, 5, 12, 17),
  (1, 5, 12, 18),
  (1, 5, 12, 20),
  (1, 5, 12, 21),
  (1, 5, 12, 22),
  (1, 5, 13, 18),
  (1, 5, 14, 16),
  (1, 5, 14, 17),
  (1, 5, 14, 18),
  (1, 5, 14, 20),
  (1, 5, 14, 21),
  (1, 5, 14, 22),
  (1, 5, 15, 16),
  (1, 5, 15, 17),
  (1, 5, 15, 18),
  (1, 5, 15, 20),
  (1, 5, 15, 21)
]

def keysAtPart5 : Array (Key) := #[
  (1, 5, 15, 22),
  (1, 5, 16, 18),
  (1, 5, 16, 21),
  (1, 5, 17, 18),
  (1, 5, 17, 21),
  (1, 5, 18, 20),
  (1, 5, 18, 21),
  (1, 5, 18, 22),
  (1, 5, 20, 21),
  (1, 5, 21, 22),
  (1, 7, 0, 1),
  (1, 7, 0, 2),
  (1, 7, 0, 3),
  (1, 7, 0, 4),
  (1, 7, 0, 5),
  (1, 7, 0, 6),
  (1, 7, 0, 10),
  (1, 7, 0, 11),
  (1, 7, 0, 13),
  (1, 7, 0, 14)
]

def keysAtPart6 : Array (Key) := #[
  (1, 7, 0, 15),
  (1, 7, 0, 16),
  (1, 7, 0, 17),
  (1, 7, 0, 18),
  (1, 7, 0, 19),
  (1, 7, 0, 20),
  (1, 7, 0, 21),
  (1, 7, 0, 22),
  (1, 7, 1, 2),
  (1, 7, 1, 4),
  (1, 7, 1, 6),
  (1, 7, 1, 10),
  (1, 7, 1, 12),
  (1, 7, 1, 14),
  (1, 7, 1, 15),
  (1, 7, 1, 18),
  (1, 7, 1, 20),
  (1, 7, 1, 21),
  (1, 7, 2, 3),
  (1, 7, 2, 5)
]

def keysAtPart7 : Array (Key) := #[
  (1, 7, 2, 10),
  (1, 7, 2, 11),
  (1, 7, 2, 13),
  (1, 7, 2, 14),
  (1, 7, 2, 16),
  (1, 7, 2, 17),
  (1, 7, 2, 19),
  (1, 7, 2, 21),
  (1, 7, 2, 22),
  (1, 7, 3, 4),
  (1, 7, 3, 6),
  (1, 7, 3, 10),
  (1, 7, 3, 12),
  (1, 7, 3, 14),
  (1, 7, 3, 15),
  (1, 7, 3, 18),
  (1, 7, 3, 20),
  (1, 7, 3, 21),
  (1, 7, 4, 5),
  (1, 7, 4, 10)
]

def keysAtPart8 : Array (Key) := #[
  (1, 7, 4, 11),
  (1, 7, 4, 13),
  (1, 7, 4, 16),
  (1, 7, 4, 17),
  (1, 7, 4, 19),
  (1, 7, 4, 21),
  (1, 7, 4, 22),
  (1, 7, 5, 6),
  (1, 7, 5, 10),
  (1, 7, 5, 12),
  (1, 7, 5, 14),
  (1, 7, 5, 15),
  (1, 7, 5, 18),
  (1, 7, 5, 20),
  (1, 7, 5, 21),
  (1, 7, 6, 10),
  (1, 7, 6, 11),
  (1, 7, 6, 13),
  (1, 7, 6, 16),
  (1, 7, 6, 17)
]

def keysAtPart9 : Array (Key) := #[
  (1, 7, 6, 19),
  (1, 7, 6, 21),
  (1, 7, 6, 22),
  (1, 7, 10, 11),
  (1, 7, 10, 12),
  (1, 7, 10, 13),
  (1, 7, 10, 14),
  (1, 7, 10, 15),
  (1, 7, 10, 16),
  (1, 7, 10, 17),
  (1, 7, 10, 18),
  (1, 7, 10, 19),
  (1, 7, 10, 20),
  (1, 7, 10, 22),
  (1, 7, 11, 12),
  (1, 7, 11, 14),
  (1, 7, 11, 15),
  (1, 7, 11, 18),
  (1, 7, 11, 20),
  (1, 7, 11, 21)
]

def keysAtPart10 : Array (Key) := #[
  (1, 7, 12, 13),
  (1, 7, 12, 16),
  (1, 7, 12, 17),
  (1, 7, 12, 19),
  (1, 7, 12, 21),
  (1, 7, 12, 22),
  (1, 7, 13, 14),
  (1, 7, 13, 15),
  (1, 7, 13, 18),
  (1, 7, 13, 20),
  (1, 7, 13, 21),
  (1, 7, 14, 16),
  (1, 7, 14, 17),
  (1, 7, 14, 19),
  (1, 7, 14, 21),
  (1, 7, 14, 22),
  (1, 7, 15, 16),
  (1, 7, 15, 17),
  (1, 7, 15, 19),
  (1, 7, 15, 21)
]

def keysAtPart11 : Array (Key) := #[
  (1, 7, 15, 22),
  (1, 7, 16, 18),
  (1, 7, 16, 20),
  (1, 7, 16, 21),
  (1, 7, 17, 18),
  (1, 7, 17, 20),
  (1, 7, 17, 21),
  (1, 7, 18, 19),
  (1, 7, 18, 21),
  (1, 7, 18, 22),
  (1, 7, 19, 20),
  (1, 7, 19, 21),
  (1, 7, 20, 21),
  (1, 7, 20, 22),
  (1, 7, 21, 22),
  (1, 9, 0, 1),
  (1, 9, 0, 2),
  (1, 9, 0, 3),
  (1, 9, 0, 5),
  (1, 9, 0, 7)
]

def keysAtPart12 : Array (Key) := #[
  (1, 9, 0, 12),
  (1, 9, 0, 13),
  (1, 9, 0, 16),
  (1, 9, 0, 17),
  (1, 9, 0, 19),
  (1, 9, 0, 22),
  (1, 9, 1, 2),
  (1, 9, 1, 4),
  (1, 9, 1, 6),
  (1, 9, 1, 8),
  (1, 9, 1, 11),
  (1, 9, 1, 14),
  (1, 9, 1, 15),
  (1, 9, 1, 18),
  (1, 9, 1, 20),
  (1, 9, 2, 3),
  (1, 9, 2, 5),
  (1, 9, 2, 7),
  (1, 9, 2, 12),
  (1, 9, 2, 13)
]

def keysAtPart13 : Array (Key) := #[
  (1, 9, 2, 16),
  (1, 9, 2, 17),
  (1, 9, 2, 19),
  (1, 9, 2, 22),
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 8),
  (1, 9, 3, 11),
  (1, 9, 3, 14),
  (1, 9, 3, 15),
  (1, 9, 3, 18),
  (1, 9, 3, 20),
  (1, 9, 4, 5),
  (1, 9, 4, 7),
  (1, 9, 4, 12),
  (1, 9, 4, 13),
  (1, 9, 4, 16),
  (1, 9, 4, 17),
  (1, 9, 4, 19),
  (1, 9, 4, 22)
]

def keysAtPart14 : Array (Key) := #[
  (1, 9, 5, 6),
  (1, 9, 5, 8),
  (1, 9, 5, 11),
  (1, 9, 5, 14),
  (1, 9, 5, 15),
  (1, 9, 5, 18),
  (1, 9, 5, 20),
  (1, 9, 6, 7),
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 9, 6, 16),
  (1, 9, 6, 17),
  (1, 9, 6, 19),
  (1, 9, 6, 22),
  (1, 9, 7, 8),
  (1, 9, 7, 11),
  (1, 9, 7, 14),
  (1, 9, 7, 15),
  (1, 9, 7, 18),
  (1, 9, 7, 20)
]

def keysAtPart15 : Array (Key) := #[
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 8, 16),
  (1, 9, 8, 17),
  (1, 9, 8, 19),
  (1, 9, 8, 22),
  (1, 9, 11, 12),
  (1, 9, 11, 13),
  (1, 9, 11, 14),
  (1, 9, 11, 15),
  (1, 9, 11, 16),
  (1, 9, 11, 17),
  (1, 9, 11, 19),
  (1, 9, 11, 22),
  (1, 9, 12, 14),
  (1, 9, 12, 15),
  (1, 9, 12, 18),
  (1, 9, 12, 20),
  (1, 9, 13, 14),
  (1, 9, 13, 15)
]

def keysAtPart16 : Array (Key) := #[
  (1, 9, 13, 18),
  (1, 9, 13, 20),
  (1, 9, 14, 16),
  (1, 9, 14, 17),
  (1, 9, 14, 19),
  (1, 9, 14, 22),
  (1, 9, 15, 16),
  (1, 9, 15, 17),
  (1, 9, 15, 19),
  (1, 9, 15, 22),
  (1, 9, 16, 18),
  (1, 9, 16, 20),
  (1, 9, 17, 18),
  (1, 9, 17, 20),
  (1, 9, 18, 19),
  (1, 9, 18, 22),
  (1, 9, 19, 20),
  (1, 9, 20, 22),
  (1, 12, 3, 4),
  (1, 12, 3, 6)
]

def keysAtPart17 : Array (Key) := #[
  (1, 12, 3, 8),
  (1, 12, 3, 10),
  (1, 12, 3, 11),
  (1, 12, 3, 14),
  (1, 12, 3, 15),
  (1, 12, 3, 18),
  (1, 12, 3, 20),
  (1, 12, 3, 22),
  (1, 12, 4, 5),
  (1, 12, 4, 11),
  (1, 12, 4, 13),
  (1, 12, 4, 14),
  (1, 12, 4, 15),
  (1, 12, 4, 17),
  (1, 12, 4, 19),
  (1, 12, 5, 6),
  (1, 12, 5, 8),
  (1, 12, 5, 10),
  (1, 12, 5, 11),
  (1, 12, 5, 14)
]

def keysAtPart18 : Array (Key) := #[
  (1, 12, 5, 15),
  (1, 12, 5, 18),
  (1, 12, 5, 20),
  (1, 12, 5, 22),
  (1, 12, 6, 11),
  (1, 12, 6, 13),
  (1, 12, 6, 14),
  (1, 12, 6, 15),
  (1, 12, 6, 17),
  (1, 12, 6, 19),
  (1, 12, 8, 11),
  (1, 12, 8, 13),
  (1, 12, 8, 14),
  (1, 12, 8, 15),
  (1, 12, 8, 17),
  (1, 12, 8, 19),
  (1, 12, 10, 11),
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 10, 15)
]

def keysAtPart19 : Array (Key) := #[
  (1, 12, 10, 17),
  (1, 12, 10, 19),
  (1, 12, 11, 13),
  (1, 12, 11, 14),
  (1, 12, 11, 15),
  (1, 12, 11, 17),
  (1, 12, 11, 18),
  (1, 12, 11, 19),
  (1, 12, 11, 20),
  (1, 12, 11, 22),
  (1, 12, 13, 14),
  (1, 12, 13, 15),
  (1, 12, 13, 18),
  (1, 12, 13, 20),
  (1, 12, 13, 22),
  (1, 12, 14, 16),
  (1, 12, 14, 17),
  (1, 12, 14, 18),
  (1, 12, 14, 19),
  (1, 12, 14, 20)
]

def keysAtPart20 : Array (Key) := #[
  (1, 12, 14, 22),
  (1, 12, 15, 16),
  (1, 12, 15, 17),
  (1, 12, 15, 18),
  (1, 12, 15, 19),
  (1, 12, 15, 20),
  (1, 12, 15, 22),
  (1, 12, 17, 18),
  (1, 12, 17, 20),
  (1, 12, 17, 22),
  (1, 12, 18, 19),
  (1, 12, 19, 20),
  (1, 12, 19, 22),
  (1, 17, 0, 2),
  (1, 17, 0, 6),
  (1, 17, 0, 7),
  (1, 17, 0, 11),
  (1, 17, 0, 12),
  (1, 17, 0, 14),
  (1, 17, 0, 15)
]

def keysAtPart21 : Array (Key) := #[
  (1, 17, 0, 16),
  (1, 17, 0, 18),
  (1, 17, 0, 19),
  (1, 17, 0, 20),
  (1, 17, 2, 6),
  (1, 17, 2, 7),
  (1, 17, 2, 8),
  (1, 17, 2, 9),
  (1, 17, 2, 10),
  (1, 17, 2, 11),
  (1, 17, 2, 12),
  (1, 17, 2, 14),
  (1, 17, 2, 15),
  (1, 17, 2, 16),
  (1, 17, 2, 18),
  (1, 17, 2, 19),
  (1, 17, 2, 20),
  (1, 17, 2, 21),
  (1, 17, 2, 22),
  (1, 17, 6, 7)
]

def keysAtPart22 : Array (Key) := #[
  (1, 17, 6, 9),
  (1, 17, 6, 12),
  (1, 17, 6, 14),
  (1, 17, 6, 19),
  (1, 17, 6, 21),
  (1, 17, 7, 9),
  (1, 17, 7, 11),
  (1, 17, 7, 12),
  (1, 17, 7, 14),
  (1, 17, 7, 15),
  (1, 17, 7, 16),
  (1, 17, 7, 18),
  (1, 17, 7, 19),
  (1, 17, 7, 20),
  (1, 17, 7, 21),
  (1, 17, 9, 11),
  (1, 17, 9, 12),
  (1, 17, 9, 14),
  (1, 17, 9, 15),
  (1, 17, 9, 16)
]

def keysAtPart23 : Array (Key) := #[
  (1, 17, 9, 18),
  (1, 17, 9, 19),
  (1, 17, 9, 20),
  (1, 17, 11, 12),
  (1, 17, 11, 16),
  (1, 17, 11, 18),
  (1, 17, 11, 19),
  (1, 17, 11, 21),
  (1, 17, 12, 14),
  (1, 17, 12, 15),
  (1, 17, 12, 18),
  (1, 17, 12, 19),
  (1, 17, 12, 20),
  (1, 17, 12, 21),
  (1, 17, 14, 16),
  (1, 17, 14, 18),
  (1, 17, 14, 19),
  (1, 17, 14, 21),
  (1, 17, 15, 16),
  (1, 17, 15, 19)
]

def keysAtPart24 : Array (Key) := #[
  (1, 17, 15, 21),
  (1, 17, 16, 19),
  (1, 17, 16, 21),
  (1, 17, 18, 19),
  (1, 17, 18, 21),
  (1, 17, 19, 20),
  (1, 17, 19, 21),
  (1, 17, 20, 21),
  (1, 19, 0, 1),
  (1, 19, 0, 2),
  (1, 19, 0, 3),
  (1, 19, 0, 4),
  (1, 19, 0, 8),
  (1, 19, 0, 9),
  (1, 19, 0, 10),
  (1, 19, 0, 13),
  (1, 19, 0, 16),
  (1, 19, 0, 17),
  (1, 19, 0, 18),
  (1, 19, 0, 20)
]

def keysAtPart25 : Array (Key) := #[
  (1, 19, 0, 21),
  (1, 19, 0, 22),
  (1, 19, 1, 4),
  (1, 19, 1, 9),
  (1, 19, 1, 12),
  (1, 19, 1, 14),
  (1, 19, 1, 18),
  (1, 19, 1, 21),
  (1, 19, 2, 4),
  (1, 19, 2, 8),
  (1, 19, 2, 9),
  (1, 19, 2, 10),
  (1, 19, 2, 12),
  (1, 19, 2, 13),
  (1, 19, 2, 14),
  (1, 19, 2, 16),
  (1, 19, 2, 17),
  (1, 19, 2, 18),
  (1, 19, 2, 20),
  (1, 19, 2, 21)
]

def keysAtPart26 : Array (Key) := #[
  (1, 19, 2, 22),
  (1, 19, 3, 4),
  (1, 19, 3, 9),
  (1, 19, 3, 12),
  (1, 19, 3, 14),
  (1, 19, 3, 18),
  (1, 19, 3, 21),
  (1, 19, 4, 8),
  (1, 19, 4, 9),
  (1, 19, 4, 10),
  (1, 19, 4, 11),
  (1, 19, 4, 12),
  (1, 19, 4, 13),
  (1, 19, 4, 14),
  (1, 19, 4, 15),
  (1, 19, 4, 16),
  (1, 19, 4, 17),
  (1, 19, 4, 20),
  (1, 19, 4, 21),
  (1, 19, 4, 22)
]

def keysAtPart27 : Array (Key) := #[
  (1, 19, 8, 9),
  (1, 19, 8, 12),
  (1, 19, 8, 14),
  (1, 19, 8, 15),
  (1, 19, 8, 18),
  (1, 19, 8, 21),
  (1, 19, 9, 10),
  (1, 19, 9, 11),
  (1, 19, 9, 12),
  (1, 19, 9, 13),
  (1, 19, 9, 14),
  (1, 19, 9, 15),
  (1, 19, 9, 16),
  (1, 19, 9, 17),
  (1, 19, 9, 18),
  (1, 19, 9, 20),
  (1, 19, 9, 21),
  (1, 19, 9, 22),
  (1, 19, 10, 12),
  (1, 19, 10, 14)
]

def keysAtPart28 : Array (Key) := #[
  (1, 19, 10, 15),
  (1, 19, 10, 18),
  (1, 19, 10, 21),
  (1, 19, 11, 18),
  (1, 19, 11, 21),
  (1, 19, 12, 13),
  (1, 19, 12, 16),
  (1, 19, 12, 17),
  (1, 19, 12, 18),
  (1, 19, 12, 20),
  (1, 19, 12, 21),
  (1, 19, 12, 22),
  (1, 19, 13, 14),
  (1, 19, 13, 15),
  (1, 19, 13, 18),
  (1, 19, 13, 21),
  (1, 19, 14, 16),
  (1, 19, 14, 17),
  (1, 19, 14, 18),
  (1, 19, 14, 20)
]

def keysAtPart29 : Array (Key) := #[
  (1, 19, 14, 21),
  (1, 19, 14, 22),
  (1, 19, 15, 16),
  (1, 19, 15, 17),
  (1, 19, 15, 18),
  (1, 19, 15, 20),
  (1, 19, 15, 21),
  (1, 19, 15, 22),
  (1, 19, 16, 18),
  (1, 19, 16, 21),
  (1, 19, 17, 18),
  (1, 19, 17, 21),
  (1, 19, 18, 20),
  (1, 19, 18, 21),
  (1, 19, 18, 22),
  (1, 19, 20, 21),
  (1, 19, 21, 22),
  (1, 21, 1, 2),
  (1, 21, 1, 4),
  (1, 21, 1, 6)
]

def keysAtPart30 : Array (Key) := #[
  (1, 21, 1, 8),
  (1, 21, 1, 12),
  (1, 21, 1, 15),
  (1, 21, 1, 16),
  (1, 21, 1, 18),
  (1, 21, 1, 20),
  (1, 21, 2, 3),
  (1, 21, 2, 5),
  (1, 21, 2, 11),
  (1, 21, 2, 12),
  (1, 21, 2, 14),
  (1, 21, 2, 15),
  (1, 21, 2, 17),
  (1, 21, 2, 19),
  (1, 21, 2, 22),
  (1, 21, 3, 4),
  (1, 21, 3, 6),
  (1, 21, 3, 8),
  (1, 21, 3, 12),
  (1, 21, 3, 15)
]

def keysAtPart31 : Array (Key) := #[
  (1, 21, 3, 16),
  (1, 21, 3, 18),
  (1, 21, 3, 20),
  (1, 21, 4, 5),
  (1, 21, 4, 11),
  (1, 21, 4, 12),
  (1, 21, 4, 14),
  (1, 21, 4, 15),
  (1, 21, 4, 17),
  (1, 21, 4, 19),
  (1, 21, 4, 22),
  (1, 21, 5, 6),
  (1, 21, 5, 8),
  (1, 21, 5, 12),
  (1, 21, 5, 15),
  (1, 21, 5, 16),
  (1, 21, 5, 18),
  (1, 21, 5, 20),
  (1, 21, 6, 11),
  (1, 21, 6, 12)
]

def keysAtPart32 : Array (Key) := #[
  (1, 21, 6, 14),
  (1, 21, 6, 15),
  (1, 21, 6, 17),
  (1, 21, 6, 19),
  (1, 21, 6, 22),
  (1, 21, 8, 11),
  (1, 21, 8, 12),
  (1, 21, 8, 14),
  (1, 21, 8, 15),
  (1, 21, 8, 17),
  (1, 21, 8, 19),
  (1, 21, 8, 22),
  (1, 21, 11, 12),
  (1, 21, 11, 15),
  (1, 21, 11, 16),
  (1, 21, 11, 18),
  (1, 21, 11, 20),
  (1, 21, 11, 22),
  (1, 21, 12, 16),
  (1, 21, 12, 17)
]

def keysAtPart33 : Array (Key) := #[
  (1, 21, 12, 18),
  (1, 21, 12, 19),
  (1, 21, 12, 20),
  (1, 21, 14, 16),
  (1, 21, 14, 18),
  (1, 21, 14, 20),
  (1, 21, 15, 16),
  (1, 21, 15, 17),
  (1, 21, 15, 18),
  (1, 21, 15, 19),
  (1, 21, 15, 20),
  (1, 21, 16, 17),
  (1, 21, 16, 19),
  (1, 21, 16, 22),
  (1, 21, 17, 18),
  (1, 21, 17, 20),
  (1, 21, 18, 19),
  (1, 21, 18, 22),
  (1, 21, 19, 20),
  (1, 21, 20, 22)
]

def keysAtPart34 : Array (Key) := #[
  (2, 5557590, 0, 0),
  (2, 2779818, 0, 0),
  (2, 5555542, 0, 0),
  (2, 2806441, 0, 0),
  (2, 2937557, 0, 0),
  (2, 4384042, 0, 0),
  (2, 3462997, 0, 0),
  (2, 4911274, 0, 0),
  (2, 3464021, 0, 0),
  (2, 4906027, 0, 0),
  (2, 1366869, 0, 0),
  (2, 3460437, 0, 0),
  (2, 1362772, 0, 0),
  (2, 714798, 0, 0),
  (2, 5696842, 0, 0),
  (2, 313396, 0, 0),
  (2, 1890517, 0, 0),
  (2, 4386858, 0, 0),
  (2, 190510, 0, 0),
  (2, 190478, 0, 0)
]

def keysAtPart35 : Array (Key) := #[
  (2, 4903594, 0, 0),
  (2, 1888468, 0, 0),
  (2, 1888500, 0, 0),
  (2, 2673333, 0, 0),
  (2, 7656789, 0, 0),
  (2, 7536591, 0, 0),
  (2, 2413269, 0, 0),
  (2, 7008938, 0, 0),
  (2, 2939445, 0, 0),
  (2, 1366229, 0, 0),
  (2, 2411189, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 360 then (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))))) else (if i < 260 then (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0))) else (if i < 300 then (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0)))))) else (if i < 540 then (if i < 440 then (if i < 400 then (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0)) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0))) else (if i < 480 then (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0)) else (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else (if i < 520 then keysAtPart25[i-500]?.getD (3,0,0,0) else keysAtPart26[i-520]?.getD (3,0,0,0))))) else (if i < 620 then (if i < 580 then (if i < 560 then keysAtPart27[i-540]?.getD (3,0,0,0) else keysAtPart28[i-560]?.getD (3,0,0,0)) else (if i < 600 then keysAtPart29[i-580]?.getD (3,0,0,0) else keysAtPart30[i-600]?.getD (3,0,0,0))) else (if i < 660 then (if i < 640 then keysAtPart31[i-620]?.getD (3,0,0,0) else keysAtPart32[i-640]?.getD (3,0,0,0)) else (if i < 680 then keysAtPart33[i-660]?.getD (3,0,0,0) else (if i < 700 then keysAtPart34[i-680]?.getD (3,0,0,0) else keysAtPart35[i-700]?.getD (3,0,0,0)))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(350, 561), (365, 565), (371, 569), (377, 573), (382, 575), (390, 581), (391, 583), (392, 589), (393, 593), (394, 597), (680, 0)],
  [(420, 783), (433, 787), (450, 797), (459, 801), (464, 805), (474, 811), (478, 813), (481, 821), (482, 825), (703, 0)],
  [(712, 815), (491, 875), (502, 877), (508, 879), (521, 881), (527, 891), (528, 893), (529, 895), (530, 897), (531, 899), (532, 901), (533, 903), (534, 905), (536, 909), (537, 915), (538, 917), (539, 919), (705, 0)],
  [(712, 815), (713, 883), (705, 908), (706, 910), (590, 0)],
  [(354, 561), (369, 565), (375, 569), (381, 573), (387, 575), (398, 581), (404, 583), (410, 589), (411, 593), (412, 597), (680, 0)],
  [(348, 561), (355, 565), (356, 569), (357, 573), (358, 575), (359, 581), (360, 583), (361, 589), (362, 593), (363, 597), (680, 0)],
  [(711, 579), (715, 591), (716, 563), (693, 906), (515, 879), (576, 903), (582, 905), (706, 0)],
  [(712, 815), (714, 818), (421, 783), (434, 787), (451, 797), (460, 801), (470, 807), (484, 825), (694, 0)],
  [(711, 579), (716, 563), (697, 252), (698, 254), (77, 0)],
  [(0, 233), (2, 237), (6, 255), (7, 257), (710, 0)],
  [(13, 231), (29, 235), (48, 239), (58, 245), (72, 249), (87, 255), (94, 259), (100, 261), (107, 267), (109, 273), (684, 0)],
  [(338, 561), (339, 565), (340, 569), (341, 573), (342, 575), (343, 581), (344, 583), (345, 589), (346, 593), (347, 597), (680, 0)],
  [(11, 231), (26, 235), (45, 239), (56, 245), (70, 249), (83, 255), (90, 259), (96, 261), (103, 267), (104, 273), (684, 0)],
  [(353, 561), (368, 565), (374, 569), (380, 573), (385, 575), (396, 581), (402, 583), (407, 589), (408, 593), (409, 597), (680, 0)],
  [(711, 579), (716, 563), (721, 275), (722, 559), (724, 587), (698, 254), (719, 234), (23, 0)],
  [(725, 246), (20, 235), (60, 253), (61, 255), (685, 0)],
  [(712, 815), (429, 787), (463, 807), (466, 821), (694, 0)],
  [(722, 559), (724, 587), (717, 910), (506, 877), (517, 879), (525, 881), (563, 897), (574, 901), (578, 903), (584, 905), (718, 0)],
  [(124, 323), (146, 327), (164, 331), (180, 335), (191, 343), (203, 347), (213, 351), (218, 353), (227, 359), (230, 363), (231, 365), (686, 0)],
  [(128, 325), (138, 329), (141, 345), (142, 349), (144, 355), (145, 357), (148, 367), (702, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(117, 323), (141, 327), (160, 331), (176, 335), (183, 343), (194, 347), (195, 351), (196, 353), (197, 359), (198, 363), (199, 365), (686, 0)],
  [(712, 815), (418, 783), (431, 787), (457, 801), (477, 825), (694, 0)],
  [(712, 815), (731, 345), (732, 811), (702, 812), (419, 783), (458, 801), (480, 825), (694, 0)],
  [(712, 815), (423, 783), (436, 787), (453, 797), (462, 801), (472, 807), (485, 821), (487, 825), (694, 0)],
  [(711, 579), (352, 561), (367, 565), (373, 569), (379, 573), (384, 575), (401, 585), (403, 589), (405, 593), (406, 597), (683, 0)],
  [(711, 579), (351, 561), (366, 565), (372, 569), (378, 573), (383, 575), (395, 585), (397, 589), (399, 593), (400, 597), (683, 0)],
  [(711, 579), (712, 815), (722, 559), (724, 587), (734, 823), (735, 583), (736, 581), (694, 786), (424, 795), (426, 799), (428, 803), (434, 819), (438, 827), (699, 0)],
  [(122, 323), (145, 327), (163, 331), (179, 335), (189, 343), (202, 347), (212, 351), (217, 353), (224, 359), (225, 363), (226, 365), (686, 0)],
  [(734, 823), (735, 583), (736, 581), (738, 357), (135, 325), (155, 329), (208, 349), (221, 355), (229, 367), (733, 0)],
  [(731, 345), (734, 823), (735, 583), (736, 581), (738, 357), (739, 359), (733, 366), (166, 331), (182, 335), (233, 363), (687, 0)],
  [(121, 323), (144, 327), (162, 331), (178, 335), (188, 343), (201, 347), (211, 351), (216, 353), (221, 359), (222, 363), (223, 365), (686, 0)],
  [(731, 345), (741, 355), (687, 342), (184, 347), (186, 351), (187, 353), (688, 0)],
  [(712, 815), (414, 783), (424, 787), (439, 797), (440, 801), (441, 807), (443, 821), (444, 825), (694, 0)],
  [(712, 815), (421, 783), (434, 787), (451, 797), (460, 801), (470, 807), (483, 821), (484, 825), (694, 0)],
  [(734, 823), (735, 583), (736, 581), (738, 357), (741, 355), (129, 325), (149, 329), (161, 349), (166, 367), (743, 795), (744, 819), (733, 0)],
  [(110, 323), (128, 327), (129, 331), (130, 335), (131, 343), (132, 347), (133, 351), (134, 353), (135, 359), (136, 363), (137, 365), (686, 0)],
  [(413, 783), (425, 797), (427, 801), (430, 807), (435, 821), (437, 825), (737, 0)],
  [(734, 823), (735, 583), (736, 581), (738, 357), (741, 355), (746, 325), (150, 329), (177, 349), (182, 367), (743, 795), (744, 819), (747, 787), (733, 0)],
  [(731, 345), (741, 355), (746, 325), (743, 795), (744, 819), (747, 787), (748, 335), (739, 359), (687, 362), (156, 329), (209, 349), (740, 0)],
  [(731, 345), (749, 342), (175, 335), (184, 347), (186, 351), (187, 353), (190, 359), (192, 363), (688, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(747, 787), (750, 330), (159, 343), (745, 0)],
  [(747, 787), (751, 806), (417, 783), (456, 801), (463, 805), (468, 811), (469, 813), (473, 825), (703, 0)],
  [(729, 361), (738, 357), (741, 355), (746, 325), (493, 875), (510, 879), (528, 883), (547, 897), (548, 899), (550, 903), (551, 905), (554, 911), (555, 915), (709, 0)],
  [(729, 361), (738, 357), (741, 355), (746, 325), (753, 893), (709, 896), (706, 916), (564, 0)],
  [(506, 877), (525, 881), (544, 891), (561, 895), (574, 901), (588, 907), (590, 909), (592, 915), (594, 919), (708, 0)],
  [(114, 323), (139, 327), (158, 331), (167, 335), (168, 343), (169, 347), (170, 351), (171, 353), (172, 359), (173, 363), (174, 365), (686, 0)],
  [(505, 877), (524, 881), (542, 891), (559, 895), (572, 901), (576, 907), (577, 909), (579, 915), (581, 919), (708, 0)],
  [(497, 875), (516, 879), (536, 883), (553, 893), (567, 899), (577, 903), (583, 905), (590, 911), (591, 917), (706, 0)],
  [(712, 815), (758, 909), (507, 877), (526, 881), (545, 891), (562, 895), (575, 901), (589, 907), (596, 919), (694, 796), (446, 805), (448, 811), (449, 813), (451, 819), (708, 0)],
  [(496, 875), (515, 879), (535, 883), (552, 893), (566, 899), (576, 903), (582, 905), (588, 911), (589, 917), (706, 0)],
  [(735, 583), (736, 581), (349, 561), (364, 565), (370, 569), (376, 573), (386, 589), (388, 593), (389, 597), (682, 0)],
  [(711, 579), (715, 591), (716, 563), (722, 559), (724, 587), (735, 583), (736, 581), (760, 907), (761, 575), (543, 891), (560, 895), (585, 915), (587, 919), (693, 0)],
  [(711, 579), (715, 591), (716, 563), (722, 559), (724, 587), (735, 583), (736, 581), (760, 907), (761, 575), (762, 905), (706, 878), (509, 891), (511, 895), (518, 915), (520, 919), (693, 0)],
  [(758, 909), (760, 907), (761, 575), (737, 796), (744, 819), (747, 787), (446, 805), (448, 811), (449, 813), (708, 0)],
  [(734, 823), (761, 575), (743, 795), (744, 819), (747, 787), (751, 326), (140, 343), (730, 0)],
  [(735, 583), (736, 581), (761, 575), (30, 239), (33, 263), (726, 0)],
  [(12, 231), (27, 235), (46, 239), (57, 245), (71, 249), (85, 255), (92, 259), (98, 261), (105, 267), (108, 273), (684, 0)],
  [(22, 235), (39, 239), (684, 0)],
  [(735, 583), (736, 581), (761, 575), (767, 271), (684, 234), (768, 251), (25, 263), (726, 0)],
  [(721, 275), (723, 265), (767, 271), (425, 787), (446, 805), (448, 811), (449, 813), (451, 819), (695, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(735, 583), (736, 581), (761, 575), (416, 783), (446, 797), (455, 801), (465, 819), (467, 825), (727, 0)],
  [(10, 231), (25, 235), (44, 239), (55, 245), (69, 249), (82, 255), (89, 259), (95, 261), (101, 267), (102, 273), (684, 0)],
  [(14, 235), (15, 239), (18, 267), (684, 0)],
  [(712, 815), (419, 783), (432, 787), (449, 797), (458, 801), (469, 807), (479, 821), (480, 825), (694, 0)],
  [(761, 575), (771, 805), (774, 813), (737, 806), (747, 787), (468, 811), (703, 0)],
  [(721, 275), (723, 265), (761, 575), (767, 271), (771, 805), (772, 263), (774, 813), (768, 251), (769, 238), (773, 233), (775, 820), (744, 819), (747, 787), (766, 237), (37, 247), (41, 257), (476, 811), (695, 0)],
  [(721, 275), (723, 265), (761, 575), (767, 271), (771, 805), (772, 263), (774, 813), (773, 233), (775, 820), (776, 266), (744, 819), (747, 787), (476, 811), (34, 237), (62, 247), (75, 251), (88, 257), (695, 0)],
  [(767, 271), (772, 263), (8, 231), (24, 235), (42, 239), (53, 245), (67, 249), (78, 253), (80, 255), (91, 267), (93, 273), (685, 0)],
  [(721, 275), (723, 265), (735, 583), (736, 581), (761, 575), (767, 271), (771, 805), (772, 263), (774, 813), (778, 259), (744, 819), (747, 787), (766, 237), (726, 238), (15, 233), (37, 247), (41, 257), (43, 261), (695, 810), (770, 797), (418, 783), (457, 801), (477, 825), (776, 0)],
  [(721, 275), (723, 265), (761, 575), (767, 271), (771, 805), (772, 263), (774, 813), (778, 259), (779, 266), (744, 819), (747, 787), (18, 233), (34, 237), (62, 247), (88, 257), (97, 261), (695, 810), (770, 797), (418, 783), (457, 801), (477, 825), (777, 0)],
  [(734, 823), (735, 583), (736, 581), (761, 575), (442, 795), (448, 797), (468, 807), (475, 819), (476, 821), (732, 0)],
  [(731, 345), (236, 415), (246, 417), (255, 421), (256, 425), (257, 429), (258, 439), (259, 441), (260, 447), (261, 449), (262, 453), (263, 459), (692, 0)],
  [(243, 415), (261, 419), (277, 423), (291, 427), (303, 431), (311, 437), (323, 443), (327, 445), (332, 451), (333, 455), (691, 0)],
  [(761, 575), (119, 323), (143, 327), (214, 365), (752, 0)],
  [(731, 345), (761, 575), (783, 449), (784, 351), (752, 364), (165, 331), (181, 335), (204, 347), (219, 353), (228, 359), (232, 363), (690, 0)],
  [(731, 345), (783, 449), (784, 351), (785, 322), (113, 331), (115, 335), (120, 353), (123, 359), (125, 363), (692, 0)],
  [(778, 259), (5, 231), (22, 235), (39, 239), (50, 245), (64, 249), (73, 255), (74, 261), (75, 267), (76, 273), (684, 0)],
  [(244, 415), (262, 419), (278, 423), (292, 427), (304, 431), (312, 437), (324, 443), (328, 445), (334, 451), (336, 455), (691, 0)],
  [(239, 415), (257, 419), (273, 423), (287, 427), (294, 431), (295, 437), (296, 443), (297, 445), (298, 451), (299, 455), (691, 0)],
  [(700, 436), (306, 439), (308, 443), (309, 445), (313, 459), (704, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(787, 251), (3, 231), (36, 245), (38, 249), (40, 255), (47, 273), (780, 0)],
  [(731, 345), (738, 357), (741, 355), (746, 325), (756, 333), (767, 271), (778, 259), (791, 239), (111, 323), (138, 329), (140, 343), (142, 349), (147, 365), (148, 367), (701, 0)],
  [(127, 323), (148, 327), (166, 331), (182, 335), (193, 343), (205, 347), (215, 351), (220, 353), (229, 359), (233, 363), (234, 365), (686, 0)],
  [(731, 345), (738, 357), (741, 355), (746, 325), (756, 333), (767, 271), (778, 259), (791, 239), (793, 367), (150, 329), (175, 343), (177, 349), (701, 0)],
  [(112, 323), (138, 327), (149, 331), (150, 335), (151, 343), (152, 347), (153, 351), (154, 353), (155, 359), (156, 363), (157, 365), (686, 0)],
  [(787, 251), (1, 231), (19, 245), (21, 249), (23, 255), (28, 273), (780, 0)],
  [(731, 345), (738, 357), (741, 355), (746, 325), (756, 333), (767, 271), (778, 259), (791, 239), (793, 367), (795, 329), (796, 235), (125, 323), (192, 343), (209, 349), (232, 365), (701, 0)],
  [(118, 323), (142, 327), (161, 331), (177, 335), (185, 343), (200, 347), (206, 351), (207, 353), (208, 359), (209, 363), (210, 365), (686, 0)],
  [(787, 251), (9, 231), (54, 245), (68, 249), (81, 255), (99, 273), (780, 0)],
  [(731, 345), (738, 357), (741, 355), (746, 325), (756, 333), (767, 271), (778, 259), (791, 239), (793, 367), (795, 329), (796, 235), (798, 349), (799, 261), (701, 342), (792, 327), (159, 331), (190, 359), (742, 0)],
  [(767, 271), (772, 263), (787, 251), (791, 239), (796, 235), (6, 231), (51, 245), (61, 247), (65, 249), (77, 253), (84, 267), (86, 273), (697, 0)],
  [(796, 235), (799, 261), (801, 255), (794, 335), (797, 363), (800, 0)],
  [(731, 345), (783, 449), (788, 453), (789, 429), (254, 417), (271, 421), (286, 425), (321, 441), (331, 447), (337, 459), (690, 0)],
  [(237, 415), (255, 419), (264, 423), (265, 427), (266, 431), (267, 437), (268, 443), (269, 445), (270, 451), (271, 455), (691, 0)],
  [(238, 415), (256, 419), (272, 423), (280, 427), (281, 431), (282, 437), (283, 443), (284, 445), (285, 451), (286, 455), (691, 0)],
  [(235, 415), (246, 419), (247, 423), (248, 427), (249, 431), (250, 437), (251, 443), (252, 445), (253, 451), (254, 455), (691, 0)],
  [(504, 877), (523, 881), (541, 891), (558, 895), (565, 901), (569, 915), (571, 919), (764, 0)],
  [(758, 909), (760, 907), (761, 575), (771, 805), (774, 813), (781, 811), (807, 899), (744, 819), (747, 787), (713, 883), (755, 911), (757, 903), (759, 917), (763, 874), (488, 877), (490, 881), (492, 891), (494, 895), (495, 901), (501, 919), (708, 0)],
  [(499, 875), (518, 879), (537, 883), (555, 893), (569, 899), (579, 903), (585, 905), (592, 911), (595, 917), (706, 0)],
  [(241, 415), (259, 419), (275, 423), (289, 427), (301, 431), (307, 437), (318, 443), (319, 445), (320, 451), (321, 455), (691, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(809, 915), (415, 783), (445, 801), (447, 807), (452, 821), (454, 825), (808, 0)],
  [(242, 415), (260, 419), (276, 423), (290, 427), (302, 431), (310, 437), (322, 443), (326, 445), (330, 451), (331, 455), (691, 0)],
  [(771, 805), (774, 813), (781, 811), (417, 783), (430, 787), (447, 797), (456, 801), (471, 821), (473, 825), (703, 0)],
  [(774, 813), (781, 811), (111, 323), (147, 365), (765, 0)],
  [(240, 415), (258, 419), (274, 423), (288, 427), (300, 431), (306, 437), (314, 443), (315, 445), (316, 451), (317, 455), (691, 0)],
  [(788, 453), (789, 429), (804, 421), (805, 425), (806, 417), (810, 441), (812, 447), (815, 439), (814, 327), (786, 0)],
  [(758, 909), (760, 907), (771, 805), (774, 813), (781, 811), (809, 915), (415, 783), (425, 787), (445, 801), (447, 807), (451, 819), (452, 821), (454, 825), (811, 892), (503, 877), (522, 881), (540, 891), (546, 895), (549, 901), (557, 919), (708, 0)],
  [(817, 797), (816, 458), (263, 419), (279, 423), (293, 427), (305, 431), (313, 437), (325, 443), (329, 445), (335, 451), (337, 455), (691, 0)],
  [(756, 333), (761, 575), (788, 453), (789, 429), (793, 367), (795, 329), (798, 349), (804, 421), (805, 425), (806, 417), (809, 915), (810, 441), (812, 447), (817, 797), (818, 414), (744, 819), (814, 327), (245, 459), (713, 883), (785, 322), (116, 343), (126, 365), (753, 893), (763, 916), (519, 879), (586, 905), (754, 0)],
  [(614, 971), (630, 975), (644, 979), (651, 983), (657, 989), (673, 999), (677, 1003), (679, 1007), (707, 0)],
  [(820, 1011), (606, 971), (615, 975), (616, 979), (617, 983), (618, 991), (619, 997), (620, 999), (621, 1003), (622, 1007), (681, 0)],
  [(495, 875), (513, 879), (532, 883), (549, 893), (565, 899), (572, 903), (573, 905), (574, 911), (575, 917), (706, 0)],
  [(820, 1011), (597, 971), (598, 975), (599, 979), (600, 983), (601, 991), (602, 997), (603, 999), (604, 1003), (605, 1007), (681, 0)],
  [(492, 875), (509, 879), (527, 883), (540, 893), (541, 899), (542, 903), (543, 905), (544, 911), (545, 917), (706, 0)],
  [(489, 875), (508, 883), (510, 893), (512, 899), (514, 903), (517, 911), (519, 917), (763, 0)],
  [(820, 1011), (613, 971), (629, 975), (643, 979), (650, 983), (661, 991), (669, 997), (672, 999), (676, 1003), (678, 1007), (681, 0)],
  [(820, 1011), (607, 971), (623, 975), (631, 979), (632, 983), (633, 991), (634, 997), (635, 999), (636, 1003), (637, 1007), (681, 0)],
  [(820, 1011), (612, 971), (628, 975), (642, 979), (649, 983), (659, 991), (667, 997), (671, 999), (674, 1003), (675, 1007), (681, 0)],
  [(721, 275), (723, 265), (761, 575), (767, 271), (771, 805), (772, 263), (774, 813), (781, 811), (787, 251), (801, 255), (817, 797), (17, 233), (32, 237), (59, 247), (66, 257), (744, 819), (747, 787), (710, 0)],
  [(721, 275), (723, 265), (761, 575), (767, 271), (771, 805), (772, 263), (774, 813), (778, 259), (781, 811), (787, 251), (799, 261), (801, 255), (817, 797), (829, 249), (744, 819), (747, 787), (710, 236), (720, 231), (31, 245), (35, 273), (777, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(787, 251), (801, 255), (4, 231), (49, 245), (59, 249), (63, 273), (780, 0)],
  [(738, 357), (741, 355), (746, 325), (756, 333), (767, 271), (778, 259), (791, 239), (793, 367), (795, 329), (796, 235), (798, 349), (799, 261), (801, 255), (116, 343), (126, 365), (696, 0)],
  [(731, 345), (783, 449), (787, 251), (788, 453), (789, 429), (796, 235), (799, 261), (801, 255), (804, 421), (805, 425), (806, 417), (810, 441), (812, 447), (780, 272), (79, 253), (106, 267), (792, 327), (797, 363), (832, 323), (802, 364), (165, 331), (181, 335), (204, 347), (214, 351), (219, 353), (228, 359), (690, 458), (782, 419), (803, 455), (245, 415), (279, 423), (293, 427), (305, 431), (335, 451), (790, 0)],
  [(788, 453), (789, 429), (804, 421), (805, 425), (806, 417), (810, 441), (812, 447), (817, 797), (126, 323), (147, 327), (165, 331), (181, 335), (204, 347), (214, 351), (219, 353), (228, 359), (232, 363), (785, 458), (782, 419), (803, 455), (245, 415), (279, 423), (293, 427), (305, 431), (335, 451), (790, 0)],
  [(756, 333), (761, 575), (774, 813), (781, 811), (793, 367), (795, 329), (798, 349), (817, 797), (834, 365), (752, 326), (765, 806), (140, 343), (813, 892), (753, 0)],
  [(735, 583), (736, 581), (756, 333), (760, 907), (761, 575), (793, 367), (795, 329), (798, 349), (809, 915), (820, 1011), (821, 973), (822, 901), (823, 969), (824, 891), (825, 879), (826, 1005), (827, 977), (828, 1001), (834, 365), (835, 322), (744, 819), (116, 343), (713, 883), (753, 893), (689, 910), (498, 875), (561, 895), (568, 899), (594, 919), (728, 0)],
  [(500, 875), (556, 893), (570, 899), (580, 903), (593, 911), (813, 807), (819, 0)],
  [(609, 971), (625, 975), (639, 979), (646, 983), (652, 989), (658, 999), (660, 1003), (662, 1007), (707, 0)],
  [(838, 991), (645, 989), (647, 995), (648, 997), (837, 917), (836, 0)],
  [(611, 971), (627, 975), (641, 979), (648, 983), (653, 989), (666, 999), (668, 1003), (670, 1007), (707, 0)],
  [(820, 1011), (838, 991), (840, 997), (610, 971), (626, 975), (640, 979), (647, 983), (663, 999), (664, 1003), (665, 1007), (681, 0)],
  [(838, 991), (840, 997), (841, 995), (837, 917), (836, 0)],
  [(721, 275), (723, 265), (767, 271), (771, 805), (772, 263), (774, 813), (781, 811), (787, 251), (817, 797), (831, 247), (422, 783), (435, 787), (461, 801), (483, 819), (486, 825), (720, 231), (829, 249), (833, 244), (16, 233), (52, 257), (830, 0)],
  [(820, 1011), (838, 991), (840, 997), (843, 821), (839, 983), (842, 988), (608, 971), (624, 975), (638, 979), (654, 999), (655, 1003), (656, 1007), (681, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 771 then (if i < 731 then hintsAtPart0[i-711]?.getD [] else (if i < 751 then hintsAtPart1[i-731]?.getD [] else hintsAtPart2[i-751]?.getD [])) else (if i < 811 then (if i < 791 then hintsAtPart3[i-771]?.getD [] else hintsAtPart4[i-791]?.getD []) else (if i < 831 then hintsAtPart5[i-811]?.getD [] else hintsAtPart6[i-831]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (711+i)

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
theorem allSeedsChunk576 : (List.range' 576 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk592 : (List.range' 592 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk608 : (List.range' 608 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk624 : (List.range' 624 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk640 : (List.range' 640 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk656 : (List.range' 656 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk672 : (List.range' 672 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk688 : (List.range' 688 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk704 : (List.range' 704 7).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 711) : testSeed i = true := by
  have partition : List.range 711 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 16) ++ (List.range' 624 16) ++ (List.range' 640 16) ++ (List.range' 656 16) ++ (List.range' 672 16) ++ (List.range' 688 16) ++ (List.range' 704 7) := by decide +kernel
  have all : (List.range 711).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576, allSeedsChunk592, allSeedsChunk608, allSeedsChunk624, allSeedsChunk640, allSeedsChunk656, allSeedsChunk672, allSeedsChunk688, allSeedsChunk704]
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
theorem allRupChunk120 : (List.range' 120 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk132 : (List.range' 132 2).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 134) : testRup i = true := by
  have partition : List.range 134 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 2) := by decide +kernel
  have all : (List.range 134).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 711 844 allSeeds
  · intro j lo hi
    have check := allRup (j-711) (by omega)
    have e : 711+(j-711) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30676_aux

theorem PEqualNP.Outside.L_lib_30676 :
    let N : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [4, 17], [5, 18], [6, 19], [7, 20], [8, 9], [9, 10], [10, 21], [0, 22], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [0, 10], [0, 1]]
    ∀ M : List (List ℕ), M.length = 23 →
      (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 14 ∧ q 0 = 16 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30676_aux.verified M hM
