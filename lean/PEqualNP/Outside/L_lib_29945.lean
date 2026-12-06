import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29945_aux
def base : List (List ℕ) := [[3, 9], [4, 10], [7, 8], [1, 4], [5, 11], [12, 13], [0, 2], [0, 3, 8], [0, 3], [1, 3], [4, 5], [5, 6], [2, 6, 13], [2, 6]]
def n : ℕ := 14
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
  [89, 103],
  [89, 105],
  [95, 103],
  [95, 105],
  [95, 107],
  [95, 111],
  [97, 103],
  [97, 105],
  [97, 107],
  [97, 111],
  [101, 103],
  [101, 105],
  [103, 105],
  [103, 107],
  [103, 109],
  [103, 111],
  [105, 107],
  [105, 109],
  [105, 111],
  [107, 109]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [107, 111],
  [109, 111],
  [113, 115],
  [113, 125],
  [113, 131],
  [113, 133],
  [115, 117],
  [115, 125],
  [115, 129],
  [115, 137],
  [115, 139],
  [117, 125],
  [117, 131],
  [117, 133],
  [119, 125],
  [119, 131],
  [119, 133],
  [125, 127],
  [125, 129],
  [125, 131]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [125, 133],
  [125, 137],
  [125, 139],
  [127, 131],
  [127, 133],
  [129, 131],
  [129, 133],
  [131, 133],
  [131, 137],
  [131, 139],
  [133, 137],
  [133, 139],
  [137, 139],
  [175, 179],
  [175, 183],
  [175, 187],
  [175, 189],
  [175, 193],
  [177, 179],
  [177, 183]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [177, 187],
  [177, 189],
  [177, 193],
  [179, 183],
  [179, 185],
  [179, 187],
  [179, 189],
  [179, 191],
  [179, 195],
  [183, 185],
  [183, 187],
  [183, 189],
  [183, 191],
  [183, 193],
  [183, 195],
  [185, 187],
  [185, 189],
  [185, 193],
  [187, 189],
  [187, 191]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [187, 193],
  [187, 195],
  [189, 191],
  [189, 193],
  [189, 195],
  [191, 193],
  [193, 195],
  [233, 235],
  [233, 239],
  [233, 243],
  [233, 245],
  [233, 251],
  [235, 237],
  [235, 247],
  [237, 239],
  [237, 243],
  [237, 245],
  [237, 251],
  [239, 247],
  [239, 251]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [243, 247],
  [243, 249],
  [245, 247],
  [247, 251],
  [249, 251],
  [257, 261],
  [257, 263],
  [257, 265],
  [257, 267],
  [257, 269],
  [257, 273],
  [257, 275],
  [257, 277],
  [257, 279],
  [261, 263],
  [261, 265],
  [261, 267],
  [261, 273],
  [261, 279],
  [263, 265]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [263, 267],
  [263, 269],
  [263, 273],
  [263, 275],
  [263, 277],
  [263, 279],
  [265, 267],
  [265, 273],
  [267, 269],
  [267, 273],
  [267, 275],
  [267, 277],
  [267, 279],
  [269, 273],
  [273, 275],
  [273, 277],
  [273, 279],
  [275, 279],
  [277, 279],
  [281, 283]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [283, 285],
  [283, 287],
  [283, 293],
  [283, 295],
  [283, 297],
  [283, 299],
  [283, 303],
  [283, 305],
  [283, 307],
  [285, 293],
  [285, 303],
  [285, 305],
  [285, 307],
  [287, 293],
  [287, 303],
  [287, 305],
  [287, 307],
  [293, 297],
  [293, 307],
  [295, 307]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [297, 303],
  [297, 305],
  [303, 307],
  [305, 307],
  [309, 311],
  [309, 327],
  [309, 329],
  [309, 333],
  [311, 313],
  [311, 323],
  [311, 325],
  [311, 327],
  [311, 329],
  [311, 333],
  [311, 335],
  [313, 327],
  [313, 329],
  [315, 327],
  [315, 329],
  [317, 329]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [323, 327],
  [323, 329],
  [323, 333],
  [325, 327],
  [325, 329],
  [327, 329],
  [327, 333],
  [327, 335],
  [329, 333],
  [329, 335],
  [333, 335],
  [365, 367],
  [365, 373],
  [365, 387],
  [367, 371],
  [367, 379],
  [367, 381],
  [367, 383],
  [367, 385],
  [367, 389]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [371, 373],
  [371, 381],
  [371, 385],
  [371, 387],
  [371, 389],
  [373, 379],
  [373, 381],
  [373, 383],
  [373, 385],
  [373, 389],
  [379, 381],
  [379, 387],
  [381, 385],
  [381, 387],
  [381, 389],
  [383, 387],
  [385, 387],
  [387, 389],
  [232, 236, 238, 246, 248],
  [256, 262, 266, 272, 278]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [94, 96, 102, 104, 106, 108, 174, 182, 184, 194],
  [96, 102, 104, 106, 108, 174, 178, 182, 184, 194],
  [114, 124, 130, 132, 138, 174, 176, 182, 184, 192],
  [174, 176, 182, 184, 186, 190, 194, 310, 328, 332],
  [96, 104, 106, 108, 174, 178, 182, 184, 186, 194],
  [174, 176, 182, 184, 190, 194, 310, 326, 328, 332],
  [112, 116, 124, 126, 130, 136, 138, 260, 268, 272],
  [102, 104, 112, 116, 118, 124, 126, 128, 136, 138],
  [114, 124, 130, 132, 136, 174, 176, 182, 184, 194],
  [182, 184, 186, 260, 262, 264, 272, 274, 276, 278],
  [256, 260, 262, 266, 272, 274, 276],
  [232, 236, 246, 250],
  [256, 260, 262, 264, 268, 272, 274, 276, 278],
  [88, 94, 96, 100, 104, 106, 108, 110, 238, 242],
  [102, 104, 106, 308, 312, 314, 322, 324, 332, 334],
  [178, 182, 186, 188, 192, 260, 264, 268, 274, 278],
  [112, 116, 124, 128, 130, 132, 136, 138, 260, 266],
  [178, 184, 186, 194, 260, 264, 266, 272, 274, 276],
  [96, 102, 106, 108, 174, 178, 182, 184, 188, 194],
  [174, 176, 182, 184, 190, 192, 310, 326, 328, 334]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [260, 272, 274, 308, 312, 322, 324, 326, 332, 334],
  [256, 260, 262, 268, 278, 282, 284, 286, 296, 306],
  [256, 260, 264, 268, 274, 366, 370, 372, 380, 386],
  [256, 260, 268, 274, 276, 308, 322, 326, 328, 334],
  [114, 116, 126, 128, 130, 132, 136, 232, 236, 250],
  [178, 184, 186, 188, 192, 260, 264, 266, 274, 278],
  [256, 260, 264, 266, 274, 276, 366, 370, 372, 378, 386, 388],
  [364, 370, 372, 378, 380, 382, 386, 388],
  [256, 260, 262, 266, 274, 276, 282, 284, 286, 294, 302, 304],
  [94, 96, 108, 174, 182, 184, 186, 188, 190, 194, 282, 292, 304, 310, 316, 332],
  [280, 284, 286, 292, 294, 296, 298, 302, 304, 306],
  [96, 102, 112, 116, 118, 126, 128, 132, 136, 138, 174, 178, 182, 184, 188, 190, 192, 194],
  [96, 102, 104, 112, 116, 118, 126, 128, 136, 138, 174, 178, 182, 184, 190, 192, 194],
  [88, 96, 100, 106, 108, 234, 238, 242, 244, 250, 366, 372, 380, 386, 388],
  [94, 106, 110, 282, 302, 306, 364, 370, 378, 380, 382, 384, 388],
  [187, 310, 332, 326, 328],
  [277],
  [183, 274, 278, 260, 264, 266],
  [95, 308, 312, 314, 322, 324, 332, 334],
  [385, 264, 268, 274, 256, 260]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [372, 386, 370, 380, 264, 268, 274, 256, 260],
  [305, 262, 268, 278, 256, 260],
  [175, 274, 278, 260, 264, 268],
  [111, 178, 174, 194, 182, 184],
  [373, 94, 302, 282, 306, 110, 106, 384, 370, 380],
  [94, 106, 282, 306, 110, 302, 370, 380, 264, 268, 274, 256, 260],
  [333, 268, 274, 256, 260],
  [177, 274, 278, 268, 260, 264],
  [311, 266, 268, 274, 278, 256, 260],
  [191, 274, 278, 260, 264, 268],
  [293, 262, 268, 278, 256, 260],
  [303, 262, 268, 278, 256, 260],
  [109, 308, 312, 334, 314, 322, 324, 332],
  [283],
  [179, 328, 310, 332],
  [195, 186, 182, 178, 260, 264, 268, 274, 278],
  [186, 328, 260, 264, 268, 274, 278, 182, 332, 310],
  [133, 272, 268, 260],
  [239],
  [232, 236, 132, 130, 114, 116, 136, 126, 128]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [125, 236, 108, 94, 132, 130, 136, 96, 138, 174, 178, 182, 184, 188, 190, 192, 194],
  [124, 184, 130, 136, 138, 260, 266, 174, 176, 182, 132, 192],
  [187, 178, 108, 132, 130, 136, 96, 138, 174, 94, 182, 184, 236, 190, 192, 125],
  [104, 186, 174, 108, 194, 182, 96, 178, 184, 112, 116, 118, 126, 128, 136, 138, 190, 192],
  [380, 306, 108, 96, 100, 242, 244, 250, 88, 106, 94, 302, 234, 110, 264, 268, 274, 256, 260],
  [381, 266, 264, 274, 256, 260],
  [186, 370, 274, 256, 260, 94, 266, 264, 268, 278, 178, 182, 184, 108, 96, 112, 116, 118, 126, 128, 136, 138, 192],
  [187, 184, 96, 108, 174, 178, 182, 94, 132, 136, 138, 190, 192, 130, 125],
  [307, 262, 274, 256, 260, 266],
  [237, 100, 108, 96, 380, 306, 88, 106, 94, 302, 110, 264, 268, 274, 256, 260],
  [184, 192, 96, 94, 264, 268, 274, 256, 260, 132, 130, 136, 266, 278, 178, 182, 138, 108],
  [192, 178, 182, 260, 264, 268, 274, 278, 96, 94, 256, 132, 130, 136, 266, 138, 108],
  [178, 94, 96, 182, 108, 268, 278, 256, 260, 264, 266, 274, 132, 130, 136, 138],
  [94, 96, 182, 108, 268, 278, 256, 260, 274, 264, 266, 132, 130, 136, 138],
  [329, 95],
  [96, 108, 182, 260, 264, 268, 274, 278, 256, 266, 132, 130, 136, 138],
  [327, 104, 106, 102],
  [328, 326, 310, 332, 260, 264, 268, 274, 278, 182],
  [97, 310, 332, 260, 264, 268, 274, 278, 182],
  [266, 264, 260, 268, 274, 278, 182, 256, 132, 130, 136, 138]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [264, 256, 268, 260, 274, 278, 182, 132, 130, 136, 138],
  [256, 274, 268, 260, 278, 182, 132, 130, 136, 138],
  [329, 274, 272, 260],
  [332, 326, 272, 260, 274, 264, 268, 278, 182],
  [186, 264, 260, 182, 268, 274, 278, 262, 272],
  [326, 187, 272, 260, 274, 264, 268, 278, 182],
  [274, 182, 132, 136, 138, 130, 260, 268, 278],
  [275],
  [125, 268, 278, 260, 182],
  [243],
  [103],
  [138, 136, 188, 178, 132, 96, 174, 182, 184, 190, 192, 194, 260, 268, 278],
  [136, 132, 174, 176, 182, 184, 194, 188, 178, 96, 190, 192, 260, 268, 278],
  [132, 174, 176, 182, 184, 192, 194, 188, 178, 96, 190, 260, 268, 278],
  [187, 96, 278, 260, 268],
  [246, 232, 236],
  [247, 108, 96, 100, 380, 372, 366, 88, 106, 386, 388],
  [133, 96, 268, 260, 278],
  [265],
  [272, 256, 262, 278]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [106, 302, 96, 94, 380, 306, 268, 260, 182, 278, 256, 312, 308, 314, 322, 324, 334],
  [138, 136, 104, 182, 132, 260, 268, 278],
  [195, 268, 278, 260],
  [185, 268, 278, 260],
  [136, 132, 182, 104, 260, 268, 278],
  [256, 262, 278],
  [262, 278],
  [278],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD []))) else (if i < 240 then (if i < 200 then (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD []) else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD [])) else (if i < 280 then (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []) else (if i < 300 then rowsAtPart14[i-280]?.getD [] else (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 5, 9),
  (1, 3, 5, 10),
  (1, 3, 5, 11),
  (1, 3, 5, 13),
  (1, 3, 6, 9),
  (1, 3, 6, 10),
  (1, 3, 6, 11),
  (1, 3, 6, 13),
  (1, 3, 8, 9),
  (1, 3, 8, 10),
  (1, 3, 9, 10),
  (1, 3, 9, 11),
  (1, 3, 9, 12),
  (1, 3, 9, 13),
  (1, 3, 10, 11),
  (1, 3, 10, 12),
  (1, 3, 10, 13),
  (1, 3, 11, 12)
]

def keysAtPart1 : Array (Key) := #[
  (1, 3, 11, 13),
  (1, 3, 12, 13),
  (1, 4, 0, 1),
  (1, 4, 0, 6),
  (1, 4, 0, 9),
  (1, 4, 0, 10),
  (1, 4, 1, 2),
  (1, 4, 1, 6),
  (1, 4, 1, 8),
  (1, 4, 1, 12),
  (1, 4, 1, 13),
  (1, 4, 2, 6),
  (1, 4, 2, 9),
  (1, 4, 2, 10),
  (1, 4, 3, 6),
  (1, 4, 3, 9),
  (1, 4, 3, 10),
  (1, 4, 6, 7),
  (1, 4, 6, 8),
  (1, 4, 6, 9)
]

def keysAtPart2 : Array (Key) := #[
  (1, 4, 6, 10),
  (1, 4, 6, 12),
  (1, 4, 6, 13),
  (1, 4, 7, 9),
  (1, 4, 7, 10),
  (1, 4, 8, 9),
  (1, 4, 8, 10),
  (1, 4, 9, 10),
  (1, 4, 9, 12),
  (1, 4, 9, 13),
  (1, 4, 10, 12),
  (1, 4, 10, 13),
  (1, 4, 12, 13),
  (1, 6, 3, 5),
  (1, 6, 3, 7),
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 3, 12),
  (1, 6, 4, 5),
  (1, 6, 4, 7)
]

def keysAtPart3 : Array (Key) := #[
  (1, 6, 4, 9),
  (1, 6, 4, 10),
  (1, 6, 4, 12),
  (1, 6, 5, 7),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 13),
  (1, 6, 7, 8),
  (1, 6, 7, 9),
  (1, 6, 7, 10),
  (1, 6, 7, 11),
  (1, 6, 7, 12),
  (1, 6, 7, 13),
  (1, 6, 8, 9),
  (1, 6, 8, 10),
  (1, 6, 8, 12),
  (1, 6, 9, 10),
  (1, 6, 9, 11)
]

def keysAtPart4 : Array (Key) := #[
  (1, 6, 9, 12),
  (1, 6, 9, 13),
  (1, 6, 10, 11),
  (1, 6, 10, 12),
  (1, 6, 10, 13),
  (1, 6, 11, 12),
  (1, 6, 12, 13),
  (1, 8, 4, 5),
  (1, 8, 4, 7),
  (1, 8, 4, 9),
  (1, 8, 4, 10),
  (1, 8, 4, 13),
  (1, 8, 5, 6),
  (1, 8, 5, 11),
  (1, 8, 6, 7),
  (1, 8, 6, 9),
  (1, 8, 6, 10),
  (1, 8, 6, 13),
  (1, 8, 7, 11),
  (1, 8, 7, 13)
]

def keysAtPart5 : Array (Key) := #[
  (1, 8, 9, 11),
  (1, 8, 9, 12),
  (1, 8, 10, 11),
  (1, 8, 11, 13),
  (1, 8, 12, 13),
  (1, 9, 2, 4),
  (1, 9, 2, 5),
  (1, 9, 2, 6),
  (1, 9, 2, 7),
  (1, 9, 2, 8),
  (1, 9, 2, 10),
  (1, 9, 2, 11),
  (1, 9, 2, 12),
  (1, 9, 2, 13),
  (1, 9, 4, 5),
  (1, 9, 4, 6),
  (1, 9, 4, 7),
  (1, 9, 4, 10),
  (1, 9, 4, 13),
  (1, 9, 5, 6)
]

def keysAtPart6 : Array (Key) := #[
  (1, 9, 5, 7),
  (1, 9, 5, 8),
  (1, 9, 5, 10),
  (1, 9, 5, 11),
  (1, 9, 5, 12),
  (1, 9, 5, 13),
  (1, 9, 6, 7),
  (1, 9, 6, 10),
  (1, 9, 7, 8),
  (1, 9, 7, 10),
  (1, 9, 7, 11),
  (1, 9, 7, 12),
  (1, 9, 7, 13),
  (1, 9, 8, 10),
  (1, 9, 10, 11),
  (1, 9, 10, 12),
  (1, 9, 10, 13),
  (1, 9, 11, 13),
  (1, 9, 12, 13),
  (1, 10, 0, 1)
]

def keysAtPart7 : Array (Key) := #[
  (1, 10, 1, 2),
  (1, 10, 1, 3),
  (1, 10, 1, 6),
  (1, 10, 1, 7),
  (1, 10, 1, 8),
  (1, 10, 1, 9),
  (1, 10, 1, 11),
  (1, 10, 1, 12),
  (1, 10, 1, 13),
  (1, 10, 2, 6),
  (1, 10, 2, 11),
  (1, 10, 2, 12),
  (1, 10, 2, 13),
  (1, 10, 3, 6),
  (1, 10, 3, 11),
  (1, 10, 3, 12),
  (1, 10, 3, 13),
  (1, 10, 6, 8),
  (1, 10, 6, 13),
  (1, 10, 7, 13)
]

def keysAtPart8 : Array (Key) := #[
  (1, 10, 8, 11),
  (1, 10, 8, 12),
  (1, 10, 11, 13),
  (1, 10, 12, 13),
  (1, 11, 0, 1),
  (1, 11, 0, 9),
  (1, 11, 0, 10),
  (1, 11, 0, 12),
  (1, 11, 1, 2),
  (1, 11, 1, 7),
  (1, 11, 1, 8),
  (1, 11, 1, 9),
  (1, 11, 1, 10),
  (1, 11, 1, 12),
  (1, 11, 1, 13),
  (1, 11, 2, 9),
  (1, 11, 2, 10),
  (1, 11, 3, 9),
  (1, 11, 3, 10),
  (1, 11, 4, 10)
]

def keysAtPart9 : Array (Key) := #[
  (1, 11, 7, 9),
  (1, 11, 7, 10),
  (1, 11, 7, 12),
  (1, 11, 8, 9),
  (1, 11, 8, 10),
  (1, 11, 9, 10),
  (1, 11, 9, 12),
  (1, 11, 9, 13),
  (1, 11, 10, 12),
  (1, 11, 10, 13),
  (1, 11, 12, 13),
  (1, 13, 0, 1),
  (1, 13, 0, 4),
  (1, 13, 0, 11),
  (1, 13, 1, 3),
  (1, 13, 1, 7),
  (1, 13, 1, 8),
  (1, 13, 1, 9),
  (1, 13, 1, 10),
  (1, 13, 1, 12)
]

def keysAtPart10 : Array (Key) := #[
  (1, 13, 3, 4),
  (1, 13, 3, 8),
  (1, 13, 3, 10),
  (1, 13, 3, 11),
  (1, 13, 3, 12),
  (1, 13, 4, 7),
  (1, 13, 4, 8),
  (1, 13, 4, 9),
  (1, 13, 4, 10),
  (1, 13, 4, 12),
  (1, 13, 7, 8),
  (1, 13, 7, 11),
  (1, 13, 8, 10),
  (1, 13, 8, 11),
  (1, 13, 8, 12),
  (1, 13, 9, 11),
  (1, 13, 10, 11),
  (1, 13, 11, 12),
  (2, 6361, 0, 0),
  (2, 6993, 0, 0)
]

def keysAtPart11 : Array (Key) := #[
  (2, 8589, 0, 0),
  (2, 8621, 0, 0),
  (2, 4509, 0, 0),
  (2, 11165, 0, 0),
  (2, 9133, 0, 0),
  (2, 10653, 0, 0),
  (2, 15077, 0, 0),
  (2, 14829, 0, 0),
  (2, 8605, 0, 0),
  (2, 901, 0, 0),
  (2, 9025, 0, 0),
  (2, 10329, 0, 0),
  (2, 641, 0, 0),
  (2, 649, 0, 0),
  (2, 12781, 0, 0),
  (2, 5797, 0, 0),
  (2, 16229, 0, 0),
  (2, 8997, 0, 0),
  (2, 9645, 0, 0),
  (2, 6557, 0, 0)
]

def keysAtPart12 : Array (Key) := #[
  (2, 13285, 0, 0),
  (2, 7873, 0, 0),
  (2, 13985, 0, 0),
  (2, 9953, 0, 0),
  (2, 8281, 0, 0),
  (2, 5925, 0, 0),
  (2, 10017, 0, 0),
  (2, 7133, 0, 0),
  (2, 10049, 0, 0),
  (2, 12173, 0, 0),
  (2, 15357, 0, 0),
  (2, 15789, 0, 0),
  (2, 14765, 0, 0),
  (2, 9897, 0, 0),
  (2, 6093, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(55, 175), (60, 177), (70, 183), (75, 185), (79, 191), (81, 195), (225, 0)],
  [(112, 257), (124, 263), (131, 267), (135, 273), (138, 279), (219, 0)],
  [(63, 179), (69, 185), (70, 187), (71, 189), (73, 193), (245, 0)],
  [(2, 103), (3, 105), (4, 107), (234, 0)],
  [(198, 367), (202, 371), (208, 373), (212, 381), (216, 387), (242, 0)],
  [(242, 366), (191, 365), (195, 379), (197, 383), (199, 389), (247, 0)],
  [(147, 283), (151, 285), (155, 287), (161, 297), (163, 307), (241, 0)],
  [(53, 179), (54, 183), (55, 187), (56, 189), (57, 193), (235, 0)],
  [(5, 95), (9, 97), (15, 103), (18, 105), (20, 107), (21, 109), (220, 0)],
  [(192, 365), (205, 379), (207, 383), (209, 389), (254, 0)],
  [(259, 385), (264, 373), (260, 386), (193, 365), (211, 379), (215, 383), (217, 389), (254, 0)],
  [(256, 277), (167, 309), (182, 323), (186, 327), (188, 329), (190, 335), (243, 0)],
  [(58, 179), (59, 183), (60, 187), (61, 189), (62, 193), (235, 0)],
  [(256, 277), (164, 309), (169, 323), (171, 327), (172, 329), (174, 335), (243, 0)],
  [(67, 179), (72, 183), (79, 187), (82, 189), (85, 193), (235, 0)],
  [(142, 283), (149, 285), (153, 287), (157, 297), (158, 307), (241, 0)],
  [(146, 283), (150, 285), (154, 287), (160, 297), (162, 307), (241, 0)],
  [(14, 103), (17, 105), (19, 107), (234, 0)],
  [(139, 281), (140, 285), (141, 287), (142, 293), (143, 295), (144, 297), (145, 299), (146, 303), (147, 305), (148, 307), (250, 0)],
  [(53, 175), (58, 177), (63, 183), (64, 185), (65, 187), (67, 191), (68, 195), (223, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(84, 189), (86, 193), (235, 0)],
  [(262, 175), (267, 177), (269, 191), (274, 179), (275, 195), (223, 184), (76, 189), (77, 193), (235, 0)],
  [(25, 113), (33, 117), (40, 125), (44, 127), (47, 131), (50, 137), (51, 139), (226, 0)],
  [(88, 233), (94, 237), (98, 247), (99, 251), (231, 0)],
  [(278, 239), (244, 250), (103, 247), (104, 249), (218, 0)],
  [(278, 239), (23, 113), (27, 115), (31, 117), (34, 119), (37, 127), (38, 129), (263, 111), (251, 102), (279, 232), (0, 89), (10, 101), (12, 105), (13, 107), (89, 243), (233, 0)],
  [(222, 114), (22, 113), (26, 117), (28, 129), (236, 0)],
  [(78, 189), (81, 195), (280, 0)],
  [(224, 106), (252, 102), (13, 0)],
  [(273, 283), (278, 239), (265, 370), (194, 367), (200, 373), (203, 387), (204, 389), (253, 0)],
  [(256, 277), (196, 367), (201, 371), (206, 373), (210, 379), (213, 387), (214, 389), (246, 0)],
  [(256, 277), (273, 283), (285, 381), (262, 175), (269, 191), (275, 195), (237, 272), (263, 111), (283, 104), (122, 263), (16, 107), (261, 305), (271, 303), (265, 306), (152, 285), (156, 287), (159, 295), (248, 0)],
  [(278, 239), (78, 189), (81, 195), (23, 113), (31, 117), (34, 119), (37, 127), (38, 129), (282, 236), (263, 111), (251, 102), (95, 243), (0, 89), (10, 101), (12, 105), (13, 107), (233, 0)],
  [(256, 277), (273, 283), (152, 285), (156, 287), (159, 295), (162, 303), (163, 305), (248, 0)],
  [(92, 235), (95, 243), (96, 245), (97, 251), (284, 0)],
  [(256, 277), (278, 239), (285, 381), (262, 175), (267, 177), (269, 191), (281, 124), (23, 113), (27, 115), (31, 117), (34, 119), (37, 127), (38, 129), (287, 187), (275, 195), (286, 370), (237, 272), (263, 111), (283, 104), (194, 367), (200, 373), (203, 387), (204, 389), (122, 263), (1, 89), (11, 101), (16, 107), (271, 303), (288, 307), (289, 237), (279, 232), (87, 235), (89, 243), (90, 245), (91, 251), (253, 0)],
  [(290, 184), (75, 187), (76, 189), (235, 0)],
  [(256, 277), (273, 283), (262, 175), (266, 333), (268, 311), (269, 191), (291, 192), (77, 185), (80, 187), (83, 189), (86, 195), (276, 328), (237, 272), (179, 317), (122, 263), (261, 305), (270, 293), (249, 0)],
  [(273, 283), (266, 333), (262, 175), (269, 191), (268, 311), (292, 178), (64, 185), (65, 187), (66, 189), (68, 195), (274, 328), (166, 309), (176, 313), (179, 317), (181, 323), (184, 325), (185, 327), (189, 335), (240, 272), (122, 263), (261, 305), (270, 293), (249, 0)],
  [(166, 309), (176, 313), (178, 315), (181, 323), (184, 325), (188, 333), (189, 335), (258, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(262, 175), (266, 333), (268, 311), (293, 94), (2, 103), (3, 105), (4, 107), (294, 329), (274, 179), (276, 186), (75, 185), (81, 195), (221, 0)],
  [(165, 309), (175, 313), (177, 315), (180, 323), (183, 325), (186, 333), (187, 335), (234, 0)],
  [(255, 187), (276, 0)],
  [(6, 103), (7, 105), (8, 107), (296, 327), (297, 328), (166, 309), (176, 313), (178, 315), (181, 323), (184, 325), (189, 335), (234, 0)],
  [(266, 333), (268, 311), (298, 97), (295, 108), (14, 103), (17, 105), (19, 107), (296, 327), (297, 328), (166, 309), (176, 313), (178, 315), (181, 323), (184, 325), (189, 335), (234, 0)],
  [(256, 277), (299, 266), (120, 263), (129, 273), (232, 0)],
  [(300, 264), (119, 263), (126, 267), (127, 273), (219, 0)],
  [(166, 309), (176, 313), (181, 323), (184, 325), (185, 327), (188, 333), (189, 335), (240, 0)],
  [(302, 329), (297, 310), (164, 309), (168, 313), (169, 323), (170, 325), (174, 335), (240, 0)],
  [(256, 277), (229, 184), (64, 179), (76, 189), (77, 193), (235, 0)],
  [(55, 175), (60, 177), (75, 185), (79, 191), (80, 193), (302, 329), (303, 332), (173, 311), (190, 335), (239, 0)],
  [(301, 256), (106, 263), (107, 265), (108, 267), (110, 273), (262, 175), (267, 177), (269, 191), (304, 186), (65, 179), (75, 185), (80, 193), (305, 326), (281, 124), (165, 309), (171, 311), (175, 313), (177, 315), (180, 323), (183, 325), (186, 333), (187, 335), (298, 97), (258, 95), (272, 109), (287, 0)],
  [(111, 257), (123, 263), (130, 267), (134, 273), (137, 279), (219, 0)],
  [(307, 275), (39, 131), (40, 133), (41, 137), (42, 139), (306, 0)],
  [(278, 239), (89, 233), (95, 237), (100, 247), (101, 249), (218, 0)],
  [(278, 239), (309, 243), (0, 89), (2, 95), (6, 97), (10, 101), (12, 105), (13, 107), (14, 109), (15, 111), (233, 0)],
  [(307, 275), (310, 103), (306, 130), (24, 113), (32, 117), (35, 119), (43, 127), (45, 129), (251, 0)],
  [(308, 125), (311, 138), (30, 115), (49, 131), (228, 0)],
  [(308, 125), (312, 136), (29, 115), (48, 131), (52, 139), (222, 0)],
  [(310, 103), (55, 175), (60, 177), (65, 179), (70, 183), (75, 185), (78, 189), (79, 191), (80, 193), (81, 195), (308, 125), (313, 132), (25, 113), (33, 117), (36, 119), (44, 127), (46, 129), (50, 137), (51, 139), (227, 104), (16, 107), (17, 109), (238, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(278, 239), (231, 250), (218, 248), (104, 0)],
  [(278, 239), (309, 243), (93, 235), (102, 245), (103, 251), (253, 0)],
  [(273, 283), (278, 239), (307, 275), (309, 243), (310, 103), (25, 113), (33, 117), (36, 119), (40, 125), (44, 127), (46, 129), (50, 137), (51, 139), (277, 272), (227, 104), (110, 257), (122, 263), (127, 265), (129, 267), (1, 89), (3, 95), (11, 101), (16, 107), (17, 109), (18, 111), (271, 303), (285, 381), (288, 307), (265, 370), (289, 237), (194, 367), (200, 373), (203, 387), (204, 389), (316, 247), (315, 232), (87, 235), (90, 245), (91, 251), (253, 0)],
  [(256, 277), (307, 275), (107, 257), (115, 261), (119, 263), (126, 267), (127, 273), (230, 0)],
  [(256, 277), (307, 275), (318, 265), (219, 266), (116, 261), (128, 269), (232, 0)],
  [(273, 283), (278, 239), (307, 275), (309, 243), (310, 103), (318, 265), (266, 333), (234, 104), (272, 109), (1, 89), (11, 101), (18, 111), (265, 370), (289, 237), (194, 367), (200, 373), (203, 387), (204, 389), (316, 247), (315, 232), (87, 235), (90, 245), (91, 251), (253, 0)],
  [(307, 275), (310, 103), (308, 125), (306, 130), (24, 113), (32, 117), (35, 119), (43, 127), (45, 129), (227, 0)],
  [(307, 275), (318, 265), (68, 179), (74, 183), (81, 187), (275, 0)],
  [(307, 275), (318, 265), (64, 179), (69, 183), (75, 187), (76, 189), (77, 193), (235, 0)],
  [(307, 275), (318, 265), (308, 125), (321, 138), (322, 195), (323, 185), (262, 175), (267, 177), (30, 115), (49, 131), (228, 0)],
  [(273, 283), (307, 275), (318, 265), (319, 272), (117, 261), (129, 267), (133, 269), (257, 183), (285, 381), (288, 307), (261, 305), (262, 175), (266, 333), (267, 177), (268, 311), (269, 191), (270, 293), (271, 303), (322, 195), (323, 185), (308, 125), (298, 97), (314, 187), (317, 133), (223, 328), (166, 309), (176, 313), (178, 315), (179, 317), (181, 323), (184, 325), (189, 335), (294, 95), (272, 109), (320, 106), (249, 188), (16, 105), (83, 193), (324, 136), (29, 115), (48, 131), (52, 139), (222, 0)],
  [(307, 275), (318, 265), (325, 256), (105, 261), (108, 267), (109, 269), (110, 273), (257, 183), (304, 186), (305, 326), (314, 96), (171, 311), (186, 333), (298, 0)],
  [(307, 275), (318, 265), (326, 262), (106, 257), (114, 261), (120, 267), (121, 269), (122, 273), (257, 183), (262, 175), (266, 333), (267, 177), (268, 311), (269, 191), (322, 195), (323, 185), (302, 329), (298, 97), (223, 186), (314, 0)],
  [(256, 277), (307, 275), (327, 278), (113, 257), (118, 261), (125, 263), (132, 267), (136, 273), (230, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 295 then (if i < 275 then hintsAtPart0[i-255]?.getD [] else hintsAtPart1[i-275]?.getD []) else (if i < 315 then hintsAtPart2[i-295]?.getD [] else hintsAtPart3[i-315]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (255+i)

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
theorem allSeedsChunk240 : (List.range' 240 15).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 255) : testSeed i = true := by
  have partition : List.range 255 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 15) := by decide +kernel
  have all : (List.range 255).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240]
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
theorem allRupChunk72 : (List.range' 72 2).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 74) : testRup i = true := by
  have partition : List.range 74 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 2) := by decide +kernel
  have all : (List.range 74).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 255 328 allSeeds
  · intro j lo hi
    have check := allRup (j-255) (by omega)
    have e : 255+(j-255) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29945_aux

theorem PEqualNP.Outside.L_lib_29945 :
    let N : List (List ℕ) := [[3, 9], [4, 10], [7, 8], [1, 4], [5, 11], [12, 13], [0, 2], [0, 3, 8], [0, 3], [1, 3], [4, 5], [5, 6], [2, 6, 13], [2, 6]]
    ∀ M : List (List ℕ), M.length = 14 →
      (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29945_aux.verified M hM
