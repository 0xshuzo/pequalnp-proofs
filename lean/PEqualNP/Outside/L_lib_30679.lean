import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30679_aux
def base : List (List ℕ) := [[18, 19], [12, 13], [1, 11, 21], [4, 14], [5, 15], [6, 16], [0, 17], [8, 9], [9, 20], [10, 11], [2, 21], [1, 3], [3, 4, 13], [3, 4], [4, 5], [5, 6], [0, 6], [0, 7], [7, 8, 19], [7, 8], [9, 10], [1, 11]]
def n : ℕ := 22
def s : ℕ := 0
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
  [133, 137],
  [133, 143],
  [133, 145],
  [133, 147],
  [133, 151],
  [133, 155],
  [133, 163],
  [133, 167],
  [133, 171],
  [135, 137],
  [135, 145],
  [135, 147],
  [135, 151],
  [135, 155],
  [135, 163],
  [135, 167],
  [135, 169],
  [137, 143],
  [137, 149],
  [137, 153]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [137, 155],
  [137, 157],
  [137, 165],
  [137, 171],
  [137, 173],
  [137, 175],
  [143, 145],
  [143, 147],
  [143, 151],
  [143, 153],
  [143, 155],
  [143, 157],
  [143, 163],
  [143, 167],
  [143, 169],
  [145, 147],
  [145, 149],
  [145, 153],
  [145, 159],
  [145, 165]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [145, 169],
  [145, 173],
  [145, 175],
  [147, 149],
  [147, 153],
  [147, 157],
  [147, 165],
  [147, 167],
  [147, 171],
  [147, 173],
  [147, 175],
  [149, 151],
  [149, 163],
  [149, 167],
  [149, 169],
  [151, 153],
  [151, 157],
  [151, 165],
  [151, 171],
  [151, 173]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [151, 175],
  [153, 155],
  [153, 163],
  [153, 167],
  [153, 171],
  [155, 159],
  [155, 165],
  [155, 171],
  [155, 175],
  [157, 169],
  [157, 171],
  [159, 163],
  [159, 167],
  [163, 165],
  [163, 169],
  [163, 173],
  [163, 175],
  [165, 167],
  [165, 169],
  [167, 169]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [167, 173],
  [167, 175],
  [169, 171],
  [169, 173],
  [169, 175],
  [221, 225],
  [221, 235],
  [221, 239],
  [221, 243],
  [221, 247],
  [221, 255],
  [221, 257],
  [221, 259],
  [223, 225],
  [223, 235],
  [223, 239],
  [223, 243],
  [223, 255],
  [223, 257],
  [223, 259]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [225, 229],
  [225, 237],
  [225, 239],
  [225, 247],
  [225, 251],
  [225, 263],
  [229, 235],
  [229, 239],
  [229, 243],
  [229, 255],
  [229, 257],
  [229, 259],
  [235, 237],
  [235, 241],
  [235, 245],
  [235, 247],
  [235, 251],
  [235, 255],
  [235, 259],
  [235, 261]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [235, 263],
  [237, 239],
  [237, 243],
  [237, 247],
  [237, 255],
  [237, 257],
  [237, 259],
  [239, 241],
  [239, 245],
  [239, 247],
  [239, 251],
  [239, 261],
  [239, 263],
  [241, 243],
  [241, 255],
  [241, 257],
  [241, 259],
  [243, 245],
  [243, 247],
  [243, 251]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [243, 261],
  [243, 263],
  [245, 255],
  [245, 257],
  [245, 259],
  [247, 255],
  [247, 257],
  [247, 259],
  [251, 255],
  [251, 257],
  [251, 259],
  [255, 257],
  [255, 261],
  [255, 263],
  [257, 259],
  [257, 261],
  [257, 263],
  [259, 261],
  [259, 263],
  [309, 311]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [309, 313],
  [309, 315],
  [309, 329],
  [309, 331],
  [309, 333],
  [309, 347],
  [309, 349],
  [309, 351],
  [311, 315],
  [311, 319],
  [311, 331],
  [311, 335],
  [311, 337],
  [311, 341],
  [313, 315],
  [313, 319],
  [313, 331],
  [313, 335],
  [313, 337],
  [313, 341]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [313, 347],
  [315, 319],
  [315, 329],
  [315, 331],
  [315, 333],
  [315, 337],
  [315, 341],
  [315, 345],
  [315, 347],
  [315, 349],
  [315, 351],
  [319, 329],
  [319, 331],
  [319, 333],
  [319, 347],
  [319, 349],
  [319, 351],
  [329, 331],
  [329, 335],
  [329, 337]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [329, 341],
  [329, 347],
  [331, 333],
  [331, 335],
  [331, 337],
  [331, 341],
  [331, 345],
  [331, 347],
  [331, 349],
  [331, 351],
  [333, 335],
  [333, 337],
  [333, 341],
  [335, 345],
  [335, 349],
  [335, 351],
  [337, 347],
  [337, 349],
  [337, 351],
  [341, 347]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [341, 349],
  [341, 351],
  [345, 347],
  [347, 349],
  [397, 399],
  [397, 401],
  [397, 403],
  [397, 405],
  [397, 409],
  [397, 411],
  [397, 421],
  [397, 423],
  [397, 427],
  [397, 431],
  [397, 433],
  [397, 439],
  [399, 403],
  [399, 407],
  [399, 413],
  [399, 425]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [399, 429],
  [399, 435],
  [399, 437],
  [399, 439],
  [401, 403],
  [401, 407],
  [401, 413],
  [401, 425],
  [401, 429],
  [401, 433],
  [401, 435],
  [401, 437],
  [401, 439],
  [403, 405],
  [403, 407],
  [403, 409],
  [403, 411],
  [403, 413],
  [403, 421],
  [403, 425]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [403, 427],
  [403, 429],
  [403, 431],
  [403, 433],
  [403, 435],
  [403, 437],
  [403, 439],
  [405, 407],
  [405, 413],
  [405, 425],
  [405, 429],
  [405, 435],
  [405, 437],
  [405, 439],
  [407, 409],
  [407, 411],
  [407, 421],
  [407, 423],
  [407, 427],
  [407, 431]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [407, 433],
  [407, 439],
  [409, 413],
  [409, 425],
  [409, 429],
  [409, 435],
  [409, 437],
  [411, 413],
  [411, 425],
  [411, 429],
  [411, 435],
  [411, 437],
  [413, 421],
  [413, 423],
  [413, 427],
  [413, 431],
  [413, 433],
  [413, 439],
  [421, 423],
  [421, 425]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [421, 429],
  [421, 435],
  [421, 437],
  [421, 439],
  [423, 425],
  [423, 429],
  [423, 435],
  [423, 437],
  [423, 439],
  [425, 427],
  [425, 431],
  [425, 433],
  [425, 439],
  [427, 429],
  [427, 435],
  [427, 437],
  [427, 439],
  [429, 431],
  [429, 433],
  [429, 439]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [431, 435],
  [431, 437],
  [431, 439],
  [433, 435],
  [433, 437],
  [433, 439],
  [435, 439],
  [437, 439],
  [443, 459],
  [443, 463],
  [449, 459],
  [449, 463],
  [453, 459],
  [453, 463],
  [455, 459],
  [455, 463],
  [459, 463],
  [459, 465],
  [459, 467],
  [459, 471]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [459, 475],
  [463, 465],
  [463, 471],
  [463, 475],
  [463, 479],
  [485, 489],
  [485, 493],
  [485, 495],
  [485, 499],
  [485, 501],
  [485, 505],
  [485, 509],
  [485, 511],
  [485, 513],
  [485, 515],
  [485, 517],
  [485, 519],
  [485, 525],
  [485, 527],
  [489, 501]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [489, 505],
  [489, 513],
  [489, 517],
  [489, 521],
  [489, 525],
  [489, 527],
  [493, 499],
  [493, 501],
  [493, 505],
  [493, 513],
  [493, 517],
  [493, 519],
  [493, 521],
  [493, 523],
  [493, 525],
  [493, 527],
  [495, 499],
  [495, 501],
  [495, 505],
  [495, 511]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [495, 513],
  [495, 517],
  [495, 519],
  [495, 521],
  [495, 523],
  [495, 525],
  [495, 527],
  [497, 501],
  [497, 505],
  [497, 513],
  [497, 517],
  [497, 521],
  [497, 525],
  [497, 527],
  [499, 501],
  [499, 505],
  [499, 509],
  [499, 511],
  [499, 513],
  [499, 517]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [499, 521],
  [499, 525],
  [499, 527],
  [501, 503],
  [501, 505],
  [501, 509],
  [501, 511],
  [501, 513],
  [501, 515],
  [501, 517],
  [501, 519],
  [501, 521],
  [501, 525],
  [501, 527],
  [503, 505],
  [503, 517],
  [503, 525],
  [503, 527],
  [505, 509],
  [505, 511]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [505, 513],
  [505, 515],
  [505, 517],
  [505, 519],
  [505, 521],
  [505, 523],
  [505, 525],
  [505, 527],
  [509, 511],
  [509, 513],
  [509, 517],
  [509, 519],
  [509, 521],
  [509, 523],
  [509, 525],
  [509, 527],
  [511, 513],
  [511, 517],
  [511, 519],
  [511, 521]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [511, 523],
  [511, 525],
  [511, 527],
  [513, 515],
  [513, 517],
  [513, 519],
  [513, 521],
  [513, 523],
  [513, 525],
  [513, 527],
  [515, 517],
  [515, 521],
  [515, 525],
  [515, 527],
  [517, 519],
  [517, 521],
  [517, 525],
  [517, 527],
  [519, 521],
  [519, 525]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [519, 527],
  [521, 523],
  [521, 525],
  [521, 527],
  [523, 525],
  [523, 527],
  [525, 527],
  [617, 621],
  [617, 629],
  [617, 631],
  [617, 635],
  [617, 639],
  [617, 641],
  [617, 643],
  [617, 647],
  [617, 651],
  [619, 621],
  [619, 629],
  [619, 631],
  [619, 635]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [619, 639],
  [619, 641],
  [619, 643],
  [619, 647],
  [619, 651],
  [621, 633],
  [621, 637],
  [621, 649],
  [621, 653],
  [621, 655],
  [621, 657],
  [621, 659],
  [629, 633],
  [629, 637],
  [629, 641],
  [629, 649],
  [629, 655],
  [629, 657],
  [629, 659],
  [631, 633]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [631, 637],
  [631, 641],
  [631, 649],
  [631, 655],
  [631, 657],
  [631, 659],
  [633, 635],
  [633, 639],
  [633, 641],
  [633, 643],
  [633, 647],
  [633, 651],
  [635, 637],
  [635, 649],
  [635, 655],
  [635, 657],
  [635, 659],
  [637, 639],
  [637, 641],
  [637, 643]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [637, 647],
  [637, 651],
  [639, 641],
  [639, 649],
  [639, 655],
  [639, 657],
  [639, 659],
  [641, 643],
  [641, 647],
  [641, 649],
  [641, 651],
  [641, 653],
  [641, 655],
  [641, 657],
  [641, 659],
  [643, 649],
  [643, 655],
  [643, 657],
  [643, 659],
  [647, 649]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [647, 655],
  [647, 657],
  [647, 659],
  [649, 651],
  [651, 655],
  [651, 657],
  [651, 659],
  [707, 719],
  [707, 723],
  [707, 727],
  [707, 739],
  [707, 741],
  [707, 743],
  [713, 719],
  [713, 723],
  [713, 727],
  [713, 739],
  [713, 741],
  [713, 743],
  [719, 721]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [719, 725],
  [719, 727],
  [719, 731],
  [719, 735],
  [719, 745],
  [719, 747],
  [721, 723],
  [721, 727],
  [721, 739],
  [721, 741],
  [721, 743],
  [723, 725],
  [723, 727],
  [723, 731],
  [723, 735],
  [723, 739],
  [723, 745],
  [723, 747],
  [725, 727],
  [725, 739]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [725, 741],
  [725, 743],
  [727, 729],
  [727, 731],
  [727, 735],
  [727, 739],
  [727, 741],
  [727, 745],
  [727, 747],
  [729, 739],
  [729, 743],
  [731, 739],
  [731, 741],
  [735, 739],
  [735, 741],
  [735, 743],
  [739, 741],
  [739, 743],
  [739, 745],
  [739, 747]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [741, 743],
  [741, 745],
  [741, 747],
  [743, 745],
  [743, 747],
  [484, 492, 494, 500, 504, 508, 510, 512, 516, 520, 524, 526],
  [312, 328, 330, 346, 348, 350, 484, 492, 494, 496, 498, 508, 510, 512, 514, 516, 518, 520],
  [308, 318, 336, 340, 346, 348, 398, 400, 402, 404, 408, 410, 420, 422, 426, 430, 432, 438],
  [396, 402, 406, 412, 424, 428, 434, 436, 438],
  [396, 402, 406, 412, 422, 424, 428, 432, 436, 438],
  [484, 492, 494, 496, 500, 504, 508, 510, 512, 514, 516, 518, 522, 524, 526],
  [308, 314, 318, 330, 334, 336, 340, 346],
  [132, 142, 144, 146, 158, 162, 164, 166, 168, 310, 312, 314, 328, 330, 332, 346, 348, 350],
  [132, 134, 142, 144, 146, 148, 150, 152, 156, 162, 164, 166, 168, 170, 172, 174],
  [132, 134, 142, 144, 148, 152, 156, 162, 164, 166, 170, 172, 174],
  [224, 234, 238, 242, 254, 258, 484, 492, 494, 500, 504, 508, 510, 512, 514, 520, 524, 526],
  [706, 712, 718, 720, 722, 724, 728, 730, 734, 738, 740, 742, 744, 746],
  [706, 712, 720, 724, 730, 734, 738, 742, 744, 746],
  [616, 618, 632, 636, 640, 648, 654, 656, 658],
  [220, 222, 228, 236, 240, 244, 246, 250, 254, 258, 260, 262]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [132, 134, 142, 148, 152, 158, 164, 168, 172, 174],
  [706, 712, 720, 724, 728, 734, 738, 740, 744, 746],
  [308, 314, 318, 334, 336, 340, 344, 398, 400, 404, 408, 410, 420, 426, 430, 434, 436, 438],
  [308, 318, 330, 336, 340, 344, 346, 488, 492, 496, 498, 504, 508, 510, 514, 518, 524, 526],
  [396, 402, 406, 412, 422, 424, 428, 432, 436, 442, 448, 452, 454, 458, 464, 470, 474, 478],
  [132, 134, 142, 144, 146, 150, 158, 162, 164, 166, 168, 174, 400, 402, 412, 420, 434, 436],
  [706, 712, 720, 724, 728, 730, 734, 740, 744, 746],
  [136, 142, 144, 146, 150, 154, 162, 166, 170, 484, 500, 504, 508, 510, 516, 520, 524, 526],
  [220, 222, 228, 236, 240, 244, 246, 250, 256, 260, 262],
  [484, 494, 500, 504, 510, 512, 516, 520, 522, 524, 526],
  [396, 406, 412, 428, 432, 434, 436, 438, 488, 492, 496, 498, 502, 508, 510, 512, 514, 518],
  [220, 222, 228, 234, 238, 246, 250, 254, 256, 258, 262, 400, 402, 406, 412, 420, 424, 436],
  [484, 494, 500, 504, 508, 512, 516, 520, 522, 524, 526],
  [308, 314, 318, 330, 336, 340, 344],
  [400, 436, 484, 492, 494, 496, 498, 500, 502, 508, 510, 512, 514, 516, 518, 520, 522, 526],
  [220, 234, 236, 238, 242, 254, 256, 258, 488, 492, 494, 504, 508, 510, 512, 514, 524, 526],
  [400, 412, 434, 436, 484, 492, 494, 496, 498, 502, 508, 510, 512, 514, 516, 518, 520, 526],
  [458, 462, 484, 492, 494, 496, 498, 500, 504, 508, 510, 512, 514, 516, 518, 520, 522, 524],
  [308, 314, 318, 328, 336, 340, 344, 346, 348, 442, 448, 452, 454, 462, 464, 466, 470, 474],
  [136, 144, 146, 150, 154, 156, 162, 166, 484, 494, 500, 504, 510, 516, 520, 522, 524, 526]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [484, 500, 504, 510, 512, 516, 520, 522, 524, 526, 620, 628, 630, 634, 638, 640, 646, 650],
  [616, 618, 632, 636, 642, 648, 652, 654, 656, 658],
  [488, 492, 494, 500, 504, 508, 510, 512, 514, 516, 524, 526, 718, 722, 726, 738, 740, 742],
  [337, 312, 330, 348, 350, 484, 492, 494, 496, 498, 508, 510, 512, 514, 516, 518, 520],
  [313],
  [329, 314, 308, 318, 330, 336, 346],
  [340, 314, 308, 318, 330, 336, 346],
  [499, 520, 484, 508, 494, 492, 512, 516, 510],
  [505, 328, 346, 484, 492, 494, 330, 348, 508, 510, 512, 350, 516, 518, 520],
  [497, 504, 484, 508, 494, 492, 512, 516, 520, 510],
  [309, 520, 484, 508, 494, 492, 512, 516, 510, 330, 346, 518],
  [349],
  [524, 318, 308, 330, 340, 336, 346, 492, 496, 504, 508, 510, 526, 484, 494, 512, 516, 520],
  [318, 526, 330, 484, 492, 494, 496, 508, 510, 512, 328, 516, 520, 308, 340, 336, 504, 346],
  [525, 350, 330, 484, 492, 494, 496, 508, 510, 512, 328, 516, 346, 520],
  [526, 336, 330, 484, 492, 494, 496, 508, 510, 512, 328, 516, 520, 504, 308, 340, 346],
  [336, 328, 340, 330, 346, 484, 492, 494, 496, 508, 510, 512, 308, 516, 520, 504],
  [515, 524, 484, 508, 494, 492, 512, 516, 520, 504, 510],
  [328, 340, 484, 508, 494, 492, 512, 516, 520, 504, 330, 496, 346, 510, 308],
  [329]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [519],
  [346, 330, 508, 494, 512, 516, 492, 520, 504, 484, 510, 514],
  [330, 504, 494, 512, 516, 492, 520, 508, 484, 510, 514],
  [437, 346, 308, 340, 336, 318],
  [421, 432, 436, 438, 488, 492, 496, 498, 502, 508, 510, 512, 514],
  [435, 420, 308, 340, 336, 318, 400, 402, 408, 410, 346, 432, 438],
  [432, 410, 308, 340, 336, 318, 400, 402, 408, 346, 438, 484, 492, 494, 496, 502, 508, 510, 512, 514, 516, 520, 526, 488],
  [411, 438, 436, 488, 492, 496, 498, 502, 508, 510, 512, 514],
  [400, 402, 484, 492, 494, 496, 502, 508, 510, 512, 514, 516, 520, 526, 308, 340, 336, 318, 432, 434, 346, 438, 488],
  [401, 432, 436, 434, 438, 488, 492, 496, 498, 502, 508, 510, 512, 514],
  [432, 434, 492, 494, 496, 502, 508, 510, 512, 514, 516, 520, 526, 308, 340, 336, 318, 484, 346, 438, 488],
  [434, 438, 492, 494, 496, 502, 508, 510, 512, 514, 516, 520, 526, 308, 340, 336, 318, 346, 484, 488],
  [438, 502, 340, 336, 318, 346, 492, 494, 496, 308, 508, 510, 512, 514, 516, 520, 526, 484, 488],
  [526, 504, 492, 494, 508, 510, 512, 516, 520, 484, 524],
  [743],
  [499],
  [503, 520, 484, 508, 494, 492, 512, 516, 510],
  [504, 436, 492, 494, 526, 400, 508, 510, 512, 484, 516, 520],
  [436, 400, 492, 494, 526, 484, 508, 510, 512, 516, 520],
  [337, 514, 492, 494, 496, 508, 510, 512, 484, 516, 520]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [347],
  [401],
  [405],
  [407, 402, 336, 318, 438, 410, 340, 308],
  [399],
  [631],
  [643],
  [333],
  [651],
  [311],
  [629],
  [351],
  [647],
  [525, 526, 436, 484, 510, 512, 516, 520],
  [495, 524, 510, 516, 484, 512, 520, 526, 634, 620, 638, 640],
  [425, 308, 336, 318, 340],
  [431],
  [429, 336, 318, 340, 308, 314, 334, 344],
  [435, 308, 340, 336, 318],
  [427]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [413, 420, 318, 340, 308, 410, 438, 336, 408, 402],
  [420, 408, 318, 340, 308, 410, 438, 336, 402, 428, 436],
  [421, 406, 402, 428, 438, 424, 434, 436],
  [410, 340, 402, 428, 438, 318, 436, 308, 336],
  [340, 318, 402, 428, 438, 436, 308, 336],
  [247, 504, 488, 492, 494, 508, 510, 512, 514, 524, 526],
  [251, 504, 526, 524, 484, 492, 494, 500, 508, 510, 512, 514, 520],
  [257],
  [263, 236, 504, 254, 220, 258, 488, 492, 494, 234, 508, 510, 512, 514, 524, 526],
  [236, 234, 254, 220, 258, 488, 492, 494, 504, 508, 510, 512, 514, 524, 526, 228, 250, 244, 246, 240, 222],
  [520, 484, 224, 254, 258, 238, 492, 494, 242, 234, 508, 510, 512, 514, 504, 524, 526, 330],
  [727],
  [741],
  [516, 504, 508, 492, 510, 512, 494, 524, 526, 514, 722, 488, 718, 738],
  [242, 504, 484, 254, 258, 238, 492, 494, 500, 234, 508, 510, 512, 514, 520, 524, 526, 220, 488],
  [504, 524, 234, 258, 220, 492, 488, 494, 508, 510, 512, 514, 254, 526, 228, 250, 246, 222, 238, 722, 718, 738],
  [505, 494, 492, 526, 508, 510, 512, 514, 402, 488],
  [520, 484, 526, 492, 494, 508, 510, 512, 514, 516, 402, 488],
  [484, 516, 510, 526, 508, 492, 512, 494, 514, 402, 488],
  [331, 437]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [723],
  [739],
  [239, 228, 234, 258, 220, 492, 488, 494, 508, 510, 512, 514, 524, 526, 254, 250, 504],
  [228, 220, 254, 258, 492, 494, 524, 234, 508, 510, 512, 514, 526, 504, 488, 718],
  [229, 234, 254, 258, 492, 494, 520, 484, 508, 510, 512, 514, 504, 524, 526, 330],
  [234, 258, 254, 492, 494, 508, 510, 512, 514, 504, 524, 526, 330, 488, 718],
  [235],
  [719],
  [489, 524, 510, 526, 508, 492, 504, 512, 494, 514],
  [259],
  [525, 494, 526, 508, 492, 512, 510, 514],
  [403, 502, 488, 492, 496, 508, 510, 512, 514],
  [639],
  [225, 246, 406, 412, 220, 436, 228, 238, 254, 402, 420, 424],
  [255],
  [402, 164, 144, 166, 158, 132, 134, 142, 150, 162, 174, 146, 168, 436, 318, 336, 428, 340, 308],
  [403, 336, 340, 308, 314, 334, 318, 344],
  [511],
  [225, 412, 424, 406, 436, 420, 402],
  [485]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [492, 508, 526, 516, 524, 512, 504, 494],
  [508, 524, 526, 504, 494, 516, 512],
  [524, 516, 526, 504, 494, 512],
  [516, 494, 512, 526, 504, 436],
  [238, 246, 512, 526, 494, 500, 492, 508, 504, 514, 520, 524, 224],
  [494, 504, 526, 512, 436],
  [641],
  [633, 520, 526, 512, 516, 524, 500, 522, 504],
  [634, 652, 526, 616, 512, 495],
  [635],
  [495, 524, 526, 520, 516, 512, 616],
  [525],
  [517],
  [494, 526, 512],
  [526, 512],
  [458, 512],
  [512],
  [336, 318, 340, 330, 308],
  [163],
  [133]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [153],
  [330, 168, 166, 142, 146, 164, 158, 144],
  [150, 136, 166, 144, 146, 170, 142, 174, 158, 168, 164],
  [169],
  [155, 164, 142, 170, 166, 150, 144, 146],
  [164, 150, 142, 170, 166, 144, 146],
  [150, 170, 166, 144, 146, 142],
  [170, 146, 166, 142, 144],
  [146, 144, 166, 142],
  [147],
  [145],
  [142],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 380 then (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])))) else (if i < 280 then (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []))) else (if i < 320 then (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD []) else (if i < 340 then rowsAtPart16[i-320]?.getD [] else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []))))) else (if i < 580 then (if i < 480 then (if i < 420 then (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD []) else (if i < 440 then rowsAtPart21[i-420]?.getD [] else (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []))) else (if i < 520 then (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD []) else (if i < 540 then rowsAtPart26[i-520]?.getD [] else (if i < 560 then rowsAtPart27[i-540]?.getD [] else rowsAtPart28[i-560]?.getD [])))) else (if i < 680 then (if i < 620 then (if i < 600 then rowsAtPart29[i-580]?.getD [] else rowsAtPart30[i-600]?.getD []) else (if i < 640 then rowsAtPart31[i-620]?.getD [] else (if i < 660 then rowsAtPart32[i-640]?.getD [] else rowsAtPart33[i-660]?.getD []))) else (if i < 720 then (if i < 700 then rowsAtPart34[i-680]?.getD [] else rowsAtPart35[i-700]?.getD []) else (if i < 740 then rowsAtPart36[i-720]?.getD [] else (if i < 760 then rowsAtPart37[i-740]?.getD [] else rowsAtPart38[i-760]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 3, 0, 2),
  (1, 3, 0, 5),
  (1, 3, 0, 6),
  (1, 3, 0, 7),
  (1, 3, 0, 9),
  (1, 3, 0, 11),
  (1, 3, 0, 15),
  (1, 3, 0, 17),
  (1, 3, 0, 19),
  (1, 3, 1, 2),
  (1, 3, 1, 6),
  (1, 3, 1, 7),
  (1, 3, 1, 9),
  (1, 3, 1, 11),
  (1, 3, 1, 15),
  (1, 3, 1, 17),
  (1, 3, 1, 18),
  (1, 3, 2, 5),
  (1, 3, 2, 8),
  (1, 3, 2, 10)
]

def keysAtPart1 : Array (Key) := #[
  (1, 3, 2, 11),
  (1, 3, 2, 12),
  (1, 3, 2, 16),
  (1, 3, 2, 19),
  (1, 3, 2, 20),
  (1, 3, 2, 21),
  (1, 3, 5, 6),
  (1, 3, 5, 7),
  (1, 3, 5, 9),
  (1, 3, 5, 10),
  (1, 3, 5, 11),
  (1, 3, 5, 12),
  (1, 3, 5, 15),
  (1, 3, 5, 17),
  (1, 3, 5, 18),
  (1, 3, 6, 7),
  (1, 3, 6, 8),
  (1, 3, 6, 10),
  (1, 3, 6, 13),
  (1, 3, 6, 16)
]

def keysAtPart2 : Array (Key) := #[
  (1, 3, 6, 18),
  (1, 3, 6, 20),
  (1, 3, 6, 21),
  (1, 3, 7, 8),
  (1, 3, 7, 10),
  (1, 3, 7, 12),
  (1, 3, 7, 16),
  (1, 3, 7, 17),
  (1, 3, 7, 19),
  (1, 3, 7, 20),
  (1, 3, 7, 21),
  (1, 3, 8, 9),
  (1, 3, 8, 15),
  (1, 3, 8, 17),
  (1, 3, 8, 18),
  (1, 3, 9, 10),
  (1, 3, 9, 12),
  (1, 3, 9, 16),
  (1, 3, 9, 19),
  (1, 3, 9, 20)
]

def keysAtPart3 : Array (Key) := #[
  (1, 3, 9, 21),
  (1, 3, 10, 11),
  (1, 3, 10, 15),
  (1, 3, 10, 17),
  (1, 3, 10, 19),
  (1, 3, 11, 13),
  (1, 3, 11, 16),
  (1, 3, 11, 19),
  (1, 3, 11, 21),
  (1, 3, 12, 18),
  (1, 3, 12, 19),
  (1, 3, 13, 15),
  (1, 3, 13, 17),
  (1, 3, 15, 16),
  (1, 3, 15, 18),
  (1, 3, 15, 20),
  (1, 3, 15, 21),
  (1, 3, 16, 17),
  (1, 3, 16, 18),
  (1, 3, 17, 18)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 17, 20),
  (1, 3, 17, 21),
  (1, 3, 18, 19),
  (1, 3, 18, 20),
  (1, 3, 18, 21),
  (1, 5, 0, 2),
  (1, 5, 0, 7),
  (1, 5, 0, 9),
  (1, 5, 0, 11),
  (1, 5, 0, 13),
  (1, 5, 0, 17),
  (1, 5, 0, 18),
  (1, 5, 0, 19),
  (1, 5, 1, 2),
  (1, 5, 1, 7),
  (1, 5, 1, 9),
  (1, 5, 1, 11),
  (1, 5, 1, 17),
  (1, 5, 1, 18),
  (1, 5, 1, 19)
]

def keysAtPart5 : Array (Key) := #[
  (1, 5, 2, 4),
  (1, 5, 2, 8),
  (1, 5, 2, 9),
  (1, 5, 2, 13),
  (1, 5, 2, 15),
  (1, 5, 2, 21),
  (1, 5, 4, 7),
  (1, 5, 4, 9),
  (1, 5, 4, 11),
  (1, 5, 4, 17),
  (1, 5, 4, 18),
  (1, 5, 4, 19),
  (1, 5, 7, 8),
  (1, 5, 7, 10),
  (1, 5, 7, 12),
  (1, 5, 7, 13),
  (1, 5, 7, 15),
  (1, 5, 7, 17),
  (1, 5, 7, 19),
  (1, 5, 7, 20)
]

def keysAtPart6 : Array (Key) := #[
  (1, 5, 7, 21),
  (1, 5, 8, 9),
  (1, 5, 8, 11),
  (1, 5, 8, 13),
  (1, 5, 8, 17),
  (1, 5, 8, 18),
  (1, 5, 8, 19),
  (1, 5, 9, 10),
  (1, 5, 9, 12),
  (1, 5, 9, 13),
  (1, 5, 9, 15),
  (1, 5, 9, 20),
  (1, 5, 9, 21),
  (1, 5, 10, 11),
  (1, 5, 10, 17),
  (1, 5, 10, 18),
  (1, 5, 10, 19),
  (1, 5, 11, 12),
  (1, 5, 11, 13),
  (1, 5, 11, 15)
]

def keysAtPart7 : Array (Key) := #[
  (1, 5, 11, 20),
  (1, 5, 11, 21),
  (1, 5, 12, 17),
  (1, 5, 12, 18),
  (1, 5, 12, 19),
  (1, 5, 13, 17),
  (1, 5, 13, 18),
  (1, 5, 13, 19),
  (1, 5, 15, 17),
  (1, 5, 15, 18),
  (1, 5, 15, 19),
  (1, 5, 17, 18),
  (1, 5, 17, 20),
  (1, 5, 17, 21),
  (1, 5, 18, 19),
  (1, 5, 18, 20),
  (1, 5, 18, 21),
  (1, 5, 19, 20),
  (1, 5, 19, 21),
  (1, 7, 0, 1)
]

def keysAtPart8 : Array (Key) := #[
  (1, 7, 0, 2),
  (1, 7, 0, 3),
  (1, 7, 0, 10),
  (1, 7, 0, 11),
  (1, 7, 0, 12),
  (1, 7, 0, 19),
  (1, 7, 0, 20),
  (1, 7, 0, 21),
  (1, 7, 1, 3),
  (1, 7, 1, 5),
  (1, 7, 1, 11),
  (1, 7, 1, 13),
  (1, 7, 1, 14),
  (1, 7, 1, 16),
  (1, 7, 2, 3),
  (1, 7, 2, 5),
  (1, 7, 2, 11),
  (1, 7, 2, 13),
  (1, 7, 2, 14),
  (1, 7, 2, 16)
]

def keysAtPart9 : Array (Key) := #[
  (1, 7, 2, 19),
  (1, 7, 3, 5),
  (1, 7, 3, 10),
  (1, 7, 3, 11),
  (1, 7, 3, 12),
  (1, 7, 3, 14),
  (1, 7, 3, 16),
  (1, 7, 3, 18),
  (1, 7, 3, 19),
  (1, 7, 3, 20),
  (1, 7, 3, 21),
  (1, 7, 5, 10),
  (1, 7, 5, 11),
  (1, 7, 5, 12),
  (1, 7, 5, 19),
  (1, 7, 5, 20),
  (1, 7, 5, 21),
  (1, 7, 10, 11),
  (1, 7, 10, 13),
  (1, 7, 10, 14)
]

def keysAtPart10 : Array (Key) := #[
  (1, 7, 10, 16),
  (1, 7, 10, 19),
  (1, 7, 11, 12),
  (1, 7, 11, 13),
  (1, 7, 11, 14),
  (1, 7, 11, 16),
  (1, 7, 11, 18),
  (1, 7, 11, 19),
  (1, 7, 11, 20),
  (1, 7, 11, 21),
  (1, 7, 12, 13),
  (1, 7, 12, 14),
  (1, 7, 12, 16),
  (1, 7, 13, 18),
  (1, 7, 13, 20),
  (1, 7, 13, 21),
  (1, 7, 14, 19),
  (1, 7, 14, 20),
  (1, 7, 14, 21),
  (1, 7, 16, 19)
]

def keysAtPart11 : Array (Key) := #[
  (1, 7, 16, 20),
  (1, 7, 16, 21),
  (1, 7, 18, 19),
  (1, 7, 19, 20),
  (1, 9, 0, 1),
  (1, 9, 0, 2),
  (1, 9, 0, 3),
  (1, 9, 0, 4),
  (1, 9, 0, 6),
  (1, 9, 0, 7),
  (1, 9, 0, 12),
  (1, 9, 0, 13),
  (1, 9, 0, 15),
  (1, 9, 0, 17),
  (1, 9, 0, 18),
  (1, 9, 0, 21),
  (1, 9, 1, 3),
  (1, 9, 1, 5),
  (1, 9, 1, 8),
  (1, 9, 1, 14)
]

def keysAtPart12 : Array (Key) := #[
  (1, 9, 1, 16),
  (1, 9, 1, 19),
  (1, 9, 1, 20),
  (1, 9, 1, 21),
  (1, 9, 2, 3),
  (1, 9, 2, 5),
  (1, 9, 2, 8),
  (1, 9, 2, 14),
  (1, 9, 2, 16),
  (1, 9, 2, 18),
  (1, 9, 2, 19),
  (1, 9, 2, 20),
  (1, 9, 2, 21),
  (1, 9, 3, 4),
  (1, 9, 3, 5),
  (1, 9, 3, 6),
  (1, 9, 3, 7),
  (1, 9, 3, 8),
  (1, 9, 3, 12),
  (1, 9, 3, 14)
]

def keysAtPart13 : Array (Key) := #[
  (1, 9, 3, 15),
  (1, 9, 3, 16),
  (1, 9, 3, 17),
  (1, 9, 3, 18),
  (1, 9, 3, 19),
  (1, 9, 3, 20),
  (1, 9, 3, 21),
  (1, 9, 4, 5),
  (1, 9, 4, 8),
  (1, 9, 4, 14),
  (1, 9, 4, 16),
  (1, 9, 4, 19),
  (1, 9, 4, 20),
  (1, 9, 4, 21),
  (1, 9, 5, 6),
  (1, 9, 5, 7),
  (1, 9, 5, 12),
  (1, 9, 5, 13),
  (1, 9, 5, 15),
  (1, 9, 5, 17)
]

def keysAtPart14 : Array (Key) := #[
  (1, 9, 5, 18),
  (1, 9, 5, 21),
  (1, 9, 6, 8),
  (1, 9, 6, 14),
  (1, 9, 6, 16),
  (1, 9, 6, 19),
  (1, 9, 6, 20),
  (1, 9, 7, 8),
  (1, 9, 7, 14),
  (1, 9, 7, 16),
  (1, 9, 7, 19),
  (1, 9, 7, 20),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 8, 15),
  (1, 9, 8, 17),
  (1, 9, 8, 18),
  (1, 9, 8, 21),
  (1, 9, 12, 13),
  (1, 9, 12, 14)
]

def keysAtPart15 : Array (Key) := #[
  (1, 9, 12, 16),
  (1, 9, 12, 19),
  (1, 9, 12, 20),
  (1, 9, 12, 21),
  (1, 9, 13, 14),
  (1, 9, 13, 16),
  (1, 9, 13, 19),
  (1, 9, 13, 20),
  (1, 9, 13, 21),
  (1, 9, 14, 15),
  (1, 9, 14, 17),
  (1, 9, 14, 18),
  (1, 9, 14, 21),
  (1, 9, 15, 16),
  (1, 9, 15, 19),
  (1, 9, 15, 20),
  (1, 9, 15, 21),
  (1, 9, 16, 17),
  (1, 9, 16, 18),
  (1, 9, 16, 21)
]

def keysAtPart16 : Array (Key) := #[
  (1, 9, 17, 19),
  (1, 9, 17, 20),
  (1, 9, 17, 21),
  (1, 9, 18, 19),
  (1, 9, 18, 20),
  (1, 9, 18, 21),
  (1, 9, 19, 21),
  (1, 9, 20, 21),
  (1, 10, 1, 9),
  (1, 10, 1, 11),
  (1, 10, 4, 9),
  (1, 10, 4, 11),
  (1, 10, 6, 9),
  (1, 10, 6, 11),
  (1, 10, 7, 9),
  (1, 10, 7, 11),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 9, 15)
]

def keysAtPart17 : Array (Key) := #[
  (1, 10, 9, 17),
  (1, 10, 11, 12),
  (1, 10, 11, 15),
  (1, 10, 11, 17),
  (1, 10, 11, 19),
  (1, 11, 0, 2),
  (1, 11, 0, 4),
  (1, 11, 0, 5),
  (1, 11, 0, 7),
  (1, 11, 0, 8),
  (1, 11, 0, 10),
  (1, 11, 0, 12),
  (1, 11, 0, 13),
  (1, 11, 0, 14),
  (1, 11, 0, 15),
  (1, 11, 0, 16),
  (1, 11, 0, 17),
  (1, 11, 0, 20),
  (1, 11, 0, 21),
  (1, 11, 2, 8)
]

def keysAtPart18 : Array (Key) := #[
  (1, 11, 2, 10),
  (1, 11, 2, 14),
  (1, 11, 2, 16),
  (1, 11, 2, 18),
  (1, 11, 2, 20),
  (1, 11, 2, 21),
  (1, 11, 4, 7),
  (1, 11, 4, 8),
  (1, 11, 4, 10),
  (1, 11, 4, 14),
  (1, 11, 4, 16),
  (1, 11, 4, 17),
  (1, 11, 4, 18),
  (1, 11, 4, 19),
  (1, 11, 4, 20),
  (1, 11, 4, 21),
  (1, 11, 5, 7),
  (1, 11, 5, 8),
  (1, 11, 5, 10),
  (1, 11, 5, 13)
]

def keysAtPart19 : Array (Key) := #[
  (1, 11, 5, 14),
  (1, 11, 5, 16),
  (1, 11, 5, 17),
  (1, 11, 5, 18),
  (1, 11, 5, 19),
  (1, 11, 5, 20),
  (1, 11, 5, 21),
  (1, 11, 6, 8),
  (1, 11, 6, 10),
  (1, 11, 6, 14),
  (1, 11, 6, 16),
  (1, 11, 6, 18),
  (1, 11, 6, 20),
  (1, 11, 6, 21),
  (1, 11, 7, 8),
  (1, 11, 7, 10),
  (1, 11, 7, 12),
  (1, 11, 7, 13),
  (1, 11, 7, 14),
  (1, 11, 7, 16)
]

def keysAtPart20 : Array (Key) := #[
  (1, 11, 7, 18),
  (1, 11, 7, 20),
  (1, 11, 7, 21),
  (1, 11, 8, 9),
  (1, 11, 8, 10),
  (1, 11, 8, 12),
  (1, 11, 8, 13),
  (1, 11, 8, 14),
  (1, 11, 8, 15),
  (1, 11, 8, 16),
  (1, 11, 8, 17),
  (1, 11, 8, 18),
  (1, 11, 8, 20),
  (1, 11, 8, 21),
  (1, 11, 9, 10),
  (1, 11, 9, 16),
  (1, 11, 9, 20),
  (1, 11, 9, 21),
  (1, 11, 10, 12),
  (1, 11, 10, 13)
]

def keysAtPart21 : Array (Key) := #[
  (1, 11, 10, 14),
  (1, 11, 10, 15),
  (1, 11, 10, 16),
  (1, 11, 10, 17),
  (1, 11, 10, 18),
  (1, 11, 10, 19),
  (1, 11, 10, 20),
  (1, 11, 10, 21),
  (1, 11, 12, 13),
  (1, 11, 12, 14),
  (1, 11, 12, 16),
  (1, 11, 12, 17),
  (1, 11, 12, 18),
  (1, 11, 12, 19),
  (1, 11, 12, 20),
  (1, 11, 12, 21),
  (1, 11, 13, 14),
  (1, 11, 13, 16),
  (1, 11, 13, 17),
  (1, 11, 13, 18)
]

def keysAtPart22 : Array (Key) := #[
  (1, 11, 13, 19),
  (1, 11, 13, 20),
  (1, 11, 13, 21),
  (1, 11, 14, 15),
  (1, 11, 14, 16),
  (1, 11, 14, 17),
  (1, 11, 14, 18),
  (1, 11, 14, 19),
  (1, 11, 14, 20),
  (1, 11, 14, 21),
  (1, 11, 15, 16),
  (1, 11, 15, 18),
  (1, 11, 15, 20),
  (1, 11, 15, 21),
  (1, 11, 16, 17),
  (1, 11, 16, 18),
  (1, 11, 16, 20),
  (1, 11, 16, 21),
  (1, 11, 17, 18),
  (1, 11, 17, 20)
]

def keysAtPart23 : Array (Key) := #[
  (1, 11, 17, 21),
  (1, 11, 18, 19),
  (1, 11, 18, 20),
  (1, 11, 18, 21),
  (1, 11, 19, 20),
  (1, 11, 19, 21),
  (1, 11, 20, 21),
  (1, 14, 0, 2),
  (1, 14, 0, 6),
  (1, 14, 0, 7),
  (1, 14, 0, 9),
  (1, 14, 0, 11),
  (1, 14, 0, 12),
  (1, 14, 0, 13),
  (1, 14, 0, 15),
  (1, 14, 0, 17),
  (1, 14, 1, 2),
  (1, 14, 1, 6),
  (1, 14, 1, 7),
  (1, 14, 1, 9)
]

def keysAtPart24 : Array (Key) := #[
  (1, 14, 1, 11),
  (1, 14, 1, 12),
  (1, 14, 1, 13),
  (1, 14, 1, 15),
  (1, 14, 1, 17),
  (1, 14, 2, 8),
  (1, 14, 2, 10),
  (1, 14, 2, 16),
  (1, 14, 2, 18),
  (1, 14, 2, 19),
  (1, 14, 2, 20),
  (1, 14, 2, 21),
  (1, 14, 6, 8),
  (1, 14, 6, 10),
  (1, 14, 6, 12),
  (1, 14, 6, 16),
  (1, 14, 6, 19),
  (1, 14, 6, 20),
  (1, 14, 6, 21),
  (1, 14, 7, 8)
]

def keysAtPart25 : Array (Key) := #[
  (1, 14, 7, 10),
  (1, 14, 7, 12),
  (1, 14, 7, 16),
  (1, 14, 7, 19),
  (1, 14, 7, 20),
  (1, 14, 7, 21),
  (1, 14, 8, 9),
  (1, 14, 8, 11),
  (1, 14, 8, 12),
  (1, 14, 8, 13),
  (1, 14, 8, 15),
  (1, 14, 8, 17),
  (1, 14, 9, 10),
  (1, 14, 9, 16),
  (1, 14, 9, 19),
  (1, 14, 9, 20),
  (1, 14, 9, 21),
  (1, 14, 10, 11),
  (1, 14, 10, 12),
  (1, 14, 10, 13)
]

def keysAtPart26 : Array (Key) := #[
  (1, 14, 10, 15),
  (1, 14, 10, 17),
  (1, 14, 11, 12),
  (1, 14, 11, 16),
  (1, 14, 11, 19),
  (1, 14, 11, 20),
  (1, 14, 11, 21),
  (1, 14, 12, 13),
  (1, 14, 12, 15),
  (1, 14, 12, 16),
  (1, 14, 12, 17),
  (1, 14, 12, 18),
  (1, 14, 12, 19),
  (1, 14, 12, 20),
  (1, 14, 12, 21),
  (1, 14, 13, 16),
  (1, 14, 13, 19),
  (1, 14, 13, 20),
  (1, 14, 13, 21),
  (1, 14, 15, 16)
]

def keysAtPart27 : Array (Key) := #[
  (1, 14, 15, 19),
  (1, 14, 15, 20),
  (1, 14, 15, 21),
  (1, 14, 16, 17),
  (1, 14, 17, 19),
  (1, 14, 17, 20),
  (1, 14, 17, 21),
  (1, 16, 1, 7),
  (1, 16, 1, 9),
  (1, 16, 1, 11),
  (1, 16, 1, 17),
  (1, 16, 1, 18),
  (1, 16, 1, 19),
  (1, 16, 4, 7),
  (1, 16, 4, 9),
  (1, 16, 4, 11),
  (1, 16, 4, 17),
  (1, 16, 4, 18),
  (1, 16, 4, 19),
  (1, 16, 7, 8)
]

def keysAtPart28 : Array (Key) := #[
  (1, 16, 7, 10),
  (1, 16, 7, 11),
  (1, 16, 7, 13),
  (1, 16, 7, 15),
  (1, 16, 7, 20),
  (1, 16, 7, 21),
  (1, 16, 8, 9),
  (1, 16, 8, 11),
  (1, 16, 8, 17),
  (1, 16, 8, 18),
  (1, 16, 8, 19),
  (1, 16, 9, 10),
  (1, 16, 9, 11),
  (1, 16, 9, 13),
  (1, 16, 9, 15),
  (1, 16, 9, 17),
  (1, 16, 9, 20),
  (1, 16, 9, 21),
  (1, 16, 10, 11),
  (1, 16, 10, 17)
]

def keysAtPart29 : Array (Key) := #[
  (1, 16, 10, 18),
  (1, 16, 10, 19),
  (1, 16, 11, 12),
  (1, 16, 11, 13),
  (1, 16, 11, 15),
  (1, 16, 11, 17),
  (1, 16, 11, 18),
  (1, 16, 11, 20),
  (1, 16, 11, 21),
  (1, 16, 12, 17),
  (1, 16, 12, 19),
  (1, 16, 13, 17),
  (1, 16, 13, 18),
  (1, 16, 15, 17),
  (1, 16, 15, 18),
  (1, 16, 15, 19),
  (1, 16, 17, 18),
  (1, 16, 17, 19),
  (1, 16, 17, 20),
  (1, 16, 17, 21)
]

def keysAtPart30 : Array (Key) := #[
  (1, 16, 18, 19),
  (1, 16, 18, 20),
  (1, 16, 18, 21),
  (1, 16, 19, 20),
  (1, 16, 19, 21),
  (2, 3503419, 0, 0),
  (2, 520443, 0, 0),
  (2, 1655585, 0, 0),
  (2, 3755305, 0, 0),
  (2, 3501353, 0, 0),
  (2, 3929467, 0, 0),
  (2, 617257, 0, 0),
  (2, 516337, 0, 0),
  (2, 4184051, 0, 0),
  (2, 3921267, 0, 0),
  (2, 3470651, 0, 0),
  (2, 4110291, 0, 0),
  (2, 3843411, 0, 0),
  (2, 3740979, 0, 0),
  (2, 3913043, 0, 0)
]

def keysAtPart31 : Array (Key) := #[
  (2, 3499315, 0, 0),
  (2, 3577171, 0, 0),
  (2, 353065, 0, 0),
  (2, 871201, 0, 0),
  (2, 1404201, 0, 0),
  (2, 2614003, 0, 0),
  (2, 3454291, 0, 0),
  (2, 3486987, 0, 0),
  (2, 3519827, 0, 0),
  (2, 4023595, 0, 0),
  (2, 4001057, 0, 0),
  (2, 3121875, 0, 0),
  (2, 4019499, 0, 0),
  (2, 346921, 0, 0),
  (2, 3142651, 0, 0),
  (2, 986049, 0, 0),
  (2, 2618107, 0, 0),
  (2, 2094587, 0, 0),
  (2, 1918761, 0, 0),
  (2, 4007211, 0, 0)
]

def keysAtPart32 : Array (Key) := #[
  (2, 4023563, 0, 0),
  (2, 4007219, 0, 0),
  (2, 920257, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 320 then (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0)))) else (if i < 240 then (if i < 200 then (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0)) else (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0))) else (if i < 280 then (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0)) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0))))) else (if i < 480 then (if i < 400 then (if i < 360 then (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0)) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0))) else (if i < 440 then (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0)) else (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0)))) else (if i < 560 then (if i < 520 then (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else keysAtPart25[i-500]?.getD (3,0,0,0)) else (if i < 540 then keysAtPart26[i-520]?.getD (3,0,0,0) else keysAtPart27[i-540]?.getD (3,0,0,0))) else (if i < 600 then (if i < 580 then keysAtPart28[i-560]?.getD (3,0,0,0) else keysAtPart29[i-580]?.getD (3,0,0,0)) else (if i < 620 then keysAtPart30[i-600]?.getD (3,0,0,0) else (if i < 640 then keysAtPart31[i-620]?.getD (3,0,0,0) else keysAtPart32[i-640]?.getD (3,0,0,0)))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(199, 329), (216, 347), (606, 0)],
  [(160, 309), (174, 315), (175, 319), (176, 331), (177, 335), (178, 337), (179, 341), (180, 347), (611, 0)],
  [(198, 335), (200, 341), (611, 0)],
  [(633, 344), (611, 334), (213, 0)],
  [(394, 501), (395, 505), (401, 525), (402, 527), (605, 0)],
  [(644, 313), (388, 497), (395, 499), (421, 515), (606, 0)],
  [(387, 501), (392, 525), (393, 527), (605, 0)],
  [(644, 313), (162, 329), (166, 349), (167, 351), (647, 499), (648, 505), (649, 497), (606, 514), (408, 501), (452, 525), (453, 527), (605, 0)],
  [(166, 309), (189, 315), (195, 319), (208, 331), (214, 335), (217, 337), (220, 341), (223, 347), (611, 0)],
  [(644, 313), (651, 349), (646, 314), (605, 500), (647, 499), (182, 329), (190, 351), (408, 515), (410, 519), (606, 0)],
  [(644, 313), (651, 349), (647, 499), (646, 314), (652, 524), (190, 351), (452, 515), (459, 519), (606, 0)],
  [(644, 313), (651, 349), (401, 499), (452, 515), (459, 519), (606, 0)],
  [(644, 313), (651, 349), (647, 499), (653, 318), (196, 351), (654, 525), (605, 500), (408, 515), (410, 519), (606, 0)],
  [(644, 313), (651, 349), (647, 499), (655, 526), (453, 515), (460, 519), (606, 350), (190, 315), (196, 319), (646, 0)],
  [(408, 501), (453, 527), (605, 0)],
  [(644, 313), (651, 349), (647, 499), (656, 336), (218, 351), (654, 525), (657, 515), (606, 518), (410, 501), (460, 527), (605, 0)],
  [(162, 309), (182, 315), (191, 319), (197, 331), (199, 337), (201, 347), (645, 0)],
  [(356, 485), (371, 493), (382, 495), (410, 501), (423, 505), (431, 509), (438, 511), (445, 513), (454, 517), (458, 521), (459, 525), (460, 527), (605, 0)],
  [(644, 313), (651, 349), (659, 329), (660, 519), (647, 499), (649, 497), (650, 309), (606, 350), (658, 340), (221, 0)],
  [(661, 346), (165, 309), (188, 315), (194, 319), (216, 337), (219, 341), (222, 345), (633, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(651, 349), (242, 399), (251, 401), (265, 403), (272, 405), (286, 409), (291, 411), (302, 421), (307, 423), (315, 427), (321, 431), (324, 433), (327, 439), (607, 0)],
  [(230, 397), (258, 403), (276, 407), (292, 413), (298, 423), (299, 425), (300, 429), (609, 0)],
  [(651, 349), (241, 399), (271, 405), (306, 423), (314, 427), (320, 431), (607, 0)],
  [(651, 349), (660, 519), (663, 437), (647, 499), (664, 421), (665, 435), (636, 412), (238, 399), (268, 405), (293, 423), (294, 427), (295, 431), (607, 0)],
  [(229, 397), (256, 403), (275, 407), (287, 413), (288, 425), (289, 429), (290, 435), (608, 0)],
  [(660, 519), (647, 499), (663, 437), (636, 412), (667, 411), (282, 409), (666, 0)],
  [(660, 519), (225, 397), (245, 407), (246, 413), (248, 429), (630, 0)],
  [(660, 519), (647, 499), (663, 437), (669, 401), (636, 412), (668, 402), (257, 0)],
  [(660, 519), (663, 437), (647, 499), (670, 432), (249, 401), (296, 413), (636, 0)],
  [(663, 437), (647, 499), (671, 434), (667, 411), (250, 401), (264, 403), (285, 409), (323, 433), (666, 0)],
  [(660, 519), (647, 499), (649, 497), (605, 500), (657, 515), (359, 489), (403, 503), (662, 330), (163, 309), (192, 319), (204, 337), (205, 341), (207, 347), (663, 437), (672, 438), (252, 401), (297, 413), (326, 435), (636, 0)],
  [(552, 707), (558, 713), (570, 721), (581, 725), (590, 729), (595, 735), (597, 739), (600, 741), (603, 745), (604, 747), (621, 0)],
  [(348, 485), (366, 493), (376, 495), (396, 509), (397, 511), (398, 513), (399, 517), (400, 521), (647, 0)],
  [(403, 501), (414, 505), (416, 525), (417, 527), (605, 0)],
  [(660, 519), (675, 499), (649, 497), (673, 524), (676, 503), (412, 501), (452, 515), (464, 523), (634, 0)],
  [(660, 519), (675, 499), (676, 503), (677, 504), (388, 497), (404, 501), (421, 515), (425, 523), (634, 0)],
  [(644, 313), (651, 349), (660, 519), (675, 499), (204, 331), (218, 351), (643, 0)],
  [(165, 309), (188, 315), (194, 319), (207, 331), (216, 337), (219, 341), (222, 345), (633, 0)],
  [(225, 397), (244, 403), (245, 407), (246, 413), (247, 425), (248, 429), (250, 435), (251, 437), (252, 439), (608, 0)],
  [(227, 397), (253, 403), (267, 407), (268, 413), (269, 425), (270, 429), (271, 435), (272, 437), (273, 439), (608, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(651, 349), (680, 347), (681, 401), (682, 405), (237, 399), (274, 409), (276, 421), (277, 423), (278, 427), (279, 431), (280, 433), (607, 0)],
  [(224, 397), (236, 403), (237, 407), (238, 413), (239, 425), (240, 429), (241, 435), (242, 437), (243, 439), (608, 0)],
  [(469, 617), (478, 619), (499, 633), (500, 637), (501, 641), (502, 649), (503, 655), (504, 657), (505, 659), (618, 0)],
  [(473, 617), (482, 619), (509, 633), (519, 637), (527, 641), (535, 649), (536, 655), (537, 657), (538, 659), (618, 0)],
  [(680, 347), (164, 309), (184, 315), (193, 319), (202, 331), (210, 335), (211, 337), (212, 341), (611, 0)],
  [(475, 617), (484, 619), (511, 633), (521, 637), (530, 641), (543, 649), (544, 655), (545, 657), (546, 659), (618, 0)],
  [(680, 347), (159, 309), (168, 315), (169, 319), (170, 331), (171, 335), (172, 337), (173, 341), (611, 0)],
  [(468, 617), (477, 619), (492, 633), (493, 637), (494, 641), (495, 649), (496, 655), (497, 657), (498, 659), (618, 0)],
  [(680, 347), (167, 309), (190, 315), (196, 319), (209, 331), (215, 335), (218, 337), (221, 341), (611, 0)],
  [(474, 617), (483, 619), (510, 633), (520, 637), (528, 641), (539, 649), (540, 655), (541, 657), (542, 659), (618, 0)],
  [(681, 401), (374, 493), (385, 495), (434, 509), (678, 0)],
  [(685, 631), (688, 651), (690, 629), (692, 647), (377, 501), (378, 505), (384, 523), (640, 0)],
  [(651, 349), (680, 347), (681, 401), (682, 405), (684, 399), (259, 403), (283, 409), (288, 411), (299, 421), (304, 423), (309, 427), (310, 431), (311, 433), (312, 439), (607, 0)],
  [(233, 397), (262, 403), (279, 407), (295, 413), (310, 425), (317, 429), (320, 435), (321, 437), (322, 439), (608, 0)],
  [(651, 349), (680, 347), (681, 401), (682, 405), (684, 399), (696, 431), (261, 403), (284, 409), (289, 411), (300, 421), (305, 423), (313, 427), (318, 433), (319, 439), (607, 0)],
  [(651, 349), (680, 347), (681, 401), (682, 405), (684, 399), (696, 431), (264, 403), (285, 409), (290, 411), (301, 421), (306, 423), (314, 427), (323, 433), (326, 439), (607, 0)],
  [(232, 397), (260, 403), (278, 407), (294, 413), (309, 425), (313, 429), (314, 435), (315, 437), (316, 439), (608, 0)],
  [(651, 349), (680, 347), (681, 401), (682, 405), (684, 399), (696, 431), (699, 427), (293, 423), (296, 433), (607, 0)],
  [(651, 349), (680, 347), (681, 401), (682, 405), (684, 399), (696, 431), (699, 427), (695, 425), (698, 435), (683, 407), (700, 413), (608, 396), (231, 423), (234, 433), (607, 0)],
  [(230, 397), (292, 413), (608, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(683, 407), (695, 425), (698, 435), (702, 421), (701, 408), (228, 397), (282, 413), (608, 0)],
  [(695, 425), (698, 435), (703, 410), (229, 397), (275, 407), (287, 413), (608, 0)],
  [(89, 221), (115, 235), (123, 237), (129, 239), (138, 243), (145, 255), (146, 257), (147, 259), (635, 0)],
  [(104, 225), (116, 235), (130, 239), (139, 243), (148, 255), (150, 259), (615, 0)],
  [(91, 221), (98, 223), (110, 229), (125, 237), (135, 241), (143, 245), (146, 247), (149, 251), (151, 255), (154, 259), (155, 261), (156, 263), (619, 0)],
  [(707, 257), (132, 239), (141, 243), (635, 0)],
  [(707, 257), (708, 263), (619, 260), (131, 239), (140, 243), (635, 0)],
  [(615, 500), (673, 516), (409, 0)],
  [(674, 743), (549, 707), (555, 713), (561, 719), (567, 721), (572, 723), (578, 725), (582, 729), (583, 731), (584, 735), (585, 739), (586, 741), (587, 745), (588, 747), (616, 0)],
  [(674, 743), (551, 707), (557, 713), (569, 721), (580, 725), (592, 731), (594, 735), (596, 739), (601, 745), (602, 747), (617, 0)],
  [(674, 743), (711, 727), (712, 741), (642, 500), (349, 485), (411, 521), (673, 0)],
  [(707, 257), (615, 224), (635, 236), (101, 0)],
  [(713, 516), (355, 485), (409, 501), (455, 521), (714, 242), (122, 237), (133, 241), (137, 245), (709, 0)],
  [(644, 313), (651, 349), (659, 329), (660, 519), (675, 499), (680, 347), (681, 401), (691, 351), (350, 485), (388, 497), (422, 517), (424, 521), (606, 330), (678, 436), (679, 337), (163, 309), (192, 319), (205, 341), (663, 0)],
  [(651, 349), (680, 347), (681, 401), (682, 405), (684, 399), (696, 431), (699, 427), (716, 505), (678, 436), (649, 497), (661, 330), (286, 409), (291, 411), (302, 421), (307, 423), (324, 433), (327, 439), (679, 337), (163, 309), (192, 319), (205, 341), (607, 0)],
  [(660, 519), (716, 505), (717, 520), (391, 497), (411, 501), (461, 523), (462, 525), (610, 0)],
  [(680, 347), (163, 309), (192, 319), (204, 337), (205, 341), (663, 0)],
  [(674, 743), (548, 707), (554, 713), (566, 721), (571, 725), (573, 731), (574, 735), (575, 739), (576, 745), (577, 747), (617, 0)],
  [(712, 741), (550, 707), (556, 713), (568, 721), (579, 725), (589, 729), (591, 731), (593, 735), (598, 745), (599, 747), (626, 0)],
  [(95, 223), (121, 237), (127, 241), (128, 245), (129, 247), (709, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(720, 723), (721, 739), (705, 247), (713, 516), (355, 485), (409, 501), (455, 521), (706, 251), (722, 239), (714, 242), (715, 222), (96, 0)],
  [(100, 225), (107, 239), (108, 243), (710, 0)],
  [(720, 723), (721, 739), (713, 516), (355, 485), (409, 501), (455, 521), (724, 229), (723, 220), (85, 225), (87, 239), (88, 243), (615, 0)],
  [(86, 221), (94, 223), (106, 229), (112, 237), (113, 241), (114, 245), (115, 247), (116, 251), (117, 255), (118, 259), (119, 261), (120, 263), (619, 0)],
  [(674, 743), (721, 739), (547, 707), (553, 713), (559, 721), (560, 725), (562, 731), (563, 735), (564, 745), (565, 747), (617, 0)],
  [(345, 485), (359, 501), (362, 517), (363, 521), (605, 0)],
  [(707, 257), (92, 221), (99, 223), (111, 229), (126, 237), (136, 241), (144, 245), (147, 247), (150, 251), (157, 261), (158, 263), (628, 0)],
  [(681, 401), (357, 485), (364, 489), (426, 505), (456, 517), (462, 521), (718, 402), (677, 436), (265, 0)],
  [(660, 519), (675, 499), (226, 397), (254, 407), (257, 413), (261, 429), (263, 433), (264, 435), (265, 437), (266, 439), (630, 0)],
  [(471, 617), (480, 619), (507, 633), (517, 637), (522, 641), (523, 649), (524, 655), (525, 657), (526, 659), (618, 0)],
  [(681, 401), (707, 257), (726, 235), (729, 259), (93, 223), (104, 251), (105, 263), (631, 0)],
  [(707, 257), (90, 221), (97, 223), (109, 229), (124, 237), (134, 241), (142, 245), (145, 247), (148, 251), (152, 261), (153, 263), (628, 0)],
  [(681, 401), (698, 435), (704, 438), (297, 413), (303, 421), (625, 0)],
  [(681, 401), (682, 405), (684, 399), (696, 431), (699, 427), (255, 409), (256, 411), (258, 421), (264, 435), (265, 437), (266, 439), (622, 0)],
  [(352, 485), (379, 495), (406, 501), (419, 505), (428, 509), (436, 513), (437, 517), (439, 521), (440, 523), (441, 525), (442, 527), (632, 0)],
  [(734, 255), (85, 221), (100, 229), (102, 239), (103, 247), (733, 0)],
  [(674, 743), (711, 727), (712, 741), (720, 723), (721, 739), (727, 719), (737, 511), (345, 489), (346, 493), (347, 495), (349, 501), (350, 505), (351, 509), (353, 513), (354, 515), (355, 517), (357, 525), (358, 527), (642, 0)],
  [(720, 723), (721, 739), (727, 719), (737, 511), (739, 485), (673, 520), (363, 489), (451, 515), (713, 0)],
  [(737, 511), (739, 485), (740, 492), (367, 501), (372, 521), (373, 523), (629, 0)],
  [(737, 511), (739, 485), (741, 508), (405, 501), (432, 521), (433, 523), (629, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(737, 511), (739, 485), (742, 524), (462, 521), (693, 0)],
  [(726, 235), (727, 719), (729, 259), (734, 255), (737, 511), (739, 485), (728, 489), (615, 242), (88, 221), (108, 229), (723, 0)],
  [(726, 235), (727, 719), (729, 259), (734, 255), (737, 511), (739, 485), (743, 516), (362, 489), (370, 493), (390, 497), (409, 501), (415, 503), (430, 509), (450, 515), (455, 521), (456, 525), (731, 403), (705, 247), (706, 251), (725, 330), (163, 309), (183, 315), (192, 319), (203, 335), (204, 337), (205, 341), (206, 345), (695, 425), (697, 429), (704, 438), (281, 407), (297, 413), (303, 421), (738, 225), (744, 238), (87, 221), (107, 229), (722, 0)],
  [(686, 643), (472, 617), (481, 619), (508, 633), (518, 637), (529, 649), (531, 653), (532, 655), (533, 657), (534, 659), (641, 0)],
  [(685, 631), (688, 651), (690, 629), (692, 647), (732, 639), (737, 511), (739, 485), (746, 641), (485, 621), (506, 635), (640, 0)],
  [(685, 631), (688, 651), (690, 629), (692, 647), (732, 639), (737, 511), (739, 485), (746, 641), (377, 501), (378, 505), (381, 517), (383, 521), (384, 523), (385, 525), (640, 620), (747, 633), (476, 619), (486, 637), (487, 649), (489, 655), (490, 657), (491, 659), (618, 0)],
  [(746, 641), (470, 617), (479, 619), (506, 633), (512, 637), (513, 649), (514, 655), (515, 657), (516, 659), (618, 0)],
  [(732, 639), (737, 511), (739, 485), (746, 641), (749, 635), (694, 620), (748, 652), (488, 0)],
  [(737, 511), (374, 493), (385, 495), (434, 509), (448, 513), (452, 515), (466, 527), (730, 0)],
  [(726, 235), (727, 719), (729, 259), (734, 255), (737, 511), (751, 525), (362, 489), (370, 493), (381, 495), (422, 505), (430, 509), (444, 513), (450, 515), (457, 527), (725, 330), (745, 436), (719, 0)],
  [(737, 511), (751, 525), (752, 517), (742, 504), (360, 489), (368, 493), (388, 497), (414, 503), (418, 509), (421, 515), (716, 402), (731, 0)],
  [(732, 639), (737, 511), (739, 485), (746, 641), (749, 635), (751, 525), (752, 517), (753, 494), (383, 521), (694, 620), (750, 616), (467, 0)],
  [(644, 313), (651, 349), (659, 329), (660, 519), (675, 499), (680, 347), (691, 351), (737, 511), (739, 485), (751, 525), (752, 517), (754, 526), (365, 489), (375, 493), (386, 495), (393, 497), (413, 501), (417, 503), (427, 505), (435, 509), (453, 515), (463, 521), (465, 523), (731, 403), (606, 330), (679, 337), (637, 462), (163, 309), (183, 315), (192, 319), (203, 335), (205, 341), (206, 345), (719, 437), (329, 443), (331, 449), (333, 453), (335, 455), (341, 465), (342, 471), (343, 475), (344, 479), (695, 425), (697, 429), (704, 438), (235, 397), (281, 407), (297, 413), (308, 423), (325, 433), (624, 0)],
  [(644, 313), (651, 349), (659, 329), (660, 519), (675, 499), (680, 347), (691, 351), (737, 511), (739, 485), (752, 517), (754, 526), (755, 458), (375, 493), (386, 495), (393, 497), (435, 509), (453, 515), (463, 521), (328, 443), (330, 449), (332, 453), (334, 455), (336, 463), (337, 465), (338, 467), (339, 471), (340, 475), (606, 330), (679, 337), (163, 309), (183, 315), (192, 319), (205, 341), (206, 345), (638, 0)],
  [(660, 519), (675, 499), (680, 347), (737, 511), (751, 525), (756, 512), (646, 314), (361, 489), (369, 493), (389, 497), (420, 505), (429, 509), (443, 515), (449, 527), (187, 345), (623, 0)],
  [(6, 133), (14, 135), (32, 143), (52, 149), (62, 153), (71, 159), (73, 165), (74, 169), (75, 173), (76, 175), (620, 0)],
  [(737, 511), (739, 485), (751, 525), (752, 517), (756, 512), (758, 163), (0, 137), (1, 143), (2, 145), (3, 147), (4, 151), (5, 155), (7, 167), (8, 171), (407, 501), (420, 505), (429, 509), (446, 521), (449, 527), (627, 0)],
  [(737, 511), (739, 485), (751, 525), (752, 517), (756, 512), (758, 163), (19, 137), (29, 143), (37, 145), (44, 147), (55, 151), (61, 155), (63, 167), (64, 171), (407, 501), (420, 505), (429, 509), (446, 521), (449, 527), (627, 0)],
  [(644, 313), (651, 349), (659, 329), (680, 347), (687, 333), (689, 311), (691, 351), (758, 163), (759, 133), (612, 314), (161, 309), (181, 319), (185, 337), (186, 341), (757, 0)],
  [(737, 511), (739, 485), (751, 525), (752, 517), (756, 512), (758, 163), (759, 133), (761, 330), (407, 501), (420, 505), (429, 509), (446, 521), (449, 527), (163, 309), (183, 315), (192, 319), (203, 335), (204, 337), (205, 341), (206, 345), (719, 437), (627, 154), (697, 429), (736, 403), (13, 135), (735, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(758, 163), (759, 133), (760, 153), (16, 135), (34, 143), (40, 145), (54, 149), (69, 157), (78, 165), (79, 167), (82, 171), (83, 173), (84, 175), (614, 0)],
  [(763, 169), (20, 137), (65, 159), (68, 175), (762, 0)],
  [(737, 511), (739, 485), (751, 525), (752, 517), (756, 512), (758, 163), (759, 133), (760, 153), (763, 169), (764, 155), (407, 501), (420, 505), (429, 509), (446, 521), (449, 527), (627, 136), (9, 135), (18, 149), (21, 157), (24, 173), (25, 175), (613, 0)],
  [(737, 511), (739, 485), (751, 525), (752, 517), (756, 512), (758, 163), (765, 164), (407, 501), (420, 505), (429, 509), (446, 521), (449, 527), (22, 137), (66, 155), (627, 0)],
  [(758, 163), (759, 133), (760, 153), (766, 150), (12, 135), (51, 149), (56, 157), (57, 165), (59, 173), (60, 175), (614, 0)],
  [(737, 511), (739, 485), (751, 525), (752, 517), (756, 512), (758, 163), (767, 170), (380, 495), (407, 501), (420, 505), (446, 521), (447, 523), (449, 527), (23, 137), (58, 151), (67, 155), (70, 157), (639, 0)],
  [(758, 163), (759, 133), (760, 153), (11, 135), (27, 143), (35, 145), (43, 149), (45, 157), (46, 165), (47, 167), (48, 171), (49, 173), (50, 175), (614, 0)],
  [(759, 133), (760, 153), (763, 169), (10, 135), (26, 143), (36, 149), (38, 159), (39, 165), (41, 173), (42, 175), (620, 0)],
  [(759, 133), (760, 153), (763, 169), (769, 147), (770, 145), (768, 166), (15, 135), (53, 149), (72, 159), (77, 165), (80, 173), (81, 175), (620, 0)],
  [(737, 511), (739, 485), (751, 525), (752, 517), (756, 512), (758, 163), (769, 147), (770, 145), (771, 142), (380, 495), (407, 501), (420, 505), (446, 521), (447, 523), (449, 527), (17, 137), (28, 151), (30, 155), (31, 157), (33, 167), (639, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 703 then (if i < 663 then hintsAtPart0[i-643]?.getD [] else (if i < 683 then hintsAtPart1[i-663]?.getD [] else hintsAtPart2[i-683]?.getD [])) else (if i < 743 then (if i < 723 then hintsAtPart3[i-703]?.getD [] else hintsAtPart4[i-723]?.getD []) else (if i < 763 then hintsAtPart5[i-743]?.getD [] else hintsAtPart6[i-763]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (643+i)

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
theorem allSeedsChunk640 : (List.range' 640 3).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 643) : testSeed i = true := by
  have partition : List.range 643 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 16) ++ (List.range' 624 16) ++ (List.range' 640 3) := by decide +kernel
  have all : (List.range 643).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576, allSeedsChunk592, allSeedsChunk608, allSeedsChunk624, allSeedsChunk640]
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
theorem allRupChunk120 : (List.range' 120 10).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 130) : testRup i = true := by
  have partition : List.range 130 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 10) := by decide +kernel
  have all : (List.range 130).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 643 772 allSeeds
  · intro j lo hi
    have check := allRup (j-643) (by omega)
    have e : 643+(j-643) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30679_aux

theorem PEqualNP.Outside.L_lib_30679 :
    let N : List (List ℕ) := [[18, 19], [12, 13], [1, 11, 21], [4, 14], [5, 15], [6, 16], [0, 17], [8, 9], [9, 20], [10, 11], [2, 21], [1, 3], [3, 4, 13], [3, 4], [4, 5], [5, 6], [0, 6], [0, 7], [7, 8, 19], [7, 8], [9, 10], [1, 11]]
    ∀ M : List (List ℕ), M.length = 22 →
      (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30679_aux.verified M hM
