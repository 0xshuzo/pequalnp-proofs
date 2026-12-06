import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_2471

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.ReadK

theorem wires_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    (Circuit.mk (gs ++ [g]) 0).wires x = (Circuit.mk gs 0).wires x ++
      [g.op.eval (g.inputs.map fun i => ((Circuit.mk gs 0).wires x).getD i false)] := by
  simp [Circuit.wires, List.foldl_append]

theorem wires_length (gs : List Gate) (x : List Bool) :
    ((Circuit.mk gs 0).wires x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih => rw [wires_snoc]; simp [ih]; omega

def vstep (S : List ℕ) (k : ℕ) (R : List (List (List ℕ))) (g : Gate) : List (List ℕ) :=
  match g.op with
  | GateOp.or => (g.inputs.map fun i => R.getD i []).foldl (fun acc A => A.foldl insertNew acc) []
  | GateOp.and => (g.inputs.map fun i => R.getD i []).foldl (andStep k) [S.map fun _ => 0]
  | _ => []

theorem rv_snoc (gs : List Gate) (g : Gate) (n : ℕ) (S : List ℕ) (k : ℕ) :
    readVectors (Circuit.mk (gs ++ [g]) 0) n S k = readVectors (Circuit.mk gs 0) n S k ++
      [vstep S k (readVectors (Circuit.mk gs 0) n S k) g] := by
  simp only [readVectors, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rcases g with ⟨op, ins⟩
  cases op <;> rfl

theorem rv_length (gs : List Gate) (n : ℕ) (S : List ℕ) (k : ℕ) :
    (readVectors (Circuit.mk gs 0) n S k).length = n + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [readVectors]
  | append_singleton gs g ih => rw [rv_snoc]; simp [ih]; omega

theorem getD_snoc_lt {α : Type} (z : α) (l : List α) (b : α) (t : ℕ) (h : t < l.length) :
    (l ++ [b]).getD t z = l.getD t z := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq {α : Type} (z : α) (l : List α) (b : α) (t : ℕ) (h : t = l.length) :
    (l ++ [b]).getD t z = b := by
  subst h; simp [List.getD_eq_getElem?_getD]

theorem getD_snoc_gt {α : Type} (z : α) (l : List α) (b : α) (t : ℕ) (h : l.length < t) :
    (l ++ [b]).getD t z = z := by
  rw [List.getD_eq_default]; simp; omega

theorem getD_append_lt {α : Type} (z : α) (l m : List α) (t : ℕ) (h : t < l.length) :
    (l ++ m).getD t z = l.getD t z := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

def Le (a b : List ℕ) : Prop := ∀ i, a.getD i 0 ≤ b.getD i 0

def Good (L K : ℕ) (v : List ℕ) : Prop := v.length = L ∧ ∀ i, v.getD i 0 ≤ K

theorem mem_foldl_insertNew (l acc : List (List ℕ)) (v : List ℕ) :
    v ∈ l.foldl insertNew acc ↔ v ∈ acc ∨ v ∈ l := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    unfold insertNew
    split_ifs with h
    · simp only [List.mem_cons]; constructor
      · rintro (h1 | h1) <;> simp [h1]
      · rintro (h1 | h1 | h1)
        · exact Or.inl h1
        · subst h1; exact Or.inl h
        · exact Or.inr h1
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto

theorem mem_andStep (k : ℕ) (A B : List (List ℕ)) (v : List ℕ) :
    v ∈ andStep k A B ↔ ∃ u ∈ A, ∃ w ∈ B, v = capAdd k u w := by
  unfold andStep
  rw [mem_foldl_insertNew]
  simp only [List.not_mem_nil, false_or, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨u, hu, w, hw, rfl⟩; exact ⟨u, hu, w, hw, rfl⟩
  · rintro ⟨u, hu, w, hw, rfl⟩; exact ⟨u, hu, w, hw, rfl⟩

theorem capAdd_getD (k : ℕ) (u w : List ℕ) (h : u.length = w.length) (i : ℕ) :
    (capAdd k u w).getD i 0 = min (u.getD i 0 + w.getD i 0) (k + 1) := by
  unfold capAdd
  by_cases hi : i < u.length
  · simp [List.getD_eq_getElem?_getD, hi, h ▸ hi]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega),
      List.getD_eq_default _ _ (by omega)]; simp

theorem capAdd_length (k : ℕ) (u w : List ℕ) : (capAdd k u w).length = min u.length w.length := by
  simp [capAdd]

theorem good_capAdd (L k : ℕ) (u w : List ℕ) (hu : Good L (k+1) u) (hw : Good L (k+1) w) :
    Good L (k+1) (capAdd k u w) := by
  refine ⟨by rw [capAdd_length, hu.1, hw.1]; simp, fun i => ?_⟩
  rw [capAdd_getD k u w (by rw [hu.1, hw.1])]; exact min_le_right _ _

theorem zero_getD (S : List ℕ) (i : ℕ) : (S.map fun _ => (0:ℕ)).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (S.map fun _ => (0:ℕ))[i]? with
  | none => rfl
  | some a =>
    simp only [Option.getD_some]
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
    simp

theorem good_zero (S : List ℕ) (k : ℕ) : Good S.length (k+1) (S.map fun _ => 0) :=
  ⟨by simp, fun i => by rw [zero_getD]; omega⟩

theorem capAdd_zero_left (S : List ℕ) (k : ℕ) (u : List ℕ) (hu : Good S.length (k+1) u) :
    capAdd k (S.map fun _ => 0) u = u := by
  apply List.ext_getElem
  · rw [capAdd_length, hu.1]; simp
  · intro i h1 h2
    have := capAdd_getD k (S.map fun _ => 0) u (by rw [hu.1]; simp) i
    rw [zero_getD, zero_add, min_eq_left (hu.2 i)] at this
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
    exact this

theorem le_capAdd_right (L k : ℕ) (u w v : List ℕ) (hu : Good L (k+1) u) (hw : Good L (k+1) w)
    (hv : Good L (k+1) v) (h : Le v w) : Le v (capAdd k u w) := by
  intro i
  rw [capAdd_getD k u w (by rw [hu.1, hw.1])]
  exact le_min (le_trans (h i) (Nat.le_add_left _ _)) (hv.2 i)

theorem le_capAdd_left (L k : ℕ) (u w v : List ℕ) (hu : Good L (k+1) u) (hw : Good L (k+1) w)
    (hv : Good L (k+1) v) (h : Le v u) : Le v (capAdd k u w) := by
  intro i
  rw [capAdd_getD k u w (by rw [hu.1, hw.1])]
  exact le_min (le_trans (h i) (Nat.le_add_right _ _)) (hv.2 i)

theorem capAdd_mono (L k : ℕ) (u w u' w' : List ℕ) (hu : Good L (k+1) u) (hw : Good L (k+1) w)
    (hu' : Good L (k+1) u') (hw' : Good L (k+1) w') (h1 : Le u' u) (h2 : Le w' w) :
    Le (capAdd k u' w') (capAdd k u w) := by
  intro i
  rw [capAdd_getD k u w (by rw [hu.1, hw.1]), capAdd_getD k u' w' (by rw [hu'.1, hw'.1])]
  exact min_le_min_right _ (Nat.add_le_add (h1 i) (h2 i))

inductive St where
  | t : St
  | f : St
  | v : ℕ → St

def andS (m : ℕ) : St → St → St × List Gate
  | St.f, _ => (St.f, [])
  | St.t, s => (s, [])
  | St.v _, St.f => (St.f, [])
  | St.v a, St.t => (St.v a, [])
  | St.v a, St.v b => (St.v m, [⟨GateOp.and, [a, b]⟩])

def orS (m : ℕ) : St → St → St × List Gate
  | St.t, _ => (St.t, [])
  | St.f, s => (s, [])
  | St.v _, St.t => (St.t, [])
  | St.v a, St.f => (St.v a, [])
  | St.v a, St.v b => (St.v m, [⟨GateOp.or, [a, b]⟩])

def comb (op : GateOp) (ss : List St) (m : ℕ) : St × List Gate :=
  match ss with
  | [] => match op with
    | GateOp.and => (St.t, [])
    | _ => (St.f, [])
  | [s] => (s, [])
  | [s1, s2] => match op with
    | GateOp.and => andS m s1 s2
    | _ => orS m s1 s2
  | _ => (St.f, [])

def RelB : St → Bool → List Bool → Prop
  | St.t, b, _ => b = true
  | St.f, b, _ => b = false
  | St.v w, b, W => b = W.getD w false

def RelV (S : List ℕ) : St → List (List ℕ) → List (List (List ℕ)) → Prop
  | St.t, A, _ => (S.map fun _ => 0) ∈ A
  | St.f, A, _ => ∀ v, v ∉ A
  | St.v w, A, V => ∀ v ∈ A, ∃ v' ∈ V.getD w [], Le v' v

theorem gateB (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (ins : List ℕ)
    (hl : ins.length ≤ 2) (st : ℕ → St) (W : List Bool) (m : ℕ) (W' W'' : List Bool)
    (hrel : ∀ i ∈ ins, RelB (st i) (W.getD i false) W')
    (hlt : ∀ i ∈ ins, ∀ w, st i = St.v w → w < m)
    (hext : ∀ i < m, W''.getD i false = W'.getD i false)
    (hnew : ∀ g' ∈ (comb op (ins.map st) m).2,
      W''.getD m false = g'.op.eval (g'.inputs.map fun i => W'.getD i false)) :
    RelB (comb op (ins.map st) m).1 (op.eval (ins.map fun i => W.getD i false)) W'' := by
  match ins, hl with
  | [], _ => rcases hop with rfl | rfl <;> simp [comb, RelB, GateOp.eval]
  | [a], _ =>
    have ha := hrel a (by simp)
    have hla := hlt a (by simp)
    simp only [comb, List.map_cons, List.map_nil] at hnew ⊢
    generalize st a = sa at *
    cases sa with
    | t => rcases hop with rfl | rfl <;> simp_all [RelB, GateOp.eval]
    | f => rcases hop with rfl | rfl <;> simp_all [RelB, GateOp.eval]
    | v w =>
      have := hext w (hla w rfl)
      rcases hop with rfl | rfl <;> simp_all [RelB, GateOp.eval]
  | [a, b], _ =>
    have ha := hrel a (by simp)
    have hla := hlt a (by simp)
    have hb := hrel b (by simp)
    have hlb := hlt b (by simp)
    simp only [comb, List.map_cons, List.map_nil] at hnew ⊢
    generalize st a = sa at *
    generalize st b = sb at *
    rcases hop with rfl | rfl <;>
    cases sa <;> cases sb <;>
      (try simp only [andS, orS, List.mem_singleton, forall_eq, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true] at hnew ⊢) <;>
      simp_all [RelB, GateOp.eval]

theorem mem_and1 (S : List ℕ) (k : ℕ) (A : List (List ℕ))
    (hA : ∀ u ∈ A, Good S.length (k+1) u) (v : List ℕ) :
    v ∈ andStep k [S.map fun _ => 0] A ↔ v ∈ A := by
  rw [mem_andStep]
  constructor
  · rintro ⟨z, hz, u, hu, rfl⟩
    simp only [List.mem_singleton] at hz; subst hz
    rw [capAdd_zero_left S k u (hA u hu)]; exact hu
  · intro hv
    exact ⟨_, List.mem_singleton_self _, v, hv, (capAdd_zero_left S k v (hA v hv)).symm⟩

theorem mem_and2 (S : List ℕ) (k : ℕ) (A B : List (List ℕ))
    (hA : ∀ u ∈ A, Good S.length (k+1) u) (v : List ℕ) :
    v ∈ andStep k (andStep k [S.map fun _ => 0] A) B ↔ ∃ u ∈ A, ∃ w ∈ B, v = capAdd k u w := by
  rw [mem_andStep]
  simp only [mem_and1 S k A hA]

theorem mem_or1 (A : List (List ℕ)) (v : List ℕ) : v ∈ A.foldl insertNew [] ↔ v ∈ A := by
  rw [mem_foldl_insertNew]; simp

theorem mem_or2 (A B : List (List ℕ)) (v : List ℕ) :
    v ∈ B.foldl insertNew (A.foldl insertNew []) ↔ v ∈ A ∨ v ∈ B := by
  rw [mem_foldl_insertNew, mem_or1]

theorem vstep_and0 (S : List ℕ) (k : ℕ) (R : List (List (List ℕ))) :
    vstep S k R ⟨GateOp.and, []⟩ = [S.map fun _ => 0] := rfl
theorem vstep_and1 (S : List ℕ) (k : ℕ) (R : List (List (List ℕ))) (a : ℕ) :
    vstep S k R ⟨GateOp.and, [a]⟩ = andStep k [S.map fun _ => 0] (R.getD a []) := rfl
theorem vstep_and2 (S : List ℕ) (k : ℕ) (R : List (List (List ℕ))) (a b : ℕ) :
    vstep S k R ⟨GateOp.and, [a, b]⟩ =
      andStep k (andStep k [S.map fun _ => 0] (R.getD a [])) (R.getD b []) := rfl
theorem vstep_or0 (S : List ℕ) (k : ℕ) (R : List (List (List ℕ))) :
    vstep S k R ⟨GateOp.or, []⟩ = [] := rfl
theorem vstep_or1 (S : List ℕ) (k : ℕ) (R : List (List (List ℕ))) (a : ℕ) :
    vstep S k R ⟨GateOp.or, [a]⟩ = (R.getD a []).foldl insertNew [] := rfl
theorem vstep_or2 (S : List ℕ) (k : ℕ) (R : List (List (List ℕ))) (a b : ℕ) :
    vstep S k R ⟨GateOp.or, [a, b]⟩ = (R.getD b []).foldl insertNew ((R.getD a []).foldl insertNew []) := rfl

theorem le_refl' (v : List ℕ) : Le v v := fun _ => le_rfl

theorem gateV (S : List ℕ) (k : ℕ) (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (ins : List ℕ) (hl : ins.length ≤ 2) (st : ℕ → St) (R : List (List (List ℕ))) (m : ℕ)
    (V' V'' : List (List (List ℕ)))
    (hgR : ∀ i, ∀ v ∈ R.getD i [], Good S.length (k+1) v)
    (hgV : ∀ i, ∀ v ∈ V'.getD i [], Good S.length (k+1) v)
    (hrel : ∀ i ∈ ins, RelV S (st i) (R.getD i []) V')
    (hlt : ∀ i ∈ ins, ∀ w, st i = St.v w → w < m)
    (hext : ∀ i < m, V''.getD i [] = V'.getD i [])
    (hnew : ∀ g' ∈ (comb op (ins.map st) m).2, V''.getD m [] = vstep S k V' g') :
    RelV S (comb op (ins.map st) m).1 (vstep S k R ⟨op, ins⟩) V'' := by
  have hZ := good_zero S k
  match ins, hl with
  | [], _ =>
    rcases hop with rfl | rfl
    · simp [comb, RelV, vstep_and0]
    · simp [comb, RelV, vstep_or0]
  | [a], _ =>
    have ha := hrel a (by simp)
    have hla := hlt a (by simp)
    simp only [comb, List.map_cons, List.map_nil]
    generalize st a = sa at *
    rcases hop with rfl | rfl
    · rw [vstep_and1]
      cases sa with
      | t => simp only [RelV, mem_and1 S k _ (hgR a)] at ha ⊢; exact ha
      | f => simp only [RelV, mem_and1 S k _ (hgR a)] at ha ⊢; exact ha
      | v w =>
        simp only [RelV, mem_and1 S k _ (hgR a)] at ha ⊢
        rw [hext w (hla w rfl)]; exact ha
    · rw [vstep_or1]
      cases sa with
      | t => simp only [RelV, mem_or1] at ha ⊢; exact ha
      | f => simp only [RelV, mem_or1] at ha ⊢; exact ha
      | v w =>
        simp only [RelV, mem_or1] at ha ⊢
        rw [hext w (hla w rfl)]; exact ha
  | [a, b], _ =>
    have ha := hrel a (by simp)
    have hla := hlt a (by simp)
    have hb := hrel b (by simp)
    have hlb := hlt b (by simp)
    have gA := hgR a
    have gB := hgR b
    simp only [comb, List.map_cons, List.map_nil] at hnew ⊢
    rcases hop with rfl | rfl
    · simp only at hnew ⊢
      rw [vstep_and2]
      generalize R.getD a [] = A at *
      generalize R.getD b [] = B at *
      generalize st a = sa at *
      generalize st b = sb at *
      cases sa with
      | f =>
        simp only [andS, RelV, mem_and2 S k A B gA] at ha ⊢
        rintro v ⟨u, hu, _, _, _⟩; exact ha u hu
      | t =>
        cases sb with
        | f =>
          simp only [andS, RelV, mem_and2 S k A B gA] at hb ⊢
          rintro v ⟨_, _, w, hw, _⟩; exact hb w hw
        | t =>
          simp only [andS, RelV, mem_and2 S k A B gA] at ha hb ⊢
          exact ⟨_, ha, _, hb, (capAdd_zero_left S k _ hZ).symm⟩
        | v wb =>
          simp only [andS, RelV, mem_and2 S k A B gA] at hb ⊢
          rw [hext wb (hlb wb rfl)]
          rintro v ⟨u, hu, w, hw, rfl⟩
          obtain ⟨v', hv', hle⟩ := hb w hw
          exact ⟨v', hv', le_capAdd_right _ k u w v' (gA u hu) (gB w hw) (hgV wb v' hv') hle⟩
      | v wa =>
        cases sb with
        | f =>
          simp only [andS, RelV, mem_and2 S k A B gA] at hb ⊢
          rintro v ⟨_, _, w, hw, _⟩; exact hb w hw
        | t =>
          simp only [andS, RelV, mem_and2 S k A B gA] at ha ⊢
          rw [hext wa (hla wa rfl)]
          rintro v ⟨u, hu, w, hw, rfl⟩
          obtain ⟨v', hv', hle⟩ := ha u hu
          exact ⟨v', hv', le_capAdd_left _ k u w v' (gA u hu) (gB w hw) (hgV wa v' hv') hle⟩
        | v wb =>
          simp only [andS, RelV, mem_and2 S k A B gA] at ha hb hnew ⊢
          rw [hnew _ (List.mem_singleton_self _), vstep_and2]
          rintro v ⟨u, hu, w, hw, rfl⟩
          obtain ⟨u', hu', h1⟩ := ha u hu
          obtain ⟨w', hw', h2⟩ := hb w hw
          refine ⟨capAdd k u' w', (mem_and2 S k _ _ (hgV wa) _).mpr ⟨u', hu', w', hw', rfl⟩, ?_⟩
          exact capAdd_mono _ k u w u' w' (gA u hu) (gB w hw) (hgV wa u' hu') (hgV wb w' hw') h1 h2
    · simp only at hnew ⊢
      rw [vstep_or2]
      generalize R.getD a [] = A at *
      generalize R.getD b [] = B at *
      generalize st a = sa at *
      generalize st b = sb at *
      cases sa with
      | t =>
        simp only [orS, RelV, mem_or2] at ha ⊢
        exact Or.inl ha
      | f =>
        cases sb with
        | t => simp only [orS, RelV, mem_or2] at hb ⊢; exact Or.inr hb
        | f =>
          simp only [orS, RelV, mem_or2] at ha hb ⊢
          rintro v (h | h); exacts [ha v h, hb v h]
        | v wb =>
          simp only [orS, RelV, mem_or2] at ha hb ⊢
          rw [hext wb (hlb wb rfl)]
          rintro v (h | h); exacts [absurd h (ha v), hb v h]
      | v wa =>
        cases sb with
        | t =>
          simp only [orS, RelV, mem_or2] at hb ⊢
          exact Or.inr hb
        | f =>
          simp only [orS, RelV, mem_or2] at ha hb ⊢
          rw [hext wa (hla wa rfl)]
          rintro v (h | h); exacts [ha v h, absurd h (hb v)]
        | v wb =>
          simp only [orS, RelV, mem_or2] at ha hb hnew ⊢
          rw [hnew _ (List.mem_singleton_self _), vstep_or2]
          rintro v (h | h)
          · obtain ⟨v', hv', h1⟩ := ha v h
            exact ⟨v', (mem_or2 _ _ _).mpr (Or.inl hv'), h1⟩
          · obtain ⟨v', hv', h1⟩ := hb v h
            exact ⟨v', (mem_or2 _ _ _).mpr (Or.inr hv'), h1⟩

theorem getD_le_of_forall (l : List ℕ) (K : ℕ) (h : ∀ a ∈ l, a ≤ K) (i : ℕ) : l.getD i 0 ≤ K := by
  rw [List.getD_eq_getElem?_getD]
  cases h' : l[i]? with
  | none => exact Nat.zero_le _
  | some a => exact h a (List.mem_of_getElem? h')

theorem good_leaf (S : List ℕ) (k i : ℕ) : ∀ v ∈ leafVectors S k i, Good S.length (k+1) v := by
  intro v hv
  unfold leafVectors at hv
  split_ifs at hv with h
  · simp only [List.mem_singleton] at hv
    subst hv
    refine ⟨by simp, getD_le_of_forall _ _ ?_⟩
    intro a ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
    split_ifs <;> omega
  · simp at hv

theorem mem_foldl_or (L : List (List (List ℕ))) (acc : List (List ℕ)) (v : List ℕ) :
    v ∈ L.foldl (fun acc A => A.foldl insertNew acc) acc → v ∈ acc ∨ ∃ A ∈ L, v ∈ A := by
  induction L generalizing acc with
  | nil => intro h; exact Or.inl h
  | cons A L ih =>
    intro h
    rcases ih _ h with h | ⟨B, hB, hv⟩
    · rcases (mem_foldl_insertNew _ _ _).mp h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨A, by simp, h⟩
    · exact Or.inr ⟨B, by simp [hB], hv⟩

theorem good_foldl_and (L k : ℕ) (Ls : List (List (List ℕ))) (acc : List (List ℕ))
    (hacc : ∀ v ∈ acc, Good L (k+1) v) (hL : ∀ A ∈ Ls, ∀ v ∈ A, Good L (k+1) v) :
    ∀ v ∈ Ls.foldl (andStep k) acc, Good L (k+1) v := by
  induction Ls generalizing acc with
  | nil => exact hacc
  | cons A Ls ih =>
    apply ih
    · intro v hv
      obtain ⟨u, hu, w, hw, rfl⟩ := (mem_andStep _ _ _ _).mp hv
      exact good_capAdd L k u w (hacc u hu) (hL A (by simp) w hw)
    · intro B hB; exact hL B (by simp [hB])

theorem good_vstep (S : List ℕ) (k : ℕ) (R : List (List (List ℕ)))
    (hR : ∀ i, ∀ v ∈ R.getD i [], Good S.length (k+1) v) (g : Gate) :
    ∀ v ∈ vstep S k R g, Good S.length (k+1) v := by
  rcases g with ⟨op, ins⟩
  cases op with
  | or =>
    intro v hv
    rcases mem_foldl_or _ _ v hv with h | ⟨A, hA, hv⟩
    · simp at h
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
      exact hR i v hv
  | and =>
    apply good_foldl_and
    · intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact good_zero S k
    · intro A hA
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
      exact hR i
  | not => intro v hv; simp [vstep] at hv
  | mod _ => intro v hv; simp [vstep] at hv
  | maj => intro v hv; simp [vstep] at hv

theorem good_rv (gs : List Gate) (n : ℕ) (S : List ℕ) (k : ℕ) :
    ∀ i, ∀ v ∈ (readVectors (Circuit.mk gs 0) n S k).getD i [], Good S.length (k+1) v := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro i v hv
    simp only [readVectors, List.foldl_nil] at hv
    by_cases hi : i < n
    · rw [List.getD_eq_getElem _ _ (by simpa using hi)] at hv
      simp only [List.getElem_map, List.getElem_range] at hv
      exact good_leaf S k i v hv
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hv; simp at hv
  | append_singleton gs g ih =>
    intro i v hv
    rw [rv_snoc] at hv
    rcases lt_trichotomy i (readVectors (Circuit.mk gs 0) n S k).length with h | h | h
    · rw [getD_snoc_lt _ _ _ _ h] at hv; exact ih i v hv
    · rw [getD_snoc_eq _ _ _ _ h] at hv; exact good_vstep S k _ ih g v hv
    · rw [getD_snoc_gt _ _ _ _ h] at hv; simp at hv

theorem wires_prefix (gs hs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length + gs.length) :
    ((Circuit.mk (gs ++ hs) 0).wires x).getD i false = ((Circuit.mk gs 0).wires x).getD i false := by
  induction hs using List.reverseRecOn with
  | nil => simp
  | append_singleton hs g ih =>
    rw [← List.append_assoc, wires_snoc, getD_snoc_lt _ _ _ _ (by
      rw [wires_length, List.length_append]; omega), ih]

theorem rv_prefix (gs hs : List Gate) (n : ℕ) (S : List ℕ) (k : ℕ) (i : ℕ) (hi : i < n + gs.length) :
    (readVectors (Circuit.mk (gs ++ hs) 0) n S k).getD i [] =
      (readVectors (Circuit.mk gs 0) n S k).getD i [] := by
  induction hs using List.reverseRecOn with
  | nil => simp
  | append_singleton hs g ih =>
    rw [← List.append_assoc, rv_snoc, getD_snoc_lt _ _ _ _ (by
      rw [rv_length, List.length_append]; omega), ih]

theorem RelB_ext (s : St) (b : Bool) (W' W'' : List Bool) (m : ℕ) (h : RelB s b W')
    (hlt : ∀ w, s = St.v w → w < m) (hext : ∀ i < m, W''.getD i false = W'.getD i false) :
    RelB s b W'' := by
  cases s with
  | t => exact h
  | f => exact h
  | v w => simp only [RelB] at h ⊢; rw [hext w (hlt w rfl)]; exact h

theorem RelV_ext (S : List ℕ) (s : St) (A : List (List ℕ)) (V' V'' : List (List (List ℕ))) (m : ℕ)
    (h : RelV S s A V')
    (hlt : ∀ w, s = St.v w → w < m) (hext : ∀ i < m, V''.getD i [] = V'.getD i []) :
    RelV S s A V'' := by
  cases s with
  | t => exact h
  | f => exact h
  | v w => simp only [RelV] at h ⊢; rw [hext w (hlt w rfl)]; exact h

theorem comb_struct (op : GateOp) (ss : List St) (m : ℕ) (h : ∀ s ∈ ss, ∀ w, s = St.v w → w < m) :
    (comb op ss m).2.length ≤ 1 ∧
    (∀ g ∈ (comb op ss m).2, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2 ∧
      ∀ i ∈ g.inputs, i < m) ∧
    (∀ w, (comb op ss m).1 = St.v w → w < m + (comb op ss m).2.length) := by
  match ss with
  | [] => cases op <;> simp [comb]
  | [s] =>
    simp only [comb, List.length_nil, List.not_mem_nil, add_zero]
    refine ⟨by simp, by simp, fun w hw => h s (by simp) w hw⟩
  | [s1, s2] =>
    have h1 := h s1 (by simp)
    have h2 := h s2 (by simp)
    cases op <;> cases s1 <;> cases s2 <;> simp_all [comb, andS, orS]
  | _ :: _ :: _ :: _ => simp [comb]

def proc (n : ℕ) (gs : List Gate) : List St × List Gate :=
  gs.foldl (fun p g =>
    (p.1 ++ [(comb g.op (g.inputs.map fun i => p.1.getD i St.f) (n + p.2.length)).1],
     p.2 ++ (comb g.op (g.inputs.map fun i => p.1.getD i St.f) (n + p.2.length)).2))
    ((List.range n).map St.v, [])

theorem proc_snoc (n : ℕ) (gs : List Gate) (g : Gate) :
    proc n (gs ++ [g]) =
    ((proc n gs).1 ++ [(comb g.op (g.inputs.map fun i => (proc n gs).1.getD i St.f)
        (n + (proc n gs).2.length)).1],
     (proc n gs).2 ++ (comb g.op (g.inputs.map fun i => (proc n gs).1.getD i St.f)
        (n + (proc n gs).2.length)).2) := by
  simp [proc, List.foldl_append]

def Inv (n : ℕ) (gs : List Gate) : Prop :=
  (proc n gs).1.length = n + gs.length ∧
  (proc n gs).2.length ≤ gs.length ∧
  (∀ j (hj : j < (proc n gs).2.length),
    ((proc n gs).2[j].op = GateOp.and ∨ (proc n gs).2[j].op = GateOp.or) ∧
    (proc n gs).2[j].inputs.length = 2 ∧ ∀ i ∈ (proc n gs).2[j].inputs, i < n + j) ∧
  (∀ i w, (proc n gs).1.getD i St.f = St.v w → w < n + (proc n gs).2.length) ∧
  (∀ x : List Bool, x.length = n → ∀ i, RelB ((proc n gs).1.getD i St.f)
    (((Circuit.mk gs 0).wires x).getD i false) ((Circuit.mk (proc n gs).2 0).wires x)) ∧
  (∀ S k i, RelV S ((proc n gs).1.getD i St.f) ((readVectors (Circuit.mk gs 0) n S k).getD i [])
    (readVectors (Circuit.mk (proc n gs).2 0) n S k))

theorem init_getD (n i : ℕ) :
    ((List.range n).map St.v).getD i St.f = if i < n then St.v i else St.f := by
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem inv_nil (n : ℕ) : Inv n [] := by
  have hp : proc n [] = ((List.range n).map St.v, []) := rfl
  refine ⟨by simp [hp], by simp [hp], by simp [hp], ?_, ?_, ?_⟩
  · intro i w h
    rw [hp, init_getD] at h
    split_ifs at h with hi
    · cases h; simpa [hp] using hi
  · intro x hx i
    rw [hp, init_getD]
    have hw : (Circuit.mk [] 0).wires x = x := rfl
    rw [hw]
    split_ifs with hi
    · rfl
    · show x.getD i false = false
      exact List.getD_eq_default _ _ (by omega)
  · intro S k i
    rw [hp, init_getD]
    split_ifs with hi
    · intro v hv; exact ⟨v, hv, le_refl' v⟩
    · intro v hv
      rw [List.getD_eq_default _ _ (by rw [rv_length]; simp; omega)] at hv
      simp at hv

theorem single_of_mem {α : Type} (l : List α) (h : l.length ≤ 1) (a : α) (ha : a ∈ l) : l = [a] := by
  match l, h with
  | [], _ => simp at ha
  | [b], _ => simp at ha; subst ha; rfl

theorem inv_step (n : ℕ) (gs : List Gate) (g : Gate) (hI : Inv n gs)
    (hg : (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) : Inv n (gs ++ [g]) := by
  obtain ⟨h1, h2, h3, h4, hB, hV⟩ := hI
  have hps := proc_snoc n gs g
  generalize proc n gs = p at *
  generalize hr : comb g.op (g.inputs.map fun i => p.1.getD i St.f) (n + p.2.length) = r at hps
  have hcs := comb_struct g.op (g.inputs.map fun i => p.1.getD i St.f) (n + p.2.length) (by
    intro s hs w hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
    exact h4 i w hw)
  have e1 : r.1 = (comb g.op (g.inputs.map fun i => p.1.getD i St.f) (n + p.2.length)).1 := by
    rw [hr]
  rw [hr] at hcs
  obtain ⟨c1, c2, c3⟩ := hcs
  unfold Inv
  rw [hps]
  simp only
  refine ⟨by simp [h1]; omega, by simp; omega, ?_, ?_, ?_, ?_⟩
  · intro j hj
    by_cases hjl : j < p.2.length
    · rw [List.getElem_append_left hjl]; exact h3 j hjl
    · simp only [List.length_append] at hj
      have hj' : j - p.2.length < r.2.length := by omega
      rw [List.getElem_append_right (by omega)]
      obtain ⟨d1, d2, d3⟩ := c2 _ (List.getElem_mem hj')
      exact ⟨d1, d2, fun i hi => by have := d3 i hi; omega⟩
  · intro i w hw
    simp only [List.length_append]
    rcases lt_trichotomy i p.1.length with h | h | h
    · rw [getD_snoc_lt _ _ _ _ h] at hw; have := h4 i w hw; omega
    · rw [getD_snoc_eq _ _ _ _ h] at hw; have := c3 w hw; omega
    · rw [getD_snoc_gt _ _ _ _ h] at hw; cases hw
  · intro x hx i
    have hext : ∀ i < n + p.2.length, ((Circuit.mk (p.2 ++ r.2) 0).wires x).getD i false =
        ((Circuit.mk p.2 0).wires x).getD i false := fun i hi => wires_prefix _ _ _ _ (by omega)
    have hWl : ((Circuit.mk gs 0).wires x).length = p.1.length := by rw [wires_length, h1, hx]
    rw [wires_snoc]
    rcases lt_trichotomy i p.1.length with h | h | h
    · rw [getD_snoc_lt _ _ _ _ h, getD_snoc_lt _ _ _ _ (by omega)]
      exact RelB_ext _ _ _ _ _ (hB x hx i) (h4 i) hext
    · rw [getD_snoc_eq _ _ _ _ h, getD_snoc_eq _ _ _ _ (by omega), e1]
      apply gateB g.op hg.1 g.inputs hg.2 (fun i => p.1.getD i St.f) _ (n + p.2.length)
        ((Circuit.mk p.2 0).wires x)
      · intro i _; exact hB x hx i
      · intro i _ w hw; exact h4 i w hw
      · exact hext
      · intro g' hg'
        rw [hr] at hg'
        rw [single_of_mem _ c1 _ hg', wires_snoc, getD_snoc_eq _ _ _ _ (by rw [wires_length]; omega)]
    · rw [getD_snoc_gt _ _ _ _ h, getD_snoc_gt _ _ _ _ (by omega)]
      rfl
  · intro S k i
    have hext : ∀ i < n + p.2.length, (readVectors (Circuit.mk (p.2 ++ r.2) 0) n S k).getD i [] =
        (readVectors (Circuit.mk p.2 0) n S k).getD i [] := fun i hi => rv_prefix _ _ _ _ _ _ hi
    have hRl : (readVectors (Circuit.mk gs 0) n S k).length = p.1.length := by rw [rv_length, h1]
    rw [rv_snoc]
    rcases lt_trichotomy i p.1.length with h | h | h
    · rw [getD_snoc_lt _ _ _ _ h, getD_snoc_lt _ _ _ _ (by omega)]
      exact RelV_ext _ _ _ _ _ _ (hV S k i) (h4 i) hext
    · rw [getD_snoc_eq _ _ _ _ h, getD_snoc_eq _ _ _ _ (by omega), e1]
      apply gateV S k g.op hg.1 g.inputs hg.2 (fun i => p.1.getD i St.f) _ (n + p.2.length)
        (readVectors (Circuit.mk p.2 0) n S k)
      · exact good_rv gs n S k
      · exact good_rv p.2 n S k
      · intro i _; exact hV S k i
      · intro i _ w hw; exact h4 i w hw
      · exact hext
      · intro g' hg'
        rw [hr] at hg'
        rw [single_of_mem _ c1 _ hg', rv_snoc, getD_snoc_eq _ _ _ _ (by rw [rv_length])]
    · rw [getD_snoc_gt _ _ _ _ h, getD_snoc_gt _ _ _ _ (by omega)]
      intro v hv; simp at hv

theorem inv_all (n : ℕ) (gs : List Gate)
    (hg : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) : Inv n gs := by
  induction gs using List.reverseRecOn with
  | nil => exact inv_nil n
  | append_singleton gs g ih =>
    exact inv_step n gs g (ih fun g' hg' => hg g' (by simp [hg'])) (hg g (by simp))

theorem final (n : ℕ) (C : Circuit) (hC : Monotone2 C)
    (h0 : circuitFun n C (fun _ => false) = false)
    (h1 : ∃ x : Fin n → Bool, circuitFun n C x = true) :
    ∃ C' : Circuit, PEqualNP.TopForm.IsAO2 n C' ∧ C'.size ≤ C.size ∧ circuitFun n C' = circuitFun n C ∧
      ∀ (S : List ℕ) (v : List ℕ), v ∈ (readVectors C n S 2).getD C.output [] →
        ∃ v' ∈ (readVectors C' n S 2).getD C'.output [], ∀ i : ℕ, v'.getD i 0 ≤ v.getD i 0 := by
  have hmono : ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    obtain ⟨ho, hl⟩ := hC g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ho
    exact ⟨ho, hl⟩
  obtain ⟨_, i2, i3, _, iB, iV⟩ := inv_all n C.gates hmono
  have hfun : ∀ x : Fin n → Bool,
      circuitFun n C x = ((Circuit.mk C.gates 0).wires (List.ofFn x)).getD C.output false :=
    fun x => rfl
  obtain ⟨x1, hx1⟩ := h1
  have hB0 := iB (List.ofFn fun _ : Fin n => false) (by simp) C.output
  have hB1 := iB (List.ofFn x1) (by simp) C.output
  rw [← hfun] at hB0 hB1
  generalize hs : (proc n C.gates).1.getD C.output St.f = s at hB0 hB1
  cases s with
  | t => simp only [RelB] at hB0; rw [hB0] at h0; cases h0
  | f => simp only [RelB] at hB1; rw [hB1] at hx1; cases hx1
  | v w =>
    refine ⟨⟨(proc n C.gates).2, w⟩, ⟨?_, ?_, ?_⟩, i2, ?_, ?_⟩
    · intro g hg
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
      exact (i3 j hj).1
    · intro j hj i hi
      have e : PEqualNP.MetaComplexity.NestedCover.gateAt ⟨(proc n C.gates).2, w⟩ j =
          (proc n C.gates).2[j] := by
        unfold PEqualNP.MetaComplexity.NestedCover.gateAt
        exact List.getD_eq_getElem _ _ hj
      rw [e] at hi
      exact (i3 j hj).2.2 i hi
    · intro g hg
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
      exact (i3 j hj).2.1
    · funext x
      have hBx := iB (List.ofFn x) (by simp) C.output
      rw [← hfun, hs] at hBx
      simp only [RelB] at hBx
      rw [hBx]; rfl
    · intro S v hv
      have hVx := iV S 2 C.output
      rw [hs] at hVx
      exact hVx v hv

end PEqualNP.Outside.L_meta_2471

theorem PEqualNP.Outside.L_meta_2471 :
∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 C → PEqualNP.MetaComplexity.circuitFun n C (fun _ => false) = false → (∃ x : Fin n → Bool, PEqualNP.MetaComplexity.circuitFun n C x = true) → ∃ C' : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.TopForm.IsAO2 n C' ∧ C'.size ≤ C.size ∧ PEqualNP.MetaComplexity.circuitFun n C' = PEqualNP.MetaComplexity.circuitFun n C ∧ ∀ (S : List ℕ) (v : List ℕ), v ∈ (PEqualNP.ReadK.readVectors C n S 2).getD C.output [] → ∃ v' ∈ (PEqualNP.ReadK.readVectors C' n S 2).getD C'.output [], ∀ i : ℕ, v'.getD i 0 ≤ v.getD i 0 := by
  intro n C hC h0 h1
  exact PEqualNP.Outside.L_meta_2471.final n C hC h0 h1
