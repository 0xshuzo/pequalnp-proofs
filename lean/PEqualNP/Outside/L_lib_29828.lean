import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.GetD

namespace PEqualNP.Outside.L_lib_29828_aux

abbrev Vertex := Fin 13

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 9], [4, 5], [5, 10], [6, 11], [0, 12], [1, 8], [1, 2], [3, 4], [5, 6], [0, 6], [0, 1]]

def baseEdge (v w : Vertex) : Prop := w.val ∈ base.getD v.val []

instance (v w : Vertex) : Decidable (baseEdge v w) := by
  unfold baseEdge
  infer_instance

abbrev Domains := Vertex → Nat

def inMask (mask : Nat) (v : Vertex) : Prop := mask.testBit v.val = true

instance (mask : Nat) (v : Vertex) : Decidable (inMask mask v) := by
  unfold inMask
  infer_instance

def initial : Domains := fun v =>
  ([8060, 8177, 7667, 8135, 7119, 6047, 4030, 7805, 7929, 7655, 7071, 6078, 4092] : List Nat).getD v.val 0

def color (mask : Nat) (v : Vertex) : Bool := mask.testBit v.val

def Anchors (mask : Nat) : Prop := color mask 1 = true ∧ color mask 10 = false

instance (mask : Nat) : Decidable (Anchors mask) := by
  unfold Anchors
  infer_instance

abbrev Fits (D : Domains) (extra : Vertex → Vertex) : Prop :=
  ∀ v, inMask (D v) (extra v)

abbrev HasArc (extra : Vertex → Vertex) (v w : Vertex) : Prop :=
  baseEdge v w ∨ w = extra v

def Stable (extra : Vertex → Vertex) (mask : Nat) : Prop :=
  Anchors mask ∧ ∀ v, ∃ w, HasArc extra v w ∧ color mask v = color mask w

def complement (mask : Nat) : Nat := 8191 ^^^ mask

theorem bit_complement (mask : Nat) (w : Vertex) :
    (complement mask).testBit w.val = !(mask.testBit w.val) := by
  have h : (8191 : Nat).testBit w.val = true :=
    (by decide +kernel : ∀ w : Vertex, (8191 : Nat).testBit w.val = true) w
  rw [complement, Nat.testBit_xor, h, Bool.true_xor]

def outside (mask : Nat) (v : Vertex) : Nat :=
  if color mask v then complement mask else mask

theorem bit_outside (mask : Nat) (v w : Vertex) :
    inMask (outside mask v) w ↔ color mask v ≠ color mask w := by
  unfold inMask outside
  cases hv : color mask v
  · change color mask w = true ↔ false ≠ color mask w
    cases color mask w <;> decide
  · change (complement mask).testBit w.val = true ↔ true ≠ color mask w
    rw [bit_complement]
    change (!color mask w) = true ↔ true ≠ color mask w
    cases color mask w <;> decide

-- Only vertices without an original arc of their own color need their new arc.
def Covered (D : Domains) (mask : Nat) (v : Vertex) : Prop :=
  (∃ w, baseEdge v w ∧ color mask v = color mask w) ∨
    D v &&& outside mask v = 0

instance (D : Domains) (mask : Nat) (v : Vertex) : Decidable (Covered D mask v) := by
  unfold Covered
  infer_instance

theorem internal_arc {D : Domains} {extra : Vertex → Vertex} (hf : Fits D extra)
    {mask : Nat} {v : Vertex} (h : Covered D mask v) :
    ∃ w, HasArc extra v w ∧ color mask v = color mask w := by
  rcases h with ⟨w, he, hc⟩ | hzero
  · exact ⟨w, Or.inl he, hc⟩
  · refine ⟨extra v, Or.inr rfl, ?_⟩
    by_contra hn
    have hb := (bit_outside mask v (extra v)).mpr hn
    have hf' := hf v
    unfold inMask at hb hf'
    have hz := congrArg (fun n : Nat => n.testBit (extra v).val) hzero
    simp [Nat.testBit_and, hf', hb] at hz

def restrict (D : Domains) (picks : Nat) (i : Vertex) : Domains := fun v =>
  if v = i then D v &&& picks else D v

theorem fits_restrict {D : Domains} {extra : Vertex → Vertex} {i : Vertex}
    {picks : Nat} (hf : Fits D extra) (hp : inMask picks (extra i)) :
    Fits (restrict D picks i) extra := by
  intro v
  by_cases hv : v = i
  · subst v
    have hi := hf i
    unfold inMask at hi hp ⊢
    simp [restrict, Nat.testBit_and, hi, hp]
  · simpa only [restrict, ite_eq_right hv] using hf v

def StepOK (D : Domains) (mask : Nat) (i : Vertex) : Prop :=
  Anchors mask ∧ ∀ v, v ≠ i → Covered D mask v

instance (D : Domains) (mask : Nat) (i : Vertex) : Decidable (StepOK D mask i) := by
  unfold StepOK
  infer_instance

def Finish (D : Domains) (mask : Nat) : Prop := Anchors mask ∧ ∀ v, Covered D mask v

instance (D : Domains) (mask : Nat) : Decidable (Finish D mask) := by
  unfold Finish
  infer_instance

-- Each cut either supplies the walks or removes the choices at its one unchecked vertex.
def verify : Domains → List (Nat × Vertex) → Nat → Bool
  | D, [], last => decide (Finish D last)
  | D, (mask, i) :: rest, last => decide (StepOK D mask i) &&
      verify (restrict D (outside mask i) i) rest last

theorem certificate_sound (D : Domains) (steps : List (Nat × Vertex)) (last : Nat)
    (h : verify D steps last = true) (extra : Vertex → Vertex) (hf : Fits D extra) :
    ∃ mask, Stable extra mask := by
  induction steps generalizing D with
  | nil =>
    have hfin : Finish D last := of_decide_eq_true h
    exact ⟨last, hfin.1, fun v => internal_arc hf (hfin.2 v)⟩
  | cons st rest ih =>
    obtain ⟨mask, i⟩ := st
    obtain ⟨hcheck, hrest⟩ := Bool.and_eq_true_iff.mp h
    have hc : StepOK D mask i := of_decide_eq_true hcheck
    by_cases he : color mask i = color mask (extra i)
    · refine ⟨mask, hc.1, fun v => ?_⟩
      by_cases hv : v = i
      · subst v
        exact ⟨extra i, Or.inr rfl, he⟩
      · exact internal_arc hf (hc.2 v hv)
    · exact ih (restrict D (outside mask i) i) hrest
        (fits_restrict hf ((bit_outside mask i (extra i)).mpr he))

def propagation : List (Nat × Vertex) :=
  [(4202, 10), (2091, 12), (6187, 6), (919, 4), (903, 9),
    (6186, 11), (4171, 3), (391, 2), (4163, 1), (4138, 5),
    (387, 1), (7135, 5), (6218, 3), (6210, 1), (5055, 6),
    (2154, 10), (959, 12), (2967, 4), (4702, 8), (4958, 7),
    (5086, 0), (4698, 2), (4186, 9), (5063, 11), (2990, 0),
    (4934, 7), (4678, 8), (314, 5), (7143, 10), (5062, 0),
    (6314, 11), (2878, 7), (6474, 3), (6442, 11), (2622, 8),
    (4182, 4)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem verified_propagation : verify initial propagation 26 = true := by
  decide +kernel

theorem initial_edges (v w : Vertex) :
    inMask (initial v) w ↔ w ≠ v ∧ ¬ baseEdge v w :=
  (by decide +kernel : ∀ v w : Vertex, inMask (initial v) w ↔ w ≠ v ∧ ¬ baseEdge v w) v w

theorem choose_extra_arcs (M : List (List Nat)) (hM : ∀ v : Nat, v < 13 →
    (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
    (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ extra : Vertex → Vertex, Fits initial extra ∧
      ∀ v w, HasArc extra v w → w.val ∈ M.getD v.val [] := by
  classical
  have pick (v : Vertex) : ∃ w : Vertex, inMask (initial v) w ∧ w.val ∈ M.getD v.val [] := by
    have hsmall : (base.getD v.val []).toFinset.card = 2 :=
      (by decide +kernel : ∀ u : Vertex, (base.getD u.val []).toFinset.card = 2) v
    have hlarge := (hM v.val v.isLt).2.2
    have hcard : (base.getD v.val []).toFinset.card < (M.getD v.val []).toFinset.card := by omega
    obtain ⟨w, hwm, hwn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hm := List.mem_toFinset.mp hwm
    obtain ⟨hw, hd⟩ := (hM v.val v.isLt).2.1 w hm
    let u : Vertex := ⟨w, hw⟩
    have hne : u ≠ v := fun he => hd (congrArg Fin.val he)
    have hbase : ¬ baseEdge v u := fun h => hwn (List.mem_toFinset.mpr h)
    exact ⟨u, (initial_edges v u).mpr ⟨hne, hbase⟩, hm⟩
  let extra (v : Vertex) := Classical.choose (pick v)
  have he (v : Vertex) := Classical.choose_spec (pick v)
  refine ⟨extra, fun v => (he v).1, fun v w hw => ?_⟩
  rcases hw with h | rfl
  · exact (hM v.val v.isLt).1 _ h
  · exact (he v).2

theorem two_walks (M : List (List Nat)) {extra : Vertex → Vertex} {mask : Nat}
    (h : Stable extra mask) (hM : ∀ v w, HasArc extra v w → w.val ∈ M.getD v.val []) :
    ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 10 ∧
      (∀ i, p (i+1) ∈ M.getD (p i) [] ∧ q (i+1) ∈ M.getD (q i) []) ∧
      ∀ i j, p i ≠ q j := by
  classical
  let step (v : Vertex) := Classical.choose (h.2 v)
  have hs (v : Vertex) := Classical.choose_spec (h.2 v)
  let walk (v : Vertex) (i : Nat) : Vertex := Nat.rec v (fun _ x => step x) i
  have hcol (v : Vertex) (i : Nat) : color mask (walk v i) = color mask v := by
    induction i with
    | zero => rfl
    | succ i ih => exact (hs (walk v i)).2.symm.trans ih
  refine ⟨fun i => (walk 1 i).val,fun i => (walk 10 i).val,rfl,rfl,?_,?_⟩
  · intro i
    exact ⟨hM (walk 1 i) (step (walk 1 i)) (hs (walk 1 i)).1,
      hM (walk 10 i) (step (walk 10 i)) (hs (walk 10 i)).1⟩
  · intro i j heq
    have hv : walk 1 i = walk 10 j := Fin.ext heq
    have hh := (hcol 1 i).symm.trans ((congrArg (color mask) hv).trans (hcol 10 j))
    rw [h.1.1,h.1.2] at hh
    contradiction

end PEqualNP.Outside.L_lib_29828_aux

open PEqualNP.Outside.L_lib_29828_aux in
theorem PEqualNP.Outside.L_lib_29828 :
  let N : List (List ℕ) := [[1, 7], [2, 3], [3, 9], [4, 5], [5, 10], [6, 11], [0, 12], [1, 8], [1, 2], [3, 4], [5, 6], [0, 6], [0, 1]]
  ∀ M : List (List ℕ), M.length = 13 →
    (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 10 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M hLength hM
  obtain ⟨extra, hfit, hArc⟩ := choose_extra_arcs M hM
  obtain ⟨mask, hstable⟩ := certificate_sound initial propagation 26 verified_propagation extra hfit
  exact two_walks M hstable hArc
