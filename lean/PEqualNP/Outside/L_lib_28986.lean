import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.GetD

namespace PEqualNP.Outside.L_lib_28986_aux

abbrev Vertex := Fin 10

def base : List (List Nat) :=
  [[4, 6], [5, 7], [3, 8], [0, 9], [1, 5, 6], [2, 3], [1, 5], [2, 5], [0, 3], [0, 1]]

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
  ([942,861,755,502,16,979,925,859,758,508] : List Nat).getD v.val 0

def color (mask : Nat) (v : Vertex) : Bool := mask.testBit v.val

def Anchors (mask : Nat) : Prop := color mask 0 = true ∧ color mask 5 = false

instance (mask : Nat) : Decidable (Anchors mask) := by
  unfold Anchors
  infer_instance

abbrev Fits (D : Domains) (extra : Vertex → Vertex) : Prop :=
  ∀ v, inMask (D v) (extra v)

abbrev HasArc (extra : Vertex → Vertex) (v w : Vertex) : Prop :=
  baseEdge v w ∨ (v ≠ 4 ∧ w = extra v)

def Stable (extra : Vertex → Vertex) (mask : Nat) : Prop :=
  Anchors mask ∧ ∀ v, ∃ w, HasArc extra v w ∧ color mask v = color mask w

-- Only a vertex lacking an original internal arc needs a condition on its extra arc.
def Covered (D : Domains) (mask : Nat) (v : Vertex) : Prop :=
  (∃ w, baseEdge v w ∧ color mask v = color mask w) ∨
    (v ≠ 4 ∧ ∀ w : Vertex, inMask (D v) w → color mask v = color mask w)

instance (D : Domains) (mask : Nat) (v : Vertex) : Decidable (Covered D mask v) := by
  unfold Covered
  infer_instance

theorem internal_arc {D : Domains} {extra : Vertex → Vertex} (hf : Fits D extra)
    {mask : Nat} {v : Vertex} (h : Covered D mask v) :
    ∃ w, HasArc extra v w ∧ color mask v = color mask w := by
  rcases h with ⟨w,he,hc⟩ | ⟨hv,hc⟩
  · exact ⟨w,Or.inl he,hc⟩
  · exact ⟨extra v,Or.inr ⟨hv,rfl⟩,hc _ (hf v)⟩

def tighten (D : Domains) (mask : Nat) (i : Vertex) : Domains := fun v =>
  if v = i then D v &&& (if color mask v then 1023 ^^^ mask else mask) else D v

-- A step either supplies a stable partition or removes the internal choices at its last sink.
def StepOK (D : Domains) (mask : Nat) (i : Vertex) : Prop :=
  Anchors mask ∧ i ≠ 4 ∧ (∀ v, v ≠ i → Covered D mask v) ∧
    ∀ v w : Vertex, inMask (D v) w →
      (v = i → color mask v ≠ color mask w) →
      inMask (tighten D mask i v) w

instance (D : Domains) (mask : Nat) (i : Vertex) : Decidable (StepOK D mask i) := by
  unfold StepOK
  infer_instance

def Finish (D : Domains) (mask : Nat) : Prop :=
  Anchors mask ∧ ∀ v, Covered D mask v

instance (D : Domains) (mask : Nat) : Decidable (Finish D mask) := by
  unfold Finish
  infer_instance

def verify : Domains → List (Nat × Vertex) → Nat → Bool
  | D, [], last => decide (Finish D last)
  | D, (mask,i) :: rest, last => decide (StepOK D mask i) &&
      verify (tighten D mask i) rest last

theorem certificate_sound (D : Domains) (steps : List (Nat × Vertex))
    (last : Nat) (h : verify D steps last = true) (extra : Vertex → Vertex)
    (hf : Fits D extra) : ∃ mask, Stable extra mask := by
  induction steps generalizing D with
  | nil =>
    have hfin : Finish D last := of_decide_eq_true h
    exact ⟨last,hfin.1,fun v => internal_arc hf (hfin.2 v)⟩
  | cons st rest ih =>
    obtain ⟨mask,i⟩ := st
    obtain ⟨hstep,hrest⟩ := Bool.and_eq_true_iff.mp h
    have hc : StepOK D mask i := of_decide_eq_true hstep
    obtain ⟨ha,hi,hcover,hprune⟩ := hc
    by_cases he : color mask i = color mask (extra i)
    · refine ⟨mask,ha,fun v => ?_⟩
      by_cases hv : v = i
      · subst v
        exact ⟨extra i,Or.inr ⟨hi,rfl⟩,he⟩
      · exact internal_arc hf (hcover v hv)
    · exact ih (tighten D mask i) hrest
        (fun v => hprune v (extra v) (hf v) (fun hv => by subst v; exact he))

def propagation : List (Nat × Vertex) :=
  [(469,6),(585,8),(841,2),(407,9),(67,1),(455,9),(27,1),(791,3),
    (577,6),(73,8),(667,7),(451,9),(329,2),(199,9),(279,1)]

theorem verified_propagation : verify initial propagation 539 = true := by decide +kernel

theorem initial_edges (v w : Vertex) :
    inMask (initial v) w ↔
      (if v = 4 then w = 4 else w ≠ v ∧ ¬ baseEdge v w) :=
  (by decide +kernel : ∀ v w : Vertex, inMask (initial v) w ↔
    (if v = 4 then w = 4 else w ≠ v ∧ ¬ baseEdge v w)) v w

theorem choose_extra_arcs (M : List (List Nat)) (hM : ∀ v : Nat, v < 10 →
    (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
    (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ extra : Vertex → Vertex, Fits initial extra ∧
      ∀ v w, HasArc extra v w → w.val ∈ M.getD v.val [] := by
  classical
  have pick (v : Vertex) : ∃ w : Vertex, inMask (initial v) w ∧
      (v ≠ 4 → w.val ∈ M.getD v.val []) := by
    by_cases hv : v = 4
    · exact ⟨4,(initial_edges v 4).mpr (by simp [hv]),by simp [hv]⟩
    · have hsmall : (base.getD v.val []).toFinset.card = 2 :=
        (by decide +kernel : ∀ v : Vertex, v ≠ 4 → (base.getD v.val []).toFinset.card = 2) v hv
      have hlarge := (hM v.val v.isLt).2.2
      have hcard : (base.getD v.val []).toFinset.card < (M.getD v.val []).toFinset.card := by omega
      obtain ⟨w,hwm,hwn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      have hm := List.mem_toFinset.mp hwm
      obtain ⟨hw,hd⟩ := (hM v.val v.isLt).2.1 w hm
      let u : Vertex := ⟨w,hw⟩
      have hne : u ≠ v := fun he => hd (congrArg Fin.val he)
      have hbase : ¬ baseEdge v u := fun h => hwn (List.mem_toFinset.mpr h)
      exact ⟨u,(initial_edges v u).mpr (by simp [hv,hne,hbase]),fun _ => hm⟩
  let extra (v : Vertex) := Classical.choose (pick v)
  have he (v : Vertex) := Classical.choose_spec (pick v)
  refine ⟨extra,fun v => (he v).1,fun v w hw => ?_⟩
  rcases hw with h | ⟨hv,rfl⟩
  · exact (hM v.val v.isLt).1 _ h
  · exact (he v).2 hv

theorem two_walks (M : List (List Nat)) {extra : Vertex → Vertex} {mask : Nat}
    (h : Stable extra mask) (hM : ∀ v w, HasArc extra v w → w.val ∈ M.getD v.val []) :
    ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 5 ∧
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
  refine ⟨fun i => (walk 0 i).val,fun i => (walk 5 i).val,rfl,rfl,?_,?_⟩
  · intro i
    exact ⟨hM (walk 0 i) (step (walk 0 i)) (hs (walk 0 i)).1,
      hM (walk 5 i) (step (walk 5 i)) (hs (walk 5 i)).1⟩
  · intro i j heq
    have hv : walk 0 i = walk 5 j := Fin.ext heq
    have hh := (hcol 0 i).symm.trans ((congrArg (color mask) hv).trans (hcol 5 j))
    rw [h.1.1,h.1.2] at hh
    contradiction

end PEqualNP.Outside.L_lib_28986_aux

open PEqualNP.Outside.L_lib_28986_aux in
theorem PEqualNP.Outside.L_lib_28986 :
  let N : List (List ℕ) := [[4, 6], [5, 7], [3, 8], [0, 9], [1, 5, 6], [2, 3], [1, 5], [2, 5], [0, 3], [0, 1]]
  ∀ M : List (List ℕ), M.length = 10 →
    (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 5 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M hLength hM
  obtain ⟨extra,hfit,hArc⟩ := choose_extra_arcs M hM
  obtain ⟨mask,hstable⟩ := certificate_sound initial propagation 539 verified_propagation extra hfit
  exact two_walks M hstable hArc
