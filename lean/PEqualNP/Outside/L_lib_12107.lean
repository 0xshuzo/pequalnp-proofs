import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_12107

open PEqualNP.CircuitLowerBounds

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Le (w w' : List Bool) : Prop :=
  w.length = w'.length ∧ ∀ i, w.getD i false = true → w'.getD i false = true

theorem getD_snoc (w : List Bool) (b : Bool) (i : ℕ) :
    (w ++ [b]).getD i false = if i < w.length then w.getD i false else if i = w.length then b else false := by
  simp only [List.getD_eq_getElem?_getD]
  rcases lt_trichotomy i w.length with h | h | h
  · rw [List.getElem?_append_left h]; simp [h]
  · subst h; simp
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp [show ¬ i < w.length by omega, show i ≠ w.length by omega]

theorem step_le (g : Gate) (w w' : List Bool) (h : Le w w')
    (hv : g.op.eval (g.inputs.map fun i => w.getD i false) = true →
      g.op.eval (g.inputs.map fun i => w'.getD i false) = true) :
    Le (step w g) (step w' g) := by
  refine ⟨by simp [step, h.1], ?_⟩
  intro i hi
  rw [step, getD_snoc] at hi
  rw [step, getD_snoc, ← h.1]
  split_ifs at hi ⊢ with h1 h2 <;> first | exact h.2 i hi | exact hv hi | exact hi | simp at hi

theorem step_mono (g : Gate) (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (w w' : List Bool)
    (h : Le w w') : Le (step w g) (step w' g) := by
  apply step_le g w w' h
  rcases hop with e | e
  · simp only [e, GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id]
    intro H i hi; exact h.2 i (H i hi)
  · simp only [e, GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id]
    rintro ⟨i, hi, H⟩; exact ⟨i, hi, h.2 i H⟩

theorem run_mono : ∀ (gs : List Gate), (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) →
    ∀ w w' : List Bool, Le w w' → Le (gs.foldl step w) (gs.foldl step w') := by
  intro gs
  induction gs with
  | nil => intro _ w w' h; simpa using h
  | cons g gs ih =>
    intro hgs w w' h
    simp only [List.foldl_cons]
    apply ih (fun g' hg' => hgs g' (by simp [hg']))
    exact step_mono g (hgs g (by simp)) w w' h

theorem nc_nil : PEqualNP.NotBracket.notCount ⟨[], 0⟩ = 0 := by
  simp [PEqualNP.NotBracket.notCount]

theorem nc_not (a : Gate) (t : List Gate) (ha : a.op = GateOp.not) :
    PEqualNP.NotBracket.notCount ⟨a :: t, 0⟩ = PEqualNP.NotBracket.notCount ⟨t, 0⟩ + 1 := by
  simp [PEqualNP.NotBracket.notCount, List.filter_cons, ha]

theorem nc_ne (a : Gate) (t : List Gate) (ha : a.op ≠ GateOp.not) :
    PEqualNP.NotBracket.notCount ⟨a :: t, 0⟩ = PEqualNP.NotBracket.notCount ⟨t, 0⟩ := by
  simp [PEqualNP.NotBracket.notCount, List.filter_cons, ha]

theorem nc_zero : ∀ (t : List Gate), PEqualNP.NotBracket.notCount ⟨t, 0⟩ = 0 →
    ∀ h ∈ t, h.op ≠ GateOp.not := by
  intro t
  induction t with
  | nil => intro _ h hh; simp at hh
  | cons a t ih =>
    intro hz h hh
    by_cases ha : a.op = GateOp.not
    · rw [nc_not a t ha] at hz; omega
    · rw [nc_ne a t ha] at hz
      simp only [List.mem_cons] at hh
      rcases hh with rfl | hh
      · exact ha
      · exact ih hz h hh

theorem split_one : ∀ (gs : List Gate),
    PEqualNP.NotBracket.notCount ⟨gs, 0⟩ = 1 →
    ∃ pre g post, gs = pre ++ g :: post ∧ g.op = GateOp.not ∧
      (∀ h ∈ pre, h.op ≠ GateOp.not) ∧ (∀ h ∈ post, h.op ≠ GateOp.not) := by
  intro gs
  induction gs with
  | nil => intro h; rw [nc_nil] at h; omega
  | cons a t ih =>
    intro h
    by_cases ha : a.op = GateOp.not
    · rw [nc_not a t ha] at h
      exact ⟨[], a, t, by simp, ha, by simp, nc_zero t (by omega)⟩
    · rw [nc_ne a t ha] at h
      obtain ⟨pre, g, post, e, hg, hpre, hpost⟩ := ih h
      refine ⟨a :: pre, g, post, by simp [e], hg, ?_, hpost⟩
      intro h' hh'
      simp only [List.mem_cons] at hh'
      rcases hh' with rfl | hh'
      · exact ha
      · exact hpre h' hh'

theorem nonNot (C : Circuit) (hfan : PEqualNP.MetaComplexity.FanInTwo C) (g : Gate) (hg : g ∈ C.gates)
    (hn : g.op ≠ GateOp.not) : g.op = GateOp.and ∨ g.op = GateOp.or := by
  have := (hfan g hg).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
  rcases this with e | e | e
  · exact Or.inl e
  · exact Or.inr e
  · exact absurd e hn

theorem head_mono (ins : List ℕ) (w w' : List Bool) (h : Le w w') :
    (ins.map fun i => w.getD i false).headD false = true →
    (ins.map fun i => w'.getD i false).headD false = true := by
  cases ins with
  | nil => simp
  | cons i _ => simp only [List.map_cons, List.headD_cons]; exact h.2 i

def x1 : Fin 6 → Bool := fun i => Nat.testBit 8 i
def x2 : Fin 6 → Bool := fun i => Nat.testBit 12 i
def x3 : Fin 6 → Bool := fun i => Nat.testBit 13 i
def x4 : Fin 6 → Bool := fun i => Nat.testBit 45 i

theorem le_of_lists (a b : List Bool) (hl : a.length = b.length)
    (h : ∀ i, i < a.length → a.getD i false = true → b.getD i false = true) : Le a b := by
  refine ⟨hl, fun i hi => ?_⟩
  by_cases hia : i < a.length
  · exact h i hia hi
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hi; simp at hi

theorem l12 : Le (List.ofFn x1) (List.ofFn x2) := le_of_lists _ _ (by simp) (by decide)
theorem l23 : Le (List.ofFn x2) (List.ofFn x3) := le_of_lists _ _ (by simp) (by decide)
theorem l34 : Le (List.ofFn x3) (List.ofFn x4) := le_of_lists _ _ (by simp) (by decide)

theorem t1 : (18376099377868877738 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x1) = true := by decide
theorem t2 : (18376099377868877738 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x2) = false := by decide
theorem t3 : (18376099377868877738 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x3) = true := by decide
theorem t4 : (18376099377868877738 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x4) = false := by decide

end PEqualNP.Outside.L_lib_12107

open PEqualNP.Outside.L_lib_12107 PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_lib_12107 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (18376099377868877738 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) := by
  intro C hfan hcomp
  by_contra hlt0
  have hlt : PEqualNP.NotBracket.notCount ⟨C.gates, 0⟩ < 2 := Nat.lt_of_not_le hlt0
  have v1 := (hcomp x1).trans t1
  have v2 := (hcomp x2).trans t2
  have v3 := (hcomp x3).trans t3
  have v4 := (hcomp x4).trans t4
  have hw : ∀ x : List Bool, C.wires x = C.gates.foldl step x := fun _ => rfl
  simp only [Circuit.eval, hw] at v1 v2 v3 v4

  have fall : ∀ u v : List Bool, Le (C.gates.foldl step u) (C.gates.foldl step v) →
      (C.gates.foldl step u).getD C.output false = true →
      (C.gates.foldl step v).getD C.output false = false → False := by
    intro u v h hu hv
    have := h.2 _ hu
    rw [hv] at this
    exact Bool.false_ne_true this
  interval_cases hc : PEqualNP.NotBracket.notCount ⟨C.gates, 0⟩
  · have hall : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or :=
      fun g hg => nonNot C hfan g hg (nc_zero _ hc g hg)
    exact fall _ _ (run_mono _ hall _ _ l12) v1 v2
  · obtain ⟨pre, g, post, e, hg, hpre, hpost⟩ := split_one _ hc
    have mem : ∀ h, h ∈ pre ∨ h ∈ post → h ∈ C.gates := by
      intro h hh; rw [e]; rcases hh with hh | hh <;> simp [hh]
    have mpre : ∀ h ∈ pre, h.op = GateOp.and ∨ h.op = GateOp.or :=
      fun h hh => nonNot C hfan h (mem h (Or.inl hh)) (hpre h hh)
    have mpost : ∀ h ∈ post, h.op = GateOp.and ∨ h.op = GateOp.or :=
      fun h hh => nonNot C hfan h (mem h (Or.inr hh)) (hpost h hh)
    have unfold_run : ∀ x : List Bool, C.gates.foldl step x = post.foldl step (step (pre.foldl step x) g) := by
      intro x; rw [e, List.foldl_append, List.foldl_cons]
    have W12 := run_mono pre mpre _ _ l12
    have W23 := run_mono pre mpre _ _ l23
    have W34 := run_mono pre mpre _ _ l34

    have keep : ∀ u v : List Bool, Le (pre.foldl step u) (pre.foldl step v) →
        (g.inputs.map fun i => (pre.foldl step u).getD i false).headD false =
          (g.inputs.map fun i => (pre.foldl step v).getD i false).headD false →
        Le (C.gates.foldl step u) (C.gates.foldl step v) := by
      intro u v h ha
      rw [unfold_run, unfold_run]
      apply run_mono post mpost
      apply step_le g _ _ h
      simp only [hg, GateOp.eval]
      rw [ha]; exact id
    set a1 := (g.inputs.map fun i => (pre.foldl step (List.ofFn x1)).getD i false).headD false with ha1
    set a2 := (g.inputs.map fun i => (pre.foldl step (List.ofFn x2)).getD i false).headD false with ha2
    set a3 := (g.inputs.map fun i => (pre.foldl step (List.ofFn x3)).getD i false).headD false with ha3
    set a4 := (g.inputs.map fun i => (pre.foldl step (List.ofFn x4)).getD i false).headD false with ha4
    have m12 : a1 = true → a2 = true := head_mono _ _ _ W12
    have m23 : a2 = true → a3 = true := head_mono _ _ _ W23
    have m34 : a3 = true → a4 = true := head_mono _ _ _ W34
    by_cases h12 : a1 = a2
    · exact fall _ _ (keep _ _ W12 h12) v1 v2
    · have e2 : a2 = true := by
        cases h1 : a1 <;> cases h2 : a2 <;> simp_all
      have e3 := m23 e2
      have e4 := m34 e3
      exact fall _ _ (keep _ _ W34 (e3.trans e4.symm)) v3 v4
