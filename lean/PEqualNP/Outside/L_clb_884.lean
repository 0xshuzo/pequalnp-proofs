import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_884

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-! Wires of a gate list -/

def W (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

def V (x : List Bool) (gs : List Gate) (k : ℕ) : Bool := (W gs x).getD k false

theorem W_cons (g : Gate) (gs : List Gate) (x : List Bool) :
    W (g :: gs) x = W gs (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)]) := rfl

theorem W_length (gs : List Gate) : ∀ x : List Bool, (W gs x).length = x.length + gs.length := by
  induction gs with
  | nil => intro x; rfl
  | cons g gs ih =>
    intro x
    rw [W_cons, ih, List.length_append, List.length_singleton, List.length_cons]
    omega

theorem W_keep (hs : List Gate) :
    ∀ (y : List Bool) (k : ℕ), k < y.length → (W hs y).getD k false = y.getD k false := by
  induction hs with
  | nil => intro y k _; rfl
  | cons g hs ih =>
    intro y k hk
    rw [W_cons, ih _ k (by rw [List.length_append]; omega), List.getD_append _ _ _ _ hk]

theorem W_append (gs hs : List Gate) (x : List Bool) : W (gs ++ hs) x = W hs (W gs x) := by
  unfold W
  rw [List.foldl_append]

theorem V_old (x : List Bool) (gs hs : List Gate) (k : ℕ) (hk : k < x.length + gs.length) :
    V x (gs ++ hs) k = V x gs k := by
  unfold V
  rw [W_append]
  exact W_keep hs _ k (by rw [W_length]; exact hk)

theorem V_new (x : List Bool) (gs : List Gate) (g : Gate) :
    V x (gs ++ [g]) (x.length + gs.length) = g.op.eval (g.inputs.map (V x gs)) := by
  unfold V
  rw [W_append]
  show ((W gs x) ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)]).getD _ false = _
  rw [List.getD_append_right _ _ _ _ (by rw [W_length]), W_length, Nat.sub_self]
  rfl

theorem V_input (x : List Bool) (gs : List Gate) (k : ℕ) (hk : k < x.length) :
    V x gs k = x.getD k false := W_keep gs x k hk

/-! Good gates and extensions of gate lists -/

def Good (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem good_and (l : List ℕ) (h : l.length ≤ 2) : Good ⟨GateOp.and, l⟩ :=
  ⟨Set.mem_insert _ _, h⟩

theorem good_or (l : List ℕ) (h : l.length ≤ 2) : Good ⟨GateOp.or, l⟩ :=
  ⟨Set.mem_insert_of_mem _ (Set.mem_singleton _), h⟩

def Extn (gs gs' : List Gate) (B : ℕ) : Prop :=
  ∃ extra : List Gate, gs' = gs ++ extra ∧ extra.length ≤ B ∧ ∀ g ∈ extra, Good g

theorem Extn.refl (gs : List Gate) : Extn gs gs 0 :=
  ⟨[], (List.append_nil gs).symm, le_rfl, by intro g hg; simp at hg⟩

theorem Extn.trans {a b c : List Gate} {B1 B2 : ℕ} (h1 : Extn a b B1) (h2 : Extn b c B2) :
    Extn a c (B1 + B2) := by
  obtain ⟨e1, rfl, hl1, hg1⟩ := h1
  obtain ⟨e2, rfl, hl2, hg2⟩ := h2
  refine ⟨e1 ++ e2, by rw [List.append_assoc], by rw [List.length_append]; omega, ?_⟩
  intro g hg
  rcases List.mem_append.1 hg with h | h
  · exact hg1 g h
  · exact hg2 g h

theorem Extn.mono {a b : List Gate} {B B' : ℕ} (h : Extn a b B) (hB : B ≤ B') : Extn a b B' := by
  obtain ⟨e1, h1, hl1, hg1⟩ := h
  exact ⟨e1, h1, by omega, hg1⟩

theorem Extn.push (gs : List Gate) (g : Gate) (hg : Good g) : Extn gs (gs ++ [g]) 1 :=
  ⟨[g], rfl, le_rfl, by intro g' h'; rw [List.mem_singleton] at h'; rw [h']; exact hg⟩

theorem Extn.len {a b : List Gate} {B : ℕ} (h : Extn a b B) :
    a.length ≤ b.length ∧ b.length ≤ a.length + B := by
  obtain ⟨e1, rfl, hl1, _⟩ := h
  rw [List.length_append]
  omega

theorem Extn.val {a b : List Gate} {B : ℕ} (h : Extn a b B) (x : List Bool) (k : ℕ)
    (hk : k < x.length + a.length) : V x b k = V x a k := by
  obtain ⟨e1, rfl, _, _⟩ := h
  exact V_old x a e1 k hk

theorem Extn.good {a b : List Gate} {B : ℕ} (h : Extn a b B) (ha : ∀ g ∈ a, Good g) :
    ∀ g ∈ b, Good g := by
  obtain ⟨e1, rfl, _, hg1⟩ := h
  intro g hg
  rcases List.mem_append.1 hg with h | h
  · exact ha g h
  · exact hg1 g h

/-! The two constant gates -/

def BaseOK (n : ℕ) (gs : List Gate) : Prop :=
  2 ≤ gs.length ∧ ∀ x : List Bool, x.length = n → V x gs n = true ∧ V x gs (n + 1) = false

theorem BaseOK.ext {n : ℕ} {a b : List Gate} {B : ℕ} (ha : BaseOK n a) (h : Extn a b B) :
    BaseOK n b := by
  have h2 := ha.1
  have h3 := h.len
  refine ⟨by omega, ?_⟩
  intro x hx
  rw [h.val x n (by omega), h.val x (n + 1) (by omega)]
  exact ha.2 x hx

def base0 : List Gate := [⟨GateOp.and, []⟩, ⟨GateOp.or, []⟩]

theorem base0_good : ∀ g ∈ base0, Good g := by
  intro g hg
  rcases List.mem_cons.1 hg with h | h
  · rw [h]; exact good_and _ (Nat.zero_le _)
  · rw [List.mem_singleton.1 h]; exact good_or _ (Nat.zero_le _)

theorem base0_base (n : ℕ) : BaseOK n base0 := by
  refine ⟨le_rfl, ?_⟩
  intro x hx
  subst hx
  constructor
  · have h1 := V_new x [] ⟨GateOp.and, []⟩
    have h2 := V_old x ([] ++ [⟨GateOp.and, []⟩]) [⟨GateOp.or, []⟩] (x.length + 0)
      (by rw [List.length_append, List.length_singleton]; omega)
    exact h2.trans h1
  · exact V_new x [⟨GateOp.and, []⟩] ⟨GateOp.or, []⟩

/-! Two gates at once: an and gate, then an or gate reading it -/

theorem two_gate (n : ℕ) (x : List Bool) (hx : x.length = n) (gs : List Gate) (a b r : ℕ)
    (hr : r < n + gs.length) :
    V x (gs ++ [⟨GateOp.and, [a, b]⟩, ⟨GateOp.or, [r, n + gs.length]⟩]) (n + gs.length + 1)
      = (V x gs r || (V x gs a && V x gs b)) := by
  subst hx
  have e1 : gs ++ [(⟨GateOp.and, [a, b]⟩ : Gate), ⟨GateOp.or, [r, x.length + gs.length]⟩]
      = (gs ++ [⟨GateOp.and, [a, b]⟩]) ++ [⟨GateOp.or, [r, x.length + gs.length]⟩] := by
    rw [List.append_assoc]
    rfl
  have h := V_new x (gs ++ [⟨GateOp.and, [a, b]⟩]) ⟨GateOp.or, [r, x.length + gs.length]⟩
  rw [List.length_append, List.length_singleton, ← Nat.add_assoc] at h
  rw [e1, h]
  have ha := V_new x gs ⟨GateOp.and, [a, b]⟩
  have hr' := V_old x gs [⟨GateOp.and, [a, b]⟩] r hr
  simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, List.all_cons,
    List.all_nil, id_eq, Bool.or_false, Bool.and_true] at ha ⊢
  rw [ha, hr']

theorem two_ext (gs : List Gate) (a b r c : ℕ) :
    Extn gs (gs ++ [⟨GateOp.and, [a, b]⟩, ⟨GateOp.or, [r, c]⟩]) 2 :=
  ⟨_, rfl, le_rfl, by
    intro g hg
    rcases List.mem_cons.1 hg with h | h
    · rw [h]; exact good_and _ le_rfl
    · rw [List.mem_singleton.1 h]; exact good_or _ le_rfl⟩

/-! One row update of the threshold part -/

def stepRow (n j : ℕ) : ℕ → List ℕ → List Gate → List Gate × List ℕ
  | _, [], gs => (gs, [])
  | lo, r :: rs, gs =>
    ((stepRow n j r rs (gs ++ [⟨GateOp.and, [j, lo]⟩, ⟨GateOp.or, [r, n + gs.length]⟩])).1,
      (n + gs.length + 1) ::
        (stepRow n j r rs (gs ++ [⟨GateOp.and, [j, lo]⟩, ⟨GateOp.or, [r, n + gs.length]⟩])).2)

theorem stepRow_cons (n j lo r : ℕ) (rs : List ℕ) (gs : List Gate) :
    stepRow n j lo (r :: rs) gs =
    ((stepRow n j r rs (gs ++ [⟨GateOp.and, [j, lo]⟩, ⟨GateOp.or, [r, n + gs.length]⟩])).1,
      (n + gs.length + 1) ::
        (stepRow n j r rs (gs ++ [⟨GateOp.and, [j, lo]⟩, ⟨GateOp.or, [r, n + gs.length]⟩])).2) :=
  rfl

def upd (b : Bool) : Bool → List Bool → List Bool
  | _, [] => []
  | lo, v :: vs => (v || (b && lo)) :: upd b v vs

theorem stepRow_spec (n j : ℕ) (hj : j < n) : ∀ (row : List ℕ) (lo : ℕ) (gs : List Gate),
    lo < n + gs.length → (∀ r ∈ row, r < n + gs.length) →
    Extn gs (stepRow n j lo row gs).1 (2 * row.length) ∧
    (stepRow n j lo row gs).2.length = row.length ∧
    (∀ r ∈ (stepRow n j lo row gs).2, r < n + (stepRow n j lo row gs).1.length) ∧
    ∀ x : List Bool, x.length = n →
      (stepRow n j lo row gs).2.map (V x (stepRow n j lo row gs).1)
        = upd (x.getD j false) (V x gs lo) (row.map (V x gs)) := by
  intro row
  induction row with
  | nil =>
    intro lo gs _ _
    refine ⟨Extn.refl gs, rfl, ?_, ?_⟩
    · intro r hr
      exact absurd hr (List.not_mem_nil)
    · intro x _
      rfl
  | cons r rs ih =>
    intro lo gs hlo hrow
    have hr : r < n + gs.length := hrow r (List.mem_cons_self)
    have hrs : ∀ r' ∈ rs, r' < n + gs.length := fun r' h => hrow r' (List.mem_cons_of_mem _ h)
    have hE1 : Extn gs (gs ++ [⟨GateOp.and, [j, lo]⟩, ⟨GateOp.or, [r, n + gs.length]⟩]) 2 :=
      two_ext gs j lo r (n + gs.length)
    rw [stepRow_cons]
    obtain ⟨gs1, hgs1⟩ : ∃ gs1 : List Gate,
        gs1 = gs ++ [⟨GateOp.and, [j, lo]⟩, ⟨GateOp.or, [r, n + gs.length]⟩] := ⟨_, rfl⟩
    rw [← hgs1] at hE1 ⊢
    have hlen1 : gs1.length = gs.length + 2 := by
      rw [hgs1, List.length_append]
      rfl
    obtain ⟨hE, hL, hB, hS⟩ := ih r gs1 (by omega) (fun r' h => by have := hrs r' h; omega)
    have hlen2 := hE.len
    dsimp only
    refine ⟨(hE1.trans hE).mono (by rw [List.length_cons]; omega),
      by rw [List.length_cons, List.length_cons, hL], ?_, ?_⟩
    · intro r' hr'
      rcases List.mem_cons.1 hr' with h | h
      · omega
      · exact hB r' h
    · intro x hx
      rw [List.map_cons, hS x hx, List.map_cons]
      have h1 : V x gs1 r = V x gs r := hE1.val x r (by omega)
      have h2 : rs.map (V x gs1) = rs.map (V x gs) :=
        List.map_congr_left (fun r' h => hE1.val x r' (by have := hrs r' h; omega))
      have h3 : V x (stepRow n j r rs gs1).1 (n + gs.length + 1) = V x gs1 (n + gs.length + 1) :=
        hE.val x _ (by omega)
      have h4 := two_gate n x hx gs j lo r hr
      rw [← hgs1] at h4
      have h5 : V x gs j = x.getD j false := V_input x gs j (by omega)
      rw [h1, h2, h3, h4, h5]
      rfl

/-! Threshold lists -/

def thrList (m : ℕ) : ℕ → ℕ → List Bool
  | _, 0 => []
  | k, e + 1 => decide (k + 1 ≤ m) :: thrList m (k + 1) e

theorem upd_thr (b : Bool) (m : ℕ) : ∀ (e k : ℕ),
    upd b (decide (k ≤ m)) (thrList m k e)
      = thrList (m + (if b = true then 1 else 0)) k e := by
  intro e
  induction e with
  | zero => intro k; rfl
  | succ e ih =>
    intro k
    show (decide (k + 1 ≤ m) || (b && decide (k ≤ m)))
        :: upd b (decide (k + 1 ≤ m)) (thrList m (k + 1) e)
      = decide (k + 1 ≤ m + (if b = true then 1 else 0))
        :: thrList (m + (if b = true then 1 else 0)) (k + 1) e
    rw [ih (k + 1)]
    congr 1
    cases b
    · simp
    · rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ite_true, true_and]
      omega

theorem thrList_zero : ∀ (e k : ℕ), thrList 0 k e = List.replicate e false := by
  intro e
  induction e with
  | zero => intro k; rfl
  | succ e ih =>
    intro k
    show decide (k + 1 ≤ 0) :: thrList 0 (k + 1) e = List.replicate (e + 1) false
    rw [ih (k + 1), List.replicate_succ]
    congr 1

theorem thr_out (f : ℕ → Bool) (m : ℕ) : ∀ (e k lo : ℕ) (row : List ℕ),
    row.map f = thrList m k e → f lo = decide (k ≤ m) →
    f ((lo :: row).getD e 0) = decide (k + e ≤ m) := by
  intro e
  induction e with
  | zero => intro k lo row _ h; exact h
  | succ e ih =>
    intro k lo row hrow hlo
    cases row with
    | nil => exact absurd hrow (by simp [thrList])
    | cons r rs =>
      rw [List.map_cons] at hrow
      have h1 : f r = decide (k + 1 ≤ m) := (List.cons.inj hrow).1
      have h2 : rs.map f = thrList m (k + 1) e := (List.cons.inj hrow).2
      have h3 := ih (k + 1) r rs h2 h1
      rw [List.getD_cons_succ, show k + (e + 1) = k + 1 + e by omega]
      exact h3

theorem getD_lt (B : ℕ) (l : List ℕ) (c : ℕ) (hc : c < l.length) (h : ∀ r ∈ l, r < B) :
    l.getD c 0 < B := by
  rw [List.getD_eq_getElem _ _ hc]
  exact h _ (List.getElem_mem hc)

/-! The threshold part -/

def thrBuild (n : ℕ) : List ℕ → List Gate → List ℕ → List Gate × List ℕ
  | [], gs, row => (gs, row)
  | j :: js, gs, row => thrBuild n js (stepRow n j n row gs).1 (stepRow n j n row gs).2

theorem thrBuild_cons (n j : ℕ) (js : List ℕ) (gs : List Gate) (row : List ℕ) :
    thrBuild n (j :: js) gs row
      = thrBuild n js (stepRow n j n row gs).1 (stepRow n j n row gs).2 := rfl

theorem thrBuild_spec (n : ℕ) : ∀ (js : List ℕ), (∀ j ∈ js, j < n) →
    ∀ (gs : List Gate) (row : List ℕ), BaseOK n gs → (∀ r ∈ row, r < n + gs.length) →
    Extn gs (thrBuild n js gs row).1 (2 * row.length * js.length) ∧
    (thrBuild n js gs row).2.length = row.length ∧
    (∀ r ∈ (thrBuild n js gs row).2, r < n + (thrBuild n js gs row).1.length) ∧
    ∀ x : List Bool, x.length = n → ∀ m : ℕ, row.map (V x gs) = thrList m 0 row.length →
      (thrBuild n js gs row).2.map (V x (thrBuild n js gs row).1)
        = thrList (m + js.countP (fun j => x.getD j false)) 0 row.length := by
  intro js
  induction js with
  | nil =>
    intro _ gs row _ hrow
    refine ⟨Extn.refl gs, rfl, hrow, ?_⟩
    intro x _ m h
    rw [List.countP_nil, Nat.add_zero]
    exact h
  | cons j js ih =>
    intro hjs gs row hb hrow
    have hj : j < n := hjs j (List.mem_cons_self)
    have hb2 := hb.1
    obtain ⟨hE1, hL1, hB1, hS1⟩ := stepRow_spec n j hj row n gs (by omega) hrow
    obtain ⟨hE2, hL2, hB2, hS2⟩ := ih (fun j' h => hjs j' (List.mem_cons_of_mem _ h))
      (stepRow n j n row gs).1 (stepRow n j n row gs).2 (hb.ext hE1) hB1
    rw [thrBuild_cons]
    refine ⟨(hE1.trans hE2).mono ?_, by rw [hL2, hL1], hB2, ?_⟩
    · rw [hL1, List.length_cons, Nat.mul_succ]
      omega
    · intro x hx m hm
      have h1 := hS1 x hx
      rw [hm, (hb.2 x hx).1] at h1
      have h2 := upd_thr (x.getD j false) m row.length 0
      rw [show decide (0 ≤ m) = true by simp] at h2
      rw [h2] at h1
      have h3 := hS2 x hx (m + (if x.getD j false = true then 1 else 0)) (by rw [hL1]; exact h1)
      rw [hL1] at h3
      have hc : List.countP (fun j => x.getD j false) (j :: js)
          = List.countP (fun j => x.getD j false) js
            + (if x.getD j false = true then 1 else 0) := by
        rw [List.countP_cons]
      rw [h3, hc, Nat.add_assoc, Nat.add_comm (if x.getD j false = true then 1 else 0)]

/-! The conjunction part -/

def andBuild (n : ℕ) : List ℕ → List Gate → ℕ → List Gate × ℕ
  | [], gs, acc => (gs, acc)
  | j :: js, gs, acc => andBuild n js (gs ++ [⟨GateOp.and, [acc, j]⟩]) (n + gs.length)

theorem andBuild_cons (n j : ℕ) (js : List ℕ) (gs : List Gate) (acc : ℕ) :
    andBuild n (j :: js) gs acc
      = andBuild n js (gs ++ [⟨GateOp.and, [acc, j]⟩]) (n + gs.length) := rfl

theorem andBuild_spec (n : ℕ) : ∀ (js : List ℕ), (∀ j ∈ js, j < n) →
    ∀ (gs : List Gate) (acc : ℕ), acc < n + gs.length →
    Extn gs (andBuild n js gs acc).1 js.length ∧
    (andBuild n js gs acc).2 < n + (andBuild n js gs acc).1.length ∧
    ∀ x : List Bool, x.length = n →
      V x (andBuild n js gs acc).1 (andBuild n js gs acc).2
        = (V x gs acc && js.all (fun j => x.getD j false)) := by
  intro js
  induction js with
  | nil =>
    intro _ gs acc hacc
    refine ⟨Extn.refl gs, hacc, ?_⟩
    intro x _
    show V x gs acc = (V x gs acc && true)
    rw [Bool.and_true]
  | cons j js ih =>
    intro hjs gs acc hacc
    have hj : j < n := hjs j (List.mem_cons_self)
    have hE1 : Extn gs (gs ++ [⟨GateOp.and, [acc, j]⟩]) 1 :=
      Extn.push gs _ (good_and _ le_rfl)
    have hlen1 : (gs ++ [(⟨GateOp.and, [acc, j]⟩ : Gate)]).length = gs.length + 1 := by
      rw [List.length_append]
      rfl
    obtain ⟨hE2, hB2, hS2⟩ := ih (fun j' h => hjs j' (List.mem_cons_of_mem _ h))
      (gs ++ [⟨GateOp.and, [acc, j]⟩]) (n + gs.length) (by omega)
    rw [andBuild_cons]
    refine ⟨(hE1.trans hE2).mono (by rw [List.length_cons]; omega), hB2, ?_⟩
    intro x hx
    rw [hS2 x hx]
    subst hx
    rw [V_new]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq,
      Bool.and_true]
    rw [V_input x gs j hj, Bool.and_assoc]

/-! One term -/

def finish (n : ℕ) (gs : List Gate) (acc thr res : ℕ) : List Gate × ℕ :=
  (gs ++ [⟨GateOp.and, [acc, thr]⟩, ⟨GateOp.or, [res, n + gs.length]⟩], n + gs.length + 1)

theorem finish_spec (n : ℕ) (gs : List Gate) (acc thr res : ℕ) (hres : res < n + gs.length) :
    Extn gs (finish n gs acc thr res).1 2 ∧
    (finish n gs acc thr res).2 < n + (finish n gs acc thr res).1.length ∧
    ∀ x : List Bool, x.length = n →
      V x (finish n gs acc thr res).1 (finish n gs acc thr res).2
        = (V x gs res || (V x gs acc && V x gs thr)) := by
  refine ⟨two_ext gs acc thr res (n + gs.length), ?_, ?_⟩
  · show n + gs.length + 1
      < n + (gs ++ [(⟨GateOp.and, [acc, thr]⟩ : Gate), ⟨GateOp.or, [res, n + gs.length]⟩]).length
    rw [List.length_append]
    show n + gs.length + 1 < n + (gs.length + 2)
    omega
  · intro x hx
    exact two_gate n x hx gs acc thr res hres

def thrW (n e : ℕ) (row : List ℕ) : ℕ := (n :: row).getD e 0

def termBuild (n e : ℕ) (P Q : List ℕ) (gs : List Gate) (res : ℕ) : List Gate × ℕ :=
  finish n (andBuild n P (thrBuild n Q gs (List.replicate e (n + 1))).1 n).1
    (andBuild n P (thrBuild n Q gs (List.replicate e (n + 1))).1 n).2
    (thrW n e (thrBuild n Q gs (List.replicate e (n + 1))).2) res

theorem termBuild_spec (n e : ℕ) (P Q : List ℕ) (hP : ∀ j ∈ P, j < n) (hQ : ∀ j ∈ Q, j < n)
    (gs : List Gate) (res : ℕ) (hb : BaseOK n gs) (hres : res < n + gs.length) :
    Extn gs (termBuild n e P Q gs res).1 (2 * e * Q.length + P.length + 2) ∧
    (termBuild n e P Q gs res).2 < n + (termBuild n e P Q gs res).1.length ∧
    ∀ x : List Bool, x.length = n →
      V x (termBuild n e P Q gs res).1 (termBuild n e P Q gs res).2
        = (V x gs res || (P.all (fun j => x.getD j false)
            && decide (e ≤ Q.countP (fun j => x.getD j false)))) := by
  have hb0 := hb.1
  have hrow0 : ∀ r ∈ List.replicate e (n + 1), r < n + gs.length := by
    intro r hr
    rw [List.eq_of_mem_replicate hr]
    omega
  obtain ⟨hE1, hL1, hB1, hS1⟩ := thrBuild_spec n Q hQ gs (List.replicate e (n + 1)) hb hrow0
  rw [List.length_replicate] at hE1 hL1
  unfold termBuild
  obtain ⟨t, ht⟩ : ∃ t, t = thrBuild n Q gs (List.replicate e (n + 1)) := ⟨_, rfl⟩
  rw [← ht] at hE1 hL1 hB1 hS1 ⊢
  have hb1 : BaseOK n t.1 := hb.ext hE1
  have hb10 := hb1.1
  have hlen1 := hE1.len
  obtain ⟨hE2, hB2, hS2⟩ := andBuild_spec n P hP t.1 n (by omega)
  obtain ⟨a, ha⟩ : ∃ a, a = andBuild n P t.1 n := ⟨_, rfl⟩
  rw [← ha] at hE2 hB2 hS2 ⊢
  have hlen2 := hE2.len
  have hthr1 : thrW n e t.2 < n + t.1.length := by
    apply getD_lt _ (n :: t.2) e (by rw [List.length_cons, hL1]; omega)
    intro r hr
    rcases List.mem_cons.1 hr with h | h
    · omega
    · exact hB1 r h
  obtain ⟨hE3, hB3, hS3⟩ := finish_spec n a.1 a.2 (thrW n e t.2) res (by omega)
  refine ⟨((hE1.trans hE2).trans hE3).mono (le_refl _), hB3, ?_⟩
  intro x hx
  rw [hS3 x hx, hS2 x hx, (hb1.2 x hx).1, Bool.true_and]
  have h1 : V x a.1 res = V x gs res := (hE1.trans hE2).val x res (by omega)
  have h2 : V x a.1 (thrW n e t.2) = V x t.1 (thrW n e t.2) := hE2.val x _ (by omega)
  have hrow : (List.replicate e (n + 1)).map (V x gs)
      = thrList 0 0 (List.replicate e (n + 1)).length := by
    rw [List.map_replicate, (hb.2 x hx).2, thrList_zero, List.length_replicate]
  have h3 := hS1 x hx 0 hrow
  rw [List.length_replicate] at h3
  have h4 : V x t.1 (thrW n e t.2)
      = decide (0 + e ≤ 0 + Q.countP (fun j => x.getD j false)) :=
    thr_out (V x t.1) _ e 0 n t.2 h3 (by rw [(hb1.2 x hx).1]; simp)
  rw [h1, h2, h4, Nat.zero_add, Nat.zero_add]

/-! All terms -/

def allBuild (n e : ℕ) : List (List ℕ × List ℕ) → List Gate → ℕ → List Gate × ℕ
  | [], gs, res => (gs, res)
  | T :: Ts, gs, res =>
    allBuild n e Ts (termBuild n e T.1 T.2 gs res).1 (termBuild n e T.1 T.2 gs res).2

theorem allBuild_cons (n e : ℕ) (T : List ℕ × List ℕ) (Ts : List (List ℕ × List ℕ))
    (gs : List Gate) (res : ℕ) :
    allBuild n e (T :: Ts) gs res
      = allBuild n e Ts (termBuild n e T.1 T.2 gs res).1 (termBuild n e T.1 T.2 gs res).2 := rfl

def TermOK (n : ℕ) (T : List ℕ × List ℕ) : Prop :=
  (∀ j ∈ T.1, j < n) ∧ (∀ j ∈ T.2, j < n) ∧ T.1.length ≤ n ∧ T.2.length ≤ n

theorem allBuild_spec (n e : ℕ) : ∀ (Ts : List (List ℕ × List ℕ)), (∀ T ∈ Ts, TermOK n T) →
    ∀ (gs : List Gate) (res : ℕ), BaseOK n gs → res < n + gs.length →
    Extn gs (allBuild n e Ts gs res).1 (Ts.length * (2 * n * e + n + 2)) ∧
    ∀ x : List Bool, x.length = n →
      V x (allBuild n e Ts gs res).1 (allBuild n e Ts gs res).2
        = (V x gs res || Ts.any (fun T => T.1.all (fun j => x.getD j false)
            && decide (e ≤ T.2.countP (fun j => x.getD j false)))) := by
  intro Ts
  induction Ts with
  | nil =>
    intro _ gs res _ _
    refine ⟨(Extn.refl gs).mono (Nat.zero_le _), ?_⟩
    intro x _
    show V x gs res = (V x gs res || false)
    rw [Bool.or_false]
  | cons T Ts ih =>
    intro hTs gs res hb hres
    obtain ⟨hP, hQ, hPl, hQl⟩ := hTs T (List.mem_cons_self)
    obtain ⟨hE1, hB1, hS1⟩ := termBuild_spec n e T.1 T.2 hP hQ gs res hb hres
    obtain ⟨hE2, hS2⟩ := ih (fun T' h => hTs T' (List.mem_cons_of_mem _ h)) _ _
      (hb.ext hE1) hB1
    rw [allBuild_cons]
    refine ⟨(hE1.trans hE2).mono ?_, ?_⟩
    · have h1 : 2 * e * T.2.length ≤ 2 * n * e := by
        calc 2 * e * T.2.length ≤ 2 * e * n := Nat.mul_le_mul_left _ hQl
          _ = 2 * n * e := by ring
      rw [List.length_cons, Nat.succ_mul Ts.length]
      omega
    · intro x hx
      rw [hS2 x hx, hS1 x hx, List.any_cons, Bool.or_assoc]

/-! From positions in Fin n to lists of wire indices -/

theorem getD_ofFn (n : ℕ) (x : Fin n → Bool) (i : Fin n) :
    (List.ofFn x).getD i.val false = x i := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]

theorem countP_finRange (n : ℕ) (q : Fin n → Bool) :
    (List.finRange n).countP q = (Finset.univ.filter (fun i : Fin n => q i = true)).card := by
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext i
  simp

def posL (n : ℕ) (q : Fin n → Bool) : List ℕ := ((List.finRange n).filter q).map Fin.val

theorem posL_lt (n : ℕ) (q : Fin n → Bool) : ∀ j ∈ posL n q, j < n := by
  intro j hj
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hj
  exact i.isLt

theorem posL_len (n : ℕ) (q : Fin n → Bool) : (posL n q).length ≤ n := by
  unfold posL
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [List.length_finRange])

theorem posL_all (n : ℕ) (q : Fin n → Bool) (x : Fin n → Bool) :
    (posL n q).all (fun j => (List.ofFn x).getD j false) = true
      ↔ ∀ i, q i = true → x i = true := by
  unfold posL
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    have := h i.val (List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_finRange i, hi⟩, rfl⟩)
    rw [getD_ofFn] at this
    exact this
  · intro h j hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
    rw [getD_ofFn]
    exact h i (List.mem_filter.1 hi).2

theorem posL_countP (n : ℕ) (q : Fin n → Bool) (x : Fin n → Bool) :
    (posL n q).countP (fun j => (List.ofFn x).getD j false)
      = (Finset.univ.filter (fun i : Fin n => (x i && q i) = true)).card := by
  unfold posL
  rw [List.countP_map, List.countP_filter, ← countP_finRange]
  congr 1
  funext i
  simp only [Function.comp, getD_ofFn]

def enc (n : ℕ) (T : Finset (Fin n) × Finset (Fin n)) : List ℕ × List ℕ :=
  (posL n (fun i => decide (i ∈ T.1)), posL n (fun i => decide (i ∉ T.2)))

theorem mainThm (n e top : ℕ) (f : (Fin n → Bool) → Bool)
    (terms : List (Finset (Fin n) × Finset (Fin n)))
    (H1 : ∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) →
      e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
      (Finset.univ.filter (fun i : Fin n => y i = true)).card ≤ top →
      f x = true → f y = true)
    (H2 : ∀ x : Fin n → Bool,
      e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
      (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ top →
      (f x = true ↔ ∃ T ∈ terms, (∀ i ∈ T.1, x i = true) ∧ (∀ i ∈ T.2, x i = false))) :
    ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 M ∧
      M.size ≤ terms.length * (2 * n * (e + 1) + n + 2) + 2 ∧
      ∀ x : Fin n → Bool,
        e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
        (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ top →
        M.eval (List.ofFn x) = f x := by
  obtain ⟨terms2, ht2⟩ : ∃ terms2, terms2 = terms.filter (fun T => decide (Disjoint T.1 T.2)) :=
    ⟨_, rfl⟩
  have hOK : ∀ T ∈ terms2.map (enc n), TermOK n T := by
    intro T hT
    obtain ⟨T0, _, rfl⟩ := List.mem_map.1 hT
    exact ⟨posL_lt n _, posL_lt n _, posL_len n _, posL_len n _⟩
  obtain ⟨hE, hS⟩ := allBuild_spec n e (terms2.map (enc n)) hOK base0 (n + 1) (base0_base n)
    (by show n + 1 < n + 2; omega)
  refine ⟨⟨(allBuild n e (terms2.map (enc n)) base0 (n + 1)).1,
    (allBuild n e (terms2.map (enc n)) base0 (n + 1)).2⟩, ?_, ?_, ?_⟩
  · intro g hg
    exact hE.good base0_good g hg
  · have h1 := hE.len.2
    rw [List.length_map] at h1
    have h2 : terms2.length ≤ terms.length := by
      rw [ht2]
      exact List.length_filter_le _ _
    have h3 : terms2.length * (2 * n * e + n + 2) ≤ terms.length * (2 * n * (e + 1) + n + 2) :=
      Nat.mul_le_mul h2 (by rw [Nat.mul_succ]; omega)
    have h4 : base0.length = 2 := rfl
    show (allBuild n e (terms2.map (enc n)) base0 (n + 1)).1.length ≤ _
    omega
  · intro x hlo hhi
    show V (List.ofFn x) (allBuild n e (terms2.map (enc n)) base0 (n + 1)).1
      (allBuild n e (terms2.map (enc n)) base0 (n + 1)).2 = f x
    rw [hS (List.ofFn x) List.length_ofFn, ((base0_base n).2 _ List.length_ofFn).2,
      Bool.false_or, Bool.eq_iff_iff, List.any_eq_true]
    constructor
    · rintro ⟨T, hT, hTv⟩
      obtain ⟨⟨P, N⟩, hPN, rfl⟩ := List.mem_map.1 hT
      rw [ht2] at hPN
      obtain ⟨hmem, hdec⟩ := List.mem_filter.1 hPN
      have hdisj : Disjoint P N := of_decide_eq_true hdec
      rw [Bool.and_eq_true, decide_eq_true_eq] at hTv
      obtain ⟨hall, hcnt⟩ := hTv
      have hall' : ∀ i, decide (i ∈ P) = true → x i = true := (posL_all n _ x).1 hall
      have hcnt' : e ≤ (Finset.univ.filter
          (fun i : Fin n => (x i && decide (i ∉ N)) = true)).card := by
        rw [← posL_countP n (fun i => decide (i ∉ N)) x]
        exact hcnt
      have hsub : (Finset.univ.filter (fun i : Fin n => (x i && decide (i ∉ N)) = true)).card
          ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card := by
        apply Finset.card_le_card
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨hi.1, ((Bool.and_eq_true _ _).mp hi.2).1⟩
      have hfy : f (fun i => x i && decide (i ∉ N)) = true := by
        rw [H2 (fun i => x i && decide (i ∉ N)) hcnt' (le_trans hsub hhi)]
        refine ⟨(P, N), hmem, ?_, ?_⟩
        · intro i hi
          have h1 : x i = true := hall' i (decide_eq_true hi)
          have h2 : i ∉ N := Finset.disjoint_left.1 hdisj hi
          show (x i && decide (i ∉ N)) = true
          rw [h1, decide_eq_true h2]
          rfl
        · intro i hi
          show (x i && decide (i ∉ N)) = false
          rw [decide_eq_false (not_not.2 hi), Bool.and_false]
      exact H1 (fun i => x i && decide (i ∉ N)) x
        (fun i hi => ((Bool.and_eq_true _ _).mp hi).1) hcnt' hhi hfy
    · intro hfx
      obtain ⟨⟨P, N⟩, hmem, hP, hN⟩ := (H2 x hlo hhi).1 hfx
      have hdisj : Disjoint P N := by
        rw [Finset.disjoint_left]
        intro i hi hi'
        have h1 := hP i hi
        have h2 := hN i hi'
        rw [h1] at h2
        exact Bool.noConfusion h2
      refine ⟨enc n (P, N), List.mem_map.2 ⟨(P, N), ?_, rfl⟩, ?_⟩
      · rw [ht2]
        exact List.mem_filter.2 ⟨hmem, decide_eq_true hdisj⟩
      · rw [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · exact (posL_all n _ x).2 (fun i hi => hP i (of_decide_eq_true hi))
        · have hc := posL_countP n (fun i => decide (i ∉ N)) x
          have hsub : (Finset.univ.filter (fun i : Fin n => x i = true)).card
              ≤ (Finset.univ.filter (fun i : Fin n => (x i && decide (i ∉ N)) = true)).card := by
            apply Finset.card_le_card
            intro i hi
            rw [Finset.mem_filter] at hi ⊢
            refine ⟨hi.1, ?_⟩
            have h2 : i ∉ N := by
              intro hi'
              have h3 := hN i hi'
              rw [hi.2] at h3
              exact Bool.noConfusion h3
            rw [hi.2, decide_eq_true h2]
            rfl
          show e ≤ (posL n (fun i => decide (i ∉ N))).countP
            (fun j => (List.ofFn x).getD j false)
          rw [hc]
          exact le_trans hlo hsub

end PEqualNP.Outside.L_clb_884

open PEqualNP.Outside.L_clb_884 in
theorem PEqualNP.Outside.L_clb_884 : ∀ (n e top : ℕ) (f : (Fin n → Bool) → Bool) (terms : List (Finset (Fin n) × Finset (Fin n))),
  (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) →
    e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
    (Finset.univ.filter (fun i : Fin n => y i = true)).card ≤ top →
    f x = true → f y = true) →
  (∀ x : Fin n → Bool,
    e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
    (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ top →
    (f x = true ↔ ∃ T ∈ terms, (∀ i ∈ T.1, x i = true) ∧ (∀ i ∈ T.2, x i = false))) →
  ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 M ∧
    M.size ≤ terms.length * (2 * n * (e + 1) + n + 2) + 2 ∧
    ∀ x : Fin n → Bool,
      e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
      (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ top →
      M.eval (List.ofFn x) = f x := by
  intro n e top f terms H1 H2
  exact mainThm n e top f terms H1 H2
