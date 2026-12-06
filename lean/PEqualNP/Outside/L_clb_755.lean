import PEqualNP.Defs
import Mathlib.Data.Finset.Sort

namespace PEqualNP.Outside.L_clb_755

open CircuitLowerBounds

def edge (i j : ℕ) := j.choose 2 + i

theorem edge_lt {i j p : ℕ} (hij : i < j) (hjp : j < p) : edge i j < p.choose 2 := by
  have h := Nat.choose_le_choose 2 (Nat.succ_le_of_lt hjp)
  rw [Nat.choose_succ_succ j 1, Nat.choose_one_right] at h
  change j + j.choose 2 ≤ p.choose 2 at h
  unfold edge
  omega

theorem edge_inj {i j a b : ℕ} (hij : i < j) (hab : a < b) (h : edge i j = edge a b) :
    i = a ∧ j = b := by
  rcases lt_trichotomy j b with hj | rfl | hb
  · have := edge_lt hij hj
    unfold edge at *; omega
  · exact ⟨Nat.add_left_cancel h, rfl⟩
  · have := edge_lt hab hb
    unfold edge at *; omega

def Triangle (n : ℕ) (x : List Bool) : Prop :=
  ∃ S : Finset (Fin n), S.card = 3 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
    x.getD (edge i j) false = true

theorem triangle_iff (n : ℕ) (x : List Bool) :
    Triangle n x ↔ ∃ i j k : ℕ, i < j ∧ j < k ∧ k < n ∧
      x.getD (edge i j) false = true ∧ x.getD (edge i k) false = true ∧
      x.getD (edge j k) false = true := by
  constructor
  · rintro ⟨s, hs, h⟩
    let f := s.orderEmbOfFin hs
    have h01 := f.strictMono (show (0 : Fin 3) < 1 by decide +kernel)
    have h12 := f.strictMono (show (1 : Fin 3) < 2 by decide +kernel)
    exact ⟨f 0, f 1, f 2, h01, h12, (f 2).isLt,
      h _ (s.orderEmbOfFin_mem hs 0) _ (s.orderEmbOfFin_mem hs 1) h01,
      h _ (s.orderEmbOfFin_mem hs 0) _ (s.orderEmbOfFin_mem hs 2) (h01.trans h12),
      h _ (s.orderEmbOfFin_mem hs 1) _ (s.orderEmbOfFin_mem hs 2) h12⟩
  · rintro ⟨i, j, k, hij, hjk, hkn, h₁, h₂, h₃⟩
    let a : Fin n := ⟨i, by omega⟩
    let b : Fin n := ⟨j, by omega⟩
    let c : Fin n := ⟨k, hkn⟩
    have hab : a < b := hij
    have hbc : b < c := hjk
    refine ⟨{a, b, c}, by simp [hab.ne, hbc.ne, (hab.trans hbc).ne], ?_⟩
    intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact h₁ | exact h₂ | exact h₃ | dsimp [a, b, c] at huv; omega

abbrev Cell (m : ℕ) := Fin m × Fin m

def matrixBit {m : ℕ} (A : Cell m → Bool) (e : ℕ) : Bool :=
  decide (∃ u : Cell m, edge u.1 (m + u.2.val) = e ∧ A u = true)

def graphBit {m : ℕ} (p : ℕ) (A : Cell m → Bool) (q : Cell m) (on : Bool) (e : ℕ) : Bool :=
  if e < p.choose 2 then matrixBit A e else
    on && decide (e - p.choose 2 = q.1.val ∨ e - p.choose 2 = m + q.2.val)

def bits (N : ℕ) (f : ℕ → Bool) := (List.range N).map f

def graph {m : ℕ} (p : ℕ) (A : Cell m → Bool) (q : Cell m) (on : Bool) :=
  bits ((p+1).choose 2) (graphBit p A q on)

theorem bits_get (N : ℕ) (f : ℕ → Bool) (i : ℕ) (hi : i < N) :
    (bits N f).getD i false = f i := by
  simp [bits, List.getD_eq_getElem?_getD, hi]

theorem internal_edge {m p : ℕ} (A : Cell m → Bool) (q : Cell m) (on : Bool)
    {i j : ℕ} (hij : i < j) (hj : j < p) :
    (graph p A q on).getD (edge i j) false = true ↔
      ∃ u : Cell m, i = u.1.val ∧ j = m + u.2.val ∧ A u = true := by
  rw [graph, bits_get _ _ _ (edge_lt hij (by omega)), graphBit, ite_eq_left (edge_lt hij hj)]
  simp only [matrixBit, decide_eq_true_eq]
  constructor
  · rintro ⟨u, he, hu⟩
    have hlt : u.1.val < m + u.2.val := by have := u.1.isLt; omega
    obtain ⟨hl, hr⟩ := edge_inj hij hlt he.symm
    exact ⟨u, hl, hr, hu⟩
  · rintro ⟨u, rfl, rfl, hu⟩
    exact ⟨u, rfl, hu⟩

theorem pivot_edge {m p : ℕ} (A : Cell m → Bool) (q : Cell m) (on : Bool)
    {i : ℕ} (hi : i < p) :
    (graph p A q on).getD (edge i p) false = true ↔
      on = true ∧ (i = q.1.val ∨ i = m + q.2.val) := by
  rw [graph, bits_get _ _ _ (edge_lt hi (Nat.lt_succ_self p))]
  simp [graphBit, edge]

theorem graph_query {m p : ℕ} (hp : 2*m ≤ p) (A : Cell m → Bool) (q : Cell m) (on : Bool) :
    Triangle (p+1) (graph p A q on) ↔ on = true ∧ A q = true := by
  rw [triangle_iff]
  have hq₁ := q.1.isLt
  have hq₂ := q.2.isLt
  constructor
  · rintro ⟨i, j, k, hij, hjk, hkn, h₁, h₂, h₃⟩
    obtain ⟨u, rfl, rfl, hu⟩ := (internal_edge A q on hij (by omega)).mp h₁
    have hu₁ := u.1.isLt
    by_cases hk : k < p
    · obtain ⟨v, hv, _, _⟩ := (internal_edge A q on hjk hk).mp h₃
      have := v.1.isLt
      omega
    · have : k = p := by omega
      subst k
      obtain ⟨hon, hleft⟩ := (pivot_edge A q on (hij.trans hjk)).mp h₂
      obtain ⟨_, hright⟩ := (pivot_edge A q on hjk).mp h₃
      have eq : u = q := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      exact ⟨hon, eq ▸ hu⟩
  · rintro ⟨hon, hA⟩
    have h₁ : q.1.val < m + q.2.val := by omega
    have h₂ : m + q.2.val < p := by omega
    exact ⟨_, _, p, h₁, h₂, Nat.lt_succ_self p,
      (internal_edge A q on h₁ h₂).mpr ⟨q, rfl, rfl, hA⟩,
      (pivot_edge A q on (h₁.trans h₂)).mpr ⟨hon, Or.inl rfl⟩,
      (pivot_edge A q on h₂).mpr ⟨hon, Or.inr rfl⟩⟩

def chunk (g : Gate) (d f : ℕ → Bool) := g.op.eval ((g.inputs.filter d).map f)

theorem chunk_congr (g : Gate) (d f f' : ℕ → Bool) (h : ∀ i, d i = true → f i = f' i) :
    chunk g d f = chunk g d f' :=
  congrArg g.op.eval (List.map_congr_left fun i hi => h i (List.mem_filter.mp hi).2)

theorem split_gate (g : Gate) (hg : g.op = .and ∨ g.op = .or) (d f : ℕ → Bool) :
    g.op.eval (g.inputs.map f) =
    g.op.eval [chunk g d f, chunk g (fun i => !(d i)) f] := by
  unfold chunk
  generalize g.inputs = l
  rcases hg with h | h
  · simp only [h, GateOp.eval, List.all_map, Function.id_comp, List.all_cons, List.all_nil,
      id_eq, Bool.and_true]
    induction l with
    | nil => rfl
    | cons i l ih =>
      cases hi : d i <;> simp [hi, ih, Bool.and_assoc, Bool.and_left_comm]
  · simp only [h, GateOp.eval, List.any_map, Function.id_comp, List.any_cons, List.any_nil,
      id_eq, Bool.or_false]
    induction l with
    | nil => rfl
    | cons i l ih =>
      cases hi : d i <;> simp [hi, ih, Bool.or_assoc, Bool.or_left_comm]

def readAt (w : List Bool) (i : ℕ) := w.getD i false

def step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map (readAt w))]

theorem append_agree {w z : List Bool} (len : w.length = z.length) (t : List Bool) (i : ℕ)
    (h : readAt w i = readAt z i) : readAt (w ++ t) i = readAt (z ++ t) i := by
  unfold readAt at *
  by_cases hi : i < w.length
  · rwa [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ (len ▸ hi)]
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), len]

theorem input_prefix (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    readAt (gs.foldl step w) i = readAt w i := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih (step w g) (by simpa [step] using Nat.lt_succ_of_lt hi)]
    exact List.getD_append _ _ _ _ hi

theorem common_tail (gs : List Gate) (d : ℕ → Bool) (w z : List Bool)
    (len : w.length = z.length) (bound : ∀ i, d i = true → i < w.length)
    (other : ∀ i, d i = false → readAt w i = readAt z i)
    (ops : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    (msgs : ∀ g ∈ gs, chunk g d (readAt w) = chunk g d (readAt z)) (t : List Bool) :
    ∃ u, gs.foldl step (w ++ t) = w ++ u ∧ gs.foldl step (z ++ t) = z ++ u := by
  induction gs generalizing t with
  | nil => exact ⟨t, rfl, rfl⟩
  | cons g gs ih =>
    have leftPart (x : List Bool) (hx : x.length = w.length) :
        chunk g d (readAt (x ++ t)) = chunk g d (readAt x) := by
      apply chunk_congr
      intro i hi
      exact List.getD_append _ _ _ _ (hx.symm ▸ bound i hi)
    have rightPart : chunk g (fun i => !(d i)) (readAt (w ++ t)) =
        chunk g (fun i => !(d i)) (readAt (z ++ t)) := by
      apply chunk_congr
      intro i hi
      exact append_agree len t i (other i (by simpa using hi))
    have op := ops g List.mem_cons_self
    have eq : g.op.eval (g.inputs.map (readAt (w ++ t))) =
        g.op.eval (g.inputs.map (readAt (z ++ t))) := by
      rw [split_gate g op d (readAt (w ++ t)), split_gate g op d (readAt (z ++ t)),
        leftPart w rfl, leftPart z len.symm, msgs g List.mem_cons_self, rightPart]
    simp only [List.foldl_cons, step, eq, List.append_assoc]
    exact ih (fun g hg => ops g (List.mem_cons_of_mem _ hg))
      (fun g hg => msgs g (List.mem_cons_of_mem _ hg)) _

def signed (x : List Bool) := x ++ x.map (fun b => !b)

def addr (N i : ℕ) := if i < N then i else i - N

def polarity (N i : ℕ) (v : Bool) := if i < N then v else !v

theorem signed_get (N : ℕ) (f : ℕ → Bool) (i : ℕ) :
    readAt (signed (bits N f)) i =
      if i < 2*N then polarity N i (f (addr N i)) else false := by
  unfold readAt signed
  by_cases h : i < N
  · rw [List.getD_append _ _ _ _ (by simpa [bits] using h), bits_get _ _ _ h]
    simp [polarity, addr, h, show i < 2*N by omega]
  · rw [List.getD_append_right _ _ _ _ (by simpa [bits] using Nat.le_of_not_gt h)]
    by_cases hh : i < 2*N
    · simp [bits, List.getD_eq_getElem?_getD, polarity, addr, h, hh, show i-N < N by omega]
    · simp [bits, List.getD_eq_getElem?_getD, hh, show ¬i-N < N by omega]

def owned (p i : ℕ) :=
  decide (i < 2*(p+1).choose 2 ∧ addr ((p+1).choose 2) i < p.choose 2)

def dataLit {m : ℕ} (p : ℕ) (A : Cell m → Bool) (i : ℕ) :=
  polarity ((p+1).choose 2) i (matrixBit A (addr ((p+1).choose 2) i))

theorem owned_get {m p : ℕ} (A : Cell m → Bool) (q : Cell m) (on : Bool) (i : ℕ)
    (h : owned p i = true) : readAt (signed (graph p A q on)) i = dataLit p A i := by
  obtain ⟨hi, ha⟩ := of_decide_eq_true h
  simp [graph, signed_get, graphBit, dataLit, hi, ha]

theorem other_get {m p : ℕ} (A B : Cell m → Bool) (q : Cell m) (on : Bool) (i : ℕ)
    (h : owned p i = false) :
    readAt (signed (graph p A q on)) i = readAt (signed (graph p B q on)) i := by
  by_cases hi : i < 2*(p+1).choose 2
  · have ha : ¬addr ((p+1).choose 2) i < p.choose 2 := by
      intro ha; simp [owned, hi, ha] at h
    simp [graph, signed_get, graphBit, hi, ha]
  · simp [graph, signed_get, hi]

def packet {m : ℕ} (p : ℕ) (C : Circuit) (A : Cell m → Bool) (j : Fin C.size) :=
  chunk (C.gates.get j) (owned p) (dataLit p A)

theorem count_gates {m p : ℕ} (hm : 0 < m) (C : Circuit)
    (ops : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or)
    (correct : ∀ (A : Cell m → Bool) (q : Cell m) (on : Bool),
      C.eval (signed (graph p A q on)) = true ↔ on = true ∧ A q = true) :
    m * m ≤ C.size := by
  have bound (A : Cell m → Bool) (q : Cell m) (on : Bool) (i : ℕ) (hi : owned p i = true) :
      i < (signed (graph p A q on)).length := by
    have hh := (of_decide_eq_true hi).1
    simp [signed, graph, bits]; omega
  have hout : owned p C.output = false := by
    cases ho : owned p C.output with
    | false => rfl
    | true =>
      let q : Cell m := (⟨0, hm⟩, ⟨0, hm⟩)
      let A : Cell m → Bool := fun _ => true
      have fixed (on : Bool) : C.eval (signed (graph p A q on)) = dataLit p A C.output :=
        (input_prefix C.gates _ C.output (bound A q on _ ho)).trans (owned_get A q on _ ho)
      have yes := (correct A q true).mpr ⟨rfl, rfl⟩
      have no := (correct A q false).mp ((fixed false).trans ((fixed true).symm.trans yes))
      exact Bool.noConfusion no.1
  have inj : Function.Injective (packet (m := m) p C) := by
    intro A B he
    funext q
    let w := signed (graph p A q true)
    let z := signed (graph p B q true)
    have len : w.length = z.length := by simp [w, z, signed, graph, bits]
    have msgs (g : Gate) (hg : g ∈ C.gates) :
        chunk g (owned p) (readAt w) = chunk g (owned p) (readAt z) := by
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hg
      exact (chunk_congr _ _ _ _ (owned_get A q true)).trans
        ((congrFun he j).trans (chunk_congr _ _ _ _ (owned_get B q true)).symm)
    obtain ⟨t, hw, hz⟩ := common_tail C.gates (owned p) w z len (bound A q true)
      (other_get A B q true) ops msgs []
    simp only [List.append_nil] at hw hz
    have eq : C.eval w = C.eval z := by
      change readAt (C.gates.foldl step w) C.output = readAt (C.gates.foldl step z) C.output
      rw [hw, hz]
      exact append_agree len t _ (other_get A B q true _ hout)
    have ha := correct A q true
    have hb := correct B q true
    simp only [true_and] at ha hb
    exact Bool.eq_iff_iff.mpr (ha.symm.trans ((iff_of_eq (congrArg (· = true) eq)).trans hb))
  have enc := Fintype.card_le_of_injective _ inj
  have pow : 2 ^ (m*m) ≤ 2 ^ C.size := by
    simpa only [Cell, Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin] using enc
  exact (Nat.pow_le_pow_iff_right (by decide +kernel : 1 < 2)).mp pow

end PEqualNP.Outside.L_clb_755

open PEqualNP.Outside.L_clb_755

theorem PEqualNP.Outside.L_clb_755 : (∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 3 ≤ n →
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
  C.depth (2 * n.choose 2) ≤ 3 →
  (∀ x : List Bool, x.length = n.choose 2 →
    (C.eval (x ++ x.map (fun b => !b)) = true ↔
      ∃ S : Finset (Fin n), S.card = 3 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
  c * (n : ℝ) ^ 2 ≤ (C.size : ℝ)) := by
  refine ⟨1/16, by norm_num, ?_⟩
  intro n C hn ops _ hC
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let m := p / 2
  have hm : 0 < m := by dsimp [m]; omega
  have hp : 2*m ≤ p := by dsimp [m]; omega
  have hsz := count_gates (p := p) hm C ops (by
    intro A q on
    have hc := hC (graph p A q on) (by simp [graph, bits])
    exact hc.trans (by simpa only [Triangle, edge, Nat.choose_two_right] using graph_query hp A q on))
  have hn' : (p + 1 : ℕ) ≤ 4*m := by dsimp [m]; omega
  have hnR : (p : ℝ) + 1 ≤ 4 * (m : ℝ) := by exact_mod_cast hn'
  have hsR : (m : ℝ) * m ≤ (C.size : ℝ) := by exact_mod_cast hsz
  push_cast
  nlinarith [sq_nonneg (m : ℝ), mul_self_le_mul_self (by positivity : 0 ≤ (p : ℝ) + 1) hnR]
