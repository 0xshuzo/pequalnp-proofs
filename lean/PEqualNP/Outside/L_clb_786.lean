import PEqualNP.Defs
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Sort

namespace PEqualNP.Outside.L_clb_786

open CircuitLowerBounds

private def msg (p : ℕ → Bool) (a : ℕ → Bool) (g : Gate) : Bool :=
  g.op.eval ((g.inputs.filter p).map a)

private theorem gate_eq {p a a' u v : ℕ → Bool} {g : Gate}
    (op : g.op = .and ∨ g.op = .or)
    (hl : ∀ i, p i = true → u i = a i ∧ v i = a' i)
    (hr : ∀ i, p i = false → u i = v i)
    (hm : msg p a g = msg p a' g) :
    g.op.eval (g.inputs.map u) = g.op.eval (g.inputs.map v) := by
  apply Bool.eq_iff_iff.mpr
  replace hm := Bool.eq_iff_iff.mp hm
  rcases op with h | h
  · simp only [msg, h, GateOp.eval, List.all_map, Function.id_comp,
      List.all_eq_true, List.mem_filter] at hm ⊢
    constructor <;> intro h i hi <;> cases hp : p i <;> grind
  · simp only [msg, h, GateOp.eval, List.any_map, Function.id_comp,
      List.any_eq_true, List.mem_filter] at hm ⊢
    constructor <;> rintro ⟨i, hi, hv⟩ <;> cases hp : p i <;> grind

private theorem run_eq (gs : List Gate) (p a a' : ℕ → Bool)
    (w z : List Bool) (hsize : w.length = z.length)
    (hp : ∀ i, p i = true → i < w.length)
    (hl : ∀ i, p i = true → w.getD i false = a i ∧ z.getD i false = a' i)
    (hr : ∀ i, p i = false → w.getD i false = z.getD i false)
    (hops : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    (hm : ∀ g ∈ gs, msg p a g = msg p a' g) :
    ∀ i, p i = false →
      (gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) w).getD i false =
      (gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) z).getD i false := by
  induction gs generalizing w z with
  | nil => exact hr
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have he := gate_eq (hops g (by simp)) hl hr (hm g (by simp))
    rw [he]
    apply ih
    · simp [hsize]
    · intro i hi
      simp only [List.length_append, List.length_singleton]
      exact Nat.lt_succ_of_lt (hp i hi)
    · intro i hi
      rw [List.getD_append _ _ _ _ (hp i hi), List.getD_append _ _ _ _ (hsize ▸ hp i hi)]
      exact hl i hi
    · intro i hi
      by_cases hw : i < w.length
      · rw [List.getD_append _ _ _ _ hw, List.getD_append _ _ _ _ (hsize ▸ hw)]
        exact hr i hi
      · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), hsize]
    · exact fun g hg => hops g (by simp [hg])
    · exact fun g hg => hm g (by simp [hg])

private def row (N : ℕ) (p a b : ℕ → Bool) : List Bool :=
  List.ofFn fun i : Fin N => if p i then a i else b i

private def owner (N : ℕ) (p : ℕ → Bool) (i : ℕ) : Bool :=
  decide (i < 2*N) && p (if i < N then i else i-N)

private def literal (N : ℕ) (a : ℕ → Bool) (i : ℕ) : Bool :=
  if i < N then a i else !(a (i-N))

private theorem read_row (N : ℕ) (p a b : ℕ → Bool) (i : ℕ) :
    let x := row N p a b
    (x ++ x.map (fun v => !v)).getD i false =
      if i < 2*N then
        if owner N p i then literal N a i else literal N b i
      else false := by
  dsimp only
  by_cases h : i < N
  · rw [List.getD_append _ _ _ _ (by simpa [row] using h)]
    simp [row, owner, literal, List.getD_eq_getElem?_getD, h,
      show i < 2*N by omega]
  · rw [List.getD_append_right _ _ _ _ (by simpa [row] using Nat.le_of_not_gt h)]
    by_cases hh : i < 2*N
    · cases hv : p (i-N) <;> simp [row, List.map_ofFn, List.getD_eq_getElem?_getD,
        owner, literal, h, hh, show i-N < N by omega, hv]
    · simp [row, List.map_ofFn, List.getD_eq_getElem?_getD,
        hh, show ¬ i-N < N by omega]

private theorem indist {C : Circuit} {N : ℕ} {p a a' b : ℕ → Bool}
    (ops : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or) (ho : 2*N ≤ C.output)
    (hm : ∀ g ∈ C.gates, msg (owner N p) (literal N a) g = msg (owner N p) (literal N a') g) :
    let x := row N p a b
    let y := row N p a' b
    C.eval (x ++ x.map (fun v => !v)) = C.eval (y ++ y.map (fun v => !v)) := by
  apply run_eq C.gates (owner N p) (literal N a) (literal N a')
  · simp [row]
  · intro i hi
    simp [owner] at hi
    simp [row]; omega
  · intro i hi
    have hh : i < 2*N := by simpa [owner] using (Bool.and_eq_true_iff.mp hi).1
    rw [read_row, read_row]; simp [hh, hi]
  · intro i hi
    rw [read_row, read_row]; simp [hi]
  · exact ops
  · exact hm
  · simp [owner, Nat.not_lt.mpr ho]

private def idx (i j : ℕ) := j.choose 2 + i

private theorem idx_lt {i j l : ℕ} (h : i < j) (h' : j < l) :
    idx i j < l.choose 2 := by
  have hh := Nat.choose_le_choose 2 (show j+1 ≤ l by omega)
  rw [Nat.choose_succ_succ j 1, Nat.choose_one_right] at hh
  change j + j.choose 2 ≤ l.choose 2 at hh
  unfold idx
  omega

private theorem idx_inj {i j u v : ℕ} (h : i < j) (h' : u < v)
    (e : idx i j = idx u v) : i = u ∧ j = v := by
  have hh : j = v := by
    rcases lt_trichotomy j v with hj | hj | hj
    · have := idx_lt h hj
      unfold idx at e this; omega
    · exact hj
    · have := idx_lt h' hj
      unfold idx at e this; omega
  subst v
  exact ⟨Nat.add_left_cancel e, rfl⟩

private def spoke (n : ℕ) (e : ℕ) : Bool :=
  decide (∃ j : Fin n, 0 < j.val ∧ idx 0 j = e)

private def stars {n : ℕ} (a : Fin n → Bool) (e : ℕ) : Bool :=
  decide (∃ j : Fin n, 0 < j.val ∧ idx 0 j = e ∧ a j = true)

private abbrev Cell (m : ℕ) := Fin (m-1) × Fin m

private def body {m} (r : Cell m → Bool) (e : ℕ) : Bool :=
  decide (∃ q : Cell m, idx (q.1.val+1) (m+q.2.val) = e ∧ r q = true)

private def probe {m} (q : Cell m) :=
  stars (n := 2*m) (fun j => decide (j.val = q.1.val+1 ∨ j.val = m+q.2.val))

private def graph {m} (r : Cell m → Bool) (q : Cell m) :=
  row ((2*m).choose 2) (fun e => !(spoke (2*m) e)) (body r) (probe q)

private theorem edge {m} (r : Cell m → Bool) (q : Cell m)
    {i j : Fin (2*m)} (h : i.val < j.val) :
    (graph r q).getD (idx i j) false = true ↔
      if i.val = 0 then j.val = q.1.val+1 ∨ j.val = m+q.2.val
      else ∃ t : Cell m, i.val = t.1.val+1 ∧ j.val = m+t.2.val ∧ r t = true := by
  have hb := idx_lt h j.isLt
  simp only [graph, row, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hb,
    Option.getD_some]
  by_cases hi : i.val = 0
  · have hp : spoke (2*m) (idx i j) = true :=
      decide_eq_true ⟨j, by omega, by rw [hi]⟩
    rw [hi] at hp
    simp only [hp, Bool.not_true, Bool.false_eq_true, ite_false, hi, ite_true, probe,
      stars, decide_eq_true_eq]
    constructor
    · rintro ⟨t, ht, he, ha⟩
      have := (idx_inj ht (by omega : 0 < j.val) he).2
      rwa [← this]
    · exact fun ha => ⟨j, by omega, rfl, ha⟩
  · have hp : spoke (2*m) (idx i j) = false := by
      apply decide_eq_false
      rintro ⟨v,hv,he⟩
      exact hi (idx_inj hv h he).1.symm
    simp only [hp, Bool.not_false, ite_true, hi, ite_false, body, decide_eq_true_eq]
    constructor
    · rintro ⟨t,he,hr⟩
      have hl := t.1.isLt
      obtain ⟨ha,hb'⟩ := idx_inj (by omega : t.1.val+1 < m+t.2.val) h he
      exact ⟨t,ha.symm,hb'.symm,hr⟩
    · rintro ⟨t,ht,hv,hr⟩
      exact ⟨t, by rw [ht,hv], hr⟩

private theorem query {m} (r : Cell m → Bool) (q : Cell m) :
    (∃ S : Finset (Fin (2*m)), S.card = 3 ∧ ∀ i ∈ S, ∀ j ∈ S, i.val < j.val →
      (graph r q).getD (idx i j) false = true) ↔ r q = true := by
  have hq := q.1.isLt
  have hq' := q.2.isLt
  constructor
  · rintro ⟨S,hs,hS⟩
    let v := S.orderEmbOfFin hs
    have he (a b : Fin 3) (hab : a < b) := (edge r q (v.strictMono hab)).mp
      (hS _ (S.orderEmbOfFin_mem hs a) _ (S.orderEmbOfFin_mem hs b) (v.strictMono hab))
    have h01 := he 0 1 (by decide)
    have h12 := he 1 2 (by decide)
    have h02 := he 0 2 (by decide)
    have hv : (v 0).val < (v 1).val := v.strictMono (by decide)
    have h1 : (v 1).val ≠ 0 := by omega
    rw [ite_eq_right h1] at h12
    obtain ⟨t,ht,hb,hr⟩ := h12
    have ht' := t.1.isLt
    have hz : (v 0).val = 0 := by
      by_contra hn
      rw [ite_eq_right hn] at h01
      obtain ⟨u,_,hu,_⟩ := h01
      omega
    rw [ite_eq_left hz] at h01 h02
    have htq : t = q := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    rwa [← htq]
  · intro hr
    let z : Fin (2*m) := ⟨0,by omega⟩
    let a : Fin (2*m) := ⟨q.1.val+1, by omega⟩
    let b : Fin (2*m) := ⟨m+q.2.val, by omega⟩
    have hza : z < a := by change 0 < q.1.val+1; omega
    have hab : a < b := by change q.1.val+1 < m+q.2.val; omega
    have hzb := hza.trans hab
    refine ⟨{z,a,b}, by simp [hza.ne,hzb.ne,hab.ne], ?_⟩
    intro i hi j hj hij
    apply (edge r q hij).mpr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      simp [z,a,b] at hij ⊢ <;> first | omega | exact ⟨q.1,rfl,q.2,rfl,hr⟩

end PEqualNP.Outside.L_clb_786

open PEqualNP.Outside.L_clb_786

theorem PEqualNP.Outside.L_clb_786 : (∀ (m : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ m →
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
  C.depth (2 * (2 * m).choose 2) ≤ 3 →
  (2 * (2 * m).choose 2 ≤ C.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[C.output - 2 * (2 * m).choose 2]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.and) →
  (∀ x : List Bool, x.length = (2 * m).choose 2 →
    (C.eval (x ++ x.map (fun b => !b)) = true ↔
      ∃ S : Finset (Fin (2 * m)), S.card = 3 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
  (2 * m).choose m ≤ 4 * C.size * 2 ^ ((2 * C.size) / m)) := by
  intro m C hm ops _ hout hspec
  let N := (2*m).choose 2
  let p := fun e => !(spoke (2*m) e)
  let sig (r : Cell m → Bool) (i : Fin C.size) :=
    msg (owner N p) (literal N (body r)) (C.gates[i.val]'i.isLt)
  have evalQ (r : Cell m → Bool) (q : Cell m) :
      let x := graph r q
      C.eval (x ++ x.map (fun b => !b)) = true ↔ r q = true := by
    dsimp only
    rw [hspec _ (by simp [graph,row])]
    simpa only [idx,Nat.choose_two_right] using query r q
  have hinj : Function.Injective sig := by
    intro r r' hh
    have hg : ∀ g ∈ C.gates, msg (owner N p) (literal N (body r)) g =
        msg (owner N p) (literal N (body r')) g := by
      intro g h
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem h
      exact congrFun hh ⟨i,hi⟩
    funext q
    have eqv := indist (b := probe q) ops hout.1 hg
    exact Bool.eq_iff_iff.mpr ((evalQ r q).symm.trans
      ((Bool.eq_iff_iff.mp eqv).trans (evalQ r' q)))
  have hcard := Fintype.card_le_of_injective sig hinj
  simp only [Cell,Fintype.card_fun,Fintype.card_bool,Fintype.card_prod,Fintype.card_fin] at hcard
  have hs := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard
  have hpos : 1 ≤ C.size := le_trans (Nat.mul_pos (by omega) (by omega)) hs
  have he : 2*(m-1) ≤ 2*C.size/m := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hs)
  calc
    _ ≤ 2^(2*m) := Nat.choose_le_two_pow _ _
    _ = 4 * 2^(2*(m-1)) := by rw [show 2*m = 2+2*(m-1) by omega,pow_add]; rfl
    _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) he)
