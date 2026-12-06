import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_763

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

private def body {n : ℕ} (D : Finset (Fin n)) (e : ℕ) : Bool :=
  decide (∃ i ∈ D, ∃ j ∈ D, i.val < j.val ∧ idx i j = e)

private def graph {n : ℕ} (a : Fin n → Bool) (D : Finset (Fin n)) :=
  row (n.choose 2) (spoke n) (stars a) (body D)

private theorem edge {n : ℕ} (a : Fin n → Bool) (D : Finset (Fin n))
    {i j : Fin n} (h : i.val < j.val) :
    (graph a D).getD (idx i j) false = true ↔
      if i.val = 0 then a j = true else i ∈ D ∧ j ∈ D := by
  have hb := idx_lt h j.isLt
  simp only [graph, row, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hb,
    Option.getD_some]
  by_cases hi : i.val = 0
  · have hp : spoke n (idx i j) = true := by
      apply decide_eq_true
      exact ⟨j, by omega, by rw [hi]⟩
    simp only [hi, ite_true] at *
    simp only [hp, ite_true, stars, decide_eq_true_eq]
    constructor
    · rintro ⟨t, ht, he, ha⟩
      have htj : t = j := Fin.ext (idx_inj ht (by omega : 0 < j.val) he).2
      rwa [← htj]
    · exact fun ha => ⟨j, by omega, rfl, ha⟩
  · have hp : spoke n (idx i j) = false := by
      apply decide_eq_false
      rintro ⟨t, ht, he⟩
      exact hi (idx_inj ht h he).1.symm
    simp only [hi, ite_false, hp, Bool.false_eq_true, body, decide_eq_true_eq]
    constructor
    · rintro ⟨u, hu, v, hv, huv, he⟩
      obtain ⟨hu', hv'⟩ := idx_inj huv h he
      exact ⟨Fin.ext hu' ▸ hu, Fin.ext hv' ▸ hv⟩
    · exact fun ⟨hi', hj⟩ => ⟨i, hi', j, hj, h, rfl⟩

private theorem query {n k : ℕ} (hk : 3 ≤ k) (z : Fin n) (hz : z.val = 0)
    (a : Fin n → Bool) (D : Finset (Fin n)) (hzD : z ∉ D) (hd : D.card = k-1) :
    (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, i.val < j.val →
      (graph a D).getD (idx i j) false = true) ↔ ∀ j ∈ D, a j = true := by
  constructor
  · rintro ⟨S, hs, hc⟩
    have hsub : S ⊆ insert z D := by
      intro i hi
      by_cases hiz : i = z
      · simp [hiz]
      have hh : 1 < (S.erase z).card := by
        by_cases h : z ∈ S
        · rw [Finset.card_erase_of_mem h]; omega
        · rw [Finset.erase_eq_of_notMem h]; omega
      obtain ⟨j, hj, hne⟩ := Finset.exists_mem_ne hh i
      obtain ⟨hjz, hjs⟩ := Finset.mem_erase.mp hj
      have hi0 : i.val ≠ 0 := fun e => hiz (Fin.ext (e.trans hz.symm))
      have hj0 : j.val ≠ 0 := fun e => hjz (Fin.ext (e.trans hz.symm))
      apply Finset.mem_insert_of_mem
      rcases lt_or_gt_of_ne (Ne.symm (Fin.val_ne_of_ne hne)) with h | h
      · have := (edge a D h).mp (hc i hi j hjs h)
        simp only [hi0, ite_false] at this
        exact this.1
      · have := (edge a D h).mp (hc j hjs i hi h)
        simp only [hj0, ite_false] at this
        exact this.2
    have he : S = insert z D := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_insert_of_notMem hzD, hd, hs]; omega)
    subst S
    intro j hj
    have h : z.val < j.val := by
      have hn : j ≠ z := fun e => hzD (e ▸ hj)
      have := Fin.val_ne_of_ne hn
      omega
    simpa [hz] using (edge a D h).mp (hc z (by simp) j (by simp [hj]) h)
  · intro ha
    refine ⟨insert z D, by rw [Finset.card_insert_of_notMem hzD, hd]; omega, ?_⟩
    intro i hi j hj h
    apply (edge a D h).mpr
    have hjz : j ≠ z := by intro e; subst j; omega
    have hjD := (Finset.mem_insert.mp hj).resolve_left hjz
    split
    · exact ha j hjD
    · rename_i hi0
      exact ⟨(Finset.mem_insert.mp hi).resolve_left (fun e => hi0 (e ▸ hz)), hjD⟩

end PEqualNP.Outside.L_clb_763

open PEqualNP.Outside.L_clb_763

theorem PEqualNP.Outside.L_clb_763 : (∀ (n k : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 54 ≤ n → 3 ≤ k → 2 * k ≤ n →
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
  C.depth (2 * n.choose 2) ≤ 3 →
  (2 * n.choose 2 ≤ C.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[C.output - 2 * n.choose 2]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
  (∀ x : List Bool, x.length = n.choose 2 →
    (C.eval (x ++ x.map (fun b => !b)) = true ↔
      ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
  n ^ 2 ≤ (13 * k * (k - 1) * C.size) ^ 3 * (Nat.log 2 C.size + 1) ^ 2) := by
  intro n k C hn hk hnk hops _ hout hcl
  let z : Fin n := ⟨0, by omega⟩

  let pad : Fin (k-2) ↪ Fin n :=
    ⟨fun i => ⟨i.val+1, by have := i.isLt; omega⟩,
     fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let P := Finset.univ.map pad
  let target (t : Fin (n-k)) : Fin n := ⟨k+t.val, by have := t.isLt; omega⟩
  let adj (r : Fin (n-k) → Bool) (j : Fin n) : Bool :=
    if h : k ≤ j.val then r ⟨j.val-k, by have := j.isLt; omega⟩ else true
  have pad_mem {j : Fin n} (h : j ∈ P) : 0 < j.val ∧ j.val < k := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h
    change 0 < i.val+1 ∧ i.val+1 < k
    have := i.isLt; omega
  let N := n.choose 2
  let sig (r : Fin (n-k) → Bool) (i : Fin C.size) :=
    msg (owner N (spoke n)) (literal N (stars (adj r))) (C.gates[i.val]'i.isLt)
  have heval (r : Fin (n-k) → Bool) (t : Fin (n-k)) :
      let D := insert (target t) P
      let x := graph (adj r) D
      C.eval (x ++ x.map (fun v => !v)) = true ↔ r t = true := by
    dsimp only
    have ht : target t ∉ P := by
      intro h
      have hh := (pad_mem h).2
      change k+t.val < k at hh
      omega
    have hz : z ∉ insert (target t) P := by
      intro h
      rcases Finset.mem_insert.mp h with h | h
      · have := congrArg Fin.val h
        change 0 = k+t.val at this
        omega
      · exact (Nat.lt_irrefl 0) (pad_mem h).1
    have hd : (insert (target t) P).card = k-1 := by
      rw [Finset.card_insert_of_notMem ht]
      simp [P]; omega
    rw [hcl _ (by simp [graph, row])]
    simp only [← Nat.choose_two_right]
    apply (query hk z rfl (adj r) _ hz hd).trans
    have hat : adj r (target t) = r t := by simp [adj, target]
    constructor
    · intro h
      rw [← hat]
      exact h _ (by simp)
    · intro h j hj
      rcases Finset.mem_insert.mp hj with rfl | hp
      · exact hat.trans h
      · simp [adj, Nat.not_le_of_lt (pad_mem hp).2]
  have hinj : Function.Injective sig := by
    intro r r' hh
    have hm : ∀ g ∈ C.gates, msg (owner N (spoke n)) (literal N (stars (adj r))) g =
        msg (owner N (spoke n)) (literal N (stars (adj r'))) g := by
      intro g hg
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
      exact congrFun hh ⟨i, hi⟩
    funext t
    have eqv := indist (b := body (insert (target t) P)) hops hout.1 hm
    exact Bool.eq_iff_iff.mpr ((heval r t).symm.trans
      ((Bool.eq_iff_iff.mp eqv).trans (heval r' t)))
  have hcard := Fintype.card_le_of_injective sig hinj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  have hs := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard
  have hbig : n ≤ 13*k*(k-1)*C.size := by
    have hcoeff : 2 ≤ 13*k*(k-1) := by
      calc
        2 ≤ 13*k := by omega
        _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
    calc
      n ≤ 2*C.size := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ hcoeff
  calc
    n^2 ≤ (13*k*(k-1)*C.size)^2 := Nat.pow_le_pow_left hbig _
    _ ≤ (13*k*(k-1)*C.size)^3 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
