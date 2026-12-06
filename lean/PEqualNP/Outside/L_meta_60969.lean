import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60969

open PEqualNP.CircuitLowerBounds

def W (gs : List Gate) (x : List Bool) : List Bool := Circuit.wires ⟨gs, 0⟩ x

theorem W_nil (x : List Bool) : W [] x = x := rfl

theorem W_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)] := by
  simp [W, Circuit.wires, List.foldl_append]

theorem W_length (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W_nil]
  | append_singleton gs g ih => rw [W_snoc]; simp [ih]; omega

theorem W_prefix (gs ex : List Gate) (x : List Bool) : ∃ t, W (gs ++ ex) x = W gs x ++ t := by
  induction ex using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton ex g ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t ++ [g.op.eval (g.inputs.map fun i => (W (gs ++ ex) x).getD i false)], ?_⟩
    rw [← List.append_assoc, W_snoc, ht, List.append_assoc]

theorem W_stable (gs ex : List Gate) (x : List Bool) (j : ℕ) (hj : j < x.length + gs.length) :
    (W (gs ++ ex) x).getD j false = (W gs x).getD j false := by
  obtain ⟨t, ht⟩ := W_prefix gs ex x
  rw [ht, List.getD_append _ _ _ _ (by rw [W_length]; exact hj)]

theorem W_input (ex : List Gate) (x : List Bool) (b : ℕ) (hb : b < x.length) :
    (W ex x).getD b false = x.getD b false := by
  simpa [W_nil] using W_stable [] ex x b (by simpa using hb)

theorem top_val (gs : List Gate) (g : Gate) (x : List Bool) :
    (W (gs ++ [g]) x).getD (x.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => (W gs x).getD i false) := by
  rw [W_snoc, List.getD_append_right _ _ _ _ (by rw [W_length])]
  have e0 : x.length + gs.length - (W gs x).length = 0 := by rw [W_length]; omega
  rw [e0, List.getD_cons_zero]

theorem W_append (pre gs : List Gate) (x : List Bool) : W (pre ++ gs) x = W gs (W pre x) := by
  simp [W, Circuit.wires, List.foldl_append]

def OK (N : ℕ) (gs : List Gate) : Prop :=
  ∀ j (h : j < gs.length), (gs[j].op = GateOp.and ∨ gs[j].op = GateOp.or ∨ gs[j].op = GateOp.not) ∧ gs[j].inputs.length ≤ 2 ∧
    ∀ i ∈ gs[j].inputs, i < N + j

theorem OK_nil (N : ℕ) : OK N [] := by
  intro j h
  simp at h

theorem OK_snoc (N : ℕ) (gs : List Gate) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (u v : ℕ)
    (hok : OK N gs) (hu : u < N + gs.length) (hv : v < N + gs.length) : OK N (gs ++ [⟨op, [u, v]⟩]) := by
  intro j h
  by_cases hj : j < gs.length
  · rw [List.getElem_append_left hj]
    exact hok j hj
  · have e : j = gs.length := by
      rw [List.length_append, List.length_singleton] at h
      omega
    subst e
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    refine ⟨hop, by simp, ?_⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact hu
    · exact hv

theorem OK_ops (N : ℕ) (gs : List Gate) (hok : OK N gs) :
    ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
    g.inputs.length ≤ 2 := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  exact ⟨(hok j hj).1, (hok j hj).2.1⟩

theorem and_eval (l : List Bool) : GateOp.and.eval l = true ↔ ∀ b ∈ l, b = true := by
  simp [GateOp.eval]

theorem or_eval (l : List Bool) : GateOp.or.eval l = true ↔ ∃ b ∈ l, b = true := by
  simp [GateOp.eval]

theorem eval_step (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (a b : Bool) (r : List Bool) :
    op.eval (op.eval [a, b] :: r) = op.eval (a :: b :: r) := by
  rcases hop with rfl | rfl
  · simp [GateOp.eval, Bool.and_assoc]
  · simp [GateOp.eval, Bool.or_assoc]

theorem chain (N : ℕ) (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) :
    ∀ (l : List ℕ) (gs : List Gate) (w0 : ℕ), OK N gs → w0 < N + gs.length →
      (∀ t ∈ l, t < N + gs.length) →
      ∃ (ext : List Gate) (w : ℕ), OK N (gs ++ ext) ∧ ext.length = l.length ∧ w < N + gs.length + ext.length ∧
        (∀ g ∈ ext, g.op = op) ∧ ∀ x : List Bool, x.length = N →
          (W (gs ++ ext) x).getD w false = op.eval ((w0 :: l).map fun t => (W gs x).getD t false) := by
  intro l
  induction l with
  | nil =>
    intro gs w0 hok hw0 _
    refine ⟨[], w0, by simpa using hok, rfl, by simpa using hw0, by simp, ?_⟩
    intro x _
    rcases hop with rfl | rfl <;> simp [GateOp.eval]
  | cons t l ih =>
    intro gs w0 hok hw0 hl
    have ht : t < N + gs.length := hl t (by simp)
    have hop3 : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not := by
      rcases hop with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    obtain ⟨ext, w, hok', hlen, hw, hex, hv⟩ := ih (gs ++ [⟨op, [w0, t]⟩]) (N + gs.length)
      (OK_snoc N gs op hop3 w0 t hok hw0 ht) (by simp)
      (fun t' ht' => by
        have := hl t' (List.mem_cons_of_mem _ ht')
        rw [List.length_append, List.length_singleton]
        omega)
    have eapp : gs ++ [⟨op, [w0, t]⟩] ++ ext = gs ++ (⟨op, [w0, t]⟩ :: ext) := by simp
    refine ⟨⟨op, [w0, t]⟩ :: ext, w, by rw [← eapp]; exact hok', by simp [hlen], ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_singleton] at hw
      rw [List.length_cons]
      omega
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · rfl
      · exact hex g hg
    · intro x hx
      rw [← eapp, hv x hx]
      have htop := top_val gs ⟨op, [w0, t]⟩ x
      rw [hx] at htop
      have hmap : (l.map fun t' => (W (gs ++ [⟨op, [w0, t]⟩]) x).getD t' false) =
          l.map fun t' => (W gs x).getD t' false := by
        apply List.map_congr_left
        intro t' ht'
        exact W_stable gs _ x t' (by rw [hx]; exact hl t' (List.mem_cons_of_mem _ ht'))
      rw [List.map_cons, htop, hmap]
      simp only [List.map_cons, List.map_nil]
      exact eval_step op hop _ _ _

theorem multi (N : ℕ) (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) {ι : Type} [DecidableEq ι]
    (L : ι → List ℕ) : ∀ (T : Finset ι) (gs : List Gate) (c0 : ℕ), OK N gs → c0 < N + gs.length →
      (∀ a ∈ T, ∀ t ∈ L a, t < N + gs.length) →
      ∃ (ext : List Gate) (wire : ι → ℕ), OK N (gs ++ ext) ∧ ext.length = ∑ a ∈ T, (L a).length ∧
        (∀ g ∈ ext, g.op = op) ∧ ∀ a ∈ T, wire a < N + gs.length + ext.length ∧ ∀ x : List Bool, x.length = N →
          (W (gs ++ ext) x).getD (wire a) false = op.eval ((c0 :: L a).map fun t => (W gs x).getD t false) := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro gs c0 hok _ _
    exact ⟨[], fun _ => 0, by simpa using hok, by simp, by simp, by simp⟩
  | insert a T ha ih =>
    intro gs c0 hok hc hL
    obtain ⟨ext, wire, hok1, hlen1, hex1, hw1⟩ := ih gs c0 hok hc
      (fun a' ha' => hL a' (Finset.mem_insert_of_mem ha'))
    obtain ⟨ext2, w, hok2, hlen2, hw, hex2, hv⟩ := chain N op hop (L a) (gs ++ ext) c0 hok1
      (by rw [List.length_append]; omega)
      (fun t ht => by
        have := hL a (Finset.mem_insert_self a T) t ht
        rw [List.length_append]
        omega)
    refine ⟨ext ++ ext2, Function.update wire a w, by rw [← List.append_assoc]; exact hok2, ?_, ?_, ?_⟩
    · rw [Finset.sum_insert ha, List.length_append, hlen1, hlen2]
      omega
    · intro g hg
      rcases List.mem_append.mp hg with h | h
      · exact hex1 g h
      · exact hex2 g h
    · intro a' ha'
      by_cases e : a' = a
      · subst e
        rw [Function.update_self]
        refine ⟨by rw [List.length_append] at hw ⊢; omega, ?_⟩
        intro x hx
        rw [← List.append_assoc, hv x hx]
        congr 1
        apply List.map_congr_left
        intro t ht
        refine W_stable gs ext x t ?_
        rw [hx]
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hc
        · exact hL a' (Finset.mem_insert_self a' T) t ht
      · rw [Function.update_of_ne e]
        obtain ⟨hb, hv'⟩ := hw1 a' (Finset.mem_of_mem_insert_of_ne ha' e)
        refine ⟨by rw [List.length_append]; omega, ?_⟩
        intro x hx
        rw [← List.append_assoc, W_stable (gs ++ ext) ext2 x (wire a') (by
          rw [hx, List.length_append]
          omega), hv' x hx]

theorem flat_len (n : ℕ) : ∀ (k : ℕ) (f : Fin k → Fin n → Bool),
    (List.ofFn (fun i => List.ofFn (fun j => f i j))).flatten.length = k * n := by
  intro k
  induction k with
  | zero => intro f; simp
  | succ k ih =>
    intro f
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn, ih]
    ring

theorem flat_get (n : ℕ) : ∀ (k : ℕ) (f : Fin k → Fin n → Bool) (i : Fin k) (j : Fin n),
    (List.ofFn (fun i => List.ofFn (fun j => f i j))).flatten.getD (i.val * n + j.val) false = f i j := by
  intro k
  induction k with
  | zero => intro f i; exact i.elim0
  | succ k ih =>
    intro f i j
    rw [List.ofFn_succ, List.flatten_cons]
    induction i using Fin.cases with
    | zero =>
      rw [List.getD_append _ _ _ _ (by simp)]
      simp
    | succ i =>
      rw [List.getD_append_right _ _ _ _ (by
        rw [List.length_ofFn, Fin.val_succ]
        nlinarith)]
      have e : (i.succ.val * n + j.val) - (List.ofFn (fun j => f 0 j)).length = i.val * n + j.val := by
        rw [List.length_ofFn, Fin.val_succ, Nat.add_mul, Nat.one_mul]
        omega
      rw [e]
      exact ih (fun i j => f i.succ j) i j

def inp (k n : ℕ) (x : Fin k → Finset (Fin n)) : List Bool :=
  (List.ofFn (fun i => List.ofFn (fun j => decide (j ∈ x i)))).flatten ++ [false, true]

theorem inp_len (k n : ℕ) (x : Fin k → Finset (Fin n)) : (inp k n x).length = k * n + 2 := by
  rw [inp, List.length_append, flat_len]
  rfl

theorem idx_lt {k n : ℕ} (i : Fin k) (j : Fin n) : i.val * n + j.val < k * n := by
  have h1 : (i.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n i.2
  have h2 := j.2
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

theorem inp_lab (k n : ℕ) (x : Fin k → Finset (Fin n)) (i : Fin k) (j : Fin n) :
    (inp k n x).getD (i.val * n + j.val) false = decide (j ∈ x i) := by
  rw [inp, List.getD_append _ _ _ _ (by rw [flat_len]; exact idx_lt i j)]
  exact flat_get n k (fun i j => decide (j ∈ x i)) i j

theorem inp_false (k n : ℕ) (x : Fin k → Finset (Fin n)) : (inp k n x).getD (k * n) false = false := by
  rw [inp, List.getD_append_right _ _ _ _ (by rw [flat_len]), flat_len]
  simp

theorem inp_true (k n : ℕ) (x : Fin k → Finset (Fin n)) : (inp k n x).getD (k * n + 1) false = true := by
  rw [inp, List.getD_append_right _ _ _ _ (by rw [flat_len]; omega), flat_len]
  simp

theorem inp_mono (k n : ℕ) (x y : Fin k → Finset (Fin n)) (hxy : ∀ i, x i ⊆ y i) :
    ∀ t, (inp k n x).getD t false = true → (inp k n y).getD t false = true := by
  intro t
  by_cases ht : t < k * n
  · have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        simp at ht
      · exact h
    have hi : t / n < k := by
      rw [Nat.div_lt_iff_lt_mul hn]
      exact ht
    have e : t = (⟨t / n, hi⟩ : Fin k).val * n + (⟨t % n, Nat.mod_lt t hn⟩ : Fin n).val := by
      show t = t / n * n + t % n
      rw [Nat.mul_comm]
      exact (Nat.div_add_mod t n).symm
    rw [e, inp_lab, inp_lab]
    intro h
    exact decide_eq_true (hxy _ (of_decide_eq_true h))
  · rw [inp, inp, List.getD_append_right _ _ _ _ (by rw [flat_len]; omega),
      List.getD_append_right _ _ _ _ (by rw [flat_len]; omega), flat_len, flat_len]
    exact id

theorem fiber_count {k n : ℕ} (F : Finset (Fin k → Fin n)) :
    ∑ ij : Fin k × Fin n, (F.filter (fun a => a ij.1 = ij.2)).card = k * F.card := by
  classical
  rw [Fintype.sum_prod_type]
  have h : ∀ i : Fin k, ∑ j : Fin n, (F.filter (fun a => a i = j)).card = F.card := by
    intro i
    exact (Finset.card_eq_sum_card_fiberwise (s := F) (f := fun a : Fin k → Fin n => a i) (t := Finset.univ)
      (fun a _ => Finset.mem_univ _)).symm
  simp [h]

theorem ncApp (G T : List Gate) (a b c : ℕ) : PEqualNP.NotBracket.notCount ⟨G ++ T, a⟩ =
    PEqualNP.NotBracket.notCount ⟨G, b⟩ + PEqualNP.NotBracket.notCount ⟨T, c⟩ := by
  simp [PEqualNP.NotBracket.notCount, List.filter_append]

theorem ncOneNot (g : Gate) (a : ℕ) (h : g.op = GateOp.not) :
    PEqualNP.NotBracket.notCount ⟨[g], a⟩ = 1 := by
  simp [PEqualNP.NotBracket.notCount, h]

theorem ncOneOther (g : Gate) (a : ℕ) (h : g.op ≠ GateOp.not) :
    PEqualNP.NotBracket.notCount ⟨[g], a⟩ = 0 := by
  simp [PEqualNP.NotBracket.notCount, h]

theorem nc_zero (gs : List Gate) (a : ℕ) (h : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    PEqualNP.NotBracket.notCount ⟨gs, a⟩ = 0 := by
  induction gs with
  | nil => simp [PEqualNP.NotBracket.notCount]
  | cons g gs ih =>
    have e := ncApp [g] gs a a a
    rw [List.singleton_append] at e
    rw [e, ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')),
      ncOneOther g a (by rcases h g (by simp) with h' | h' <;> simp [h'])]

theorem inp0 (n : ℕ) (x : Fin 2 → Finset (Fin n)) (j : Fin n) :
    (inp 2 n x).getD j.val false = decide (j ∈ x 0) := by
  have := inp_lab 2 n x 0 j
  simpa using this

theorem inp1 (n : ℕ) (x : Fin 2 → Finset (Fin n)) (j : Fin n) :
    (inp 2 n x).getD (n + j.val) false = decide (j ∈ x 1) := by
  have := inp_lab 2 n x 1 j
  simpa using this

theorem build (n : ℕ) (F Bu : Finset (Fin 2 → Fin n)) :
    ∃ (gs : List Gate) (out : ℕ) (tap : Fin 2 → Fin n → ℕ), OK (2 * n + 2) gs ∧
      PEqualNP.NotBracket.notCount ⟨gs, out⟩ ≤ 1 ∧
      gs.length ≤ 8 * F.card + 1 ∧ out < 2 * n + 2 + gs.length ∧
      (∀ i j, tap i j < 2 * n + 2 + gs.length) ∧
      ∀ x : Fin 2 → Finset (Fin n),
        ((W gs (inp 2 n x)).getD out false = true ↔ ∃ a ∈ F, ∀ i, a i ∈ x i) ∧
        ∀ i j, ((W gs (inp 2 n x)).getD (tap i j) false = true ↔
          ∃ a ∈ F, (∀ i, a i ∈ x i) ∧ a i = j ∧
            (a ∈ Bu ∨ ¬ ∃ b ∈ F, b ∈ Bu ∧ ∀ i, b i ∈ x i)) := by
  classical
  have hlen : ∀ x : Fin 2 → Finset (Fin n), (inp 2 n x).length = 2 * n + 2 := inp_len 2 n
  have hlive : ∀ (a : Fin 2 → Fin n) (x : Fin 2 → Finset (Fin n)), (∀ i, a i ∈ x i) ↔ a 0 ∈ x 0 ∧ a 1 ∈ x 1 := by
    intro a x
    constructor
    · intro h; exact ⟨h 0, h 1⟩
    · intro h i; fin_cases i
      · exact h.1
      · exact h.2

  obtain ⟨e1, t, hok1, hl1, hop1, ht1⟩ := multi (2 * n + 2) GateOp.and (Or.inl rfl)
    (fun a : Fin 2 → Fin n => [(a 0).val, n + (a 1).val]) F [] (2 * n + 1) (OK_nil _) (by simp)
    (by
      intro a _ s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      have := (a 0).2; have := (a 1).2
      simp only [List.length_nil]
      omega)
  simp only [List.nil_append, List.length_nil, Nat.add_zero] at hok1 hl1 ht1
  have hl1' : e1.length = 2 * F.card := by rw [hl1]; simp [Finset.sum_const, Nat.mul_comm]
  have hT1 : ∀ a ∈ F, ∀ x : Fin 2 → Finset (Fin n),
      ((W e1 (inp 2 n x)).getD (t a) false = true ↔ ∀ i, a i ∈ x i) := by
    intro a ha x
    rw [(ht1 a ha).2 _ (hlen x), and_eval, hlive]
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, W_nil]
    rw [inp_true 2 n x, inp0, inp1]
    simp

  obtain ⟨e2, c, hok2, hl2, hc2, hop2, hv2⟩ := chain (2 * n + 2) GateOp.or (Or.inr rfl)
    ((F.filter (fun a => a ∈ Bu)).toList.map t) e1 (2 * n) hok1 (by omega)
    (by
      intro s hs
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
      have := (ht1 a (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).1).1
      omega)
  have hl2' : e2.length ≤ F.card := by
    rw [hl2, List.length_map, Finset.length_toList]
    exact Finset.card_filter_le _ _
  have hC2 : ∀ x : Fin 2 → Finset (Fin n),
      ((W (e1 ++ e2) (inp 2 n x)).getD c false = true ↔ ∃ b ∈ F, b ∈ Bu ∧ ∀ i, b i ∈ x i) := by
    intro x
    rw [hv2 _ (hlen x), or_eval]
    constructor
    · rintro ⟨b, hb, hbt⟩
      simp only [List.map_cons, List.mem_cons, List.map_map] at hb
      rcases hb with rfl | hb
      · rw [W_input _ _ _ (by rw [hlen]; omega)] at hbt
        have := inp_false 2 n x
        rw [this] at hbt
        exact absurd hbt (by simp)
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
        have ha' := Finset.mem_filter.mp (Finset.mem_toList.mp ha)
        exact ⟨a, ha'.1, ha'.2, (hT1 a ha'.1 x).mp hbt⟩
    · rintro ⟨b, hbF, hbB, hbx⟩
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t b, List.mem_map.mpr
        ⟨b, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hbF, hbB⟩), rfl⟩, rfl⟩), (hT1 b hbF x).mpr hbx⟩

  have hok3 : OK (2 * n + 2) (e1 ++ e2 ++ [⟨GateOp.not, [c, c]⟩]) :=
    OK_snoc _ _ GateOp.not (Or.inr (Or.inr rfl)) c c hok2 (by rw [List.length_append]; omega)
      (by rw [List.length_append]; omega)
  have hnc : ∀ x : Fin 2 → Finset (Fin n),
      ((W (e1 ++ e2 ++ [⟨GateOp.not, [c, c]⟩]) (inp 2 n x)).getD (2 * n + 2 + (e1 ++ e2).length) false = true
        ↔ ¬ ∃ b ∈ F, b ∈ Bu ∧ ∀ i, b i ∈ x i) := by
    intro x
    have h := top_val (e1 ++ e2) ⟨GateOp.not, [c, c]⟩ (inp 2 n x)
    rw [hlen] at h
    rw [h, ← hC2 x]
    simp [GateOp.eval]
  set G3 := e1 ++ e2 ++ [⟨GateOp.not, [c, c]⟩] with hG3
  have hG3l : G3.length = e1.length + e2.length + 1 := by simp [hG3, Nat.add_assoc]
  set nw := 2 * n + 2 + (e1 ++ e2).length with hnw

  obtain ⟨e4, s, hok4, hl4, hop4, hs4⟩ := multi (2 * n + 2) GateOp.and (Or.inl rfl)
    (fun a : Fin 2 → Fin n => [t a, if a ∈ Bu then 2 * n + 1 else nw]) F G3 (2 * n + 1) hok3
    (by omega)
    (by
      intro a ha r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      have := (ht1 a ha).1
      rcases hr with rfl | rfl
      · omega
      · split_ifs
        · omega
        · rw [hnw, hG3l, List.length_append]; omega)
  have hl4' : e4.length = 2 * F.card := by rw [hl4]; simp [Finset.sum_const, Nat.mul_comm]
  have hS4 : ∀ a ∈ F, ∀ x : Fin 2 → Finset (Fin n),
      ((W (G3 ++ e4) (inp 2 n x)).getD (s a) false = true ↔
        (∀ i, a i ∈ x i) ∧ (a ∈ Bu ∨ ¬ ∃ b ∈ F, b ∈ Bu ∧ ∀ i, b i ∈ x i)) := by
    intro a ha x
    rw [(hs4 a ha).2 _ (hlen x), and_eval]
    have e0 : (W G3 (inp 2 n x)).getD (2 * n + 1) false = true := by
      rw [W_input _ _ _ (by rw [hlen]; omega)]; exact inp_true 2 n x
    have et : (W G3 (inp 2 n x)).getD (t a) false = (W e1 (inp 2 n x)).getD (t a) false := by
      rw [hG3, List.append_assoc]
      exact W_stable e1 _ _ _ (by rw [hlen]; exact (ht1 a ha).1)
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, e0, true_and, et, hT1 a ha x]
    by_cases hB : a ∈ Bu
    · simp only [hB, ite_true, e0]; simp
    · simp only [hB, ite_false, false_or]
      rw [hnc x]
  set G4 := G3 ++ e4 with hG4

  obtain ⟨e5, out, hok5, hl5, hout5, hop5, hv5⟩ := chain (2 * n + 2) GateOp.or (Or.inr rfl)
    (F.toList.map t) G4 (2 * n) hok4 (by omega)
    (by
      intro r hr
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
      have := (ht1 a (Finset.mem_toList.mp ha)).1
      rw [hG4, List.length_append, hG3l]; omega)
  have hl5' : e5.length = F.card := by rw [hl5, List.length_map, Finset.length_toList]
  have hO : ∀ x : Fin 2 → Finset (Fin n),
      ((W (G4 ++ e5) (inp 2 n x)).getD out false = true ↔ ∃ a ∈ F, ∀ i, a i ∈ x i) := by
    intro x
    rw [hv5 _ (hlen x), or_eval]
    have et : ∀ a ∈ F, (W G4 (inp 2 n x)).getD (t a) false = (W e1 (inp 2 n x)).getD (t a) false := by
      intro a ha
      rw [hG4, hG3, List.append_assoc, List.append_assoc]
      exact W_stable e1 _ _ _ (by rw [hlen]; exact (ht1 a ha).1)
    constructor
    · rintro ⟨b, hb, hbt⟩
      simp only [List.map_cons, List.mem_cons, List.map_map] at hb
      rcases hb with rfl | hb
      · rw [W_input _ _ _ (by rw [hlen]; omega)] at hbt
        rw [inp_false 2 n x] at hbt
        exact absurd hbt (by simp)
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
        have ha' := Finset.mem_toList.mp ha
        rw [Function.comp_apply, et a ha'] at hbt
        exact ⟨a, ha', (hT1 a ha' x).mp hbt⟩
    · rintro ⟨b, hbF, hbx⟩
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t b, List.mem_map.mpr
        ⟨b, Finset.mem_toList.mpr hbF, rfl⟩, rfl⟩), ?_⟩
      rw [et b hbF]
      exact (hT1 b hbF x).mpr hbx
  set G5 := G4 ++ e5 with hG5

  obtain ⟨e6, tp, hok6, hl6, hop6, htp⟩ := multi (2 * n + 2) GateOp.or (Or.inr rfl)
    (fun ij : Fin 2 × Fin n => (F.filter (fun a => a ij.1 = ij.2)).toList.map s) Finset.univ G5 (2 * n)
    hok5 (by omega)
    (by
      intro ij _ r hr
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
      have := (hs4 a (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).1).1
      simp only [hG5, hG4, List.length_append] at this ⊢; omega)
  have hl6' : e6.length = 2 * F.card := by
    rw [hl6]
    simp only [List.length_map, Finset.length_toList]
    exact fiber_count F
  refine ⟨G5 ++ e6, out, fun i j => tp (i, j), hok6, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have e := ncApp (e1 ++ e2) ([⟨GateOp.not, [c, c]⟩] ++ e4 ++ e5 ++ e6) out out out
    have hassoc : G5 ++ e6 = e1 ++ e2 ++ ([⟨GateOp.not, [c, c]⟩] ++ e4 ++ e5 ++ e6) := by
      simp [hG5, hG4, hG3]
    rw [hassoc, e, ncApp e1 e2 out out out, nc_zero e1 out (fun g hg => Or.inl (hop1 g hg)),
      nc_zero e2 out (fun g hg => Or.inr (hop2 g hg)),
      ncApp _ e6 out out out, ncApp _ e5 out out out, ncApp _ e4 out out out,
      ncOneNot _ out rfl, nc_zero e4 out (fun g hg => Or.inl (hop4 g hg)),
      nc_zero e5 out (fun g hg => Or.inr (hop5 g hg)), nc_zero e6 out (fun g hg => Or.inr (hop6 g hg))]
  · simp only [hG5, hG4, List.length_append, hG3l, hl1', hl4', hl5', hl6']
    omega
  · simp only [hG5, List.length_append] at hout5 ⊢; omega
  · intro i j
    have := (htp (i, j) (Finset.mem_univ _)).1
    simp only [hG5, hG4, List.length_append] at this ⊢; omega
  · intro x
    refine ⟨?_, ?_⟩
    · rw [W_stable G5 e6 _ _ (by rw [hlen, hG5, List.length_append]; omega)]
      exact hO x
    · intro i j
      rw [(htp (i, j) (Finset.mem_univ _)).2 _ (hlen x), or_eval]
      have es : ∀ a ∈ F, (W G5 (inp 2 n x)).getD (s a) false = (W G4 (inp 2 n x)).getD (s a) false := by
        intro a ha
        exact W_stable G4 e5 _ _ (by rw [hlen]; have := (hs4 a ha).1; rw [hG4, List.length_append]; omega)
      constructor
      · rintro ⟨b, hb, hbt⟩
        simp only [List.map_cons, List.mem_cons, List.map_map] at hb
        rcases hb with rfl | hb
        · rw [W_input _ _ _ (by rw [hlen]; omega)] at hbt
          rw [inp_false 2 n x] at hbt
          exact absurd hbt (by simp)
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
          have ha' := Finset.mem_filter.mp (Finset.mem_toList.mp ha)
          rw [Function.comp_apply, es a ha'.1] at hbt
          obtain ⟨h1, h2⟩ := (hS4 a ha'.1 x).mp hbt
          exact ⟨a, ha'.1, h1, ha'.2, h2⟩
      · rintro ⟨a, haF, h1, haj, h2⟩
        refine ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s a, List.mem_map.mpr
          ⟨a, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨haF, haj⟩), rfl⟩, rfl⟩), ?_⟩
        rw [es a haF]
        exact (hS4 a haF x).mpr ⟨h1, h2⟩

end PEqualNP.Outside.L_meta_60969

namespace PEqualNP.Outside.L_meta_60969

def Pr (v m : ℕ) (e : Fin m → Fin v × Fin v) (a : Fin 2 → Fin (2*v+m)) : Prop :=
  ((a 0).val < v ∧ ((a 1).val = (a 0).val ∨ (a 1).val = v + (a 0).val)) ∨
    ((a 1).val < v ∧ (a 0).val = v + (a 1).val) ∨
    ∃ k : Fin m, ((a 0).val = 2*v+k.val ∧ ((a 1).val = (e k).1.val ∨ (a 1).val = (e k).2.val)) ∨
      ((a 1).val = 2*v+k.val ∧ ((a 0).val = (e k).1.val ∨ (a 0).val = (e k).2.val))

def Vx {v m : ℕ} (u : Fin v) : Fin (2*v+m) := ⟨u.val, by omega⟩
def Px {v m : ℕ} (u : Fin v) : Fin (2*v+m) := ⟨v + u.val, by omega⟩
def Ex {v m : ℕ} (k : Fin m) : Fin (2*v+m) := ⟨2*v + k.val, by omega⟩

@[simp] theorem Vx_val {v m : ℕ} (u : Fin v) : (Vx (m := m) u).val = u.val := rfl
@[simp] theorem Px_val {v m : ℕ} (u : Fin v) : (Px (m := m) u).val = v + u.val := rfl
@[simp] theorem Ex_val {v m : ℕ} (k : Fin m) : (Ex (v := v) k).val = 2*v + k.val := rfl

section
variable {v m : ℕ} {e : Fin m → Fin v × Fin v}

theorem pr_lt {a : Fin 2 → Fin (2*v+m)} (h : Pr v m e a) : (a 0).val < v ∨ (a 1).val < v := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · omega
  · omega
  · have := (e k).1.2; have := (e k).2.2; omega
  · have := (e k).1.2; have := (e k).2.2; omega

theorem pr_diag {a : Fin 2 → Fin (2*v+m)} (h : Pr v m e a) (h0 : (a 0).val < v) (h1 : (a 1).val < v) :
    a 0 = a 1 := by
  apply Fin.ext
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega

theorem pr_P0 {a : Fin 2 → Fin (2*v+m)} (h : Pr v m e a) (u : Fin v) (hu : (a 0).val = v + u.val) :
    a 1 = Vx u := by
  apply Fin.ext
  have := u.2
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · omega
  · simp; omega
  · omega
  · have := (e k).1.2; have := (e k).2.2; omega

theorem pr_P1 {a : Fin 2 → Fin (2*v+m)} (h : Pr v m e a) (u : Fin v) (hu : (a 1).val = v + u.val) :
    a 0 = Vx u := by
  apply Fin.ext
  have := u.2
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · simp; omega
  · omega
  · have := (e k).1.2; have := (e k).2.2; omega
  · omega

theorem pr_E0 {a : Fin 2 → Fin (2*v+m)} (h : Pr v m e a) (k : Fin m) (hk : (a 0).val = 2*v + k.val) :
    a 1 = Vx (e k).1 ∨ a 1 = Vx (e k).2 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨k', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · omega
  · omega
  · have e' : k' = k := Fin.ext (by omega)
    subst e'
    rcases h2 with h2 | h2
    · exact Or.inl (Fin.ext h2)
    · exact Or.inr (Fin.ext h2)
  · have := (e k').1.2; have := (e k').2.2; omega

theorem pr_E1 {a : Fin 2 → Fin (2*v+m)} (h : Pr v m e a) (k : Fin m) (hk : (a 1).val = 2*v + k.val) :
    a 0 = Vx (e k).1 ∨ a 0 = Vx (e k).2 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨k', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · omega
  · omega
  · have := (e k').1.2; have := (e k').2.2; omega
  · have e' : k' = k := Fin.ext (by omega)
    subst e'
    rcases h2 with h2 | h2
    · exact Or.inl (Fin.ext h2)
    · exact Or.inr (Fin.ext h2)

theorem pr_VV (u : Fin v) : Pr v m e ![Vx u, Vx u] := by
  left; simp
theorem pr_VP (u : Fin v) : Pr v m e ![Vx u, Px u] := by
  left; simp
theorem pr_PV (u : Fin v) : Pr v m e ![Px u, Vx u] := by
  right; left; simp
theorem pr_EV (k : Fin m) (p : Fin v) (hp : p = (e k).1 ∨ p = (e k).2) : Pr v m e ![Ex k, Vx p] := by
  right; right; refine ⟨k, Or.inl ⟨by simp, ?_⟩⟩
  rcases hp with rfl | rfl <;> simp
theorem pr_VE (k : Fin m) (p : Fin v) (hp : p = (e k).1 ∨ p = (e k).2) : Pr v m e ![Vx p, Ex k] := by
  right; right; refine ⟨k, Or.inr ⟨by simp, ?_⟩⟩
  rcases hp with rfl | rfl <;> simp

end

end PEqualNP.Outside.L_meta_60969

namespace PEqualNP.Outside.L_meta_60969

section
variable {v m : ℕ} {e : Fin m → Fin v × Fin v}

theorem upper_empty (F : Finset (Fin 2 → Fin (2*v+m))) (hF : ∀ a, a ∈ F ↔ Pr v m e a)
    (x : Fin 2 → Finset (Fin (2*v+m)))
    (hc : ¬ ((F.filter (fun a => ∀ i, a i ∈ x i)).filter (fun a => (a 0).val < v ∧ a 0 = a 1)).Nonempty) :
    ∃ W : Finset (Fin 2 → Fin (2*v+m)), W ⊆ F.filter (fun a => ∀ i, a i ∈ x i) ∧
      W.card ≤ v + m + (Finset.univ.filter (fun k : Fin m =>
        decide ((e k).1 ∈ Finset.univ.filter (fun u => Vx (m := m) u ∈ x 0)) ≠
        decide ((e k).2 ∈ Finset.univ.filter (fun u => Vx (m := m) u ∈ x 0)))).card ∧
      (W.Nonempty ↔ (F.filter (fun a => ∀ i, a i ∈ x i)).Nonempty) ∧
      ∀ i j, (∃ a ∈ F.filter (fun a => ∀ i, a i ∈ x i), a i = j) ↔ ∃ a ∈ W, a i = j := by
  classical
  set L := F.filter (fun a => ∀ i, a i ∈ x i) with hL
  set S0 := Finset.univ.filter (fun u => Vx (m := m) u ∈ x 0) with hS0
  have memL : ∀ a, a ∈ L ↔ Pr v m e a ∧ a 0 ∈ x 0 ∧ a 1 ∈ x 1 := by
    intro a
    rw [hL, Finset.mem_filter, hF]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2 0, h2 1⟩
    · rintro ⟨h1, h2, h3⟩; refine ⟨h1, fun i => ?_⟩; fin_cases i
      · exact h2
      · exact h3
  have both : ∀ u : Fin v, Vx u ∈ x 0 → Vx u ∈ x 1 → False := by
    intro u h0 h1
    apply hc
    refine ⟨![Vx u, Vx u], Finset.mem_filter.mpr ⟨(memL _).mpr ⟨pr_VV u, by simpa using h0, by simpa using h1⟩, ?_⟩⟩
    simp
  have hpv : ∀ u : Fin v, ∃ b : Fin 2 → Fin (2*v+m), (∃ i, ∃ a ∈ L, a i = Vx u) →
      b ∈ L ∧ (b 0 = Vx u ∨ b 1 = Vx u) ∧ ∀ i, (∃ a ∈ L, a i = Px u) → b i = Px u := by
    intro u
    by_cases hP : ∃ i, ∃ a ∈ L, a i = Px u
    · obtain ⟨i, a, haL, hai⟩ := hP
      have hPa := (memL a).mp haL
      refine ⟨a, fun _ => ⟨haL, ?_, ?_⟩⟩
      · fin_cases i
        · exact Or.inr (pr_P0 hPa.1 u (by simp at hai; rw [hai]; rfl))
        · exact Or.inl (pr_P1 hPa.1 u (by simp at hai; rw [hai]; rfl))
      · intro i' ⟨a', ha'L, ha'i⟩
        have hPa' := (memL a').mp ha'L
        fin_cases i <;> fin_cases i'
        · simpa using hai
        · exfalso
          have h1 := pr_P0 hPa.1 u (by simp at hai; rw [hai]; rfl)
          have h2 := pr_P1 hPa'.1 u (by simp at ha'i; rw [ha'i]; rfl)
          exact both u (h2 ▸ hPa'.2.1) (h1 ▸ hPa.2.2)
        · exfalso
          have h1 := pr_P1 hPa.1 u (by simp at hai; rw [hai]; rfl)
          have h2 := pr_P0 hPa'.1 u (by simp at ha'i; rw [ha'i]; rfl)
          exact both u (h1 ▸ hPa.2.1) (h2 ▸ hPa'.2.2)
        · simpa using hai
    · by_cases hV : ∃ i, ∃ a ∈ L, a i = Vx u
      · obtain ⟨i, a, haL, hai⟩ := hV
        refine ⟨a, fun _ => ⟨haL, ?_, fun i' h => absurd ⟨i', h⟩ hP⟩⟩
        fin_cases i
        · exact Or.inl hai
        · exact Or.inr hai
      · exact ⟨fun _ => Vx u, fun h => absurd h hV⟩
  choose pv hpv using hpv
  have hpe : ∀ ik : Fin 2 × Fin m, ∃ b : Fin 2 → Fin (2*v+m), (∃ a ∈ L, a ik.1 = Ex ik.2) →
      b ∈ L ∧ b ik.1 = Ex ik.2 := by
    intro ik
    by_cases h : ∃ a ∈ L, a ik.1 = Ex ik.2
    · obtain ⟨a, ha, hai⟩ := h
      exact ⟨a, fun _ => ⟨ha, hai⟩⟩
    · exact ⟨fun _ => Ex ik.2, fun h' => absurd h' h⟩
  choose pe hpe using hpe
  set Uv := Finset.univ.filter (fun u : Fin v => ∃ i, ∃ a ∈ L, a i = Vx u) with hUv
  set Ue := Finset.univ.filter (fun ik : Fin 2 × Fin m => ∃ a ∈ L, a ik.1 = Ex ik.2) with hUe

  have hcut : ∀ k : Fin m, (∃ a ∈ L, a 0 = Ex k) → (∃ a ∈ L, a 1 = Ex k) →
      decide ((e k).1 ∈ S0) ≠ decide ((e k).2 ∈ S0) := by
    intro k ⟨a, haL, ha0⟩ ⟨b, hbL, hb1⟩
    have hPa := (memL a).mp haL
    have hPb := (memL b).mp hbL
    have h1 := pr_E0 hPa.1 k (by rw [ha0]; rfl)
    have h2 := pr_E1 hPb.1 k (by rw [hb1]; rfl)
    have hx1 := hPa.2.2
    have hx0 := hPb.2.1
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] at hx1 <;> rw [h2] at hx0
    · exact (both _ hx0 hx1).elim
    · have : (e k).1 ∉ S0 := fun h => both _ (by simpa [hS0] using h) hx1
      have h' : (e k).2 ∈ S0 := by simpa [hS0] using hx0
      simp [this, h']
    · have : (e k).2 ∉ S0 := fun h => both _ (by simpa [hS0] using h) hx1
      have h' : (e k).1 ∈ S0 := by simpa [hS0] using hx0
      simp [this, h']
    · exact (both _ hx0 hx1).elim
  have hUe_card : Ue.card ≤ m + (Finset.univ.filter (fun k : Fin m =>
      decide ((e k).1 ∈ S0) ≠ decide ((e k).2 ∈ S0))).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun ik : Fin 2 × Fin m => ik.2) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    have hb : ∀ k : Fin m, (Ue.filter (fun ik => ik.2 = k)).card ≤
        1 + (if decide ((e k).1 ∈ S0) ≠ decide ((e k).2 ∈ S0) then 1 else 0) := by
      intro k
      by_cases hk : decide ((e k).1 ∈ S0) ≠ decide ((e k).2 ∈ S0)
      · rw [if_pos hk]
        have hsub : Ue.filter (fun ik => ik.2 = k) ⊆ {(0, k), (1, k)} := by
          intro ik hik
          obtain ⟨i, k'⟩ := ik
          have := (Finset.mem_filter.mp hik).2
          simp only at this
          subst this
          fin_cases i <;> simp
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      · rw [if_neg hk]
        have : (Ue.filter (fun ik => ik.2 = k)).card ≤ 1 := by
          apply Finset.card_le_one.mpr
          intro p hp q hq
          obtain ⟨hpU, hpk⟩ := Finset.mem_filter.mp hp
          obtain ⟨hqU, hqk⟩ := Finset.mem_filter.mp hq
          have hpU' := (Finset.mem_filter.mp hpU).2
          have hqU' := (Finset.mem_filter.mp hqU).2
          obtain ⟨i, k1⟩ := p
          obtain ⟨i', k2⟩ := q
          simp only at hpk hqk hpU' hqU'
          subst hpk hqk
          fin_cases i <;> fin_cases i'
          · rfl
          · exact absurd (hcut _ hpU' hqU') hk
          · exact absurd (hcut _ hqU' hpU') hk
          · rfl
        omega
    refine (Finset.sum_le_sum (fun k _ => hb k)).trans ?_
    rw [Finset.sum_add_distrib, Finset.card_filter]
    simp
  have hWL : Uv.image pv ∪ Ue.image pe ⊆ L := by
    intro b hb
    rcases Finset.mem_union.mp hb with hb | hb
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
      exact (hpv u (Finset.mem_filter.mp hu).2).1
    · obtain ⟨ik, hik, rfl⟩ := Finset.mem_image.mp hb
      exact (hpe ik (Finset.mem_filter.mp hik).2).1
  have hcov : ∀ i j, (∃ a ∈ L, a i = j) → ∃ a ∈ Uv.image pv ∪ Ue.image pe, a i = j := by
    rintro i j ⟨a, haL, hai⟩
    have hPa := (memL a).mp haL
    by_cases hj1 : j.val < v
    · obtain ⟨u, hju⟩ : ∃ u : Fin v, Vx (m := m) u = j := ⟨⟨j.val, hj1⟩, Fin.ext rfl⟩
      subst hju
      have huU : u ∈ Uv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, a, haL, hai⟩
      obtain ⟨hb, hb01, -⟩ := hpv u (Finset.mem_filter.mp huU).2
      refine ⟨pv u, Finset.mem_union_left _ (Finset.mem_image_of_mem _ huU), ?_⟩
      have hbP := (memL _).mp hb
      have hx0 := hPa.2.1
      have hx1 := hPa.2.2
      have hy0 := hbP.2.1
      have hy1 := hbP.2.2
      fin_cases i
      · simp only [Fin.zero_eta] at hai ⊢
        rcases hb01 with h | h
        · exact h
        · rw [hai] at hx0; rw [h] at hy1; exact (both u hx0 hy1).elim
      · simp only [Fin.mk_one] at hai ⊢
        rcases hb01 with h | h
        · rw [hai] at hx1; rw [h] at hy0; exact (both u hy0 hx1).elim
        · exact h
    by_cases hj2 : j.val < 2*v
    · obtain ⟨u, hju⟩ : ∃ u : Fin v, Px (m := m) u = j := ⟨⟨j.val - v, by omega⟩, Fin.ext (by simp; omega)⟩
      subst hju
      have hother : ∃ i', ∃ a' ∈ L, a' i' = Vx u := by
        fin_cases i
        · exact ⟨1, a, haL, pr_P0 hPa.1 u (by simp at hai; rw [hai]; rfl)⟩
        · exact ⟨0, a, haL, pr_P1 hPa.1 u (by simp at hai; rw [hai]; rfl)⟩
      have huU : u ∈ Uv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hother⟩
      exact ⟨pv u, Finset.mem_union_left _ (Finset.mem_image_of_mem _ huU),
        (hpv u hother).2.2 i ⟨a, haL, hai⟩⟩
    · obtain ⟨k, hjk⟩ : ∃ k : Fin m, Ex (v := v) k = j := ⟨⟨j.val - 2*v, by omega⟩, Fin.ext (by simp; omega)⟩
      subst hjk
      have hk : (i, k) ∈ Ue := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, haL, hai⟩
      exact ⟨pe (i, k), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk),
        (hpe (i, k) (Finset.mem_filter.mp hk).2).2⟩
  refine ⟨Uv.image pv ∪ Ue.image pe, hWL, ?_, ?_, ?_⟩
  · refine (Finset.card_union_le _ _).trans ?_
    have h1 : (Uv.image pv).card ≤ v :=
      (Finset.card_image_le).trans ((Finset.card_le_univ _).trans (by simp))
    have h2 := (Finset.card_image_le (s := Ue) (f := pe)).trans hUe_card
    omega
  · constructor
    · rintro ⟨b, hb⟩; exact ⟨b, hWL hb⟩
    · rintro ⟨a, ha⟩
      obtain ⟨b, hb, -⟩ := hcov 0 (a 0) ⟨a, ha, rfl⟩
      exact ⟨b, hb⟩
  · intro i j
    constructor
    · exact hcov i j
    · rintro ⟨b, hb, hbi⟩; exact ⟨b, hWL hb, hbi⟩

end

end PEqualNP.Outside.L_meta_60969

namespace PEqualNP.Outside.L_meta_60969

section
variable {v m : ℕ} {e : Fin m → Fin v × Fin v}

def X (v m : ℕ) (S : Finset (Fin v)) : Fin 2 → Finset (Fin (2*v+m)) := fun i =>
  if i = 0 then
    Finset.univ.filter (fun j : Fin (2*v+m) => (j.val < v ∧ ∃ u ∈ S, u.val = j.val) ∨
      (v ≤ j.val ∧ j.val < 2*v ∧ ¬ ∃ u ∈ S, u.val + v = j.val) ∨ 2*v ≤ j.val)
  else
    Finset.univ.filter (fun j : Fin (2*v+m) => (j.val < v ∧ ¬ ∃ u ∈ S, u.val = j.val) ∨
      (v ≤ j.val ∧ j.val < 2*v ∧ ∃ u ∈ S, u.val + v = j.val) ∨ 2*v ≤ j.val)

theorem inS_iff {S : Finset (Fin v)} (u : Fin v) : (∃ u' ∈ S, u'.val = u.val) ↔ u ∈ S :=
  ⟨fun ⟨u', h, e⟩ => (Fin.ext e : u' = u) ▸ h, fun h => ⟨u, h, rfl⟩⟩

theorem inS_iff' {S : Finset (Fin v)} (u : Fin v) : (∃ u' ∈ S, u'.val + v = v + u.val) ↔ u ∈ S :=
  ⟨fun ⟨u', h, e⟩ => (Fin.ext (by omega) : u' = u) ▸ h, fun h => ⟨u, h, by omega⟩⟩

theorem X_V0 (S : Finset (Fin v)) (u : Fin v) : Vx u ∈ X v m S 0 ↔ u ∈ S := by
  have := u.2
  simp only [X, if_true, Finset.mem_filter, Finset.mem_univ, true_and, Vx_val]
  rw [inS_iff]; constructor
  · rintro (h | h | h)
    · exact h.2
    · omega
    · omega
  · intro h; exact Or.inl ⟨u.2, h⟩
theorem X_V1 (S : Finset (Fin v)) (u : Fin v) : Vx u ∈ X v m S 1 ↔ u ∉ S := by
  have := u.2
  simp only [X, Fin.one_eq_zero_iff, if_false, Finset.mem_filter, Finset.mem_univ, true_and, Vx_val]
  simp only [OfNat.ofNat_ne_one, if_false]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Vx_val]
  rw [inS_iff]; constructor
  · rintro (h | h | h)
    · exact h.2
    · omega
    · omega
  · intro h; exact Or.inl ⟨u.2, h⟩
theorem X_P0 (S : Finset (Fin v)) (u : Fin v) : Px u ∈ X v m S 0 ↔ u ∉ S := by
  have := u.2
  simp only [X, if_true, Finset.mem_filter, Finset.mem_univ, true_and, Px_val]
  rw [inS_iff']; constructor
  · rintro (h | h | h)
    · omega
    · exact h.2.2
    · omega
  · intro h; exact Or.inr (Or.inl ⟨by omega, by omega, h⟩)
theorem X_P1 (S : Finset (Fin v)) (u : Fin v) : Px u ∈ X v m S 1 ↔ u ∈ S := by
  have := u.2
  simp only [X, OfNat.ofNat_ne_one, if_false, Finset.mem_filter, Finset.mem_univ, true_and, Px_val]
  simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Px_val]
  rw [inS_iff']; constructor
  · rintro (h | h | h)
    · omega
    · exact h.2.2
    · omega
  · intro h; exact Or.inr (Or.inl ⟨by omega, by omega, h⟩)
theorem X_E (S : Finset (Fin v)) (k : Fin m) (i : Fin 2) : Ex k ∈ X v m S i := by
  fin_cases i <;> simp [X]

end

end PEqualNP.Outside.L_meta_60969

namespace PEqualNP.Outside.L_meta_60969

section
variable {v m : ℕ} {e : Fin m → Fin v × Fin v}

def phi (v m : ℕ) (e : Fin m → Fin v × Fin v) (S : Finset (Fin v)) :
    Fin v ⊕ (Fin m ⊕ Fin m) → Fin 2 × Fin (2*v+m) :=
  Sum.elim (fun u => (if u ∈ S then 1 else 0, Px u))
    (Sum.elim (fun k => (if (e k).1 ∈ S then 1 else 0, Ex k))
      (fun k => (if (e k).1 ∈ S then 0 else 1, Ex k)))

theorem phi_inj (S : Finset (Fin v)) : Function.Injective (phi v m e S) := by
  intro d1 d2 h
  rcases d1 with u | k | k <;> rcases d2 with u' | k' | k' <;>
    simp only [phi, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h <;> obtain ⟨h1, h2⟩ := h <;>
    have h2' := congrArg Fin.val h2 <;> simp only [Px_val, Ex_val] at h2'
  · rw [Fin.ext (by omega : u.val = u'.val)]
  · have := u.2; omega
  · have := u.2; omega
  · have := u'.2; omega
  · rw [Fin.ext (by omega : k.val = k'.val)]
  · have e' : k = k' := Fin.ext (by omega)
    subst e'
    split_ifs at h1 <;> simp at h1
  · have := u'.2; omega
  · have e' : k = k' := Fin.ext (by omega)
    subst e'
    split_ifs at h1 <;> simp at h1
  · rw [Fin.ext (by omega : k.val = k'.val)]

theorem lower_cut (F : Finset (Fin 2 → Fin (2*v+m))) (hF : ∀ a, a ∈ F ↔ Pr v m e a) (w : ℕ)
    (S : Finset (Fin v))
    (hW : ∃ W : Finset (Fin 2 → Fin (2*v+m)), W ⊆ F.filter (fun a => ∀ i, a i ∈ X v m S i) ∧
      W.card ≤ w ∧ ∀ i j, (∃ a ∈ F.filter (fun a => ∀ i, a i ∈ X v m S i), a i = j) → ∃ a ∈ W, a i = j) :
    v + m + (Finset.univ.filter (fun k : Fin m =>
      decide ((e k).1 ∈ S) ≠ decide ((e k).2 ∈ S))).card ≤ w := by
  classical
  obtain ⟨W, hWL, hWc, hcov⟩ := hW
  set L := F.filter (fun a => ∀ i, a i ∈ X v m S i) with hL
  have mkL : ∀ a : Fin 2 → Fin (2*v+m), Pr v m e a → a 0 ∈ X v m S 0 → a 1 ∈ X v m S 1 → a ∈ L := by
    intro a h0 h1 h2
    refine Finset.mem_filter.mpr ⟨(hF a).mpr h0, fun i => ?_⟩
    fin_cases i
    · exact h1
    · exact h2
  set C := Finset.univ.filter (fun k : Fin m => decide ((e k).1 ∈ S) ≠ decide ((e k).2 ∈ S)) with hC
  set dom := (Finset.univ : Finset (Fin v)).disjSum ((Finset.univ : Finset (Fin m)).disjSum C) with hdom
  let g : (Fin 2 → Fin (2*v+m)) → Fin 2 × Fin (2*v+m) := fun a => if v ≤ (a 0).val then (0, a 0) else (1, a 1)
  have hg : ∀ a ∈ L, ∀ (i : Fin 2) (j : Fin (2*v+m)), v ≤ j.val → a i = j → g a = (i, j) := by
    intro a ha i j hj hai
    have hPa := (hF a).mp (Finset.mem_filter.mp ha).1
    fin_cases i
    · simp only [Fin.zero_eta] at hai
      subst hai
      simp [g, hj]
    · simp only [Fin.mk_one] at hai
      subst hai
      have : (a 0).val < v := by have := pr_lt hPa; omega
      simp [g, show ¬ v ≤ (a 0).val by omega]
  have hphiv : ∀ d, v ≤ (phi v m e S d).2.val := by
    intro d
    rcases d with u | k | k <;> simp [phi] <;> omega
  have hlive : ∀ d ∈ dom, ∃ a ∈ L, a (phi v m e S d).1 = (phi v m e S d).2 := by
    intro d hd
    rcases d with u | k | k
    · by_cases hu : u ∈ S
      · refine ⟨![Vx u, Px u], mkL _ (pr_VP u) (by simpa [X_V0] using hu) (by simpa [X_P1] using hu), ?_⟩
        simp [phi, hu]
      · refine ⟨![Px u, Vx u], mkL _ (pr_PV u) (by simpa [X_P0] using hu) (by simpa [X_V1] using hu), ?_⟩
        simp [phi, hu]
    · by_cases hu : (e k).1 ∈ S
      · refine ⟨![Vx (e k).1, Ex k], mkL _ (pr_VE k _ (Or.inl rfl)) (by simpa [X_V0] using hu)
          (by simpa using X_E S k 1), ?_⟩
        simp [phi, hu]
      · refine ⟨![Ex k, Vx (e k).1], mkL _ (pr_EV k _ (Or.inl rfl)) (by simpa using X_E S k 0)
          (by simpa [X_V1] using hu), ?_⟩
        simp [phi, hu]
    · have hk : k ∈ C := by simpa [hdom] using hd
      have hk' := (Finset.mem_filter.mp hk).2
      by_cases hu : (e k).1 ∈ S
      · have hu2 : (e k).2 ∉ S := by
          intro h; apply hk'; simp [hu, h]
        refine ⟨![Ex k, Vx (e k).2], mkL _ (pr_EV k _ (Or.inr rfl)) (by simpa using X_E S k 0)
          (by simpa [X_V1] using hu2), ?_⟩
        simp [phi, hu]
      · have hu2 : (e k).2 ∈ S := by
          by_contra h; apply hk'; simp [hu, h]
        refine ⟨![Vx (e k).2, Ex k], mkL _ (pr_VE k _ (Or.inr rfl)) (by simpa [X_V0] using hu2)
          (by simpa using X_E S k 1), ?_⟩
        simp [phi, hu]
  have himg : dom.image (phi v m e S) ⊆ W.image g := by
    intro p hp
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨a, haW, hai⟩ := hcov _ _ (hlive d hd)
    exact Finset.mem_image.mpr ⟨a, haW, hg a (hWL haW) _ _ (hphiv d) hai⟩
  have hcard : dom.card = v + m + C.card := by
    rw [hdom, Finset.card_disjSum, Finset.card_disjSum, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
    omega
  rw [← hcard, ← Finset.card_image_of_injective dom (phi_inj S)]
  exact (Finset.card_le_card himg).trans (Finset.card_image_le.trans hWc)

theorem X_core (F : Finset (Fin 2 → Fin (2*v+m))) (S : Finset (Fin v)) :
    ¬ ((F.filter (fun a => ∀ i, a i ∈ X v m S i)).filter (fun a => (a 0).val < v ∧ a 0 = a 1)).Nonempty := by
  rintro ⟨a, ha⟩
  obtain ⟨ha1, hlt, heq⟩ := Finset.mem_filter.mp ha
  have hx := (Finset.mem_filter.mp ha1).2
  obtain ⟨u, hu⟩ : ∃ u : Fin v, Vx (m := m) u = a 0 := ⟨⟨(a 0).val, hlt⟩, Fin.ext rfl⟩
  have h0 := hx 0
  have h1 := hx 1
  rw [← heq, ← hu] at h1
  rw [← hu] at h0
  exact ((X_V1 S u).mp h1) ((X_V0 S u).mp h0)

end

end PEqualNP.Outside.L_meta_60969

namespace PEqualNP.Outside.L_meta_60969

section
variable {v m : ℕ} {e : Fin m → Fin v × Fin v}

def sig (v m : ℕ) (e : Fin m → Fin v × Fin v) :
    Fin v ⊕ (Fin v ⊕ (Fin v ⊕ (Fin m × Bool × Bool))) → (Fin 2 → Fin (2*v+m)) :=
  Sum.elim (fun u => ![Vx u, Vx u]) (Sum.elim (fun u => ![Vx u, Px u]) (Sum.elim (fun u => ![Px u, Vx u])
    (fun t => if t.2.2 then ![Vx (if t.2.1 then (e t.1).2 else (e t.1).1), Ex t.1]
      else ![Ex t.1, Vx (if t.2.1 then (e t.1).2 else (e t.1).1)])))

theorem sig_inj (hlt : ∀ k, (e k).1 < (e k).2) : Function.Injective (sig v m e) := by
  intro d1 d2 h
  have h0 := congrArg (fun f => (f 0).val) h
  have h1 := congrArg (fun f => (f 1).val) h
  rcases d1 with u | u | u | ⟨k, s, d⟩ <;> rcases d2 with u' | u' | u' | ⟨k', s', d'⟩ <;>
    (try cases s) <;> (try cases d) <;> (try cases s') <;> (try cases d') <;>
    simp [sig] at h0 h1 ⊢ <;>
    first
    | exact Fin.ext (by omega)
    | omega
    | (have hk : k = k' := Fin.ext (by omega)
       subst hk
       have := hlt k
       rw [Fin.lt_iff_val_lt_val] at this
       omega)

theorem F_card (F : Finset (Fin 2 → Fin (2*v+m))) (hF : ∀ a, a ∈ F ↔ Pr v m e a)
    (hlt : ∀ k, (e k).1 < (e k).2) : F.card = 3*v+4*m := by
  classical
  have hFe : F = Finset.univ.image (sig v m e) := by
    ext a
    rw [hF, Finset.mem_image]
    constructor
    · intro h
      rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ | ⟨k, ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩⟩
      · refine ⟨Sum.inl ⟨(a 0).val, h1⟩, Finset.mem_univ _, ?_⟩
        funext i; fin_cases i <;> apply Fin.ext <;> simp [sig] <;> omega
      · refine ⟨Sum.inr (Sum.inl ⟨(a 0).val, h1⟩), Finset.mem_univ _, ?_⟩
        funext i; fin_cases i <;> apply Fin.ext <;> simp [sig] <;> omega
      · refine ⟨Sum.inr (Sum.inr (Sum.inl ⟨(a 1).val, h1⟩)), Finset.mem_univ _, ?_⟩
        funext i; fin_cases i <;> apply Fin.ext <;> simp [sig] <;> omega
      · refine ⟨Sum.inr (Sum.inr (Sum.inr (k, false, false))), Finset.mem_univ _, ?_⟩
        funext i; fin_cases i <;> apply Fin.ext <;> simp [sig] <;> omega
      · refine ⟨Sum.inr (Sum.inr (Sum.inr (k, true, false))), Finset.mem_univ _, ?_⟩
        funext i; fin_cases i <;> apply Fin.ext <;> simp [sig] <;> omega
      · refine ⟨Sum.inr (Sum.inr (Sum.inr (k, false, true))), Finset.mem_univ _, ?_⟩
        funext i; fin_cases i <;> apply Fin.ext <;> simp [sig] <;> omega
      · refine ⟨Sum.inr (Sum.inr (Sum.inr (k, true, true))), Finset.mem_univ _, ?_⟩
        funext i; fin_cases i <;> apply Fin.ext <;> simp [sig] <;> omega
    · rintro ⟨d, -, rfl⟩
      rcases d with u | u | u | ⟨k, s, d⟩
      · exact pr_VV u
      · exact pr_VP u
      · exact pr_PV u
      · cases s <;> cases d
        · exact pr_EV k _ (Or.inl rfl)
        · exact pr_VE k _ (Or.inl rfl)
        · exact pr_EV k _ (Or.inr rfl)
        · exact pr_VE k _ (Or.inr rfl)
  rw [hFe, Finset.card_image_of_injective _ (sig_inj hlt), Finset.card_univ]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

end

end PEqualNP.Outside.L_meta_60969

namespace PEqualNP.Outside.L_meta_60969

open PEqualNP.CircuitLowerBounds

theorem main_aux (v m : Nat) (e : Fin m → Fin v × Fin v) (hlt : ∀ k, (e k).1 < (e k).2)
    (F : Finset (Fin 2 → Fin (2*v+m))) (hF : ∀ a, a ∈ F ↔ Pr v m e a) :
  let n := 2*v+m
  let D := Fin 2 → Fin n
  let M := Fin 2 → Finset (Fin n)
  let live := fun (x : M) => F.filter (fun a => ∀ i, a i ∈ x i)
  let core := fun (x : M) => (live x).filter (fun a => (a 0).val < v ∧ a 0 = a 1)
  let selected := fun (x : M) => if (core x).Nonempty then core x else live x
  let z := fun (x : M) =>
    (List.ofFn (fun i => List.ofFn (fun j => decide (j ∈ x i)))).flatten ++ [false,true]
  let cut := fun (S : Finset (Fin v)) =>
    (Finset.univ.filter (fun k : Fin m => decide ((e k).1 ∈ S) ≠ decide ((e k).2 ∈ S))).card
  let b := 2*n+2
  F.card = 3*v+4*m ∧ ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack b C ∧
    C.output < b+C.size ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 32*(v+m+1) ∧
    ∃ tap : Fin 2 → Fin n → Fin (b+C.size),
      (∀ x, (C.eval (z x) = true ↔ (live x).Nonempty) ∧ ∀ i j,
        ((C.wires (z x)).getD (tap i j).val false = true ↔ ∃ a ∈ selected x, a i = j)) ∧
      ∀ w : Nat, (∀ x : M, ∃ W : Finset D,
        W ⊆ live x ∧ W.card ≤ w ∧ (W.Nonempty ↔ (live x).Nonempty) ∧
        ∀ i j, ((C.wires (z x)).getD (tap i j).val false = true ↔ ∃ a ∈ W, a i = j)) ↔
        ∀ S : Finset (Fin v), v+m+cut S ≤ w := by
  classical
  intro n D M live core selected z cut b
  refine ⟨F_card F hF hlt, ?_⟩
  obtain ⟨gs, out, tap, hok, hnc, hlen, hout, htap, hspec⟩ :=
    build (2*v+m) F (Finset.univ.filter (fun a : Fin 2 → Fin (2*v+m) => (a 0).val < v ∧ a 0 = a 1))
  have hFc := F_card F hF hlt
  have hsel_ne : ∀ x, (core x).Nonempty → selected x = core x := fun x h => if_pos h
  have hsel_e : ∀ x, ¬ (core x).Nonempty → selected x = live x := fun x h => if_neg h
  have hT : ∀ x i j, ((Circuit.wires ⟨gs, out⟩ (z x)).getD (tap i j) false = true ↔
      ∃ a ∈ selected x, a i = j) := by
    intro x i j
    have h := (hspec x).2 i j
    have hw : Circuit.wires ⟨gs, out⟩ (z x) = W gs (inp 2 (2*v+m) x) := rfl
    rw [hw, h]
    by_cases hc : (core x).Nonempty
    · rw [hsel_ne x hc]
      have hex : ∃ b ∈ F, b ∈ Finset.univ.filter (fun a : Fin 2 → Fin (2*v+m) => (a 0).val < v ∧ a 0 = a 1) ∧
          ∀ i, b i ∈ x i := by
        obtain ⟨b, hb⟩ := hc
        obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
        obtain ⟨hb3, hb4⟩ := Finset.mem_filter.mp hb1
        exact ⟨b, hb3, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb2⟩, hb4⟩
      constructor
      · rintro ⟨a, haF, hax, hai, hB | hB⟩
        · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨haF, hax⟩,
            (Finset.mem_filter.mp hB).2⟩, hai⟩
        · exact absurd hex hB
      · rintro ⟨a, ha, hai⟩
        obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
        obtain ⟨ha3, ha4⟩ := Finset.mem_filter.mp ha1
        exact ⟨a, ha3, ha4, hai, Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2⟩)⟩
    · rw [hsel_e x hc]
      have hnex : ¬ ∃ b ∈ F, b ∈ Finset.univ.filter (fun a : Fin 2 → Fin (2*v+m) => (a 0).val < v ∧ a 0 = a 1) ∧
          ∀ i, b i ∈ x i := by
        rintro ⟨b, hb1, hb2, hb3⟩
        exact hc ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hb1, hb3⟩, (Finset.mem_filter.mp hb2).2⟩⟩
      constructor
      · rintro ⟨a, haF, hax, hai, -⟩
        exact ⟨a, Finset.mem_filter.mpr ⟨haF, hax⟩, hai⟩
      · rintro ⟨a, ha, hai⟩
        obtain ⟨ha3, ha4⟩ := Finset.mem_filter.mp ha
        exact ⟨a, ha3, ha4, hai, Or.inr hnex⟩
  refine ⟨⟨gs, out⟩, ?_, ?_, hout, hnc, ?_, fun i j => ⟨tap i j, htap i j⟩, ?_⟩
  · intro g hg
    obtain ⟨h1, h2⟩ := OK_ops _ gs hok g hg
    refine ⟨?_, h2⟩
    rcases h1 with h | h | h <;> rw [h] <;> simp
  · intro j hj i hi
    have e1 : PEqualNP.MetaComplexity.NestedCover.gateAt ⟨gs, out⟩ j = gs[j] := by
      simp [PEqualNP.MetaComplexity.NestedCover.gateAt, List.getD_eq_getElem?_getD, hj]
    rw [e1] at hi
    exact (hok j hj).2.2 i hi
  · show gs.length ≤ _
    omega
  · refine ⟨fun x => ⟨?_, fun i j => hT x i j⟩, ?_⟩
    · have h := (hspec x).1
      have hw : Circuit.eval ⟨gs, out⟩ (z x) = (W gs (inp 2 (2*v+m) x)).getD out false := rfl
      rw [hw, h]
      constructor
      · rintro ⟨a, haF, hax⟩; exact ⟨a, Finset.mem_filter.mpr ⟨haF, hax⟩⟩
      · rintro ⟨a, ha⟩; exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
    · intro w
      constructor
      · intro hW S
        apply lower_cut F hF w S
        obtain ⟨W, h1, h2, -, h4⟩ := hW (X v m S)
        refine ⟨W, h1, h2, fun i j hij => (h4 i j).mp ((hT _ i j).mpr ?_)⟩
        rw [hsel_e _ (X_core F S)]
        exact hij
      · intro hS x
        by_cases hc : (core x).Nonempty
        · refine ⟨core x, Finset.filter_subset _ _, ?_, ⟨fun _ => hc.mono (Finset.filter_subset _ _), fun _ => hc⟩,
            fun i j => by rw [hT x i j, hsel_ne x hc]⟩
          have hv : v ≤ w := by have := hS ∅; omega
          refine le_trans ?_ hv
          have := Finset.card_le_card_of_injOn (fun a : Fin 2 → Fin (2*v+m) => (a 0).val) (s := core x)
            (t := Finset.range v) (by
              intro a ha
              simp only [Finset.coe_range, Set.mem_Iio]
              exact (Finset.mem_filter.mp ha).2.1) (by
              intro a ha b hb hab
              have ha2 := (Finset.mem_filter.mp ha).2.2
              have hb2 := (Finset.mem_filter.mp hb).2.2
              have h0 : a 0 = b 0 := Fin.ext hab
              funext i; fin_cases i
              · exact h0
              · show a 1 = b 1
                rw [← ha2, ← hb2, h0])
          simpa using this
        · obtain ⟨W, h1, h2, h3, h4⟩ := upper_empty F hF x hc
          exact ⟨W, h1, h2.trans (hS (Finset.univ.filter (fun u => Vx (m := m) u ∈ x 0))), h3,
            fun i j => by rw [hT x i j, hsel_e x hc]; exact h4 i j⟩

end PEqualNP.Outside.L_meta_60969

theorem PEqualNP.Outside.L_meta_60969 :
∀ (v m : Nat) (e : Fin m → Fin v × Fin v), Function.Injective e →
  (∀ k, (e k).1 < (e k).2) →
  let n := 2*v+m
  let D := Fin 2 → Fin n
  let M := Fin 2 → Finset (Fin n)
  let F := Finset.univ.filter (fun a : D =>
    let i := (a 0).val
    let j := (a 1).val
    (i < v ∧ (j = i ∨ j = v+i)) ∨ (j < v ∧ i = v+j) ∨
    ∃ k : Fin m, (i = 2*v+k.val ∧ (j = (e k).1.val ∨ j = (e k).2.val)) ∨
      (j = 2*v+k.val ∧ (i = (e k).1.val ∨ i = (e k).2.val)))
  let live := fun (x : M) => F.filter (fun a => ∀ i, a i ∈ x i)
  let core := fun (x : M) => (live x).filter (fun a => (a 0).val < v ∧ a 0 = a 1)
  let selected := fun (x : M) => if (core x).Nonempty then core x else live x
  let z := fun (x : M) =>
    (List.ofFn (fun i => List.ofFn (fun j => decide (j ∈ x i)))).flatten ++ [false,true]
  let cut := fun (S : Finset (Fin v)) =>
    (Finset.univ.filter (fun k : Fin m => decide ((e k).1 ∈ S) ≠ decide ((e k).2 ∈ S))).card
  let b := 2*n+2
  F.card = 3*v+4*m ∧ ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack b C ∧
    C.output < b+C.size ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 32*(v+m+1) ∧
    ∃ tap : Fin 2 → Fin n → Fin (b+C.size),
      (∀ x, (C.eval (z x) = true ↔ (live x).Nonempty) ∧ ∀ i j,
        ((C.wires (z x)).getD (tap i j).val false = true ↔ ∃ a ∈ selected x, a i = j)) ∧
      ∀ w : Nat, (∀ x : M, ∃ W : Finset D,
        W ⊆ live x ∧ W.card ≤ w ∧ (W.Nonempty ↔ (live x).Nonempty) ∧
        ∀ i j, ((C.wires (z x)).getD (tap i j).val false = true ↔ ∃ a ∈ W, a i = j)) ↔
        ∀ S : Finset (Fin v), v+m+cut S ≤ w := by
  intro v m e _ hlt n D M F
  exact PEqualNP.Outside.L_meta_60969.main_aux v m e hlt F (fun a => by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl)
