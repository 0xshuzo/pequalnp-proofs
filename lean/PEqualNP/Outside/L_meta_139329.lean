import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139329

namespace W9

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [3, 4]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [2, 10]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [12, 7]⟩, ⟨GateOp.and, [1, 13]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [15, 11]⟩, ⟨GateOp.or, [16, 14]⟩], 17⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 32000 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (u : Fin 4) (v : Fin 5) => (36319 : ℕ).testBit (5 * u.val + v.val)) witness := by
  decide +kernel

end W9

theorem W9 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (36319 : ℕ).testBit (5 * u.val + v.val)) 9 :=
  ⟨PEqualNP.Outside.L_meta_139329.W9.witness, PEqualNP.Outside.L_meta_139329.W9.witness_gates, by decide, PEqualNP.Outside.L_meta_139329.W9.witness_represents⟩

namespace A8.Helpers

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem final_gates (v : List Bool) (k o0 o1 : ℕ) (hk : k < v.length) (h0 : o0 < v.length)
    (h1 : o1 < v.length) :
    (wiresFrom [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [v.length, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [v.length + 1, v.length + 2]⟩] v).getD (v.length + 3) false
      = ((!(v.getD k false) && v.getD o0 false) || (v.getD k false && v.getD o1 false)) := by
  have A : ∀ (t : List Bool) (i : ℕ), i < v.length → (v ++ t)[i]?.getD false = v[i]?.getD false := by
    intro t i h; rw [List.getElem?_append_left h]
  simp [wiresFrom, GateOp.eval, A _ _ hk, A _ _ h0, A _ _ h1]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem shannon (k : ℕ) : ∀ (f : (Fin k → Bool) → Bool) (m : ℕ), k ≤ m →
    ∃ (gs : List Gate) (out : ℕ), (∀ g ∈ gs, Ok g) ∧ gs.length + 4 ≤ 5 * 2 ^ k ∧
      out < m + gs.length ∧
      ∀ w : List Bool, w.length = m →
        (wiresFrom gs w).getD out false = f (fun i : Fin k => w.getD i false) := by
  induction k with
  | zero =>
    intro f m _
    refine ⟨[⟨if f (fun i => i.elim0) = true then GateOp.and else GateOp.or, []⟩], m, ?_, by simp,
      by simp, ?_⟩
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      refine ⟨?_, by simp⟩
      by_cases h : f (fun i => i.elim0) = true <;> simp [h]
    · intro w hw
      have hf : (fun i : Fin 0 => w.getD i false) = (fun i => i.elim0) := Subsingleton.elim _ _
      rw [hf]
      by_cases h : f (fun i => i.elim0) = true <;>
        simp [wiresFrom, h, ← hw, GateOp.eval]
  | succ k ih =>
    intro f m hm
    obtain ⟨gs0, o0, ok0, len0, ho0, ev0⟩ :=
      ih (fun y => f (Fin.snoc y false)) m (by omega)
    obtain ⟨gs1, o1, ok1, len1, ho1, ev1⟩ :=
      ih (fun y => f (Fin.snoc y true)) (m + gs0.length) (by omega)
    let M := m + gs0.length + gs1.length
    refine ⟨gs0 ++ gs1 ++ [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [M, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [M + 1, M + 2]⟩], M + 3, ?_, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with (hg | hg) | hg | hg | hg | hg
      · exact ok0 g hg
      · exact ok1 g hg
      all_goals (subst hg; simp [Ok])
    · simp only [List.length_append, List.length_cons, List.length_nil]
      rw [pow_succ]; omega
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · intro w hw
      rw [wiresFrom_append, wiresFrom_append]
      set w1 := wiresFrom gs0 w with hw1
      set w2 := wiresFrom gs1 w1 with hw2
      have l1 : w1.length = m + gs0.length := by rw [hw1, length_wiresFrom, hw]
      have l2 : w2.length = M := by rw [hw2, length_wiresFrom, l1]
      have e0 : w2.getD o0 false = f (Fin.snoc (fun i : Fin k => w.getD i false) false) := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega)]; exact ev0 w hw
      have e1 : w2.getD o1 false = f (Fin.snoc (fun i : Fin k => w.getD i false) true) := by
        rw [ev1 w1 l1]
        congr 2; funext i
        exact getD_wiresFrom _ _ _ (by have := i.isLt; omega)
      have ek : w2.getD k false = w.getD k false := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega), hw1, getD_wiresFrom _ _ _ (by omega)]
      have hx : (fun i : Fin (k + 1) => w.getD i false)
          = Fin.snoc (fun i : Fin k => w.getD i false) (w.getD k false) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hx]
      have hk2 : k < w2.length := by omega
      have h02 : o0 < w2.length := by omega
      have h12 : o1 < w2.length := by omega
      rw [show M = w2.length from l2.symm, final_gates w2 k o0 o1 hk2 h02 h12, ek, e0, e1]
      cases w.getD k false <;> simp

end A8.Helpers

namespace A8.RepReads

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_139329.A8.Helpers
open PEqualNP.Represents

theorem wiresFrom_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wiresFrom (gs ++ [g]) x = wiresFrom gs x ++
      [g.op.eval (g.inputs.map fun i => (wiresFrom gs x).getD i false)] := by
  rw [wiresFrom_append]; rfl

theorem getD_snoc (V : List Bool) (e : Bool) (i : ℕ) :
    (V ++ [e]).getD i false = if i = V.length then e else V.getD i false := by
  split_ifs with h
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · exact List.getD_append _ _ _ _ h
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem needed (n : ℕ) (gs : List Gate) (hg : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    ∀ N : Finset ℕ, ∃ N' : Finset ℕ, N'.card ≤ N.card + gs.length ∧
      ∀ x y : List Bool, x.length = n → y.length = n →
        (∀ i ∈ N', x.getD i false = y.getD i false) →
        ∀ i ∈ N, (wiresFrom gs x).getD i false = (wiresFrom gs y).getD i false := by
  induction gs using List.reverseRecOn with
  | nil => intro N; exact ⟨N, by simp, fun x y _ _ h => h⟩
  | append_singleton gs g ih =>
    intro N
    have hgs : ∀ g ∈ gs, g.inputs.length ≤ 2 := fun g' h => hg g' (List.mem_append_left _ h)
    have hg2 : g.inputs.length ≤ 2 := hg g (by simp)
    by_cases hm : n + gs.length ∈ N
    · obtain ⟨N', hc, hN⟩ := ih hgs (N.erase (n + gs.length) ∪ g.inputs.toFinset)
      refine ⟨N', ?_, fun x y hx hy h i hi => ?_⟩
      · have h1 := Finset.card_union_le (N.erase (n + gs.length)) g.inputs.toFinset
        have h2 := Finset.card_erase_of_mem hm
        have h3 := List.toFinset_card_le g.inputs
        have h4 : 0 < N.card := Finset.card_pos.2 ⟨_, hm⟩
        rw [List.length_append, List.length_singleton]
        omega
      · have H := hN x y hx hy h
        rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom,
          length_wiresFrom, hx, hy]
        split_ifs with hk
        · congr 1
          apply List.map_congr_left
          intro a ha
          exact H a (Finset.mem_union_right _ (List.mem_toFinset.2 ha))
        · exact H i (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hk, hi⟩))
    · obtain ⟨N', hc, hN⟩ := ih hgs N
      refine ⟨N', ?_, fun x y hx hy h i hi => ?_⟩
      · rw [List.length_append, List.length_singleton]; omega
      · rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom,
          length_wiresFrom, hx, hy]
        have hk : i ≠ n + gs.length := fun h => hm (h ▸ hi)
        rw [ite_eq_right hk, ite_eq_right hk]
        exact hN x y hx hy h i hi

theorem op_mono (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (S T : ℕ → Bool) (h : ∀ i, S i = true → T i = true)
    (he : g.op.eval (g.inputs.map S) = true) : g.op.eval (g.inputs.map T) = true := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop <;> rw [hop] at he ⊢
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id] at he ⊢
    exact fun i hi => h i (he i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id] at he ⊢
    obtain ⟨i, hi, hv⟩ := he
    exact ⟨i, hi, h i hv⟩

theorem mono (gs : List Gate) (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (x y : List Bool) (hl : x.length = y.length)
    (h : ∀ i, x.getD i false = true → y.getD i false = true) :
    ∀ i, (wiresFrom gs x).getD i false = true → (wiresFrom gs y).getD i false = true := by
  induction gs using List.reverseRecOn with
  | nil => exact h
  | append_singleton gs g ih =>
    have H := ih fun g' h' => hg g' (List.mem_append_left _ h')
    intro i
    rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom, length_wiresFrom,
      hl]
    split_ifs with hk
    · exact op_mono g (hg g (by simp)) _ _ H
    · exact H i

def inp (N : ℕ) (P : Finset ℕ) : List Bool := List.ofFn fun i : Fin N => decide ((i : ℕ) ∈ P)

theorem inp_getD (N : ℕ) (P : Finset ℕ) (i : ℕ) :
    (inp N P).getD i false = decide (i < N ∧ i ∈ P) := by
  unfold inp
  by_cases h : i < N <;> simp [List.getD_eq_getElem?_getD, h]

theorem oneEach_eq {n m : ℕ} (u : Fin n) (v : Fin m) :
    oneEach u v = inp (n + m) {(u : ℕ), n + (v : ℕ)} := by
  have hu := u.2
  have hv := v.2
  apply List.ext_getElem
  · simp [oneEach, inp]
  · intro i h1 h2
    simp only [oneEach, inp, List.length_append, List.length_ofFn] at h1 h2 ⊢
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simpa using hi)]
      simp only [List.getElem_ofFn, Fin.ext_iff, Finset.mem_insert, Finset.mem_singleton,
        decide_eq_decide]
      omega
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_ofFn, List.length_ofFn, Fin.ext_iff, Finset.mem_insert,
        Finset.mem_singleton, decide_eq_decide]
      omega

def forcedL {n m : ℕ} (A : Fin n → Fin m → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun u => ∃ v, A u v = true ∧ ∃ u', A u' v = false

def forcedR {n m : ℕ} (A : Fin n → Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter fun v => ∃ u, A u v = true ∧ ∃ w, A u w = false

theorem reads_le {n m s : ℕ} (A : Fin n → Fin m → Bool) (h : RepSizeAtMost A s) :
    (forcedL A).card + (forcedR A).card ≤ s + 1 := by
  obtain ⟨C, hC, hs, hR⟩ := h
  obtain ⟨S, hcard, hS⟩ := needed (n + m) C.gates (fun g hg => (hC g hg).2) {C.output}
  have hop : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) :=
    fun g hg => (hC g hg).1
  have hev : ∀ P, C.eval (inp (n + m) P) =
      (wiresFrom C.gates (inp (n + m) P)).getD C.output false := fun P => rfl

  have hoff : ∀ P w, w ∉ S → C.eval (inp (n + m) P) = C.eval (inp (n + m) (P.erase w)) := by
    intro P w hw
    rw [hev, hev]
    refine hS _ _ (by simp [inp]) (by simp [inp]) (fun i hi => ?_) _ (Finset.mem_singleton_self _)
    rw [inp_getD, inp_getD, decide_eq_decide, Finset.mem_erase]
    have : i ≠ w := fun e => hw (e ▸ hi)
    tauto
  have hmono : ∀ P Q : Finset ℕ, P ⊆ Q → C.eval (inp (n + m) P) = true →
      C.eval (inp (n + m) Q) = true := by
    intro P Q hPQ
    rw [hev, hev]
    refine mono C.gates hop _ _ (by simp [inp]) (fun i => ?_) _
    rw [inp_getD, inp_getD, decide_eq_true_eq, decide_eq_true_eq]
    exact fun ⟨a, b⟩ => ⟨a, hPQ b⟩
  have hA : ∀ (u : Fin n) (v : Fin m), C.eval (inp (n + m) {(u : ℕ), n + (v : ℕ)}) = A u v := by
    intro u v
    rw [← oneEach_eq]; exact hR u v
  have hL : ∀ u ∈ forcedL A, (u : ℕ) ∈ S := by
    intro u hu
    obtain ⟨v, h1, u', h2⟩ := (Finset.mem_filter.1 hu).2
    by_contra hw
    have e := hoff {(u : ℕ), n + (v : ℕ)} u hw
    rw [hA, h1] at e
    have := hmono _ {(u' : ℕ), n + (v : ℕ)} (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto) e.symm
    rw [hA, h2] at this
    exact Bool.noConfusion this
  have hRr : ∀ v ∈ forcedR A, n + (v : ℕ) ∈ S := by
    intro v hv
    obtain ⟨u, h1, w, h2⟩ := (Finset.mem_filter.1 hv).2
    by_contra hw
    have e := hoff {(u : ℕ), n + (v : ℕ)} (n + v) hw
    rw [hA, h1] at e
    have := hmono _ {(u : ℕ), n + (w : ℕ)} (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto) e.symm
    rw [hA, h2] at this
    exact Bool.noConfusion this
  have hsub : (forcedL A).image (fun u : Fin n => (u : ℕ)) ∪
      (forcedR A).image (fun v : Fin m => n + (v : ℕ)) ⊆ S := by
    intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hi; exact hL u hu
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi; exact hRr v hv
  have hdis : Disjoint ((forcedL A).image (fun u : Fin n => (u : ℕ)))
      ((forcedR A).image (fun v : Fin m => n + (v : ℕ))) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨v, _, hv⟩ := Finset.mem_image.1 h2
    have := u.2
    omega
  have hcc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ (fun a b h => Fin.ext h),
    Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h))] at hcc
  rw [Finset.card_singleton] at hcard
  have : C.gates.length ≤ s := hs
  omega

end A8.RepReads

namespace A8.RepInduced

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_139329.A8.Helpers
open PEqualNP.Represents RepReads

open scoped Classical

section kill
variable (N : ℕ) (Z : Finset ℕ) (gs : List Gate)

def gat (j : ℕ) : Gate := gs.getD j ⟨.and, []⟩

noncomputable def st : ℕ → List Gate × (ℕ → Option ℕ)
  | 0 => ([], fun w => if w < N ∧ w ∉ Z then some w else none)
  | j + 1 =>
    let p := st j
    let g := gat gs j
    if ∃ i ∈ g.inputs, p.2 i = none then
      (p.1, Function.update p.2 (N + j)
        (if g.op = GateOp.and then none else (g.inputs.filterMap p.2).head?))
    else (p.1 ++ [⟨g.op, g.inputs.map fun i => (p.2 i).getD 0⟩],
      Function.update p.2 (N + j) (some (N + p.1.length)))

def Dead (j : ℕ) : Prop := ∃ i ∈ (gat gs j).inputs, (st N Z gs j).2 i = none

theorem st_dead {j : ℕ} (h : Dead N Z gs j) : st N Z gs (j + 1) =
    ((st N Z gs j).1, Function.update (st N Z gs j).2 (N + j)
      (if (gat gs j).op = GateOp.and then none
        else ((gat gs j).inputs.filterMap (st N Z gs j).2).head?)) := by
  rw [st]; exact ite_eq_left h

theorem st_keep {j : ℕ} (h : ¬ Dead N Z gs j) : st N Z gs (j + 1) =
    ((st N Z gs j).1 ++ [⟨(gat gs j).op, (gat gs j).inputs.map fun i =>
      ((st N Z gs j).2 i).getD 0⟩],
      Function.update (st N Z gs j).2 (N + j) (some (N + (st N Z gs j).1.length))) := by
  rw [st]; exact ite_eq_right h

theorem st_ne {j w : ℕ} (h : w ≠ N + j) : (st N Z gs (j + 1)).2 w = (st N Z gs j).2 w := by
  by_cases hd : Dead N Z gs j
  · rw [st_dead N Z gs hd]; exact Function.update_of_ne h _ _
  · rw [st_keep N Z gs hd]; exact Function.update_of_ne h _ _

theorem st_late (j : ℕ) : ∀ w, N + j ≤ w → (st N Z gs j).2 w = none := by
  induction j with
  | zero => intro w h; simp [st, show ¬ w < N by omega]
  | succ j ih => intro w h; rw [st_ne N Z gs (by omega)]; exact ih w (by omega)

theorem st_final {j k w : ℕ} (hjk : j ≤ k) (h : w < N + j) :
    (st N Z gs k).2 w = (st N Z gs j).2 w := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [st_ne N Z gs (by omega)]; exact ih

theorem st_off {j k w : ℕ} (hjk : j ≤ k) (h : (st N Z gs k).2 w = none) :
    (st N Z gs j).2 w = none := by
  by_cases hw : w < N + j
  · rw [← st_final N Z gs hjk hw]; exact h
  · exact st_late N Z gs j w (by omega)

theorem st_len (j : ℕ) : (st N Z gs j).1.length +
    ((Finset.range j).filter fun i => Dead N Z gs i).card = j := by
  induction j with
  | zero => simp [st]
  | succ j ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hd : Dead N Z gs j
    · rw [ite_eq_left hd, Finset.card_insert_of_notMem (by simp), st_dead N Z gs hd]
      show (st N Z gs j).1.length + _ = _
      omega
    · rw [ite_eq_right hd, st_keep N Z gs hd]
      simp only [List.length_append, List.length_singleton]
      omega

theorem st_lt (j : ℕ) : ∀ w a, (st N Z gs j).2 w = some a → a < N + (st N Z gs j).1.length := by
  induction j with
  | zero =>
    intro w a h
    simp only [st] at h
    split_ifs at h with hw
    · simp only [Option.some.injEq] at h
      simp [st]; omega
  | succ j ih =>
    intro w a h
    by_cases hd : Dead N Z gs j
    · rw [st_dead N Z gs hd] at h ⊢
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self] at h
        split_ifs at h
        have hm := List.mem_of_mem_head? (Option.mem_def.2 h)
        obtain ⟨i, _, hi⟩ := List.mem_filterMap.1 hm
        exact ih i a hi
      · simp only [Function.update_of_ne hw] at h
        exact ih w a h
    · rw [st_keep N Z gs hd] at h ⊢
      simp only [List.length_append, List.length_singleton]
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self, Option.some.injEq] at h
        omega
      · simp only [Function.update_of_ne hw] at h
        have := ih w a h
        omega

variable (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)

include hgs in
theorem gat_ok (j : ℕ) : ((gat gs j).op = GateOp.and ∨ (gat gs j).op = GateOp.or) ∧
    (gat gs j).inputs.length ≤ 2 := by
  by_cases h : j < gs.length
  · have := hgs (gat gs j) (by rw [gat, List.getD_eq_getElem _ _ h]; exact List.getElem_mem h)
    simpa using this
  · rw [gat, List.getD_eq_default _ _ (by omega)]; simp

include hgs in
theorem st_ok (j : ℕ) : ∀ g ∈ (st N Z gs j).1,
    g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction j with
  | zero => simp [st]
  | succ j ih =>
    by_cases hd : Dead N Z gs j
    · rw [st_dead N Z gs hd]; exact ih
    · rw [st_keep N Z gs hd]
      intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · exact ih g hg
      · rw [List.mem_singleton.1 hg]
        have := gat_ok gs hgs j
        simpa using this

theorem take_succ (j : ℕ) (hj : j < gs.length) : gs.take (j + 1) = gs.take j ++ [gat gs j] := by
  rw [List.take_succ_eq_append_getElem hj, gat, List.getD_eq_getElem _ _ hj]

include hgs in

theorem st_val (P : Finset ℕ) (j : ℕ) (hj : j ≤ gs.length) : ∀ w,
    ((st N Z gs j).2 w = none → (wiresFrom (gs.take j) (inp N (P \ Z))).getD w false = false) ∧
    ∀ a, (st N Z gs j).2 w = some a → (wiresFrom (st N Z gs j).1 (inp N P)).getD a false =
      (wiresFrom (gs.take j) (inp N (P \ Z))).getD w false := by
  induction j with
  | zero =>
    intro w
    simp only [st, List.take_zero, wiresFrom, List.foldl_nil, inp_getD, Finset.mem_sdiff]
    constructor
    · intro h
      split_ifs at h with hw
      simp only [decide_eq_false_iff_not]; tauto
    · intro a h
      split_ifs at h with hw
      simp only [Option.some.injEq] at h
      subst h
      rw [decide_eq_decide]; tauto
  | succ j ih =>
    have H := ih (by omega)
    have hl1 : (wiresFrom (gs.take j) (inp N (P \ Z))).length = N + j := by
      rw [length_wiresFrom, List.length_take]; simp [inp]; omega
    have hl2 : (wiresFrom (st N Z gs j).1 (inp N P)).length = N + (st N Z gs j).1.length := by
      rw [length_wiresFrom]; simp [inp]
    have hok := gat_ok gs hgs j
    rw [take_succ gs j (by omega), wiresFrom_snoc]
    set V := wiresFrom (gs.take j) (inp N (P \ Z)) with hV
    intro w
    rw [getD_snoc, hl1]
    by_cases hd : Dead N Z gs j
    · rw [st_dead N Z gs hd]
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self, ite_true]
        obtain ⟨i, hi, hoff⟩ := hd
        have hi0 := (H i).1 hoff
        rcases hok.1 with hop | hop
        · simp only [hop, ite_true]
          refine ⟨fun _ => ?_, fun a h => by simp at h⟩
          rw [← Bool.not_eq_true, GateOp.eval, List.all_eq_true]
          intro h
          have := h _ (List.mem_map.2 ⟨i, hi, rfl⟩)
          rw [hi0] at this; simp at this
        · simp only [hop, reduceCtorEq, ite_false]

          have hlen := hok.2
          constructor
          · intro h
            rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff] at h
            rw [← Bool.not_eq_true, GateOp.eval, List.any_eq_true]
            rintro ⟨b, hb, hb1⟩
            obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hb
            have := (H i').1 (h i' hi')
            rw [this] at hb1; simp at hb1
          · intro a h
            obtain ⟨i', hi', hia⟩ := List.mem_filterMap.1 (List.mem_of_mem_head? (Option.mem_def.2 h))
            rw [(H i').2 a hia, GateOp.eval]
            have hne : i ≠ i' := by rintro rfl; rw [hoff] at hia; simp at hia

            have hall : ∀ b ∈ (gat gs j).inputs, b = i ∨ b = i' := by
              intro b hb
              by_contra hn
              push Not at hn
              have h3 : ({i, i', b} : Finset ℕ) ⊆ (gat gs j).inputs.toFinset := by
                intro c hc
                simp only [Finset.mem_insert, Finset.mem_singleton] at hc
                rcases hc with rfl | rfl | rfl <;> simpa
              have := Finset.card_le_card h3
              rw [Finset.card_eq_three.2 ⟨i, i', b, hne, fun e => hn.1 e.symm, fun e => hn.2 e.symm,
                rfl⟩] at this
              have := List.toFinset_card_le (gat gs j).inputs
              omega
            apply Bool.eq_iff_iff.2
            rw [List.any_eq_true]
            constructor
            · intro hv; exact ⟨_, List.mem_map.2 ⟨i', hi', rfl⟩, hv⟩
            · rintro ⟨b, hb, hb1⟩
              obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
              rcases hall c hc with rfl | rfl
              · rw [hi0] at hb1; simp at hb1
              · exact hb1
      · simp only [Function.update_of_ne hw, ite_eq_right hw]
        exact H w
    · rw [st_keep N Z gs hd]
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self, ite_true]
        refine ⟨fun h => by simp at h, fun a h => ?_⟩
        simp only [Option.some.injEq] at h
        subst h
        rw [wiresFrom_snoc, getD_snoc, hl2, ite_eq_left rfl]
        simp only [List.map_map]
        congr 1
        apply List.map_congr_left
        intro i hi
        obtain ⟨b, hb⟩ : ∃ b, (st N Z gs j).2 i = some b := by
          cases h : (st N Z gs j).2 i with
          | none => exact absurd ⟨i, hi, h⟩ hd
          | some b => exact ⟨b, rfl⟩
        simp only [Function.comp_apply, hb, Option.getD_some]
        exact (H i).2 b hb
      · simp only [Function.update_of_ne hw, ite_eq_right hw]
        refine ⟨(H w).1, fun a h => ?_⟩
        have hlt := st_lt N Z gs j w a h
        rw [wiresFrom_snoc, getD_snoc, hl2, ite_eq_right (by omega)]
        exact (H w).2 a h

def Live (o : ℕ) : ℕ → Prop :=
  Relation.ReflTransGen (fun g w => ∃ j < gs.length, g = N + j ∧ w ∈ (gat gs j).inputs) o

theorem live_dep (o : ℕ) (x y : List Bool) (hx : x.length = N) (hy : y.length = N)
    (h : ∀ i, Live N gs o i → x.getD i false = y.getD i false) (j : ℕ) (hj : j ≤ gs.length) :
    ∀ w, Live N gs o w →
      (wiresFrom (gs.take j) x).getD w false = (wiresFrom (gs.take j) y).getD w false := by
  induction j with
  | zero => intro w hw; simpa [wiresFrom] using h w hw
  | succ j ih =>
    intro w hw
    have H := ih (by omega)
    rw [take_succ gs j (by omega), wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc,
      length_wiresFrom, length_wiresFrom, hx, hy, List.length_take, Nat.min_eq_left (by omega)]
    split_ifs with hwj
    · congr 1
      apply List.map_congr_left
      intro a ha
      exact H a (hw.tail ⟨j, by omega, hwj, ha⟩)
    · exact H w hw

include hgs in

theorem kill_count (o : ℕ) (Z0 : Finset ℕ) (hZ0 : ∀ i ∈ Z0, i < N ∧ i ∈ Z ∧ Live N gs o i)
    (ho : (st N Z gs gs.length).2 o ≠ none) :
    Z0.card ≤ ((Finset.range gs.length).filter fun i => Dead N Z gs i).card := by
  set k := gs.length with hk
  let K := (Finset.range k).filter fun j => Dead N Z gs j ∧ Live N gs o (N + j)
  let Y := (Finset.range k).filter fun j => (st N Z gs k).2 (N + j) = none ∧ Live N gs o (N + j)
  let Q : Finset (Σ _ : ℕ, ℕ) := K.sigma fun j =>
    (gat gs j).inputs.toFinset.filter fun i => (st N Z gs j).2 i = none
  let W := Z0 ∪ Y.image fun j => N + j
  have hYK : Y ⊆ K := by
    intro j hj
    obtain ⟨hjk, hz, hl⟩ := Finset.mem_filter.1 hj
    refine Finset.mem_filter.2 ⟨hjk, ?_, hl⟩
    by_contra hd
    have hjk' := Finset.mem_range.1 hjk
    rw [st_final N Z gs (show j + 1 ≤ k by omega) (by omega), st_keep N Z gs hd] at hz
    simp at hz
  have hW : W ⊆ Q.image fun q => q.2 := by
    intro w hw
    have hw2 : (st N Z gs k).2 w = none ∧ Live N gs o w := by
      rcases Finset.mem_union.1 hw with h | h
      · obtain ⟨h1, h2, h3⟩ := hZ0 w h
        refine ⟨?_, h3⟩
        rw [st_final N Z gs (Nat.zero_le k) (by omega)]
        simp [st, h2]
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
        exact (Finset.mem_filter.1 hj).2
    have hne : w ≠ o := fun e => ho (e ▸ hw2.1)
    rcases Relation.ReflTransGen.cases_tail hw2.2 with e | ⟨g, hg, j, hj, rfl, hi⟩
    · exact absurd e hne
    · have hoff := st_off N Z gs (show j ≤ k by omega) hw2.1
      refine Finset.mem_image.2 ⟨⟨j, w⟩, Finset.mem_sigma.2 ⟨?_, ?_⟩, rfl⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, ⟨w, hi, hoff⟩, hg⟩
      · exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 hi, hoff⟩
  have hWc : W.card = Z0.card + Y.card := by
    have : Disjoint Z0 (Y.image fun j => N + j) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 h2
      have := (hZ0 _ h1).1
      omega
    show (Z0 ∪ Y.image fun j => N + j).card = _
    rw [Finset.card_union_of_disjoint this,
      Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
  have hQ : Q.card ≤ K.card + Y.card := by
    show (K.sigma _).card ≤ _
    rw [Finset.card_sigma]
    calc ∑ j ∈ K, ((gat gs j).inputs.toFinset.filter fun i => (st N Z gs j).2 i = none).card
        ≤ ∑ j ∈ K, (1 + if j ∈ Y then 1 else 0) := by
          apply Finset.sum_le_sum
          intro j hj
          obtain ⟨hjk, hd, hl⟩ := Finset.mem_filter.1 hj
          have hjk' := Finset.mem_range.1 hjk
          have hok := gat_ok gs hgs j
          have hc := List.toFinset_card_le (gat gs j).inputs
          have hf := Finset.card_filter_le (gat gs j).inputs.toFinset
            fun i => (st N Z gs j).2 i = none
          split_ifs with hY
          · omega
          ·
            have hsome : (st N Z gs k).2 (N + j) ≠ none := fun e =>
              hY (Finset.mem_filter.2 ⟨hjk, e, hl⟩)
            rw [st_final N Z gs (show j + 1 ≤ k by omega) (by omega), st_dead N Z gs hd] at hsome
            simp only [Function.update_self] at hsome
            obtain ⟨i, hi, hia⟩ : ∃ i ∈ (gat gs j).inputs, (st N Z gs j).2 i ≠ none := by
              by_contra hn
              push Not at hn
              apply hsome
              split_ifs
              · rfl
              · rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff]; exact hn
            have hlt : ((gat gs j).inputs.toFinset.filter fun i => (st N Z gs j).2 i = none).card <
                (gat gs j).inputs.toFinset.card :=
              Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, List.mem_toFinset.2 hi, hia⟩)
            omega
      _ = K.card + Y.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_ite_mem,
            Finset.inter_eq_right.2 hYK, Finset.sum_const, smul_eq_mul, mul_one]
  have h1 := Finset.card_le_card hW
  have h2 := Finset.card_image_le (s := Q) (f := fun q => q.2)
  have h3 : K.card ≤ ((Finset.range k).filter fun i => Dead N Z gs i).card :=
    Finset.card_le_card fun j hj => by
      obtain ⟨a, b, _⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_filter.2 ⟨a, b⟩
  omega

include hgs in

theorem kill (o : ℕ) (Z0 : Finset ℕ) (hZ0 : ∀ i ∈ Z0, i < N ∧ i ∈ Z ∧ Live N gs o i)
    (P0 : Finset ℕ) (hP0 : Circuit.eval ⟨gs, o⟩ (inp N (P0 \ Z)) = true) :
    ∃ D : Circuit, Monotone2 D ∧ D.size + Z0.card ≤ gs.length ∧
      ∀ P, D.eval (inp N P) = Circuit.eval ⟨gs, o⟩ (inp N (P \ Z)) := by
  have hv : ∀ P, _ := fun P => st_val N Z gs hgs P gs.length le_rfl o
  simp only [List.take_length] at hv
  have ho : (st N Z gs gs.length).2 o ≠ none := by
    intro e
    have := (hv P0).1 e
    rw [show Circuit.eval ⟨gs, o⟩ (inp N (P0 \ Z)) =
      (wiresFrom gs (inp N (P0 \ Z))).getD o false from rfl, this] at hP0
    exact Bool.noConfusion hP0
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 ho
  refine ⟨⟨(st N Z gs gs.length).1, a⟩, st_ok N Z gs hgs _, ?_, fun P => (hv P).2 a ha⟩
  have h1 := kill_count N Z gs hgs o Z0 hZ0 ho
  have h2 := st_len N Z gs gs.length
  show (st N Z gs gs.length).1.length + Z0.card ≤ gs.length
  omega

end kill

theorem induced : ∀ (n m s : ℕ) (A : Fin n → Fin m → Bool) (R : Finset (Fin n)) (K : Finset (Fin m)), (∀ u ∈ R, ∃ v ∈ K, A u v = false) → (∀ v ∈ K, ∃ u ∈ R, A u v = false) → (∃ u ∈ R, ∃ v ∈ K, A u v = true) → PEqualNP.Represents.RepSizeAtMost A s → ∃ s' : ℕ, PEqualNP.Represents.RepSizeAtMost (fun u v => A u v && decide (u ∈ R) && decide (v ∈ K)) s' ∧ s' + ((Finset.univ.filter (fun a : Fin n => ∃ b : Fin m, A a b = true ∧ ∃ a' : Fin n, A a' b = false)).card + (Finset.univ.filter (fun b : Fin m => ∃ a : Fin n, A a b = true ∧ ∃ b' : Fin m, A a b' = false)).card) ≤ s + ((R.filter (fun a => ∃ b ∈ K, A a b = true)).card + (K.filter (fun b => ∃ a ∈ R, A a b = true)).card) := by
  intro n m s A R K hR hK ⟨u0, hu0, v0, hv0, h0⟩ ⟨⟨gs, o⟩, hC, hs, hrep⟩
  let BL := R.filter fun a => ∃ b ∈ K, A a b = true
  let BR := K.filter fun b => ∃ a ∈ R, A a b = true
  let Z : Finset ℕ := (Finset.univ.filter fun a : Fin n => a ∉ BL).image (fun a : Fin n => (a : ℕ)) ∪
    (Finset.univ.filter fun b : Fin m => b ∉ BR).image (fun b : Fin m => n + (b : ℕ))
  have hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := hC
  have hop : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := fun g hg => (hC g hg).1
  have hZl : ∀ a : Fin n, (a : ℕ) ∈ Z ↔ a ∉ BL := by
    intro a
    simp only [Z, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨x, hx, e⟩ | ⟨x, _, e⟩)
      · rwa [← Fin.ext e]
      · have := a.2; omega
    · exact fun h => Or.inl ⟨a, h, rfl⟩
  have hZr : ∀ b : Fin m, n + (b : ℕ) ∈ Z ↔ b ∉ BR := by
    intro b
    simp only [Z, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨x, _, e⟩ | ⟨x, hx, e⟩)
      · have := x.2; omega
      · rwa [← Fin.ext (show (x : ℕ) = b by omega)]
    · exact fun h => Or.inr ⟨b, h, rfl⟩
  have hmono : ∀ P Q : Finset ℕ, P ⊆ Q → Circuit.eval ⟨gs, o⟩ (inp (n + m) P) = true →
      Circuit.eval ⟨gs, o⟩ (inp (n + m) Q) = true := by
    intro P Q hPQ
    refine mono gs hop _ _ (by simp [inp]) (fun i => ?_) _
    rw [inp_getD, inp_getD, decide_eq_true_eq, decide_eq_true_eq]
    exact fun ⟨a, b⟩ => ⟨a, hPQ b⟩
  have hA : ∀ (u : Fin n) (v : Fin m),
      Circuit.eval ⟨gs, o⟩ (inp (n + m) {(u : ℕ), n + (v : ℕ)}) = A u v := by
    intro u v; rw [← oneEach_eq]; exact hrep u v
  have hoff : ∀ P w, ¬ Live (n + m) gs o w →
      Circuit.eval ⟨gs, o⟩ (inp (n + m) P) = Circuit.eval ⟨gs, o⟩ (inp (n + m) (P.erase w)) := by
    intro P w hw
    have := live_dep (n + m) gs o (inp (n + m) P) (inp (n + m) (P.erase w)) (by simp [inp])
      (by simp [inp]) (fun i hi => by
        rw [inp_getD, inp_getD, decide_eq_decide, Finset.mem_erase]
        have : i ≠ w := fun e => hw (e ▸ hi)
        tauto) gs.length le_rfl o Relation.ReflTransGen.refl
    rw [List.take_length] at this
    exact this
  have hL : ∀ u ∈ forcedL A, Live (n + m) gs o (u : ℕ) := by
    intro u hu
    obtain ⟨v, h1, u', h2⟩ := (Finset.mem_filter.1 hu).2
    by_contra hw
    have e := hoff {(u : ℕ), n + (v : ℕ)} u hw
    rw [hA, h1] at e
    have := hmono _ {(u' : ℕ), n + (v : ℕ)} (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto) e.symm
    rw [hA, h2] at this
    exact Bool.noConfusion this
  have hRr : ∀ v ∈ forcedR A, Live (n + m) gs o (n + (v : ℕ)) := by
    intro v hv
    obtain ⟨u, h1, w, h2⟩ := (Finset.mem_filter.1 hv).2
    by_contra hw
    have e := hoff {(u : ℕ), n + (v : ℕ)} (n + v) hw
    rw [hA, h1] at e
    have := hmono _ {(u : ℕ), n + (w : ℕ)} (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto) e.symm
    rw [hA, h2] at this
    exact Bool.noConfusion this
  have hBL : BL ⊆ forcedL A := by
    intro a ha
    obtain ⟨_, b, hb, hab⟩ := Finset.mem_filter.1 ha
    obtain ⟨a', _, ha'⟩ := hK b hb
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hab, a', ha'⟩
  have hBR : BR ⊆ forcedR A := by
    intro b hb
    obtain ⟨_, a, ha, hab⟩ := Finset.mem_filter.1 hb
    obtain ⟨b', _, hb'⟩ := hR a ha
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a, hab, b', hb'⟩
  let Z0 : Finset ℕ := (forcedL A \ BL).image (fun a : Fin n => (a : ℕ)) ∪
    (forcedR A \ BR).image (fun b : Fin m => n + (b : ℕ))
  have hZ0 : ∀ i ∈ Z0, i < n + m ∧ i ∈ Z ∧ Live (n + m) gs o i := by
    intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ha
      exact ⟨by have := a.2; omega, (hZl a).2 h2, hL a h1⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hb
      exact ⟨by have := b.2; omega, (hZr b).2 h2, hRr b h1⟩
  have hZ0c : Z0.card = (forcedL A \ BL).card + (forcedR A \ BR).card := by
    have hdis : Disjoint ((forcedL A \ BL).image (fun a : Fin n => (a : ℕ)))
        ((forcedR A \ BR).image (fun b : Fin m => n + (b : ℕ))) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨v, _, hv⟩ := Finset.mem_image.1 h2
      have := u.2
      omega
    show (_ ∪ _ : Finset ℕ).card = _
    rw [Finset.card_union_of_disjoint hdis,
      Finset.card_image_of_injective _ (fun a b h => Fin.ext h),
      Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h))]

  have hval : ∀ (u : Fin n) (v : Fin m),
      Circuit.eval ⟨gs, o⟩ (inp (n + m) (({(u : ℕ), n + (v : ℕ)} : Finset ℕ) \ Z)) =
        (A u v && decide (u ∈ R) && decide (v ∈ K)) := by
    intro u v
    by_cases hu : u ∈ BL
    · by_cases hv : v ∈ BR
      · have hu' := (Finset.mem_filter.1 hu).1
        have hv' := (Finset.mem_filter.1 hv).1
        rw [show ({(u : ℕ), n + (v : ℕ)} : Finset ℕ) \ Z = {(u : ℕ), n + (v : ℕ)} from by
          rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
          intro i hi
          rcases Finset.mem_insert.1 hi with rfl | hi
          · rw [hZl]; exact fun h => h hu
          · rw [Finset.mem_singleton.1 hi, hZr]; exact fun h => h hv, hA]
        simp [hu', hv']
      ·
        have hu' := (Finset.mem_filter.1 hu).1
        obtain ⟨b, hb, hab⟩ := hR u hu'
        have e1 : (A u v && decide (u ∈ R) && decide (v ∈ K)) = false := by
          by_contra hne
          simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hne
          exact hv (Finset.mem_filter.2 ⟨hne.2, u, hne.1.2, hne.1.1⟩)
        rw [e1]
        by_contra hne
        rw [Bool.not_eq_false] at hne
        have := hmono _ {(u : ℕ), n + (b : ℕ)} (fun i hi => by
          obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
          rcases Finset.mem_insert.1 h1 with rfl | h1
          · simp
          · rw [Finset.mem_singleton.1 h1] at h2; exact absurd ((hZr v).2 hv) h2) hne
        rw [hA, hab] at this
        exact Bool.noConfusion this
    ·
      have e1 : (A u v && decide (u ∈ R) && decide (v ∈ K)) = false := by
        by_contra hne
        simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hne
        exact hu (Finset.mem_filter.2 ⟨hne.1.2, v, hne.2, hne.1.1⟩)
      rw [e1]
      by_contra hne
      rw [Bool.not_eq_false] at hne
      obtain ⟨b, hb, a, hab⟩ : ∃ b : Fin m, (n + (v : ℕ) ∉ Z → b = v) ∧ ∃ a : Fin n, A a b = false := by
        by_cases hv : v ∈ BR
        · obtain ⟨a, _, ha⟩ := hK v (Finset.mem_filter.1 hv).1
          exact ⟨v, fun _ => rfl, a, ha⟩
        · obtain ⟨a, _, ha⟩ := hK v0 hv0
          exact ⟨v0, fun h => absurd ((hZr v).2 hv) h, a, ha⟩
      have := hmono _ {(a : ℕ), n + (b : ℕ)} (fun i hi => by
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
        rcases Finset.mem_insert.1 h1 with rfl | h1
        · exact absurd ((hZl u).2 hu) h2
        · rw [Finset.mem_singleton.1 h1] at h2 ⊢
          rw [hb h2]; simp) hne
      rw [hA, hab] at this
      exact Bool.noConfusion this
  obtain ⟨D, hD1, hD2, hD3⟩ := kill (n + m) Z gs hgs o Z0 hZ0 {(u0 : ℕ), n + (v0 : ℕ)}
    (by rw [hval]; simp [h0, hu0, hv0])
  refine ⟨D.size, ⟨D, hD1, le_rfl, fun u v => ?_⟩, ?_⟩
  · rw [oneEach_eq, hD3, hval]
  · have c1 := Finset.card_sdiff_add_card_eq_card hBL
    have c2 := Finset.card_sdiff_add_card_eq_card hBR
    have hs' : gs.length ≤ s := hs
    have e1 : (Finset.univ.filter (fun a : Fin n => ∃ b : Fin m, A a b = true ∧
      ∃ a' : Fin n, A a' b = false)).card = (forcedL A).card := by unfold forcedL; congr
    have e2 : (Finset.univ.filter (fun b : Fin m => ∃ a : Fin n, A a b = true ∧
      ∃ b' : Fin m, A a b' = false)).card = (forcedR A).card := by unfold forcedR; congr
    have e3 : (R.filter (fun a => ∃ b ∈ K, A a b = true)).card = BL.card := by congr
    have e4 : (K.filter (fun b => ∃ a ∈ R, A a b = true)).card = BR.card := by congr
    rw [e1, e2]
    omega

end A8.RepInduced

namespace A8
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xffffffffffffffff) 64) 0xffffffffffffffff
def bigNat_1 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1) 64) 0x0) 64) 0x0
def bigNat_2 : Nat := 0x0
def bigNat_3 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1111111111111111) 64) 0x1111111111111111) 64) 0xff000ff000ff000f) 64) 0xf000ff000ff000ff
def bigNat_4 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2222222222222222) 64) 0x2222222222222222) 64) 0xff000ff000ff0) 64) 0xff000ff000ff00
def bigNat_5 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xcccccccccccccccc) 64) 0xcccccccccccccccc) 64) 0xf0000f0000f000) 64) 0xf0000f0000f0000
def bigNat_6 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1111111111111111) 64) 0x1111111111111111) 64) 0xf0f00f0f00f0f0) 64) 0xf0f00f0f00f0f00
def bigNat_7 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x4444444444444444) 64) 0x4444444444444444) 64) 0xf0f00f0f00f0f00) 64) 0xf0f00f0f00f0f00f
def bigNat_8 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xaaaaaaaaaaaaaaaa) 64) 0xaaaaaaaaaaaaaaaa) 64) 0xf0000f0000f0000f) 64) 0xf0000f0000f0
def bigNat_9 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x6d16d16d16d16d16) 64) 0xd16d16d16d16d16d) 64) 0x16d16d16d16d16d1) 64) 0x6d16d16d16d16d16) 64) 0xd16d16d16d16d16d) 64) 0x16d16d16d16d16d1) 64) 0x2492496db4924922) 64) 0x492496db49249224) 64) 0x92496db492492249) 64) 0x2496db4924922492) 64) 0x496db49249224924) 64) 0x96db492492249249
def bigNat_10 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x4504504504504504) 64) 0x5045045045045045) 64) 0x450450450450450) 64) 0x4504504504504504) 64) 0x5045045045045045) 64) 0x450450450450450) 64) 0x4922490002490004) 64) 0x9224900024900049) 64) 0x2249000249000492) 64) 0x2490002490004922) 64) 0x4900024900049224) 64) 0x9000249000492249
def CNQ : ℕ := 4
def CNP : ℕ := 5
def NPQ : ℕ := 20
def FULLP : ℕ := 0xfffff
def ROWM : ℕ := 0x11111
def SHR : List ℕ := [0, 1, 2, 3]
def SHC : List ℕ := [0, 4, 8, 12, 16]
def rowsU (y : ℕ) : ℕ := Nat.lor (Nat.shiftRight y 0) (Nat.lor (Nat.shiftRight y 1) (Nat.lor (Nat.shiftRight y 2) (Nat.lor (Nat.shiftRight y 3) (0))))
def rowsF (y : ℕ) : ℕ := Nat.lor (Nat.shiftLeft y 0) (Nat.lor (Nat.shiftLeft y 1) (Nat.lor (Nat.shiftLeft y 2) (Nat.lor (Nat.shiftLeft y 3) (0))))
def colsU (y : ℕ) : ℕ := Nat.lor (Nat.shiftRight y 0) (Nat.lor (Nat.shiftRight y 4) (Nat.lor (Nat.shiftRight y 8) (Nat.lor (Nat.shiftRight y 12) (Nat.lor (Nat.shiftRight y 16) (0)))))
def colsF (y : ℕ) : ℕ := Nat.lor (Nat.shiftLeft y 0) (Nat.lor (Nat.shiftLeft y 4) (Nat.lor (Nat.shiftLeft y 8) (Nat.lor (Nat.shiftLeft y 12) (Nat.lor (Nat.shiftLeft y 16) (0)))))

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 256
def ops (x y : W) : List W := [x &&& y, x ||| y]

def sep (x : W) : BitVec 128 := x.setWidth 128 &&& ~~~((x >>> 128).setWidth 128)
def cuts (ws : List W) : BitVec 128 := ws.foldr (fun w v => sep w ||| v) 0
def target : W := (0 : BitVec 128) ++ (-1 : BitVec 128)

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 128) (w : W) : Prop :=
  w.getLsbD i.val = true ∧ w.getLsbD (128 + i.val) = false

theorem ops_differs (i : Fin 128) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl
  · simp only [BitVec.getLsbD_and, Bool.and_eq_true, Bool.and_eq_false_iff] at hd
    obtain ⟨⟨ha, hb⟩, hf⟩ := hd
    rcases hf with hf | hf
    · exact .inl ⟨ha, hf⟩
    · exact .inr ⟨hb, hf⟩
  · simp only [BitVec.getLsbD_or, Bool.or_eq_true, Bool.or_eq_false_iff] at hd
    obtain ⟨ht, hfa, hfb⟩ := hd
    rcases ht with ht | ht
    · exact .inl ⟨ht, hfa⟩
    · exact .inr ⟨ht, hfb⟩

theorem sep_spec (a : W) (i : Fin 128) : (sep a).getLsbD i.val = true ↔ differs i a := by
  have hi : i.val < 128 := i.isLt
  simp [sep, differs, hi, Nat.add_comm]

theorem cuts_spec (ws : List W) (i : Fin 128) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih, sep_spec]
    simp

theorem negOneAll : (-1 : BitVec 128) = BitVec.allOnes 128 := by decide +kernel

theorem cuts_full {g : W} (hg : g = target) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by subst hg; unfold differs; decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  rw [negOneAll]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

noncomputable section Fast

def M60 : ℕ := bigNat_0
def P60 : ℕ := bigNat_1

def nsep (x : ℕ) : ℕ :=
  Nat.land (Nat.mod x P60) (Nat.sub M60 (Nat.mod (Nat.shiftRight x 128) P60))

def ncuts (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep w) ih) ws

def len (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

def nisGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun w t _ => List.rec (motive := fun _ => Bool)
      (Nat.beq w M60) (fun _ _ _ => false) t) ws

def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w

def revK (xs : List ℕ) (acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc))
    xs acc

def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)

def orB (x y : Bool) : Bool := Bool.rec y true x

def one0 (next : List ℕ → Bool) (base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  Bool.rec false
    (frc w (fun w2 => revK mid post (fun m => revK pre m (fun r =>
      insK w2 r (fun c => call next c)))))
    (Nat.beq (Nat.lor (nsep w) base) M60)

def pair0 (next : List ℕ → Bool) (a b _sa _sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (one0 next base pre mid post (Nat.land a b))
    (one0 next base pre mid post (Nat.lor a b))

def oneG (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    Bool :=
  frc w (fun w2 => Bool.rec false (revK mid post (fun m => revK pre m (fun r =>
    orB (Bool.rec false (insK w2 r (fun c => call next c))
      (Nat.beq (Nat.lor (nsep w2) base) M60))
    (orB (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => call next c)))
      (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sa) M60))
    (orB (Bool.rec false (insK b r (fun r1 => insK w2 r1 (fun c => call next c)))
      (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sb) M60))
      (Bool.rec false
        (insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => call next c))))
        (Nat.ble 2 extra)))))))
    (orB (Nat.beq (Nat.lor (nsep w2) base) M60)
      (orB (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sa) M60)
        (orB (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sb) M60) (Nat.ble 2 extra)))))

def pairG (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (oneG next extra a b sa sb base pre mid post (Nat.land a b))
    (oneG next extra a b sa sb base pre mid post (Nat.lor a b))

def innerAux (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (a sa : ℕ)
    (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep b))) true
        (P a b sa (nsep b) (Nat.lor (Nat.lor preCut midCut) (ncuts post)) pre mid post))
    rest mid midCut

def outerAux (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (ws pre : List ℕ)
    (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep a))) true
        (innerAux P a (nsep a) pre preCut rest [] 0))
    ws pre preCut

noncomputable section ClassFast

theorem frcC_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by
  cases w <;> rfl

def frcN (w : ℕ) (k : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (k Nat.zero) (fun m _ => k (Nat.succ m)) w

theorem frcN_eq (w : ℕ) (k : ℕ → ℕ) : frcN w k = k w := by
  cases w <;> rfl

theorem orBC_eq (x y : Bool) : orB x y = (x || y) := by
  cases x <;> rfl

def mixP (nq i j : ℕ) : ℕ := (i / nq) * nq + j % nq

theorem mixP_lt {nq np i : ℕ} (j : ℕ) (hq : 0 < nq) (hi : i < np * nq) : mixP nq i j < np * nq := by
  unfold mixP
  have h1 : i / nq < np := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
  have h2 : j % nq < nq := Nat.mod_lt _ hq
  have h3 : (i / nq + 1) * nq ≤ np * nq := Nat.mul_le_mul_right _ h1
  rw [Nat.add_mul, Nat.one_mul] at h3
  omega

def andB (x y : Bool) : Bool := Bool.rec false y x

theorem andB_eq (x y : Bool) : andB x y = (x && y) := by cases x <;> rfl

theorem tb_land (a b q : ℕ) : (Nat.land a b).testBit q = (a.testBit q && b.testBit q) :=
  Nat.testBit_and a b q

theorem tb_lor (a b q : ℕ) : (Nat.lor a b).testBit q = (a.testBit q || b.testBit q) :=
  Nat.testBit_or a b q

theorem tb_xor (a b q : ℕ) : (Nat.xor a b).testBit q = Bool.xor (a.testBit q) (b.testBit q) :=
  Nat.testBit_xor a b q

def subM (h c : ℕ) : Bool := Nat.beq (Nat.land h c) h

theorem subM_true (h c : ℕ) (H : ∀ q, h.testBit q = true → c.testBit q = true) :
    subM h c = true := by
  unfold subM
  have e : Nat.land h c = h := by
    apply Nat.eq_of_testBit_eq
    intro q
    rw [tb_land]
    cases hh : h.testBit q
    · rfl
    · rw [H q hh]
      rfl
  rw [e]
  exact Nat.beq_refl h

theorem disj_true (a h : ℕ) (H : ∀ q, a.testBit q = true → h.testBit q = true → False) :
    Nat.beq (Nat.land a h) 0 = true := by
  have e : Nat.land a h = 0 := by
    apply Nat.eq_of_testBit_eq
    intro q
    rw [tb_land, Nat.zero_testBit]
    cases ha : a.testBit q
    · rfl
    · cases hh : h.testBit q
      · rfl
      · exact (H q ha hh).elim
  rw [e]
  rfl

def orShR (y : ℕ) (l : List ℕ) : ℕ := l.foldr (fun s acc => Nat.lor (Nat.shiftRight y s) acc) 0

def orShL (y : ℕ) (l : List ℕ) : ℕ := l.foldr (fun s acc => Nat.lor (Nat.shiftLeft y s) acc) 0

theorem orShR_tb (y q : ℕ) : ∀ l : List ℕ, (orShR y l).testBit q = true →
    ∃ s ∈ l, y.testBit (s + q) = true := by
  intro l
  induction l with
  | nil =>
    intro h
    rw [show orShR y [] = 0 from rfl, Nat.zero_testBit] at h
    exact Bool.noConfusion h
  | cons s l ih =>
    intro h
    rw [show orShR y (s :: l) = Nat.lor (Nat.shiftRight y s) (orShR y l) from rfl, tb_lor,
      Bool.or_eq_true] at h
    rcases h with h | h
    · refine ⟨s, List.mem_cons_self, ?_⟩
      rw [← Nat.testBit_shiftRight]
      exact h
    · obtain ⟨s2, h1, h2⟩ := ih h
      exact ⟨s2, List.mem_cons_of_mem _ h1, h2⟩

theorem orShL_tb (y q : ℕ) : ∀ l : List ℕ, (orShL y l).testBit q = true →
    ∃ s ∈ l, s ≤ q ∧ y.testBit (q - s) = true := by
  intro l
  induction l with
  | nil =>
    intro h
    rw [show orShL y [] = 0 from rfl, Nat.zero_testBit] at h
    exact Bool.noConfusion h
  | cons s l ih =>
    intro h
    rw [show orShL y (s :: l) = Nat.lor (Nat.shiftLeft y s) (orShL y l) from rfl, tb_lor,
      Bool.or_eq_true] at h
    rcases h with h | h
    · have h2 : (y <<< s).testBit q = true := h
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h2
      exact ⟨s, List.mem_cons_self, h2.1, h2.2⟩
    · obtain ⟨s2, h1, h2, h3⟩ := ih h
      exact ⟨s2, List.mem_cons_of_mem _ h1, h2, h3⟩

theorem cnq_pos : 0 < CNQ := by decide

theorem npq_eq : NPQ = CNP * CNQ := by decide

theorem npq_le : NPQ ≤ 128 := by decide

theorem shr_lt : ∀ s ∈ SHR, s < CNQ := by decide

theorem shc_dvd : ∀ s ∈ SHC, CNQ ∣ s := by decide

theorem rowsU_eq (y : ℕ) : rowsU y = orShR y SHR := rfl

theorem rowsF_eq (y : ℕ) : rowsF y = orShL y SHR := rfl

theorem colsU_eq (y : ℕ) : colsU y = orShR y SHC := rfl

theorem colsF_eq (y : ℕ) : colsF y = orShL y SHC := rfl

theorem full_eq : FULLP = 2 ^ NPQ - 1 := by decide +kernel

theorem rowm_ok : ∀ q, q < NPQ → ROWM.testBit q = true → q % CNQ = 0 := by decide +kernel

theorem rowm_le : ROWM ≤ FULLP := by decide +kernel

theorem rowm_tb (q : ℕ) (h : ROWM.testBit q = true) : q % CNQ = 0 := by
  by_cases hq : q < NPQ
  · exact rowm_ok q hq h
  · have h0 := rowm_le
    rw [full_eq] at h0
    have hp : 0 < 2 ^ NPQ := Nat.two_pow_pos NPQ
    have h1 : ROWM < 2 ^ NPQ := by omega
    have h2 : ROWM < 2 ^ q :=
      Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow h2] at h
    exact Bool.noConfusion h

theorem full_tb (q : ℕ) : FULLP.testBit q = decide (q < NPQ) := by
  rw [full_eq, Nat.testBit_two_pow_sub_one]

def hull (x : ℕ) : ℕ :=
  frcN x (fun y => frcN (Nat.land (rowsU y) ROWM) (fun r => frcN (colsU y) (fun c =>
    Nat.land (rowsF r) (colsF c))))

theorem div_help {n q t t2 : ℕ} (hn : 0 < n) (ht : t ≤ q) (h0 : (q - t) % n = 0) (h1 : t < n)
    (h2 : t2 < n) : (q - t + t2) / n = q / n := by
  obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero h0
  have e1 : q - t + t2 = n * r + t2 := by rw [hr]
  have e2 : q = n * r + t := by omega
  rw [e1, e2, Nat.mul_add_div hn, Nat.mul_add_div hn, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2]

theorem mod_help {n q u u2 : ℕ} (hu : u ≤ q) (hd : n ∣ u) (hd2 : n ∣ u2) :
    (q - u + u2) % n = q % n := by
  obtain ⟨a, rfl⟩ := hd
  obtain ⟨b, rfl⟩ := hd2
  have e : q = (q - n * a) + n * a := by omega
  rw [Nat.add_mul_mod_self_left]
  conv_rhs => rw [e, Nat.add_mul_mod_self_left]

theorem hull_tb (x q : ℕ) (h : (hull x).testBit q = true) :
    ∃ i i', x.testBit i = true ∧ x.testBit i' = true ∧ q = mixP CNQ i i' := by
  unfold hull at h
  rw [frcN_eq, frcN_eq, frcN_eq, tb_land, Bool.and_eq_true] at h
  obtain ⟨hr, hc⟩ := h
  rw [rowsF_eq] at hr
  obtain ⟨t, ht, htq, hb⟩ := orShL_tb _ _ _ hr
  rw [tb_land, Bool.and_eq_true] at hb
  obtain ⟨hb1, hb2⟩ := hb
  have hmod := rowm_tb _ hb2
  rw [rowsU_eq] at hb1
  obtain ⟨t2, ht2, hx1⟩ := orShR_tb _ _ _ hb1
  rw [colsF_eq] at hc
  obtain ⟨u, hu, huq, hc1⟩ := orShL_tb _ _ _ hc
  rw [colsU_eq] at hc1
  obtain ⟨u2, hu2, hx2⟩ := orShR_tb _ _ _ hc1
  refine ⟨t2 + (q - t), u2 + (q - u), hx1, hx2, ?_⟩
  have e1 : (t2 + (q - t)) / CNQ = q / CNQ := by
    rw [Nat.add_comm]
    exact div_help cnq_pos htq hmod (shr_lt t ht) (shr_lt t2 ht2)
  have e2 : (u2 + (q - u)) % CNQ = q % CNQ := by
    rw [Nat.add_comm]
    exact mod_help huq (shc_dvd u hu) (shc_dvd u2 hu2)
  unfold mixP
  rw [e1, e2]
  exact (Nat.div_add_mod' q CNQ).symm

def tw (l : List ℕ) : ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ t => t)
    (fun a _ ih o t => frcN (Nat.lor o a) (fun o2 => ih o2 (Nat.lor t (Nat.land o a)))) l

theorem tw_cons (a : ℕ) (l : List ℕ) (o t : ℕ) :
    tw (a :: l) o t = tw l (Nat.lor o a) (Nat.lor t (Nat.land o a)) := by
  have e : tw (a :: l) o t =
      frcN (Nat.lor o a) (fun o2 => tw l o2 (Nat.lor t (Nat.land o a))) := rfl
  rw [e, frcN_eq]

theorem tw_spec (q : ℕ) : ∀ (as : List ℕ) (o t : ℕ), (tw as o t).testBit q = false →
    t.testBit q = false ∧ (o.testBit q = true → ∀ a ∈ as, a.testBit q = false) ∧
    as.Pairwise (fun a b => ¬ (a.testBit q = true ∧ b.testBit q = true)) := by
  intro as
  induction as with
  | nil => intro o t h; exact ⟨h, fun _ a ha => by simp at ha, List.Pairwise.nil⟩
  | cons a l ih =>
    intro o t h
    rw [tw_cons] at h
    obtain ⟨h1, h2, h3⟩ := ih (Nat.lor o a) (Nat.lor t (Nat.land o a)) h
    rw [tb_lor, Bool.or_eq_false_iff, tb_land] at h1
    refine ⟨h1.1, ?_, ?_⟩
    · intro ho b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have h4 := h1.2
        rw [ho] at h4
        simpa using h4
      · exact h2 (by rw [tb_lor, ho]; rfl) b hb
    · refine List.pairwise_cons.mpr ⟨?_, h3⟩
      intro b hb hab
      have h4 := h2 (by rw [tb_lor, hab.1]; simp) b hb
      rw [h4] at hab
      exact Bool.noConfusion hab.2

def spN (w : ℕ) : ℕ := Nat.land (nsep w) FULLP

def priv (t a : ℕ) : ℕ := hull (Nat.land a (Nat.xor t FULLP))

def tightL (t : ℕ) (as : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun a _ ih acc => frc (priv t a) (fun p =>
      andB (subM p a) (andB (Nat.beq (Nat.land acc p) 0)
        (frc (Nat.lor acc p) (fun acc2 => ih acc2))))) as

theorem tightL_cons (t a : ℕ) (l : List ℕ) (acc : ℕ) :
    tightL t (a :: l) acc = (subM (priv t a) a && (Nat.beq (Nat.land acc (priv t a)) 0 &&
      tightL t l (Nat.lor acc (priv t a)))) := by
  have e : tightL t (a :: l) acc = frc (priv t a) (fun p =>
      andB (subM p a) (andB (Nat.beq (Nat.land acc p) 0)
        (frc (Nat.lor acc p) (fun acc2 => tightL t l acc2)))) := rfl
  rw [e, frcC_eq, andB_eq, andB_eq, frcC_eq]

def sepK (wn : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [])
    (fun w _ ih k => frc (spN w) (fun a => ih (fun l => k (a :: l)))) wn k

theorem sepK_eq (wn : List ℕ) : ∀ k : List ℕ → Bool, sepK wn k = k (wn.map spN) := by
  induction wn with
  | nil => intro k; rfl
  | cons w l ih =>
    intro k
    have e : sepK (w :: l) k = frc (spN w) (fun a => sepK l (fun l2 => k (a :: l2))) := rfl
    rw [e, frcC_eq, ih]
    rfl

def prvK (t : ℕ) (as : List ℕ) (k : List (ℕ × ℕ) → Bool) : Bool :=
  List.rec (motive := fun _ => (List (ℕ × ℕ) → Bool) → Bool) (fun k => k [])
    (fun a _ ih k => frc (priv t a) (fun p => ih (fun l => k ((p, a) :: l)))) as k

theorem prvK_eq (t : ℕ) (as : List ℕ) : ∀ k : List (ℕ × ℕ) → Bool,
    prvK t as k = k (as.map (fun a => (priv t a, a))) := by
  induction as with
  | nil => intro k; rfl
  | cons a l ih =>
    intro k
    have e : prvK t (a :: l) k =
        frc (priv t a) (fun p => prvK t l (fun l2 => k ((p, a) :: l2))) := rfl
    rw [e, frcC_eq, ih]
    rfl

def okA (pa : List (ℕ × ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun it _ ih => andB (subM it.1 it.2) ih) pa

theorem okA_true : ∀ pa : List (ℕ × ℕ),
    (∀ it ∈ pa, ∀ q, it.1.testBit q = true → it.2.testBit q = true) → okA pa = true := by
  intro pa
  induction pa with
  | nil => intro _; rfl
  | cons it l ih =>
    intro h
    have e : okA (it :: l) = andB (subM it.1 it.2) (okA l) := rfl
    rw [e, andB_eq, subM_true _ _ (h it List.mem_cons_self),
      ih (fun it2 h2 => h it2 (List.mem_cons_of_mem _ h2))]
    rfl

def twF (pa : List (ℕ × ℕ)) : ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ t => t)
    (fun it _ ih o t => frcN (Nat.lor o it.1) (fun o2 => ih o2 (Nat.lor t (Nat.land o it.1)))) pa

theorem twF_eq : ∀ (pa : List (ℕ × ℕ)) (o t : ℕ), twF pa o t = tw (pa.map Prod.fst) o t := by
  intro pa
  induction pa with
  | nil => intro o t; rfl
  | cons it l ih =>
    intro o t
    have e : twF (it :: l) o t =
        frcN (Nat.lor o it.1) (fun o2 => twF l o2 (Nat.lor t (Nat.land o it.1))) := rfl
    rw [e, frcN_eq, ih, List.map_cons, tw_cons]

def itemsOf (t2 : ℕ) (pa : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ)) []
    (fun it _ ih => Bool.rec (it :: ih) ih (Nat.beq (Nat.land it.1 t2) 0)) pa

def cbase (t2 : ℕ) (pa : List (ℕ × ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun it _ ih => Bool.rec ih (Nat.lor it.2 ih) (Nat.beq (Nat.land it.1 t2) 0)) pa

def itemsK (t2 : ℕ) (pa : List (ℕ × ℕ)) (k : List (ℕ × ℕ) → ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List (ℕ × ℕ) → ℕ → Bool) → Bool) (fun k => k [] 0)
    (fun it _ ih k => Bool.rec (ih (fun l b => k (it :: l) b))
      (ih (fun l b => frc (Nat.lor it.2 b) (fun b2 => k l b2)))
      (Nat.beq (Nat.land it.1 t2) 0)) pa k

theorem itemsK_eq (t2 : ℕ) (pa : List (ℕ × ℕ)) : ∀ k : List (ℕ × ℕ) → ℕ → Bool,
    itemsK t2 pa k = k (itemsOf t2 pa) (cbase t2 pa) := by
  induction pa with
  | nil => intro k; rfl
  | cons it l ih =>
    intro k
    have e : itemsK t2 (it :: l) k = Bool.rec (itemsK t2 l (fun l2 b => k (it :: l2) b))
        (itemsK t2 l (fun l2 b => frc (Nat.lor it.2 b) (fun b2 => k l2 b2)))
        (Nat.beq (Nat.land it.1 t2) 0) := rfl
    have e1 : itemsOf t2 (it :: l) = Bool.rec (it :: itemsOf t2 l) (itemsOf t2 l)
        (Nat.beq (Nat.land it.1 t2) 0) := rfl
    have e2 : cbase t2 (it :: l) = Bool.rec (cbase t2 l) (Nat.lor it.2 (cbase t2 l))
        (Nat.beq (Nat.land it.1 t2) 0) := rfl
    rw [e, e1, e2]
    cases Nat.beq (Nat.land it.1 t2) 0
    · exact ih _
    · show itemsK t2 l (fun l2 b => frc (Nat.lor it.2 b) (fun b2 => k l2 b2)) = _
      rw [ih, frcC_eq]

def fld (x i : ℕ) : ℕ := Nat.land (Nat.shiftRight x (Nat.mul NPQ i)) FULLP

def put (x i v : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft v (Nat.mul NPQ i))

theorem fld_tb (x i q : ℕ) :
    (fld x i).testBit q = (x.testBit (NPQ * i + q) && decide (q < NPQ)) := by
  unfold fld
  rw [tb_land, full_tb]
  show ((x >>> (NPQ * i)).testBit q && decide (q < NPQ)) = _
  rw [Nat.testBit_shiftRight]

theorem put_tb (x i v r : ℕ) :
    (put x i v).testBit r = (x.testBit r || (decide (NPQ * i ≤ r) && v.testBit (r - NPQ * i))) := by
  unfold put
  rw [tb_lor]
  show (x.testBit r || (v <<< (NPQ * i)).testBit r) = _
  rw [Nat.testBit_shiftLeft]

theorem fld_lt (x i q : ℕ) (h : (fld x i).testBit q = true) : q < NPQ := by
  rw [fld_tb, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem fld_zero (j q : ℕ) : (fld 0 j).testBit q = false := by
  rw [fld_tb, Nat.zero_testBit]
  rfl

theorem fld_put_same (x i v q : ℕ) (hv : ∀ r, v.testBit r = true → r < NPQ) :
    (fld (put x i v) i).testBit q = ((fld x i).testBit q || v.testBit q) := by
  rw [fld_tb, put_tb, fld_tb]
  have e : NPQ * i + q - NPQ * i = q := by omega
  have e2 : decide (NPQ * i ≤ NPQ * i + q) = true := decide_eq_true (by omega)
  rw [e, e2]
  cases h : v.testBit q
  · simp
  · have e3 : decide (q < NPQ) = true := decide_eq_true (hv q h)
    rw [e3]
    simp

theorem fld_put_ne (x i j v q : ℕ) (hv : ∀ r, v.testBit r = true → r < NPQ) (hij : j ≠ i) :
    (fld (put x i v) j).testBit q = (fld x j).testBit q := by
  rw [fld_tb, put_tb, fld_tb]
  by_cases hq : q < NPQ
  · have e : (decide (NPQ * i ≤ NPQ * j + q) && v.testBit (NPQ * j + q - NPQ * i)) = false := by
      by_cases hle : NPQ * i ≤ NPQ * j + q
      · have hb : v.testBit (NPQ * j + q - NPQ * i) = false := by
          cases hc : v.testBit (NPQ * j + q - NPQ * i)
          · rfl
          · exfalso
            have h1 := hv _ hc
            rcases Nat.lt_or_gt_of_ne hij with h2 | h2
            · have h3 : NPQ * (j + 1) ≤ NPQ * i := Nat.mul_le_mul_left _ h2
              rw [Nat.mul_add, Nat.mul_one] at h3
              omega
            · have h3 : NPQ * (i + 1) ≤ NPQ * j := Nat.mul_le_mul_left _ h2
              rw [Nat.mul_add, Nat.mul_one] at h3
              omega
        rw [hb]
        exact Bool.and_false _
      · rw [decide_eq_false hle]
        rfl
    rw [e, Bool.or_false]
  · rw [decide_eq_false hq, Bool.and_false, Bool.and_false]

theorem fld_put_mono (x i j v q : ℕ) (hv : ∀ r, v.testBit r = true → r < NPQ)
    (h : (fld x j).testBit q = true) : (fld (put x i v) j).testBit q = true := by
  by_cases hij : j = i
  · rw [hij, fld_put_same x i v q hv]
    rw [hij] at h
    rw [h]
    rfl
  · rw [fld_put_ne x i j v q hv hij]
    exact h

def chkU (bc hs cs : ℕ) (n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun _ ih i pre => frc (Nat.lor pre (fld cs i)) (fun c =>
      andB (subM (fld hs i) (Nat.lor bc c)) (ih (Nat.succ i) c))) n

theorem chkU_succ (bc hs cs n i pre : ℕ) : chkU bc hs cs (n + 1) i pre =
    (subM (fld hs i) (Nat.lor bc (Nat.lor pre (fld cs i))) &&
      chkU bc hs cs n (i + 1) (Nat.lor pre (fld cs i))) := by
  have e : chkU bc hs cs (n + 1) i pre = frc (Nat.lor pre (fld cs i)) (fun c =>
      andB (subM (fld hs i) (Nat.lor bc c)) (chkU bc hs cs n (Nat.succ i) c)) := rfl
  rw [e, frcC_eq, andB_eq]

theorem chkU_true (bc hs cs : ℕ) : ∀ (n i pre : ℕ),
    (∀ q i2, i2 < i → 1 ≤ i2 → (fld cs i2).testBit q = true → pre.testBit q = true) →
    (∀ i1 q, i ≤ i1 → i1 < i + n → (fld hs i1).testBit q = true →
      bc.testBit q = true ∨ ∃ i2, 1 ≤ i2 ∧ i2 ≤ i1 ∧ (fld cs i2).testBit q = true) →
    1 ≤ i → chkU bc hs cs n i pre = true := by
  intro n
  induction n with
  | zero => intro i pre _ _ _; rfl
  | succ n ih =>
    intro i pre hpre hcov hi
    rw [chkU_succ]
    have h1 : subM (fld hs i) (Nat.lor bc (Nat.lor pre (fld cs i))) = true := by
      apply subM_true
      intro q hq
      rw [tb_lor, tb_lor]
      rcases hcov i q (Nat.le_refl i) (by omega) hq with hb | ⟨i2, h2, h3, h4⟩
      · rw [hb]
        rfl
      · by_cases h5 : i2 = i
        · rw [h5] at h4
          rw [h4]
          simp
        · rw [hpre q i2 (by omega) h2 h4]
          simp
    have h2 : chkU bc hs cs n (i + 1) (Nat.lor pre (fld cs i)) = true := by
      apply ih
      · intro q i2 hlt h1' hb
        rw [tb_lor]
        by_cases h5 : i2 = i
        · rw [h5] at hb
          rw [hb]
          simp
        · rw [hpre q i2 (by omega) h1' hb]
          rfl
      · intro i1 q h3 h4 hb
        exact hcov i1 q (by omega) (by omega) hb
      · omega
    rw [h1, h2]
    rfl

def tryU (K bc p a : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs : ℕ) (n : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih cl => orB
      (Bool.rec false
        (frc (put us cl p) (fun us2 => frc (put hs cl (hull (Nat.lor (fld us cl) p))) (fun hs2 =>
          frc (put cs cl a) (fun cs2 => andB (chkU bc hs2 cs2 K 1 0) (cont us2 hs2 cs2)))))
        (Nat.beq (Nat.land (fld us cl) p) 0))
      (ih (Nat.succ cl))) n

theorem tryU_succ (K bc p a : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs n cl : ℕ) :
    tryU K bc p a cont us hs cs (n + 1) cl =
    ((Nat.beq (Nat.land (fld us cl) p) 0 &&
      (chkU bc (put hs cl (hull (Nat.lor (fld us cl) p))) (put cs cl a) K 1 0 &&
        cont (put us cl p) (put hs cl (hull (Nat.lor (fld us cl) p))) (put cs cl a))) ||
     tryU K bc p a cont us hs cs n (cl + 1)) := by
  have e : tryU K bc p a cont us hs cs (n + 1) cl = orB
      (Bool.rec false
        (frc (put us cl p) (fun us2 => frc (put hs cl (hull (Nat.lor (fld us cl) p))) (fun hs2 =>
          frc (put cs cl a) (fun cs2 => andB (chkU bc hs2 cs2 K 1 0) (cont us2 hs2 cs2)))))
        (Nat.beq (Nat.land (fld us cl) p) 0))
      (tryU K bc p a cont us hs cs n (Nat.succ cl)) := rfl
  rw [e, orBC_eq, frcC_eq, frcC_eq, frcC_eq, andB_eq]
  cases Nat.beq (Nat.land (fld us cl) p) 0 <;> rfl

theorem tryU_true (K bc p a : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs : ℕ) (c0 : ℕ)
    (h1 : Nat.beq (Nat.land (fld us c0) p) 0 = true)
    (h2 : chkU bc (put hs c0 (hull (Nat.lor (fld us c0) p))) (put cs c0 a) K 1 0 = true)
    (h3 : cont (put us c0 p) (put hs c0 (hull (Nat.lor (fld us c0) p))) (put cs c0 a) = true) :
    ∀ (n cl : ℕ), cl ≤ c0 → c0 < cl + n → tryU K bc p a cont us hs cs n cl = true := by
  intro n
  induction n with
  | zero => intro cl h4 h5; omega
  | succ n ih =>
    intro cl h4 h5
    rw [tryU_succ]
    by_cases h6 : cl = c0
    · rw [h6, h1, h2, h3]
      rfl
    · rw [ih (cl + 1) (by omega) (by omega)]
      exact Bool.or_true _

def orA (l : List (ℕ × ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun it _ ih => Nat.lor it.2 ih) l

def go (K base : ℕ) (l : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => true)
    (fun it rest ih us hs cs => frc (Nat.lor base (orA rest)) (fun bc =>
      tryU K bc it.1 it.2 ih us hs cs (Nat.succ K) 0)) l

theorem go_cons (K base : ℕ) (it : ℕ × ℕ) (rest : List (ℕ × ℕ)) (us hs cs : ℕ) :
    go K base (it :: rest) us hs cs =
      tryU K (Nat.lor base (orA rest)) it.1 it.2 (go K base rest) us hs cs (K + 1) 0 := by
  have e : go K base (it :: rest) us hs cs = frc (Nat.lor base (orA rest)) (fun bc =>
      tryU K bc it.1 it.2 (go K base rest) us hs cs (Nat.succ K) 0) := rfl
  rw [e, frcC_eq]

def clsK (K : ℕ) (wn : List ℕ) : Bool :=
  sepK wn (fun as => frc (tw as 0 0) (fun t =>
    Bool.rec
      (prvK t as (fun pa => andB (okA pa) (frc (twF pa 0 0) (fun t2 =>
        itemsK t2 pa (fun its base => go K base its 0 0 0)))))
      (tightL t as 0)
      (Nat.beq K 0)))

theorem clsK_zero (wn : List ℕ)
    (h : tightL (tw (wn.map spN) 0 0) (wn.map spN) 0 = true) : clsK 0 wn = true := by
  unfold clsK
  rw [sepK_eq, frcC_eq]
  exact h

theorem clsK_pos (K : ℕ) (wn : List ℕ) (hK : K ≠ 0)
    (h1 : okA ((wn.map spN).map (fun a => (priv (tw (wn.map spN) 0 0) a, a))) = true)
    (h2 : go K
      (cbase (tw (((wn.map spN).map (fun a => (priv (tw (wn.map spN) 0 0) a, a))).map Prod.fst) 0 0)
        ((wn.map spN).map (fun a => (priv (tw (wn.map spN) 0 0) a, a))))
      (itemsOf (tw (((wn.map spN).map (fun a => (priv (tw (wn.map spN) 0 0) a, a))).map Prod.fst) 0 0)
        ((wn.map spN).map (fun a => (priv (tw (wn.map spN) 0 0) a, a)))) 0 0 0 = true) :
    clsK K wn = true := by
  unfold clsK
  rw [sepK_eq, frcC_eq]
  have e : Nat.beq K 0 = false := by
    cases K with
    | zero => exact absurd rfl hK
    | succ n => rfl
  rw [e]
  show prvK _ _ _ = true
  rw [prvK_eq, andB_eq, h1, frcC_eq, twF_eq, itemsK_eq, h2]
  rfl

def clsT (k : ℕ) (ws : List ℕ) : Bool := clsK (Nat.sub (Nat.succ (Nat.succ k)) (len ws)) ws

end ClassFast

def stepF (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  Bool.rec
    (Bool.rec (outerAux (pairG next (Nat.sub (Nat.succ (Nat.succ k1)) (len ws))) ws [] 0)
      (outerAux (pair0 next) ws [] 0) (Nat.beq (len ws) (Nat.succ (Nat.succ k1))))
    true (nisGoal ws)

def nopt (k : ℕ) (ws : List ℕ) : Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool) (fun ws => nisGoal ws)
    (fun k1 ih ws => Bool.rec false (stepF k1 ih ws) (clsT k1 ws)) k ws

def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

def cutR (l : List ℕ) : ℕ := l.foldr (fun x c => Nat.lor c (nsep x)) 0

def baseOf (pre mid post : List ℕ) : ℕ := Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post)

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def opsN (a b : ℕ) : List ℕ :=
  [Nat.land a b, Nat.lor a b]

abbrev Split := List ℕ × ℕ × List ℕ × ℕ × List ℕ

def innerS (pre : List ℕ) (a : ℕ) : List ℕ → List ℕ → List Split
  | [], _ => []
  | b :: post, mid => (pre, a, mid, b, post) :: innerS pre a post (b :: mid)

def outerS : List ℕ → List ℕ → List Split
  | [], _ => []
  | a :: rest, pre => innerS pre a rest [] ++ outerS rest (a :: pre)

def kids0 (base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if Nat.beq (Nat.lor (nsep w) base) M60 = true then [ins w r] else []

def kidsG (extra a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  (if Nat.beq (Nat.lor (nsep w) base) M60 = true then [ins w r] else []) ++
  ((if Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = true then [ins w (ins a r)] else []) ++
  ((if Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = true then [ins w (ins b r)] else []) ++
   (if Nat.ble 2 extra = true then [ins w (ins a (ins b r))] else [])))

def kidsPair0 (t : Split) : List (List ℕ) :=
  (opsN t.2.1 t.2.2.2.1).flatMap (kids0 (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2))

def kidsPairG (extra : ℕ) (t : Split) : List (List ℕ) :=
  (opsN t.2.1 t.2.2.2.1).flatMap
    (kidsG extra t.2.1 t.2.2.2.1 (nsep t.2.1) (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2)
      (rOf t.1 t.2.2.1 t.2.2.2.2))

def kidsL (k1 : ℕ) (ws : List ℕ) : List (List ℕ) :=
  if Nat.beq (len ws) (Nat.succ (Nat.succ k1)) = true then (outerS ws []).flatMap kidsPair0
  else (outerS ws []).flatMap (kidsPairG (Nat.sub (Nat.succ (Nat.succ k1)) (len ws)))

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by
  cases w <;> rfl

theorem revK_eq (xs : List ℕ) : ∀ (acc : List ℕ) (k : List ℕ → Bool),
    revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro acc k; rfl
  | cons x xs ih =>
    intro acc k
    have e : revK (x :: xs) acc k = revK xs (x :: acc) k := rfl
    rw [e, ih]
    simp

theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k : List ℕ → Bool, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : insK w (x :: xs) k =
        Bool.rec (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) := rfl
    rw [e, brec, ih]
    by_cases h : Nat.ble w x = true <;> simp [ins, h]

theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call
  cases next c <;> rfl

theorem orB_eq (x y : Bool) : orB x y = (x || y) := by
  cases x <;> rfl

theorem one0_eq (next : List ℕ → Bool) (base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    one0 next base pre mid post w = (kids0 base (rOf pre mid post) w).any next := by
  unfold one0 kids0 rOf
  rw [brec]
  generalize Nat.beq (Nat.lor (nsep w) base) M60 = c
  cases c <;> simp [frc_eq, revK_eq, insK_eq, call_eq]

theorem oneG_eq (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ)
    (w : ℕ) :
    oneG next extra a b sa sb base pre mid post w =
      (kidsG extra a b sa sb base (rOf pre mid post) w).any next := by
  unfold oneG kidsG rOf
  simp only [frc_eq, revK_eq, insK_eq, call_eq, orB_eq, brec, List.any_append]
  generalize Nat.beq (Nat.lor (nsep w) base) M60 = c1
  generalize Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = c2
  generalize Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = c3
  generalize Nat.ble 2 extra = c4
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> simp

theorem pair0_eq (next : List ℕ → Bool) (a b sa sb base : ℕ) (pre mid post : List ℕ) :
    pair0 next a b sa sb base pre mid post =
      ((opsN a b).flatMap (kids0 base (rOf pre mid post))).any next := by
  unfold pair0 opsN
  simp only [orB_eq, one0_eq, List.flatMap_cons, List.flatMap_nil, List.any_append,
    List.any_nil, Bool.or_false]

theorem pairG_eq (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) :
    pairG next extra a b sa sb base pre mid post =
      ((opsN a b).flatMap (kidsG extra a b sa sb base (rOf pre mid post))).any next := by
  unfold pairG opsN
  simp only [orB_eq, oneG_eq, List.flatMap_cons, List.flatMap_nil, List.any_append,
    List.any_nil, Bool.or_false]

def HP (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (t : Split) : Bool :=
  P t.2.1 t.2.2.2.1 (nsep t.2.1) (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2)
    t.1 t.2.2.1 t.2.2.2.2

theorem innerAux_eq (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (a : ℕ)
    (pre : List ℕ) : ∀ rest mid : List ℕ,
    innerAux P a (nsep a) pre (cutR pre) rest mid (cutR mid) =
      (innerS pre a rest mid).any (HP P) := by
  intro rest
  induction rest with
  | nil => intro mid; rfl
  | cons b post ih =>
    intro mid
    have e : innerAux P a (nsep a) pre (cutR pre) (b :: post) mid (cutR mid) =
        Bool.rec (innerAux P a (nsep a) pre (cutR pre) post (b :: mid)
            (Nat.lor (cutR mid) (nsep b)))
          true (P a b (nsep a) (nsep b) (Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post))
            pre mid post) := rfl
    have c : Nat.lor (cutR mid) (nsep b) = cutR (b :: mid) := rfl
    rw [e, brec, c, ih]
    simp only [innerS, List.any_cons, HP, baseOf]
    cases P a b (nsep a) (nsep b) (Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post))
      pre mid post <;> simp

theorem outerAux_eq (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) :
    ∀ ws pre : List ℕ, outerAux P ws pre (cutR pre) = (outerS ws pre).any (HP P) := by
  intro ws
  induction ws with
  | nil => intro pre; rfl
  | cons a rest ih =>
    intro pre
    have e : outerAux P (a :: rest) pre (cutR pre) =
        Bool.rec (outerAux P rest (a :: pre) (Nat.lor (cutR pre) (nsep a))) true
          (innerAux P a (nsep a) pre (cutR pre) rest [] 0) := rfl
    have c : Nat.lor (cutR pre) (nsep a) = cutR (a :: pre) := rfl
    have z : (0 : ℕ) = cutR [] := rfl
    rw [e, brec, c, ih, z, innerAux_eq]
    simp only [outerS, List.any_append]
    cases (innerS pre a rest []).any (HP P) <;> simp

theorem HP_pair0 (next : List ℕ → Bool) :
    HP (pair0 next) = fun t => (kidsPair0 t).any next := by
  funext t
  simp only [HP, pair0_eq, kidsPair0]

theorem HP_pairG (next : List ℕ → Bool) (extra : ℕ) :
    HP (pairG next extra) = fun t => (kidsPairG extra t).any next := by
  funext t
  simp only [HP, pairG_eq, kidsPairG]

theorem stepF_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    stepF k1 next ws = (nisGoal ws || (kidsL k1 ws).any next) := by
  have z : (0 : ℕ) = cutR [] := rfl
  unfold stepF kidsL
  rw [brec, brec, z, outerAux_eq, outerAux_eq, HP_pair0, HP_pairG]
  cases nisGoal ws
  · cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;> simp [List.any_flatMap]
  · simp

theorem nopt_zero (ws : List ℕ) : nopt 0 ws = nisGoal ws := rfl

theorem nopt_succ (k : ℕ) (ws : List ℕ) :
    nopt (k + 1) ws = (clsT k ws && (nisGoal ws || (kidsL k ws).any (nopt k))) := by
  have e : nopt (k + 1) ws = Bool.rec false (stepF k (nopt k) ws) (clsT k ws) := rfl
  rw [e, ← stepF_eq]
  cases clsT k ws <;> rfl

end Fast

noncomputable section Bridge

theorem beq_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := h ▸ Nat.beq_refl a

theorem negOne60 : (-1 : BitVec 128).toNat = M60 := by decide +kernel

theorem p60_eq : P60 = 2 ^ 128 := by decide +kernel

theorem m60_eq : M60 = P60 - 1 := by decide +kernel

theorem nsep_toNat (w : W) : nsep w.toNat = (sep w).toNat := by
  simp only [nsep, sep, BitVec.toNat_and, BitVec.toNat_not, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, ← p60_eq, ← m60_eq]
  rfl

theorem ncuts_cons (w : ℕ) (ws : List ℕ) : ncuts (w :: ws) = Nat.lor (nsep w) (ncuts ws) := rfl

theorem cuts_cons (a : W) (l : List W) : cuts (a :: l) = sep a ||| cuts l := rfl

theorem ncuts_map (l : List W) : ncuts (l.map BitVec.toNat) = (cuts l).toNat := by
  induction l with
  | nil => decide +kernel
  | cons a l ih =>
    rw [List.map_cons, ncuts_cons, cuts_cons, BitVec.toNat_or, ih, nsep_toNat]
    rfl

theorem ncuts_append (l1 l2 : List ℕ) : ncuts (l1 ++ l2) = Nat.lor (ncuts l1) (ncuts l2) := by
  induction l1 with
  | nil =>
    have e : ncuts ([] : List ℕ) = 0 := rfl
    rw [List.nil_append, e]
    exact (Nat.zero_or _).symm
  | cons a l ih =>
    rw [List.cons_append, ncuts_cons, ih, ncuts_cons]
    exact (Nat.or_assoc _ _ _).symm

theorem cutR_eq (l : List ℕ) : cutR l = ncuts l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : cutR (a :: l) = Nat.lor (cutR l) (nsep a) := rfl
    rw [e, ih, ncuts_cons]
    exact Nat.or_comm _ _

theorem ncuts_reverse (l : List ℕ) : ncuts l.reverse = ncuts l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e1 : ncuts [a] = nsep a ||| 0 := rfl
    have e2 : ncuts (a :: l) = nsep a ||| ncuts l := rfl
    rw [List.reverse_cons, ncuts_append, ih, e1, e2]
    change (ncuts l ||| (nsep a ||| 0)) = (nsep a ||| ncuts l)
    rw [Nat.or_zero, Nat.or_comm]

theorem baseOf_map (xs ys zs : List W) :
    baseOf (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse (zs.map BitVec.toNat) =
      (cuts (xs ++ (ys ++ zs))).toNat := by
  rw [← ncuts_map, List.map_append, List.map_append, ncuts_append, ncuts_append]
  unfold baseOf
  rw [cutR_eq, cutR_eq, ncuts_reverse, ncuts_reverse]
  exact Nat.or_assoc _ _ _

theorem opsN_map (a b : W) : opsN a.toNat b.toNat = (ops a b).map BitVec.toNat := by
  simp only [opsN, ops, List.map_cons, List.map_nil, BitVec.toNat_and, BitVec.toNat_or]
  rfl

theorem len_eq (l : List ℕ) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : len (a :: l) = Nat.succ (len l) := rfl
    rw [e, ih]
    rfl

def insW (w : W) : List W → List W
  | [] => [w]
  | x :: xs => if Nat.ble w.toNat x.toNat = true then w :: x :: xs else x :: insW w xs

theorem insW_map (w : W) (l : List W) :
    (insW w l).map BitVec.toNat = ins w.toNat (l.map BitVec.toNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [insW, ins, List.map_cons]
    split_ifs
    · rfl
    · rw [List.map_cons, ih]

theorem insW_perm (w : W) (l : List W) : (insW w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [insW]
    split_ifs
    · exact .refl _
    · exact (ih.cons x).trans (.swap _ _ _)

theorem mem_innerS (pre : List ℕ) (a b : ℕ) (zs : List ℕ) : ∀ ys mid : List ℕ,
    (pre, a, ys.reverse ++ mid, b, zs) ∈ innerS pre a (ys ++ b :: zs) mid := by
  intro ys
  induction ys with
  | nil => intro mid; simp [innerS]
  | cons y ys ih =>
    intro mid
    simp only [List.cons_append, innerS, List.reverse_cons, List.append_assoc]
    exact List.mem_cons_of_mem _ (ih (y :: mid))

theorem mem_outerS (a b : ℕ) (ys zs : List ℕ) : ∀ xs pre : List ℕ,
    (xs.reverse ++ pre, a, ys.reverse, b, zs) ∈ outerS (xs ++ a :: (ys ++ b :: zs)) pre := by
  intro xs
  induction xs with
  | nil =>
    intro pre
    simp only [List.nil_append, List.reverse_nil, outerS]
    exact List.mem_append_left _ (by simpa using mem_innerS pre a b zs ys [])
  | cons x xs ih =>
    intro pre
    simp only [List.cons_append, outerS, List.reverse_cons, List.append_assoc]
    exact List.mem_append_right _ (ih (x :: pre))

theorem split_two {α : Type} {a b : α} {l : List α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    (∃ xs ys zs, l = xs ++ a :: (ys ++ b :: zs)) ∨ (∃ xs ys zs, l = xs ++ b :: (ys ++ a :: zs)) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  rcases List.mem_append.mp hb with h | h
  · obtain ⟨s1, s2, rfl⟩ := List.append_of_mem h
    exact .inr ⟨s1, s2, t, by simp⟩
  · rcases List.mem_cons.mp h with h | h
    · exact absurd h.symm hne
    · obtain ⟨t1, t2, rfl⟩ := List.append_of_mem h
      exact .inl ⟨s, t1, t2, rfl⟩

theorem nisGoal_goal {g : W} (hg : g = target) : nisGoal [g.toNat] = true := by
  subst hg
  decide +kernel

theorem mem_kids0 {base w : ℕ} {r : List ℕ} (h : Nat.beq (Nat.lor (nsep w) base) M60 = true) :
    ins w r ∈ kids0 base r w := by
  unfold kids0
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG1 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (nsep w) base) M60 = true) :
    ins w r ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_left _ ?_
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG2 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = true) :
    ins w (ins a r) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_left _ ?_)
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG3 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = true) :
    ins w (ins b r) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG4 {extra a b sa sb base w : ℕ} {r : List ℕ} (h : Nat.ble 2 extra = true) :
    ins w (ins a (ins b r)) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ?_))
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsL {k : ℕ} {wsN : List ℕ} {t : Split} {w : ℕ} {c : List ℕ}
    (ht : t ∈ outerS wsN []) (hw : w ∈ opsN t.2.1 t.2.2.2.1)
    (h0 : Nat.beq (len wsN) (Nat.succ (Nat.succ k)) = true →
      c ∈ kids0 (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2) w)
    (hG : ¬ Nat.beq (len wsN) (Nat.succ (Nat.succ k)) = true →
      c ∈ kidsG (Nat.sub (Nat.succ (Nat.succ k)) (len wsN)) t.2.1 t.2.2.2.1 (nsep t.2.1)
        (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2) w) :
    c ∈ kidsL k wsN := by
  unfold kidsL
  split_ifs with hd
  · exact List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨w, hw, h0 hd⟩⟩
  · exact List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨w, hw, hG hd⟩⟩

theorem guard1 {z : W} {r : List W} (h : cuts (z :: r) = -1) :
    Nat.beq (Nat.lor (nsep z.toNat) (cuts r).toNat) M60 = true := by
  rw [cuts_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, ← nsep_toNat, negOne60] at e
  exact beq_of_eq e

theorem guard2 {z a : W} {r : List W} (h : cuts (z :: a :: r) = -1) :
    Nat.beq (Nat.lor (Nat.lor (nsep z.toNat) (cuts r).toNat) (nsep a.toNat)) M60 = true := by
  rw [cuts_cons, cuts_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, BitVec.toNat_or, ← nsep_toNat, ← nsep_toNat, negOne60] at e
  refine beq_of_eq (Eq.trans ?_ e)
  change (nsep z.toNat ||| (cuts r).toNat ||| nsep a.toNat) =
    (nsep z.toNat ||| (nsep a.toNat ||| (cuts r).toNat))
  rw [Nat.or_assoc, Nat.or_comm (cuts r).toNat]

theorem child_of_split {g : W} (hg : g = target) {k : ℕ} {ws xs ys zs : List W}
    {a b z : W} {needed : Finset W} (hn : ws.Nodup)
    (hsplit : ws = xs ++ a :: (ys ++ b :: zs)) (hz : z ∈ basicOps a b) (hout : z ∉ ws.toFinset)
    (hs : ws.toFinset = insert a (insert b needed))
    (tail : live basicOps g k (insert z needed)) :
    ∃ cW : List W, cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset ∧
      (∀ w ∈ cW, w = z ∨ w ∈ ws) ∧
      cW.map BitVec.toNat ∈ kidsL k (ws.map BitVec.toNat) := by
  have p1 : (xs ++ a :: (ys ++ b :: zs)).Perm (a :: (xs ++ (ys ++ b :: zs))) := List.perm_middle
  have p2 : (xs ++ (ys ++ b :: zs)).Perm (b :: (xs ++ (ys ++ zs))) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_middle
  have perm : ws.Perm (a :: b :: (xs ++ (ys ++ zs))) := hsplit ▸ p1.trans (p2.cons a)
  obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hs
  have hznew : z ∉ kept := by
    intro hu
    apply hout
    rw [hs]
    exact Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
  have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
  have hl2 : live basicOps g k (z :: kept).toFinset := by
    simpa [hfin] using tail
  have hc := live_card hl2
  rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
  have hcut := cuts_full hg hl2
  have hlen2 := perm.length_eq
  simp only [List.length_cons] at hlen2
  have hmap : ws.map BitVec.toNat = xs.map BitVec.toNat ++
      a.toNat :: (ys.map BitVec.toNat ++ b.toNat :: zs.map BitVec.toNat) := by
    rw [hsplit]
    simp
  have ht := mem_outerS a.toNat b.toNat (ys.map BitVec.toNat) (zs.map BitVec.toNat)
    (xs.map BitVec.toNat) []
  rw [List.append_nil, ← hmap] at ht
  have hzN : z.toNat ∈ opsN a.toNat b.toNat := by
    rw [opsN_map]
    exact List.mem_map_of_mem (List.mem_toFinset.mp hz)
  have hr : rOf (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse
      (zs.map BitVec.toNat) = (xs ++ (ys ++ zs)).map BitVec.toNat := by
    simp [rOf]
  have hbase := baseOf_map xs ys zs
  have hlenN : len (ws.map BitVec.toNat) = ws.length := by
    rw [len_eq, List.length_map]
  have live_of (cW : List W) (hp : cW.Perm (z :: kept)) :
      cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset ∧
        (∀ w ∈ cW, w = z ∨ w ∈ ws) := by
    refine ⟨hp.nodup_iff.mpr hnd, ?_, ?_, ?_⟩
    · rw [hp.length_eq, List.length_cons]
      exact hc
    · have e : cW.toFinset = (z :: kept).toFinset := List.toFinset_eq_of_perm _ _ hp
      rw [e]
      exact hl2
    · intro w hw
      rcases List.mem_cons.mp (hp.mem_iff.mp hw) with h | h
      · exact .inl h
      · right
        apply List.mem_toFinset.mp
        rw [hs]
        exact Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr h)))
  simp only [keepChoices, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · refine ⟨insW z (xs ++ (ys ++ zs)), (live_of _ (insW_perm _ _)).1, (live_of _ (insW_perm _ _)).2.1,
      (live_of _ (insW_perm _ _)).2.2.1, (live_of _ (insW_perm _ _)).2.2.2, ?_⟩
    rw [insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro _
      simp only [hr, hbase]
      exact mem_kids0 (guard1 hcut)
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG1 (guard1 hcut)
  · have hp : (insW z (insW a (xs ++ (ys ++ zs)))).Perm (z :: a :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2.1,
      (live_of _ hp).2.2.2, ?_⟩
    rw [insW_map, insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      simp only [List.length_cons] at hc
      omega
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG2 (guard2 hcut)
  · have hp : (insW z (insW b (xs ++ (ys ++ zs)))).Perm (z :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2.1,
      (live_of _ hp).2.2.2, ?_⟩
    rw [insW_map, insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      simp only [List.length_cons] at hc
      omega
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG3 (guard2 hcut)
  · have hp : (insW z (insW a (insW b (xs ++ (ys ++ zs))))).Perm
        (z :: a :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans (((insW_perm _ _).trans ((insW_perm _ _).cons a)).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2.1,
      (live_of _ hp).2.2.2, ?_⟩
    rw [insW_map, insW_map, insW_map]
    simp only [List.length_cons] at hc
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      omega
    · intro _
      simp only [hr]
      refine mem_kidsG4 ?_
      rw [hlenN]
      apply Nat.ble_eq_true_of_le
      change 2 ≤ k + 2 - ws.length
      omega

theorem child_exists {g : W} (hg : g = target) {k : ℕ} {ws : List W}
    (hn : ws.Nodup) (hl : live basicOps g (k + 1) ws.toFinset) :
    ws = [g] ∨ ∃ cW : List W, cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset ∧
      (∀ w ∈ cW, w ∈ ws ∨ ∃ a ∈ ws, ∃ b ∈ ws, w ∈ basicOps a b) ∧
      cW.map BitVec.toNat ∈ kidsL k (ws.map BitVec.toNat) := by
  rcases first_live hl with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · exact .inl (singleton_list hn done)
  · right
    have ha' := List.mem_toFinset.mp ha
    have hb' := List.mem_toFinset.mp hb
    have key : ∀ cW : List W, (∀ w ∈ cW, w = z ∨ w ∈ ws) →
        ∀ w ∈ cW, w ∈ ws ∨ ∃ a ∈ ws, ∃ b ∈ ws, w ∈ basicOps a b := by
      intro cW h4 w hw
      rcases h4 w hw with h | h
      · right
        refine ⟨a, ha', b, hb', ?_⟩
        rw [h]
        exact hz
      · exact .inl h
    rcases split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab with
      ⟨xs, ys, zs, e⟩ | ⟨xs, ys, zs, e⟩
    · obtain ⟨cW, h1, h2, h3, h4, h5⟩ := child_of_split hg hn e hz hout hs tail
      exact ⟨cW, h1, h2, h3, key cW h4, h5⟩
    · obtain ⟨cW, h1, h2, h3, h4, h5⟩ := child_of_split hg hn e (ops_swap a b ▸ hz) hout
        (by rw [hs, Finset.insert_comm]) tail
      exact ⟨cW, h1, h2, h3, key cW h4, h5⟩

section ClassInv

def Dn (i : ℕ) (w : W) : Prop := w.getLsbD i = true ∧ w.getLsbD (128 + i) = false

def Grid (nq npq : ℕ) (w : W) : Prop :=
  ∀ i j, i < npq → j < npq →
    w.getLsbD (mixP nq i j) = w.getLsbD i ∧ w.getLsbD (128 + mixP nq i j) = w.getLsbD (128 + j)

theorem grid_ops {nq npq : ℕ} {a b z : W} (ha : Grid nq npq a) (hb : Grid nq npq b)
    (hz : z ∈ basicOps a b) : Grid nq npq z := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  intro i j hi hj
  obtain ⟨a1, a2⟩ := ha i j hi hj
  obtain ⟨b1, b2⟩ := hb i j hi hj
  rcases hz with rfl | rfl
  · simp only [BitVec.getLsbD_and, a1, a2, b1, b2, and_self]
  · simp only [BitVec.getLsbD_or, a1, a2, b1, b2, and_self]

theorem grid_dn {nq npq : ℕ} {w : W} (hG : Grid nq npq w) {i j : ℕ} (hi : i < npq) (hj : j < npq)
    (h1 : Dn i w) (h2 : Dn j w) : Dn (mixP nq i j) w := by
  obtain ⟨g1, g2⟩ := hG i j hi hj
  exact ⟨g1.trans h1.1, g2.trans h2.2⟩

structure KS (nq npq : ℕ) (s : Finset W) (j : ℕ) (own : ℕ → W) (env : W → ℕ → Prop) (c : W → ℕ)
    (Pi : ℕ → ℕ → Prop) : Prop where
  ow : ∀ i, i < npq → own i ∈ s ∧ env (own i) i
  eR : ∀ x ∈ s, ∀ i i', env x i → env x i' → env x (mixP nq i i')
  eP : ∀ x ∈ s, ∀ i, env x i → i < npq ∧ Dn i x
  s1 : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → c x = c y → ∀ i, env x i → env y i → False
  s2 : ∀ x ∈ s, 1 ≤ c x → ∀ i, env x i → Pi (c x) i
  pR : ∀ n i i', Pi n i → Pi n i' → Pi n (mixP nq i i')
  s3 : ∀ n i, 1 ≤ n → Pi n i → ∃ y ∈ s, 1 ≤ c y ∧ c y ≤ n ∧ Dn i y
  lab : ∀ x ∈ s, c x ≤ j

theorem ks_done {nq np : ℕ} (hq : 0 < nq) {g : W} (hG : Grid nq (np * nq) g)
    (hd : ∀ i, i < np * nq → Dn i g) :
    KS nq (np * nq) {g} 0 (fun _ => g) (fun _ i => i < np * nq ∧ Dn i g) (fun _ => 0)
      (fun _ _ => False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact ⟨Finset.mem_singleton_self g, hi, hd i hi⟩
  · intro x _ i i' h1 h2
    exact ⟨mixP_lt i' hq h1.1, grid_dn hG h1.1 h2.1 h1.2 h2.2⟩
  · intro x hx i h
    rw [Finset.mem_singleton.mp hx]
    exact h
  · intro x hx y hy hxy
    exact absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hxy
  · intro x _ h
    simp at h
  · intro n i i' h
    exact h.elim
  · intro n i _ h
    exact h.elim
  · intro x _
    exact Nat.le_refl 0

def shiftL (c : W → ℕ) (x y : W) : ℕ := if y = x then 1 else if c y = 0 then 0 else c y + 1

theorem shiftL_self (c : W → ℕ) (x : W) : shiftL c x x = 1 := by
  unfold shiftL
  simp only [↓reduceIte]

theorem shiftL_ne (c : W → ℕ) (x y : W) (h : y ≠ x) :
    (c y = 0 ∧ shiftL c x y = 0) ∨ (1 ≤ c y ∧ shiftL c x y = c y + 1) := by
  unfold shiftL
  simp only [h, ↓reduceIte]
  by_cases h0 : c y = 0
  · simp only [h0, ↓reduceIte]
    exact Or.inl ⟨trivial, trivial⟩
  · simp only [h0, ↓reduceIte]
    exact Or.inr ⟨by omega, trivial⟩

theorem KS.promote {nq np : ℕ} (hq : 0 < nq) {s : Finset W} {j : ℕ} {own : ℕ → W}
    {env : W → ℕ → Prop} {c : W → ℕ} {Pi : ℕ → ℕ → Prop} (h : KS nq (np * nq) s j own env c Pi)
    (x : W) (hxs : x ∈ s) (hG : Grid nq (np * nq) x) :
    KS nq (np * nq) s (j + 1) own
      (fun y i => (y = x ∧ i < np * nq ∧ Dn i x) ∨ (y ≠ x ∧ env y i)) (shiftL c x)
      (fun n i => (n = 1 ∧ i < np * nq ∧ Dn i x) ∨ (2 ≤ n ∧ Pi (n - 1) i)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨h1, h2⟩ := h.ow i hi
    refine ⟨h1, ?_⟩
    by_cases hx : own i = x
    · exact Or.inl ⟨hx, hi, hx ▸ (h.eP _ h1 i h2).2⟩
    · exact Or.inr ⟨hx, h2⟩
  · intro y hy i i' h1 h2
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩ <;> rcases h2 with ⟨hx', h2⟩ | ⟨hx', h2⟩
    · exact Or.inl ⟨hx, mixP_lt i' hq h1.1, grid_dn hG h1.1 h2.1 h1.2 h2.2⟩
    · exact absurd hx hx'
    · exact absurd hx' hx
    · exact Or.inr ⟨hx, h.eR y hy i i' h1 h2⟩
  · intro y hy i h1
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩
    · rw [hx]
      exact h1
    · exact h.eP y hy i h1
  · intro y hy z hz hyz hc i h1 h2
    by_cases hyx : y = x
    · have hzx : z ≠ x := fun hh => hyz (hyx.trans hh.symm)
      rw [hyx, shiftL_self] at hc
      rcases shiftL_ne c x z hzx with ⟨_, h3⟩ | ⟨_, h3⟩ <;> omega
    · by_cases hzx : z = x
      · rw [hzx, shiftL_self] at hc
        rcases shiftL_ne c x y hyx with ⟨_, h3⟩ | ⟨_, h3⟩ <;> omega
      · have hcc : c y = c z := by
          rcases shiftL_ne c x y hyx with ⟨_, h3⟩ | ⟨_, h3⟩ <;>
            rcases shiftL_ne c x z hzx with ⟨_, h4⟩ | ⟨_, h4⟩ <;> omega
        rcases h1 with ⟨hx, _⟩ | ⟨_, h1⟩
        · exact hyx hx
        · rcases h2 with ⟨hx, _⟩ | ⟨_, h2⟩
          · exact hzx hx
          · exact h.s1 y hy z hz hyz hcc i h1 h2
  · intro y hy hc i h1
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩
    · rw [hx, shiftL_self]
      exact Or.inl ⟨rfl, h1⟩
    · rcases shiftL_ne c x y hx with ⟨_, h3⟩ | ⟨h4, h3⟩
      · omega
      · rw [h3]
        refine Or.inr ⟨by omega, ?_⟩
        rw [Nat.add_sub_cancel]
        exact h.s2 y hy h4 i h1
  · intro n i i' h1 h2
    rcases h1 with ⟨hn, h1⟩ | ⟨hn, h1⟩ <;> rcases h2 with ⟨hn', h2⟩ | ⟨hn', h2⟩
    · exact Or.inl ⟨hn, mixP_lt i' hq h1.1, grid_dn hG h1.1 h2.1 h1.2 h2.2⟩
    · omega
    · omega
    · exact Or.inr ⟨hn, h.pR _ i i' h1 h2⟩
  · intro n i hn h1
    rcases h1 with ⟨hn1, h1⟩ | ⟨hn2, h1⟩
    · exact ⟨x, hxs, by rw [shiftL_self], by rw [shiftL_self]; omega, h1.2⟩
    · obtain ⟨y, hy, h3, h4, h5⟩ := h.s3 (n - 1) i (by omega) h1
      by_cases hyx : y = x
      · exact ⟨y, hy, by rw [hyx, shiftL_self], by rw [hyx, shiftL_self]; omega, h5⟩
      · rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩
        · omega
        · exact ⟨y, hy, by omega, by omega, h5⟩
  · intro y hy
    have := h.lab y hy
    by_cases hyx : y = x
    · rw [hyx, shiftL_self]
      omega
    · rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩ <;> omega

def Prom (npq : ℕ) (env : W → ℕ → Prop) (c : W → ℕ) (w x : W) : Prop :=
  (∀ i, i < npq → Dn i x → env x i) ∧ 1 ≤ c x ∧ (1 ≤ c w → c x ≤ c w)

theorem prom_self (npq : ℕ) (env : W → ℕ → Prop) (c : W → ℕ) (w x : W) :
    Prom npq (fun y i => (y = x ∧ i < npq ∧ Dn i x) ∨ (y ≠ x ∧ env y i)) (shiftL c x) w x := by
  refine ⟨fun i hi h => Or.inl ⟨rfl, hi, h⟩, by rw [shiftL_self], fun h => by
    rw [shiftL_self]
    exact h⟩

theorem prom_other (npq : ℕ) (env : W → ℕ → Prop) (c : W → ℕ) (w x y : W) (hyx : y ≠ x)
    (hwx : w ≠ x) (h : Prom npq env c w y) :
    Prom npq (fun y i => (y = x ∧ i < npq ∧ Dn i x) ∨ (y ≠ x ∧ env y i)) (shiftL c x) w y := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i hi hp => Or.inr ⟨hyx, h1 i hi hp⟩, ?_, ?_⟩
  · rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩ <;> omega
  · intro hw
    rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩ <;>
      rcases shiftL_ne c x w hwx with ⟨_, h7⟩ | ⟨_, h7⟩ <;> omega

theorem ks_prom {nq np : ℕ} (hq : 0 < nq) {s' : Finset W} {j : ℕ} {own : ℕ → W}
    {env : W → ℕ → Prop} {c : W → ℕ} {Pi : ℕ → ℕ → Prop} (hK : KS nq (np * nq) s' j own env c Pi)
    (u v w : W) (hvw : v ≠ w) (huv : u ≠ v) (hGu : Grid nq (np * nq) u)
    (hGv : Grid nq (np * nq) v) :
    ∃ (j2 : ℕ) (env2 : W → ℕ → Prop) (c2 : W → ℕ) (Pi2 : ℕ → ℕ → Prop),
      KS nq (np * nq) s' j2 own env2 c2 Pi2 ∧
      j2 = j + ((if u ∈ s' then 1 else 0) + (if v ∈ s' then 1 else 0)) ∧
      (u ∈ s' → Prom (np * nq) env2 c2 w u) ∧ (v ∈ s' → Prom (np * nq) env2 c2 w v) := by
  by_cases hu : u ∈ s' <;> by_cases hv : v ∈ s'
  · exact ⟨_, _, _, _, (hK.promote hq u hu hGu).promote hq v hv hGv,
      by simp only [hu, hv, ↓reduceIte],
      fun _ => prom_other _ _ _ w v u huv (Ne.symm hvw) (prom_self _ env c w u),
      fun _ => prom_self _ _ _ w v⟩
  · exact ⟨_, _, _, _, hK.promote hq u hu hGu, by simp only [hu, hv, ↓reduceIte],
      fun _ => prom_self _ env c w u, fun h => absurd h hv⟩
  · exact ⟨_, _, _, _, hK.promote hq v hv hGv, by simp only [hu, hv, ↓reduceIte, Nat.zero_add],
      fun h => absurd h hu, fun _ => prom_self _ env c w v⟩
  · exact ⟨j, env, c, Pi, hK, by simp only [hu, hv, ↓reduceIte, Nat.add_zero],
      fun h => absurd h hu, fun h => absurd h hv⟩

theorem KS.step {nq npq : ℕ} {D D' : Finset W} {j : ℕ} {own : ℕ → W} {env : W → ℕ → Prop}
    {c : W → ℕ} {Pi : ℕ → ℕ → Prop} (h : KS nq npq D' j own env c Pi) (u v w : W)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (hwD : w ∉ D) (hw : w ∈ D')
    (hD' : ∀ x ∈ D', x ≠ w → x ∈ D) (cc : ℕ → Bool)
    (hcu : ∀ i, Dn i w → cc i = true → Dn i u)
    (hcv : ∀ i, Dn i w → cc i = false → Dn i v)
    (hcr : ∀ (b : Bool) (i i' : ℕ), i < npq → i' < npq → cc i = b → cc i' = b →
      cc (mixP nq i i') = b)
    (hku : u ∈ D' → Prom npq env c w u) (hkv : v ∈ D' → Prom npq env c w v) :
    ∃ (own2 : ℕ → W) (env2 : W → ℕ → Prop) (c2 : W → ℕ), KS nq npq D j own2 env2 c2 Pi := by
  have hc2a : ∀ x, x ∈ D' → (if x ∈ D' then c x else c w) = c x := fun x hx => by
    simp only [hx, ↓reduceIte]
  have hc2b : ∀ x, x ∉ D' → (if x ∈ D' then c x else c w) = c w := fun x hx => by
    simp only [hx, ↓reduceIte]
  refine ⟨fun i => if own i = w then cond (cc i) u v else own i,
    fun x i => (x ∈ D' ∧ env x i) ∨
      (x ∉ D' ∧ env w i ∧ ((x = u ∧ cc i = true) ∨ (x = v ∧ cc i = false))),
    fun x => if x ∈ D' then c x else c w, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨h1, h2⟩ := h.ow i hi
    show (if own i = w then cond (cc i) u v else own i) ∈ D ∧
      (((if own i = w then cond (cc i) u v else own i) ∈ D' ∧
        env (if own i = w then cond (cc i) u v else own i) i) ∨
      ((if own i = w then cond (cc i) u v else own i) ∉ D' ∧ env w i ∧
        (((if own i = w then cond (cc i) u v else own i) = u ∧ cc i = true) ∨
         ((if own i = w then cond (cc i) u v else own i) = v ∧ cc i = false))))
    by_cases hfw : own i = w
    · simp only [hfw, ↓reduceIte]
      rw [hfw] at h2
      have hpw := (h.eP w hw i h2).2
      cases hcc : cc i
      · refine ⟨hv, ?_⟩
        by_cases hvD : v ∈ D'
        · exact Or.inl ⟨hvD, (hkv hvD).1 i hi (hcv i hpw hcc)⟩
        · exact Or.inr ⟨hvD, h2, Or.inr ⟨rfl, rfl⟩⟩
      · refine ⟨hu, ?_⟩
        by_cases huD : u ∈ D'
        · exact Or.inl ⟨huD, (hku huD).1 i hi (hcu i hpw hcc)⟩
        · exact Or.inr ⟨huD, h2, Or.inl ⟨rfl, rfl⟩⟩
    · simp only [hfw, ↓reduceIte]
      exact ⟨hD' _ h1 hfw, Or.inl ⟨h1, h2⟩⟩
  · intro x _ i i' h1 h2
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1, h1c⟩ <;> rcases h2 with ⟨hx', h2⟩ | ⟨hx', h2, h2c⟩
    · exact Or.inl ⟨hx, h.eR x hx i i' h1 h2⟩
    · exact absurd hx hx'
    · exact absurd hx' hx
    · have b1 := (h.eP w hw i h1).1
      have b2 := (h.eP w hw i' h2).1
      refine Or.inr ⟨hx, h.eR w hw i i' h1 h2, ?_⟩
      rcases h1c with ⟨hxu, hc1⟩ | ⟨hxv, hc1⟩ <;> rcases h2c with ⟨hxu', hc2⟩ | ⟨hxv', hc2⟩
      · exact Or.inl ⟨hxu, hcr true i i' b1 b2 hc1 hc2⟩
      · exact absurd (hxu.symm.trans hxv') huv
      · exact absurd (hxu'.symm.trans hxv) huv
      · exact Or.inr ⟨hxv, hcr false i i' b1 b2 hc1 hc2⟩
  · intro x _ i h1
    rcases h1 with ⟨hx, h1⟩ | ⟨_, h1, h1c⟩
    · exact h.eP x hx i h1
    · have hpw := h.eP w hw i h1
      rcases h1c with ⟨hxu, hc1⟩ | ⟨hxv, hc1⟩
      · rw [hxu]
        exact ⟨hpw.1, hcu i hpw.2 hc1⟩
      · rw [hxv]
        exact ⟨hpw.1, hcv i hpw.2 hc1⟩
  · intro x hx y hy hxy hc i h1 h2
    have hxw : x ≠ w := fun hh => hwD (hh ▸ hx)
    have hyw : y ≠ w := fun hh => hwD (hh ▸ hy)
    have hc' : (if x ∈ D' then c x else c w) = (if y ∈ D' then c y else c w) := hc
    rcases h1 with ⟨hx', h1⟩ | ⟨hx', h1, h1c⟩ <;> rcases h2 with ⟨hy', h2⟩ | ⟨hy', h2, h2c⟩
    · rw [hc2a x hx', hc2a y hy'] at hc'
      exact h.s1 x hx' y hy' hxy hc' i h1 h2
    · rw [hc2a x hx', hc2b y hy'] at hc'
      exact h.s1 x hx' w hw hxw hc' i h1 h2
    · rw [hc2b x hx', hc2a y hy'] at hc'
      exact h.s1 w hw y hy' (Ne.symm hyw) hc' i h1 h2
    · rcases h1c with ⟨hxu, hc1⟩ | ⟨hxv, hc1⟩ <;> rcases h2c with ⟨hyu, hc2⟩ | ⟨hyv, hc2⟩
      · exact hxy (hxu.trans hyu.symm)
      · rw [hc1] at hc2
        exact Bool.noConfusion hc2
      · rw [hc1] at hc2
        exact Bool.noConfusion hc2
      · exact hxy (hxv.trans hyv.symm)
  · intro x _ hc i h1
    have hc' : 1 ≤ (if x ∈ D' then c x else c w) := hc
    show Pi (if x ∈ D' then c x else c w) i
    rcases h1 with ⟨hx', h1⟩ | ⟨hx', h1, _⟩
    · rw [hc2a x hx'] at hc' ⊢
      exact h.s2 x hx' hc' i h1
    · rw [hc2b x hx'] at hc' ⊢
      exact h.s2 w hw hc' i h1
  · exact h.pR
  · intro n i hn h1
    obtain ⟨y, hy, h3, h4, h5⟩ := h.s3 n i hn h1
    show ∃ y ∈ D, 1 ≤ (if y ∈ D' then c y else c w) ∧ (if y ∈ D' then c y else c w) ≤ n ∧ Dn i y
    by_cases hyw : y = w
    · rw [hyw] at h3 h4 h5
      cases hcc : cc i
      · refine ⟨v, hv, ?_, ?_, hcv i h5 hcc⟩
        · by_cases hvD : v ∈ D'
          · rw [hc2a v hvD]
            exact (hkv hvD).2.1
          · rw [hc2b v hvD]
            exact h3
        · by_cases hvD : v ∈ D'
          · rw [hc2a v hvD]
            exact le_trans ((hkv hvD).2.2 h3) h4
          · rw [hc2b v hvD]
            exact h4
      · refine ⟨u, hu, ?_, ?_, hcu i h5 hcc⟩
        · by_cases huD : u ∈ D'
          · rw [hc2a u huD]
            exact (hku huD).2.1
          · rw [hc2b u huD]
            exact h3
        · by_cases huD : u ∈ D'
          · rw [hc2a u huD]
            exact le_trans ((hku huD).2.2 h3) h4
          · rw [hc2b u huD]
            exact h4
    · exact ⟨y, hD' y hy hyw, by rw [hc2a y hy]; exact h3, by rw [hc2a y hy]; exact h4, h5⟩
  · intro x _
    show (if x ∈ D' then c x else c w) ≤ j
    by_cases hx' : x ∈ D'
    · rw [hc2a x hx']
      exact h.lab x hx'
    · rw [hc2b x hx']
      exact h.lab w hw

theorem and_cu (a b : W) (i : ℕ) (h1 : Dn i (a &&& b))
    (h3 : (!(a.getLsbD (128 + i))) = true) : Dn i a := by
  unfold Dn at h1 ⊢
  simp only [BitVec.getLsbD_and, Bool.and_eq_true, Bool.and_eq_false_iff] at h1
  refine ⟨h1.1.1, ?_⟩
  simpa using h3

theorem and_cv (a b : W) (i : ℕ) (h1 : Dn i (a &&& b))
    (h3 : (!(a.getLsbD (128 + i))) = false) : Dn i b := by
  unfold Dn at h1 ⊢
  simp only [BitVec.getLsbD_and, Bool.and_eq_true, Bool.and_eq_false_iff] at h1
  refine ⟨h1.1.2, ?_⟩
  rcases h1.2 with h | h
  · rw [h] at h3
    exact absurd h3 (by decide)
  · exact h

theorem or_cu (a b : W) (i : ℕ) (h1 : Dn i (a ||| b)) (h3 : a.getLsbD i = true) : Dn i a := by
  unfold Dn at h1 ⊢
  simp only [BitVec.getLsbD_or, Bool.or_eq_true, Bool.or_eq_false_iff] at h1
  exact ⟨h3, h1.2.1⟩

theorem or_cv (a b : W) (i : ℕ) (h1 : Dn i (a ||| b)) (h3 : a.getLsbD i = false) : Dn i b := by
  unfold Dn at h1 ⊢
  simp only [BitVec.getLsbD_or, Bool.or_eq_true, Bool.or_eq_false_iff] at h1
  refine ⟨?_, h1.2.2⟩
  rcases h1.1 with h | h
  · rw [h] at h3
    exact absurd h3 (by decide)
  · exact h

theorem live_ks {nq np : ℕ} (hq : 0 < nq) {g : W} (hd : ∀ i, i < np * nq → Dn i g) :
    ∀ (k : ℕ) (s : Finset W), live basicOps g k s → (∀ w ∈ s, Grid nq (np * nq) w) →
      ∃ (j : ℕ) (own : ℕ → W) (env : W → ℕ → Prop) (c : W → ℕ) (Pi : ℕ → ℕ → Prop),
        KS nq (np * nq) s j own env c Pi ∧ j + s.card ≤ k + 1 := by
  intro k
  induction k with
  | zero =>
    intro s h hG
    change s = {g} at h
    subst h
    exact ⟨0, _, _, _, _, ks_done hq (hG g (Finset.mem_singleton_self g)) hd, by simp⟩
  | succ k ih =>
    intro s h hG
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · obtain ⟨j, own, env, c, Pi, hK, hj⟩ := ih s skip hG
      exact ⟨j, own, env, c, Pi, hK, by omega⟩
    · have hza : z ≠ a := fun e => hout (by simp [e])
      have hzb : z ≠ b := fun e => hout (by simp [e])
      have hGa := hG a (by simp)
      have hGb := hG b (by simp)
      have hG' : ∀ w ∈ insert z rest, Grid nq (np * nq) w := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact grid_ops hGa hGb hz
        · exact hG w (by simp [hw])
      obtain ⟨j, own, env, c, Pi, hK, hj⟩ := ih (insert z rest) tail hG'
      obtain ⟨j2, env2, c2, Pi2, hK2, hj2, hpa, hpb⟩ :=
        ks_prom hq hK a b z (Ne.symm hzb) hab hGa hGb
      have hD' : ∀ x ∈ insert z rest, x ≠ z → x ∈ insert a (insert b rest) := by
        intro x hx hxz
        rcases Finset.mem_insert.mp hx with h | h
        · exact absurd h hxz
        · simp [h]
      have hfin : ∃ (own2 : ℕ → W) (env3 : W → ℕ → Prop) (c3 : W → ℕ),
          KS nq (np * nq) (insert a (insert b rest)) j2 own2 env3 c3 Pi2 := by
        simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl
        · exact hK2.step a b (a &&& b) ha hb hab hout (Finset.mem_insert_self _ _) hD'
            (fun i => !(a.getLsbD (128 + i)))
            (fun i h1 h3 => and_cu a b i h1 h3)
            (fun i h1 h3 => and_cv a b i h1 h3)
            (fun bb i i' hi hi' _ h2 => by
              show (!(a.getLsbD (128 + mixP nq i i'))) = bb
              rw [(hGa i i' hi hi').2]
              exact h2) hpa hpb
        · exact hK2.step a b (a ||| b) ha hb hab hout (Finset.mem_insert_self _ _) hD'
            (fun i => a.getLsbD i)
            (fun i h1 h3 => or_cu a b i h1 h3)
            (fun i h1 h3 => or_cv a b i h1 h3)
            (fun bb i i' hi hi' h1 _ => by
              show a.getLsbD (mixP nq i i') = bb
              rw [(hGa i i' hi hi').1]
              exact h1) hpa hpb
      obtain ⟨own2, env3, c3, hK3⟩ := hfin
      refine ⟨j2, own2, env3, c3, Pi2, hK3, ?_⟩
      have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      rw [Finset.card_insert_of_notMem hzr] at hj
      have ham : a ∈ insert z rest ↔ a ∈ rest := by
        rw [Finset.mem_insert]
        exact ⟨fun h => h.resolve_left (Ne.symm hza), Or.inr⟩
      have hbm : b ∈ insert z rest ↔ b ∈ rest := by
        rw [Finset.mem_insert]
        exact ⟨fun h => h.resolve_left (Ne.symm hzb), Or.inr⟩
      by_cases har : a ∈ rest <;> by_cases hbr : b ∈ rest
      · have e1 : (insert a (insert b rest)).card = rest.card := by
          rw [Finset.insert_eq_of_mem hbr, Finset.insert_eq_of_mem har]
        simp only [ham.mpr har, hbm.mpr hbr, ↓reduceIte] at hj2
        omega
      · have e1 : (insert a (insert b rest)).card = rest.card + 1 := by
          rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem har),
            Finset.card_insert_of_notMem hbr]
        simp only [ham.mpr har, mt hbm.mp hbr, ↓reduceIte] at hj2
        omega
      · have e1 : (insert a (insert b rest)).card = rest.card + 1 := by
          rw [Finset.insert_eq_of_mem hbr, Finset.card_insert_of_notMem har]
        simp only [mt ham.mp har, hbm.mpr hbr, ↓reduceIte] at hj2
        omega
      · have hab' : a ∉ insert b rest := by
          rw [Finset.mem_insert]
          exact fun h => h.elim hab har
        have e1 : (insert a (insert b rest)).card = rest.card + 2 := by
          rw [Finset.card_insert_of_notMem hab', Finset.card_insert_of_notMem hbr]
        simp only [mt ham.mp har, mt hbm.mp hbr, ↓reduceIte] at hj2
        omega

end ClassInv

section ClassSound

def spW (x : W) : ℕ := spN x.toNat

def tW (ws : List W) : ℕ := tw (ws.map spW) 0 0

def pW (ws : List W) (x : W) : ℕ := priv (tW ws) (spW x)

def gW (ws : List W) (x : W) : ℕ × ℕ := (pW ws x, spW x)

theorem sp_tb (w : W) (q : ℕ) : (spW w).testBit q = true ↔ q < NPQ ∧ Dn q w := by
  unfold spW spN
  rw [tb_land, full_tb, nsep_toNat, BitVec.testBit_toNat, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, (sep_spec w ⟨q, Nat.lt_of_lt_of_le h2 npq_le⟩).mp h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(sep_spec w ⟨q, Nat.lt_of_lt_of_le h1 npq_le⟩).mpr h2, h1⟩

theorem pw_pick {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ l : List α, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; exact absurd ha List.not_mem_nil
  | cons x l ih =>
    intro hp a ha b hb hab
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
    · exact absurd (ha.trans hb.symm) hab
    · rw [ha]
      exact h1 b hb
    · rw [hb]
      exact hs _ _ (h1 a ha)
    · exact ih h2 a ha b hb hab

theorem own_priv {ws : List W} {j : ℕ} {own : ℕ → W} {env : W → ℕ → Prop} {c : W → ℕ}
    {Pi : ℕ → ℕ → Prop} (hK : KS CNQ NPQ ws.toFinset j own env c Pi) {x : W} (hx : x ∈ ws)
    {i : ℕ} (h1 : (spW x).testBit i = true) (h2 : (tW ws).testBit i = false) : own i = x := by
  have hi := ((sp_tb x i).mp h1).1
  obtain ⟨ho1, ho2⟩ := hK.ow i hi
  have ho3 : (spW (own i)).testBit i = true := (sp_tb _ i).mpr (hK.eP _ ho1 i ho2)
  by_contra hne
  obtain ⟨-, -, hp⟩ := tw_spec i _ 0 0 h2
  rw [List.pairwise_map] at hp
  exact pw_pick (fun a b h h' => h ⟨h'.2, h'.1⟩) _ hp _ (List.mem_toFinset.mp ho1) _ hx hne
    ⟨ho3, h1⟩

theorem priv_env {ws : List W} {j : ℕ} {own : ℕ → W} {env : W → ℕ → Prop} {c : W → ℕ}
    {Pi : ℕ → ℕ → Prop} (hK : KS CNQ NPQ ws.toFinset j own env c Pi) {x : W} (hx : x ∈ ws)
    {q : ℕ} (h : (pW ws x).testBit q = true) : env x q := by
  unfold pW priv at h
  obtain ⟨i, i', h1, h2, rfl⟩ := hull_tb _ _ h
  have key : ∀ i, (Nat.land (spW x) (Nat.xor (tW ws) FULLP)).testBit i = true → env x i := by
    intro i hi
    rw [tb_land, Bool.and_eq_true, tb_xor] at hi
    obtain ⟨a1, a2⟩ := hi
    have hlt := ((sp_tb x i).mp a1).1
    rw [full_tb, decide_eq_true hlt] at a2
    have ht : (tW ws).testBit i = false := by
      cases hh : (tW ws).testBit i
      · rfl
      · rw [hh] at a2
        exact absurd a2 (by decide)
    have e := own_priv hK hx a1 ht
    have h3 := (hK.ow i hlt).2
    rw [e] at h3
    exact h3
  exact hK.eR x (List.mem_toFinset.mpr hx) i i' (key i h1) (key i' h2)

theorem priv_sp {ws : List W} {j : ℕ} {own : ℕ → W} {env : W → ℕ → Prop} {c : W → ℕ}
    {Pi : ℕ → ℕ → Prop} (hK : KS CNQ NPQ ws.toFinset j own env c Pi) {x : W} (hx : x ∈ ws)
    {q : ℕ} (h : (pW ws x).testBit q = true) : (spW x).testBit q = true :=
  (sp_tb x q).mpr (hK.eP x (List.mem_toFinset.mpr hx) q (priv_env hK hx h))

theorem priv_lt {ws : List W} {j : ℕ} {own : ℕ → W} {env : W → ℕ → Prop} {c : W → ℕ}
    {Pi : ℕ → ℕ → Prop} (hK : KS CNQ NPQ ws.toFinset j own env c Pi) {x : W} (hx : x ∈ ws)
    {q : ℕ} (h : (pW ws x).testBit q = true) : q < NPQ :=
  (hK.eP x (List.mem_toFinset.mpr hx) q (priv_env hK hx h)).1

theorem priv_disj {ws : List W} {j : ℕ} {own : ℕ → W} {env : W → ℕ → Prop} {c : W → ℕ}
    {Pi : ℕ → ℕ → Prop} (hK : KS CNQ NPQ ws.toFinset j own env c Pi) {x y : W} (hx : x ∈ ws)
    (hy : y ∈ ws) (hxy : x ≠ y) (hc : c x = c y) {q : ℕ} (h1 : (pW ws x).testBit q = true)
    (h2 : (pW ws y).testBit q = true) : False :=
  hK.s1 x (List.mem_toFinset.mpr hx) y (List.mem_toFinset.mpr hy) hxy hc q
    (priv_env hK hx h1) (priv_env hK hy h2)

theorem tight_true {ws : List W} {j : ℕ} {own : ℕ → W} {env : W → ℕ → Prop} {c : W → ℕ}
    {Pi : ℕ → ℕ → Prop} (hK : KS CNQ NPQ ws.toFinset j own env c Pi)
    (hc0 : ∀ x ∈ ws, c x = 0) :
    ∀ (l : List W) (acc : ℕ), (∀ x ∈ l, x ∈ ws) → l.Nodup →
      (∀ q, acc.testBit q = true → ∃ y ∈ ws, y ∉ l ∧ (pW ws y).testBit q = true) →
      tightL (tW ws) (l.map spW) acc = true := by
  intro l
  induction l with
  | nil => intro acc _ _ _; rfl
  | cons x l ih =>
    intro acc hsub hnd hacc
    have hx := hsub x List.mem_cons_self
    rw [List.map_cons, tightL_cons]
    have h1 : subM (priv (tW ws) (spW x)) (spW x) = true :=
      subM_true _ _ (fun q hq => priv_sp hK hx hq)
    have h2 : Nat.beq (Nat.land acc (priv (tW ws) (spW x))) 0 = true := by
      apply disj_true
      intro q ha hp
      obtain ⟨y, hy, hyl, hyq⟩ := hacc q ha
      have hne : y ≠ x := fun e => hyl (e ▸ List.mem_cons_self)
      exact priv_disj hK hy hx hne ((hc0 y hy).trans (hc0 x hx).symm) hyq hp
    have h3 : tightL (tW ws) (l.map spW) (Nat.lor acc (priv (tW ws) (spW x))) = true := by
      apply ih _ (fun z hz => hsub z (List.mem_cons_of_mem _ hz)) (List.nodup_cons.mp hnd).2
      intro q hq
      rw [tb_lor, Bool.or_eq_true] at hq
      rcases hq with hq | hq
      · obtain ⟨y, hy, hyl, hyq⟩ := hacc q hq
        exact ⟨y, hy, fun hm => hyl (List.mem_cons_of_mem _ hm), hyq⟩
      · exact ⟨x, hx, (List.nodup_cons.mp hnd).1, hq⟩
    rw [h1, h2, h3]
    rfl

theorem filter_pos {α : Type} (p : α → Bool) (x : α) (l : List α) (h : p x = true) :
    (x :: l).filter p = x :: l.filter p := by
  simp [h]

theorem filter_neg {α : Type} (p : α → Bool) (x : α) (l : List α) (h : p x = false) :
    (x :: l).filter p = l.filter p := by
  simp [h]

theorem itemsOf_map (t2 : ℕ) (f : W → ℕ × ℕ) : ∀ l : List W,
    itemsOf t2 (l.map f) = (l.filter (fun x => !(Nat.beq (Nat.land (f x).1 t2) 0))).map f := by
  intro l
  induction l with
  | nil => rfl
  | cons x l ih =>
    have e : itemsOf t2 ((x :: l).map f) = Bool.rec (f x :: itemsOf t2 (l.map f))
        (itemsOf t2 (l.map f)) (Nat.beq (Nat.land (f x).1 t2) 0) := rfl
    cases h : Nat.beq (Nat.land (f x).1 t2) 0
    · have e2 : itemsOf t2 ((x :: l).map f) = f x :: itemsOf t2 (l.map f) := by rw [e, h]
      rw [e2, ih, filter_pos (fun x => !(Nat.beq (Nat.land (f x).1 t2) 0)) x l (by
        show (!(Nat.beq (Nat.land (f x).1 t2) 0)) = true
        rw [h]
        rfl)]
      rfl
    · have e2 : itemsOf t2 ((x :: l).map f) = itemsOf t2 (l.map f) := by rw [e, h]
      rw [e2, ih, filter_neg (fun x => !(Nat.beq (Nat.land (f x).1 t2) 0)) x l (by
        show (!(Nat.beq (Nat.land (f x).1 t2) 0)) = false
        rw [h]
        rfl)]

theorem cbase_tb (t2 : ℕ) (f : W → ℕ × ℕ) : ∀ (l : List W) (x : W), x ∈ l →
    Nat.beq (Nat.land (f x).1 t2) 0 = true → ∀ q, (f x).2.testBit q = true →
    (cbase t2 (l.map f)).testBit q = true := by
  intro l
  induction l with
  | nil => intro x hx; exact absurd hx List.not_mem_nil
  | cons y l ih =>
    intro x hx hb q hq
    have e : cbase t2 ((y :: l).map f) = Bool.rec (cbase t2 (l.map f))
        (Nat.lor (f y).2 (cbase t2 (l.map f))) (Nat.beq (Nat.land (f y).1 t2) 0) := rfl
    rw [e]
    rcases List.mem_cons.mp hx with hxy | hx
    · rw [← hxy, hb]
      show (Nat.lor (f x).2 (cbase t2 (l.map f))).testBit q = true
      rw [tb_lor, hq]
      rfl
    · have h2 := ih x hx hb q hq
      cases Nat.beq (Nat.land (f y).1 t2) 0
      · exact h2
      · show (Nat.lor (f y).2 (cbase t2 (l.map f))).testBit q = true
        rw [tb_lor, h2]
        exact Bool.or_true _

theorem orA_tb (f : W → ℕ × ℕ) : ∀ (l : List W) (x : W), x ∈ l →
    ∀ q, (f x).2.testBit q = true → (orA (l.map f)).testBit q = true := by
  intro l
  induction l with
  | nil => intro x hx; exact absurd hx List.not_mem_nil
  | cons y l ih =>
    intro x hx q hq
    have e : orA ((y :: l).map f) = Nat.lor (f y).2 (orA (l.map f)) := rfl
    rw [e, tb_lor]
    rcases List.mem_cons.mp hx with hxy | hx
    · rw [← hxy, hq]
      rfl
    · rw [ih x hx q hq]
      exact Bool.or_true _

theorem go_true {ws : List W} {j : ℕ} {own : ℕ → W} {env : W → ℕ → Prop} {c : W → ℕ}
    {Pi : ℕ → ℕ → Prop} (hK : KS CNQ NPQ ws.toFinset j own env c Pi) (K base : ℕ)
    (hjK : j ≤ K) (cf : W → Prop)
    (hbase : ∀ y ∈ ws, ¬ cf y → ∀ q, (spW y).testBit q = true → base.testBit q = true) :
    ∀ (l : List W) (us hs cs : ℕ), l.Nodup → (∀ x ∈ l, x ∈ ws ∧ cf x) →
      (∀ i q, (fld us i).testBit q = true →
        ∃ y ∈ ws, y ∉ l ∧ c y = i ∧ (pW ws y).testBit q = true) →
      (∀ i q, 1 ≤ i → (fld hs i).testBit q = true → Pi i q) →
      (∀ y ∈ ws, cf y → y ∉ l → ∀ q, (spW y).testBit q = true →
        (fld cs (c y)).testBit q = true) →
      go K base (l.map (gW ws)) us hs cs = true := by
  intro l
  induction l with
  | nil => intro us hs cs _ _ _ _ _; rfl
  | cons x l ih =>
    intro us hs cs hnd hsub hU hH hC
    obtain ⟨hxl, hndl⟩ := List.nodup_cons.mp hnd
    obtain ⟨hx, hxc⟩ := hsub x List.mem_cons_self
    have hxs : x ∈ ws.toFinset := List.mem_toFinset.mpr hx
    rw [List.map_cons, go_cons]
    show tryU K (Nat.lor base (orA (l.map (gW ws)))) (pW ws x) (spW x)
      (go K base (l.map (gW ws))) us hs cs (K + 1) 0 = true
    have hpl : ∀ r, (pW ws x).testBit r = true → r < NPQ := fun r hr => priv_lt hK hx hr
    have hsl : ∀ r, (spW x).testBit r = true → r < NPQ := fun r hr => ((sp_tb x r).mp hr).1
    have hun : ∀ r, (Nat.lor (fld us (c x)) (pW ws x)).testBit r = true →
        ∃ y ∈ ws, c y = c x ∧ (pW ws y).testBit r = true := by
      intro r hr
      rw [tb_lor, Bool.or_eq_true] at hr
      rcases hr with hr | hr
      · obtain ⟨y, hy, -, hyc, hyq⟩ := hU _ _ hr
        exact ⟨y, hy, hyc, hyq⟩
      · exact ⟨x, hx, rfl, hr⟩
    have hhl : ∀ r, (hull (Nat.lor (fld us (c x)) (pW ws x))).testBit r = true → r < NPQ := by
      intro r hr
      obtain ⟨i, i', h1, -, rfl⟩ := hull_tb _ _ hr
      obtain ⟨y, hy, -, hyq⟩ := hun i h1
      have h3 := priv_lt hK hy hyq
      rw [npq_eq] at h3 ⊢
      exact mixP_lt i' cnq_pos h3
    have hH2 : ∀ i q, 1 ≤ i →
        (fld (put hs (c x) (hull (Nat.lor (fld us (c x)) (pW ws x)))) i).testBit q = true →
        Pi i q := by
      intro i q hi hq
      by_cases hic : i = c x
      · rw [hic, fld_put_same _ _ _ _ hhl, Bool.or_eq_true] at hq
        rw [hic] at hi ⊢
        rcases hq with hq | hq
        · exact hH _ _ hi hq
        · obtain ⟨i1, i2, h1, h2, rfl⟩ := hull_tb _ _ hq
          obtain ⟨y1, hy1, hc1, hq1⟩ := hun i1 h1
          obtain ⟨y2, hy2, hc2, hq2⟩ := hun i2 h2
          have p1 : Pi (c x) i1 := by
            rw [← hc1]
            exact hK.s2 y1 (List.mem_toFinset.mpr hy1) (by rw [hc1]; exact hi) i1
              (priv_env hK hy1 hq1)
          have p2 : Pi (c x) i2 := by
            rw [← hc2]
            exact hK.s2 y2 (List.mem_toFinset.mpr hy2) (by rw [hc2]; exact hi) i2
              (priv_env hK hy2 hq2)
          exact hK.pR _ i1 i2 p1 p2
      · rw [fld_put_ne _ _ _ _ _ hhl hic] at hq
        exact hH i q hi hq
    have hC2 : ∀ y ∈ ws, cf y → y ∉ l → ∀ q, (spW y).testBit q = true →
        (fld (put cs (c x) (spW x)) (c y)).testBit q = true := by
      intro y hy hcy hyl q hq
      by_cases hyx : y = x
      · rw [hyx, fld_put_same _ _ _ _ hsl]
        rw [hyx] at hq
        rw [hq]
        exact Bool.or_true _
      · exact fld_put_mono _ _ _ _ _ hsl (hC y hy hcy (fun hm => by
          rcases List.mem_cons.mp hm with h | h
          · exact hyx h
          · exact hyl h) q hq)
    have hU2 : ∀ i q, (fld (put us (c x) (pW ws x)) i).testBit q = true →
        ∃ y ∈ ws, y ∉ l ∧ c y = i ∧ (pW ws y).testBit q = true := by
      intro i q hq
      by_cases hic : i = c x
      · rw [hic, fld_put_same _ _ _ _ hpl, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · obtain ⟨y, hy, hyl, hyc, hyq⟩ := hU _ _ hq
          exact ⟨y, hy, fun hm => hyl (List.mem_cons_of_mem _ hm), hyc.trans hic.symm, hyq⟩
        · exact ⟨x, hx, hxl, hic.symm, hq⟩
      · rw [fld_put_ne _ _ _ _ _ hpl hic] at hq
        obtain ⟨y, hy, hyl, hyc, hyq⟩ := hU _ _ hq
        exact ⟨y, hy, fun hm => hyl (List.mem_cons_of_mem _ hm), hyc, hyq⟩
    have hcK : c x ≤ K := Nat.le_trans (hK.lab x hxs) hjK
    refine tryU_true K _ _ _ _ us hs cs (c x) ?_ ?_ ?_ (K + 1) 0 (Nat.zero_le _) (by omega)
    · apply disj_true
      intro q h1 h2
      obtain ⟨y, hy, hyl, hyc, hyq⟩ := hU _ _ h1
      have hne : y ≠ x := fun e => hyl (e ▸ List.mem_cons_self)
      exact priv_disj hK hy hx hne hyc hyq h2
    · apply chkU_true _ _ _ K 1 0
      · intro q i2 h1 h2
        omega
      · intro i1 q h1 h2 hq
        have hlt := fld_lt _ _ _ hq
        obtain ⟨y, hy, hy1, hy2, hyD⟩ := hK.s3 i1 q h1 (hH2 i1 q h1 hq)
        have hyw := List.mem_toFinset.mp hy
        have hsp : (spW y).testBit q = true := (sp_tb y q).mpr ⟨hlt, hyD⟩
        by_cases hcy : cf y
        · by_cases hyl : y ∈ l
          · left
            rw [tb_lor, orA_tb (gW ws) l y hyl q hsp]
            exact Bool.or_true _
          · right
            exact ⟨c y, hy1, hy2, hC2 y hyw hcy hyl q hsp⟩
        · left
          rw [tb_lor, hbase y hyw hcy q hsp]
          rfl
      · exact Nat.le_refl 1
    · exact ih _ _ _ hndl (fun z hz => hsub z (List.mem_cons_of_mem _ hz)) hU2 hH2 hC2

theorem clsK_sound {ws : List W} {j : ℕ} {own : ℕ → W} {env : W → ℕ → Prop} {c : W → ℕ}
    {Pi : ℕ → ℕ → Prop} (hn : ws.Nodup) (hK : KS CNQ NPQ ws.toFinset j own env c Pi) (K : ℕ)
    (hjK : j ≤ K) : clsK K (ws.map BitVec.toNat) = true := by
  have em : (ws.map BitVec.toNat).map spN = ws.map spW := by
    rw [List.map_map]
    rfl
  by_cases hK0 : K = 0
  · subst hK0
    apply clsK_zero
    rw [em]
    exact tight_true hK
      (fun x hx => Nat.le_zero.mp (Nat.le_trans (hK.lab x (List.mem_toFinset.mpr hx)) hjK))
      ws 0 (fun x hx => hx) hn (fun q hq => by
        rw [Nat.zero_testBit] at hq
        exact Bool.noConfusion hq)
  · have eg : (ws.map spW).map (fun a => (priv (tw (ws.map spW) 0 0) a, a)) = ws.map (gW ws) := by
      rw [List.map_map]
      rfl
    apply clsK_pos K _ hK0
    · rw [em, eg]
      apply okA_true
      intro it hit q hq
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hit
      exact priv_sp hK hx hq
    · rw [em, eg, itemsOf_map]
      generalize tw ((ws.map (gW ws)).map Prod.fst) 0 0 = t2
      refine go_true hK K _ hjK (fun x => Nat.beq (Nat.land (gW ws x).1 t2) 0 = false) ?_
        _ 0 0 0 ?_ ?_ ?_ ?_ ?_
      · intro y hy hcf q hq
        have hb : Nat.beq (Nat.land (gW ws y).1 t2) 0 = true := by
          cases h : Nat.beq (Nat.land (gW ws y).1 t2) 0
          · exact absurd h hcf
          · rfl
        exact cbase_tb t2 (gW ws) ws y hy hb q hq
      · exact hn.filter _
      · intro x hx
        obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
        refine ⟨h1, ?_⟩
        cases h : Nat.beq (Nat.land (gW ws x).1 t2) 0
        · rfl
        · rw [h] at h2
          exact absurd h2 (by decide)
      · intro i q hq
        rw [fld_zero] at hq
        exact Bool.noConfusion hq
      · intro i q _ hq
        rw [fld_zero] at hq
        exact Bool.noConfusion hq
      · intro y hy hcf hyl
        exact absurd (List.mem_filter.mpr ⟨hy, by
          show (!(Nat.beq (Nat.land (gW ws y).1 t2) 0)) = true
          rw [hcf]
          rfl⟩) hyl

def GridL (w : W) : Prop :=
  (∀ i, i < NPQ → w.getLsbD i = w.getLsbD (i / CNQ * CNQ)) ∧
  (∀ i, i < NPQ → w.getLsbD (128 + i) = w.getLsbD (128 + i % CNQ))

theorem grid_of_lin {w : W} (h : GridL w) : Grid CNQ NPQ w := by
  intro i j hi hj
  have hq := cnq_pos
  have hm : mixP CNQ i j < NPQ := by
    rw [npq_eq] at hi ⊢
    exact mixP_lt j hq hi
  have e1 : mixP CNQ i j / CNQ = i / CNQ := by
    unfold mixP
    rw [Nat.mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt (Nat.mod_lt _ hq), Nat.add_zero]
  have e2 : mixP CNQ i j % CNQ = j % CNQ := by
    unfold mixP
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_mod]
  constructor
  · rw [h.1 _ hm, e1, ← h.1 i hi]
  · rw [h.2 _ hm, e2, ← h.2 j hj]

def gridB (w : W) : Bool :=
  decide (∀ i, i < NPQ → w.getLsbD i = w.getLsbD (i / CNQ * CNQ)) &&
  decide (∀ i, i < NPQ → w.getLsbD (128 + i) = w.getLsbD (128 + i % CNQ))

theorem grid_of_b {w : W} (h : gridB w = true) : Grid CNQ NPQ w := by
  unfold gridB at h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  exact grid_of_lin h

theorem grid_all (l : List W) (h : l.all gridB = true) : ∀ w ∈ l, Grid CNQ NPQ w :=
  fun w hw => grid_of_b (List.all_eq_true.mp h w hw)

theorem clsT_true {g : W} (hg : g = target) (k : ℕ) (ws : List W) (hn : ws.Nodup)
    (hG : ∀ w ∈ ws, Grid CNQ NPQ w) (hl : live basicOps g (k + 1) ws.toFinset) :
    clsT k (ws.map BitVec.toNat) = true := by
  have h0 : ∀ i : Fin 128, differs i g := by
    subst hg
    unfold differs
    decide +kernel
  have hd : ∀ i, i < CNP * CNQ → Dn i g := by
    intro i hi
    rw [← npq_eq] at hi
    exact h0 ⟨i, Nat.lt_of_lt_of_le hi npq_le⟩
  have hG' : ∀ w ∈ ws.toFinset, Grid CNQ (CNP * CNQ) w := by
    intro w hw
    rw [← npq_eq]
    exact hG w (List.mem_toFinset.mp hw)
  obtain ⟨j, own, env, c, Pi, hK, hj⟩ := live_ks cnq_pos hd (k + 1) ws.toFinset hl hG'
  rw [List.toFinset_card_of_nodup hn] at hj
  rw [← npq_eq] at hK
  unfold clsT
  rw [len_eq, List.length_map]
  apply clsK_sound hn hK
  show j ≤ k + 2 - ws.length
  omega

end ClassSound

theorem nopt_complete {g : W} (hg : g = target) : ∀ (k : ℕ) (ws : List W),
    ws.Nodup → (∀ w ∈ ws, Grid CNQ NPQ w) → live basicOps g k ws.toFinset →
    nopt k (ws.map BitVec.toNat) = true := by
  intro k
  induction k with
  | zero =>
    intro ws hn _ h
    have e := singleton_list hn h
    rw [e]
    exact nisGoal_goal hg
  | succ k ih =>
    intro ws hn hG hl
    rw [nopt_succ, clsT_true hg k ws hn hG hl, Bool.true_and]
    rcases child_exists hg hn hl with e | ⟨cW, hcn, _, hcl, hsub, hmem⟩
    · rw [e]
      have := nisGoal_goal hg
      simp only [List.map_cons, List.map_nil, this, Bool.true_or]
    · have hG2 : ∀ w ∈ cW, Grid CNQ NPQ w := by
        intro w hw
        rcases hsub w hw with h | ⟨a, ha, b, hb, hz⟩
        · exact hG w h
        · exact grid_ops (hG a ha) (hG b hb) hz
      have := ih cW hcn hG2 hcl
      rw [Bool.or_eq_true]
      exact .inr (List.any_eq_true.mpr ⟨_, hmem, this⟩)

def rootsN (n : ℕ) (insN : List ℕ) : List (List ℕ) :=
  insN.sublists.filter (fun ws => Nat.ble ws.length (n + 1) && Nat.beq (ncuts ws) M60)

def allKids (m : ℕ) (insN : List ℕ) : List (List ℕ) := (rootsN (m + 1) insN).flatMap (kidsL m)

def isort (l : List ℕ) : List ℕ := l.foldr ins []

def sortK (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [])
    (fun x _ ih k => ih (fun s => frc x (fun x2 => insK x2 s k))) l k

theorem sortK_eq (l : List ℕ) : ∀ k : List ℕ → Bool, sortK l k = k (isort l) := by
  induction l with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : sortK (x :: xs) k = sortK xs (fun s => frc x (fun x2 => insK x2 s k)) := rfl
    rw [e, ih, frc_eq, insK_eq]
    rfl

def isortW (l : List W) : List W := l.foldr insW []

theorem isortW_map (l : List W) :
    (isortW l).map BitVec.toNat = isort (l.map BitVec.toNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have e1 : isortW (x :: xs) = insW x (isortW xs) := rfl
    have e2 : isort (x.toNat :: xs.map BitVec.toNat) =
        ins x.toNat (isort (xs.map BitVec.toNat)) := rfl
    rw [List.map_cons, e1, e2, insW_map, ih]

theorem isortW_perm (l : List W) : (isortW l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (insW_perm x (isortW xs)).trans (ih.cons x)

def dead (m : ℕ) (c : List ℕ) : Bool := sortK c (fun c2 => Bool.rec true false (nopt m c2))

theorem dead_eq (m : ℕ) (c : List ℕ) : dead m c = !nopt m (isort c) := by
  unfold dead
  rw [sortK_eq, brec]
  cases nopt m (isort c) <;> rfl

theorem refute (m : ℕ) (inputs : List W) (hnd : inputs.Nodup)
    (hgrid : ∀ w ∈ inputs, Grid CNQ NPQ w)
    (h0 : (rootsN (m + 1) (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true)
    (hk : (allKids m (inputs.map BitVec.toNat)).all (dead m) = true) :
    ∀ t, t = target → build basicOps t (m + 1) inputs.toFinset → False := by
  intro g hg hb
  classical
  obtain ⟨s, hs, hl⟩ := compress hb
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd2 : ws.Nodup := hnd.filter _
  have hl2 : live basicOps g (m + 1) ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl2
  rw [List.toFinset_card_of_nodup hnd2] at sz
  have hroot : ws.map BitVec.toNat ∈ rootsN (m + 1) (inputs.map BitVec.toNat) := by
    unfold rootsN
    refine List.mem_filter.mpr ⟨List.mem_sublists.mpr ((List.filter_sublist).map _), ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · apply Nat.ble_eq_true_of_le
      rw [List.length_map]
      exact sz
    · rw [ncuts_map, cuts_full hg hl2, negOne60]
      exact Nat.beq_refl _
  have hgw : ∀ w ∈ ws, Grid CNQ NPQ w := fun w hw => hgrid w (List.mem_filter.mp hw).1
  rcases child_exists hg hnd2 hl2 with e | ⟨cW, hcn, _, hcl, hsub, hmem⟩
  · have h1 := List.all_eq_true.mp h0 _ hroot
    rw [e] at h1
    have h2 := nisGoal_goal hg
    simp only [List.map_cons, List.map_nil, h2] at h1
    exact absurd h1 (by decide)
  · have hd := List.all_eq_true.mp hk _ (List.mem_flatMap.mpr ⟨_, hroot, hmem⟩)
    have hp := isortW_perm cW
    have e : (isortW cW).toFinset = cW.toFinset := List.toFinset_eq_of_perm _ _ hp
    have hGc : ∀ w ∈ isortW cW, Grid CNQ NPQ w := by
      intro w hw
      rcases hsub w (hp.mem_iff.mp hw) with h | ⟨a, ha, b, hb, hz⟩
      · exact hgw w h
      · exact grid_ops (hgw a ha) (hgw b hb) hz
    have run := nopt_complete hg m (isortW cW) (hp.nodup_iff.mpr hcn) hGc (e ▸ hcl)
    rw [isortW_map] at run
    rw [dead_eq, run] at hd
    exact absurd hd (by decide)

theorem all_chunk {α : Type} (p : α → Bool) (l : List α) (i n : ℕ)
    (h1 : ((l.drop i).take n).all p = true) (h2 : (l.drop (i + n)).all p = true) :
    (l.drop i).all p = true := by
  have e : (l.drop i).take n ++ l.drop (i + n) = l.drop i := by
    rw [← List.drop_drop]
    exact List.take_append_drop n (l.drop i)
  rw [← e, List.all_append, h1, h2]
  rfl

theorem all_first {α : Type} (p : α → Bool) (l : List α) (n : ℕ)
    (h1 : (l.take n).all p = true) (h2 : (l.drop n).all p = true) : l.all p = true := by
  have e : l.take n ++ l.drop n = l := List.take_append_drop n l
  rw [← e, List.all_append, h1, h2]
  rfl

theorem all_next {α : Type} (p : α → Bool) (l : List α) (i n j : ℕ) (hj : i + n = j)
    (h1 : ((l.drop i).take n).all p = true) (h2 : (l.drop j).all p = true) :
    (l.drop i).all p = true := by
  subst hj
  exact all_chunk p l i n h1 h2

end Bridge

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = BitVec.allOnes 256 ∨ z ∈ av

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (Finset.mem_insert_of_mem h))

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem or_all (x : W) : x ||| BitVec.allOnes 256 = BitVec.allOnes 256 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_or, BitVec.getElem_allOnes, Bool.or_true]

theorem all_or (x : W) : BitVec.allOnes 256 ||| x = BitVec.allOnes 256 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_or, BitVec.getElem_allOnes, Bool.true_or]

theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  rcases hx with rfl | rfl | ha
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]
    exact .inl (.inl rfl)
  · rw [BitVec.allOnes_and]
    exact .inl hy
  rcases hy with rfl | rfl | hb
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]
    exact .inl (.inl rfl)
  · rw [BitVec.and_allOnes]
    exact .inl (.inr (.inr ha))
  by_cases h : x = y
  · subst h
    rw [BitVec.and_self]
    exact .inl (.inr (.inr ha))
  · exact .inr ⟨x, ha, y, hb, h, x &&& y, by simp [basicOps, ops],
      .inr (.inr (Finset.mem_insert_self _ _))⟩

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  rcases hx with rfl | rfl | ha
  · rw [show (0 : W) ||| y = y from BitVec.zero_or]
    exact .inl hy
  · rw [all_or]
    exact .inl (.inr (.inl rfl))
  rcases hy with rfl | rfl | hb
  · rw [show x ||| (0 : W) = x from BitVec.or_zero]
    exact .inl (.inr (.inr ha))
  · rw [or_all]
    exact .inl (.inr (.inl rfl))
  by_cases h : x = y
  · subst h
    rw [BitVec.or_self]
    exact .inl (.inr (.inr ha))
  · exact .inr ⟨x, ha, y, hb, h, x ||| y, by simp [basicOps, ops],
      .inr (.inr (Finset.mem_insert_self _ _))⟩

def bit (k : Fin 256) (z : W) : Bool := z[k.val]

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem read_bit (w : List W) (i : ℕ) (k : Fin 256) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

theorem bit_zero (k : Fin 256) : (0 : W)[k.val] = false := by
  change (0#256)[k.val] = false
  simp

theorem bit_ones (k : Fin 256) : (BitVec.allOnes 256)[k.val] = true := by
  rw [BitVec.getElem_allOnes]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (BitVec.allOnes 256)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 256) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl | rfl <;>
    simp only [step, List.map_cons, List.map_nil, read_bit, List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons, List.foldr_nil, List.all_cons, List.all_nil,
      List.any_cons, List.any_nil, List.map_cons, List.map_nil, id_eq, Bool.and_true,
      Bool.or_false, bit, BitVec.getElem_and, BitVec.getElem_or, bit_zero k, bit_ones k]

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) : reachable av (action w g) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl | rfl <;> simp only [action, List.map_nil, List.map_cons,
    List.foldr_nil, List.foldr_cons,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& BitVec.allOnes 256 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inl (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k target) :
    build basicOps target gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = target := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero | ones | mem
    · exact False.elim ((by decide +kernel : target ≠ 0) zero)
    · exact False.elim ((by decide +kernel : target ≠ BitVec.allOnes 256) ones)
    · exact mem
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false =
        bit k target := by
      intro k
      simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    change build basicOps target (gs.length + 1) av
    rcases gate_reach w av hw g (hg g (by simp)) with existing | ⟨a, ha, b, hb, ne, new, op, rep⟩
    · exact Or.inl (cont av hw existing)
    · exact Or.inr ⟨a, ha, b, hb, ne, new, op,
        cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep⟩

noncomputable section Split

def no (k : ℕ) (ws : List ℕ) : Bool := Bool.rec true false (nopt k ws)

theorem no_eq (k : ℕ) (ws : List ℕ) : no k ws = !nopt k ws := by
  unfold no
  cases nopt k ws <;> rfl

theorem no_succ (k : ℕ) (ws : List ℕ) (h0 : nisGoal ws = false)
    (h : (kidsL k ws).all (no k) = true) : no (k + 1) ws = true := by
  have h2 : (kidsL k ws).any (nopt k) = false := by
    rw [List.any_eq_false]
    intro c hc
    have h1 := List.all_eq_true.mp h c hc
    rw [no_eq] at h1
    simpa using h1
  rw [no_eq, nopt_succ, h0, Bool.false_or, h2, Bool.and_false]
  rfl

theorem dead_all (m : ℕ) (l : List (List ℕ)) (h : (l.map isort).all (no m) = true) :
    l.all (dead m) = true := by
  rw [List.all_eq_true] at h ⊢
  intro c hc
  have h1 := h (isort c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
  rw [no_eq] at h1
  rw [dead_eq]
  exact h1

theorem all_one {α : Type} (p : α → Bool) (l : List α) (i : ℕ) (d : α)
    (h : p ((l.drop i).headD d) = true) : ((l.drop i).take 1).all p = true := by
  cases hl : l.drop i with
  | nil => rfl
  | cons x xs =>
    rw [hl] at h
    simpa using h

theorem all_zero {α : Type} (p : α → Bool) (l : List α) (h : (l.drop 0).all p = true) :
    l.all p = true := h

theorem all_last {α : Type} (p : α → Bool) (l : List α) (i : ℕ) (h : i = l.length) :
    (l.drop i).all p = true := by
  subst h
  simp

def frcL (ws acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc)
    (fun w _ ih acc => frc w (fun w2 => ih (w2 :: acc))) ws acc

theorem frcL_eq (ws : List ℕ) : ∀ (acc : List ℕ) (k : List ℕ → Bool),
    frcL ws acc k = k (ws.reverse ++ acc) := by
  induction ws with
  | nil => intro acc k; rfl
  | cons x xs ih =>
    intro acc k
    have e : frcL (x :: xs) acc k = frc x (fun w2 => frcL xs (w2 :: acc) k) := rfl
    rw [e, frc_eq, ih]
    simp

def frcLL (L acc : List (List ℕ)) (k : List (List ℕ) → Bool) : Bool :=
  List.rec (motive := fun _ => List (List ℕ) → Bool) (fun acc => k acc)
    (fun ws _ ih acc => frcL ws [] (fun r => revK r [] (fun ws2 => ih (ws2 :: acc)))) L acc

theorem frcLL_eq (L : List (List ℕ)) : ∀ (acc : List (List ℕ)) (k : List (List ℕ) → Bool),
    frcLL L acc k = k (L.reverse ++ acc) := by
  induction L with
  | nil => intro acc k; rfl
  | cons x xs ih =>
    intro acc k
    have e : frcLL (x :: xs) acc k =
        frcL x [] (fun r => revK r [] (fun ws2 => frcLL xs (ws2 :: acc) k)) := rfl
    rw [e, frcL_eq, revK_eq, ih]
    simp

def allB (k : ℕ) (L : List (List ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun ws _ ih => Bool.rec false ih (no k ws)) L

theorem allB_spec (k : ℕ) : ∀ L : List (List ℕ), allB k L = true → ∀ ws ∈ L, no k ws = true := by
  intro L
  induction L with
  | nil => intro _ ws hw; exact absurd hw (List.not_mem_nil)
  | cons w0 L ih =>
    intro h ws hw
    have e : allB k (w0 :: L) = Bool.rec false (allB k L) (no k w0) := rfl
    rw [e] at h
    cases hg : no k w0 with
    | false => rw [hg] at h; exact Bool.noConfusion h
    | true =>
      rw [hg] at h
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hg
      · exact ih h ws hw

def ckA (k : ℕ) (L : List (List ℕ)) : Bool := frcLL L [] (fun L2 => allB k L2)

theorem ck_all (k : ℕ) (L : List (List ℕ)) (h : ckA k L = true) : L.all (no k) = true := by
  unfold ckA at h
  rw [frcLL_eq] at h
  rw [List.all_eq_true]
  intro ws hw
  apply allB_spec k _ h
  simp only [List.append_nil, List.mem_reverse]
  exact hw

end Split

def A0 : Fin 4 → Fin 5 → Bool := (fun (u : Fin 4) (v : Fin 5) => (36319 : ℕ).testBit (5 * u.val + v.val))

def inputs : List W := [bigNat_2, bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_2, bigNat_2]

def inputsNZ : List W := [bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8]

def uOf (k : Fin 256) : Fin 4 := Fin.ofNat 4 (Nat.mod (Nat.shiftRight bigNat_9 (Nat.mul 3 k.val)) 8)

def vOf (k : Fin 256) : Fin 5 := Fin.ofNat 5 (Nat.mod (Nat.shiftRight bigNat_10 (Nat.mul 3 k.val)) 8)

def graph : Fin 4 → Fin 5 → Bool := fun u v => A0 u v && decide (u ∈ ({1, 2, 3} : Finset (Fin 4))) && decide (v ∈ ({0, 1, 2} : Finset (Fin 5)))

set_option maxRecDepth 32000 in
theorem sample_inputs : ∀ k : Fin 256,
    inputs.map (bit k) = PEqualNP.Represents.oneEach (uOf k) (vOf k) := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem sample_target : ∀ k : Fin 256, graph (uOf k) (vOf k) = bit k target := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem inputs_chk : (inputs.all fun u => u == 0 || inputsNZ.contains u) = true := by
  decide +kernel

theorem inputs_sub : ∀ u ∈ inputs, u = 0 ∨ u ∈ inputsNZ := by
  intro u hu
  have h := List.all_eq_true.mp inputs_chk u hu
  simpa using h

theorem no_rep (s : ℕ) (impossible : build basicOps target s inputsNZ.toFinset → False) :
    ¬ PEqualNP.Represents.RepSizeAtMost graph s := by
  rintro ⟨C, hmono, hsize, hrep⟩
  have hg : ∀ g ∈ C.gates, legal g := by
    intro g hgm
    obtain ⟨hop, hlen⟩ := hmono g hgm
    exact ⟨by simpa using hop, hlen⟩
  have he : ∀ k : Fin 256,
      (C.gates.foldl step (inputs.map (bit k))).getD C.output false = bit k target := by
    intro k
    have h := hrep (uOf k) (vOf k)
    rw [← sample_inputs k, sample_target k] at h
    exact h
  have run := compile C.gates C.output hg inputs inputsNZ.toFinset
    (fun u hu => (inputs_sub u hu).elim (fun h => .inl h)
      (fun h => .inr (.inr (List.mem_toFinset.mpr h)))) he
  have lift : ∀ {a b : ℕ}, a ≤ b → build basicOps target a inputsNZ.toFinset →
      build basicOps target b inputsNZ.toFinset := by
    intro a b h hr
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact impossible (lift hsize run)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem roots_ok :
    (rootsN (5 + 1) (inputsNZ.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true := by
  decide +kernel

noncomputable section Row

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem top_all : ((allKids 5 (inputsNZ.map BitVec.toNat)).map isort).all (no 5) = true :=
  ck_all 5 _ (by decide +kernel)

theorem kids_ok : (allKids 5 (inputsNZ.map BitVec.toNat)).all (dead 5) = true :=
  dead_all 5 _ top_all

end Row

set_option maxRecDepth 32000 in
theorem inputs_nodup : inputsNZ.Nodup := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem inputs_gridB : inputsNZ.all gridB = true := by
  decide +kernel

theorem main : ¬ PEqualNP.Represents.RepSizeAtMost graph 6 :=
  no_rep 6 (refute 5 inputsNZ inputs_nodup (grid_all inputsNZ inputs_gridB) roots_ok kids_ok target rfl)

end A8

theorem A8 : ¬ PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (36319 : ℕ).testBit (5 * u.val + v.val)) 8 := by
  rintro ⟨C, hm, hs, hr⟩
  obtain ⟨s', h1, h2⟩ := PEqualNP.Outside.L_meta_139329.A8.RepInduced.induced 4 5 8 PEqualNP.Outside.L_meta_139329.A8.A0
    ({1, 2, 3} : Finset (Fin 4)) ({0, 1, 2} : Finset (Fin 5))
    (by decide) (by decide) (by decide) ⟨C, hm, hs, hr⟩
  have c1 : (Finset.univ.filter (fun a : Fin 4 => ∃ b : Fin 5,
      PEqualNP.Outside.L_meta_139329.A8.A0 a b = true ∧ ∃ a' : Fin 4, PEqualNP.Outside.L_meta_139329.A8.A0 a' b = false)).card = 4 := by decide
  have c2 : (Finset.univ.filter (fun b : Fin 5 => ∃ a : Fin 4,
      PEqualNP.Outside.L_meta_139329.A8.A0 a b = true ∧ ∃ b' : Fin 5, PEqualNP.Outside.L_meta_139329.A8.A0 a b' = false)).card = 4 := by decide
  have c3 : ((({1, 2, 3} : Finset (Fin 4))).filter (fun a => ∃ b ∈ ({0, 1, 2} : Finset (Fin 5)),
      PEqualNP.Outside.L_meta_139329.A8.A0 a b = true)).card = 3 := by decide
  have c4 : ((({0, 1, 2} : Finset (Fin 5))).filter (fun b => ∃ a ∈ ({1, 2, 3} : Finset (Fin 4)),
      PEqualNP.Outside.L_meta_139329.A8.A0 a b = true)).card = 3 := by decide
  rw [c1, c2, c3, c4] at h2
  obtain ⟨D, hD1, hD2, hD3⟩ := h1
  exact PEqualNP.Outside.L_meta_139329.A8.main ⟨D, hD1, by omega, hD3⟩

namespace B8.Helpers

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem final_gates (v : List Bool) (k o0 o1 : ℕ) (hk : k < v.length) (h0 : o0 < v.length)
    (h1 : o1 < v.length) :
    (wiresFrom [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [v.length, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [v.length + 1, v.length + 2]⟩] v).getD (v.length + 3) false
      = ((!(v.getD k false) && v.getD o0 false) || (v.getD k false && v.getD o1 false)) := by
  have A : ∀ (t : List Bool) (i : ℕ), i < v.length → (v ++ t)[i]?.getD false = v[i]?.getD false := by
    intro t i h; rw [List.getElem?_append_left h]
  simp [wiresFrom, GateOp.eval, A _ _ hk, A _ _ h0, A _ _ h1]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem shannon (k : ℕ) : ∀ (f : (Fin k → Bool) → Bool) (m : ℕ), k ≤ m →
    ∃ (gs : List Gate) (out : ℕ), (∀ g ∈ gs, Ok g) ∧ gs.length + 4 ≤ 5 * 2 ^ k ∧
      out < m + gs.length ∧
      ∀ w : List Bool, w.length = m →
        (wiresFrom gs w).getD out false = f (fun i : Fin k => w.getD i false) := by
  induction k with
  | zero =>
    intro f m _
    refine ⟨[⟨if f (fun i => i.elim0) = true then GateOp.and else GateOp.or, []⟩], m, ?_, by simp,
      by simp, ?_⟩
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      refine ⟨?_, by simp⟩
      by_cases h : f (fun i => i.elim0) = true <;> simp [h]
    · intro w hw
      have hf : (fun i : Fin 0 => w.getD i false) = (fun i => i.elim0) := Subsingleton.elim _ _
      rw [hf]
      by_cases h : f (fun i => i.elim0) = true <;>
        simp [wiresFrom, h, ← hw, GateOp.eval]
  | succ k ih =>
    intro f m hm
    obtain ⟨gs0, o0, ok0, len0, ho0, ev0⟩ :=
      ih (fun y => f (Fin.snoc y false)) m (by omega)
    obtain ⟨gs1, o1, ok1, len1, ho1, ev1⟩ :=
      ih (fun y => f (Fin.snoc y true)) (m + gs0.length) (by omega)
    let M := m + gs0.length + gs1.length
    refine ⟨gs0 ++ gs1 ++ [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [M, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [M + 1, M + 2]⟩], M + 3, ?_, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with (hg | hg) | hg | hg | hg | hg
      · exact ok0 g hg
      · exact ok1 g hg
      all_goals (subst hg; simp [Ok])
    · simp only [List.length_append, List.length_cons, List.length_nil]
      rw [pow_succ]; omega
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · intro w hw
      rw [wiresFrom_append, wiresFrom_append]
      set w1 := wiresFrom gs0 w with hw1
      set w2 := wiresFrom gs1 w1 with hw2
      have l1 : w1.length = m + gs0.length := by rw [hw1, length_wiresFrom, hw]
      have l2 : w2.length = M := by rw [hw2, length_wiresFrom, l1]
      have e0 : w2.getD o0 false = f (Fin.snoc (fun i : Fin k => w.getD i false) false) := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega)]; exact ev0 w hw
      have e1 : w2.getD o1 false = f (Fin.snoc (fun i : Fin k => w.getD i false) true) := by
        rw [ev1 w1 l1]
        congr 2; funext i
        exact getD_wiresFrom _ _ _ (by have := i.isLt; omega)
      have ek : w2.getD k false = w.getD k false := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega), hw1, getD_wiresFrom _ _ _ (by omega)]
      have hx : (fun i : Fin (k + 1) => w.getD i false)
          = Fin.snoc (fun i : Fin k => w.getD i false) (w.getD k false) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hx]
      have hk2 : k < w2.length := by omega
      have h02 : o0 < w2.length := by omega
      have h12 : o1 < w2.length := by omega
      rw [show M = w2.length from l2.symm, final_gates w2 k o0 o1 hk2 h02 h12, ek, e0, e1]
      cases w.getD k false <;> simp

end B8.Helpers

namespace B8.RepReads

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_139329.B8.Helpers
open PEqualNP.Represents

theorem wiresFrom_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wiresFrom (gs ++ [g]) x = wiresFrom gs x ++
      [g.op.eval (g.inputs.map fun i => (wiresFrom gs x).getD i false)] := by
  rw [wiresFrom_append]; rfl

theorem getD_snoc (V : List Bool) (e : Bool) (i : ℕ) :
    (V ++ [e]).getD i false = if i = V.length then e else V.getD i false := by
  split_ifs with h
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · exact List.getD_append _ _ _ _ h
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem needed (n : ℕ) (gs : List Gate) (hg : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    ∀ N : Finset ℕ, ∃ N' : Finset ℕ, N'.card ≤ N.card + gs.length ∧
      ∀ x y : List Bool, x.length = n → y.length = n →
        (∀ i ∈ N', x.getD i false = y.getD i false) →
        ∀ i ∈ N, (wiresFrom gs x).getD i false = (wiresFrom gs y).getD i false := by
  induction gs using List.reverseRecOn with
  | nil => intro N; exact ⟨N, by simp, fun x y _ _ h => h⟩
  | append_singleton gs g ih =>
    intro N
    have hgs : ∀ g ∈ gs, g.inputs.length ≤ 2 := fun g' h => hg g' (List.mem_append_left _ h)
    have hg2 : g.inputs.length ≤ 2 := hg g (by simp)
    by_cases hm : n + gs.length ∈ N
    · obtain ⟨N', hc, hN⟩ := ih hgs (N.erase (n + gs.length) ∪ g.inputs.toFinset)
      refine ⟨N', ?_, fun x y hx hy h i hi => ?_⟩
      · have h1 := Finset.card_union_le (N.erase (n + gs.length)) g.inputs.toFinset
        have h2 := Finset.card_erase_of_mem hm
        have h3 := List.toFinset_card_le g.inputs
        have h4 : 0 < N.card := Finset.card_pos.2 ⟨_, hm⟩
        rw [List.length_append, List.length_singleton]
        omega
      · have H := hN x y hx hy h
        rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom,
          length_wiresFrom, hx, hy]
        split_ifs with hk
        · congr 1
          apply List.map_congr_left
          intro a ha
          exact H a (Finset.mem_union_right _ (List.mem_toFinset.2 ha))
        · exact H i (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hk, hi⟩))
    · obtain ⟨N', hc, hN⟩ := ih hgs N
      refine ⟨N', ?_, fun x y hx hy h i hi => ?_⟩
      · rw [List.length_append, List.length_singleton]; omega
      · rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom,
          length_wiresFrom, hx, hy]
        have hk : i ≠ n + gs.length := fun h => hm (h ▸ hi)
        rw [ite_eq_right hk, ite_eq_right hk]
        exact hN x y hx hy h i hi

theorem op_mono (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (S T : ℕ → Bool) (h : ∀ i, S i = true → T i = true)
    (he : g.op.eval (g.inputs.map S) = true) : g.op.eval (g.inputs.map T) = true := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop <;> rw [hop] at he ⊢
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id] at he ⊢
    exact fun i hi => h i (he i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id] at he ⊢
    obtain ⟨i, hi, hv⟩ := he
    exact ⟨i, hi, h i hv⟩

theorem mono (gs : List Gate) (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (x y : List Bool) (hl : x.length = y.length)
    (h : ∀ i, x.getD i false = true → y.getD i false = true) :
    ∀ i, (wiresFrom gs x).getD i false = true → (wiresFrom gs y).getD i false = true := by
  induction gs using List.reverseRecOn with
  | nil => exact h
  | append_singleton gs g ih =>
    have H := ih fun g' h' => hg g' (List.mem_append_left _ h')
    intro i
    rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom, length_wiresFrom,
      hl]
    split_ifs with hk
    · exact op_mono g (hg g (by simp)) _ _ H
    · exact H i

def inp (N : ℕ) (P : Finset ℕ) : List Bool := List.ofFn fun i : Fin N => decide ((i : ℕ) ∈ P)

theorem inp_getD (N : ℕ) (P : Finset ℕ) (i : ℕ) :
    (inp N P).getD i false = decide (i < N ∧ i ∈ P) := by
  unfold inp
  by_cases h : i < N <;> simp [List.getD_eq_getElem?_getD, h]

theorem oneEach_eq {n m : ℕ} (u : Fin n) (v : Fin m) :
    oneEach u v = inp (n + m) {(u : ℕ), n + (v : ℕ)} := by
  have hu := u.2
  have hv := v.2
  apply List.ext_getElem
  · simp [oneEach, inp]
  · intro i h1 h2
    simp only [oneEach, inp, List.length_append, List.length_ofFn] at h1 h2 ⊢
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simpa using hi)]
      simp only [List.getElem_ofFn, Fin.ext_iff, Finset.mem_insert, Finset.mem_singleton,
        decide_eq_decide]
      omega
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_ofFn, List.length_ofFn, Fin.ext_iff, Finset.mem_insert,
        Finset.mem_singleton, decide_eq_decide]
      omega

def forcedL {n m : ℕ} (A : Fin n → Fin m → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun u => ∃ v, A u v = true ∧ ∃ u', A u' v = false

def forcedR {n m : ℕ} (A : Fin n → Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter fun v => ∃ u, A u v = true ∧ ∃ w, A u w = false

theorem reads_le {n m s : ℕ} (A : Fin n → Fin m → Bool) (h : RepSizeAtMost A s) :
    (forcedL A).card + (forcedR A).card ≤ s + 1 := by
  obtain ⟨C, hC, hs, hR⟩ := h
  obtain ⟨S, hcard, hS⟩ := needed (n + m) C.gates (fun g hg => (hC g hg).2) {C.output}
  have hop : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) :=
    fun g hg => (hC g hg).1
  have hev : ∀ P, C.eval (inp (n + m) P) =
      (wiresFrom C.gates (inp (n + m) P)).getD C.output false := fun P => rfl

  have hoff : ∀ P w, w ∉ S → C.eval (inp (n + m) P) = C.eval (inp (n + m) (P.erase w)) := by
    intro P w hw
    rw [hev, hev]
    refine hS _ _ (by simp [inp]) (by simp [inp]) (fun i hi => ?_) _ (Finset.mem_singleton_self _)
    rw [inp_getD, inp_getD, decide_eq_decide, Finset.mem_erase]
    have : i ≠ w := fun e => hw (e ▸ hi)
    tauto
  have hmono : ∀ P Q : Finset ℕ, P ⊆ Q → C.eval (inp (n + m) P) = true →
      C.eval (inp (n + m) Q) = true := by
    intro P Q hPQ
    rw [hev, hev]
    refine mono C.gates hop _ _ (by simp [inp]) (fun i => ?_) _
    rw [inp_getD, inp_getD, decide_eq_true_eq, decide_eq_true_eq]
    exact fun ⟨a, b⟩ => ⟨a, hPQ b⟩
  have hA : ∀ (u : Fin n) (v : Fin m), C.eval (inp (n + m) {(u : ℕ), n + (v : ℕ)}) = A u v := by
    intro u v
    rw [← oneEach_eq]; exact hR u v
  have hL : ∀ u ∈ forcedL A, (u : ℕ) ∈ S := by
    intro u hu
    obtain ⟨v, h1, u', h2⟩ := (Finset.mem_filter.1 hu).2
    by_contra hw
    have e := hoff {(u : ℕ), n + (v : ℕ)} u hw
    rw [hA, h1] at e
    have := hmono _ {(u' : ℕ), n + (v : ℕ)} (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto) e.symm
    rw [hA, h2] at this
    exact Bool.noConfusion this
  have hRr : ∀ v ∈ forcedR A, n + (v : ℕ) ∈ S := by
    intro v hv
    obtain ⟨u, h1, w, h2⟩ := (Finset.mem_filter.1 hv).2
    by_contra hw
    have e := hoff {(u : ℕ), n + (v : ℕ)} (n + v) hw
    rw [hA, h1] at e
    have := hmono _ {(u : ℕ), n + (w : ℕ)} (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto) e.symm
    rw [hA, h2] at this
    exact Bool.noConfusion this
  have hsub : (forcedL A).image (fun u : Fin n => (u : ℕ)) ∪
      (forcedR A).image (fun v : Fin m => n + (v : ℕ)) ⊆ S := by
    intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hi; exact hL u hu
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi; exact hRr v hv
  have hdis : Disjoint ((forcedL A).image (fun u : Fin n => (u : ℕ)))
      ((forcedR A).image (fun v : Fin m => n + (v : ℕ))) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨v, _, hv⟩ := Finset.mem_image.1 h2
    have := u.2
    omega
  have hcc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ (fun a b h => Fin.ext h),
    Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h))] at hcc
  rw [Finset.card_singleton] at hcard
  have : C.gates.length ≤ s := hs
  omega

end B8.RepReads

namespace B8.RepInduced

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_139329.B8.Helpers
open PEqualNP.Represents RepReads

open scoped Classical

section kill
variable (N : ℕ) (Z : Finset ℕ) (gs : List Gate)

def gat (j : ℕ) : Gate := gs.getD j ⟨.and, []⟩

noncomputable def st : ℕ → List Gate × (ℕ → Option ℕ)
  | 0 => ([], fun w => if w < N ∧ w ∉ Z then some w else none)
  | j + 1 =>
    let p := st j
    let g := gat gs j
    if ∃ i ∈ g.inputs, p.2 i = none then
      (p.1, Function.update p.2 (N + j)
        (if g.op = GateOp.and then none else (g.inputs.filterMap p.2).head?))
    else (p.1 ++ [⟨g.op, g.inputs.map fun i => (p.2 i).getD 0⟩],
      Function.update p.2 (N + j) (some (N + p.1.length)))

def Dead (j : ℕ) : Prop := ∃ i ∈ (gat gs j).inputs, (st N Z gs j).2 i = none

theorem st_dead {j : ℕ} (h : Dead N Z gs j) : st N Z gs (j + 1) =
    ((st N Z gs j).1, Function.update (st N Z gs j).2 (N + j)
      (if (gat gs j).op = GateOp.and then none
        else ((gat gs j).inputs.filterMap (st N Z gs j).2).head?)) := by
  rw [st]; exact ite_eq_left h

theorem st_keep {j : ℕ} (h : ¬ Dead N Z gs j) : st N Z gs (j + 1) =
    ((st N Z gs j).1 ++ [⟨(gat gs j).op, (gat gs j).inputs.map fun i =>
      ((st N Z gs j).2 i).getD 0⟩],
      Function.update (st N Z gs j).2 (N + j) (some (N + (st N Z gs j).1.length))) := by
  rw [st]; exact ite_eq_right h

theorem st_ne {j w : ℕ} (h : w ≠ N + j) : (st N Z gs (j + 1)).2 w = (st N Z gs j).2 w := by
  by_cases hd : Dead N Z gs j
  · rw [st_dead N Z gs hd]; exact Function.update_of_ne h _ _
  · rw [st_keep N Z gs hd]; exact Function.update_of_ne h _ _

theorem st_late (j : ℕ) : ∀ w, N + j ≤ w → (st N Z gs j).2 w = none := by
  induction j with
  | zero => intro w h; simp [st, show ¬ w < N by omega]
  | succ j ih => intro w h; rw [st_ne N Z gs (by omega)]; exact ih w (by omega)

theorem st_final {j k w : ℕ} (hjk : j ≤ k) (h : w < N + j) :
    (st N Z gs k).2 w = (st N Z gs j).2 w := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [st_ne N Z gs (by omega)]; exact ih

theorem st_off {j k w : ℕ} (hjk : j ≤ k) (h : (st N Z gs k).2 w = none) :
    (st N Z gs j).2 w = none := by
  by_cases hw : w < N + j
  · rw [← st_final N Z gs hjk hw]; exact h
  · exact st_late N Z gs j w (by omega)

theorem st_len (j : ℕ) : (st N Z gs j).1.length +
    ((Finset.range j).filter fun i => Dead N Z gs i).card = j := by
  induction j with
  | zero => simp [st]
  | succ j ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hd : Dead N Z gs j
    · rw [ite_eq_left hd, Finset.card_insert_of_notMem (by simp), st_dead N Z gs hd]
      show (st N Z gs j).1.length + _ = _
      omega
    · rw [ite_eq_right hd, st_keep N Z gs hd]
      simp only [List.length_append, List.length_singleton]
      omega

theorem st_lt (j : ℕ) : ∀ w a, (st N Z gs j).2 w = some a → a < N + (st N Z gs j).1.length := by
  induction j with
  | zero =>
    intro w a h
    simp only [st] at h
    split_ifs at h with hw
    · simp only [Option.some.injEq] at h
      simp [st]; omega
  | succ j ih =>
    intro w a h
    by_cases hd : Dead N Z gs j
    · rw [st_dead N Z gs hd] at h ⊢
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self] at h
        split_ifs at h
        have hm := List.mem_of_mem_head? (Option.mem_def.2 h)
        obtain ⟨i, _, hi⟩ := List.mem_filterMap.1 hm
        exact ih i a hi
      · simp only [Function.update_of_ne hw] at h
        exact ih w a h
    · rw [st_keep N Z gs hd] at h ⊢
      simp only [List.length_append, List.length_singleton]
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self, Option.some.injEq] at h
        omega
      · simp only [Function.update_of_ne hw] at h
        have := ih w a h
        omega

variable (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)

include hgs in
theorem gat_ok (j : ℕ) : ((gat gs j).op = GateOp.and ∨ (gat gs j).op = GateOp.or) ∧
    (gat gs j).inputs.length ≤ 2 := by
  by_cases h : j < gs.length
  · have := hgs (gat gs j) (by rw [gat, List.getD_eq_getElem _ _ h]; exact List.getElem_mem h)
    simpa using this
  · rw [gat, List.getD_eq_default _ _ (by omega)]; simp

include hgs in
theorem st_ok (j : ℕ) : ∀ g ∈ (st N Z gs j).1,
    g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction j with
  | zero => simp [st]
  | succ j ih =>
    by_cases hd : Dead N Z gs j
    · rw [st_dead N Z gs hd]; exact ih
    · rw [st_keep N Z gs hd]
      intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · exact ih g hg
      · rw [List.mem_singleton.1 hg]
        have := gat_ok gs hgs j
        simpa using this

theorem take_succ (j : ℕ) (hj : j < gs.length) : gs.take (j + 1) = gs.take j ++ [gat gs j] := by
  rw [List.take_succ_eq_append_getElem hj, gat, List.getD_eq_getElem _ _ hj]

include hgs in

theorem st_val (P : Finset ℕ) (j : ℕ) (hj : j ≤ gs.length) : ∀ w,
    ((st N Z gs j).2 w = none → (wiresFrom (gs.take j) (inp N (P \ Z))).getD w false = false) ∧
    ∀ a, (st N Z gs j).2 w = some a → (wiresFrom (st N Z gs j).1 (inp N P)).getD a false =
      (wiresFrom (gs.take j) (inp N (P \ Z))).getD w false := by
  induction j with
  | zero =>
    intro w
    simp only [st, List.take_zero, wiresFrom, List.foldl_nil, inp_getD, Finset.mem_sdiff]
    constructor
    · intro h
      split_ifs at h with hw
      simp only [decide_eq_false_iff_not]; tauto
    · intro a h
      split_ifs at h with hw
      simp only [Option.some.injEq] at h
      subst h
      rw [decide_eq_decide]; tauto
  | succ j ih =>
    have H := ih (by omega)
    have hl1 : (wiresFrom (gs.take j) (inp N (P \ Z))).length = N + j := by
      rw [length_wiresFrom, List.length_take]; simp [inp]; omega
    have hl2 : (wiresFrom (st N Z gs j).1 (inp N P)).length = N + (st N Z gs j).1.length := by
      rw [length_wiresFrom]; simp [inp]
    have hok := gat_ok gs hgs j
    rw [take_succ gs j (by omega), wiresFrom_snoc]
    set V := wiresFrom (gs.take j) (inp N (P \ Z)) with hV
    intro w
    rw [getD_snoc, hl1]
    by_cases hd : Dead N Z gs j
    · rw [st_dead N Z gs hd]
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self, ite_true]
        obtain ⟨i, hi, hoff⟩ := hd
        have hi0 := (H i).1 hoff
        rcases hok.1 with hop | hop
        · simp only [hop, ite_true]
          refine ⟨fun _ => ?_, fun a h => by simp at h⟩
          rw [← Bool.not_eq_true, GateOp.eval, List.all_eq_true]
          intro h
          have := h _ (List.mem_map.2 ⟨i, hi, rfl⟩)
          rw [hi0] at this; simp at this
        · simp only [hop, reduceCtorEq, ite_false]

          have hlen := hok.2
          constructor
          · intro h
            rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff] at h
            rw [← Bool.not_eq_true, GateOp.eval, List.any_eq_true]
            rintro ⟨b, hb, hb1⟩
            obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hb
            have := (H i').1 (h i' hi')
            rw [this] at hb1; simp at hb1
          · intro a h
            obtain ⟨i', hi', hia⟩ := List.mem_filterMap.1 (List.mem_of_mem_head? (Option.mem_def.2 h))
            rw [(H i').2 a hia, GateOp.eval]
            have hne : i ≠ i' := by rintro rfl; rw [hoff] at hia; simp at hia

            have hall : ∀ b ∈ (gat gs j).inputs, b = i ∨ b = i' := by
              intro b hb
              by_contra hn
              push Not at hn
              have h3 : ({i, i', b} : Finset ℕ) ⊆ (gat gs j).inputs.toFinset := by
                intro c hc
                simp only [Finset.mem_insert, Finset.mem_singleton] at hc
                rcases hc with rfl | rfl | rfl <;> simpa
              have := Finset.card_le_card h3
              rw [Finset.card_eq_three.2 ⟨i, i', b, hne, fun e => hn.1 e.symm, fun e => hn.2 e.symm,
                rfl⟩] at this
              have := List.toFinset_card_le (gat gs j).inputs
              omega
            apply Bool.eq_iff_iff.2
            rw [List.any_eq_true]
            constructor
            · intro hv; exact ⟨_, List.mem_map.2 ⟨i', hi', rfl⟩, hv⟩
            · rintro ⟨b, hb, hb1⟩
              obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
              rcases hall c hc with rfl | rfl
              · rw [hi0] at hb1; simp at hb1
              · exact hb1
      · simp only [Function.update_of_ne hw, ite_eq_right hw]
        exact H w
    · rw [st_keep N Z gs hd]
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self, ite_true]
        refine ⟨fun h => by simp at h, fun a h => ?_⟩
        simp only [Option.some.injEq] at h
        subst h
        rw [wiresFrom_snoc, getD_snoc, hl2, ite_eq_left rfl]
        simp only [List.map_map]
        congr 1
        apply List.map_congr_left
        intro i hi
        obtain ⟨b, hb⟩ : ∃ b, (st N Z gs j).2 i = some b := by
          cases h : (st N Z gs j).2 i with
          | none => exact absurd ⟨i, hi, h⟩ hd
          | some b => exact ⟨b, rfl⟩
        simp only [Function.comp_apply, hb, Option.getD_some]
        exact (H i).2 b hb
      · simp only [Function.update_of_ne hw, ite_eq_right hw]
        refine ⟨(H w).1, fun a h => ?_⟩
        have hlt := st_lt N Z gs j w a h
        rw [wiresFrom_snoc, getD_snoc, hl2, ite_eq_right (by omega)]
        exact (H w).2 a h

def Live (o : ℕ) : ℕ → Prop :=
  Relation.ReflTransGen (fun g w => ∃ j < gs.length, g = N + j ∧ w ∈ (gat gs j).inputs) o

theorem live_dep (o : ℕ) (x y : List Bool) (hx : x.length = N) (hy : y.length = N)
    (h : ∀ i, Live N gs o i → x.getD i false = y.getD i false) (j : ℕ) (hj : j ≤ gs.length) :
    ∀ w, Live N gs o w →
      (wiresFrom (gs.take j) x).getD w false = (wiresFrom (gs.take j) y).getD w false := by
  induction j with
  | zero => intro w hw; simpa [wiresFrom] using h w hw
  | succ j ih =>
    intro w hw
    have H := ih (by omega)
    rw [take_succ gs j (by omega), wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc,
      length_wiresFrom, length_wiresFrom, hx, hy, List.length_take, Nat.min_eq_left (by omega)]
    split_ifs with hwj
    · congr 1
      apply List.map_congr_left
      intro a ha
      exact H a (hw.tail ⟨j, by omega, hwj, ha⟩)
    · exact H w hw

include hgs in

theorem kill_count (o : ℕ) (Z0 : Finset ℕ) (hZ0 : ∀ i ∈ Z0, i < N ∧ i ∈ Z ∧ Live N gs o i)
    (ho : (st N Z gs gs.length).2 o ≠ none) :
    Z0.card ≤ ((Finset.range gs.length).filter fun i => Dead N Z gs i).card := by
  set k := gs.length with hk
  let K := (Finset.range k).filter fun j => Dead N Z gs j ∧ Live N gs o (N + j)
  let Y := (Finset.range k).filter fun j => (st N Z gs k).2 (N + j) = none ∧ Live N gs o (N + j)
  let Q : Finset (Σ _ : ℕ, ℕ) := K.sigma fun j =>
    (gat gs j).inputs.toFinset.filter fun i => (st N Z gs j).2 i = none
  let W := Z0 ∪ Y.image fun j => N + j
  have hYK : Y ⊆ K := by
    intro j hj
    obtain ⟨hjk, hz, hl⟩ := Finset.mem_filter.1 hj
    refine Finset.mem_filter.2 ⟨hjk, ?_, hl⟩
    by_contra hd
    have hjk' := Finset.mem_range.1 hjk
    rw [st_final N Z gs (show j + 1 ≤ k by omega) (by omega), st_keep N Z gs hd] at hz
    simp at hz
  have hW : W ⊆ Q.image fun q => q.2 := by
    intro w hw
    have hw2 : (st N Z gs k).2 w = none ∧ Live N gs o w := by
      rcases Finset.mem_union.1 hw with h | h
      · obtain ⟨h1, h2, h3⟩ := hZ0 w h
        refine ⟨?_, h3⟩
        rw [st_final N Z gs (Nat.zero_le k) (by omega)]
        simp [st, h2]
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
        exact (Finset.mem_filter.1 hj).2
    have hne : w ≠ o := fun e => ho (e ▸ hw2.1)
    rcases Relation.ReflTransGen.cases_tail hw2.2 with e | ⟨g, hg, j, hj, rfl, hi⟩
    · exact absurd e hne
    · have hoff := st_off N Z gs (show j ≤ k by omega) hw2.1
      refine Finset.mem_image.2 ⟨⟨j, w⟩, Finset.mem_sigma.2 ⟨?_, ?_⟩, rfl⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, ⟨w, hi, hoff⟩, hg⟩
      · exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 hi, hoff⟩
  have hWc : W.card = Z0.card + Y.card := by
    have : Disjoint Z0 (Y.image fun j => N + j) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 h2
      have := (hZ0 _ h1).1
      omega
    show (Z0 ∪ Y.image fun j => N + j).card = _
    rw [Finset.card_union_of_disjoint this,
      Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
  have hQ : Q.card ≤ K.card + Y.card := by
    show (K.sigma _).card ≤ _
    rw [Finset.card_sigma]
    calc ∑ j ∈ K, ((gat gs j).inputs.toFinset.filter fun i => (st N Z gs j).2 i = none).card
        ≤ ∑ j ∈ K, (1 + if j ∈ Y then 1 else 0) := by
          apply Finset.sum_le_sum
          intro j hj
          obtain ⟨hjk, hd, hl⟩ := Finset.mem_filter.1 hj
          have hjk' := Finset.mem_range.1 hjk
          have hok := gat_ok gs hgs j
          have hc := List.toFinset_card_le (gat gs j).inputs
          have hf := Finset.card_filter_le (gat gs j).inputs.toFinset
            fun i => (st N Z gs j).2 i = none
          split_ifs with hY
          · omega
          ·
            have hsome : (st N Z gs k).2 (N + j) ≠ none := fun e =>
              hY (Finset.mem_filter.2 ⟨hjk, e, hl⟩)
            rw [st_final N Z gs (show j + 1 ≤ k by omega) (by omega), st_dead N Z gs hd] at hsome
            simp only [Function.update_self] at hsome
            obtain ⟨i, hi, hia⟩ : ∃ i ∈ (gat gs j).inputs, (st N Z gs j).2 i ≠ none := by
              by_contra hn
              push Not at hn
              apply hsome
              split_ifs
              · rfl
              · rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff]; exact hn
            have hlt : ((gat gs j).inputs.toFinset.filter fun i => (st N Z gs j).2 i = none).card <
                (gat gs j).inputs.toFinset.card :=
              Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, List.mem_toFinset.2 hi, hia⟩)
            omega
      _ = K.card + Y.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_ite_mem,
            Finset.inter_eq_right.2 hYK, Finset.sum_const, smul_eq_mul, mul_one]
  have h1 := Finset.card_le_card hW
  have h2 := Finset.card_image_le (s := Q) (f := fun q => q.2)
  have h3 : K.card ≤ ((Finset.range k).filter fun i => Dead N Z gs i).card :=
    Finset.card_le_card fun j hj => by
      obtain ⟨a, b, _⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_filter.2 ⟨a, b⟩
  omega

include hgs in

theorem kill (o : ℕ) (Z0 : Finset ℕ) (hZ0 : ∀ i ∈ Z0, i < N ∧ i ∈ Z ∧ Live N gs o i)
    (P0 : Finset ℕ) (hP0 : Circuit.eval ⟨gs, o⟩ (inp N (P0 \ Z)) = true) :
    ∃ D : Circuit, Monotone2 D ∧ D.size + Z0.card ≤ gs.length ∧
      ∀ P, D.eval (inp N P) = Circuit.eval ⟨gs, o⟩ (inp N (P \ Z)) := by
  have hv : ∀ P, _ := fun P => st_val N Z gs hgs P gs.length le_rfl o
  simp only [List.take_length] at hv
  have ho : (st N Z gs gs.length).2 o ≠ none := by
    intro e
    have := (hv P0).1 e
    rw [show Circuit.eval ⟨gs, o⟩ (inp N (P0 \ Z)) =
      (wiresFrom gs (inp N (P0 \ Z))).getD o false from rfl, this] at hP0
    exact Bool.noConfusion hP0
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 ho
  refine ⟨⟨(st N Z gs gs.length).1, a⟩, st_ok N Z gs hgs _, ?_, fun P => (hv P).2 a ha⟩
  have h1 := kill_count N Z gs hgs o Z0 hZ0 ho
  have h2 := st_len N Z gs gs.length
  show (st N Z gs gs.length).1.length + Z0.card ≤ gs.length
  omega

end kill

theorem induced : ∀ (n m s : ℕ) (A : Fin n → Fin m → Bool) (R : Finset (Fin n)) (K : Finset (Fin m)), (∀ u ∈ R, ∃ v ∈ K, A u v = false) → (∀ v ∈ K, ∃ u ∈ R, A u v = false) → (∃ u ∈ R, ∃ v ∈ K, A u v = true) → PEqualNP.Represents.RepSizeAtMost A s → ∃ s' : ℕ, PEqualNP.Represents.RepSizeAtMost (fun u v => A u v && decide (u ∈ R) && decide (v ∈ K)) s' ∧ s' + ((Finset.univ.filter (fun a : Fin n => ∃ b : Fin m, A a b = true ∧ ∃ a' : Fin n, A a' b = false)).card + (Finset.univ.filter (fun b : Fin m => ∃ a : Fin n, A a b = true ∧ ∃ b' : Fin m, A a b' = false)).card) ≤ s + ((R.filter (fun a => ∃ b ∈ K, A a b = true)).card + (K.filter (fun b => ∃ a ∈ R, A a b = true)).card) := by
  intro n m s A R K hR hK ⟨u0, hu0, v0, hv0, h0⟩ ⟨⟨gs, o⟩, hC, hs, hrep⟩
  let BL := R.filter fun a => ∃ b ∈ K, A a b = true
  let BR := K.filter fun b => ∃ a ∈ R, A a b = true
  let Z : Finset ℕ := (Finset.univ.filter fun a : Fin n => a ∉ BL).image (fun a : Fin n => (a : ℕ)) ∪
    (Finset.univ.filter fun b : Fin m => b ∉ BR).image (fun b : Fin m => n + (b : ℕ))
  have hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := hC
  have hop : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := fun g hg => (hC g hg).1
  have hZl : ∀ a : Fin n, (a : ℕ) ∈ Z ↔ a ∉ BL := by
    intro a
    simp only [Z, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨x, hx, e⟩ | ⟨x, _, e⟩)
      · rwa [← Fin.ext e]
      · have := a.2; omega
    · exact fun h => Or.inl ⟨a, h, rfl⟩
  have hZr : ∀ b : Fin m, n + (b : ℕ) ∈ Z ↔ b ∉ BR := by
    intro b
    simp only [Z, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨x, _, e⟩ | ⟨x, hx, e⟩)
      · have := x.2; omega
      · rwa [← Fin.ext (show (x : ℕ) = b by omega)]
    · exact fun h => Or.inr ⟨b, h, rfl⟩
  have hmono : ∀ P Q : Finset ℕ, P ⊆ Q → Circuit.eval ⟨gs, o⟩ (inp (n + m) P) = true →
      Circuit.eval ⟨gs, o⟩ (inp (n + m) Q) = true := by
    intro P Q hPQ
    refine mono gs hop _ _ (by simp [inp]) (fun i => ?_) _
    rw [inp_getD, inp_getD, decide_eq_true_eq, decide_eq_true_eq]
    exact fun ⟨a, b⟩ => ⟨a, hPQ b⟩
  have hA : ∀ (u : Fin n) (v : Fin m),
      Circuit.eval ⟨gs, o⟩ (inp (n + m) {(u : ℕ), n + (v : ℕ)}) = A u v := by
    intro u v; rw [← oneEach_eq]; exact hrep u v
  have hoff : ∀ P w, ¬ Live (n + m) gs o w →
      Circuit.eval ⟨gs, o⟩ (inp (n + m) P) = Circuit.eval ⟨gs, o⟩ (inp (n + m) (P.erase w)) := by
    intro P w hw
    have := live_dep (n + m) gs o (inp (n + m) P) (inp (n + m) (P.erase w)) (by simp [inp])
      (by simp [inp]) (fun i hi => by
        rw [inp_getD, inp_getD, decide_eq_decide, Finset.mem_erase]
        have : i ≠ w := fun e => hw (e ▸ hi)
        tauto) gs.length le_rfl o Relation.ReflTransGen.refl
    rw [List.take_length] at this
    exact this
  have hL : ∀ u ∈ forcedL A, Live (n + m) gs o (u : ℕ) := by
    intro u hu
    obtain ⟨v, h1, u', h2⟩ := (Finset.mem_filter.1 hu).2
    by_contra hw
    have e := hoff {(u : ℕ), n + (v : ℕ)} u hw
    rw [hA, h1] at e
    have := hmono _ {(u' : ℕ), n + (v : ℕ)} (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto) e.symm
    rw [hA, h2] at this
    exact Bool.noConfusion this
  have hRr : ∀ v ∈ forcedR A, Live (n + m) gs o (n + (v : ℕ)) := by
    intro v hv
    obtain ⟨u, h1, w, h2⟩ := (Finset.mem_filter.1 hv).2
    by_contra hw
    have e := hoff {(u : ℕ), n + (v : ℕ)} (n + v) hw
    rw [hA, h1] at e
    have := hmono _ {(u : ℕ), n + (w : ℕ)} (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto) e.symm
    rw [hA, h2] at this
    exact Bool.noConfusion this
  have hBL : BL ⊆ forcedL A := by
    intro a ha
    obtain ⟨_, b, hb, hab⟩ := Finset.mem_filter.1 ha
    obtain ⟨a', _, ha'⟩ := hK b hb
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hab, a', ha'⟩
  have hBR : BR ⊆ forcedR A := by
    intro b hb
    obtain ⟨_, a, ha, hab⟩ := Finset.mem_filter.1 hb
    obtain ⟨b', _, hb'⟩ := hR a ha
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a, hab, b', hb'⟩
  let Z0 : Finset ℕ := (forcedL A \ BL).image (fun a : Fin n => (a : ℕ)) ∪
    (forcedR A \ BR).image (fun b : Fin m => n + (b : ℕ))
  have hZ0 : ∀ i ∈ Z0, i < n + m ∧ i ∈ Z ∧ Live (n + m) gs o i := by
    intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ha
      exact ⟨by have := a.2; omega, (hZl a).2 h2, hL a h1⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hb
      exact ⟨by have := b.2; omega, (hZr b).2 h2, hRr b h1⟩
  have hZ0c : Z0.card = (forcedL A \ BL).card + (forcedR A \ BR).card := by
    have hdis : Disjoint ((forcedL A \ BL).image (fun a : Fin n => (a : ℕ)))
        ((forcedR A \ BR).image (fun b : Fin m => n + (b : ℕ))) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨v, _, hv⟩ := Finset.mem_image.1 h2
      have := u.2
      omega
    show (_ ∪ _ : Finset ℕ).card = _
    rw [Finset.card_union_of_disjoint hdis,
      Finset.card_image_of_injective _ (fun a b h => Fin.ext h),
      Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h))]

  have hval : ∀ (u : Fin n) (v : Fin m),
      Circuit.eval ⟨gs, o⟩ (inp (n + m) (({(u : ℕ), n + (v : ℕ)} : Finset ℕ) \ Z)) =
        (A u v && decide (u ∈ R) && decide (v ∈ K)) := by
    intro u v
    by_cases hu : u ∈ BL
    · by_cases hv : v ∈ BR
      · have hu' := (Finset.mem_filter.1 hu).1
        have hv' := (Finset.mem_filter.1 hv).1
        rw [show ({(u : ℕ), n + (v : ℕ)} : Finset ℕ) \ Z = {(u : ℕ), n + (v : ℕ)} from by
          rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
          intro i hi
          rcases Finset.mem_insert.1 hi with rfl | hi
          · rw [hZl]; exact fun h => h hu
          · rw [Finset.mem_singleton.1 hi, hZr]; exact fun h => h hv, hA]
        simp [hu', hv']
      ·
        have hu' := (Finset.mem_filter.1 hu).1
        obtain ⟨b, hb, hab⟩ := hR u hu'
        have e1 : (A u v && decide (u ∈ R) && decide (v ∈ K)) = false := by
          by_contra hne
          simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hne
          exact hv (Finset.mem_filter.2 ⟨hne.2, u, hne.1.2, hne.1.1⟩)
        rw [e1]
        by_contra hne
        rw [Bool.not_eq_false] at hne
        have := hmono _ {(u : ℕ), n + (b : ℕ)} (fun i hi => by
          obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
          rcases Finset.mem_insert.1 h1 with rfl | h1
          · simp
          · rw [Finset.mem_singleton.1 h1] at h2; exact absurd ((hZr v).2 hv) h2) hne
        rw [hA, hab] at this
        exact Bool.noConfusion this
    ·
      have e1 : (A u v && decide (u ∈ R) && decide (v ∈ K)) = false := by
        by_contra hne
        simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hne
        exact hu (Finset.mem_filter.2 ⟨hne.1.2, v, hne.2, hne.1.1⟩)
      rw [e1]
      by_contra hne
      rw [Bool.not_eq_false] at hne
      obtain ⟨b, hb, a, hab⟩ : ∃ b : Fin m, (n + (v : ℕ) ∉ Z → b = v) ∧ ∃ a : Fin n, A a b = false := by
        by_cases hv : v ∈ BR
        · obtain ⟨a, _, ha⟩ := hK v (Finset.mem_filter.1 hv).1
          exact ⟨v, fun _ => rfl, a, ha⟩
        · obtain ⟨a, _, ha⟩ := hK v0 hv0
          exact ⟨v0, fun h => absurd ((hZr v).2 hv) h, a, ha⟩
      have := hmono _ {(a : ℕ), n + (b : ℕ)} (fun i hi => by
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
        rcases Finset.mem_insert.1 h1 with rfl | h1
        · exact absurd ((hZl u).2 hu) h2
        · rw [Finset.mem_singleton.1 h1] at h2 ⊢
          rw [hb h2]; simp) hne
      rw [hA, hab] at this
      exact Bool.noConfusion this
  obtain ⟨D, hD1, hD2, hD3⟩ := kill (n + m) Z gs hgs o Z0 hZ0 {(u0 : ℕ), n + (v0 : ℕ)}
    (by rw [hval]; simp [h0, hu0, hv0])
  refine ⟨D.size, ⟨D, hD1, le_rfl, fun u v => ?_⟩, ?_⟩
  · rw [oneEach_eq, hD3, hval]
  · have c1 := Finset.card_sdiff_add_card_eq_card hBL
    have c2 := Finset.card_sdiff_add_card_eq_card hBR
    have hs' : gs.length ≤ s := hs
    have e1 : (Finset.univ.filter (fun a : Fin n => ∃ b : Fin m, A a b = true ∧
      ∃ a' : Fin n, A a' b = false)).card = (forcedL A).card := by unfold forcedL; congr
    have e2 : (Finset.univ.filter (fun b : Fin m => ∃ a : Fin n, A a b = true ∧
      ∃ b' : Fin m, A a b' = false)).card = (forcedR A).card := by unfold forcedR; congr
    have e3 : (R.filter (fun a => ∃ b ∈ K, A a b = true)).card = BL.card := by congr
    have e4 : (K.filter (fun b => ∃ a ∈ R, A a b = true)).card = BR.card := by congr
    rw [e1, e2]
    omega

end B8.RepInduced

namespace B8
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xffffffffffffffff) 64) 0xffffffffffffffff
def bigNat_1 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1) 64) 0x0) 64) 0x0
def bigNat_2 : Nat := 0x0
def bigNat_3 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1111111111111111) 64) 0x1111111111111111) 64) 0xff000ff000ff000f) 64) 0xf000ff000ff000ff
def bigNat_4 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2222222222222222) 64) 0x2222222222222222) 64) 0xff000ff000ff0) 64) 0xff000ff000ff00
def bigNat_5 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xcccccccccccccccc) 64) 0xcccccccccccccccc) 64) 0xf0000f0000f000) 64) 0xf0000f0000f0000
def bigNat_6 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1111111111111111) 64) 0x1111111111111111) 64) 0xf0f00f0f00f0f0) 64) 0xf0f00f0f00f0f00
def bigNat_7 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x4444444444444444) 64) 0x4444444444444444) 64) 0xf0f00f0f00f0f00) 64) 0xf0f00f0f00f0f00f
def bigNat_8 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xaaaaaaaaaaaaaaaa) 64) 0xaaaaaaaaaaaaaaaa) 64) 0xf0000f0000f0000f) 64) 0xf0000f0000f0
def bigNat_9 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x6d16d16d16d16d16) 64) 0xd16d16d16d16d16d) 64) 0x16d16d16d16d16d1) 64) 0x6d16d16d16d16d16) 64) 0xd16d16d16d16d16d) 64) 0x16d16d16d16d16d1) 64) 0x2492496db4924922) 64) 0x492496db49249224) 64) 0x92496db492492249) 64) 0x2496db4924922492) 64) 0x496db49249224924) 64) 0x96db492492249249
def bigNat_10 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x6586586586586586) 64) 0x5865865865865865) 64) 0x8658658658658658) 64) 0x6586586586586586) 64) 0x5865865865865865) 64) 0x8658658658658658) 64) 0x6db2490002490006) 64) 0xdb2490002490006d) 64) 0xb2490002490006db) 64) 0x2490002490006db2) 64) 0x490002490006db24) 64) 0x90002490006db249
def CNQ : ℕ := 4
def CNP : ℕ := 5
def NPQ : ℕ := 20
def FULLP : ℕ := 0xfffff
def ROWM : ℕ := 0x11111
def SHR : List ℕ := [0, 1, 2, 3]
def SHC : List ℕ := [0, 4, 8, 12, 16]
def rowsU (y : ℕ) : ℕ := Nat.lor (Nat.shiftRight y 0) (Nat.lor (Nat.shiftRight y 1) (Nat.lor (Nat.shiftRight y 2) (Nat.lor (Nat.shiftRight y 3) (0))))
def rowsF (y : ℕ) : ℕ := Nat.lor (Nat.shiftLeft y 0) (Nat.lor (Nat.shiftLeft y 1) (Nat.lor (Nat.shiftLeft y 2) (Nat.lor (Nat.shiftLeft y 3) (0))))
def colsU (y : ℕ) : ℕ := Nat.lor (Nat.shiftRight y 0) (Nat.lor (Nat.shiftRight y 4) (Nat.lor (Nat.shiftRight y 8) (Nat.lor (Nat.shiftRight y 12) (Nat.lor (Nat.shiftRight y 16) (0)))))
def colsF (y : ℕ) : ℕ := Nat.lor (Nat.shiftLeft y 0) (Nat.lor (Nat.shiftLeft y 4) (Nat.lor (Nat.shiftLeft y 8) (Nat.lor (Nat.shiftLeft y 12) (Nat.lor (Nat.shiftLeft y 16) (0)))))

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 256
def ops (x y : W) : List W := [x &&& y, x ||| y]

def sep (x : W) : BitVec 128 := x.setWidth 128 &&& ~~~((x >>> 128).setWidth 128)
def cuts (ws : List W) : BitVec 128 := ws.foldr (fun w v => sep w ||| v) 0
def target : W := (0 : BitVec 128) ++ (-1 : BitVec 128)

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 128) (w : W) : Prop :=
  w.getLsbD i.val = true ∧ w.getLsbD (128 + i.val) = false

theorem ops_differs (i : Fin 128) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl
  · simp only [BitVec.getLsbD_and, Bool.and_eq_true, Bool.and_eq_false_iff] at hd
    obtain ⟨⟨ha, hb⟩, hf⟩ := hd
    rcases hf with hf | hf
    · exact .inl ⟨ha, hf⟩
    · exact .inr ⟨hb, hf⟩
  · simp only [BitVec.getLsbD_or, Bool.or_eq_true, Bool.or_eq_false_iff] at hd
    obtain ⟨ht, hfa, hfb⟩ := hd
    rcases ht with ht | ht
    · exact .inl ⟨ht, hfa⟩
    · exact .inr ⟨ht, hfb⟩

theorem sep_spec (a : W) (i : Fin 128) : (sep a).getLsbD i.val = true ↔ differs i a := by
  have hi : i.val < 128 := i.isLt
  simp [sep, differs, hi, Nat.add_comm]

theorem cuts_spec (ws : List W) (i : Fin 128) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih, sep_spec]
    simp

theorem negOneAll : (-1 : BitVec 128) = BitVec.allOnes 128 := by decide +kernel

theorem cuts_full {g : W} (hg : g = target) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by subst hg; unfold differs; decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  rw [negOneAll]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

noncomputable section Fast

def M60 : ℕ := bigNat_0
def P60 : ℕ := bigNat_1

def nsep (x : ℕ) : ℕ :=
  Nat.land (Nat.mod x P60) (Nat.sub M60 (Nat.mod (Nat.shiftRight x 128) P60))

def ncuts (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep w) ih) ws

def len (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

def nisGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun w t _ => List.rec (motive := fun _ => Bool)
      (Nat.beq w M60) (fun _ _ _ => false) t) ws

def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w

def revK (xs : List ℕ) (acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc))
    xs acc

def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)

def orB (x y : Bool) : Bool := Bool.rec y true x

def one0 (next : List ℕ → Bool) (base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  Bool.rec false
    (frc w (fun w2 => revK mid post (fun m => revK pre m (fun r =>
      insK w2 r (fun c => call next c)))))
    (Nat.beq (Nat.lor (nsep w) base) M60)

def pair0 (next : List ℕ → Bool) (a b _sa _sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (one0 next base pre mid post (Nat.land a b))
    (one0 next base pre mid post (Nat.lor a b))

def oneG (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    Bool :=
  frc w (fun w2 => Bool.rec false (revK mid post (fun m => revK pre m (fun r =>
    orB (Bool.rec false (insK w2 r (fun c => call next c))
      (Nat.beq (Nat.lor (nsep w2) base) M60))
    (orB (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => call next c)))
      (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sa) M60))
    (orB (Bool.rec false (insK b r (fun r1 => insK w2 r1 (fun c => call next c)))
      (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sb) M60))
      (Bool.rec false
        (insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => call next c))))
        (Nat.ble 2 extra)))))))
    (orB (Nat.beq (Nat.lor (nsep w2) base) M60)
      (orB (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sa) M60)
        (orB (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sb) M60) (Nat.ble 2 extra)))))

def pairG (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (oneG next extra a b sa sb base pre mid post (Nat.land a b))
    (oneG next extra a b sa sb base pre mid post (Nat.lor a b))

def innerAux (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (a sa : ℕ)
    (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep b))) true
        (P a b sa (nsep b) (Nat.lor (Nat.lor preCut midCut) (ncuts post)) pre mid post))
    rest mid midCut

def outerAux (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (ws pre : List ℕ)
    (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep a))) true
        (innerAux P a (nsep a) pre preCut rest [] 0))
    ws pre preCut

noncomputable section ClassFast

theorem frcC_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by
  cases w <;> rfl

def frcN (w : ℕ) (k : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (k Nat.zero) (fun m _ => k (Nat.succ m)) w

theorem frcN_eq (w : ℕ) (k : ℕ → ℕ) : frcN w k = k w := by
  cases w <;> rfl

theorem orBC_eq (x y : Bool) : orB x y = (x || y) := by
  cases x <;> rfl

def mixP (nq i j : ℕ) : ℕ := (i / nq) * nq + j % nq

theorem mixP_lt {nq np i : ℕ} (j : ℕ) (hq : 0 < nq) (hi : i < np * nq) : mixP nq i j < np * nq := by
  unfold mixP
  have h1 : i / nq < np := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
  have h2 : j % nq < nq := Nat.mod_lt _ hq
  have h3 : (i / nq + 1) * nq ≤ np * nq := Nat.mul_le_mul_right _ h1
  rw [Nat.add_mul, Nat.one_mul] at h3
  omega

def andB (x y : Bool) : Bool := Bool.rec false y x

theorem andB_eq (x y : Bool) : andB x y = (x && y) := by cases x <;> rfl

theorem tb_land (a b q : ℕ) : (Nat.land a b).testBit q = (a.testBit q && b.testBit q) :=
  Nat.testBit_and a b q

theorem tb_lor (a b q : ℕ) : (Nat.lor a b).testBit q = (a.testBit q || b.testBit q) :=
  Nat.testBit_or a b q

theorem tb_xor (a b q : ℕ) : (Nat.xor a b).testBit q = Bool.xor (a.testBit q) (b.testBit q) :=
  Nat.testBit_xor a b q

def subM (h c : ℕ) : Bool := Nat.beq (Nat.land h c) h

theorem subM_true (h c : ℕ) (H : ∀ q, h.testBit q = true → c.testBit q = true) :
    subM h c = true := by
  unfold subM
  have e : Nat.land h c = h := by
    apply Nat.eq_of_testBit_eq
    intro q
    rw [tb_land]
    cases hh : h.testBit q
    · rfl
    · rw [H q hh]
      rfl
  rw [e]
  exact Nat.beq_refl h

theorem disj_true (a h : ℕ) (H : ∀ q, a.testBit q = true → h.testBit q = true → False) :
    Nat.beq (Nat.land a h) 0 = true := by
  have e : Nat.land a h = 0 := by
    apply Nat.eq_of_testBit_eq
    intro q
    rw [tb_land, Nat.zero_testBit]
    cases ha : a.testBit q
    · rfl
    · cases hh : h.testBit q
      · rfl
      · exact (H q ha hh).elim
  rw [e]
  rfl

def orShR (y : ℕ) (l : List ℕ) : ℕ := l.foldr (fun s acc => Nat.lor (Nat.shiftRight y s) acc) 0

def orShL (y : ℕ) (l : List ℕ) : ℕ := l.foldr (fun s acc => Nat.lor (Nat.shiftLeft y s) acc) 0

theorem orShR_tb (y q : ℕ) : ∀ l : List ℕ, (orShR y l).testBit q = true →
    ∃ s ∈ l, y.testBit (s + q) = true := by
  intro l
  induction l with
  | nil =>
    intro h
    rw [show orShR y [] = 0 from rfl, Nat.zero_testBit] at h
    exact Bool.noConfusion h
  | cons s l ih =>
    intro h
    rw [show orShR y (s :: l) = Nat.lor (Nat.shiftRight y s) (orShR y l) from rfl, tb_lor,
      Bool.or_eq_true] at h
    rcases h with h | h
    · refine ⟨s, List.mem_cons_self, ?_⟩
      rw [← Nat.testBit_shiftRight]
      exact h
    · obtain ⟨s2, h1, h2⟩ := ih h
      exact ⟨s2, List.mem_cons_of_mem _ h1, h2⟩

theorem orShL_tb (y q : ℕ) : ∀ l : List ℕ, (orShL y l).testBit q = true →
    ∃ s ∈ l, s ≤ q ∧ y.testBit (q - s) = true := by
  intro l
  induction l with
  | nil =>
    intro h
    rw [show orShL y [] = 0 from rfl, Nat.zero_testBit] at h
    exact Bool.noConfusion h
  | cons s l ih =>
    intro h
    rw [show orShL y (s :: l) = Nat.lor (Nat.shiftLeft y s) (orShL y l) from rfl, tb_lor,
      Bool.or_eq_true] at h
    rcases h with h | h
    · have h2 : (y <<< s).testBit q = true := h
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h2
      exact ⟨s, List.mem_cons_self, h2.1, h2.2⟩
    · obtain ⟨s2, h1, h2, h3⟩ := ih h
      exact ⟨s2, List.mem_cons_of_mem _ h1, h2, h3⟩

theorem cnq_pos : 0 < CNQ := by decide

theorem npq_eq : NPQ = CNP * CNQ := by decide

theorem npq_le : NPQ ≤ 128 := by decide

theorem shr_lt : ∀ s ∈ SHR, s < CNQ := by decide

theorem shc_dvd : ∀ s ∈ SHC, CNQ ∣ s := by decide

theorem rowsU_eq (y : ℕ) : rowsU y = orShR y SHR := rfl

theorem rowsF_eq (y : ℕ) : rowsF y = orShL y SHR := rfl

theorem colsU_eq (y : ℕ) : colsU y = orShR y SHC := rfl

theorem colsF_eq (y : ℕ) : colsF y = orShL y SHC := rfl

theorem full_eq : FULLP = 2 ^ NPQ - 1 := by decide +kernel

theorem rowm_ok : ∀ q, q < NPQ → ROWM.testBit q = true → q % CNQ = 0 := by decide +kernel

theorem rowm_le : ROWM ≤ FULLP := by decide +kernel

theorem rowm_tb (q : ℕ) (h : ROWM.testBit q = true) : q % CNQ = 0 := by
  by_cases hq : q < NPQ
  · exact rowm_ok q hq h
  · have h0 := rowm_le
    rw [full_eq] at h0
    have hp : 0 < 2 ^ NPQ := Nat.two_pow_pos NPQ
    have h1 : ROWM < 2 ^ NPQ := by omega
    have h2 : ROWM < 2 ^ q :=
      Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow h2] at h
    exact Bool.noConfusion h

theorem full_tb (q : ℕ) : FULLP.testBit q = decide (q < NPQ) := by
  rw [full_eq, Nat.testBit_two_pow_sub_one]

def hull (x : ℕ) : ℕ :=
  frcN x (fun y => frcN (Nat.land (rowsU y) ROWM) (fun r => frcN (colsU y) (fun c =>
    Nat.land (rowsF r) (colsF c))))

theorem div_help {n q t t2 : ℕ} (hn : 0 < n) (ht : t ≤ q) (h0 : (q - t) % n = 0) (h1 : t < n)
    (h2 : t2 < n) : (q - t + t2) / n = q / n := by
  obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero h0
  have e1 : q - t + t2 = n * r + t2 := by rw [hr]
  have e2 : q = n * r + t := by omega
  rw [e1, e2, Nat.mul_add_div hn, Nat.mul_add_div hn, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2]

theorem mod_help {n q u u2 : ℕ} (hu : u ≤ q) (hd : n ∣ u) (hd2 : n ∣ u2) :
    (q - u + u2) % n = q % n := by
  obtain ⟨a, rfl⟩ := hd
  obtain ⟨b, rfl⟩ := hd2
  have e : q = (q - n * a) + n * a := by omega
  rw [Nat.add_mul_mod_self_left]
  conv_rhs => rw [e, Nat.add_mul_mod_self_left]

theorem hull_tb (x q : ℕ) (h : (hull x).testBit q = true) :
    ∃ i i', x.testBit i = true ∧ x.testBit i' = true ∧ q = mixP CNQ i i' := by
  unfold hull at h
  rw [frcN_eq, frcN_eq, frcN_eq, tb_land, Bool.and_eq_true] at h
  obtain ⟨hr, hc⟩ := h
  rw [rowsF_eq] at hr
  obtain ⟨t, ht, htq, hb⟩ := orShL_tb _ _ _ hr
  rw [tb_land, Bool.and_eq_true] at hb
  obtain ⟨hb1, hb2⟩ := hb
  have hmod := rowm_tb _ hb2
  rw [rowsU_eq] at hb1
  obtain ⟨t2, ht2, hx1⟩ := orShR_tb _ _ _ hb1
  rw [colsF_eq] at hc
  obtain ⟨u, hu, huq, hc1⟩ := orShL_tb _ _ _ hc
  rw [colsU_eq] at hc1
  obtain ⟨u2, hu2, hx2⟩ := orShR_tb _ _ _ hc1
  refine ⟨t2 + (q - t), u2 + (q - u), hx1, hx2, ?_⟩
  have e1 : (t2 + (q - t)) / CNQ = q / CNQ := by
    rw [Nat.add_comm]
    exact div_help cnq_pos htq hmod (shr_lt t ht) (shr_lt t2 ht2)
  have e2 : (u2 + (q - u)) % CNQ = q % CNQ := by
    rw [Nat.add_comm]
    exact mod_help huq (shc_dvd u hu) (shc_dvd u2 hu2)
  unfold mixP
  rw [e1, e2]
  exact (Nat.div_add_mod' q CNQ).symm

def tw (l : List ℕ) : ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ t => t)
    (fun a _ ih o t => frcN (Nat.lor o a) (fun o2 => ih o2 (Nat.lor t (Nat.land o a)))) l

theorem tw_cons (a : ℕ) (l : List ℕ) (o t : ℕ) :
    tw (a :: l) o t = tw l (Nat.lor o a) (Nat.lor t (Nat.land o a)) := by
  have e : tw (a :: l) o t =
      frcN (Nat.lor o a) (fun o2 => tw l o2 (Nat.lor t (Nat.land o a))) := rfl
  rw [e, frcN_eq]

theorem tw_spec (q : ℕ) : ∀ (as : List ℕ) (o t : ℕ), (tw as o t).testBit q = false →
    t.testBit q = false ∧ (o.testBit q = true → ∀ a ∈ as, a.testBit q = false) ∧
    as.Pairwise (fun a b => ¬ (a.testBit q = true ∧ b.testBit q = true)) := by
  intro as
  induction as with
  | nil => intro o t h; exact ⟨h, fun _ a ha => by simp at ha, List.Pairwise.nil⟩
  | cons a l ih =>
    intro o t h
    rw [tw_cons] at h
    obtain ⟨h1, h2, h3⟩ := ih (Nat.lor o a) (Nat.lor t (Nat.land o a)) h
    rw [tb_lor, Bool.or_eq_false_iff, tb_land] at h1
    refine ⟨h1.1, ?_, ?_⟩
    · intro ho b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have h4 := h1.2
        rw [ho] at h4
        simpa using h4
      · exact h2 (by rw [tb_lor, ho]; rfl) b hb
    · refine List.pairwise_cons.mpr ⟨?_, h3⟩
      intro b hb hab
      have h4 := h2 (by rw [tb_lor, hab.1]; simp) b hb
      rw [h4] at hab
      exact Bool.noConfusion hab.2

def spN (w : ℕ) : ℕ := Nat.land (nsep w) FULLP

def priv (t a : ℕ) : ℕ := hull (Nat.land a (Nat.xor t FULLP))

def tightL (t : ℕ) (as : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun a _ ih acc => frc (priv t a) (fun p =>
      andB (subM p a) (andB (Nat.beq (Nat.land acc p) 0)
        (frc (Nat.lor acc p) (fun acc2 => ih acc2))))) as

theorem tightL_cons (t a : ℕ) (l : List ℕ) (acc : ℕ) :
    tightL t (a :: l) acc = (subM (priv t a) a && (Nat.beq (Nat.land acc (priv t a)) 0 &&
      tightL t l (Nat.lor acc (priv t a)))) := by
  have e : tightL t (a :: l) acc = frc (priv t a) (fun p =>
      andB (subM p a) (andB (Nat.beq (Nat.land acc p) 0)
        (frc (Nat.lor acc p) (fun acc2 => tightL t l acc2)))) := rfl
  rw [e, frcC_eq, andB_eq, andB_eq, frcC_eq]

def sepK (wn : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [])
    (fun w _ ih k => frc (spN w) (fun a => ih (fun l => k (a :: l)))) wn k

theorem sepK_eq (wn : List ℕ) : ∀ k : List ℕ → Bool, sepK wn k = k (wn.map spN) := by
  induction wn with
  | nil => intro k; rfl
  | cons w l ih =>
    intro k
    have e : sepK (w :: l) k = frc (spN w) (fun a => sepK l (fun l2 => k (a :: l2))) := rfl
    rw [e, frcC_eq, ih]
    rfl

def prvK (t : ℕ) (as : List ℕ) (k : List (ℕ × ℕ) → Bool) : Bool :=
  List.rec (motive := fun _ => (List (ℕ × ℕ) → Bool) → Bool) (fun k => k [])
    (fun a _ ih k => frc (priv t a) (fun p => ih (fun l => k ((p, a) :: l)))) as k

theorem prvK_eq (t : ℕ) (as : List ℕ) : ∀ k : List (ℕ × ℕ) → Bool,
    prvK t as k = k (as.map (fun a => (priv t a, a))) := by
  induction as with
  | nil => intro k; rfl
  | cons a l ih =>
    intro k
    have e : prvK t (a :: l) k =
        frc (priv t a) (fun p => prvK t l (fun l2 => k ((p, a) :: l2))) := rfl
    rw [e, frcC_eq, ih]
    rfl

def okA (pa : List (ℕ × ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun it _ ih => andB (subM it.1 it.2) ih) pa

theorem okA_true : ∀ pa : List (ℕ × ℕ),
    (∀ it ∈ pa, ∀ q, it.1.testBit q = true → it.2.testBit q = true) → okA pa = true := by
  intro pa
  induction pa with
  | nil => intro _; rfl
  | cons it l ih =>
    intro h
    have e : okA (it :: l) = andB (subM it.1 it.2) (okA l) := rfl
    rw [e, andB_eq, subM_true _ _ (h it List.mem_cons_self),
      ih (fun it2 h2 => h it2 (List.mem_cons_of_mem _ h2))]
    rfl

def twF (pa : List (ℕ × ℕ)) : ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ t => t)
    (fun it _ ih o t => frcN (Nat.lor o it.1) (fun o2 => ih o2 (Nat.lor t (Nat.land o it.1)))) pa

theorem twF_eq : ∀ (pa : List (ℕ × ℕ)) (o t : ℕ), twF pa o t = tw (pa.map Prod.fst) o t := by
  intro pa
  induction pa with
  | nil => intro o t; rfl
  | cons it l ih =>
    intro o t
    have e : twF (it :: l) o t =
        frcN (Nat.lor o it.1) (fun o2 => twF l o2 (Nat.lor t (Nat.land o it.1))) := rfl
    rw [e, frcN_eq, ih, List.map_cons, tw_cons]

def itemsOf (t2 : ℕ) (pa : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ)) []
    (fun it _ ih => Bool.rec (it :: ih) ih (Nat.beq (Nat.land it.1 t2) 0)) pa

def cbase (t2 : ℕ) (pa : List (ℕ × ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun it _ ih => Bool.rec ih (Nat.lor it.2 ih) (Nat.beq (Nat.land it.1 t2) 0)) pa

def itemsK (t2 : ℕ) (pa : List (ℕ × ℕ)) (k : List (ℕ × ℕ) → ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List (ℕ × ℕ) → ℕ → Bool) → Bool) (fun k => k [] 0)
    (fun it _ ih k => Bool.rec (ih (fun l b => k (it :: l) b))
      (ih (fun l b => frc (Nat.lor it.2 b) (fun b2 => k l b2)))
      (Nat.beq (Nat.land it.1 t2) 0)) pa k

theorem itemsK_eq (t2 : ℕ) (pa : List (ℕ × ℕ)) : ∀ k : List (ℕ × ℕ) → ℕ → Bool,
    itemsK t2 pa k = k (itemsOf t2 pa) (cbase t2 pa) := by
  induction pa with
  | nil => intro k; rfl
  | cons it l ih =>
    intro k
    have e : itemsK t2 (it :: l) k = Bool.rec (itemsK t2 l (fun l2 b => k (it :: l2) b))
        (itemsK t2 l (fun l2 b => frc (Nat.lor it.2 b) (fun b2 => k l2 b2)))
        (Nat.beq (Nat.land it.1 t2) 0) := rfl
    have e1 : itemsOf t2 (it :: l) = Bool.rec (it :: itemsOf t2 l) (itemsOf t2 l)
        (Nat.beq (Nat.land it.1 t2) 0) := rfl
    have e2 : cbase t2 (it :: l) = Bool.rec (cbase t2 l) (Nat.lor it.2 (cbase t2 l))
        (Nat.beq (Nat.land it.1 t2) 0) := rfl
    rw [e, e1, e2]
    cases Nat.beq (Nat.land it.1 t2) 0
    · exact ih _
    · show itemsK t2 l (fun l2 b => frc (Nat.lor it.2 b) (fun b2 => k l2 b2)) = _
      rw [ih, frcC_eq]

def fld (x i : ℕ) : ℕ := Nat.land (Nat.shiftRight x (Nat.mul NPQ i)) FULLP

def put (x i v : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft v (Nat.mul NPQ i))

theorem fld_tb (x i q : ℕ) :
    (fld x i).testBit q = (x.testBit (NPQ * i + q) && decide (q < NPQ)) := by
  unfold fld
  rw [tb_land, full_tb]
  show ((x >>> (NPQ * i)).testBit q && decide (q < NPQ)) = _
  rw [Nat.testBit_shiftRight]

theorem put_tb (x i v r : ℕ) :
    (put x i v).testBit r = (x.testBit r || (decide (NPQ * i ≤ r) && v.testBit (r - NPQ * i))) := by
  unfold put
  rw [tb_lor]
  show (x.testBit r || (v <<< (NPQ * i)).testBit r) = _
  rw [Nat.testBit_shiftLeft]

theorem fld_lt (x i q : ℕ) (h : (fld x i).testBit q = true) : q < NPQ := by
  rw [fld_tb, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem fld_zero (j q : ℕ) : (fld 0 j).testBit q = false := by
  rw [fld_tb, Nat.zero_testBit]
  rfl

theorem fld_put_same (x i v q : ℕ) (hv : ∀ r, v.testBit r = true → r < NPQ) :
    (fld (put x i v) i).testBit q = ((fld x i).testBit q || v.testBit q) := by
  rw [fld_tb, put_tb, fld_tb]
  have e : NPQ * i + q - NPQ * i = q := by omega
  have e2 : decide (NPQ * i ≤ NPQ * i + q) = true := decide_eq_true (by omega)
  rw [e, e2]
  cases h : v.testBit q
  · simp
  · have e3 : decide (q < NPQ) = true := decide_eq_true (hv q h)
    rw [e3]
    simp

theorem fld_put_ne (x i j v q : ℕ) (hv : ∀ r, v.testBit r = true → r < NPQ) (hij : j ≠ i) :
    (fld (put x i v) j).testBit q = (fld x j).testBit q := by
  rw [fld_tb, put_tb, fld_tb]
  by_cases hq : q < NPQ
  · have e : (decide (NPQ * i ≤ NPQ * j + q) && v.testBit (NPQ * j + q - NPQ * i)) = false := by
      by_cases hle : NPQ * i ≤ NPQ * j + q
      · have hb : v.testBit (NPQ * j + q - NPQ * i) = false := by
          cases hc : v.testBit (NPQ * j + q - NPQ * i)
          · rfl
          · exfalso
            have h1 := hv _ hc
            rcases Nat.lt_or_gt_of_ne hij with h2 | h2
            · have h3 : NPQ * (j + 1) ≤ NPQ * i := Nat.mul_le_mul_left _ h2
              rw [Nat.mul_add, Nat.mul_one] at h3
              omega
            · have h3 : NPQ * (i + 1) ≤ NPQ * j := Nat.mul_le_mul_left _ h2
              rw [Nat.mul_add, Nat.mul_one] at h3
              omega
        rw [hb]
        exact Bool.and_false _
      · rw [decide_eq_false hle]
        rfl
    rw [e, Bool.or_false]
  · rw [decide_eq_false hq, Bool.and_false, Bool.and_false]

theorem fld_put_mono (x i j v q : ℕ) (hv : ∀ r, v.testBit r = true → r < NPQ)
    (h : (fld x j).testBit q = true) : (fld (put x i v) j).testBit q = true := by
  by_cases hij : j = i
  · rw [hij, fld_put_same x i v q hv]
    rw [hij] at h
    rw [h]
    rfl
  · rw [fld_put_ne x i j v q hv hij]
    exact h

def chkU (bc hs cs : ℕ) (n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun _ ih i pre => frc (Nat.lor pre (fld cs i)) (fun c =>
      andB (subM (fld hs i) (Nat.lor bc c)) (ih (Nat.succ i) c))) n

theorem chkU_succ (bc hs cs n i pre : ℕ) : chkU bc hs cs (n + 1) i pre =
    (subM (fld hs i) (Nat.lor bc (Nat.lor pre (fld cs i))) &&
      chkU bc hs cs n (i + 1) (Nat.lor pre (fld cs i))) := by
  have e : chkU bc hs cs (n + 1) i pre = frc (Nat.lor pre (fld cs i)) (fun c =>
      andB (subM (fld hs i) (Nat.lor bc c)) (chkU bc hs cs n (Nat.succ i) c)) := rfl
  rw [e, frcC_eq, andB_eq]

theorem chkU_true (bc hs cs : ℕ) : ∀ (n i pre : ℕ),
    (∀ q i2, i2 < i → 1 ≤ i2 → (fld cs i2).testBit q = true → pre.testBit q = true) →
    (∀ i1 q, i ≤ i1 → i1 < i + n → (fld hs i1).testBit q = true →
      bc.testBit q = true ∨ ∃ i2, 1 ≤ i2 ∧ i2 ≤ i1 ∧ (fld cs i2).testBit q = true) →
    1 ≤ i → chkU bc hs cs n i pre = true := by
  intro n
  induction n with
  | zero => intro i pre _ _ _; rfl
  | succ n ih =>
    intro i pre hpre hcov hi
    rw [chkU_succ]
    have h1 : subM (fld hs i) (Nat.lor bc (Nat.lor pre (fld cs i))) = true := by
      apply subM_true
      intro q hq
      rw [tb_lor, tb_lor]
      rcases hcov i q (Nat.le_refl i) (by omega) hq with hb | ⟨i2, h2, h3, h4⟩
      · rw [hb]
        rfl
      · by_cases h5 : i2 = i
        · rw [h5] at h4
          rw [h4]
          simp
        · rw [hpre q i2 (by omega) h2 h4]
          simp
    have h2 : chkU bc hs cs n (i + 1) (Nat.lor pre (fld cs i)) = true := by
      apply ih
      · intro q i2 hlt h1' hb
        rw [tb_lor]
        by_cases h5 : i2 = i
        · rw [h5] at hb
          rw [hb]
          simp
        · rw [hpre q i2 (by omega) h1' hb]
          rfl
      · intro i1 q h3 h4 hb
        exact hcov i1 q (by omega) (by omega) hb
      · omega
    rw [h1, h2]
    rfl

def tryU (K bc p a : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs : ℕ) (n : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih cl => orB
      (Bool.rec false
        (frc (put us cl p) (fun us2 => frc (put hs cl (hull (Nat.lor (fld us cl) p))) (fun hs2 =>
          frc (put cs cl a) (fun cs2 => andB (chkU bc hs2 cs2 K 1 0) (cont us2 hs2 cs2)))))
        (Nat.beq (Nat.land (fld us cl) p) 0))
      (ih (Nat.succ cl))) n

theorem tryU_succ (K bc p a : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs n cl : ℕ) :
    tryU K bc p a cont us hs cs (n + 1) cl =
    ((Nat.beq (Nat.land (fld us cl) p) 0 &&
      (chkU bc (put hs cl (hull (Nat.lor (fld us cl) p))) (put cs cl a) K 1 0 &&
        cont (put us cl p) (put hs cl (hull (Nat.lor (fld us cl) p))) (put cs cl a))) ||
     tryU K bc p a cont us hs cs n (cl + 1)) := by
  have e : tryU K bc p a cont us hs cs (n + 1) cl = orB
      (Bool.rec false
        (frc (put us cl p) (fun us2 => frc (put hs cl (hull (Nat.lor (fld us cl) p))) (fun hs2 =>
          frc (put cs cl a) (fun cs2 => andB (chkU bc hs2 cs2 K 1 0) (cont us2 hs2 cs2)))))
        (Nat.beq (Nat.land (fld us cl) p) 0))
      (tryU K bc p a cont us hs cs n (Nat.succ cl)) := rfl
  rw [e, orBC_eq, frcC_eq, frcC_eq, frcC_eq, andB_eq]
  cases Nat.beq (Nat.land (fld us cl) p) 0 <;> rfl

theorem tryU_true (K bc p a : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs : ℕ) (c0 : ℕ)
    (h1 : Nat.beq (Nat.land (fld us c0) p) 0 = true)
    (h2 : chkU bc (put hs c0 (hull (Nat.lor (fld us c0) p))) (put cs c0 a) K 1 0 = true)
    (h3 : cont (put us c0 p) (put hs c0 (hull (Nat.lor (fld us c0) p))) (put cs c0 a) = true) :
    ∀ (n cl : ℕ), cl ≤ c0 → c0 < cl + n → tryU K bc p a cont us hs cs n cl = true := by
  intro n
  induction n with
  | zero => intro cl h4 h5; omega
  | succ n ih =>
    intro cl h4 h5
    rw [tryU_succ]
    by_cases h6 : cl = c0
    · rw [h6, h1, h2, h3]
      rfl
    · rw [ih (cl + 1) (by omega) (by omega)]
      exact Bool.or_true _

def orA (l : List (ℕ × ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun it _ ih => Nat.lor it.2 ih) l

def go (K base : ℕ) (l : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => true)
    (fun it rest ih us hs cs => frc (Nat.lor base (orA rest)) (fun bc =>
      tryU K bc it.1 it.2 ih us hs cs (Nat.succ K) 0)) l

theorem go_cons (K base : ℕ) (it : ℕ × ℕ) (rest : List (ℕ × ℕ)) (us hs cs : ℕ) :
    go K base (it :: rest) us hs cs =
      tryU K (Nat.lor base (orA rest)) it.1 it.2 (go K base rest) us hs cs (K + 1) 0 := by
  have e : go K base (it :: rest) us hs cs = frc (Nat.lor base (orA rest)) (fun bc =>
      tryU K bc it.1 it.2 (go K base rest) us hs cs (Nat.succ K) 0) := rfl
  rw [e, frcC_eq]

def clsK (K : ℕ) (wn : List ℕ) : Bool :=
  sepK wn (fun as => frc (tw as 0 0) (fun t =>
    Bool.rec
      (prvK t as (fun pa => andB (okA pa) (frc (twF pa 0 0) (fun t2 =>
        itemsK t2 pa (fun its base => go K base its 0 0 0)))))
      (tightL t as 0)
      (Nat.beq K 0)))

theorem clsK_zero (wn : List ℕ)
    (h : tightL (tw (wn.map spN) 0 0) (wn.map spN) 0 = true) : clsK 0 wn = true := by
  unfold clsK
  rw [sepK_eq, frcC_eq]
  exact h

theorem clsK_pos (K : ℕ) (wn : List ℕ) (hK : K ≠ 0)
    (h1 : okA ((wn.map spN).map (fun a => (priv (tw (wn.map spN) 0 0) a, a))) = true)
    (h2 : go K
      (cbase (tw (((wn.map spN).map (fun a => (priv (tw (wn.map spN) 0 0) a, a))).map Prod.fst) 0 0)
        ((wn.map spN).map (fun a => (priv (tw (wn.map spN) 0 0) a, a))))
      (itemsOf (tw (((wn.map spN).map (fun a => (priv (tw (wn.map spN) 0 0) a, a))).map Prod.fst) 0 0)
        ((wn.map spN).map (fun a => (priv (tw (wn.map spN) 0 0) a, a)))) 0 0 0 = true) :
    clsK K wn = true := by
  unfold clsK
  rw [sepK_eq, frcC_eq]
  have e : Nat.beq K 0 = false := by
    cases K with
    | zero => exact absurd rfl hK
    | succ n => rfl
  rw [e]
  show prvK _ _ _ = true
  rw [prvK_eq, andB_eq, h1, frcC_eq, twF_eq, itemsK_eq, h2]
  rfl

def clsT (k : ℕ) (ws : List ℕ) : Bool := clsK (Nat.sub (Nat.succ (Nat.succ k)) (len ws)) ws

end ClassFast

def stepF (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  Bool.rec
    (Bool.rec (outerAux (pairG next (Nat.sub (Nat.succ (Nat.succ k1)) (len ws))) ws [] 0)
      (outerAux (pair0 next) ws [] 0) (Nat.beq (len ws) (Nat.succ (Nat.succ k1))))
    true (nisGoal ws)

def nopt (k : ℕ) (ws : List ℕ) : Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool) (fun ws => nisGoal ws)
    (fun k1 ih ws => Bool.rec false (stepF k1 ih ws) (clsT k1 ws)) k ws

def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

def cutR (l : List ℕ) : ℕ := l.foldr (fun x c => Nat.lor c (nsep x)) 0

def baseOf (pre mid post : List ℕ) : ℕ := Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post)

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def opsN (a b : ℕ) : List ℕ :=
  [Nat.land a b, Nat.lor a b]

abbrev Split := List ℕ × ℕ × List ℕ × ℕ × List ℕ

def innerS (pre : List ℕ) (a : ℕ) : List ℕ → List ℕ → List Split
  | [], _ => []
  | b :: post, mid => (pre, a, mid, b, post) :: innerS pre a post (b :: mid)

def outerS : List ℕ → List ℕ → List Split
  | [], _ => []
  | a :: rest, pre => innerS pre a rest [] ++ outerS rest (a :: pre)

def kids0 (base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if Nat.beq (Nat.lor (nsep w) base) M60 = true then [ins w r] else []

def kidsG (extra a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  (if Nat.beq (Nat.lor (nsep w) base) M60 = true then [ins w r] else []) ++
  ((if Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = true then [ins w (ins a r)] else []) ++
  ((if Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = true then [ins w (ins b r)] else []) ++
   (if Nat.ble 2 extra = true then [ins w (ins a (ins b r))] else [])))

def kidsPair0 (t : Split) : List (List ℕ) :=
  (opsN t.2.1 t.2.2.2.1).flatMap (kids0 (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2))

def kidsPairG (extra : ℕ) (t : Split) : List (List ℕ) :=
  (opsN t.2.1 t.2.2.2.1).flatMap
    (kidsG extra t.2.1 t.2.2.2.1 (nsep t.2.1) (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2)
      (rOf t.1 t.2.2.1 t.2.2.2.2))

def kidsL (k1 : ℕ) (ws : List ℕ) : List (List ℕ) :=
  if Nat.beq (len ws) (Nat.succ (Nat.succ k1)) = true then (outerS ws []).flatMap kidsPair0
  else (outerS ws []).flatMap (kidsPairG (Nat.sub (Nat.succ (Nat.succ k1)) (len ws)))

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by
  cases w <;> rfl

theorem revK_eq (xs : List ℕ) : ∀ (acc : List ℕ) (k : List ℕ → Bool),
    revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro acc k; rfl
  | cons x xs ih =>
    intro acc k
    have e : revK (x :: xs) acc k = revK xs (x :: acc) k := rfl
    rw [e, ih]
    simp

theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k : List ℕ → Bool, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : insK w (x :: xs) k =
        Bool.rec (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) := rfl
    rw [e, brec, ih]
    by_cases h : Nat.ble w x = true <;> simp [ins, h]

theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call
  cases next c <;> rfl

theorem orB_eq (x y : Bool) : orB x y = (x || y) := by
  cases x <;> rfl

theorem one0_eq (next : List ℕ → Bool) (base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    one0 next base pre mid post w = (kids0 base (rOf pre mid post) w).any next := by
  unfold one0 kids0 rOf
  rw [brec]
  generalize Nat.beq (Nat.lor (nsep w) base) M60 = c
  cases c <;> simp [frc_eq, revK_eq, insK_eq, call_eq]

theorem oneG_eq (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ)
    (w : ℕ) :
    oneG next extra a b sa sb base pre mid post w =
      (kidsG extra a b sa sb base (rOf pre mid post) w).any next := by
  unfold oneG kidsG rOf
  simp only [frc_eq, revK_eq, insK_eq, call_eq, orB_eq, brec, List.any_append]
  generalize Nat.beq (Nat.lor (nsep w) base) M60 = c1
  generalize Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = c2
  generalize Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = c3
  generalize Nat.ble 2 extra = c4
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> simp

theorem pair0_eq (next : List ℕ → Bool) (a b sa sb base : ℕ) (pre mid post : List ℕ) :
    pair0 next a b sa sb base pre mid post =
      ((opsN a b).flatMap (kids0 base (rOf pre mid post))).any next := by
  unfold pair0 opsN
  simp only [orB_eq, one0_eq, List.flatMap_cons, List.flatMap_nil, List.any_append,
    List.any_nil, Bool.or_false]

theorem pairG_eq (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) :
    pairG next extra a b sa sb base pre mid post =
      ((opsN a b).flatMap (kidsG extra a b sa sb base (rOf pre mid post))).any next := by
  unfold pairG opsN
  simp only [orB_eq, oneG_eq, List.flatMap_cons, List.flatMap_nil, List.any_append,
    List.any_nil, Bool.or_false]

def HP (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (t : Split) : Bool :=
  P t.2.1 t.2.2.2.1 (nsep t.2.1) (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2)
    t.1 t.2.2.1 t.2.2.2.2

theorem innerAux_eq (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (a : ℕ)
    (pre : List ℕ) : ∀ rest mid : List ℕ,
    innerAux P a (nsep a) pre (cutR pre) rest mid (cutR mid) =
      (innerS pre a rest mid).any (HP P) := by
  intro rest
  induction rest with
  | nil => intro mid; rfl
  | cons b post ih =>
    intro mid
    have e : innerAux P a (nsep a) pre (cutR pre) (b :: post) mid (cutR mid) =
        Bool.rec (innerAux P a (nsep a) pre (cutR pre) post (b :: mid)
            (Nat.lor (cutR mid) (nsep b)))
          true (P a b (nsep a) (nsep b) (Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post))
            pre mid post) := rfl
    have c : Nat.lor (cutR mid) (nsep b) = cutR (b :: mid) := rfl
    rw [e, brec, c, ih]
    simp only [innerS, List.any_cons, HP, baseOf]
    cases P a b (nsep a) (nsep b) (Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post))
      pre mid post <;> simp

theorem outerAux_eq (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) :
    ∀ ws pre : List ℕ, outerAux P ws pre (cutR pre) = (outerS ws pre).any (HP P) := by
  intro ws
  induction ws with
  | nil => intro pre; rfl
  | cons a rest ih =>
    intro pre
    have e : outerAux P (a :: rest) pre (cutR pre) =
        Bool.rec (outerAux P rest (a :: pre) (Nat.lor (cutR pre) (nsep a))) true
          (innerAux P a (nsep a) pre (cutR pre) rest [] 0) := rfl
    have c : Nat.lor (cutR pre) (nsep a) = cutR (a :: pre) := rfl
    have z : (0 : ℕ) = cutR [] := rfl
    rw [e, brec, c, ih, z, innerAux_eq]
    simp only [outerS, List.any_append]
    cases (innerS pre a rest []).any (HP P) <;> simp

theorem HP_pair0 (next : List ℕ → Bool) :
    HP (pair0 next) = fun t => (kidsPair0 t).any next := by
  funext t
  simp only [HP, pair0_eq, kidsPair0]

theorem HP_pairG (next : List ℕ → Bool) (extra : ℕ) :
    HP (pairG next extra) = fun t => (kidsPairG extra t).any next := by
  funext t
  simp only [HP, pairG_eq, kidsPairG]

theorem stepF_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    stepF k1 next ws = (nisGoal ws || (kidsL k1 ws).any next) := by
  have z : (0 : ℕ) = cutR [] := rfl
  unfold stepF kidsL
  rw [brec, brec, z, outerAux_eq, outerAux_eq, HP_pair0, HP_pairG]
  cases nisGoal ws
  · cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;> simp [List.any_flatMap]
  · simp

theorem nopt_zero (ws : List ℕ) : nopt 0 ws = nisGoal ws := rfl

theorem nopt_succ (k : ℕ) (ws : List ℕ) :
    nopt (k + 1) ws = (clsT k ws && (nisGoal ws || (kidsL k ws).any (nopt k))) := by
  have e : nopt (k + 1) ws = Bool.rec false (stepF k (nopt k) ws) (clsT k ws) := rfl
  rw [e, ← stepF_eq]
  cases clsT k ws <;> rfl

end Fast

noncomputable section Bridge

theorem beq_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := h ▸ Nat.beq_refl a

theorem negOne60 : (-1 : BitVec 128).toNat = M60 := by decide +kernel

theorem p60_eq : P60 = 2 ^ 128 := by decide +kernel

theorem m60_eq : M60 = P60 - 1 := by decide +kernel

theorem nsep_toNat (w : W) : nsep w.toNat = (sep w).toNat := by
  simp only [nsep, sep, BitVec.toNat_and, BitVec.toNat_not, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, ← p60_eq, ← m60_eq]
  rfl

theorem ncuts_cons (w : ℕ) (ws : List ℕ) : ncuts (w :: ws) = Nat.lor (nsep w) (ncuts ws) := rfl

theorem cuts_cons (a : W) (l : List W) : cuts (a :: l) = sep a ||| cuts l := rfl

theorem ncuts_map (l : List W) : ncuts (l.map BitVec.toNat) = (cuts l).toNat := by
  induction l with
  | nil => decide +kernel
  | cons a l ih =>
    rw [List.map_cons, ncuts_cons, cuts_cons, BitVec.toNat_or, ih, nsep_toNat]
    rfl

theorem ncuts_append (l1 l2 : List ℕ) : ncuts (l1 ++ l2) = Nat.lor (ncuts l1) (ncuts l2) := by
  induction l1 with
  | nil =>
    have e : ncuts ([] : List ℕ) = 0 := rfl
    rw [List.nil_append, e]
    exact (Nat.zero_or _).symm
  | cons a l ih =>
    rw [List.cons_append, ncuts_cons, ih, ncuts_cons]
    exact (Nat.or_assoc _ _ _).symm

theorem cutR_eq (l : List ℕ) : cutR l = ncuts l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : cutR (a :: l) = Nat.lor (cutR l) (nsep a) := rfl
    rw [e, ih, ncuts_cons]
    exact Nat.or_comm _ _

theorem ncuts_reverse (l : List ℕ) : ncuts l.reverse = ncuts l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e1 : ncuts [a] = nsep a ||| 0 := rfl
    have e2 : ncuts (a :: l) = nsep a ||| ncuts l := rfl
    rw [List.reverse_cons, ncuts_append, ih, e1, e2]
    change (ncuts l ||| (nsep a ||| 0)) = (nsep a ||| ncuts l)
    rw [Nat.or_zero, Nat.or_comm]

theorem baseOf_map (xs ys zs : List W) :
    baseOf (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse (zs.map BitVec.toNat) =
      (cuts (xs ++ (ys ++ zs))).toNat := by
  rw [← ncuts_map, List.map_append, List.map_append, ncuts_append, ncuts_append]
  unfold baseOf
  rw [cutR_eq, cutR_eq, ncuts_reverse, ncuts_reverse]
  exact Nat.or_assoc _ _ _

theorem opsN_map (a b : W) : opsN a.toNat b.toNat = (ops a b).map BitVec.toNat := by
  simp only [opsN, ops, List.map_cons, List.map_nil, BitVec.toNat_and, BitVec.toNat_or]
  rfl

theorem len_eq (l : List ℕ) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : len (a :: l) = Nat.succ (len l) := rfl
    rw [e, ih]
    rfl

def insW (w : W) : List W → List W
  | [] => [w]
  | x :: xs => if Nat.ble w.toNat x.toNat = true then w :: x :: xs else x :: insW w xs

theorem insW_map (w : W) (l : List W) :
    (insW w l).map BitVec.toNat = ins w.toNat (l.map BitVec.toNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [insW, ins, List.map_cons]
    split_ifs
    · rfl
    · rw [List.map_cons, ih]

theorem insW_perm (w : W) (l : List W) : (insW w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [insW]
    split_ifs
    · exact .refl _
    · exact (ih.cons x).trans (.swap _ _ _)

theorem mem_innerS (pre : List ℕ) (a b : ℕ) (zs : List ℕ) : ∀ ys mid : List ℕ,
    (pre, a, ys.reverse ++ mid, b, zs) ∈ innerS pre a (ys ++ b :: zs) mid := by
  intro ys
  induction ys with
  | nil => intro mid; simp [innerS]
  | cons y ys ih =>
    intro mid
    simp only [List.cons_append, innerS, List.reverse_cons, List.append_assoc]
    exact List.mem_cons_of_mem _ (ih (y :: mid))

theorem mem_outerS (a b : ℕ) (ys zs : List ℕ) : ∀ xs pre : List ℕ,
    (xs.reverse ++ pre, a, ys.reverse, b, zs) ∈ outerS (xs ++ a :: (ys ++ b :: zs)) pre := by
  intro xs
  induction xs with
  | nil =>
    intro pre
    simp only [List.nil_append, List.reverse_nil, outerS]
    exact List.mem_append_left _ (by simpa using mem_innerS pre a b zs ys [])
  | cons x xs ih =>
    intro pre
    simp only [List.cons_append, outerS, List.reverse_cons, List.append_assoc]
    exact List.mem_append_right _ (ih (x :: pre))

theorem split_two {α : Type} {a b : α} {l : List α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    (∃ xs ys zs, l = xs ++ a :: (ys ++ b :: zs)) ∨ (∃ xs ys zs, l = xs ++ b :: (ys ++ a :: zs)) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  rcases List.mem_append.mp hb with h | h
  · obtain ⟨s1, s2, rfl⟩ := List.append_of_mem h
    exact .inr ⟨s1, s2, t, by simp⟩
  · rcases List.mem_cons.mp h with h | h
    · exact absurd h.symm hne
    · obtain ⟨t1, t2, rfl⟩ := List.append_of_mem h
      exact .inl ⟨s, t1, t2, rfl⟩

theorem nisGoal_goal {g : W} (hg : g = target) : nisGoal [g.toNat] = true := by
  subst hg
  decide +kernel

theorem mem_kids0 {base w : ℕ} {r : List ℕ} (h : Nat.beq (Nat.lor (nsep w) base) M60 = true) :
    ins w r ∈ kids0 base r w := by
  unfold kids0
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG1 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (nsep w) base) M60 = true) :
    ins w r ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_left _ ?_
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG2 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = true) :
    ins w (ins a r) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_left _ ?_)
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG3 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = true) :
    ins w (ins b r) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG4 {extra a b sa sb base w : ℕ} {r : List ℕ} (h : Nat.ble 2 extra = true) :
    ins w (ins a (ins b r)) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ?_))
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsL {k : ℕ} {wsN : List ℕ} {t : Split} {w : ℕ} {c : List ℕ}
    (ht : t ∈ outerS wsN []) (hw : w ∈ opsN t.2.1 t.2.2.2.1)
    (h0 : Nat.beq (len wsN) (Nat.succ (Nat.succ k)) = true →
      c ∈ kids0 (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2) w)
    (hG : ¬ Nat.beq (len wsN) (Nat.succ (Nat.succ k)) = true →
      c ∈ kidsG (Nat.sub (Nat.succ (Nat.succ k)) (len wsN)) t.2.1 t.2.2.2.1 (nsep t.2.1)
        (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2) w) :
    c ∈ kidsL k wsN := by
  unfold kidsL
  split_ifs with hd
  · exact List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨w, hw, h0 hd⟩⟩
  · exact List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨w, hw, hG hd⟩⟩

theorem guard1 {z : W} {r : List W} (h : cuts (z :: r) = -1) :
    Nat.beq (Nat.lor (nsep z.toNat) (cuts r).toNat) M60 = true := by
  rw [cuts_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, ← nsep_toNat, negOne60] at e
  exact beq_of_eq e

theorem guard2 {z a : W} {r : List W} (h : cuts (z :: a :: r) = -1) :
    Nat.beq (Nat.lor (Nat.lor (nsep z.toNat) (cuts r).toNat) (nsep a.toNat)) M60 = true := by
  rw [cuts_cons, cuts_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, BitVec.toNat_or, ← nsep_toNat, ← nsep_toNat, negOne60] at e
  refine beq_of_eq (Eq.trans ?_ e)
  change (nsep z.toNat ||| (cuts r).toNat ||| nsep a.toNat) =
    (nsep z.toNat ||| (nsep a.toNat ||| (cuts r).toNat))
  rw [Nat.or_assoc, Nat.or_comm (cuts r).toNat]

theorem child_of_split {g : W} (hg : g = target) {k : ℕ} {ws xs ys zs : List W}
    {a b z : W} {needed : Finset W} (hn : ws.Nodup)
    (hsplit : ws = xs ++ a :: (ys ++ b :: zs)) (hz : z ∈ basicOps a b) (hout : z ∉ ws.toFinset)
    (hs : ws.toFinset = insert a (insert b needed))
    (tail : live basicOps g k (insert z needed)) :
    ∃ cW : List W, cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset ∧
      (∀ w ∈ cW, w = z ∨ w ∈ ws) ∧
      cW.map BitVec.toNat ∈ kidsL k (ws.map BitVec.toNat) := by
  have p1 : (xs ++ a :: (ys ++ b :: zs)).Perm (a :: (xs ++ (ys ++ b :: zs))) := List.perm_middle
  have p2 : (xs ++ (ys ++ b :: zs)).Perm (b :: (xs ++ (ys ++ zs))) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_middle
  have perm : ws.Perm (a :: b :: (xs ++ (ys ++ zs))) := hsplit ▸ p1.trans (p2.cons a)
  obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hs
  have hznew : z ∉ kept := by
    intro hu
    apply hout
    rw [hs]
    exact Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
  have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
  have hl2 : live basicOps g k (z :: kept).toFinset := by
    simpa [hfin] using tail
  have hc := live_card hl2
  rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
  have hcut := cuts_full hg hl2
  have hlen2 := perm.length_eq
  simp only [List.length_cons] at hlen2
  have hmap : ws.map BitVec.toNat = xs.map BitVec.toNat ++
      a.toNat :: (ys.map BitVec.toNat ++ b.toNat :: zs.map BitVec.toNat) := by
    rw [hsplit]
    simp
  have ht := mem_outerS a.toNat b.toNat (ys.map BitVec.toNat) (zs.map BitVec.toNat)
    (xs.map BitVec.toNat) []
  rw [List.append_nil, ← hmap] at ht
  have hzN : z.toNat ∈ opsN a.toNat b.toNat := by
    rw [opsN_map]
    exact List.mem_map_of_mem (List.mem_toFinset.mp hz)
  have hr : rOf (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse
      (zs.map BitVec.toNat) = (xs ++ (ys ++ zs)).map BitVec.toNat := by
    simp [rOf]
  have hbase := baseOf_map xs ys zs
  have hlenN : len (ws.map BitVec.toNat) = ws.length := by
    rw [len_eq, List.length_map]
  have live_of (cW : List W) (hp : cW.Perm (z :: kept)) :
      cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset ∧
        (∀ w ∈ cW, w = z ∨ w ∈ ws) := by
    refine ⟨hp.nodup_iff.mpr hnd, ?_, ?_, ?_⟩
    · rw [hp.length_eq, List.length_cons]
      exact hc
    · have e : cW.toFinset = (z :: kept).toFinset := List.toFinset_eq_of_perm _ _ hp
      rw [e]
      exact hl2
    · intro w hw
      rcases List.mem_cons.mp (hp.mem_iff.mp hw) with h | h
      · exact .inl h
      · right
        apply List.mem_toFinset.mp
        rw [hs]
        exact Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr h)))
  simp only [keepChoices, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · refine ⟨insW z (xs ++ (ys ++ zs)), (live_of _ (insW_perm _ _)).1, (live_of _ (insW_perm _ _)).2.1,
      (live_of _ (insW_perm _ _)).2.2.1, (live_of _ (insW_perm _ _)).2.2.2, ?_⟩
    rw [insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro _
      simp only [hr, hbase]
      exact mem_kids0 (guard1 hcut)
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG1 (guard1 hcut)
  · have hp : (insW z (insW a (xs ++ (ys ++ zs)))).Perm (z :: a :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2.1,
      (live_of _ hp).2.2.2, ?_⟩
    rw [insW_map, insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      simp only [List.length_cons] at hc
      omega
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG2 (guard2 hcut)
  · have hp : (insW z (insW b (xs ++ (ys ++ zs)))).Perm (z :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2.1,
      (live_of _ hp).2.2.2, ?_⟩
    rw [insW_map, insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      simp only [List.length_cons] at hc
      omega
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG3 (guard2 hcut)
  · have hp : (insW z (insW a (insW b (xs ++ (ys ++ zs))))).Perm
        (z :: a :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans (((insW_perm _ _).trans ((insW_perm _ _).cons a)).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2.1,
      (live_of _ hp).2.2.2, ?_⟩
    rw [insW_map, insW_map, insW_map]
    simp only [List.length_cons] at hc
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      omega
    · intro _
      simp only [hr]
      refine mem_kidsG4 ?_
      rw [hlenN]
      apply Nat.ble_eq_true_of_le
      change 2 ≤ k + 2 - ws.length
      omega

theorem child_exists {g : W} (hg : g = target) {k : ℕ} {ws : List W}
    (hn : ws.Nodup) (hl : live basicOps g (k + 1) ws.toFinset) :
    ws = [g] ∨ ∃ cW : List W, cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset ∧
      (∀ w ∈ cW, w ∈ ws ∨ ∃ a ∈ ws, ∃ b ∈ ws, w ∈ basicOps a b) ∧
      cW.map BitVec.toNat ∈ kidsL k (ws.map BitVec.toNat) := by
  rcases first_live hl with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · exact .inl (singleton_list hn done)
  · right
    have ha' := List.mem_toFinset.mp ha
    have hb' := List.mem_toFinset.mp hb
    have key : ∀ cW : List W, (∀ w ∈ cW, w = z ∨ w ∈ ws) →
        ∀ w ∈ cW, w ∈ ws ∨ ∃ a ∈ ws, ∃ b ∈ ws, w ∈ basicOps a b := by
      intro cW h4 w hw
      rcases h4 w hw with h | h
      · right
        refine ⟨a, ha', b, hb', ?_⟩
        rw [h]
        exact hz
      · exact .inl h
    rcases split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab with
      ⟨xs, ys, zs, e⟩ | ⟨xs, ys, zs, e⟩
    · obtain ⟨cW, h1, h2, h3, h4, h5⟩ := child_of_split hg hn e hz hout hs tail
      exact ⟨cW, h1, h2, h3, key cW h4, h5⟩
    · obtain ⟨cW, h1, h2, h3, h4, h5⟩ := child_of_split hg hn e (ops_swap a b ▸ hz) hout
        (by rw [hs, Finset.insert_comm]) tail
      exact ⟨cW, h1, h2, h3, key cW h4, h5⟩

section ClassInv

def Dn (i : ℕ) (w : W) : Prop := w.getLsbD i = true ∧ w.getLsbD (128 + i) = false

def Grid (nq npq : ℕ) (w : W) : Prop :=
  ∀ i j, i < npq → j < npq →
    w.getLsbD (mixP nq i j) = w.getLsbD i ∧ w.getLsbD (128 + mixP nq i j) = w.getLsbD (128 + j)

theorem grid_ops {nq npq : ℕ} {a b z : W} (ha : Grid nq npq a) (hb : Grid nq npq b)
    (hz : z ∈ basicOps a b) : Grid nq npq z := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  intro i j hi hj
  obtain ⟨a1, a2⟩ := ha i j hi hj
  obtain ⟨b1, b2⟩ := hb i j hi hj
  rcases hz with rfl | rfl
  · simp only [BitVec.getLsbD_and, a1, a2, b1, b2, and_self]
  · simp only [BitVec.getLsbD_or, a1, a2, b1, b2, and_self]

theorem grid_dn {nq npq : ℕ} {w : W} (hG : Grid nq npq w) {i j : ℕ} (hi : i < npq) (hj : j < npq)
    (h1 : Dn i w) (h2 : Dn j w) : Dn (mixP nq i j) w := by
  obtain ⟨g1, g2⟩ := hG i j hi hj
  exact ⟨g1.trans h1.1, g2.trans h2.2⟩

structure KS (nq npq : ℕ) (s : Finset W) (j : ℕ) (own : ℕ → W) (env : W → ℕ → Prop) (c : W → ℕ)
    (Pi : ℕ → ℕ → Prop) : Prop where
  ow : ∀ i, i < npq → own i ∈ s ∧ env (own i) i
  eR : ∀ x ∈ s, ∀ i i', env x i → env x i' → env x (mixP nq i i')
  eP : ∀ x ∈ s, ∀ i, env x i → i < npq ∧ Dn i x
  s1 : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → c x = c y → ∀ i, env x i → env y i → False
  s2 : ∀ x ∈ s, 1 ≤ c x → ∀ i, env x i → Pi (c x) i
  pR : ∀ n i i', Pi n i → Pi n i' → Pi n (mixP nq i i')
  s3 : ∀ n i, 1 ≤ n → Pi n i → ∃ y ∈ s, 1 ≤ c y ∧ c y ≤ n ∧ Dn i y
  lab : ∀ x ∈ s, c x ≤ j

theorem ks_done {nq np : ℕ} (hq : 0 < nq) {g : W} (hG : Grid nq (np * nq) g)
    (hd : ∀ i, i < np * nq → Dn i g) :
    KS nq (np * nq) {g} 0 (fun _ => g) (fun _ i => i < np * nq ∧ Dn i g) (fun _ => 0)
      (fun _ _ => False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact ⟨Finset.mem_singleton_self g, hi, hd i hi⟩
  · intro x _ i i' h1 h2
    exact ⟨mixP_lt i' hq h1.1, grid_dn hG h1.1 h2.1 h1.2 h2.2⟩
  · intro x hx i h
    rw [Finset.mem_singleton.mp hx]
    exact h
  · intro x hx y hy hxy
    exact absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hxy
  · intro x _ h
    simp at h
  · intro n i i' h
    exact h.elim
  · intro n i _ h
    exact h.elim
  · intro x _
    exact Nat.le_refl 0

def shiftL (c : W → ℕ) (x y : W) : ℕ := if y = x then 1 else if c y = 0 then 0 else c y + 1

theorem shiftL_self (c : W → ℕ) (x : W) : shiftL c x x = 1 := by
  unfold shiftL
  simp only [↓reduceIte]

theorem shiftL_ne (c : W → ℕ) (x y : W) (h : y ≠ x) :
    (c y = 0 ∧ shiftL c x y = 0) ∨ (1 ≤ c y ∧ shiftL c x y = c y + 1) := by
  unfold shiftL
  simp only [h, ↓reduceIte]
  by_cases h0 : c y = 0
  · simp only [h0, ↓reduceIte]
    exact Or.inl ⟨trivial, trivial⟩
  · simp only [h0, ↓reduceIte]
    exact Or.inr ⟨by omega, trivial⟩

theorem KS.promote {nq np : ℕ} (hq : 0 < nq) {s : Finset W} {j : ℕ} {own : ℕ → W}
    {env : W → ℕ → Prop} {c : W → ℕ} {Pi : ℕ → ℕ → Prop} (h : KS nq (np * nq) s j own env c Pi)
    (x : W) (hxs : x ∈ s) (hG : Grid nq (np * nq) x) :
    KS nq (np * nq) s (j + 1) own
      (fun y i => (y = x ∧ i < np * nq ∧ Dn i x) ∨ (y ≠ x ∧ env y i)) (shiftL c x)
      (fun n i => (n = 1 ∧ i < np * nq ∧ Dn i x) ∨ (2 ≤ n ∧ Pi (n - 1) i)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨h1, h2⟩ := h.ow i hi
    refine ⟨h1, ?_⟩
    by_cases hx : own i = x
    · exact Or.inl ⟨hx, hi, hx ▸ (h.eP _ h1 i h2).2⟩
    · exact Or.inr ⟨hx, h2⟩
  · intro y hy i i' h1 h2
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩ <;> rcases h2 with ⟨hx', h2⟩ | ⟨hx', h2⟩
    · exact Or.inl ⟨hx, mixP_lt i' hq h1.1, grid_dn hG h1.1 h2.1 h1.2 h2.2⟩
    · exact absurd hx hx'
    · exact absurd hx' hx
    · exact Or.inr ⟨hx, h.eR y hy i i' h1 h2⟩
  · intro y hy i h1
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩
    · rw [hx]
      exact h1
    · exact h.eP y hy i h1
  · intro y hy z hz hyz hc i h1 h2
    by_cases hyx : y = x
    · have hzx : z ≠ x := fun hh => hyz (hyx.trans hh.symm)
      rw [hyx, shiftL_self] at hc
      rcases shiftL_ne c x z hzx with ⟨_, h3⟩ | ⟨_, h3⟩ <;> omega
    · by_cases hzx : z = x
      · rw [hzx, shiftL_self] at hc
        rcases shiftL_ne c x y hyx with ⟨_, h3⟩ | ⟨_, h3⟩ <;> omega
      · have hcc : c y = c z := by
          rcases shiftL_ne c x y hyx with ⟨_, h3⟩ | ⟨_, h3⟩ <;>
            rcases shiftL_ne c x z hzx with ⟨_, h4⟩ | ⟨_, h4⟩ <;> omega
        rcases h1 with ⟨hx, _⟩ | ⟨_, h1⟩
        · exact hyx hx
        · rcases h2 with ⟨hx, _⟩ | ⟨_, h2⟩
          · exact hzx hx
          · exact h.s1 y hy z hz hyz hcc i h1 h2
  · intro y hy hc i h1
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩
    · rw [hx, shiftL_self]
      exact Or.inl ⟨rfl, h1⟩
    · rcases shiftL_ne c x y hx with ⟨_, h3⟩ | ⟨h4, h3⟩
      · omega
      · rw [h3]
        refine Or.inr ⟨by omega, ?_⟩
        rw [Nat.add_sub_cancel]
        exact h.s2 y hy h4 i h1
  · intro n i i' h1 h2
    rcases h1 with ⟨hn, h1⟩ | ⟨hn, h1⟩ <;> rcases h2 with ⟨hn', h2⟩ | ⟨hn', h2⟩
    · exact Or.inl ⟨hn, mixP_lt i' hq h1.1, grid_dn hG h1.1 h2.1 h1.2 h2.2⟩
    · omega
    · omega
    · exact Or.inr ⟨hn, h.pR _ i i' h1 h2⟩
  · intro n i hn h1
    rcases h1 with ⟨hn1, h1⟩ | ⟨hn2, h1⟩
    · exact ⟨x, hxs, by rw [shiftL_self], by rw [shiftL_self]; omega, h1.2⟩
    · obtain ⟨y, hy, h3, h4, h5⟩ := h.s3 (n - 1) i (by omega) h1
      by_cases hyx : y = x
      · exact ⟨y, hy, by rw [hyx, shiftL_self], by rw [hyx, shiftL_self]; omega, h5⟩
      · rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩
        · omega
        · exact ⟨y, hy, by omega, by omega, h5⟩
  · intro y hy
    have := h.lab y hy
    by_cases hyx : y = x
    · rw [hyx, shiftL_self]
      omega
    · rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩ <;> omega

def Prom (npq : ℕ) (env : W → ℕ → Prop) (c : W → ℕ) (w x : W) : Prop :=
  (∀ i, i < npq → Dn i x → env x i) ∧ 1 ≤ c x ∧ (1 ≤ c w → c x ≤ c w)

theorem prom_self (npq : ℕ) (env : W → ℕ → Prop) (c : W → ℕ) (w x : W) :
    Prom npq (fun y i => (y = x ∧ i < npq ∧ Dn i x) ∨ (y ≠ x ∧ env y i)) (shiftL c x) w x := by
  refine ⟨fun i hi h => Or.inl ⟨rfl, hi, h⟩, by rw [shiftL_self], fun h => by
    rw [shiftL_self]
    exact h⟩

theorem prom_other (npq : ℕ) (env : W → ℕ → Prop) (c : W → ℕ) (w x y : W) (hyx : y ≠ x)
    (hwx : w ≠ x) (h : Prom npq env c w y) :
    Prom npq (fun y i => (y = x ∧ i < npq ∧ Dn i x) ∨ (y ≠ x ∧ env y i)) (shiftL c x) w y := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i hi hp => Or.inr ⟨hyx, h1 i hi hp⟩, ?_, ?_⟩
  · rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩ <;> omega
  · intro hw
    rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩ <;>
      rcases shiftL_ne c x w hwx with ⟨_, h7⟩ | ⟨_, h7⟩ <;> omega

theorem ks_prom {nq np : ℕ} (hq : 0 < nq) {s' : Finset W} {j : ℕ} {own : ℕ → W}
    {env : W → ℕ → Prop} {c : W → ℕ} {Pi : ℕ → ℕ → Prop} (hK : KS nq (np * nq) s' j own env c Pi)
    (u v w : W) (hvw : v ≠ w) (huv : u ≠ v) (hGu : Grid nq (np * nq) u)
    (hGv : Grid nq (np * nq) v) :
    ∃ (j2 : ℕ) (env2 : W → ℕ → Prop) (c2 : W → ℕ) (Pi2 : ℕ → ℕ → Prop),
      KS nq (np * nq) s' j2 own env2 c2 Pi2 ∧
      j2 = j + ((if u ∈ s' then 1 else 0) + (if v ∈ s' then 1 else 0)) ∧
      (u ∈ s' → Prom (np * nq) env2 c2 w u) ∧ (v ∈ s' → Prom (np * nq) env2 c2 w v) := by
  by_cases hu : u ∈ s' <;> by_cases hv : v ∈ s'
  · exact ⟨_, _, _, _, (hK.promote hq u hu hGu).promote hq v hv hGv,
      by simp only [hu, hv, ↓reduceIte],
      fun _ => prom_other _ _ _ w v u huv (Ne.symm hvw) (prom_self _ env c w u),
      fun _ => prom_self _ _ _ w v⟩
  · exact ⟨_, _, _, _, hK.promote hq u hu hGu, by simp only [hu, hv, ↓reduceIte],
      fun _ => prom_self _ env c w u, fun h => absurd h hv⟩
  · exact ⟨_, _, _, _, hK.promote hq v hv hGv, by simp only [hu, hv, ↓reduceIte, Nat.zero_add],
      fun h => absurd h hu, fun _ => prom_self _ env c w v⟩
  · exact ⟨j, env, c, Pi, hK, by simp only [hu, hv, ↓reduceIte, Nat.add_zero],
      fun h => absurd h hu, fun h => absurd h hv⟩

theorem KS.step {nq npq : ℕ} {D D' : Finset W} {j : ℕ} {own : ℕ → W} {env : W → ℕ → Prop}
    {c : W → ℕ} {Pi : ℕ → ℕ → Prop} (h : KS nq npq D' j own env c Pi) (u v w : W)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (hwD : w ∉ D) (hw : w ∈ D')
    (hD' : ∀ x ∈ D', x ≠ w → x ∈ D) (cc : ℕ → Bool)
    (hcu : ∀ i, Dn i w → cc i = true → Dn i u)
    (hcv : ∀ i, Dn i w → cc i = false → Dn i v)
    (hcr : ∀ (b : Bool) (i i' : ℕ), i < npq → i' < npq → cc i = b → cc i' = b →
      cc (mixP nq i i') = b)
    (hku : u ∈ D' → Prom npq env c w u) (hkv : v ∈ D' → Prom npq env c w v) :
    ∃ (own2 : ℕ → W) (env2 : W → ℕ → Prop) (c2 : W → ℕ), KS nq npq D j own2 env2 c2 Pi := by
  have hc2a : ∀ x, x ∈ D' → (if x ∈ D' then c x else c w) = c x := fun x hx => by
    simp only [hx, ↓reduceIte]
  have hc2b : ∀ x, x ∉ D' → (if x ∈ D' then c x else c w) = c w := fun x hx => by
    simp only [hx, ↓reduceIte]
  refine ⟨fun i => if own i = w then cond (cc i) u v else own i,
    fun x i => (x ∈ D' ∧ env x i) ∨
      (x ∉ D' ∧ env w i ∧ ((x = u ∧ cc i = true) ∨ (x = v ∧ cc i = false))),
    fun x => if x ∈ D' then c x else c w, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨h1, h2⟩ := h.ow i hi
    show (if own i = w then cond (cc i) u v else own i) ∈ D ∧
      (((if own i = w then cond (cc i) u v else own i) ∈ D' ∧
        env (if own i = w then cond (cc i) u v else own i) i) ∨
      ((if own i = w then cond (cc i) u v else own i) ∉ D' ∧ env w i ∧
        (((if own i = w then cond (cc i) u v else own i) = u ∧ cc i = true) ∨
         ((if own i = w then cond (cc i) u v else own i) = v ∧ cc i = false))))
    by_cases hfw : own i = w
    · simp only [hfw, ↓reduceIte]
      rw [hfw] at h2
      have hpw := (h.eP w hw i h2).2
      cases hcc : cc i
      · refine ⟨hv, ?_⟩
        by_cases hvD : v ∈ D'
        · exact Or.inl ⟨hvD, (hkv hvD).1 i hi (hcv i hpw hcc)⟩
        · exact Or.inr ⟨hvD, h2, Or.inr ⟨rfl, rfl⟩⟩
      · refine ⟨hu, ?_⟩
        by_cases huD : u ∈ D'
        · exact Or.inl ⟨huD, (hku huD).1 i hi (hcu i hpw hcc)⟩
        · exact Or.inr ⟨huD, h2, Or.inl ⟨rfl, rfl⟩⟩
    · simp only [hfw, ↓reduceIte]
      exact ⟨hD' _ h1 hfw, Or.inl ⟨h1, h2⟩⟩
  · intro x _ i i' h1 h2
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1, h1c⟩ <;> rcases h2 with ⟨hx', h2⟩ | ⟨hx', h2, h2c⟩
    · exact Or.inl ⟨hx, h.eR x hx i i' h1 h2⟩
    · exact absurd hx hx'
    · exact absurd hx' hx
    · have b1 := (h.eP w hw i h1).1
      have b2 := (h.eP w hw i' h2).1
      refine Or.inr ⟨hx, h.eR w hw i i' h1 h2, ?_⟩
      rcases h1c with ⟨hxu, hc1⟩ | ⟨hxv, hc1⟩ <;> rcases h2c with ⟨hxu', hc2⟩ | ⟨hxv', hc2⟩
      · exact Or.inl ⟨hxu, hcr true i i' b1 b2 hc1 hc2⟩
      · exact absurd (hxu.symm.trans hxv') huv
      · exact absurd (hxu'.symm.trans hxv) huv
      · exact Or.inr ⟨hxv, hcr false i i' b1 b2 hc1 hc2⟩
  · intro x _ i h1
    rcases h1 with ⟨hx, h1⟩ | ⟨_, h1, h1c⟩
    · exact h.eP x hx i h1
    · have hpw := h.eP w hw i h1
      rcases h1c with ⟨hxu, hc1⟩ | ⟨hxv, hc1⟩
      · rw [hxu]
        exact ⟨hpw.1, hcu i hpw.2 hc1⟩
      · rw [hxv]
        exact ⟨hpw.1, hcv i hpw.2 hc1⟩
  · intro x hx y hy hxy hc i h1 h2
    have hxw : x ≠ w := fun hh => hwD (hh ▸ hx)
    have hyw : y ≠ w := fun hh => hwD (hh ▸ hy)
    have hc' : (if x ∈ D' then c x else c w) = (if y ∈ D' then c y else c w) := hc
    rcases h1 with ⟨hx', h1⟩ | ⟨hx', h1, h1c⟩ <;> rcases h2 with ⟨hy', h2⟩ | ⟨hy', h2, h2c⟩
    · rw [hc2a x hx', hc2a y hy'] at hc'
      exact h.s1 x hx' y hy' hxy hc' i h1 h2
    · rw [hc2a x hx', hc2b y hy'] at hc'
      exact h.s1 x hx' w hw hxw hc' i h1 h2
    · rw [hc2b x hx', hc2a y hy'] at hc'
      exact h.s1 w hw y hy' (Ne.symm hyw) hc' i h1 h2
    · rcases h1c with ⟨hxu, hc1⟩ | ⟨hxv, hc1⟩ <;> rcases h2c with ⟨hyu, hc2⟩ | ⟨hyv, hc2⟩
      · exact hxy (hxu.trans hyu.symm)
      · rw [hc1] at hc2
        exact Bool.noConfusion hc2
      · rw [hc1] at hc2
        exact Bool.noConfusion hc2
      · exact hxy (hxv.trans hyv.symm)
  · intro x _ hc i h1
    have hc' : 1 ≤ (if x ∈ D' then c x else c w) := hc
    show Pi (if x ∈ D' then c x else c w) i
    rcases h1 with ⟨hx', h1⟩ | ⟨hx', h1, _⟩
    · rw [hc2a x hx'] at hc' ⊢
      exact h.s2 x hx' hc' i h1
    · rw [hc2b x hx'] at hc' ⊢
      exact h.s2 w hw hc' i h1
  · exact h.pR
  · intro n i hn h1
    obtain ⟨y, hy, h3, h4, h5⟩ := h.s3 n i hn h1
    show ∃ y ∈ D, 1 ≤ (if y ∈ D' then c y else c w) ∧ (if y ∈ D' then c y else c w) ≤ n ∧ Dn i y
    by_cases hyw : y = w
    · rw [hyw] at h3 h4 h5
      cases hcc : cc i
      · refine ⟨v, hv, ?_, ?_, hcv i h5 hcc⟩
        · by_cases hvD : v ∈ D'
          · rw [hc2a v hvD]
            exact (hkv hvD).2.1
          · rw [hc2b v hvD]
            exact h3
        · by_cases hvD : v ∈ D'
          · rw [hc2a v hvD]
            exact le_trans ((hkv hvD).2.2 h3) h4
          · rw [hc2b v hvD]
            exact h4
      · refine ⟨u, hu, ?_, ?_, hcu i h5 hcc⟩
        · by_cases huD : u ∈ D'
          · rw [hc2a u huD]
            exact (hku huD).2.1
          · rw [hc2b u huD]
            exact h3
        · by_cases huD : u ∈ D'
          · rw [hc2a u huD]
            exact le_trans ((hku huD).2.2 h3) h4
          · rw [hc2b u huD]
            exact h4
    · exact ⟨y, hD' y hy hyw, by rw [hc2a y hy]; exact h3, by rw [hc2a y hy]; exact h4, h5⟩
  · intro x _
    show (if x ∈ D' then c x else c w) ≤ j
    by_cases hx' : x ∈ D'
    · rw [hc2a x hx']
      exact h.lab x hx'
    · rw [hc2b x hx']
      exact h.lab w hw

theorem and_cu (a b : W) (i : ℕ) (h1 : Dn i (a &&& b))
    (h3 : (!(a.getLsbD (128 + i))) = true) : Dn i a := by
  unfold Dn at h1 ⊢
  simp only [BitVec.getLsbD_and, Bool.and_eq_true, Bool.and_eq_false_iff] at h1
  refine ⟨h1.1.1, ?_⟩
  simpa using h3

theorem and_cv (a b : W) (i : ℕ) (h1 : Dn i (a &&& b))
    (h3 : (!(a.getLsbD (128 + i))) = false) : Dn i b := by
  unfold Dn at h1 ⊢
  simp only [BitVec.getLsbD_and, Bool.and_eq_true, Bool.and_eq_false_iff] at h1
  refine ⟨h1.1.2, ?_⟩
  rcases h1.2 with h | h
  · rw [h] at h3
    exact absurd h3 (by decide)
  · exact h

theorem or_cu (a b : W) (i : ℕ) (h1 : Dn i (a ||| b)) (h3 : a.getLsbD i = true) : Dn i a := by
  unfold Dn at h1 ⊢
  simp only [BitVec.getLsbD_or, Bool.or_eq_true, Bool.or_eq_false_iff] at h1
  exact ⟨h3, h1.2.1⟩

theorem or_cv (a b : W) (i : ℕ) (h1 : Dn i (a ||| b)) (h3 : a.getLsbD i = false) : Dn i b := by
  unfold Dn at h1 ⊢
  simp only [BitVec.getLsbD_or, Bool.or_eq_true, Bool.or_eq_false_iff] at h1
  refine ⟨?_, h1.2.2⟩
  rcases h1.1 with h | h
  · rw [h] at h3
    exact absurd h3 (by decide)
  · exact h

theorem live_ks {nq np : ℕ} (hq : 0 < nq) {g : W} (hd : ∀ i, i < np * nq → Dn i g) :
    ∀ (k : ℕ) (s : Finset W), live basicOps g k s → (∀ w ∈ s, Grid nq (np * nq) w) →
      ∃ (j : ℕ) (own : ℕ → W) (env : W → ℕ → Prop) (c : W → ℕ) (Pi : ℕ → ℕ → Prop),
        KS nq (np * nq) s j own env c Pi ∧ j + s.card ≤ k + 1 := by
  intro k
  induction k with
  | zero =>
    intro s h hG
    change s = {g} at h
    subst h
    exact ⟨0, _, _, _, _, ks_done hq (hG g (Finset.mem_singleton_self g)) hd, by simp⟩
  | succ k ih =>
    intro s h hG
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · obtain ⟨j, own, env, c, Pi, hK, hj⟩ := ih s skip hG
      exact ⟨j, own, env, c, Pi, hK, by omega⟩
    · have hza : z ≠ a := fun e => hout (by simp [e])
      have hzb : z ≠ b := fun e => hout (by simp [e])
      have hGa := hG a (by simp)
      have hGb := hG b (by simp)
      have hG' : ∀ w ∈ insert z rest, Grid nq (np * nq) w := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact grid_ops hGa hGb hz
        · exact hG w (by simp [hw])
      obtain ⟨j, own, env, c, Pi, hK, hj⟩ := ih (insert z rest) tail hG'
      obtain ⟨j2, env2, c2, Pi2, hK2, hj2, hpa, hpb⟩ :=
        ks_prom hq hK a b z (Ne.symm hzb) hab hGa hGb
      have hD' : ∀ x ∈ insert z rest, x ≠ z → x ∈ insert a (insert b rest) := by
        intro x hx hxz
        rcases Finset.mem_insert.mp hx with h | h
        · exact absurd h hxz
        · simp [h]
      have hfin : ∃ (own2 : ℕ → W) (env3 : W → ℕ → Prop) (c3 : W → ℕ),
          KS nq (np * nq) (insert a (insert b rest)) j2 own2 env3 c3 Pi2 := by
        simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl
        · exact hK2.step a b (a &&& b) ha hb hab hout (Finset.mem_insert_self _ _) hD'
            (fun i => !(a.getLsbD (128 + i)))
            (fun i h1 h3 => and_cu a b i h1 h3)
            (fun i h1 h3 => and_cv a b i h1 h3)
            (fun bb i i' hi hi' _ h2 => by
              show (!(a.getLsbD (128 + mixP nq i i'))) = bb
              rw [(hGa i i' hi hi').2]
              exact h2) hpa hpb
        · exact hK2.step a b (a ||| b) ha hb hab hout (Finset.mem_insert_self _ _) hD'
            (fun i => a.getLsbD i)
            (fun i h1 h3 => or_cu a b i h1 h3)
            (fun i h1 h3 => or_cv a b i h1 h3)
            (fun bb i i' hi hi' h1 _ => by
              show a.getLsbD (mixP nq i i') = bb
              rw [(hGa i i' hi hi').1]
              exact h1) hpa hpb
      obtain ⟨own2, env3, c3, hK3⟩ := hfin
      refine ⟨j2, own2, env3, c3, Pi2, hK3, ?_⟩
      have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      rw [Finset.card_insert_of_notMem hzr] at hj
      have ham : a ∈ insert z rest ↔ a ∈ rest := by
        rw [Finset.mem_insert]
        exact ⟨fun h => h.resolve_left (Ne.symm hza), Or.inr⟩
      have hbm : b ∈ insert z rest ↔ b ∈ rest := by
        rw [Finset.mem_insert]
        exact ⟨fun h => h.resolve_left (Ne.symm hzb), Or.inr⟩
      by_cases har : a ∈ rest <;> by_cases hbr : b ∈ rest
      · have e1 : (insert a (insert b rest)).card = rest.card := by
          rw [Finset.insert_eq_of_mem hbr, Finset.insert_eq_of_mem har]
        simp only [ham.mpr har, hbm.mpr hbr, ↓reduceIte] at hj2
        omega
      · have e1 : (insert a (insert b rest)).card = rest.card + 1 := by
          rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem har),
            Finset.card_insert_of_notMem hbr]
        simp only [ham.mpr har, mt hbm.mp hbr, ↓reduceIte] at hj2
        omega
      · have e1 : (insert a (insert b rest)).card = rest.card + 1 := by
          rw [Finset.insert_eq_of_mem hbr, Finset.card_insert_of_notMem har]
        simp only [mt ham.mp har, hbm.mpr hbr, ↓reduceIte] at hj2
        omega
      · have hab' : a ∉ insert b rest := by
          rw [Finset.mem_insert]
          exact fun h => h.elim hab har
        have e1 : (insert a (insert b rest)).card = rest.card + 2 := by
          rw [Finset.card_insert_of_notMem hab', Finset.card_insert_of_notMem hbr]
        simp only [mt ham.mp har, mt hbm.mp hbr, ↓reduceIte] at hj2
        omega

end ClassInv

section ClassSound

def spW (x : W) : ℕ := spN x.toNat

def tW (ws : List W) : ℕ := tw (ws.map spW) 0 0

def pW (ws : List W) (x : W) : ℕ := priv (tW ws) (spW x)

def gW (ws : List W) (x : W) : ℕ × ℕ := (pW ws x, spW x)

theorem sp_tb (w : W) (q : ℕ) : (spW w).testBit q = true ↔ q < NPQ ∧ Dn q w := by
  unfold spW spN
  rw [tb_land, full_tb, nsep_toNat, BitVec.testBit_toNat, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, (sep_spec w ⟨q, Nat.lt_of_lt_of_le h2 npq_le⟩).mp h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(sep_spec w ⟨q, Nat.lt_of_lt_of_le h1 npq_le⟩).mpr h2, h1⟩

theorem pw_pick {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ l : List α, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; exact absurd ha List.not_mem_nil
  | cons x l ih =>
    intro hp a ha b hb hab
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
    · exact absurd (ha.trans hb.symm) hab
    · rw [ha]
      exact h1 b hb
    · rw [hb]
      exact hs _ _ (h1 a ha)
    · exact ih h2 a ha b hb hab

theorem own_priv {ws : List W} {j : ℕ} {own : ℕ → W} {env : W → ℕ → Prop} {c : W → ℕ}
    {Pi : ℕ → ℕ → Prop} (hK : KS CNQ NPQ ws.toFinset j own env c Pi) {x : W} (hx : x ∈ ws)
    {i : ℕ} (h1 : (spW x).testBit i = true) (h2 : (tW ws).testBit i = false) : own i = x := by
  have hi := ((sp_tb x i).mp h1).1
  obtain ⟨ho1, ho2⟩ := hK.ow i hi
  have ho3 : (spW (own i)).testBit i = true := (sp_tb _ i).mpr (hK.eP _ ho1 i ho2)
  by_contra hne
  obtain ⟨-, -, hp⟩ := tw_spec i _ 0 0 h2
  rw [List.pairwise_map] at hp
  exact pw_pick (fun a b h h' => h ⟨h'.2, h'.1⟩) _ hp _ (List.mem_toFinset.mp ho1) _ hx hne
    ⟨ho3, h1⟩

theorem priv_env {ws : List W} {j : ℕ} {own : ℕ → W} {env : W → ℕ → Prop} {c : W → ℕ}
    {Pi : ℕ → ℕ → Prop} (hK : KS CNQ NPQ ws.toFinset j own env c Pi) {x : W} (hx : x ∈ ws)
    {q : ℕ} (h : (pW ws x).testBit q = true) : env x q := by
  unfold pW priv at h
  obtain ⟨i, i', h1, h2, rfl⟩ := hull_tb _ _ h
  have key : ∀ i, (Nat.land (spW x) (Nat.xor (tW ws) FULLP)).testBit i = true → env x i := by
    intro i hi
    rw [tb_land, Bool.and_eq_true, tb_xor] at hi
    obtain ⟨a1, a2⟩ := hi
    have hlt := ((sp_tb x i).mp a1).1
    rw [full_tb, decide_eq_true hlt] at a2
    have ht : (tW ws).testBit i = false := by
      cases hh : (tW ws).testBit i
      · rfl
      · rw [hh] at a2
        exact absurd a2 (by decide)
    have e := own_priv hK hx a1 ht
    have h3 := (hK.ow i hlt).2
    rw [e] at h3
    exact h3
  exact hK.eR x (List.mem_toFinset.mpr hx) i i' (key i h1) (key i' h2)

theorem priv_sp {ws : List W} {j : ℕ} {own : ℕ → W} {env : W → ℕ → Prop} {c : W → ℕ}
    {Pi : ℕ → ℕ → Prop} (hK : KS CNQ NPQ ws.toFinset j own env c Pi) {x : W} (hx : x ∈ ws)
    {q : ℕ} (h : (pW ws x).testBit q = true) : (spW x).testBit q = true :=
  (sp_tb x q).mpr (hK.eP x (List.mem_toFinset.mpr hx) q (priv_env hK hx h))

theorem priv_lt {ws : List W} {j : ℕ} {own : ℕ → W} {env : W → ℕ → Prop} {c : W → ℕ}
    {Pi : ℕ → ℕ → Prop} (hK : KS CNQ NPQ ws.toFinset j own env c Pi) {x : W} (hx : x ∈ ws)
    {q : ℕ} (h : (pW ws x).testBit q = true) : q < NPQ :=
  (hK.eP x (List.mem_toFinset.mpr hx) q (priv_env hK hx h)).1

theorem priv_disj {ws : List W} {j : ℕ} {own : ℕ → W} {env : W → ℕ → Prop} {c : W → ℕ}
    {Pi : ℕ → ℕ → Prop} (hK : KS CNQ NPQ ws.toFinset j own env c Pi) {x y : W} (hx : x ∈ ws)
    (hy : y ∈ ws) (hxy : x ≠ y) (hc : c x = c y) {q : ℕ} (h1 : (pW ws x).testBit q = true)
    (h2 : (pW ws y).testBit q = true) : False :=
  hK.s1 x (List.mem_toFinset.mpr hx) y (List.mem_toFinset.mpr hy) hxy hc q
    (priv_env hK hx h1) (priv_env hK hy h2)

theorem tight_true {ws : List W} {j : ℕ} {own : ℕ → W} {env : W → ℕ → Prop} {c : W → ℕ}
    {Pi : ℕ → ℕ → Prop} (hK : KS CNQ NPQ ws.toFinset j own env c Pi)
    (hc0 : ∀ x ∈ ws, c x = 0) :
    ∀ (l : List W) (acc : ℕ), (∀ x ∈ l, x ∈ ws) → l.Nodup →
      (∀ q, acc.testBit q = true → ∃ y ∈ ws, y ∉ l ∧ (pW ws y).testBit q = true) →
      tightL (tW ws) (l.map spW) acc = true := by
  intro l
  induction l with
  | nil => intro acc _ _ _; rfl
  | cons x l ih =>
    intro acc hsub hnd hacc
    have hx := hsub x List.mem_cons_self
    rw [List.map_cons, tightL_cons]
    have h1 : subM (priv (tW ws) (spW x)) (spW x) = true :=
      subM_true _ _ (fun q hq => priv_sp hK hx hq)
    have h2 : Nat.beq (Nat.land acc (priv (tW ws) (spW x))) 0 = true := by
      apply disj_true
      intro q ha hp
      obtain ⟨y, hy, hyl, hyq⟩ := hacc q ha
      have hne : y ≠ x := fun e => hyl (e ▸ List.mem_cons_self)
      exact priv_disj hK hy hx hne ((hc0 y hy).trans (hc0 x hx).symm) hyq hp
    have h3 : tightL (tW ws) (l.map spW) (Nat.lor acc (priv (tW ws) (spW x))) = true := by
      apply ih _ (fun z hz => hsub z (List.mem_cons_of_mem _ hz)) (List.nodup_cons.mp hnd).2
      intro q hq
      rw [tb_lor, Bool.or_eq_true] at hq
      rcases hq with hq | hq
      · obtain ⟨y, hy, hyl, hyq⟩ := hacc q hq
        exact ⟨y, hy, fun hm => hyl (List.mem_cons_of_mem _ hm), hyq⟩
      · exact ⟨x, hx, (List.nodup_cons.mp hnd).1, hq⟩
    rw [h1, h2, h3]
    rfl

theorem filter_pos {α : Type} (p : α → Bool) (x : α) (l : List α) (h : p x = true) :
    (x :: l).filter p = x :: l.filter p := by
  simp [h]

theorem filter_neg {α : Type} (p : α → Bool) (x : α) (l : List α) (h : p x = false) :
    (x :: l).filter p = l.filter p := by
  simp [h]

theorem itemsOf_map (t2 : ℕ) (f : W → ℕ × ℕ) : ∀ l : List W,
    itemsOf t2 (l.map f) = (l.filter (fun x => !(Nat.beq (Nat.land (f x).1 t2) 0))).map f := by
  intro l
  induction l with
  | nil => rfl
  | cons x l ih =>
    have e : itemsOf t2 ((x :: l).map f) = Bool.rec (f x :: itemsOf t2 (l.map f))
        (itemsOf t2 (l.map f)) (Nat.beq (Nat.land (f x).1 t2) 0) := rfl
    cases h : Nat.beq (Nat.land (f x).1 t2) 0
    · have e2 : itemsOf t2 ((x :: l).map f) = f x :: itemsOf t2 (l.map f) := by rw [e, h]
      rw [e2, ih, filter_pos (fun x => !(Nat.beq (Nat.land (f x).1 t2) 0)) x l (by
        show (!(Nat.beq (Nat.land (f x).1 t2) 0)) = true
        rw [h]
        rfl)]
      rfl
    · have e2 : itemsOf t2 ((x :: l).map f) = itemsOf t2 (l.map f) := by rw [e, h]
      rw [e2, ih, filter_neg (fun x => !(Nat.beq (Nat.land (f x).1 t2) 0)) x l (by
        show (!(Nat.beq (Nat.land (f x).1 t2) 0)) = false
        rw [h]
        rfl)]

theorem cbase_tb (t2 : ℕ) (f : W → ℕ × ℕ) : ∀ (l : List W) (x : W), x ∈ l →
    Nat.beq (Nat.land (f x).1 t2) 0 = true → ∀ q, (f x).2.testBit q = true →
    (cbase t2 (l.map f)).testBit q = true := by
  intro l
  induction l with
  | nil => intro x hx; exact absurd hx List.not_mem_nil
  | cons y l ih =>
    intro x hx hb q hq
    have e : cbase t2 ((y :: l).map f) = Bool.rec (cbase t2 (l.map f))
        (Nat.lor (f y).2 (cbase t2 (l.map f))) (Nat.beq (Nat.land (f y).1 t2) 0) := rfl
    rw [e]
    rcases List.mem_cons.mp hx with hxy | hx
    · rw [← hxy, hb]
      show (Nat.lor (f x).2 (cbase t2 (l.map f))).testBit q = true
      rw [tb_lor, hq]
      rfl
    · have h2 := ih x hx hb q hq
      cases Nat.beq (Nat.land (f y).1 t2) 0
      · exact h2
      · show (Nat.lor (f y).2 (cbase t2 (l.map f))).testBit q = true
        rw [tb_lor, h2]
        exact Bool.or_true _

theorem orA_tb (f : W → ℕ × ℕ) : ∀ (l : List W) (x : W), x ∈ l →
    ∀ q, (f x).2.testBit q = true → (orA (l.map f)).testBit q = true := by
  intro l
  induction l with
  | nil => intro x hx; exact absurd hx List.not_mem_nil
  | cons y l ih =>
    intro x hx q hq
    have e : orA ((y :: l).map f) = Nat.lor (f y).2 (orA (l.map f)) := rfl
    rw [e, tb_lor]
    rcases List.mem_cons.mp hx with hxy | hx
    · rw [← hxy, hq]
      rfl
    · rw [ih x hx q hq]
      exact Bool.or_true _

theorem go_true {ws : List W} {j : ℕ} {own : ℕ → W} {env : W → ℕ → Prop} {c : W → ℕ}
    {Pi : ℕ → ℕ → Prop} (hK : KS CNQ NPQ ws.toFinset j own env c Pi) (K base : ℕ)
    (hjK : j ≤ K) (cf : W → Prop)
    (hbase : ∀ y ∈ ws, ¬ cf y → ∀ q, (spW y).testBit q = true → base.testBit q = true) :
    ∀ (l : List W) (us hs cs : ℕ), l.Nodup → (∀ x ∈ l, x ∈ ws ∧ cf x) →
      (∀ i q, (fld us i).testBit q = true →
        ∃ y ∈ ws, y ∉ l ∧ c y = i ∧ (pW ws y).testBit q = true) →
      (∀ i q, 1 ≤ i → (fld hs i).testBit q = true → Pi i q) →
      (∀ y ∈ ws, cf y → y ∉ l → ∀ q, (spW y).testBit q = true →
        (fld cs (c y)).testBit q = true) →
      go K base (l.map (gW ws)) us hs cs = true := by
  intro l
  induction l with
  | nil => intro us hs cs _ _ _ _ _; rfl
  | cons x l ih =>
    intro us hs cs hnd hsub hU hH hC
    obtain ⟨hxl, hndl⟩ := List.nodup_cons.mp hnd
    obtain ⟨hx, hxc⟩ := hsub x List.mem_cons_self
    have hxs : x ∈ ws.toFinset := List.mem_toFinset.mpr hx
    rw [List.map_cons, go_cons]
    show tryU K (Nat.lor base (orA (l.map (gW ws)))) (pW ws x) (spW x)
      (go K base (l.map (gW ws))) us hs cs (K + 1) 0 = true
    have hpl : ∀ r, (pW ws x).testBit r = true → r < NPQ := fun r hr => priv_lt hK hx hr
    have hsl : ∀ r, (spW x).testBit r = true → r < NPQ := fun r hr => ((sp_tb x r).mp hr).1
    have hun : ∀ r, (Nat.lor (fld us (c x)) (pW ws x)).testBit r = true →
        ∃ y ∈ ws, c y = c x ∧ (pW ws y).testBit r = true := by
      intro r hr
      rw [tb_lor, Bool.or_eq_true] at hr
      rcases hr with hr | hr
      · obtain ⟨y, hy, -, hyc, hyq⟩ := hU _ _ hr
        exact ⟨y, hy, hyc, hyq⟩
      · exact ⟨x, hx, rfl, hr⟩
    have hhl : ∀ r, (hull (Nat.lor (fld us (c x)) (pW ws x))).testBit r = true → r < NPQ := by
      intro r hr
      obtain ⟨i, i', h1, -, rfl⟩ := hull_tb _ _ hr
      obtain ⟨y, hy, -, hyq⟩ := hun i h1
      have h3 := priv_lt hK hy hyq
      rw [npq_eq] at h3 ⊢
      exact mixP_lt i' cnq_pos h3
    have hH2 : ∀ i q, 1 ≤ i →
        (fld (put hs (c x) (hull (Nat.lor (fld us (c x)) (pW ws x)))) i).testBit q = true →
        Pi i q := by
      intro i q hi hq
      by_cases hic : i = c x
      · rw [hic, fld_put_same _ _ _ _ hhl, Bool.or_eq_true] at hq
        rw [hic] at hi ⊢
        rcases hq with hq | hq
        · exact hH _ _ hi hq
        · obtain ⟨i1, i2, h1, h2, rfl⟩ := hull_tb _ _ hq
          obtain ⟨y1, hy1, hc1, hq1⟩ := hun i1 h1
          obtain ⟨y2, hy2, hc2, hq2⟩ := hun i2 h2
          have p1 : Pi (c x) i1 := by
            rw [← hc1]
            exact hK.s2 y1 (List.mem_toFinset.mpr hy1) (by rw [hc1]; exact hi) i1
              (priv_env hK hy1 hq1)
          have p2 : Pi (c x) i2 := by
            rw [← hc2]
            exact hK.s2 y2 (List.mem_toFinset.mpr hy2) (by rw [hc2]; exact hi) i2
              (priv_env hK hy2 hq2)
          exact hK.pR _ i1 i2 p1 p2
      · rw [fld_put_ne _ _ _ _ _ hhl hic] at hq
        exact hH i q hi hq
    have hC2 : ∀ y ∈ ws, cf y → y ∉ l → ∀ q, (spW y).testBit q = true →
        (fld (put cs (c x) (spW x)) (c y)).testBit q = true := by
      intro y hy hcy hyl q hq
      by_cases hyx : y = x
      · rw [hyx, fld_put_same _ _ _ _ hsl]
        rw [hyx] at hq
        rw [hq]
        exact Bool.or_true _
      · exact fld_put_mono _ _ _ _ _ hsl (hC y hy hcy (fun hm => by
          rcases List.mem_cons.mp hm with h | h
          · exact hyx h
          · exact hyl h) q hq)
    have hU2 : ∀ i q, (fld (put us (c x) (pW ws x)) i).testBit q = true →
        ∃ y ∈ ws, y ∉ l ∧ c y = i ∧ (pW ws y).testBit q = true := by
      intro i q hq
      by_cases hic : i = c x
      · rw [hic, fld_put_same _ _ _ _ hpl, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · obtain ⟨y, hy, hyl, hyc, hyq⟩ := hU _ _ hq
          exact ⟨y, hy, fun hm => hyl (List.mem_cons_of_mem _ hm), hyc.trans hic.symm, hyq⟩
        · exact ⟨x, hx, hxl, hic.symm, hq⟩
      · rw [fld_put_ne _ _ _ _ _ hpl hic] at hq
        obtain ⟨y, hy, hyl, hyc, hyq⟩ := hU _ _ hq
        exact ⟨y, hy, fun hm => hyl (List.mem_cons_of_mem _ hm), hyc, hyq⟩
    have hcK : c x ≤ K := Nat.le_trans (hK.lab x hxs) hjK
    refine tryU_true K _ _ _ _ us hs cs (c x) ?_ ?_ ?_ (K + 1) 0 (Nat.zero_le _) (by omega)
    · apply disj_true
      intro q h1 h2
      obtain ⟨y, hy, hyl, hyc, hyq⟩ := hU _ _ h1
      have hne : y ≠ x := fun e => hyl (e ▸ List.mem_cons_self)
      exact priv_disj hK hy hx hne hyc hyq h2
    · apply chkU_true _ _ _ K 1 0
      · intro q i2 h1 h2
        omega
      · intro i1 q h1 h2 hq
        have hlt := fld_lt _ _ _ hq
        obtain ⟨y, hy, hy1, hy2, hyD⟩ := hK.s3 i1 q h1 (hH2 i1 q h1 hq)
        have hyw := List.mem_toFinset.mp hy
        have hsp : (spW y).testBit q = true := (sp_tb y q).mpr ⟨hlt, hyD⟩
        by_cases hcy : cf y
        · by_cases hyl : y ∈ l
          · left
            rw [tb_lor, orA_tb (gW ws) l y hyl q hsp]
            exact Bool.or_true _
          · right
            exact ⟨c y, hy1, hy2, hC2 y hyw hcy hyl q hsp⟩
        · left
          rw [tb_lor, hbase y hyw hcy q hsp]
          rfl
      · exact Nat.le_refl 1
    · exact ih _ _ _ hndl (fun z hz => hsub z (List.mem_cons_of_mem _ hz)) hU2 hH2 hC2

theorem clsK_sound {ws : List W} {j : ℕ} {own : ℕ → W} {env : W → ℕ → Prop} {c : W → ℕ}
    {Pi : ℕ → ℕ → Prop} (hn : ws.Nodup) (hK : KS CNQ NPQ ws.toFinset j own env c Pi) (K : ℕ)
    (hjK : j ≤ K) : clsK K (ws.map BitVec.toNat) = true := by
  have em : (ws.map BitVec.toNat).map spN = ws.map spW := by
    rw [List.map_map]
    rfl
  by_cases hK0 : K = 0
  · subst hK0
    apply clsK_zero
    rw [em]
    exact tight_true hK
      (fun x hx => Nat.le_zero.mp (Nat.le_trans (hK.lab x (List.mem_toFinset.mpr hx)) hjK))
      ws 0 (fun x hx => hx) hn (fun q hq => by
        rw [Nat.zero_testBit] at hq
        exact Bool.noConfusion hq)
  · have eg : (ws.map spW).map (fun a => (priv (tw (ws.map spW) 0 0) a, a)) = ws.map (gW ws) := by
      rw [List.map_map]
      rfl
    apply clsK_pos K _ hK0
    · rw [em, eg]
      apply okA_true
      intro it hit q hq
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hit
      exact priv_sp hK hx hq
    · rw [em, eg, itemsOf_map]
      generalize tw ((ws.map (gW ws)).map Prod.fst) 0 0 = t2
      refine go_true hK K _ hjK (fun x => Nat.beq (Nat.land (gW ws x).1 t2) 0 = false) ?_
        _ 0 0 0 ?_ ?_ ?_ ?_ ?_
      · intro y hy hcf q hq
        have hb : Nat.beq (Nat.land (gW ws y).1 t2) 0 = true := by
          cases h : Nat.beq (Nat.land (gW ws y).1 t2) 0
          · exact absurd h hcf
          · rfl
        exact cbase_tb t2 (gW ws) ws y hy hb q hq
      · exact hn.filter _
      · intro x hx
        obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
        refine ⟨h1, ?_⟩
        cases h : Nat.beq (Nat.land (gW ws x).1 t2) 0
        · rfl
        · rw [h] at h2
          exact absurd h2 (by decide)
      · intro i q hq
        rw [fld_zero] at hq
        exact Bool.noConfusion hq
      · intro i q _ hq
        rw [fld_zero] at hq
        exact Bool.noConfusion hq
      · intro y hy hcf hyl
        exact absurd (List.mem_filter.mpr ⟨hy, by
          show (!(Nat.beq (Nat.land (gW ws y).1 t2) 0)) = true
          rw [hcf]
          rfl⟩) hyl

def GridL (w : W) : Prop :=
  (∀ i, i < NPQ → w.getLsbD i = w.getLsbD (i / CNQ * CNQ)) ∧
  (∀ i, i < NPQ → w.getLsbD (128 + i) = w.getLsbD (128 + i % CNQ))

theorem grid_of_lin {w : W} (h : GridL w) : Grid CNQ NPQ w := by
  intro i j hi hj
  have hq := cnq_pos
  have hm : mixP CNQ i j < NPQ := by
    rw [npq_eq] at hi ⊢
    exact mixP_lt j hq hi
  have e1 : mixP CNQ i j / CNQ = i / CNQ := by
    unfold mixP
    rw [Nat.mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt (Nat.mod_lt _ hq), Nat.add_zero]
  have e2 : mixP CNQ i j % CNQ = j % CNQ := by
    unfold mixP
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_mod]
  constructor
  · rw [h.1 _ hm, e1, ← h.1 i hi]
  · rw [h.2 _ hm, e2, ← h.2 j hj]

def gridB (w : W) : Bool :=
  decide (∀ i, i < NPQ → w.getLsbD i = w.getLsbD (i / CNQ * CNQ)) &&
  decide (∀ i, i < NPQ → w.getLsbD (128 + i) = w.getLsbD (128 + i % CNQ))

theorem grid_of_b {w : W} (h : gridB w = true) : Grid CNQ NPQ w := by
  unfold gridB at h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  exact grid_of_lin h

theorem grid_all (l : List W) (h : l.all gridB = true) : ∀ w ∈ l, Grid CNQ NPQ w :=
  fun w hw => grid_of_b (List.all_eq_true.mp h w hw)

theorem clsT_true {g : W} (hg : g = target) (k : ℕ) (ws : List W) (hn : ws.Nodup)
    (hG : ∀ w ∈ ws, Grid CNQ NPQ w) (hl : live basicOps g (k + 1) ws.toFinset) :
    clsT k (ws.map BitVec.toNat) = true := by
  have h0 : ∀ i : Fin 128, differs i g := by
    subst hg
    unfold differs
    decide +kernel
  have hd : ∀ i, i < CNP * CNQ → Dn i g := by
    intro i hi
    rw [← npq_eq] at hi
    exact h0 ⟨i, Nat.lt_of_lt_of_le hi npq_le⟩
  have hG' : ∀ w ∈ ws.toFinset, Grid CNQ (CNP * CNQ) w := by
    intro w hw
    rw [← npq_eq]
    exact hG w (List.mem_toFinset.mp hw)
  obtain ⟨j, own, env, c, Pi, hK, hj⟩ := live_ks cnq_pos hd (k + 1) ws.toFinset hl hG'
  rw [List.toFinset_card_of_nodup hn] at hj
  rw [← npq_eq] at hK
  unfold clsT
  rw [len_eq, List.length_map]
  apply clsK_sound hn hK
  show j ≤ k + 2 - ws.length
  omega

end ClassSound

theorem nopt_complete {g : W} (hg : g = target) : ∀ (k : ℕ) (ws : List W),
    ws.Nodup → (∀ w ∈ ws, Grid CNQ NPQ w) → live basicOps g k ws.toFinset →
    nopt k (ws.map BitVec.toNat) = true := by
  intro k
  induction k with
  | zero =>
    intro ws hn _ h
    have e := singleton_list hn h
    rw [e]
    exact nisGoal_goal hg
  | succ k ih =>
    intro ws hn hG hl
    rw [nopt_succ, clsT_true hg k ws hn hG hl, Bool.true_and]
    rcases child_exists hg hn hl with e | ⟨cW, hcn, _, hcl, hsub, hmem⟩
    · rw [e]
      have := nisGoal_goal hg
      simp only [List.map_cons, List.map_nil, this, Bool.true_or]
    · have hG2 : ∀ w ∈ cW, Grid CNQ NPQ w := by
        intro w hw
        rcases hsub w hw with h | ⟨a, ha, b, hb, hz⟩
        · exact hG w h
        · exact grid_ops (hG a ha) (hG b hb) hz
      have := ih cW hcn hG2 hcl
      rw [Bool.or_eq_true]
      exact .inr (List.any_eq_true.mpr ⟨_, hmem, this⟩)

def rootsN (n : ℕ) (insN : List ℕ) : List (List ℕ) :=
  insN.sublists.filter (fun ws => Nat.ble ws.length (n + 1) && Nat.beq (ncuts ws) M60)

def allKids (m : ℕ) (insN : List ℕ) : List (List ℕ) := (rootsN (m + 1) insN).flatMap (kidsL m)

def isort (l : List ℕ) : List ℕ := l.foldr ins []

def sortK (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [])
    (fun x _ ih k => ih (fun s => frc x (fun x2 => insK x2 s k))) l k

theorem sortK_eq (l : List ℕ) : ∀ k : List ℕ → Bool, sortK l k = k (isort l) := by
  induction l with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : sortK (x :: xs) k = sortK xs (fun s => frc x (fun x2 => insK x2 s k)) := rfl
    rw [e, ih, frc_eq, insK_eq]
    rfl

def isortW (l : List W) : List W := l.foldr insW []

theorem isortW_map (l : List W) :
    (isortW l).map BitVec.toNat = isort (l.map BitVec.toNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have e1 : isortW (x :: xs) = insW x (isortW xs) := rfl
    have e2 : isort (x.toNat :: xs.map BitVec.toNat) =
        ins x.toNat (isort (xs.map BitVec.toNat)) := rfl
    rw [List.map_cons, e1, e2, insW_map, ih]

theorem isortW_perm (l : List W) : (isortW l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (insW_perm x (isortW xs)).trans (ih.cons x)

def dead (m : ℕ) (c : List ℕ) : Bool := sortK c (fun c2 => Bool.rec true false (nopt m c2))

theorem dead_eq (m : ℕ) (c : List ℕ) : dead m c = !nopt m (isort c) := by
  unfold dead
  rw [sortK_eq, brec]
  cases nopt m (isort c) <;> rfl

theorem refute (m : ℕ) (inputs : List W) (hnd : inputs.Nodup)
    (hgrid : ∀ w ∈ inputs, Grid CNQ NPQ w)
    (h0 : (rootsN (m + 1) (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true)
    (hk : (allKids m (inputs.map BitVec.toNat)).all (dead m) = true) :
    ∀ t, t = target → build basicOps t (m + 1) inputs.toFinset → False := by
  intro g hg hb
  classical
  obtain ⟨s, hs, hl⟩ := compress hb
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd2 : ws.Nodup := hnd.filter _
  have hl2 : live basicOps g (m + 1) ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl2
  rw [List.toFinset_card_of_nodup hnd2] at sz
  have hroot : ws.map BitVec.toNat ∈ rootsN (m + 1) (inputs.map BitVec.toNat) := by
    unfold rootsN
    refine List.mem_filter.mpr ⟨List.mem_sublists.mpr ((List.filter_sublist).map _), ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · apply Nat.ble_eq_true_of_le
      rw [List.length_map]
      exact sz
    · rw [ncuts_map, cuts_full hg hl2, negOne60]
      exact Nat.beq_refl _
  have hgw : ∀ w ∈ ws, Grid CNQ NPQ w := fun w hw => hgrid w (List.mem_filter.mp hw).1
  rcases child_exists hg hnd2 hl2 with e | ⟨cW, hcn, _, hcl, hsub, hmem⟩
  · have h1 := List.all_eq_true.mp h0 _ hroot
    rw [e] at h1
    have h2 := nisGoal_goal hg
    simp only [List.map_cons, List.map_nil, h2] at h1
    exact absurd h1 (by decide)
  · have hd := List.all_eq_true.mp hk _ (List.mem_flatMap.mpr ⟨_, hroot, hmem⟩)
    have hp := isortW_perm cW
    have e : (isortW cW).toFinset = cW.toFinset := List.toFinset_eq_of_perm _ _ hp
    have hGc : ∀ w ∈ isortW cW, Grid CNQ NPQ w := by
      intro w hw
      rcases hsub w (hp.mem_iff.mp hw) with h | ⟨a, ha, b, hb, hz⟩
      · exact hgw w h
      · exact grid_ops (hgw a ha) (hgw b hb) hz
    have run := nopt_complete hg m (isortW cW) (hp.nodup_iff.mpr hcn) hGc (e ▸ hcl)
    rw [isortW_map] at run
    rw [dead_eq, run] at hd
    exact absurd hd (by decide)

theorem all_chunk {α : Type} (p : α → Bool) (l : List α) (i n : ℕ)
    (h1 : ((l.drop i).take n).all p = true) (h2 : (l.drop (i + n)).all p = true) :
    (l.drop i).all p = true := by
  have e : (l.drop i).take n ++ l.drop (i + n) = l.drop i := by
    rw [← List.drop_drop]
    exact List.take_append_drop n (l.drop i)
  rw [← e, List.all_append, h1, h2]
  rfl

theorem all_first {α : Type} (p : α → Bool) (l : List α) (n : ℕ)
    (h1 : (l.take n).all p = true) (h2 : (l.drop n).all p = true) : l.all p = true := by
  have e : l.take n ++ l.drop n = l := List.take_append_drop n l
  rw [← e, List.all_append, h1, h2]
  rfl

theorem all_next {α : Type} (p : α → Bool) (l : List α) (i n j : ℕ) (hj : i + n = j)
    (h1 : ((l.drop i).take n).all p = true) (h2 : (l.drop j).all p = true) :
    (l.drop i).all p = true := by
  subst hj
  exact all_chunk p l i n h1 h2

end Bridge

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = BitVec.allOnes 256 ∨ z ∈ av

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (Finset.mem_insert_of_mem h))

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem or_all (x : W) : x ||| BitVec.allOnes 256 = BitVec.allOnes 256 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_or, BitVec.getElem_allOnes, Bool.or_true]

theorem all_or (x : W) : BitVec.allOnes 256 ||| x = BitVec.allOnes 256 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_or, BitVec.getElem_allOnes, Bool.true_or]

theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  rcases hx with rfl | rfl | ha
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]
    exact .inl (.inl rfl)
  · rw [BitVec.allOnes_and]
    exact .inl hy
  rcases hy with rfl | rfl | hb
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]
    exact .inl (.inl rfl)
  · rw [BitVec.and_allOnes]
    exact .inl (.inr (.inr ha))
  by_cases h : x = y
  · subst h
    rw [BitVec.and_self]
    exact .inl (.inr (.inr ha))
  · exact .inr ⟨x, ha, y, hb, h, x &&& y, by simp [basicOps, ops],
      .inr (.inr (Finset.mem_insert_self _ _))⟩

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  rcases hx with rfl | rfl | ha
  · rw [show (0 : W) ||| y = y from BitVec.zero_or]
    exact .inl hy
  · rw [all_or]
    exact .inl (.inr (.inl rfl))
  rcases hy with rfl | rfl | hb
  · rw [show x ||| (0 : W) = x from BitVec.or_zero]
    exact .inl (.inr (.inr ha))
  · rw [or_all]
    exact .inl (.inr (.inl rfl))
  by_cases h : x = y
  · subst h
    rw [BitVec.or_self]
    exact .inl (.inr (.inr ha))
  · exact .inr ⟨x, ha, y, hb, h, x ||| y, by simp [basicOps, ops],
      .inr (.inr (Finset.mem_insert_self _ _))⟩

def bit (k : Fin 256) (z : W) : Bool := z[k.val]

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem read_bit (w : List W) (i : ℕ) (k : Fin 256) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

theorem bit_zero (k : Fin 256) : (0 : W)[k.val] = false := by
  change (0#256)[k.val] = false
  simp

theorem bit_ones (k : Fin 256) : (BitVec.allOnes 256)[k.val] = true := by
  rw [BitVec.getElem_allOnes]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (BitVec.allOnes 256)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 256) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl | rfl <;>
    simp only [step, List.map_cons, List.map_nil, read_bit, List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons, List.foldr_nil, List.all_cons, List.all_nil,
      List.any_cons, List.any_nil, List.map_cons, List.map_nil, id_eq, Bool.and_true,
      Bool.or_false, bit, BitVec.getElem_and, BitVec.getElem_or, bit_zero k, bit_ones k]

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) : reachable av (action w g) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl | rfl <;> simp only [action, List.map_nil, List.map_cons,
    List.foldr_nil, List.foldr_cons,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& BitVec.allOnes 256 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inl (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k target) :
    build basicOps target gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = target := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero | ones | mem
    · exact False.elim ((by decide +kernel : target ≠ 0) zero)
    · exact False.elim ((by decide +kernel : target ≠ BitVec.allOnes 256) ones)
    · exact mem
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false =
        bit k target := by
      intro k
      simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    change build basicOps target (gs.length + 1) av
    rcases gate_reach w av hw g (hg g (by simp)) with existing | ⟨a, ha, b, hb, ne, new, op, rep⟩
    · exact Or.inl (cont av hw existing)
    · exact Or.inr ⟨a, ha, b, hb, ne, new, op,
        cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep⟩

noncomputable section Split

def no (k : ℕ) (ws : List ℕ) : Bool := Bool.rec true false (nopt k ws)

theorem no_eq (k : ℕ) (ws : List ℕ) : no k ws = !nopt k ws := by
  unfold no
  cases nopt k ws <;> rfl

theorem no_succ (k : ℕ) (ws : List ℕ) (h0 : nisGoal ws = false)
    (h : (kidsL k ws).all (no k) = true) : no (k + 1) ws = true := by
  have h2 : (kidsL k ws).any (nopt k) = false := by
    rw [List.any_eq_false]
    intro c hc
    have h1 := List.all_eq_true.mp h c hc
    rw [no_eq] at h1
    simpa using h1
  rw [no_eq, nopt_succ, h0, Bool.false_or, h2, Bool.and_false]
  rfl

theorem dead_all (m : ℕ) (l : List (List ℕ)) (h : (l.map isort).all (no m) = true) :
    l.all (dead m) = true := by
  rw [List.all_eq_true] at h ⊢
  intro c hc
  have h1 := h (isort c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
  rw [no_eq] at h1
  rw [dead_eq]
  exact h1

theorem all_one {α : Type} (p : α → Bool) (l : List α) (i : ℕ) (d : α)
    (h : p ((l.drop i).headD d) = true) : ((l.drop i).take 1).all p = true := by
  cases hl : l.drop i with
  | nil => rfl
  | cons x xs =>
    rw [hl] at h
    simpa using h

theorem all_zero {α : Type} (p : α → Bool) (l : List α) (h : (l.drop 0).all p = true) :
    l.all p = true := h

theorem all_last {α : Type} (p : α → Bool) (l : List α) (i : ℕ) (h : i = l.length) :
    (l.drop i).all p = true := by
  subst h
  simp

def frcL (ws acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc)
    (fun w _ ih acc => frc w (fun w2 => ih (w2 :: acc))) ws acc

theorem frcL_eq (ws : List ℕ) : ∀ (acc : List ℕ) (k : List ℕ → Bool),
    frcL ws acc k = k (ws.reverse ++ acc) := by
  induction ws with
  | nil => intro acc k; rfl
  | cons x xs ih =>
    intro acc k
    have e : frcL (x :: xs) acc k = frc x (fun w2 => frcL xs (w2 :: acc) k) := rfl
    rw [e, frc_eq, ih]
    simp

def frcLL (L acc : List (List ℕ)) (k : List (List ℕ) → Bool) : Bool :=
  List.rec (motive := fun _ => List (List ℕ) → Bool) (fun acc => k acc)
    (fun ws _ ih acc => frcL ws [] (fun r => revK r [] (fun ws2 => ih (ws2 :: acc)))) L acc

theorem frcLL_eq (L : List (List ℕ)) : ∀ (acc : List (List ℕ)) (k : List (List ℕ) → Bool),
    frcLL L acc k = k (L.reverse ++ acc) := by
  induction L with
  | nil => intro acc k; rfl
  | cons x xs ih =>
    intro acc k
    have e : frcLL (x :: xs) acc k =
        frcL x [] (fun r => revK r [] (fun ws2 => frcLL xs (ws2 :: acc) k)) := rfl
    rw [e, frcL_eq, revK_eq, ih]
    simp

def allB (k : ℕ) (L : List (List ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun ws _ ih => Bool.rec false ih (no k ws)) L

theorem allB_spec (k : ℕ) : ∀ L : List (List ℕ), allB k L = true → ∀ ws ∈ L, no k ws = true := by
  intro L
  induction L with
  | nil => intro _ ws hw; exact absurd hw (List.not_mem_nil)
  | cons w0 L ih =>
    intro h ws hw
    have e : allB k (w0 :: L) = Bool.rec false (allB k L) (no k w0) := rfl
    rw [e] at h
    cases hg : no k w0 with
    | false => rw [hg] at h; exact Bool.noConfusion h
    | true =>
      rw [hg] at h
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hg
      · exact ih h ws hw

def ckA (k : ℕ) (L : List (List ℕ)) : Bool := frcLL L [] (fun L2 => allB k L2)

theorem ck_all (k : ℕ) (L : List (List ℕ)) (h : ckA k L = true) : L.all (no k) = true := by
  unfold ckA at h
  rw [frcLL_eq] at h
  rw [List.all_eq_true]
  intro ws hw
  apply allB_spec k _ h
  simp only [List.append_nil, List.mem_reverse]
  exact hw

end Split

def A0 : Fin 4 → Fin 5 → Bool := (fun (u : Fin 4) (v : Fin 5) => (40415 : ℕ).testBit (5 * u.val + v.val))

def inputs : List W := [bigNat_2, bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_2, bigNat_8, bigNat_2]

def inputsNZ : List W := [bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8]

def uOf (k : Fin 256) : Fin 4 := Fin.ofNat 4 (Nat.mod (Nat.shiftRight bigNat_9 (Nat.mul 3 k.val)) 8)

def vOf (k : Fin 256) : Fin 5 := Fin.ofNat 5 (Nat.mod (Nat.shiftRight bigNat_10 (Nat.mul 3 k.val)) 8)

def graph : Fin 4 → Fin 5 → Bool := fun u v => A0 u v && decide (u ∈ ({1, 2, 3} : Finset (Fin 4))) && decide (v ∈ ({0, 1, 3} : Finset (Fin 5)))

set_option maxRecDepth 32000 in
theorem sample_inputs : ∀ k : Fin 256,
    inputs.map (bit k) = PEqualNP.Represents.oneEach (uOf k) (vOf k) := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem sample_target : ∀ k : Fin 256, graph (uOf k) (vOf k) = bit k target := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem inputs_chk : (inputs.all fun u => u == 0 || inputsNZ.contains u) = true := by
  decide +kernel

theorem inputs_sub : ∀ u ∈ inputs, u = 0 ∨ u ∈ inputsNZ := by
  intro u hu
  have h := List.all_eq_true.mp inputs_chk u hu
  simpa using h

theorem no_rep (s : ℕ) (impossible : build basicOps target s inputsNZ.toFinset → False) :
    ¬ PEqualNP.Represents.RepSizeAtMost graph s := by
  rintro ⟨C, hmono, hsize, hrep⟩
  have hg : ∀ g ∈ C.gates, legal g := by
    intro g hgm
    obtain ⟨hop, hlen⟩ := hmono g hgm
    exact ⟨by simpa using hop, hlen⟩
  have he : ∀ k : Fin 256,
      (C.gates.foldl step (inputs.map (bit k))).getD C.output false = bit k target := by
    intro k
    have h := hrep (uOf k) (vOf k)
    rw [← sample_inputs k, sample_target k] at h
    exact h
  have run := compile C.gates C.output hg inputs inputsNZ.toFinset
    (fun u hu => (inputs_sub u hu).elim (fun h => .inl h)
      (fun h => .inr (.inr (List.mem_toFinset.mpr h)))) he
  have lift : ∀ {a b : ℕ}, a ≤ b → build basicOps target a inputsNZ.toFinset →
      build basicOps target b inputsNZ.toFinset := by
    intro a b h hr
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact impossible (lift hsize run)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem roots_ok :
    (rootsN (5 + 1) (inputsNZ.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true := by
  decide +kernel

noncomputable section Row

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem top_all : ((allKids 5 (inputsNZ.map BitVec.toNat)).map isort).all (no 5) = true :=
  ck_all 5 _ (by decide +kernel)

theorem kids_ok : (allKids 5 (inputsNZ.map BitVec.toNat)).all (dead 5) = true :=
  dead_all 5 _ top_all

end Row

set_option maxRecDepth 32000 in
theorem inputs_nodup : inputsNZ.Nodup := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem inputs_gridB : inputsNZ.all gridB = true := by
  decide +kernel

theorem main : ¬ PEqualNP.Represents.RepSizeAtMost graph 6 :=
  no_rep 6 (refute 5 inputsNZ inputs_nodup (grid_all inputsNZ inputs_gridB) roots_ok kids_ok target rfl)

end B8

theorem B8 : ¬ PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (40415 : ℕ).testBit (5 * u.val + v.val)) 8 := by
  rintro ⟨C, hm, hs, hr⟩
  obtain ⟨s', h1, h2⟩ := PEqualNP.Outside.L_meta_139329.B8.RepInduced.induced 4 5 8 PEqualNP.Outside.L_meta_139329.B8.A0
    ({1, 2, 3} : Finset (Fin 4)) ({0, 1, 3} : Finset (Fin 5))
    (by decide) (by decide) (by decide) ⟨C, hm, hs, hr⟩
  have c1 : (Finset.univ.filter (fun a : Fin 4 => ∃ b : Fin 5,
      PEqualNP.Outside.L_meta_139329.B8.A0 a b = true ∧ ∃ a' : Fin 4, PEqualNP.Outside.L_meta_139329.B8.A0 a' b = false)).card = 4 := by decide
  have c2 : (Finset.univ.filter (fun b : Fin 5 => ∃ a : Fin 4,
      PEqualNP.Outside.L_meta_139329.B8.A0 a b = true ∧ ∃ b' : Fin 5, PEqualNP.Outside.L_meta_139329.B8.A0 a b' = false)).card = 4 := by decide
  have c3 : ((({1, 2, 3} : Finset (Fin 4))).filter (fun a => ∃ b ∈ ({0, 1, 3} : Finset (Fin 5)),
      PEqualNP.Outside.L_meta_139329.B8.A0 a b = true)).card = 3 := by decide
  have c4 : ((({0, 1, 3} : Finset (Fin 5))).filter (fun b => ∃ a ∈ ({1, 2, 3} : Finset (Fin 4)),
      PEqualNP.Outside.L_meta_139329.B8.A0 a b = true)).card = 3 := by decide
  rw [c1, c2, c3, c4] at h2
  obtain ⟨D, hD1, hD2, hD3⟩ := h1
  exact PEqualNP.Outside.L_meta_139329.B8.main ⟨D, hD1, by omega, hD3⟩

end PEqualNP.Outside.L_meta_139329
theorem PEqualNP.Outside.L_meta_139329 : (
  (PEqualNP.Represents.RepSizeAtMost
      (fun (u : Fin 4) (v : Fin 5) => (36319 : ℕ).testBit (5 * u.val + v.val)) 9 ∨
    PEqualNP.Represents.RepSizeAtMost
      (fun (u : Fin 4) (v : Fin 5) => (40415 : ℕ).testBit (5 * u.val + v.val)) 9) ∧
  ¬ PEqualNP.Represents.RepSizeAtMost
      (fun (u : Fin 4) (v : Fin 5) => (36319 : ℕ).testBit (5 * u.val + v.val)) 8 ∧
  ¬ PEqualNP.Represents.RepSizeAtMost
      (fun (u : Fin 4) (v : Fin 5) => (40415 : ℕ).testBit (5 * u.val + v.val)) 8
  ) :=
  ⟨Or.inl PEqualNP.Outside.L_meta_139329.W9, PEqualNP.Outside.L_meta_139329.A8,
    PEqualNP.Outside.L_meta_139329.B8⟩
