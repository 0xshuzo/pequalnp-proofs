import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.L_meta_17681.GraphSource

private def left (m : ℕ) {n : ℕ} (a : Fin n) : Fin (n + m) := Fin.castAdd m a
private def right (n : ℕ) {m : ℕ} (b : Fin m) : Fin (n + m) := Fin.natAdd n b

private lemma disjoint_lr {n m : ℕ} (a : Fin n) (b : Fin m) : left m a ≠ right n b := by
  intro h
  have h' := congrArg Fin.val h
  simp only [left, right, Fin.val_castAdd, Fin.val_natAdd] at h'
  have := a.isLt
  omega

private def graph (n m : ℕ) (E : Finset (Fin n × Fin m)) : SimpleGraph (Fin (n + m)) where
  Adj := fun u v => ∃ p ∈ E, u = left m p.1 ∧ v = right n p.2 ∨ v = left m p.1 ∧ u = right n p.2
  symm := ⟨by intro u v; rintro ⟨p, hp, h | h⟩; exact ⟨p, hp, Or.inr h⟩; exact ⟨p, hp, Or.inl h⟩⟩
  loopless := ⟨by
    intro u
    rintro ⟨p, hp, h | h⟩
    · exact disjoint_lr p.1 p.2 (h.1.symm.trans h.2)
    · exact disjoint_lr p.1 p.2 (h.1.symm.trans h.2)⟩

private def edge {n m : ℕ} (p : Fin n × Fin m) : Sym2 (Fin (n+m)) :=
  s(left m p.1, right n p.2)

private lemma edge_injective {n m : ℕ} : Function.Injective (@edge n m) := by
  intro p q h
  rcases Sym2.eq_iff.mp h with h | h
  · apply Prod.ext
    · apply Fin.ext
      simpa [left] using congrArg Fin.val h.1
    · apply Fin.ext
      have hh := congrArg Fin.val h.2
      simp [right] at hh
      omega
  · exact (disjoint_lr p.1 q.2 h.1).elim

private lemma edges (n m : ℕ) (E : Finset (Fin n × Fin m)) :
    (graph n m E).edgeSet = ↑(E.image edge) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨p, hp, h | h⟩
      · exact ⟨p, hp, by simp [edge, ← h.1, ← h.2]⟩
      · exact ⟨p, hp, by simp [edge, ← h.1, ← h.2, Sym2.eq_swap]⟩
    · rintro ⟨p, hp, he⟩
      rcases Sym2.eq_iff.mp he with h | h
      · exact ⟨p, hp, Or.inl ⟨h.1.symm, h.2.symm⟩⟩
      · exact ⟨p, hp, Or.inr ⟨h.1.symm, h.2.symm⟩⟩

end PEqualNP.Outside.L_meta_17681.GraphSource

theorem PEqualNP.Outside.L_meta_17681.GraphSource : ∀ (x1 x2 : ℕ) (x3 x4 : Finset (Fin x1 × Fin x2)), x4 ⊆ x3 → (∀ x6 ∈ x4, ∀ x8 ∈ x4, x6.1 = x8.1 → x6 = x8) → (∀ x7 ∈ x4, ∀ x9 ∈ x4, x7.2 = x9.2 → x7 = x9) → ∃ (x8 : SimpleGraph (Fin (x1 + x2))), (∀ (x9 x10 : Fin (x1 + x2)), x8.Adj x9 x10 ↔ ∃ x11 ∈ x3, x9 = Fin.castAdd x2 x11.1 ∧ x10 = Fin.natAdd x1 x11.2 ∨ x10 = Fin.castAdd x2 x11.1 ∧ x9 = Fin.natAdd x1 x11.2) ∧ x8.edgeSet.ncard = x3.card ∧ ∀ (x9 : Finset (Fin (x1 + x2))), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover x8 x9 → x4.card ≤ x9.card := by
  classical
  intro n m E M hME hleft hright
  let G := PEqualNP.Outside.L_meta_17681.GraphSource.graph n m E
  refine ⟨G, ?_, ?_, ?_⟩
  · intro u v
    rfl
  · rw [PEqualNP.Outside.L_meta_17681.GraphSource.edges, Set.ncard_coe_finset]
    exact Finset.card_image_iff.mpr PEqualNP.Outside.L_meta_17681.GraphSource.edge_injective.injOn
  · intro S hS
    let f : Fin n × Fin m → Fin (n+m) := fun p =>
      if PEqualNP.Outside.L_meta_17681.GraphSource.left m p.1 ∈ S then PEqualNP.Outside.L_meta_17681.GraphSource.left m p.1 else PEqualNP.Outside.L_meta_17681.GraphSource.right n p.2
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      have hadj : G.Adj (PEqualNP.Outside.L_meta_17681.GraphSource.left m p.1) (PEqualNP.Outside.L_meta_17681.GraphSource.right n p.2) :=
        ⟨p, hME hp, Or.inl ⟨rfl, rfl⟩⟩
      have hc := hS _ _ hadj
      dsimp [f]
      split_ifs <;> tauto
    · intro p hp q hq he
      dsimp [f] at he
      split_ifs at he with hpS hqS
      · apply hleft p hp q hq
        apply Fin.ext
        simpa [PEqualNP.Outside.L_meta_17681.GraphSource.left] using congrArg Fin.val he
      · exact (PEqualNP.Outside.L_meta_17681.GraphSource.disjoint_lr p.1 q.2 he).elim
      · exact (PEqualNP.Outside.L_meta_17681.GraphSource.disjoint_lr q.1 p.2 he.symm).elim
      · apply hright p hp q hq
        apply Fin.ext
        have hh := congrArg Fin.val he
        simp [PEqualNP.Outside.L_meta_17681.GraphSource.right] at hh
        omega

namespace PEqualNP.Outside.L_meta_17681.ForestSource

open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
open SimpleGraph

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


variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower (n : ℕ) (f : (Fin n → Bool) → Bool)
    (hdep : ∀ i : Fin n, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : n ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : ∀ i : Fin n, i ∈ S := by
    intro i
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hcard : S.card = n := by
    rw [Finset.eq_univ_of_forall hall]; simp
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS, hcard] at hc
  omega


def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat : Type := Bool ⊕ ℕ

def Stat.val (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Sum.inl false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Sum.inl false)).val (wiresFrom acc.2 y) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Sum.inl false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Sum.inl false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat)) ++ [(Sum.inl b : Stat)]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, Stat.Valid, Stat.val, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem gate_elim (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 1 := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Sum.inl false)).val (wiresFrom acc.2 (List.ofFn y))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hvalid : (acc.1.getD C.output (Sum.inl false)).Valid (n + acc.2.length) := by
    obtain ⟨y, _, _⟩ := hnc
    exact ((hinv y).2 C.output).1
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Sum.inl b ∈ ins) : ∃ c, (simplify op m ins).2 = Sum.inl c := by
  rcases hop with rfl | rfl | rfl
  · have := hand rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpAnd]
  · have := hor rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨d, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem elimStep_none (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Sum.inl false) = Sum.inl c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
  rw [hnone]; simp

def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Sum.inl false) = Sum.inl (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Sum.inl false) = Sum.inl c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Sum.inl false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2 := getD_snoc_eq _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
    (fixBit g)
  · intro h; simp [fixBit, h]
  · intro h; simp [fixBit, h]
  · exact List.mem_map.2 ⟨k, hk, hc⟩

theorem suppsFrom_append {n : ℕ} (pre post : List Gate) (L : List (Finset (Fin n))) :
    suppsFrom (pre ++ post) L = suppsFrom post (suppsFrom pre L) := by
  simp [suppsFrom, List.foldl_append]

theorem length_suppsFrom {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (suppsFrom gs L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; rfl
  | cons g gs ih =>
    intro L
    have h : suppsFrom (g :: gs) L = suppsFrom gs (L ++ [gateSupp L g]) := rfl
    rw [h, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem supp_noreadD (n : ℕ) (D : ℕ → Prop) (gs : List Gate) :
    ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, ∀ a ∈ g.inputs, ¬ D a) → (∀ j : ℕ, ¬ D j → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, ¬ D j → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (hno g List.mem_cons_self a ha) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem two_saved (n : ℕ) (gs : List Gate) (hnok : ∀ g ∈ gs, NOk g) (o : ℕ)
    (hdep : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Sum.inl false) ≠ Sum.inl c) :
    ∃ b, (elim n gs (initStats n b, [])).2.length + 2 ≤ gs.length := by
  have hon : o ≠ n := by
    intro e
    apply hout false false
    rw [e, elim_getD n n _ gs _ (by simp [initStats])]
    exact initStats_last n false
  by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
  swap
  · exfalso
    push Not at hread
    exact supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) o hon hdep
  obtain ⟨g, hg, hng⟩ := hread
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  have hgn : NOk g := hnok g hg
  have hpren : ∀ g' ∈ pre, NOk g' := fun g' h => hnok g' (List.mem_append_left _ h)
  have hpostn : ∀ g' ∈ post, NOk g' :=
    fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hsplit : ∀ b, elim n (pre ++ g :: post) (initStats n b, [])
      = elim n post (elimStep n (elim n pre (initStats n b, [])) g) :=
    fun b => by rw [elim_append, elim_cons]
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Sum.inl false) = Sum.inl b := by
    intro b
    rw [elim_getD n n _ pre _ (by simp [initStats])]
    exact initStats_last n b
  have hAl : ∀ b, (elim n pre (initStats n b, [])).1.length = n + 1 + pre.length := by
    intro b
    rw [elim_fst_len]
    simp [initStats]
  have hA2 : ∀ b, (elim n pre (initStats n b, [])).2.length ≤ 0 + pre.length :=
    fun b => elim_len n pre (initStats n b, [])
  have hB2 := fun b => elimStep_none n (elim n pre (initStats n b, [])) g hgn n hng b (hAn b)
  have hBl : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.length
      = n + 1 + pre.length + 1 := by
    intro b
    simp [elimStep, hAl b]
  have hBn : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.getD n (Sum.inl false)
      = Sum.inl b := by
    intro b
    show ((elim n pre (initStats n b, [])).1 ++ [_]).getD n _ = _
    rw [getD_snoc_ne _ _ _ _ (by rw [hAl b]; omega)]
    exact hAn b
  have hF := fun b => elim_len n post (elimStep n (elim n pre (initStats n b, [])) g)
  have hlen : (pre ++ g :: post).length = pre.length + post.length + 1 := by
    simp only [List.length_append, List.length_cons]; omega
  by_cases h1 : ∃ g' ∈ pre, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 : (elim n pre (initStats n false, [])).2.length + 1 ≤ 0 + pre.length :=
      elim_len_lt n n pre (initStats n false, []) hpren (by simp [initStats])
        ⟨false, initStats_last n false⟩ h1
    have := hF false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  by_cases h2 : ∃ g' ∈ post, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 := elim_len_lt n n post (elimStep n (elim n pre (initStats n false, [])) g) hpostn
      (by rw [hBl]; omega) ⟨false, hBn false⟩ h2
    have := hA2 false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  obtain ⟨c, hc⟩ := elimStep_const n (elim n pre (initStats n (fixBit g), [])) g hgn n hng
    (hAn (fixBit g))
  rw [hAl (fixBit g)] at hc
  refine ⟨fixBit g, ?_⟩
  by_cases h3 : ∃ g' ∈ post, (n + 1 + pre.length) ∈ g'.inputs
  · have a1 := elim_len_lt n (n + 1 + pre.length) post
      (elimStep n (elim n pre (initStats n (fixBit g), [])) g) hpostn
      (by rw [hBl]; omega) ⟨c, hc⟩ h3
    have := hA2 (fixBit g)
    have := hB2 (fixBit g)
    rw [hsplit, hlen]
    omega
  · exfalso
    have hom : o ≠ n + 1 + pre.length := by
      intro e
      apply hout (fixBit g) c
      rw [hsplit, e, elim_getD n _ _ post _ (by rw [hBl]; omega)]
      exact hc
    push Not at h1 h2 h3
    have hs : suppsFrom (pre ++ g :: post) (inputSupps (n + 1))
        = suppsFrom post (suppsFrom pre (inputSupps (n + 1))
          ++ [gateSupp (suppsFrom pre (inputSupps (n + 1))) g]) := by
      rw [suppsFrom_append]; rfl
    rw [hs] at hdep
    have hL := supp_noread n pre (inputSupps (n + 1)) h1 (inputSupps_noread n)
    have hLl : (suppsFrom pre (inputSupps (n + 1))).length = n + 1 + pre.length := by
      rw [length_suppsFrom]
      simp [inputSupps]
    refine supp_noreadD n (fun j => j = n ∨ j = n + 1 + pre.length) post _ ?_ ?_ o
      (by simp [hon, hom]) hdep
    · intro g' hg' a ha hD
      rcases hD with rfl | rfl
      · exact h2 g' hg' ha
      · exact h3 g' hg' ha
    · intro j hj
      have hj' : j ≠ n ∧ j ≠ n + 1 + pre.length := by
        constructor
        · exact fun e => hj (Or.inl e)
        · exact fun e => hj (Or.inr e)
      rw [getD_snoc_ne _ _ _ _ (by rw [hLl]; exact hj'.2)]
      exact hL j hj'.1

theorem gate_elim_two (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hl : gs.length = C.gates.length := by simp [hgs]
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hinv : ∀ (b : Bool) (y : Fin n → Bool),
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
    intro b y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      ((elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false)).val
        (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) ≠ Sum.inl c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have hsupp : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD C.output ∅ := by
    by_contra hns
    obtain ⟨x, hx⟩ := hdep
    apply hx
    have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hevg, ← hevg]
    exact hag
  obtain ⟨b, hb⟩ := two_saved n gs hnok C.output hsupp hout
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) with
  | inl c => exact absurd hst (hout b c)
  | inr j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

theorem snoc_swap (n : ℕ) (p : Fin (n + 1)) (x : Fin (n + 1) → Bool) (b : Bool) :
    (Fin.snoc (fun j : Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
        Fin (n + 1) → Bool) ∘ (Equiv.swap p (Fin.last n))
      = Function.update x p b := by
  funext j
  simp only [Function.comp_apply]
  by_cases hj : j = p
  · subst hj
    rw [Equiv.swap_apply_left, Fin.snoc_last, Function.update_self]
  · have hl : Equiv.swap p (Fin.last n) j ≠ Fin.last n := by
      intro e
      apply hj
      have := congrArg (Equiv.swap p (Fin.last n)) e
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
    obtain ⟨t, ht⟩ := Fin.exists_castSucc_eq.2 hl
    rw [← ht, Fin.snoc_castSucc, ht, Equiv.swap_apply_self, Function.update_of_ne hj]

theorem gate_elim_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∀ b : Bool, ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize (n + 1) (fun x => f (Function.update x p b)) s' := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap p (Fin.last n) with hσ
  have hg : HasCircuitSize (n + 1) (fun x => f (x ∘ σ)) s := relabel_size (⇑σ) f s h
  have hss : ∀ x : Fin (n + 1) → Bool, (x ∘ σ) ∘ σ = x := by
    intro x; funext j; simp [hσ, Equiv.swap_apply_self]
  have hsl : σ.symm (Fin.last n) = p := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_right]
  have hdep' : ∃ x : Fin (n + 1) → Bool,
      (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
        ≠ (fun x => f (x ∘ σ)) x := by
    obtain ⟨x0, hx0⟩ := hdep
    refine ⟨x0 ∘ σ, ?_⟩
    simp only
    rw [Function.update_comp_equiv, hsl, hss]
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by
      simp [hσ, Equiv.swap_apply_right]
    rw [this]
    exact hx0
  have hnc' : ∀ b : Bool, ∃ y y' : Fin n → Bool,
      (fun x => f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x => f (x ∘ σ)) (Fin.snoc y' b) := by
    intro b
    obtain ⟨x, y, hxy⟩ := hnc b
    refine ⟨fun j => x (σ j.castSucc), fun j => y (σ j.castSucc), ?_⟩
    simp only
    rw [snoc_swap, snoc_swap]
    exact hxy
  obtain ⟨b, s', hs, h'⟩ := gate_elim_two n _ s hdep' hnc' hg
  refine ⟨b, s', hs, ?_⟩
  have h'' := relabel_size (fun j : Fin n => σ j.castSucc) _ s' h'
  have e : (fun x : Fin (n + 1) → Bool =>
      (fun y : Fin n → Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
        (x ∘ fun j : Fin n => σ j.castSucc))
      = fun x => f (Function.update x p b) := by
    funext x
    simp only
    exact congrArg f (snoc_swap n p x b)
  rw [e] at h''
  exact h''

theorem fix_many {N : ℕ} (T : Finset (Fin N)) (hT : T.Nonempty) :
    ∀ (L : List (Fin N)) (f : (Fin N → Bool) → Bool), L.Nodup → (∀ p ∈ L, p ∉ T) →
    (∀ (a : Fin N → Bool) (pre post : List (Fin N)) (p : Fin N), L = pre ++ p :: post →
      ∃ x : Fin N → Bool, (∀ q ∈ pre, x q = a q) ∧ f (Function.update x p (!x p)) ≠ f x) →
    (∀ (a : Fin N → Bool), ∀ i ∈ T, ∃ x : Fin N → Bool, (∀ q ∈ L, x q = a q) ∧
      f (Function.update x i (!x i)) ≠ f x) →
    ∀ s : ℕ, HasCircuitSize N f s → T.card + 2 * L.length ≤ s + 1 := by
  obtain ⟨i0, hi0⟩ := hT
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := i0.2; omega⟩
  intro L
  induction L with
  | nil =>
    intro f _ _ _ hC s h
    have := dep_lower_set (n + 1) f T (fun i hi => by
      obtain ⟨x, _, hx⟩ := hC (fun _ => false) i hi
      exact ⟨x, hx⟩) s h
    simpa using this
  | cons p L ih =>
    intro f hnd hdis hA hC s h
    have hpL : p ∉ L := (List.nodup_cons.1 hnd).1
    have hpT : p ∉ T := hdis p List.mem_cons_self
    have hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x := by
      obtain ⟨x, _, hx⟩ := hA (fun _ => false) [] L p rfl
      exact ⟨x, hx⟩
    have hnc : ∀ b : Bool, ∃ x y : Fin (n + 1) → Bool,
        f (Function.update x p b) ≠ f (Function.update y p b) := by
      intro b
      obtain ⟨x, hxa, hx⟩ := hC (fun _ => b) i0 hi0
      have hxp : x p = b := hxa p List.mem_cons_self
      have hi0p : i0 ≠ p := fun e => hpT (e ▸ hi0)
      refine ⟨Function.update x i0 (!x i0), x, ?_⟩
      have e1 : Function.update (Function.update x i0 (!x i0)) p b
          = Function.update x i0 (!x i0) :=
        Function.update_eq_self_iff.2 (by rw [Function.update_of_ne (Ne.symm hi0p), hxp])
      have e2 : Function.update x p b = x := Function.update_eq_self_iff.2 hxp.symm
      rw [e1, e2]
      exact hx
    obtain ⟨b, s', hs, h'⟩ := gate_elim_at n f p s hdep hnc h
    have := ih (fun x => f (Function.update x p b)) (List.nodup_cons.1 hnd).2
      (fun q hq => hdis q (List.mem_cons_of_mem _ hq)) ?_ ?_ s' h'
    · simp only [List.length_cons]; omega
    · intro a pre post p' hL
      obtain ⟨x, hxa, hx⟩ := hA (Function.update a p b) (p :: pre) post p' (by rw [hL]; rfl)
      have hxp : x p = b := by
        rw [hxa p List.mem_cons_self, Function.update_self]
      have hp' : p' ≠ p := by
        intro e; apply hpL; rw [← e, hL]; simp
      refine ⟨x, fun q hq => ?_, ?_⟩
      · have hqp : q ≠ p := by
          intro e; apply hpL; rw [← e, hL]; simp [hq]
        rw [hxa q (List.mem_cons_of_mem _ hq), Function.update_of_ne hqp]
      · have e1 : Function.update (Function.update x p' (!x p')) p b
            = Function.update x p' (!x p') :=
          Function.update_eq_self_iff.2 (by rw [Function.update_of_ne (Ne.symm hp'), hxp])
        have e2 : Function.update x p b = x := Function.update_eq_self_iff.2 hxp.symm
        show f _ ≠ f _
        rw [e1, e2]
        exact hx
    · intro a i hi
      obtain ⟨x, hxa, hx⟩ := hC (Function.update a p b) i hi
      have hxp : x p = b := by
        rw [hxa p List.mem_cons_self, Function.update_self]
      have hip : i ≠ p := fun e => hpT (e ▸ hi)
      refine ⟨x, fun q hq => ?_, ?_⟩
      · have hqp : q ≠ p := fun e => hpL (e ▸ hq)
        rw [hxa q (List.mem_cons_of_mem _ hq), Function.update_of_ne hqp]
      · have e1 : Function.update (Function.update x i (!x i)) p b
            = Function.update x i (!x i) :=
          Function.update_eq_self_iff.2 (by rw [Function.update_of_ne (Ne.symm hip), hxp])
        have e2 : Function.update x p b = x := Function.update_eq_self_iff.2 hxp.symm
        show f _ ≠ f _
        rw [e1, e2]
        exact hx

theorem one_gate_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (b : Bool)
    (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize (n + 1) (fun x => f (Function.update x p b)) s := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap p (Fin.last n) with hσ
  have hg : HasCircuitSize (n + 1) (fun x => f (x ∘ σ)) (s + 1) := relabel_size (⇑σ) f _ h
  have hss : ∀ x : Fin (n + 1) → Bool, (x ∘ σ) ∘ σ = x := by
    intro x; funext j; simp [hσ, Equiv.swap_apply_self]
  have hsl : σ.symm (Fin.last n) = p := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_right]
  have hdep' : ∃ x : Fin (n + 1) → Bool,
      (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
        ≠ (fun x => f (x ∘ σ)) x := by
    obtain ⟨x0, hx0⟩ := hdep
    refine ⟨x0 ∘ σ, ?_⟩
    simp only
    rw [Function.update_comp_equiv, hsl, hss]
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by
      simp [hσ, Equiv.swap_apply_right]
    rw [this]
    exact hx0
  have hnc' : ∃ y y' : Fin n → Bool,
      (fun x => f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x => f (x ∘ σ)) (Fin.snoc y' b) := by
    obtain ⟨x, y, hxy⟩ := hnc
    refine ⟨fun j => x (σ j.castSucc), fun j => y (σ j.castSucc), ?_⟩
    simp only
    rw [snoc_swap, snoc_swap]
    exact hxy
  have h' := PEqualNP.Outside.L_meta_17681.ForestSource.gate_elim n _ b s hdep' hnc' hg
  have h'' := relabel_size (fun j : Fin n => σ j.castSucc) _ s h'
  have e : (fun x : Fin (n + 1) → Bool =>
      (fun y : Fin n → Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
        (x ∘ fun j : Fin n => σ j.castSucc))
      = fun x => f (Function.update x p b) := by
    funext x
    simp only
    exact congrArg f (snoc_swap n p x b)
  rw [e] at h''
  exact h''

theorem exists_longest_path {V : Type*} [Fintype V] (G : SimpleGraph V) [Nonempty V] :
    ∃ (a b : V) (P : G.Walk a b), P.IsPath ∧
      ∀ (c d : V) (Q : G.Walk c d), Q.IsPath → Q.length ≤ P.length := by
  by_contra hno
  push_neg at hno
  have hk : ∀ k : ℕ, ∃ (a b : V) (P : G.Walk a b), P.IsPath ∧ k ≤ P.length := by
    intro k
    induction k with
    | zero =>
      obtain ⟨v⟩ := ‹Nonempty V›
      exact ⟨v, v, Walk.nil, Walk.IsPath.nil, le_refl _⟩
    | succ k ih =>
      obtain ⟨a, b, P, hP, hk⟩ := ih
      obtain ⟨c, d, Q, hQ, hlt⟩ := hno a b P hP
      exact ⟨c, d, Q, hQ, by omega⟩
  obtain ⟨a, b, P, hP, hle⟩ := hk (Fintype.card V)
  have := hP.length_lt
  omega

theorem forest_good_leaf {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic)
    (he : ∃ u v : V, G.Adj u v) :
    ∃ l p : V, G.Adj l p ∧ (∀ w, G.Adj l w → w = p) ∧
      ((∃ q : V, ∀ w, G.Adj p w → w = l ∨ w = q) ∨
        (∃ l' : V, l' ≠ l ∧ G.Adj p l' ∧ ∀ w, G.Adj l' w → w = p)) := by
  classical
  obtain ⟨u0, v0, h0⟩ := he
  haveI : Nonempty V := ⟨u0⟩
  obtain ⟨l, z, P, hP, hmax⟩ := exists_longest_path G
  have h1 : 1 ≤ P.length := by
    have := hmax u0 v0 (Walk.cons h0 Walk.nil) (by simp [Walk.cons_isPath_iff, h0.ne])
    simpa using this
  cases P with
  | nil => simp at h1
  | @cons _ p _ hlp P' =>
    rw [Walk.cons_isPath_iff] at hP
    obtain ⟨hP', hlP'⟩ := hP
    have hmax' : ∀ (c d : V) (Q : G.Walk c d), Q.IsPath → Q.length ≤ P'.length + 1 := by
      intro c d Q hQ
      have := hmax c d Q hQ
      simpa using this
    have hPfull : (Walk.cons hlp P').IsPath := (Walk.cons_isPath_iff _ _).2 ⟨hP', hlP'⟩
    have hleaf : ∀ w, G.Adj l w → w = p := by
      intro w hw
      by_cases hm : w ∈ (Walk.cons hlp P').support
      · have := hG.eq_snd_of_adj_start hPfull hw hm
        simpa using this
      · exfalso
        have hQ : (Walk.cons hw.symm (Walk.cons hlp P')).IsPath :=
          (Walk.cons_isPath_iff _ _).2 ⟨hPfull, hm⟩
        have := hmax' _ _ _ hQ
        simp at this
    refine ⟨l, p, hlp, hleaf, ?_⟩
    have hoff : ∀ w, G.Adj p w → w ∉ (Walk.cons hlp P').support →
        ∀ u, G.Adj w u → u = p := by
      intro w hw hwm u hu
      have hwP' : w ∉ P'.support := by
        intro h; exact hwm (by simp [h])
      have hQ : (Walk.cons hw.symm P').IsPath := (Walk.cons_isPath_iff _ _).2 ⟨hP', hwP'⟩
      by_cases hm : u ∈ (Walk.cons hw.symm P').support
      · have := hG.eq_snd_of_adj_start hQ hu hm
        simpa using this
      · exfalso
        have hQ2 : (Walk.cons hu.symm (Walk.cons hw.symm P')).IsPath :=
          (Walk.cons_isPath_iff _ _).2 ⟨hQ, hm⟩
        have := hmax' _ _ _ hQ2
        simp at this
    by_cases hex : ∃ l' : V, l' ≠ l ∧ G.Adj p l' ∧ ∀ w, G.Adj l' w → w = p
    · exact Or.inr hex
    · left
      refine ⟨P'.snd, fun w hw => ?_⟩
      by_cases hwl : w = l
      · exact Or.inl hwl
      · right
        by_cases hm : w ∈ P'.support
        · exact hG.eq_snd_of_adj_start hP' hw hm
        · exfalso
          apply hex
          refine ⟨w, hwl, hw, hoff w hw ?_⟩
          simp [hwl, hm]

noncomputable def F {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n → Bool) :
    Bool :=
  @decide ((∃ a ∈ A, x a = true) ∨ ∃ i j : Fin n, G.Adj i j ∧ x i = true ∧ x j = true)
    (Classical.propDecidable _)

theorem F_true {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n → Bool) :
    F G A x = true ↔
      ((∃ a ∈ A, x a = true) ∨ ∃ i j : Fin n, G.Adj i j ∧ x i = true ∧ x j = true) := by
  unfold F
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem F_eq {n : ℕ} (G G' : SimpleGraph (Fin n)) (A A' : Finset (Fin n)) (x y : Fin n → Bool)
    (h : ((∃ a ∈ A, x a = true) ∨ ∃ i j : Fin n, G.Adj i j ∧ x i = true ∧ x j = true) ↔
      ((∃ a ∈ A', y a = true) ∨ ∃ i j : Fin n, G'.Adj i j ∧ y i = true ∧ y j = true)) :
    F G A x = F G' A' y := by
  rw [Bool.eq_iff_iff, F_true, F_true]
  exact h

theorem F_zero {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    F G A (fun _ => false) = false := by
  rw [Bool.eq_false_iff, ne_eq, F_true]
  simp

theorem F_nc {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (h : A.Nonempty ∨ ∃ i j : Fin n, G.Adj i j) :
    ∃ x y : Fin n → Bool, F G A x ≠ F G A y := by
  refine ⟨fun _ => true, fun _ => false, ?_⟩
  rw [F_zero]
  have : F G A (fun _ => true) = true := by
    rw [F_true]
    rcases h with ⟨a, ha⟩ | ⟨i, j, hij⟩
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨i, j, hij, rfl, rfl⟩
  rw [this]
  simp

theorem F_dep {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (u v : Fin n)
    (huv : G.Adj u v) (hv : v ∉ A) :
    ∃ x : Fin n → Bool, F G A (Function.update x u (!x u)) ≠ F G A x := by
  have hne : u ≠ v := huv.ne
  refine ⟨Function.update (fun _ => false) v true, ?_⟩
  have h1 : F G A (Function.update (Function.update (fun _ => false) v true) u
      (!(Function.update (fun _ => false) v true u))) = true := by
    rw [F_true]
    right
    refine ⟨u, v, huv, ?_, ?_⟩
    · simp [Function.update_of_ne hne]
    · simp [Function.update_of_ne hne.symm]
  have h2 : F G A (Function.update (fun _ => false) v true) = false := by
    rw [Bool.eq_false_iff, ne_eq, F_true]
    rintro (⟨a, ha, hx⟩ | ⟨i, j, hij, hi, hj⟩)
    · by_cases hav : a = v
      · exact hv (hav ▸ ha)
      · simp [Function.update_of_ne hav] at hx
    · have hiv : i = v := by
        by_contra h; simp [Function.update_of_ne h] at hi
      have hjv : j = v := by
        by_contra h; simp [Function.update_of_ne h] at hj
      exact hij.ne (hiv.trans hjv.symm)
  rw [h1, h2]
  simp

theorem F_dep_A {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (a : Fin n)
    (ha : a ∈ A) :
    ∃ x : Fin n → Bool, F G A (Function.update x a (!x a)) ≠ F G A x := by
  refine ⟨fun _ => false, ?_⟩
  rw [F_zero]
  have : F G A (Function.update (fun _ => false) a (!false)) = true := by
    rw [F_true]
    exact Or.inl ⟨a, ha, by simp⟩
  rw [this]
  simp

theorem restrict_false {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (l p : Fin n)
    (hlA : l ∉ A) (hleaf : ∀ w, G.Adj l w → w = p) (x : Fin n → Bool) :
    F G A (Function.update x l false) = F (G.deleteEdges {s(l, p)}) A x := by
  apply F_eq
  apply or_congr
  · constructor
    · rintro ⟨a, ha, h⟩
      have hal : a ≠ l := fun e => hlA (e ▸ ha)
      exact ⟨a, ha, by rwa [Function.update_of_ne hal] at h⟩
    · rintro ⟨a, ha, h⟩
      have hal : a ≠ l := fun e => hlA (e ▸ ha)
      exact ⟨a, ha, by rwa [Function.update_of_ne hal]⟩
  · constructor
    · rintro ⟨i, j, hij, hi, hj⟩
      have hil : i ≠ l := by rintro rfl; simp at hi
      have hjl : j ≠ l := by rintro rfl; simp at hj
      refine ⟨i, j, ?_, by rwa [Function.update_of_ne hil] at hi,
        by rwa [Function.update_of_ne hjl] at hj⟩
      rw [deleteEdges_adj]
      refine ⟨hij, ?_⟩
      simp [Sym2.eq_iff, hil, hjl]
    · rintro ⟨i, j, hij, hi, hj⟩
      rw [deleteEdges_adj] at hij
      obtain ⟨hij, hne⟩ := hij
      have hil : i ≠ l := by
        rintro rfl
        have := hleaf j hij
        subst this
        exact hne rfl
      have hjl : j ≠ l := by
        rintro rfl
        have := hleaf i hij.symm
        subst this
        exact hne (Sym2.eq_swap)
      exact ⟨i, j, hij, by rwa [Function.update_of_ne hil], by rwa [Function.update_of_ne hjl]⟩

theorem restrict_true {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (l p q : Fin n)
    (hlA : l ∉ A) (hlp : G.Adj l p) (hleaf : ∀ w, G.Adj l w → w = p)
    (hp : ∀ w, G.Adj p w → w = l ∨ w = q) (x : Fin n → Bool) :
    F G A (Function.update x l true) = F (G.deleteEdges {s(p, l), s(p, q)}) (insert p A) x := by
  have hpl : p ≠ l := hlp.ne.symm
  have hA : ∀ a ∈ A, Function.update x l true a = x a := fun a ha =>
    Function.update_of_ne (by rintro rfl; exact hlA ha) _ _
  have hG1 : ∀ i j, (G.deleteEdges {s(p, l), s(p, q)}).Adj i j → i ≠ p ∧ i ≠ l := by
    intro i j hij
    rw [deleteEdges_adj] at hij
    obtain ⟨hij, hne⟩ := hij
    constructor
    · rintro rfl
      rcases hp j hij with rfl | rfl
      · exact hne (by simp)
      · exact hne (by simp)
    · rintro rfl
      have := hleaf j hij
      subst this
      exact hne (by simp [Sym2.eq_swap])
  apply F_eq
  constructor
  · rintro (⟨a, ha, h⟩ | ⟨i, j, hij, hi, hj⟩)
    · exact Or.inl ⟨a, Finset.mem_insert_of_mem ha, by rwa [hA a ha] at h⟩
    · by_cases hip : i = p
      · subst hip
        exact Or.inl ⟨i, Finset.mem_insert_self _ _, by rwa [Function.update_of_ne hpl] at hi⟩
      by_cases hjp : j = p
      · subst hjp
        exact Or.inl ⟨j, Finset.mem_insert_self _ _, by rwa [Function.update_of_ne hpl] at hj⟩
      have hil : i ≠ l := by
        rintro rfl; exact hjp (hleaf j hij)
      have hjl : j ≠ l := by
        rintro rfl; exact hip (hleaf i hij.symm)
      right
      refine ⟨i, j, ?_, by rwa [Function.update_of_ne hil] at hi,
        by rwa [Function.update_of_ne hjl] at hj⟩
      rw [deleteEdges_adj]
      refine ⟨hij, ?_⟩
      simp [Sym2.eq_iff, hip, hjp]
  · rintro (⟨a, ha, h⟩ | ⟨i, j, hij, hi, hj⟩)
    · rcases Finset.mem_insert.1 ha with rfl | ha
      · right
        exact ⟨l, a, hlp, by simp, by rwa [Function.update_of_ne hpl]⟩
      · exact Or.inl ⟨a, ha, by rwa [hA a ha]⟩
    · right
      have hi' := hG1 i j hij
      have hj' := hG1 j i hij.symm
      rw [deleteEdges_adj] at hij
      exact ⟨i, j, hij.1, by rwa [Function.update_of_ne hi'.2],
        by rwa [Function.update_of_ne hj'.2]⟩

def Cov {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) : Prop :=
  ∀ i j, G.Adj i j → i ∈ T ∨ j ∈ T

theorem cov_insert {n : ℕ} (G : SimpleGraph (Fin n)) (S : Set (Sym2 (Fin n))) (p : Fin n)
    (hS : ∀ e ∈ S, p ∈ e) (T : Finset (Fin n)) (hT : Cov (G.deleteEdges S) T) :
    Cov G (insert p T) := by
  intro i j hij
  by_cases he : s(i, j) ∈ S
  · have := hS _ he
    rcases Sym2.mem_iff.1 this with rfl | rfl
    · exact Or.inl (Finset.mem_insert_self _ _)
    · exact Or.inr (Finset.mem_insert_self _ _)
  · rcases hT i j ((deleteEdges_adj).2 ⟨hij, he⟩) with h | h
    · exact Or.inl (Finset.mem_insert_of_mem h)
    · exact Or.inr (Finset.mem_insert_of_mem h)

theorem cov_swap {n : ℕ} (G : SimpleGraph (Fin n)) (l p l' : Fin n) (k : ℕ)
    (hll' : l' ≠ l) (hl'p : G.Adj p l') (hleaf' : ∀ w, G.Adj l' w → w = p)
    (hk : ∀ T, Cov G T → k ≤ T.card) (T : Finset (Fin n))
    (hT : Cov (G.deleteEdges {s(l, p)}) T) : k ≤ T.card := by
  have hS : ∀ e ∈ ({s(l, p)} : Set (Sym2 (Fin n))), p ∈ e := by
    intro e he
    rw [Set.mem_singleton_iff] at he
    subst he
    exact Sym2.mem_mk_right _ _
  by_cases hpT : p ∈ T
  · have := hk _ (cov_insert G _ p hS T hT)
    rwa [Finset.insert_eq_of_mem hpT] at this
  · have hl'T : l' ∈ T := by
      have hpl' : p ≠ l' := hl'p.ne
      rcases hT p l' ((deleteEdges_adj).2 ⟨hl'p, by
          simp [Sym2.eq_iff, hll', hpl'.symm]⟩) with h | h
      · exact absurd h hpT
      · exact h
    have hcov : Cov G (insert p (T.erase l')) := by
      intro i j hij
      by_cases hip : i = p
      · exact Or.inl (hip ▸ Finset.mem_insert_self _ _)
      by_cases hjp : j = p
      · exact Or.inr (hjp ▸ Finset.mem_insert_self _ _)
      have h0 : (G.deleteEdges {s(l, p)}).Adj i j :=
        (deleteEdges_adj).2 ⟨hij, by simp [Sym2.eq_iff, hip, hjp]⟩
      rcases hT i j h0 with h | h
      · have hil' : i ≠ l' := by
          rintro rfl; exact hjp (hleaf' j hij)
        exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hil', h⟩))
      · have hjl' : j ≠ l' := by
          rintro rfl; exact hip (hleaf' i hij.symm)
        exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hjl', h⟩))
    have h1 := hk _ hcov
    have h2 := Finset.card_insert_le p (T.erase l')
    have h3 := Finset.card_erase_add_one hl'T
    omega

theorem ncard_del1 {n : ℕ} (G : SimpleGraph (Fin n)) (l p : Fin n) (h : G.Adj l p) :
    (G.deleteEdges {s(l, p)}).edgeSet.ncard + 1 = G.edgeSet.ncard := by
  rw [edgeSet_deleteEdges]
  exact Set.ncard_sdiff_singleton_add_one (G.mem_edgeSet.2 h)

theorem ncard_del2 {n : ℕ} (G : SimpleGraph (Fin n)) (l p q : Fin n) (h : G.Adj l p) :
    G.edgeSet.ncard ≤ (G.deleteEdges {s(p, l), s(p, q)}).edgeSet.ncard + 2 ∧
      (G.deleteEdges {s(p, l), s(p, q)}).edgeSet.ncard < G.edgeSet.ncard := by
  rw [edgeSet_deleteEdges]
  constructor
  · have h1 := Set.ncard_le_ncard_sdiff_add_ncard G.edgeSet ({s(p, l), s(p, q)} : Set (Sym2 (Fin n)))
    have h2 := Set.ncard_insert_le (s(p, l)) ({s(p, q)} : Set (Sym2 (Fin n)))
    rw [Set.ncard_singleton] at h2
    omega
  · have hmem : s(l, p) ∈ G.edgeSet := G.mem_edgeSet.2 h
    have hsub : G.edgeSet \ {s(p, l), s(p, q)} ⊆ G.edgeSet \ {s(l, p)} := by
      intro e he
      refine ⟨he.1, ?_⟩
      intro he'
      apply he.2
      rw [Set.mem_singleton_iff] at he'
      rw [he', Sym2.eq_swap]
      exact Set.mem_insert _ _
    have h1 := Set.ncard_le_ncard hsub
    have h2 := Set.ncard_sdiff_singleton_lt_of_mem hmem
    omega

theorem noedge_ncard {n : ℕ} (G : SimpleGraph (Fin n)) (h : ∀ i j, ¬ G.Adj i j) :
    G.edgeSet.ncard = 0 := by
  have : G.edgeSet = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro e
    induction e using Sym2.ind with
    | _ i j => exact fun he => h i j (G.mem_edgeSet.1 he)
  rw [this, Set.ncard_empty]

theorem del_p_adj {n : ℕ} (G : SimpleGraph (Fin n)) (l p q : Fin n)
    (hp : ∀ w, G.Adj p w → w = l ∨ w = q) (i j : Fin n)
    (hij : (G.deleteEdges {s(p, l), s(p, q)}).Adj i j) : i ≠ p := by
  rw [deleteEdges_adj] at hij
  obtain ⟨hij, hne⟩ := hij
  rintro rfl
  rcases hp j hij with rfl | rfl
  · exact hne (by simp)
  · exact hne (by simp)

theorem claimQ : ∀ (m n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (k s : ℕ),
    G.edgeSet.ncard = m → G.IsAcyclic → (∀ i j, G.Adj i j → i ∉ A) →
    (∀ T, Cov G T → k ≤ T.card) → (A.Nonempty ∨ ∃ i j, G.Adj i j) →
    HasCircuitSize n (F G A) s → A.card + m + k ≤ s + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro n G A k s hm hac hinv hk hne hC
  by_cases hE : ∃ i j, G.Adj i j
  swap
  · push_neg at hE
    have hk0 : k ≤ (∅ : Finset (Fin n)).card := hk ∅ (fun i j h => absurd h (hE i j))
    have hm0 : m = 0 := by rw [← hm]; exact noedge_ncard G hE
    have := dep_lower_set n (F G A) A (fun a ha => F_dep_A G A a ha) s hC
    simp at hk0
    omega
  obtain ⟨l, p, hlp, hleaf, hcase⟩ := forest_good_leaf G hac hE
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := l.2; omega⟩
  have hlA : l ∉ A := hinv l p hlp
  have hpA : p ∉ A := hinv p l hlp.symm
  have hdepl := F_dep G A l p hlp hpA
  have hdepp := F_dep G A p l hlp.symm hlA
  have hs1 : 2 ≤ s + 1 := by
    have := dep_lower_set _ (F G A) {l, p} (by
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hdepl
      · rw [Finset.mem_singleton] at hi
        subst hi
        exact hdepp) s hC
    rwa [Finset.card_pair hlp.ne] at this
  set G0 := G.deleteEdges {s(l, p)} with hG0
  have hm0 : G0.edgeSet.ncard + 1 = m := by rw [← hm]; exact ncard_del1 G l p hlp
  have hac0 : G0.IsAcyclic := hac.anti (deleteEdges_le _)
  have hinv0 : ∀ i j, G0.Adj i j → i ∉ A := fun i j h => hinv i j ((deleteEdges_adj).1 h).1
  have hS0 : ∀ e ∈ ({s(l, p)} : Set (Sym2 (Fin (n' + 1)))), p ∈ e := by
    intro e he
    rw [Set.mem_singleton_iff] at he
    subst he
    exact Sym2.mem_mk_right _ _
  have hrf : (fun x => F G A (Function.update x l false)) = F G0 A :=
    funext (restrict_false G A l p hlA hleaf)
  rcases hcase with ⟨q, hq⟩ | ⟨l', hl'l, hpl', hleaf'⟩
  · set G1 := G.deleteEdges {s(p, l), s(p, q)} with hG1
    by_cases h0 : A.Nonempty ∨ ∃ i j, G0.Adj i j
    · have hrt : (fun x => F G A (Function.update x l true)) = F G1 (insert p A) :=
        funext (restrict_true G A l p q hlA hlp hleaf hq)
      have hnc : ∀ b : Bool, ∃ x y : Fin (n' + 1) → Bool,
          F G A (Function.update x l b) ≠ F G A (Function.update y l b) := by
        intro b
        cases b
        · obtain ⟨x, y, hxy⟩ := F_nc G0 A h0
          refine ⟨x, y, ?_⟩
          have e1 := congrFun hrf x
          have e2 := congrFun hrf y
          rw [e1, e2]; exact hxy
        · obtain ⟨x, y, hxy⟩ := F_nc G1 (insert p A) (Or.inl (Finset.insert_nonempty _ _))
          refine ⟨x, y, ?_⟩
          have e1 := congrFun hrt x
          have e2 := congrFun hrt y
          rw [e1, e2]; exact hxy
      obtain ⟨b, s', hs', hC'⟩ := gate_elim_at n' (F G A) l s hdepl hnc hC
      cases b
      · rw [hrf] at hC'
        have hk0 : ∀ T, Cov G0 T → k - 1 ≤ T.card := fun T hT => by
          have := hk _ (cov_insert G _ p hS0 T hT)
          have := Finset.card_insert_le p T
          omega
        have := ih G0.edgeSet.ncard (by omega) _ G0 A (k - 1) s' rfl hac0 hinv0 hk0 h0 hC'
        omega
      · rw [hrt] at hC'
        have hS1 : ∀ e ∈ ({s(p, l), s(p, q)} : Set (Sym2 (Fin (n' + 1)))), p ∈ e := by
          intro e he
          rcases he with rfl | he
          · exact Sym2.mem_mk_left _ _
          · rw [Set.mem_singleton_iff] at he
            subst he
            exact Sym2.mem_mk_left _ _
        have hk1 : ∀ T, Cov G1 T → k - 1 ≤ T.card := fun T hT => by
          have := hk _ (cov_insert G _ p hS1 T hT)
          have := Finset.card_insert_le p T
          omega
        have hac1 : G1.IsAcyclic := hac.anti (deleteEdges_le _)
        have hinv1 : ∀ i j, G1.Adj i j → i ∉ insert p A := by
          intro i j h hi
          rcases Finset.mem_insert.1 hi with heq | hi
          · exact del_p_adj G l p q hq i j h heq
          · exact hinv i j ((deleteEdges_adj).1 h).1 hi
        obtain ⟨hc1, hc2⟩ := ncard_del2 G l p q hlp
        rw [← hG1] at hc1 hc2
        have := ih G1.edgeSet.ncard (by omega) _ G1 (insert p A) (k - 1) s' rfl hac1 hinv1
          hk1 (Or.inl (Finset.insert_nonempty _ _)) hC'
        rw [Finset.card_insert_of_notMem hpA] at this
        omega
    · push_neg at h0
      obtain ⟨hA0, hG00⟩ := h0
      have hm1 : m = 1 := by
        have := noedge_ncard G0 hG00
        omega
      have hk1 : k ≤ ({p} : Finset (Fin (n' + 1))).card := by
        apply hk
        intro i j hij
        have h1 := hG00 i j
        rw [deleteEdges_adj] at h1
        push_neg at h1
        have h2 := h1 hij
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at h2
        rcases h2 with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact Or.inr (Finset.mem_singleton_self _)
        · exact Or.inl (Finset.mem_singleton_self _)
      rw [Finset.card_singleton] at hk1
      subst hA0
      simp only [Finset.card_empty]
      omega
  · obtain ⟨s0, rfl⟩ : ∃ s0, s = s0 + 1 := ⟨s - 1, by omega⟩
    have hpl'0 : G0.Adj p l' := (deleteEdges_adj).2 ⟨hpl', by
      simp [Sym2.eq_iff, hl'l, hpl'.ne.symm]⟩
    have hnc0 : ∃ x y : Fin (n' + 1) → Bool,
        F G A (Function.update x l false) ≠ F G A (Function.update y l false) := by
      obtain ⟨x, y, hxy⟩ := F_nc G0 A (Or.inr ⟨p, l', hpl'0⟩)
      refine ⟨x, y, ?_⟩
      have e1 := congrFun hrf x
      have e2 := congrFun hrf y
      rw [e1, e2]; exact hxy
    have hC' := one_gate_at n' (F G A) l false s0 hdepl hnc0 hC
    rw [hrf] at hC'
    have hk0 : ∀ T, Cov G0 T → k ≤ T.card := cov_swap G l p l' k hl'l hpl' hleaf' hk
    have := ih G0.edgeSet.ncard (by omega) _ G0 A k s0 rfl hac0 hinv0 hk0
      (Or.inr ⟨p, l', hpl'0⟩) hC'
    omega

end PEqualNP.Outside.L_meta_17681.ForestSource

theorem PEqualNP.Outside.L_meta_17681.ForestSource : ∀ (x1 x2 : ℕ) (x3 : SimpleGraph (Fin x1)) (x4 : PEqualNP.CircuitLowerBounds.Circuit), x3.IsAcyclic → (∀ (x6 : Finset (Fin x1)), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover x3 x6 → x2 ≤ x6.card) → PEqualNP.MetaComplexity.Monotone2 x4 → (∀ (x8 : Fin x1 → Bool), x4.eval (List.ofFn x8) = Bool.true ↔ ∃ (x9 : Fin x1) (x10 : Fin x1), x3.Adj x9 x10 ∧ x8 x9 = Bool.true ∧ x8 x10 = Bool.true) → x3.edgeSet.ncard + x2 ≤ x4.size + (1 : ℕ) := by
  intro n t G C hac hmin hM hev
  by_cases hE : ∃ (a : Fin n) (b : Fin n), G.Adj a b
  · have hC : PEqualNP.MetaComplexity.HasCircuitSize n (PEqualNP.Outside.L_meta_17681.ForestSource.F G ∅) C.size := by
      refine ⟨C, fun g hg => ⟨?_, (hM g hg).2⟩, le_refl _, fun x => ?_⟩
      · rcases (hM g hg).1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rw [Bool.eq_iff_iff, hev x, PEqualNP.Outside.L_meta_17681.ForestSource.F_true]
        simp
    have h := PEqualNP.Outside.L_meta_17681.ForestSource.claimQ G.edgeSet.ncard n G ∅ t C.size rfl hac
      (fun _ _ _ => Finset.notMem_empty _) (fun T hT => hmin T hT) (Or.inr hE) hC
    simpa using h
  · have h0 : t ≤ (∅ : Finset (Fin n)).card := by
      refine hmin ∅ ?_
      intro u v huv
      exact absurd ⟨u, v, huv⟩ hE
    have he : G.edgeSet = ∅ := by
      ext e
      refine e.ind ?_
      intro u v
      simp only [SimpleGraph.mem_edgeSet, Set.mem_empty_iff_false, iff_false]
      intro huv
      exact hE ⟨u, v, huv⟩
    rw [he, Set.ncard_empty]
    simp at h0
    omega

namespace PEqualNP.Outside.L_meta_17681.StarSource

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.TopForm PEqualNP.EdgeOwnership

private def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private lemma foldl_stepW_len (gs : List Gate) (inp : List Bool) :
    (gs.foldl stepW inp).length = inp.length + gs.length := by
  induction gs generalizing inp with
  | nil => simp
  | cons g rest ih =>
    simp [List.foldl, stepW, ih]
    omega

private lemma wires_eq_foldl (C : Circuit) (inp : List Bool) :
    C.wires inp = C.gates.foldl stepW inp := rfl

private lemma wires_len (C : Circuit) (inp : List Bool) :
    (C.wires inp).length = inp.length + C.gates.length := by
  simpa [wires_eq_foldl] using foldl_stepW_len C.gates inp

private lemma getD_append_left (l1 l2 : List Bool) (i : ℕ) (hi : i < l1.length) :
    (l1 ++ l2).getD i false = l1.getD i false := by
  simp [List.getD, List.getElem?_append_left hi]

private lemma getD_append_self (l1 : List Bool) (b : Bool) :
    (l1 ++ [b]).getD l1.length false = b := by
  simp [List.getD]

private lemma getD_of_ge (l : List Bool) (i : ℕ) (hi : l.length ≤ i) :
    l.getD i false = false := by
  simp [List.getD, List.getElem?_eq_none hi]

private lemma getD_ofFn {n : ℕ} (z : Fin n → Bool) (i : ℕ) (hi : i < n) :
    (List.ofFn z).getD i false = z ⟨i, hi⟩ := by
  simp [List.getD, hi]

private def wireVal (n : ℕ) (gs : List Gate) (z : Fin n → Bool) (i : ℕ) : Bool :=
  (gs.foldl stepW (List.ofFn z)).getD i false

private lemma wireVal_append_gate_lt (n : ℕ) (gs : List Gate) (g : Gate) (z : Fin n → Bool)
    (i : ℕ) (hi : i < n + gs.length) :
    wireVal n (gs ++ [g]) z i = wireVal n gs z i := by
  unfold wireVal
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : (gs.foldl stepW (List.ofFn z)).length = n + gs.length := by
    rw [foldl_stepW_len, List.length_ofFn]
  exact getD_append_left _ _ i (by omega)

private lemma wireVal_append_gate_self (n : ℕ) (gs : List Gate) (g : Gate) (z : Fin n → Bool) :
    wireVal n (gs ++ [g]) z (n + gs.length) =
      g.op.eval (g.inputs.map (fun i => wireVal n gs z i)) := by
  unfold wireVal
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : (gs.foldl stepW (List.ofFn z)).length = n + gs.length := by
    rw [foldl_stepW_len, List.length_ofFn]
  rw [← hlen]
  exact getD_append_self (gs.foldl stepW (List.ofFn z)) _

private def gateAtL (gs : List Gate) (j : ℕ) : Gate :=
  gs.getD j ⟨GateOp.or, []⟩

private lemma gateAtL_append_lt (gs : List Gate) (g : Gate) (j : ℕ) (hj : j < gs.length) :
    gateAtL (gs ++ [g]) j = gateAtL gs j := by
  simp [gateAtL, List.getD, List.getElem?_append_left hj]

private lemma gateAtL_append_self (gs : List Gate) (g : Gate) :
    gateAtL (gs ++ [g]) gs.length = g := by
  simp [gateAtL, List.getD]

private def Good (x1 x2 : ℕ) (S : Bool → Finset ℕ) (gs : List Gate) : Prop :=
  (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∧
  (∀ j < gs.length, ∀ i ∈ (gateAtL gs j).inputs, i < x1 + x2 + j) ∧
  (∀ b : Bool, ∀ w ∈ S b, w < x1 + x2 + gs.length) ∧
  (∀ b : Bool, ∀ w ∈ S b,
    (w < x1 + x2 ∧ decide (x1 ≤ w) = b) ∨
    ∃ j < gs.length, w = x1 + x2 + j ∧ (gateAtL gs j).op = GateOp.or ∧
      ∀ u ∈ (gateAtL gs j).inputs, u ∈ S b) ∧
  (∀ j < gs.length, (gateAtL gs j).op = GateOp.and →
    ∃ a c : ℕ, ∃ b : Bool, (gateAtL gs j).inputs = [a, c] ∧ a ∈ S b ∧ c ∈ S (!b))

private def S0 (x1 x2 : ℕ) (b : Bool) : Finset ℕ :=
  if b then Finset.Ico x1 (x1 + x2) else Finset.range x1

private lemma good_init (x1 x2 : ℕ) : Good x1 x2 (S0 x1 x2) [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g hg; cases hg
  · intro j hj; simp at hj
  · intro b w hw
    cases b <;> simp [S0] at hw <;> omega
  · intro b w hw
    left
    cases b <;> simp [S0] at hw
    · exact ⟨by omega, by simp [show ¬(x1 ≤ w) by omega]⟩
    · exact ⟨hw.2, by simp [hw.1]⟩
  · intro j hj; simp at hj

private lemma mem_S0_false {x1 x2 : ℕ} (p : Fin x1) : p.1 ∈ S0 x1 x2 false := by
  simp [S0, p.2]

private lemma mem_S0_true {x1 x2 : ℕ} (l : Fin x2) : x1 + l.1 ∈ S0 x1 x2 true := by
  simp [S0]

private lemma good_append_or_side {x1 x2 : ℕ} {S : Bool → Finset ℕ} {gs : List Gate}
    (hG : Good x1 x2 S gs) (b : Bool) {u v : ℕ} (hu : u ∈ S b) (hv : v ∈ S b) :
    let w := x1 + x2 + gs.length
    let S' : Bool → Finset ℕ := fun b' => if b' = b then insert w (S b') else S b'
    Good x1 x2 S' (gs ++ [⟨GateOp.or, [u, v]⟩]) := by
  rcases hG with ⟨hAO, hRB, hLt, hSide, hAnd⟩
  have hu_lt : u < x1 + x2 + gs.length := hLt b u hu
  have hv_lt : v < x1 + x2 + gs.length := hLt b v hv
  dsimp only
  have hSub : ∀ b' : Bool, S b' ⊆ (if b' = b then insert (x1 + x2 + gs.length) (S b') else S b') := by
    intro b'
    by_cases hbb : b' = b
    · simp [hbb]
    · simp [hbb]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact hAO g hg
    · exact ⟨Or.inr rfl, rfl⟩
  · intro j hj i hi
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · rw [gateAtL_append_lt _ _ _ hlt] at hi
      exact hRB j hlt i hi
    · have hjeq : j = gs.length := by omega
      subst hjeq
      rw [gateAtL_append_self] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> omega
  · intro b' w hw
    simp only [List.length_append, List.length_singleton]
    by_cases hbb : b' = b
    · simp only [hbb, ite_true, Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · omega
      · have := hLt b w hw; omega
    · simp only [hbb, ite_false] at hw
      have := hLt b' w hw; omega
  · intro b' w hw
    by_cases hbb : b' = b
    · subst hbb
      simp only [ite_true, Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · right
        refine ⟨gs.length, by simp, rfl, ?_, ?_⟩
        · rw [gateAtL_append_self]
        · rw [gateAtL_append_self]
          intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact hSub b' hu
          · exact hSub b' hv
      · rcases hSide b' w hw with h1 | ⟨j, hj, hweq, hop, hin⟩
        · exact Or.inl h1
        · right
          refine ⟨j, by simp; omega, hweq, ?_, ?_⟩
          · rw [gateAtL_append_lt _ _ _ hj]; exact hop
          · rw [gateAtL_append_lt _ _ _ hj]
            intro t ht
            exact hSub b' (hin t ht)
    · simp only [hbb, ite_false] at hw
      rcases hSide b' w hw with h1 | ⟨j, hj, hweq, hop, hin⟩
      · exact Or.inl h1
      · right
        refine ⟨j, by simp; omega, hweq, ?_, ?_⟩
        · rw [gateAtL_append_lt _ _ _ hj]; exact hop
        · rw [gateAtL_append_lt _ _ _ hj]
          intro t ht
          simp only [hbb, ite_false]
          exact hin t ht
  · intro j hj hop
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · rw [gateAtL_append_lt _ _ _ hlt] at hop ⊢
      rcases hAnd j hlt hop with ⟨a, c, b0, hin, ha, hc⟩
      exact ⟨a, c, b0, hin, hSub b0 ha, hSub (!b0) hc⟩
    · have hjeq : j = gs.length := by omega
      subst hjeq
      rw [gateAtL_append_self] at hop
      cases hop

private lemma good_append_or_top {x1 x2 : ℕ} {S : Bool → Finset ℕ} {gs : List Gate}
    (hG : Good x1 x2 S gs) {u v : ℕ} (hu : u < x1 + x2 + gs.length) (hv : v < x1 + x2 + gs.length) :
    Good x1 x2 S (gs ++ [⟨GateOp.or, [u, v]⟩]) := by
  rcases hG with ⟨hAO, hRB, hLt, hSide, hAnd⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact hAO g hg
    · exact ⟨Or.inr rfl, rfl⟩
  · intro j hj i hi
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · rw [gateAtL_append_lt _ _ _ hlt] at hi
      exact hRB j hlt i hi
    · have hjeq : j = gs.length := by omega
      subst hjeq
      rw [gateAtL_append_self] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> omega
  · intro b w hw
    simp only [List.length_append, List.length_singleton]
    have := hLt b w hw; omega
  · intro b w hw
    rcases hSide b w hw with h1 | ⟨j, hj, hweq, hop, hin⟩
    · exact Or.inl h1
    · right
      refine ⟨j, by simp; omega, hweq, ?_, ?_⟩
      · rw [gateAtL_append_lt _ _ _ hj]; exact hop
      · rw [gateAtL_append_lt _ _ _ hj]; exact hin
  · intro j hj hop
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · rw [gateAtL_append_lt _ _ _ hlt] at hop ⊢
      exact hAnd j hlt hop
    · have hjeq : j = gs.length := by omega
      subst hjeq
      rw [gateAtL_append_self] at hop
      cases hop

private lemma good_append_and {x1 x2 : ℕ} {S : Bool → Finset ℕ} {gs : List Gate}
    (hG : Good x1 x2 S gs) (b : Bool) {a c : ℕ} (ha : a ∈ S b) (hc : c ∈ S (!b)) :
    Good x1 x2 S (gs ++ [⟨GateOp.and, [a, c]⟩]) := by
  rcases hG with ⟨hAO, hRB, hLt, hSide, hAnd⟩
  have ha_lt : a < x1 + x2 + gs.length := hLt b a ha
  have hc_lt : c < x1 + x2 + gs.length := hLt (!b) c hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact hAO g hg
    · exact ⟨Or.inl rfl, rfl⟩
  · intro j hj i hi
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · rw [gateAtL_append_lt _ _ _ hlt] at hi
      exact hRB j hlt i hi
    · have hjeq : j = gs.length := by omega
      subst hjeq
      rw [gateAtL_append_self] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> omega
  · intro b' w hw
    simp only [List.length_append, List.length_singleton]
    have := hLt b' w hw; omega
  · intro b' w hw
    rcases hSide b' w hw with h1 | ⟨j, hj, hweq, hop, hin⟩
    · exact Or.inl h1
    · right
      refine ⟨j, by simp; omega, hweq, ?_, ?_⟩
      · rw [gateAtL_append_lt _ _ _ hj]; exact hop
      · rw [gateAtL_append_lt _ _ _ hj]; exact hin
  · intro j hj hop
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · rw [gateAtL_append_lt _ _ _ hlt] at hop ⊢
      exact hAnd j hlt hop
    · have hjeq : j = gs.length := by omega
      subst hjeq
      rw [gateAtL_append_self]
      exact ⟨a, c, b, rfl, ha, hc⟩

private lemma addOrInSide {x1 x2 : ℕ} (b : Bool) (ws : List ℕ) (hne : ws ≠ []) :
    ∀ (S : Bool → Finset ℕ) (gs : List Gate),
      Good x1 x2 S gs →
      (∀ u ∈ ws, u ∈ S b) →
      ∃ (S' : Bool → Finset ℕ) (gs' : List Gate) (w : ℕ),
        gs'.length = gs.length + (ws.length - 1) ∧
        Good x1 x2 S' gs' ∧
        (∀ b', S b' ⊆ S' b') ∧
        w ∈ S' b ∧
        (∀ z i, i < x1 + x2 + gs.length → wireVal (x1 + x2) gs' z i = wireVal (x1 + x2) gs z i) ∧
        (∀ z, wireVal (x1 + x2) gs' z w = ws.any (fun u => wireVal (x1 + x2) gs z u)) := by
  induction ws with
  | nil => exact absurd rfl hne
  | cons u rest ih =>
    intro S gs hG hws
    cases rest with
    | nil =>
      refine ⟨S, gs, u, by simp, hG, fun _ => Finset.Subset.rfl, hws u (by simp), ?_, ?_⟩
      · intro z i _; rfl
      · intro z; simp
    | cons v rest' =>
      have hne' : v :: rest' ≠ [] := List.cons_ne_nil v rest'
      have hws' : ∀ t ∈ v :: rest', t ∈ S b := fun t ht => hws t (List.mem_cons_of_mem u ht)
      rcases ih hne' S gs hG hws' with ⟨S1, gs1, w1, hlen1, hG1, hSub1, hw1, hPres1, hVal1⟩
      have hu1 : u ∈ S1 b := hSub1 b (hws u (by simp))
      let w := x1 + x2 + gs1.length
      let gs2 := gs1 ++ [⟨GateOp.or, [u, w1]⟩]
      let S2 : Bool → Finset ℕ := fun b' => if b' = b then insert w (S1 b') else S1 b'
      have hG2 : Good x1 x2 S2 gs2 := good_append_or_side hG1 b hu1 hw1
      have hSub2 : ∀ b', S b' ⊆ S2 b' := by
        intro b'
        refine Finset.Subset.trans (hSub1 b') ?_
        by_cases hbb : b' = b
        · simp [S2, hbb]
        · simp [S2, hbb]
      have hw2 : w ∈ S2 b := by simp [S2]
      have hu_lt : u < x1 + x2 + gs.length := hG.2.2.1 b u (hws u (by simp))
      refine ⟨S2, gs2, w, ?_, hG2, hSub2, hw2, ?_, ?_⟩
      · simp [gs2, hlen1]; omega
      · intro z i hi
        have hi1 : i < x1 + x2 + gs1.length := by omega
        rw [wireVal_append_gate_lt _ _ _ _ _ hi1]
        exact hPres1 z i hi
      · intro z
        rw [wireVal_append_gate_self]
        simp only [List.map, GateOp.eval, List.any_cons]
        rw [hPres1 z u hu_lt, hVal1 z]
        simp

private lemma addOrTop {x1 x2 : ℕ} (ws : List ℕ) (hne : ws ≠ []) :
    ∀ (S : Bool → Finset ℕ) (gs : List Gate),
      Good x1 x2 S gs →
      (∀ u ∈ ws, u < x1 + x2 + gs.length) →
      ∃ (gs' : List Gate) (w : ℕ),
        gs'.length = gs.length + (ws.length - 1) ∧
        Good x1 x2 S gs' ∧
        w < x1 + x2 + gs'.length ∧
        (∀ z i, i < x1 + x2 + gs.length → wireVal (x1 + x2) gs' z i = wireVal (x1 + x2) gs z i) ∧
        (∀ z, wireVal (x1 + x2) gs' z w = ws.any (fun u => wireVal (x1 + x2) gs z u)) := by
  induction ws with
  | nil => exact absurd rfl hne
  | cons u rest ih =>
    intro S gs hG hws
    cases rest with
    | nil =>
      refine ⟨gs, u, by simp, hG, hws u (by simp), ?_, ?_⟩
      · intro z i _; rfl
      · intro z; simp
    | cons v rest' =>
      have hne' : v :: rest' ≠ [] := List.cons_ne_nil v rest'
      have hws' : ∀ t ∈ v :: rest', t < x1 + x2 + gs.length :=
        fun t ht => hws t (List.mem_cons_of_mem u ht)
      rcases ih hne' S gs hG hws' with ⟨gs1, w1, hlen1, hG1, hw1, hPres1, hVal1⟩
      have hu_lt : u < x1 + x2 + gs.length := hws u (by simp)
      have hu1 : u < x1 + x2 + gs1.length := by omega
      let w := x1 + x2 + gs1.length
      let gs2 := gs1 ++ [⟨GateOp.or, [u, w1]⟩]
      have hG2 : Good x1 x2 S gs2 := good_append_or_top hG1 hu1 hw1
      refine ⟨gs2, w, ?_, hG2, ?_, ?_, ?_⟩
      · simp [gs2, hlen1]; omega
      · simp [gs2, w]
      · intro z i hi
        have hi1 : i < x1 + x2 + gs1.length := by omega
        rw [wireVal_append_gate_lt _ _ _ _ _ hi1]
        exact hPres1 z i hi
      · intro z
        rw [wireVal_append_gate_self]
        simp only [List.map, GateOp.eval, List.any_cons]
        rw [hPres1 z u hu_lt, hVal1 z]
        simp

private abbrev Star (x1 x2 : ℕ) := (Fin x1 × List (Fin x2)) ⊕ (Fin x2 × List (Fin x1))

private def starSize {x1 x2 : ℕ} : Star x1 x2 → ℕ
  | Sum.inl (_, ls) => ls.length
  | Sum.inr (_, ps) => ps.length

private def starEval {x1 x2 : ℕ} (z : Fin (x1 + x2) → Bool) : Star x1 x2 → Bool
  | Sum.inl (p, ls) => z (Fin.castAdd x2 p) && ls.any (fun l => z (Fin.natAdd x1 l))
  | Sum.inr (l, ps) => ps.any (fun p => z (Fin.castAdd x2 p)) && z (Fin.natAdd x1 l)

private lemma wireVal_input_left {x1 x2 : ℕ} (gs : List Gate) (z : Fin (x1 + x2) → Bool)
    (p : Fin x1) :
    wireVal (x1 + x2) gs z p.1 = z (Fin.castAdd x2 p) := by
  induction gs using List.reverseRecOn with
  | nil =>
    unfold wireVal
    simp only [List.foldl_nil]
    have hlt : p.1 < x1 + x2 := by omega
    rw [getD_ofFn z p.1 hlt]
    rfl
  | append_singleton gs g ih =>
    rw [wireVal_append_gate_lt _ _ _ _ _ (by omega)]
    exact ih

private lemma wireVal_input_right {x1 x2 : ℕ} (gs : List Gate) (z : Fin (x1 + x2) → Bool)
    (l : Fin x2) :
    wireVal (x1 + x2) gs z (x1 + l.1) = z (Fin.natAdd x1 l) := by
  induction gs using List.reverseRecOn with
  | nil =>
    unfold wireVal
    simp only [List.foldl_nil]
    have hlt : x1 + l.1 < x1 + x2 := by omega
    rw [getD_ofFn z (x1 + l.1) hlt]
    rfl
  | append_singleton gs g ih =>
    rw [wireVal_append_gate_lt _ _ _ _ _ (by omega)]
    exact ih

private lemma addStar {x1 x2 : ℕ} (st : Star x1 x2) (hpos : 0 < starSize st)
    (S : Bool → Finset ℕ) (gs : List Gate)
    (hG : Good x1 x2 S gs) (hBase : ∀ b, S0 x1 x2 b ⊆ S b) :
    ∃ (S' : Bool → Finset ℕ) (gs' : List Gate) (w : ℕ),
      gs'.length = gs.length + starSize st ∧
      Good x1 x2 S' gs' ∧
      (∀ b, S b ⊆ S' b) ∧
      w < x1 + x2 + gs'.length ∧
      (∀ z i, i < x1 + x2 + gs.length → wireVal (x1 + x2) gs' z i = wireVal (x1 + x2) gs z i) ∧
      (∀ z, wireVal (x1 + x2) gs' z w = starEval z st) := by
  cases st with
  | inl pl =>
    rcases pl with ⟨p, ls⟩
    have hne_ls : ls ≠ [] := by
      intro h; simp [starSize, h] at hpos
    let ws : List ℕ := ls.map (fun l => x1 + l.1)
    have hne_ws : ws ≠ [] := by
      simp [ws, hne_ls]
    have hws_mem : ∀ u ∈ ws, u ∈ S true := by
      intro u hu
      simp only [ws, List.mem_map] at hu
      rcases hu with ⟨l, _, rfl⟩
      exact hBase true (mem_S0_true l)
    rcases addOrInSide true ws hne_ws S gs hG hws_mem with
      ⟨S1, gs1, wL, hlen1, hG1, hSub1, hwL, hPres1, hVal1⟩
    have hp1 : p.1 ∈ S1 false := hSub1 false (hBase false (mem_S0_false p))
    let w := x1 + x2 + gs1.length
    let gs2 := gs1 ++ [⟨GateOp.and, [p.1, wL]⟩]
    have hG2 : Good x1 x2 S1 gs2 := good_append_and hG1 false hp1 hwL
    refine ⟨S1, gs2, w, ?_, hG2, hSub1, ?_, ?_, ?_⟩
    · simp only [gs2, List.length_append, List.length_singleton, hlen1, ws, List.length_map,
        starSize]
      have : 0 < ls.length := by simpa [starSize] using hpos
      omega
    · simp [gs2, w]
    · intro z i hi
      have hi1 : i < x1 + x2 + gs1.length := by omega
      rw [wireVal_append_gate_lt _ _ _ _ _ hi1]
      exact hPres1 z i hi
    · intro z
      rw [wireVal_append_gate_self]
      simp only [List.map, GateOp.eval, starEval]
      rw [wireVal_input_left, hVal1 z]
      simp only [ws, List.any_map]
      have hfn : (fun l : Fin x2 => wireVal (x1 + x2) gs z (x1 + l.1)) =
          (fun l : Fin x2 => z (Fin.natAdd x1 l)) := by
        funext l
        exact wireVal_input_right gs z l
      simp [Function.comp_def, hfn]
  | inr lp =>
    rcases lp with ⟨l, ps⟩
    have hne_ps : ps ≠ [] := by
      intro h; simp [starSize, h] at hpos
    let ws : List ℕ := ps.map (fun p => p.1)
    have hne_ws : ws ≠ [] := by
      simp [ws, hne_ps]
    have hws_mem : ∀ u ∈ ws, u ∈ S false := by
      intro u hu
      simp only [ws, List.mem_map] at hu
      rcases hu with ⟨p, _, rfl⟩
      exact hBase false (mem_S0_false p)
    rcases addOrInSide false ws hne_ws S gs hG hws_mem with
      ⟨S1, gs1, wP, hlen1, hG1, hSub1, hwP, hPres1, hVal1⟩
    have hl1 : x1 + l.1 ∈ S1 true := hSub1 true (hBase true (mem_S0_true l))
    let w := x1 + x2 + gs1.length
    let gs2 := gs1 ++ [⟨GateOp.and, [wP, x1 + l.1]⟩]
    have hG2 : Good x1 x2 S1 gs2 := good_append_and hG1 false hwP hl1
    refine ⟨S1, gs2, w, ?_, hG2, hSub1, ?_, ?_, ?_⟩
    · simp only [gs2, List.length_append, List.length_singleton, hlen1, ws, List.length_map,
        starSize]
      have : 0 < ps.length := by simpa [starSize] using hpos
      omega
    · simp [gs2, w]
    · intro z i hi
      have hi1 : i < x1 + x2 + gs1.length := by omega
      rw [wireVal_append_gate_lt _ _ _ _ _ hi1]
      exact hPres1 z i hi
    · intro z
      rw [wireVal_append_gate_self]
      simp only [List.map, GateOp.eval, starEval]
      rw [wireVal_input_right, hVal1 z]
      simp only [ws, List.any_map]
      have hfn : (fun p : Fin x1 => wireVal (x1 + x2) gs z p.1) =
          (fun p : Fin x1 => z (Fin.castAdd x2 p)) := by
        funext p
        exact wireVal_input_left gs z p
      simp [Function.comp_def, hfn]

private lemma addStars {x1 x2 : ℕ} (stars : List (Star x1 x2))
    (hpos : ∀ st ∈ stars, 0 < starSize st) :
    ∀ (S : Bool → Finset ℕ) (gs : List Gate),
      Good x1 x2 S gs →
      (∀ b, S0 x1 x2 b ⊆ S b) →
      ∃ (S' : Bool → Finset ℕ) (gs' : List Gate) (ws : List ℕ),
        gs'.length = gs.length + (stars.map starSize).sum ∧
        ws.length = stars.length ∧
        Good x1 x2 S' gs' ∧
        (∀ w ∈ ws, w < x1 + x2 + gs'.length) ∧
        (∀ z i, i < x1 + x2 + gs.length → wireVal (x1 + x2) gs' z i = wireVal (x1 + x2) gs z i) ∧
        (∀ z, ws.any (fun w => wireVal (x1 + x2) gs' z w) = stars.any (fun st => starEval z st)) := by
  induction stars with
  | nil =>
    intro S gs hG _
    refine ⟨S, gs, [], by simp, rfl, hG, by simp, ?_, ?_⟩
    · intro z i _; rfl
    · intro z; simp
  | cons st rest ih =>
    intro S gs hG hBase
    rcases addStar st (hpos st (by simp)) S gs hG hBase with
      ⟨S1, gs1, w1, hlen1, hG1, hSub1, hw1, hPres1, hVal1⟩
    have hBase1 : ∀ b, S0 x1 x2 b ⊆ S1 b := fun b => Finset.Subset.trans (hBase b) (hSub1 b)
    have hpos_rest : ∀ s ∈ rest, 0 < starSize s := fun s hs => hpos s (List.mem_cons_of_mem st hs)
    rcases ih hpos_rest S1 gs1 hG1 hBase1 with
      ⟨S2, gs2, ws2, hlen2, hwslen2, hG2, hws2_lt, hPres2, hVal2⟩
    refine ⟨S2, gs2, w1 :: ws2, ?_, ?_, hG2, ?_, ?_, ?_⟩
    · simp [hlen2, hlen1, Nat.add_assoc]
    · simp [hwslen2]
    · intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · omega
      · exact hws2_lt w hw
    · intro z i hi
      have hi1 : i < x1 + x2 + gs1.length := by omega
      rw [hPres2 z i hi1]
      exact hPres1 z i hi
    · intro z
      simp only [List.any_cons]
      rw [hPres2 z w1 hw1, hVal1 z, hVal2 z]

private lemma circuit_from_good {x1 x2 : ℕ} (S : Bool → Finset ℕ) (gs : List Gate) (out : ℕ)
    (hG : Good x1 x2 S gs) :
    let C : Circuit := ⟨gs, out⟩
    IsAO2 (x1 + x2) C ∧
    (∀ b : Bool, ∀ w ∈ S b,
      (w < x1 + x2 ∧ decide (x1 ≤ w) = b) ∨
      ∃ j < C.size, w = x1 + x2 + j ∧ (gateAt C j).op = GateOp.or ∧
        ∀ u ∈ (gateAt C j).inputs, u ∈ S b) ∧
    (∀ j < C.size, (gateAt C j).op = GateOp.and →
      ∃ a c : ℕ, ∃ b : Bool, (gateAt C j).inputs = [a, c] ∧ a ∈ S b ∧ c ∈ S (!b)) := by
  rcases hG with ⟨hAO, hRB, _, hSide, hAnd⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro g hg; exact (hAO g hg).1
  · intro j hj i hi; exact hRB j hj i hi
  · intro g hg; exact (hAO g hg).2
  · intro b w hw; exact hSide b w hw
  · intro j hj hop; exact hAnd j hj hop

end PEqualNP.Outside.L_meta_17681.StarSource

open PEqualNP.Outside.L_meta_17681.StarSource in
theorem PEqualNP.Outside.L_meta_17681.StarSource.stars :
    ∀ (x1 x2 : ℕ) (x3 : Finset (Fin x1 × Fin x2)) (x4 : Finset (Fin x1)) (x5 : Finset (Fin x2)),
      (∀ x6 ∈ x3, x6.1 ∈ x4 ∨ x6.2 ∈ x5) →
        ∃ (x7 : PEqualNP.CircuitLowerBounds.Circuit) (x8 : Bool → Finset ℕ),
          PEqualNP.TopForm.IsAO2 (x1 + x2) x7 ∧
            x7.size ≤ x3.card + x4.card + x5.card - (1 : ℕ) ∧
              (∀ (x9 : Fin (x1 + x2) → Bool),
                PEqualNP.MetaComplexity.circuitFun (x1 + x2) x7 x9 =
                  Decidable.decide
                    (∃ (x10 : Fin x1) (x11 : Fin x2),
                      (x10, x11) ∈ x3 ∧
                        x9 (Fin.castAdd x2 x10) = Bool.true ∧
                          x9 (Fin.natAdd x1 x11) = Bool.true)) ∧
                have x9 : ℕ → PEqualNP.CircuitLowerBounds.Gate :=
                  PEqualNP.MetaComplexity.NestedCover.gateAt x7;
                (∀ (x10 : Bool), ∀ x11 ∈ x8 x10,
                  x11 < x1 + x2 ∧ Decidable.decide (x1 ≤ x11) = x10 ∨
                    ∃ x13 < x7.size,
                      x11 = x1 + x2 + x13 ∧
                        (x9 x13).op = PEqualNP.CircuitLowerBounds.GateOp.or ∧
                          ∀ x14 ∈ (x9 x13).inputs, x14 ∈ x8 x10) ∧
                  ∀ x10 < x7.size,
                    (x9 x10).op = PEqualNP.CircuitLowerBounds.GateOp.and →
                      ∃ (x13 : ℕ) (x14 : ℕ) (x15 : Bool),
                        (x9 x10).inputs = [x13, x14] ∧ x13 ∈ x8 x15 ∧ x14 ∈ x8 !x15 := by
  intro x1 x2 E A B hcov
  by_cases hE : E = ∅
  · subst hE
    refine ⟨⟨[], x1 + x2⟩, fun _ => ∅, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro g hg; cases hg
      · intro j hj; simp at hj
      · intro g hg; cases hg
    · simp [PEqualNP.CircuitLowerBounds.Circuit.size]
    · intro z
      simp only [PEqualNP.MetaComplexity.circuitFun, PEqualNP.CircuitLowerBounds.Circuit.eval,
        PEqualNP.CircuitLowerBounds.Circuit.wires, List.foldl_nil, Finset.notMem_empty,
        false_and, exists_false, decide_false]
      exact getD_of_ge (List.ofFn z) (x1 + x2) (by simp)
    · intro b w hw; simp at hw
    · intro j hj; simp [PEqualNP.CircuitLowerBounds.Circuit.size] at hj
  · have hE_ne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
    let NA : Fin x1 → Finset (Fin x2) := fun p => Finset.univ.filter (fun l => (p, l) ∈ E)
    let NB : Fin x2 → Finset (Fin x1) := fun l => Finset.univ.filter (fun p => (p, l) ∈ E ∧ p ∉ A)
    let A' : Finset (Fin x1) := A.filter (fun p => (NA p).Nonempty)
    let B' : Finset (Fin x2) := B.filter (fun l => (NB l).Nonempty)
    let starsA : List (Star x1 x2) := A'.toList.map (fun p => Sum.inl (p, (NA p).toList))
    let starsB : List (Star x1 x2) := B'.toList.map (fun l => Sum.inr (l, (NB l).toList))
    let stars : List (Star x1 x2) := starsA ++ starsB
    have hpos : ∀ st ∈ stars, 0 < starSize st := by
      intro st hst
      simp only [stars, starsA, starsB, List.mem_append, List.mem_map, Finset.mem_toList] at hst
      rcases hst with ⟨p, hp, rfl⟩ | ⟨l, hl, rfl⟩
      · simp only [starSize, Finset.length_toList]
        exact Finset.card_pos.mpr (Finset.mem_filter.mp hp).2
      · simp only [starSize, Finset.length_toList]
        exact Finset.card_pos.mpr (Finset.mem_filter.mp hl).2
    have hsumA : (starsA.map starSize).sum = ∑ p ∈ A', (NA p).card := by
      have h1 : (starsA.map starSize) = A'.toList.map (fun p => (NA p).card) := by
        simp [starsA, starSize, Function.comp_def]
      rw [h1, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    have hsumB : (starsB.map starSize).sum = ∑ l ∈ B', (NB l).card := by
      have h1 : (starsB.map starSize) = B'.toList.map (fun l => (NB l).card) := by
        simp [starsB, starSize, Function.comp_def]
      rw [h1, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    have hcardE : (∑ p ∈ A', (NA p).card) + (∑ l ∈ B', (NB l).card) = E.card := by
      let EA : Finset (Fin x1 × Fin x2) := A'.biUnion (fun p => (NA p).image (fun l => (p, l)))
      let EB : Finset (Fin x1 × Fin x2) := B'.biUnion (fun l => (NB l).image (fun p => (p, l)))
      have hEA_card : EA.card = ∑ p ∈ A', (NA p).card := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl ?_
          intro p _
          exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
        · intro p1 _ p2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro e he1 he2
          simp only [Finset.mem_image] at he1 he2
          rcases he1 with ⟨l1, _, rfl⟩
          rcases he2 with ⟨l2, _, heq⟩
          exact hne (Prod.mk.inj heq).1.symm
      have hEB_card : EB.card = ∑ l ∈ B', (NB l).card := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl ?_
          intro l _
          exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
        · intro l1 _ l2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro e he1 he2
          simp only [Finset.mem_image] at he1 he2
          rcases he1 with ⟨p1, _, rfl⟩
          rcases he2 with ⟨p2, _, heq⟩
          exact hne (Prod.mk.inj heq).2.symm
      have hdisj : Disjoint EA EB := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [EA, EB, Finset.mem_biUnion, Finset.mem_image] at he1 he2
        rcases he1 with ⟨p1, hp1, l1, _, rfl⟩
        rcases he2 with ⟨l2, _, p2, hp2, heq⟩
        have hp_eq : p2 = p1 := (Prod.mk.inj heq).1
        subst hp_eq
        have hp1A : p2 ∈ A := (Finset.mem_filter.mp hp1).1
        have hp2nA : p2 ∉ A := (Finset.mem_filter.mp hp2).2.2
        exact hp2nA hp1A
      have hunion : EA ∪ EB = E := by
        ext ⟨p, l⟩
        simp only [EA, EB, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro (⟨p1, _, l1, hl1, heq⟩ | ⟨l1, _, p1, hp1, heq⟩)
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact (Finset.mem_filter.mp hl1).2
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact (Finset.mem_filter.mp hp1).2.1
        · intro hpl
          by_cases hpA : p ∈ A
          · left
            refine ⟨p, Finset.mem_filter.mpr ⟨hpA, ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hpl⟩⟩⟩,
              l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hpl⟩, rfl⟩
          · right
            have hlB : l ∈ B := (hcov (p, l) hpl).resolve_left hpA
            refine ⟨l, Finset.mem_filter.mpr ⟨hlB, ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpl, hpA⟩⟩⟩,
              p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpl, hpA⟩, rfl⟩
      rw [← hEA_card, ← hEB_card, ← Finset.card_union_of_disjoint hdisj, hunion]
    have hsum_stars : (stars.map starSize).sum = E.card := by
      simp only [stars, List.map_append, List.sum_append, hsumA, hsumB, hcardE]
    have hstars_len : stars.length = A'.card + B'.card := by
      simp [stars, starsA, starsB]
    have hstars_ne : stars ≠ [] := by
      intro hnil
      have h0 : E.card = 0 := by
        rw [← hsum_stars, hnil]; rfl
      exact (Finset.card_pos.mpr hE_ne).ne' h0
    rcases addStars stars hpos (S0 x1 x2) [] (good_init x1 x2) (fun _ => Finset.Subset.rfl) with
      ⟨S1, gs1, ws1, hlen1, hwslen1, hG1, hws1_lt, _, hVal1⟩
    have hws1_ne : ws1 ≠ [] := by
      intro hnil
      apply hstars_ne
      apply List.eq_nil_of_length_eq_zero
      rw [← hwslen1, hnil]
      rfl
    rcases addOrTop ws1 hws1_ne S1 gs1 hG1 hws1_lt with
      ⟨gs2, wOut, hlen2, hG2, _, hPres2, hVal2⟩
    let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨gs2, wOut⟩
    have hC := circuit_from_good S1 gs2 wOut hG2
    refine ⟨C, S1, hC.1, ?_, ?_, hC.2.1, hC.2.2⟩
    · have hA' : A'.card ≤ A.card := Finset.card_filter_le _ _
      have hB' : B'.card ≤ B.card := Finset.card_filter_le _ _
      have hk_pos : 1 ≤ ws1.length := by
        cases ws1 with
        | nil => exact absurd rfl hws1_ne
        | cons _ _ => simp
      simp only [C, PEqualNP.CircuitLowerBounds.Circuit.size, hlen2, hlen1, List.length_nil,
        Nat.zero_add, hsum_stars, hwslen1, hstars_len]
      omega
    · intro z
      have hcf : PEqualNP.MetaComplexity.circuitFun (x1 + x2) C z = wireVal (x1 + x2) gs2 z wOut := rfl
      rw [hcf, hVal2 z, hVal1 z]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨st, hst, hst_eval⟩
        simp only [stars, starsA, starsB, List.mem_append, List.mem_map, Finset.mem_toList] at hst
        rcases hst with ⟨p, _, rfl⟩ | ⟨l, _, rfl⟩
        · simp only [starEval, Bool.and_eq_true, List.any_eq_true, Finset.mem_toList] at hst_eval
          rcases hst_eval with ⟨hzp, l, hl, hzl⟩
          exact ⟨p, l, (Finset.mem_filter.mp hl).2, hzp, hzl⟩
        · simp only [starEval, Bool.and_eq_true, List.any_eq_true, Finset.mem_toList] at hst_eval
          rcases hst_eval with ⟨⟨p, hp, hzp⟩, hzl⟩
          exact ⟨p, l, (Finset.mem_filter.mp hp).2.1, hzp, hzl⟩
      · rintro ⟨p, l, hpl, hzp, hzl⟩
        by_cases hpA : p ∈ A
        · refine ⟨Sum.inl (p, (NA p).toList), ?_, ?_⟩
          · simp only [stars, starsA, List.mem_append, List.mem_map, Finset.mem_toList]
            left
            exact ⟨p, Finset.mem_filter.mpr ⟨hpA, ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hpl⟩⟩⟩, rfl⟩
          · simp only [starEval, Bool.and_eq_true, List.any_eq_true, Finset.mem_toList]
            exact ⟨hzp, l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hpl⟩, hzl⟩
        · have hlB : l ∈ B := (hcov (p, l) hpl).resolve_left hpA
          refine ⟨Sum.inr (l, (NB l).toList), ?_, ?_⟩
          · simp only [stars, starsB, List.mem_append, List.mem_map, Finset.mem_toList]
            right
            exact ⟨l, Finset.mem_filter.mpr ⟨hlB, ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpl, hpA⟩⟩⟩, rfl⟩
          · simp only [starEval, Bool.and_eq_true, List.any_eq_true, Finset.mem_toList]
            exact ⟨⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpl, hpA⟩, hzp⟩, hzl⟩

/- The star construction above follows L-meta-2874. The matching and cover
   construction below follows the Hall argument of R-meta-2685-41. -/
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm

set_option maxHeartbeats 900000 in
theorem PEqualNP.Outside.L_meta_17681.StarSource.matchingCircuit : ∀ (n m : ℕ) (F : Finset (Fin n × Fin m)),
      ∃ (T : Finset (Fin n × Fin m)) (D : Circuit),
        T ⊆ F ∧ Set.InjOn Prod.fst (T : Set (Fin n × Fin m)) ∧
        Set.InjOn Prod.snd (T : Set (Fin n × Fin m)) ∧
        D.size ≤ F.card + T.card - 1 ∧ IsAO2 (n+m) D ∧
        ∀ x : Fin (n+m) → Bool, circuitFun (n+m) D x = decide
          (∃ p l, (p,l) ∈ F ∧ x (Fin.castAdd m p) = true ∧ x (Fin.natAdd n l) = true) := by
  classical
  have saturate {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (r : α → β → Prop) (A : Finset α) (B : Finset β)
      (cov : ∀ a b, r a b → a ∈ A ∨ b ∈ B)
      (minimal : ∀ (X : Finset α) (Y : Finset β),
        (∀ a b, r a b → a ∈ X ∨ b ∈ Y) → A.card+B.card ≤ X.card+Y.card) :
      ∃ f : A → β, Function.Injective f ∧ ∀ a : A, r a (f a) ∧ f a ∉ B := by
    classical
    let adj (a : A) := Finset.univ.filter fun b => r a b ∧ b ∉ B
    have hall (s : Finset A) : s.card ≤ (s.biUnion adj).card := by
      let X : Finset α := s.map (Function.Embedding.subtype _)
      let Y := s.biUnion adj
      have Xsub : X ⊆ A := by
        intro a ha
        obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
        exact i.property
      have replacement : ∀ a b, r a b → a ∈ A \ X ∨ b ∈ B ∪ Y := by
        intro a b h
        by_cases hb : b ∈ B
        · exact Or.inr (Finset.mem_union_left _ hb)
        have ha := (cov a b h).resolve_right hb
        by_cases hx : a ∈ X
        · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
          exact Or.inr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,hb⟩⟩))
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨ha,hx⟩)
      have bound := minimal _ _ replacement
      have card := Finset.card_sdiff_add_card_eq_card Xsub
      have union := Finset.card_union_le B Y
      have sizeX : X.card = s.card := Finset.card_map _
      change s.card ≤ Y.card
      omega
    obtain ⟨f,inj,mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' adj).mp hall
    exact ⟨f,inj,fun a => (Finset.mem_filter.mp (mem a)).2⟩

  have matchingCover (n m : ℕ) (E : Finset (Fin n × Fin m)) :
      ∃ (M : Finset (Fin n × Fin m)) (A : Finset (Fin n)) (B : Finset (Fin m)),
        M ⊆ E ∧ Set.InjOn Prod.fst (M : Set (Fin n × Fin m)) ∧
        Set.InjOn Prod.snd (M : Set (Fin n × Fin m)) ∧
        (∀ e ∈ E, e.1 ∈ A ∨ e.2 ∈ B) ∧ A.card+B.card ≤ M.card := by
    classical
    let cover (A : Finset (Fin n)) (B : Finset (Fin m)) :=
      ∀ a b, (a,b) ∈ E → a ∈ A ∨ b ∈ B
    have has : ∃ k, ∃ A B, cover A B ∧ A.card+B.card = k :=
      ⟨_,Finset.univ,∅,fun a _ _ => Or.inl (Finset.mem_univ a),rfl⟩
    obtain ⟨A,B,cov,least⟩ := Nat.find_spec has
    have minAB (X Y) (h : cover X Y) : A.card+B.card ≤ X.card+Y.card := by
      rw [least]
      exact Nat.find_min' has ⟨X,Y,h,rfl⟩
    obtain ⟨f,fi,hf⟩ := saturate (fun (a : Fin n) (b : Fin m) => (a,b) ∈ E) A B cov minAB
    obtain ⟨g,gi,hg⟩ := saturate (fun (b : Fin m) (a : Fin n) => (a,b) ∈ E) B A
      (fun b a h => (cov a b h).symm) (fun Y X h => by
        simpa only [Nat.add_comm] using minAB X Y (fun a b he => (h b a he).symm))
    let pair : A ⊕ B → Fin n × Fin m := Sum.elim (fun a => (a.val,f a)) (fun b => (g b,b.val))
    have first : Function.Injective (Prod.fst ∘ pair) := by
      intro i j eq
      cases i with
      | inl a =>
        cases j with
        | inl a' => exact congrArg Sum.inl (Subtype.ext eq)
        | inr b => exact False.elim ((hg b).2 ((show a.val = g b from eq) ▸ a.property))
      | inr b =>
        cases j with
        | inl a => exact False.elim ((hg b).2 ((show a.val = g b from eq.symm) ▸ a.property))
        | inr b' => exact congrArg Sum.inr (gi eq)
    have second : Function.Injective (Prod.snd ∘ pair) := by
      intro i j eq
      cases i with
      | inl a =>
        cases j with
        | inl a' => exact congrArg Sum.inl (fi eq)
        | inr b => exact False.elim ((hf a).2 ((show b.val = f a from eq.symm) ▸ b.property))
      | inr b =>
        cases j with
        | inl a => exact False.elim ((hf a).2 ((show b.val = f a from eq) ▸ b.property))
        | inr b' => exact congrArg Sum.inr (Subtype.ext eq)
    let M := Finset.univ.image pair
    refine ⟨M,A,B,?_,?_,?_,fun e he => cov _ _ he,?_⟩
    · intro e he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      cases i with
      | inl a => exact (hf a).1
      | inr b => exact (hg b).1
    · intro e he e' he' eq
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he'
      exact congrArg pair (first eq)
    · intro e he e' he' eq
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he'
      exact congrArg pair (second eq)
    · simp [M,Finset.card_image_of_injective _ (Function.Injective.of_comp first)]

  intro n m F
  obtain ⟨T,A,B,ss,hr,hc,cover,count⟩ := matchingCover n m F
  obtain ⟨D,_,dAO,db,de,_⟩ := PEqualNP.Outside.L_meta_17681.StarSource.stars n m F A B cover
  exact ⟨T,D,ss,hr,hc,by omega,dAO,de⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm

theorem PEqualNP.Outside.L_meta_17681.StarSource.matchingCircuitExplicit : ∀ (n m : ℕ) (F : Finset (Fin n × Fin m)),
      ∃ (T : Finset (Fin n × Fin m)) (D : Circuit),
        T ⊆ F ∧ (∀ e ∈ T, ∀ f ∈ T, e.1 = f.1 → e = f) ∧
        (∀ e ∈ T, ∀ f ∈ T, e.2 = f.2 → e = f) ∧
        D.size ≤ F.card + T.card - 1 ∧ IsAO2 (n+m) D ∧
        ∀ x : Fin (n+m) → Bool, circuitFun (n+m) D x = decide
          (∃ p l, (p,l) ∈ F ∧ x (Fin.castAdd m p) = true ∧ x (Fin.natAdd n l) = true) := by
  intro n m F
  obtain ⟨T,D,ss,hr,hc,hd,ha,hf⟩ := PEqualNP.Outside.L_meta_17681.StarSource.matchingCircuit n m F
  exact ⟨T,D,ss,fun e he f h eq => hr he h eq,fun e he f h eq => hc he h eq,hd,ha,hf⟩

namespace PEqualNP.Outside.L_meta_17681

open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.MetaComplexity
  PEqualNP.MetaComplexity.NestedCover

private def wire {n : ℕ} (C : Circuit) (x : Fin n → Bool) (w : ℕ) : Bool :=
  (C.wires (List.ofFn x)).getD w false

private lemma wiresLen {n : ℕ} (C : Circuit) (x : Fin n → Bool) :
    (C.wires (List.ofFn x)).length = n + C.size := by
  unfold Circuit.wires Circuit.size
  have h (gs : List Gate) (w : List Bool) :
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w).length =
        w.length + gs.length := by
    induction gs generalizing w with
    | nil => simp
    | cons g gs ih => rw [List.foldl_cons, ih]; simp; omega
  rw [h]
  simp

private lemma gateGet {C : Circuit} {j : ℕ} (hj : j < C.size) :
    gateAt C j = C.gates[j]'hj := by
  simp [gateAt, List.getD, List.getElem?_eq_getElem hj]

private lemma gateSpec {n : ℕ} {C : Circuit} (hc : IsAO2 n C) {j : ℕ} (hj : j < C.size) :
    ∃ (op : GateOp) (a b : ℕ), gateAt C j = ⟨op, [a, b]⟩ ∧
      (op = .and ∨ op = .or) ∧ a < n + j ∧ b < n + j := by
  have hm : gateAt C j ∈ C.gates := gateGet hj ▸ List.getElem_mem hj
  have hlen := hc.2.2 _ hm
  have ht : ∀ L : List ℕ, L.length = 2 → ∃ a b, L = [a,b] := by
    intro L h
    match L with
    | [a,b] => exact ⟨a,b,rfl⟩
    | [] | [_] | _ :: _ :: _ :: _ => simp at h
  obtain ⟨a,b,hi⟩ := ht _ hlen
  have hg : gateAt C j = ⟨(gateAt C j).op, [a,b]⟩ := by
    exact congrArg (Gate.mk (gateAt C j).op) hi
  exact ⟨_, a, b, hg, hc.1 _ hm,
    hc.2.1 j hj a (by rw [hi]; simp), hc.2.1 j hj b (by rw [hi]; simp)⟩

private def push (n : ℕ) (C : Circuit) (op : GateOp) (a b : ℕ) : Circuit :=
  ⟨C.gates ++ [⟨op, [a, b]⟩], n + C.size⟩

private lemma pushSize (n : ℕ) (C : Circuit) (op : GateOp) (a b : ℕ) :
    (push n C op a b).size = C.size + 1 := by simp [push, Circuit.size]

private lemma pushLegal {n : ℕ} {C : Circuit} (hc : IsAO2 n C)
    {op : GateOp} (hop : op = .and ∨ op = .or) {a b : ℕ}
    (ha : a < n + C.size) (hb : b < n + C.size) :
    IsAO2 n (push n C op a b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hc.1 g hg
    · have e := List.mem_singleton.mp hg
      simpa [e] using hop
  · intro j hj w hw
    have hj' : j < C.size + 1 := by rw [← pushSize n C op a b]; exact hj
    rw [gateGet hj] at hw
    by_cases h : j < C.size
    · rw [show (push n C op a b).gates[j]'hj = C.gates[j]'h from
        List.getElem_append_left h] at hw
      exact hc.2.1 j h w (by rwa [gateGet h])
    · have e : j = C.size := by omega
      subst j
      have hlast : (push n C op a b).gates[C.size]'hj = ⟨op, [a,b]⟩ := by
        simp [push, Circuit.size]
      rw [hlast] at hw
      rcases (show w = a ∨ w = b from by simpa using hw) with rfl | rfl
      · exact ha
      · exact hb
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hc.2.2 g hg
    · simp [List.mem_singleton.mp hg]

private lemma pushWires {n : ℕ} (C : Circuit) (op : GateOp) (a b : ℕ) (x : Fin n → Bool) :
    (push n C op a b).wires (List.ofFn x) =
      C.wires (List.ofFn x) ++ [op.eval [wire C x a, wire C x b]] := by
  simp [push, Circuit.wires, List.foldl_append, wire]

private lemma pushOld {n : ℕ} (C : Circuit) (op : GateOp) (a b : ℕ)
    (x : Fin n → Bool) {w : ℕ} (hw : w < n + C.size) :
    wire (push n C op a b) x w = wire C x w := by
  unfold wire
  rw [pushWires, List.getD_append _ _ _ _ (by rwa [wiresLen])]

private lemma pushNew {n : ℕ} (C : Circuit) (op : GateOp) (a b : ℕ) (x : Fin n → Bool) :
    wire (push n C op a b) x (n + C.size) = op.eval [wire C x a, wire C x b] := by
  conv_lhs => unfold wire; rw [pushWires, ← wiresLen C x]
  simp

private def firstGates (C : Circuit) (k : ℕ) : Circuit := ⟨C.gates.take k, 0⟩

private lemma prefixNext {C : Circuit} {k : ℕ} (hk : k < C.size) :
    (firstGates C (k + 1)).gates = (firstGates C k).gates ++ [gateAt C k] := by
  rw [gateGet hk]
  exact List.take_succ_eq_append_getElem hk

private lemma prefixSize {C : Circuit} {k : ℕ} (hk : k ≤ C.size) :
    (firstGates C k).size = k := by simp [firstGates, Circuit.size, Nat.min_eq_left (show k ≤ C.gates.length from hk)]

private lemma prefixOld {n k : ℕ} {C : Circuit} (hk : k < C.size) (x : Fin n → Bool)
    {w : ℕ} (hw : w < n + k) :
    wire (firstGates C (k + 1)) x w = wire (firstGates C k) x w := by
  unfold wire Circuit.wires
  rw [prefixNext hk, List.foldl_append]
  exact List.getD_append _ _ _ _ (by
    change w < ((firstGates C k).wires (List.ofFn x)).length
    rwa [wiresLen, prefixSize (Nat.le_of_lt hk)])

private lemma prefixNew {n k a b : ℕ} {C : Circuit} {op : GateOp}
    (hk : k < C.size) (hg : gateAt C k = ⟨op, [a,b]⟩) (x : Fin n → Bool) :
    wire (firstGates C (k + 1)) x (n + k) =
      op.eval [wire (firstGates C k) x a, wire (firstGates C k) x b] := by
  calc
    _ = wire (push n (firstGates C k) op a b) x (n + (firstGates C k).size) := by
      unfold wire Circuit.wires
      rw [prefixNext hk, hg, prefixSize (Nat.le_of_lt hk)]
      rfl
    _ = _ := pushNew _ _ _ _ _

private def pinned {n : ℕ} (v : Fin n) (x : Fin n → Bool) (w : Fin n) : Bool :=
  if w = v then false else x w

private def read {n : ℕ} (C : Circuit) (x : Fin n → Bool) (w : Option ℕ) : Bool :=
  w.elim false (wire C x)

private def available (bound : ℕ) (w : Option ℕ) : Prop :=
  ∀ a, w = some a → a < bound

private lemma advance {n : ℕ} {C : Circuit} (hc : IsAO2 n C)
    {op : GateOp} (hop : op = .and ∨ op = .or) {a b : Option ℕ}
    (ha : available (n + C.size) a) (hb : available (n + C.size) b) :
    ∃ (S : Circuit) (u : Option ℕ), IsAO2 n S ∧ available (n + S.size) u ∧
      C.size ≤ S.size ∧ S.size ≤ C.size + 1 ∧
      ((a = none ∨ b = none) → S.size = C.size) ∧
      (op = .and → a = none ∨ b = none → u = none) ∧
      (∀ x : Fin n → Bool, read S x u = op.eval [read C x a, read C x b]) ∧
      (∀ (x : Fin n → Bool) w, available (n + C.size) w → read S x w = read C x w) := by
  cases a with
  | none =>
    rcases hop with rfl | rfl
    · exact ⟨C, none, hc, by simp [available], le_rfl, by omega, fun _ => rfl,
        fun _ _ => rfl, by simp [read, GateOp.eval], fun _ _ _ => rfl⟩
    · exact ⟨C, b, hc, hb, le_rfl, by omega, fun _ => rfl,
        by simp, by simp [read, GateOp.eval], fun _ _ _ => rfl⟩
  | some a =>
    cases b with
    | none =>
      rcases hop with rfl | rfl
      · exact ⟨C, none, hc, by simp [available], le_rfl, by omega, fun _ => rfl,
          fun _ _ => rfl, by simp [read, GateOp.eval], fun _ _ _ => rfl⟩
      · exact ⟨C, some a, hc, ha, le_rfl, by omega, fun _ => rfl,
          by simp, by simp [read, GateOp.eval], fun _ _ _ => rfl⟩
    | some b =>
      let S := push n C op a b
      have hs : S.size = C.size + 1 := pushSize _ _ _ _ _
      refine ⟨S, some (n + C.size), pushLegal hc hop (ha _ rfl) (hb _ rfl), ?_,
        by omega, by omega, by simp, by simp, pushNew _ _ _ _, ?_⟩
      · intro w hw
        injection hw with e
        omega
      · intro x w hw
        cases w with
        | none => rfl
        | some w => exact pushOld _ _ _ _ _ (hw _ rfl)

private lemma cutPrefix {n : ℕ} {C : Circuit} (hc : IsAO2 n C)
    (v : Fin n) (Z D : Finset ℕ)
    (hzin : ∀ w < n, w ∈ Z → w = v.val)
    (hzg : ∀ j < C.size, n + j ∈ Z →
      (gateAt C j).op = .and ∧ ∃ w ∈ (gateAt C j).inputs, w ∈ Z)
    (hdg : ∀ j ∈ D, ∃ w ∈ (gateAt C j).inputs, w ∈ Z) :
    ∀ k ≤ C.size, ∃ (S : Circuit) (loc : ℕ → Option ℕ), IsAO2 n S ∧
      S.size + ((Finset.range k).filter (· ∈ D)).card ≤ k ∧
      (∀ w < n + k, available (n + S.size) (loc w)) ∧
      (∀ w < n + k, w ∈ Z → loc w = none) ∧
      ∀ x w, w < n + k → read S x (loc w) = wire (firstGates C k) (pinned v x) w := by
  intro k
  induction k with
  | zero =>
    intro _
    let loc (w : ℕ) : Option ℕ := if w = v.val then none else some w
    refine ⟨⟨[], 0⟩, loc, ⟨by simp [PEqualNP.EdgeOwnership.AndOrOnly],
      by simp [ReadsBack], by simp⟩, by simp [Circuit.size], ?_, ?_, ?_⟩
    · intro w hw a ha
      by_cases e : w = v.val
      · simp [loc, e] at ha
      · have : w = a := by simpa [loc, e] using ha
        simp [Circuit.size]; omega
    · intro w hw hz
      simp [loc, hzin w (by omega) hz]
    · intro x w hw
      have h : w < n := by omega
      have he : (⟨w,h⟩ : Fin n) = v ↔ w = v.val := Fin.ext_iff
      by_cases e : w = v.val <;>
        simp [loc, e, read, wire, Circuit.wires, firstGates, pinned, he, List.getD, h]
  | succ k ih =>
    intro hk
    have hk' : k < C.size := by omega
    obtain ⟨S, loc, hs, cost, av, z, ev⟩ := ih (by omega)
    obtain ⟨op, a, b, hg, hop, ha, hb⟩ := gateSpec hc hk'
    obtain ⟨T, u, ht, uav, grow, cost1, cost0, uz, eu, preserve⟩ :=
      advance hs hop (av a ha) (av b hb)
    have zeroInput (h : ∃ w ∈ (gateAt C k).inputs, w ∈ Z) :
        loc a = none ∨ loc b = none := by
      obtain ⟨w, hw, hz⟩ := h
      rw [hg] at hw
      rcases (show w = a ∨ w = b from by simpa using hw) with rfl | rfl
      · exact Or.inl (z _ ha hz)
      · exact Or.inr (z _ hb hz)
    let newLoc (w : ℕ) := if w = n + k then u else loc w
    refine ⟨T, newLoc, ht, ?_, ?_, ?_, ?_⟩
    · rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
        have := cost0 (zeroInput (hdg k h))
        omega
      · omega
    · intro w hw q hq
      by_cases e : w = n + k
      · exact uav q (by simpa [newLoc, e] using hq)
      · have := av w (by omega) q (by simpa [newLoc, e] using hq)
        omega
    · intro w hw hz
      by_cases e : w = n + k
      · subst w
        obtain ⟨hand, hin⟩ := hzg k hk' hz
        rw [hg] at hand
        simp [newLoc, uz hand (zeroInput hin)]
      · simp [newLoc, e, z w (by omega) hz]
    · intro x w hw
      by_cases e : w = n + k
      · subst w
        simp only [newLoc, ite_eq_left rfl, eu, prefixNew hk' hg, ev x a ha, ev x b hb]
      · have hw' : w < n + k := by omega
        rw [prefixOld hk' _ hw', show newLoc w = loc w by simp [newLoc, e],
          preserve x _ (av w hw'), ev x w hw']

private lemma cutCircuit {n : ℕ} {C : Circuit} (hc : IsAO2 n C)
    (v : Fin n) (Z D : Finset ℕ)
    (hzin : ∀ w < n, w ∈ Z → w = v.val)
    (hzg : ∀ j < C.size, n + j ∈ Z →
      (gateAt C j).op = .and ∧ ∃ w ∈ (gateAt C j).inputs, w ∈ Z)
    (hdg : ∀ j ∈ D, ∃ w ∈ (gateAt C j).inputs, w ∈ Z)
    (hd : ∀ j ∈ D, j < C.size) :
    ∃ (S : Circuit) (u : Option ℕ), IsAO2 n S ∧ S.size + D.card ≤ C.size ∧
      available (n + S.size) u ∧ ∀ x, read S x u = circuitFun n C (pinned v x) := by
  obtain ⟨S, loc, hs, cost, av, _, ev⟩ := cutPrefix hc v Z D hzin hzg hdg _ le_rfl
  have hD : (Finset.range C.size).filter (· ∈ D) = D := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨hd _ h, h⟩⟩
  rw [hD] at cost
  by_cases ho : C.output < n + C.size
  · refine ⟨S, loc C.output, hs, cost, av _ ho, fun x => ?_⟩
    have hp : (firstGates C C.size).gates = C.gates := by simp [firstGates, Circuit.size]
    simpa only [wire, Circuit.wires, hp, circuitFun, Circuit.eval] using ev x _ ho
  · refine ⟨S, none, hs, cost, by simp [available], fun x => ?_⟩
    change false = wire C (pinned v x) C.output
    unfold wire
    rw [List.getD_eq_default _ _ (by rw [wiresLen]; omega)]

private lemma memReaders {n j k : ℕ} {C : Circuit} :
    k ∈ readers n C j ↔ k < C.size ∧ n + j ∈ (gateAt C k).inputs := by
  simp [readers, Circuit.size]

private lemma cutMany {n d : ℕ} {C : Circuit} (hc : IsAO2 n C) (v : Fin n)
    (h : let R := readers 0 C v.val
      d < R.card ∨ d = R.card ∧ ∃ g ∈ R,
        (gateAt C g).op = .and ∧ ¬ readers n C g ⊆ R) :
    ∃ (S : Circuit) (u : Option ℕ), IsAO2 n S ∧ S.size + d < C.size ∧
      available (n + S.size) u ∧ ∀ x, read S x u = circuitFun n C (pinned v x) := by
  let R := readers 0 C v.val
  change d < R.card ∨ d = R.card ∧ ∃ g ∈ R,
    (gateAt C g).op = .and ∧ ¬ readers n C g ⊆ R at h
  have hr (j) (hj : j ∈ R) : j < C.size ∧ v.val ∈ (gateAt C j).inputs := by
    simpa only [R, memReaders, Nat.zero_add] using hj
  rcases h with h | ⟨he, g, hg, hand, hsub⟩
  · obtain ⟨S,u,hs,hcst,hu,hev⟩ := cutCircuit hc v {v.val} R
      (by simp) (by intro j hj hz; simp at hz; have := v.isLt; omega)
      (fun j hj => ⟨v.val, (hr j hj).2, by simp⟩) (fun j hj => (hr j hj).1)
    exact ⟨S,u,hs,by omega,hu,hev⟩
  · obtain ⟨k,hk,hkr⟩ := Finset.not_subset.mp hsub
    have hk' := memReaders.mp hk
    have hz (w : ℕ) : w ∈ ({v.val, n + g} : Finset ℕ) ↔ w = v.val ∨ w = n + g := by simp
    obtain ⟨S,u,hs,hcst,hu,hev⟩ :=
      cutCircuit hc v {v.val, n + g} (insert k R) (by
        intro w hw hm
        rcases (hz w).mp hm with e | e
        · exact e
        · omega) (by
        intro j hj hm
        have hv := v.isLt
        have e : j = g := by rcases (hz _).mp hm with h | h <;> omega
        subst j
        exact ⟨hand, v.val, (hr _ hg).2, by simp⟩) (by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ⟨n + g, hk'.2, by simp⟩
        · exact ⟨v.val, (hr _ hj).2, by simp⟩) (by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hk'.1
        · exact (hr _ hj).1)
    rw [Finset.card_insert_of_notMem hkr, ← he] at hcst
    exact ⟨S,u,hs,by omega,hu,hev⟩

private lemma inputWire {n : ℕ} (C : Circuit) (x : Fin n → Bool) (a : Fin n) :
    wire C x a.val = x a := by
  unfold wire Circuit.wires
  have h (gs : List Gate) (w : List Bool) (hw : a.val < w.length) :
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w).getD
        a.val false = w.getD a.val false := by
    induction gs generalizing w with
    | nil => rfl
    | cons g gs ih =>
      rw [List.foldl_cons, ih, List.getD_append _ _ _ _ hw]
      simp; omega
  rw [h _ _ (by simp)]
  simp

private lemma orList {n : ℕ} {C : Circuit} (hc : IsAO2 n C) :
    ∀ (tail : List (Fin n)) (a : Fin n),
    ∃ (S : Circuit) (u : ℕ), IsAO2 n S ∧ S.size = C.size + tail.length ∧
      u < n + S.size ∧
      (∀ x : Fin n → Bool, wire S x u = (a :: tail).any x) ∧
      ∀ (x : Fin n → Bool) w, available (n + C.size) w → read S x w = read C x w := by
  intro tail
  induction tail with
  | nil =>
    intro a
    refine ⟨C, a, hc, by simp, by have := a.isLt; omega, ?_, fun _ _ _ => rfl⟩
    intro x
    simpa using inputWire C x a
  | cons b tail ih =>
    intro a
    obtain ⟨S,u,hs,hlen,hu,hev,hpres⟩ := ih b
    let T := push n S .or a.val u
    have ha : a.val < n + S.size := by have := a.isLt; omega
    have ht : T.size = S.size + 1 := pushSize _ _ _ _ _
    refine ⟨T, n + S.size, pushLegal hs (Or.inr rfl) ha hu, ?_, by omega, ?_, ?_⟩
    · simp only [ht, hlen, List.length_cons]; omega
    · intro x
      rw [show wire T x (n + S.size) = _ from pushNew S .or a.val u x, inputWire, hev]
      simp [GateOp.eval]
    · intro x w hw
      rw [← hpres x w hw]
      cases w with
      | none => rfl
      | some w => exact pushOld _ _ _ _ _ (by have := hw w rfl; omega)

private def withOutput (n : ℕ) (C : Circuit) (u : Option ℕ) : Circuit :=
  ⟨C.gates, u.getD (n + C.size)⟩

private lemma withOutputLegal {n : ℕ} {C : Circuit} (hc : IsAO2 n C) (u : Option ℕ) :
    IsAO2 n (withOutput n C u) :=
  hc

private lemma withOutputEval {n : ℕ} (C : Circuit) (u : Option ℕ) (x : Fin n → Bool) :
    circuitFun n (withOutput n C u) x = read C x u := by
  cases u with
  | some u => rfl
  | none =>
    change wire C x (n + C.size) = false
    unfold wire
    rw [List.getD_eq_default _ _ (by rw [wiresLen])]

private lemma restore {n : ℕ} {C : Circuit} (hc : IsAO2 n C)
    (v a : Fin n) (tail : List (Fin n)) (base : Option ℕ)
    (hb : available (n + C.size) base) :
    ∃ S : Circuit, IsAO2 n S ∧ S.size ≤ C.size + tail.length + 2 ∧
      ∀ x, circuitFun n S x = (read C x base || (x v && (a :: tail).any x)) := by
  obtain ⟨S,u,hs,hlen,hu,hev,hpres⟩ := orList hc tail a
  let T := push n S .and v.val u
  have ht : T.size = S.size + 1 := pushSize _ _ _ _ _
  have hv : v.val < n + S.size := by have := v.isLt; omega
  have ht' : IsAO2 n T := pushLegal hs (Or.inl rfl) hv hu
  have hbase : available (n + T.size) base := by
    intro w hw
    have := hb _ hw
    omega
  obtain ⟨U,out,hU,_,_,hsz,_,_,he,hp⟩ :=
    advance ht' (op := .or) (Or.inr rfl) hbase
      (show available (n + T.size) (some (n + S.size)) from by
        intro w hw; injection hw with e; omega)
  refine ⟨withOutput n U out, withOutputLegal hU _, ?_, fun x => ?_⟩
  · change U.size ≤ _
    omega
  · rw [withOutputEval, he]
    have old : read T x base = read S x base := by
      cases base with
      | none => rfl
      | some w => exact pushOld _ _ _ _ _ (by have := hb w rfl; omega)
    rw [old, hpres x _ hb]
    change GateOp.or.eval [read C x base, wire T x (n + S.size)] = _
    rw [show wire T x (n + S.size) = _ from pushNew S .and v.val u x, inputWire, hev]
    simp [GateOp.eval]

private def leftEnd {l r : ℕ} (e : Fin l × Fin r) : Fin (l + r) := e.1.castAdd r

private def rightEnd {l r : ℕ} (e : Fin l × Fin r) : Fin (l + r) := e.2.natAdd l

private lemma endsNe {l r : ℕ} (e f : Fin l × Fin r) : leftEnd e ≠ rightEnd f := by
  intro h
  have he := congrArg Fin.val h
  change e.1.val = l + f.2.val at he
  have := e.1.isLt
  omega

private lemma leftEq {l r : ℕ} {e f : Fin l × Fin r} (h : leftEnd e = leftEnd f) :
    e.1 = f.1 :=
  Fin.ext (congrArg (fun z : Fin (l + r) => z.val) h)

private lemma rightEq {l r : ℕ} {e f : Fin l × Fin r} (h : rightEnd e = rightEnd f) :
    e.2 = f.2 := by
  apply Fin.ext
  have he := congrArg Fin.val h
  change l + e.2.val = l + f.2.val at he
  omega

private def linked {l r : ℕ} (v w : Fin (l + r)) (e : Fin l × Fin r) : Prop :=
  v = leftEnd e ∧ w = rightEnd e ∨ w = leftEnd e ∧ v = rightEnd e

private lemma sameEdge {l r : ℕ} {v w : Fin (l + r)} {e f : Fin l × Fin r}
    (he : linked v w e) (hf : linked v w f) : e = f := by
  rcases he with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rcases hf with ⟨hc,hd⟩ | ⟨hc,hd⟩
  · exact Prod.ext (leftEq (ha.symm.trans hc)) (rightEq (hb.symm.trans hd))
  · exact (endsNe e f (ha.symm.trans hd)).elim
  · exact (endsNe f e (hc.symm.trans hb)).elim
  · exact Prod.ext (leftEq (ha.symm.trans hc)) (rightEq (hb.symm.trans hd))

private lemma sameNeighbor {l r : ℕ} {v w w' : Fin (l + r)} {e : Fin l × Fin r}
    (he : linked v w e) (hf : linked v w' e) : w = w' := by
  rcases he with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rcases hf with ⟨hc,hd⟩ | ⟨hc,hd⟩
  · exact hb.trans hd.symm
  · exact (endsNe e e (ha.symm.trans hd)).elim
  · exact (endsNe e e (hc.symm.trans hb)).elim
  · exact ha.trans hc.symm

private noncomputable def neighbors {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    Finset (Fin n) := (G.neighborSet v).toFinite.toFinset

private lemma memNeighbors {n : ℕ} {G : SimpleGraph (Fin n)} {v w : Fin n} :
    w ∈ neighbors G v ↔ G.Adj v w := by
  simp [neighbors]

private lemma neighborsCard {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (neighbors G v).card = (G.neighborSet v).ncard := by
  exact (Set.ncard_eq_toFinset_card _ _).symm

private lemma chooseEdge {l r : ℕ} {E M : Finset (Fin l × Fin r)}
    {G : SimpleGraph (Fin (l + r))} (v : Fin (l + r))
    (adj : ∀ v w, G.Adj v w ↔ ∃ e ∈ E, linked v w e)
    (ml : ∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 → e = f)
    (mr : ∀ e ∈ M, ∀ f ∈ M, e.2 = f.2 → e = f)
    (hd : 2 ≤ (neighbors G v).card) :
    ∃ w ∈ neighbors G v, ∃ e ∈ E, e ∉ M ∧ linked v w e := by
  obtain ⟨w, hw, z, hz, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (neighbors G v).card)
  obtain ⟨e,he,hel⟩ := (adj _ _).mp (memNeighbors.mp hw)
  obtain ⟨f,hf,hfl⟩ := (adj _ _).mp (memNeighbors.mp hz)
  by_cases hem : e ∈ M
  · refine ⟨z,hz,f,hf,?_,hfl⟩
    intro hfm
    apply hne
    have h : e = f := by
      rcases hel with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rcases hfl with ⟨hc,hd⟩ | ⟨hc,hd⟩
      · exact ml e hem f hfm (leftEq (ha.symm.trans hc))
      · exact (endsNe e f (ha.symm.trans hd)).elim
      · exact (endsNe f e (hc.symm.trans hb)).elim
      · exact mr e hem f hfm (rightEq (hb.symm.trans hd))
    exact sameNeighbor hel (h ▸ hfl)
  · exact ⟨w,hw,e,he,hem,hel⟩

private def onEdge {l r : ℕ} (x : Fin (l + r) → Bool) (e : Fin l × Fin r) : Prop :=
  x (leftEnd e) = true ∧ x (rightEnd e) = true

private def edgeFun {l r : ℕ} (E : Finset (Fin l × Fin r)) (x : Fin (l + r) → Bool) : Bool :=
  decide (∃ (i : Fin l) (j : Fin r), (i,j) ∈ E ∧ x (i.castAdd r) = true ∧ x (j.natAdd l) = true)

private lemma edgeTrue {l r : ℕ} {E : Finset (Fin l × Fin r)} {x : Fin (l + r) → Bool} :
    edgeFun E x = true ↔ ∃ e ∈ E, onEdge x e := by
  rw [edgeFun, decide_eq_true_iff]
  exact ⟨fun ⟨i,j,h,hx,hy⟩ => ⟨(i,j),h,hx,hy⟩,
    fun ⟨e,h,hx,hy⟩ => ⟨e.1,e.2,h,hx,hy⟩⟩

private lemma pinEdge {l r : ℕ} {e : Fin l × Fin r} {v : Fin (l + r)} {x : Fin (l + r) → Bool} :
    onEdge (pinned v x) e ↔ v ≠ leftEnd e ∧ v ≠ rightEnd e ∧ onEdge x e := by
  rw [ne_comm (a := v) (b := leftEnd e), ne_comm (a := v) (b := rightEnd e)]
  by_cases hl : leftEnd e = v <;> by_cases hr : rightEnd e = v <;>
    simp [onEdge, pinned, hl, hr]

private lemma eraseSpec {l r : ℕ} {E : Finset (Fin l × Fin r)} {G : SimpleGraph (Fin (l + r))}
    (adj : ∀ v w, G.Adj v w ↔ ∃ e ∈ E, linked v w e)
    {v w₀ : Fin (l + r)} {e₀ : Fin l × Fin r} (hl : linked v w₀ e₀)
    {x : Fin (l + r) → Bool} :
    ((∃ e ∈ E, onEdge (pinned v x) e) ∨
      x v = true ∧ ∃ w ∈ (neighbors G v).erase w₀, x w = true) ↔
      ∃ e ∈ E.erase e₀, onEdge x e := by
  constructor
  · rintro (⟨e,he,hx⟩ | ⟨hv,w,hw,hx⟩)
    · obtain ⟨ha,hb,h⟩ := pinEdge.mp hx
      refine ⟨e, Finset.mem_erase.mpr ⟨?_,he⟩, h⟩
      rintro rfl
      exact hl.elim (fun h => ha h.1) (fun h => hb h.2)
    · obtain ⟨e,he,h⟩ := (adj _ _).mp (memNeighbors.mp (Finset.mem_of_mem_erase hw))
      refine ⟨e, Finset.mem_erase.mpr ⟨?_,he⟩, ?_⟩
      · rintro rfl
        exact (Finset.mem_erase.mp hw).1 (sameNeighbor h hl)
      · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ⟨hv,hx⟩
        · exact ⟨hx,hv⟩
  · rintro ⟨e,he,hx⟩
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp he
    by_cases ha : v = leftEnd e
    · have h : linked v (rightEnd e) e := Or.inl ⟨ha,rfl⟩
      refine Or.inr ⟨ha.symm ▸ hx.1, rightEnd e, Finset.mem_erase.mpr ⟨?_,?_⟩, hx.2⟩
      · intro eq
        exact hne (sameEdge (eq ▸ h) hl)
      · exact memNeighbors.mpr ((adj _ _).mpr ⟨e,hm,h⟩)
    · by_cases hb : v = rightEnd e
      · have h : linked v (leftEnd e) e := Or.inr ⟨rfl,hb⟩
        refine Or.inr ⟨hb.symm ▸ hx.2, leftEnd e, Finset.mem_erase.mpr ⟨?_,?_⟩, hx.1⟩
        · intro eq
          exact hne (sameEdge (eq ▸ h) hl)
        · exact memNeighbors.mpr ((adj _ _).mpr ⟨e,hm,h⟩)
      · exact Or.inl ⟨e,hm,pinEdge.mpr ⟨ha,hb,hx⟩⟩

private lemma solve {l r : ℕ} (E M : Finset (Fin l × Fin r)) (C : Circuit)
    (G : SimpleGraph (Fin (l + r)))
    (adj : ∀ v w, G.Adj v w ↔ ∃ e ∈ E, linked v w e)
    (hc : IsAO2 (l + r) C)
    (hev : ∀ x, circuitFun (l + r) C x = edgeFun E x)
    (ml : ∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 → e = f)
    (mr : ∀ e ∈ M, ∀ f ∈ M, e.2 = f.2 → e = f)
    (v : Fin (l + r)) (hd : 2 ≤ (G.neighborSet v).ncard)
    (h : let d := (G.neighborSet v).ncard
      let R := readers 0 C v.val
      d < R.card ∨ d = R.card ∧ ∃ g ∈ R,
        (gateAt C g).op = .and ∧ ¬ readers (l + r) C g ⊆ R) :
    ∃ e ∈ E, e ∉ M ∧ ∃ S : Circuit, S.size < C.size ∧
      IsAO2 (l + r) S ∧ ∀ x, circuitFun (l + r) S x = edgeFun (E.erase e) x := by
  let N := neighbors G v
  have hN : N.card = (G.neighborSet v).ncard := neighborsCard _ _
  have hd' : 2 ≤ N.card := by omega
  obtain ⟨w,hw,e,he,hem,hl⟩ := chooseEdge v adj ml mr hd'
  let W := N.erase w
  have hW : W.card = N.card - 1 := Finset.card_erase_of_mem hw
  have hpos : 0 < W.card := by omega
  obtain ⟨a,tail,hlist⟩ : ∃ a tail, W.toList = a :: tail := by
    cases eq : W.toList with
    | nil =>
      have hz : W.card = 0 := by rw [← Finset.length_toList, eq]; rfl
      omega
    | cons a tail => exact ⟨a,tail,rfl⟩
  have ht : W.card = tail.length + 1 := by
    rw [← Finset.length_toList, hlist]
    rfl
  obtain ⟨S,base,hs,hsz,hav,hspec⟩ := cutMany hc v h
  obtain ⟨T,ht',htsz,htspec⟩ := restore hs v a tail base hav
  refine ⟨e,he,hem,T,by omega,ht',fun x => ?_⟩
  have hAny : (a :: tail).any x = true ↔ ∃ z ∈ W, x z = true := by
    rw [← hlist, List.any_eq_true]
    simp only [Finset.mem_toList]
  apply Bool.eq_iff_iff.mpr
  rw [htspec, hspec, hev, Bool.or_eq_true, Bool.and_eq_true, edgeTrue, hAny, edgeTrue]
  exact eraseSpec adj hl


private def graph {a b : Nat} (E : Finset (Fin a × Fin b)) : SimpleGraph (Fin (a+b)) :=
  SimpleGraph.fromRel fun u v => ∃ e ∈ E, u = leftEnd e ∧ v = rightEnd e

private def computes {a b : Nat} (E : Finset (Fin a × Fin b)) (C : Circuit) : Prop :=
  IsAO2 (a+b) C ∧ circuitFun (a+b) C = PEqualNP.ReadTwo.fpl a (fun i j => (i,j) ∈ E)

private def leaf {a b : Nat} (E : Finset (Fin a × Fin b)) (e : Fin a × Fin b) : Prop :=
  (∀ f ∈ E, f.1 = e.1 → f = e) ∨ ∀ f ∈ E, f.2 = e.2 → f = e

private def goodEdges {a b : Nat} (E : Finset (Fin a × Fin b)) (C : Circuit) : Set (Fin a × Fin b) :=
  {e | e ∈ E ∧ (leaf E e ∨ ∃ D : Circuit, D.size < C.size ∧ computes (E.erase e) D)}

private def regular {a b : Nat} (E : Finset (Fin a × Fin b)) (C : Circuit) : Prop :=
  ∀ v : Fin (a+b), let d := ((graph E).neighborSet v).ncard
    let R := readers 0 C v.val
    2 ≤ d → R.card ≤ d ∧ (d = R.card → ∀ g ∈ R, (gateAt C g).op = .and → readers (a+b) C g ⊆ R)

private theorem adj_graph {a b : Nat} (E : Finset (Fin a × Fin b)) (u v : Fin (a+b)) :
    (graph E).Adj u v ↔ ∃ e ∈ E, linked u v e := by
  constructor
  · rintro ⟨_, ⟨e,he,hu,hv⟩ | ⟨e,he,hv,hu⟩⟩
    · exact ⟨e,he,Or.inl ⟨hu,hv⟩⟩
    · exact ⟨e,he,Or.inr ⟨hv,hu⟩⟩
  · rintro ⟨e,he,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact ⟨endsNe e e,Or.inl ⟨e,he,rfl,rfl⟩⟩
    · exact ⟨(endsNe e e).symm,Or.inr ⟨e,he,rfl,rfl⟩⟩

theorem matchingForcesReaders {a b : Nat} (E : Finset (Fin a × Fin b)) (C : Circuit)
    (rep : computes E C) (p : Set.InjOn Prod.fst (goodEdges E C))
    (q : Set.InjOn Prod.snd (goodEdges E C)) : regular E C := by
  classical
  let M := Finset.univ.filter (fun f => f ∈ goodEdges E C)
  have mem (f : Fin a × Fin b) : f ∈ M ↔ f ∈ goodEdges E C := by simp [M]
  have ml : ∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 → e = f :=
    fun e he f hf h => p ((mem e).mp he) ((mem f).mp hf) h
  have mr : ∀ e ∈ M, ∀ f ∈ M, e.2 = f.2 → e = f :=
    fun e he f hf h => q ((mem e).mp he) ((mem f).mp hf) h
  unfold regular
  intro v
  dsimp only
  intro hd
  let R := readers 0 C v.val
  let d := ((graph E).neighborSet v).ncard
  have impossible (bad : d < R.card ∨ d = R.card ∧ ∃ g ∈ R,
      (gateAt C g).op = .and ∧ ¬readers (a+b) C g ⊆ R) : False := by
    obtain ⟨e,he,out,S,small,legal,ev⟩ := solve E M C (graph E) (adj_graph E) rep.1
      (fun x => congrFun rep.2 x) ml mr v hd bad
    exact out ((mem e).mpr ⟨he,Or.inr ⟨S,small,legal,funext ev⟩⟩)
  constructor
  · exact le_of_not_gt (fun h => impossible (Or.inl h))
  · intro eq g hg hOp
    by_contra no
    exact impossible (Or.inr ⟨eq,g,hg,hOp,no⟩)

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 4096 in
theorem pinOne : ∀ (x1 : ℕ) (x2 : Fin x1) (x3 : ℕ) (x4 : PEqualNP.CircuitLowerBounds.Circuit), x4.size = x3 → PEqualNP.TopForm.IsAO2 x1 x4 → (∃ (x7 : Fin x1 → Bool) (x8 : Fin x1 → Bool), x4.eval (List.ofFn (Function.update x7 x2 Bool.false)) ≠ x4.eval (List.ofFn (Function.update x8 x2 Bool.false))) → ∃ (x8 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.TopForm.IsAO2 x1 x8 ∧ x8.size ≤ x4.size ∧ ((∃ (x9 : Fin x1 → Bool), x4.eval (List.ofFn x9) ≠ x4.eval (List.ofFn (Function.update x9 x2 Bool.false))) → x8.size < x4.size) ∧ ∀ (x9 : Fin x1 → Bool), x8.eval (List.ofFn x9) = x4.eval (List.ofFn (Function.update x9 x2 Bool.false)) := by
  classical
  have evalAnd (xs : List Bool) : GateOp.and.eval xs = xs.all id := rfl
  have evalOr (xs : List Bool) : GateOp.or.eval xs = xs.any id := rfl

  let stepWire (w : List Bool) (g : Gate) : List Bool :=
    w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

  have wires_eq_foldl (C : Circuit) (x : List Bool) :
      C.wires x = C.gates.foldl stepWire x := rfl

  have foldl_length (gs : List Gate) (w : List Bool) :
      (gs.foldl stepWire w).length = w.length + gs.length := by
    induction gs generalizing w with
    | nil => simp (config := {congrConsts := false})
    | cons g gs ih =>
      rw [List.foldl_cons, ih]
      simp (config := {congrConsts := false}) [stepWire]
      omega

  have foldl_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
      (gs.foldl stepWire w).getD i false = w.getD i false := by
    induction gs generalizing w with
    | nil => rfl
    | cons g gs ih =>
      simp (config := {congrConsts := false}) only [List.foldl_cons]
      have hlt : i < (stepWire w g).length := by simp (config := {congrConsts := false}) [stepWire]; omega
      rw [ih (stepWire w g) hlt]
      simp (config := {congrConsts := false}) [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

  have getD_ge (w : List Bool) (i : ℕ) (hi : w.length ≤ i) : w.getD i false = false := by
    simp (config := {congrConsts := false}) [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

  have foldl_getD_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
      (gs.foldl stepWire w).getD (w.length + j) false =
        (gs[j]).op.eval ((gs[j]).inputs.map fun i =>
          if i < w.length + j then (gs.foldl stepWire w).getD i false else false) := by
    induction gs generalizing w j with
    | nil => simp (config := {congrConsts := false}) at hj
    | cons g gs ih =>
      rw [List.foldl_cons]
      cases j with
      | zero =>
        have h1 : w.length < (stepWire w g).length := by simp (config := {congrConsts := false}) [stepWire]
        rw [Nat.add_zero, foldl_getD_lt gs (stepWire w g) w.length h1]
        simp (config := {congrConsts := false}) only [List.getElem_cons_zero]
        have h2 : (stepWire w g).getD w.length false =
            g.op.eval (g.inputs.map fun i => w.getD i false) := by
          simp (config := {congrConsts := false}) [stepWire, List.getD_eq_getElem?_getD]
        rw [h2]
        congr 1
        apply List.map_congr_left
        intro i _
        by_cases hi : i < w.length
        · rw [ite_eq_left hi, foldl_getD_lt gs (stepWire w g) i (by simp (config := {congrConsts := false}) [stepWire]; omega)]
          simp (config := {congrConsts := false}) [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
        · rw [ite_eq_right hi]; exact getD_ge w i (by omega)
      | succ j =>
        have hj' : j < gs.length := by simpa (config := {congrConsts := false}) using hj
        have key := ih (stepWire w g) j hj'
        have hl : (stepWire w g).length = w.length + 1 := by simp (config := {congrConsts := false}) [stepWire]
        rw [hl] at key
        have e : w.length + (j + 1) = w.length + 1 + j := by omega
        simp (config := {congrConsts := false}) only [List.getElem_cons_succ]
        rw [e]
        exact key

  let val (C : Circuit) (x : List Bool) (u : ℕ) : Bool := (C.wires x).getD u false

  have eval_eq_val (C : Circuit) (x : List Bool) : C.eval x = val C x C.output := rfl

  have gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j = C.gates[j] := by
    change C.gates.getD j ⟨GateOp.or, []⟩ = C.gates[j]
    simp (config := {congrConsts := false}) [List.getD_eq_getElem?_getD, hj]

  have gateAt_mem {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j ∈ C.gates := by
    rw [gateAt_eq hj]; exact List.getElem_mem hj

  have val_input {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ} (hu : u < n) :
      val C x u = x.getD u false := by
    unfold val; rw [wires_eq_foldl]; exact foldl_getD_lt _ _ _ (by omega)

  have val_ge {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ}
      (hu : n + C.gates.length ≤ u) : val C x u = false := by
    unfold val; apply getD_ge; rw [wires_eq_foldl, foldl_length]; omega

  have val_gate {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {j : ℕ}
      (hj : j < C.gates.length) :
      val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
        if i < n + j then val C x i else false) := by
    subst hx
    rw [gateAt_eq hj]
    exact foldl_getD_gate C.gates x j hj

  let OpMono (R : Bool → Bool → Prop) : Prop :=
    ∀ (op : GateOp), (op = GateOp.and ∨ op = GateOp.or) → ∀ (l : List ℕ) (f g : ℕ → Bool),
      (∀ i ∈ l, R (f i) (g i)) → R (op.eval (l.map f)) (op.eval (l.map g))

  have opMono_eq : OpMono Eq := by
    intro op _ l f g h
    rw [List.map_congr_left h]

  have opMono_imp : OpMono (fun a b => a = true → b = true) := by
    intro op hop l f g h
    rcases hop with rfl | rfl
    · simp (config := {congrConsts := false}) only [evalAnd, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
      intro h1 i hi; exact h i hi (h1 i hi)
    · simp (config := {congrConsts := false}) only [evalOr, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
      rintro ⟨i, hi, h1⟩; exact ⟨i, hi, h i hi h1⟩

  have val_or {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
      (hr : r < C.gates.length) (hop : (gateAt C r).op = GateOp.or) :
      val C x (n + r) = true ↔ ∃ i ∈ (gateAt C r).inputs, i < n + r ∧ val C x i = true := by
    rw [val_gate hx hr, hop]
    simp (config := {congrConsts := false}) only [evalOr, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
    constructor
    · rintro ⟨i, hi, h⟩
      by_cases hlt : i < n + r
      · rw [ite_eq_left hlt] at h; exact ⟨i, hi, hlt, h⟩
      · rw [ite_eq_right hlt] at h; cases h
    · rintro ⟨i, hi, hlt, h⟩
      exact ⟨i, hi, by rw [ite_eq_left hlt]; exact h⟩

  have val_and {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
      (hr : r < C.gates.length) (hop : (gateAt C r).op = GateOp.and) :
      val C x (n + r) = true ↔ ∀ i ∈ (gateAt C r).inputs, i < n + r ∧ val C x i = true := by
    rw [val_gate hx hr, hop]
    simp (config := {congrConsts := false}) only [evalAnd, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
    constructor
    · intro h i hi
      have h' := h i hi
      by_cases hlt : i < n + r
      · rw [ite_eq_left hlt] at h'; exact ⟨hlt, h'⟩
      · rw [ite_eq_right hlt] at h'; cases h'
    · intro h i hi
      rw [ite_eq_left (h i hi).1]; exact (h i hi).2

  have val_prefix {n : ℕ} {C D : Circuit} {x : List Bool} (hx : x.length = n) {m : ℕ}
      (hmC : m ≤ C.gates.length) (hmD : m ≤ D.gates.length)
      (hg : ∀ k < m, gateAt D k = gateAt C k) : ∀ u, u < n + m → val D x u = val C x u := by
    intro u
    induction u using Nat.strong_induction_on with
    | _ u ih =>
      intro hu
      by_cases hun : u < n
      · rw [val_input hx hun, val_input hx hun]
      · obtain ⟨k, rfl⟩ : ∃ k, u = n + k := ⟨u - n, by omega⟩
        have hk : k < m := by omega
        rw [val_gate hx (by omega), val_gate hx (by omega), hg k hk]
        congr 1
        apply List.map_congr_left
        intro i _
        by_cases hi : i < n + k
        · rw [ite_eq_left hi, ite_eq_left hi]; exact ih i hi (by omega)
        · rw [ite_eq_right hi, ite_eq_right hi]

  let aliasWire (w i u : ℕ) : ℕ := if u = w then i else if w < u then u - 1 else u

  let aliasGate (w i : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (aliasWire w i)⟩

  let bypass (n : ℕ) (C : Circuit) (r i : ℕ) : Circuit :=
    ⟨(List.range (C.gates.length - 1)).map (fun k =>
        if k < r then gateAt C k else aliasGate (n + r) i (gateAt C (k + 1))),
      aliasWire (n + r) i C.output⟩

  have bypass_length (n : ℕ) (C : Circuit) (r i : ℕ) :
      (bypass n C r i).gates.length = C.gates.length - 1 := by simp (config := {congrConsts := false}) [bypass]

  have bypass_output (n : ℕ) (C : Circuit) (r i : ℕ) :
      (bypass n C r i).output = aliasWire (n + r) i C.output := rfl

  have gateAt_bypass {n : ℕ} {C : Circuit} {r i k : ℕ} (hk : k < C.gates.length - 1) :
      gateAt (bypass n C r i) k =
        if k < r then gateAt C k else aliasGate (n + r) i (gateAt C (k + 1)) := by
    have hk' : k < (bypass n C r i).gates.length := by rw [bypass_length]; exact hk
    rw [gateAt_eq hk']
    simp (config := {congrConsts := false}) [bypass]

  have bypass_val_lt {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r i : ℕ}
      (hr : r < C.gates.length) : ∀ u, u < n + r → val (bypass n C r i) x u = val C x u := by
    apply val_prefix hx (by omega) (by rw [bypass_length]; omega)
    intro k hk
    rw [gateAt_bypass (by omega), ite_eq_left hk]

  have aliasWire_self (w i : ℕ) : aliasWire w i w = i := by simp (config := {congrConsts := false}) [aliasWire]

  have aliasWire_lt_self {w i u : ℕ} (hu : u < w) : aliasWire w i u = u := by
    unfold aliasWire; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

  have aliasWire_gt_self {w i u : ℕ} (hu : w < u) : aliasWire w i u = u - 1 := by
    unfold aliasWire; rw [ite_eq_right (by omega), ite_eq_left hu]

  have bypass_rel {R : Bool → Bool → Prop} (hrefl : ∀ b, R b b) (hmono : OpMono R)
      {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n)
      (hAO : ∀ k < C.gates.length,
        (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or)
      {r i : ℕ} (hr : r < C.gates.length) (hi : i < n + r ∨ n + C.gates.length ≤ i)
      (hR : (∃ k, k < C.gates.length ∧ n + r ∈ (gateAt C k).inputs) →
        R (val C x (n + r)) (val C x i)) :
      ∀ u, u ≠ n + r → R (val C x u) (val (bypass n C r i) x (aliasWire (n + r) i u)) := by
    intro u
    induction u using Nat.strong_induction_on with
    | _ u ih =>
      intro hne
      by_cases hlt : u < n + r
      · rw [aliasWire_lt_self hlt, bypass_val_lt hx hr u hlt]; exact hrefl _
      · rw [aliasWire_gt_self (by omega)]
        by_cases hge : n + C.gates.length ≤ u
        · rw [val_ge hx hge, val_ge hx (by rw [bypass_length]; omega)]; exact hrefl _
        · obtain ⟨k, rfl⟩ : ∃ k, u = n + (k + 1) := ⟨u - n - 1, by omega⟩
          have hk1 : k + 1 < C.gates.length := by omega
          have hkr : ¬ k < r := by omega
          have e : n + (k + 1) - 1 = n + k := by omega
          rw [e, val_gate hx hk1, val_gate hx (by rw [bypass_length]; omega),
            gateAt_bypass (by omega), ite_eq_right hkr]
          simp (config := {congrConsts := false}) only [aliasGate, List.map_map]
          refine hmono _ (hAO _ hk1) _ _ _ ?_
          intro i' hi'
          simp (config := {congrConsts := false}) only [Function.comp_apply]
          by_cases h1 : i' = n + r
          · subst h1
            rw [aliasWire_self, ite_eq_left (by omega)]
            have hgi : (if i < n + k then val (bypass n C r i) x i else false) = val C x i := by
              rcases hi with hi | hi
              · rw [ite_eq_left (by omega), bypass_val_lt hx hr i hi]
              · rw [ite_eq_right (by omega), val_ge hx hi]
            rw [hgi]
            exact hR ⟨k + 1, hk1, hi'⟩
          · by_cases h2 : i' < n + r
            · rw [aliasWire_lt_self h2, ite_eq_left (by omega), ite_eq_left (by omega),
                bypass_val_lt hx hr i' h2]
              exact hrefl _
            · by_cases h3 : i' < n + (k + 1)
              · have key := ih i' h3 h1
                rw [aliasWire_gt_self (by omega)] at key
                rw [aliasWire_gt_self (by omega), ite_eq_left h3, ite_eq_left (by omega)]
                exact key
              · rw [aliasWire_gt_self (by omega), ite_eq_right h3, ite_eq_right (by omega)]
                exact hrefl _

  have bypass_eval_rel {R : Bool → Bool → Prop} (hrefl : ∀ b, R b b) (hmono : OpMono R)
      {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n)
      (hAO : ∀ k < C.gates.length,
        (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or)
      {r i : ℕ} (hr : r < C.gates.length) (hi : i < n + r ∨ n + C.gates.length ≤ i)
      (hR : R (val C x (n + r)) (val C x i)) :
      R (C.eval x) ((bypass n C r i).eval x) := by
    rw [eval_eq_val, eval_eq_val, bypass_output]
    by_cases h : C.output = n + r
    · have hgi : val (bypass n C r i) x i = val C x i := by
        rcases hi with hi | hi
        · exact bypass_val_lt hx hr i hi
        · rw [val_ge hx hi, val_ge hx (by rw [bypass_length]; omega)]
      rw [h, aliasWire_self, hgi]; exact hR
    · exact bypass_rel hrefl hmono hx hAO hr hi (fun _ => hR) _ h

  have bypass_eval_eq {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n)
      (hAO : ∀ k < C.gates.length,
        (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or)
      {r i : ℕ} (hr : r < C.gates.length) (hi : i < n + r ∨ n + C.gates.length ≤ i)
      (hR : val C x (n + r) = val C x i) :
      (bypass n C r i).eval x = C.eval x :=
    (bypass_eval_rel (R := Eq) (fun _ => rfl) opMono_eq hx hAO hr hi hR).symm

  have bypass_eval_unread {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n)
      (hAO : ∀ k < C.gates.length,
        (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or)
      {r i : ℕ} (hr : r < C.gates.length) (hi : i < n + r ∨ n + C.gates.length ≤ i)
      (hout : C.output ≠ n + r)
      (hno : ∀ k < C.gates.length, n + r ∉ (gateAt C k).inputs) :
      (bypass n C r i).eval x = C.eval x := by
    rw [eval_eq_val, eval_eq_val, bypass_output]
    exact (bypass_rel (R := Eq) (fun _ => rfl) opMono_eq hx hAO hr hi
      (fun h => h.elim fun k hk => absurd hk.2 (hno k hk.1)) _ hout).symm

  have bypass_AO {n : ℕ} {C : Circuit} {r i : ℕ} (hr : r < C.gates.length)
      (hAO : ∀ k < C.gates.length,
        (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or) :
      ∀ k < (bypass n C r i).gates.length,
        (gateAt (bypass n C r i) k).op = GateOp.and ∨
          (gateAt (bypass n C r i) k).op = GateOp.or := by
    intro k hk
    rw [bypass_length] at hk
    rw [gateAt_bypass hk]
    split_ifs with h
    · exact hAO k (by omega)
    · exact hAO (k + 1) (by omega)

  have bypass_mem {n : ℕ} {C : Circuit} {r i : ℕ} :
      ∀ g ∈ (bypass n C r i).gates, ∃ g' ∈ C.gates, g.op = g'.op ∧
        g.inputs.length = g'.inputs.length := by
    intro g hg
    simp (config := {congrConsts := false}) only [bypass, List.mem_map, List.mem_range] at hg
    obtain ⟨k, hk, rfl⟩ := hg
    split_ifs with h
    · exact ⟨gateAt C k, gateAt_mem (by omega), rfl, rfl⟩
    · exact ⟨gateAt C (k + 1), gateAt_mem (by omega), rfl, by simp (config := {congrConsts := false}) [aliasGate]⟩

  have aliasWire_lt {w i u m : ℕ} (hi : i < w) (hwm : w ≤ m) (hu : u < m + 1) :
      aliasWire w i u < m := by
    unfold aliasWire; split_ifs <;> omega

  have bypass_readsBack {n : ℕ} {C : Circuit} {r i : ℕ} (hi : i < n + r)
      (hRB : ∀ k < C.gates.length, ∀ u ∈ (gateAt C k).inputs, u < n + k) :
      ∀ k < (bypass n C r i).gates.length,
        ∀ u ∈ (gateAt (bypass n C r i) k).inputs, u < n + k := by
    intro k hk u hu
    rw [bypass_length] at hk
    rw [gateAt_bypass hk] at hu
    split_ifs at hu with h
    · exact hRB k (by omega) u hu
    · simp (config := {congrConsts := false}) only [aliasGate, List.mem_map] at hu
      obtain ⟨u', hu', rfl⟩ := hu
      have := hRB (k + 1) (by omega) u' hu'
      exact aliasWire_lt hi (by omega) (by omega)

  -- Erase gates one at a time on the zero restriction. Any false output of a
  -- removed gate can be redirected to the pinned input during this process.
  have pinZero (n : ℕ) (p : Fin n) : ∀ k (C : Circuit), C.size = k → IsAO2 n C →
      (∃ x y : Fin n → Bool, C.eval (List.ofFn (Function.update x p false)) ≠
        C.eval (List.ofFn (Function.update y p false))) →
      ∃ D : Circuit, IsAO2 n D ∧ D.size ≤ C.size ∧
        ((∃ x : Fin n → Bool, C.eval (List.ofFn x) ≠
          C.eval (List.ofFn (Function.update x p false))) → D.size < C.size) ∧
        ∀ x : Fin n → Bool, D.eval (List.ofFn x) = C.eval (List.ofFn (Function.update x p false)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro C hk hC hn
      let row := fun (x : Fin n → Bool) => List.ofFn (Function.update x p false)
      have lengths (x : Fin n → Bool) : (row x).length = n := by simp (config := {congrConsts := false}) [row]
      have pinned (x : Fin n → Bool) : val C (row x) p.val = false := by
        rw [val_input (lengths x) p.isLt]
        change (List.ofFn (Function.update x p false)).getD p.val false = false
        rw [List.getD_eq_getElem _ _ (by simp (config := {congrConsts := false})),List.getElem_ofFn]
        simp (config := {congrConsts := false})
      have opGood : ∀ j < C.gates.length,
          (gateAt C j).op = GateOp.and ∨ (gateAt C j).op = GateOp.or :=
        fun j hj => hC.1 _ (gateAt_mem hj)
      have outNe : C.output ≠ p.val := by
        intro eq
        obtain ⟨x,y,hnxy⟩ := hn
        apply hnxy
        rw [eval_eq_val,eval_eq_val,eq,pinned,pinned]
      by_cases reads : ∃ j < C.gates.length, p.val ∈ (gateAt C j).inputs
      · obtain ⟨j,hj,hr⟩ := reads
        have canErase (u : ℕ) (hu : u < n+j)
            (eq : ∀ x : Fin n → Bool, val C (row x) (n+j) = val C (row x) u) :
            ∃ D : Circuit, IsAO2 n D ∧ D.size ≤ C.size ∧
              ((∃ x : Fin n → Bool, C.eval (List.ofFn x) ≠ C.eval (row x)) → D.size < C.size) ∧
              ∀ x : Fin n → Bool, D.eval (List.ofFn x) = C.eval (row x) := by
          let B := bypass n C j u
          have hlt : B.size < C.size := by
            change (bypass n C j u).gates.length < C.gates.length
            rw [bypass_length]
            omega
          have hB : IsAO2 n B := by
            refine ⟨?_,bypass_readsBack hu hC.2.1,?_⟩
            · intro g hg
              obtain ⟨g',hg',ho,_⟩ := bypass_mem g hg
              simpa (config := {congrConsts := false}) only [ho] using hC.1 g' hg'
            · intro g hg
              obtain ⟨g',hg',_,hl⟩ := bypass_mem g hg
              rw [hl]
              exact hC.2.2 g' hg'
          have same (x : Fin n → Bool) : B.eval (row x) = C.eval (row x) :=
            bypass_eval_eq (lengths x) opGood hj (Or.inl hu) (eq x)
          have hnB : ∃ x y : Fin n → Bool, B.eval (row x) ≠ B.eval (row y) := by
            obtain ⟨x,y,hxy⟩ := hn
            exact ⟨x,y,by rw [same,same]; exact hxy⟩
          obtain ⟨D,hD,hDsize,_,heval⟩ := ih B.size (by omega) B rfl hB hnB
          refine ⟨D,hD,by omega,fun _ => by omega,?_⟩
          intro x
          exact (heval x).trans (same x)
        rcases opGood j hj with hop | hop
        · refine canErase p.val (by have := p.isLt; omega) ?_
          intro x
          rw [pinned]
          apply Bool.eq_false_iff.mpr
          intro h
          have h' := ((val_and (lengths x) hj hop).mp h p.val hr).2
          rw [pinned] at h'
          cases h'
        · obtain ⟨a,b,hab⟩ := List.length_eq_two.mp (hC.2.2 _ (gateAt_mem hj))
          have ha : a < n+j := hC.2.1 j hj a (by simp (config := {congrConsts := false}) [hab])
          have hb : b < n+j := hC.2.1 j hj b (by simp (config := {congrConsts := false}) [hab])
          have hmem : p.val = a ∨ p.val = b := by simpa (config := {congrConsts := false}) [hab] using hr
          rcases hmem with h | h
          · refine canErase b hb ?_
            intro x
            rw [val_gate (lengths x) hj,hop,hab,List.map_cons,List.map_cons,ite_eq_left ha,ite_eq_left hb,← h,pinned]
            cases val C (row x) b <;> rfl
          · refine canErase a ha ?_
            intro x
            rw [val_gate (lengths x) hj,hop,hab,List.map_cons,List.map_cons,ite_eq_left ha,ite_eq_left hb,← h,pinned]
            cases val C (row x) a <;> rfl
      · have absent : ∀ j < C.gates.length, p.val ∉ (gateAt C j).inputs := by
          intro j hj hr
          exact reads ⟨j,hj,hr⟩
        have stable (x : Fin n → Bool) : ∀ w : ℕ, w ≠ p.val →
            val C (List.ofFn x) w = val C (row x) w := by
          intro w
          induction w using Nat.strong_induction_on with
          | ind w ih =>
            intro hw
            by_cases hi : w < n
            · rw [val_input (by simp (config := {congrConsts := false}) : (List.ofFn x).length = n) hi,val_input (lengths x) hi]
              change (List.ofFn x).getD w false =
                (List.ofFn (Function.update x p false)).getD w false
              rw [List.getD_eq_getElem _ _ (by simp (config := {congrConsts := false}) [hi]),List.getD_eq_getElem _ _ (by simp (config := {congrConsts := false}) [hi]),
                List.getElem_ofFn,List.getElem_ofFn]
              exact (Function.update_of_ne (fun h => hw (congrArg Fin.val h)) _ _).symm
            · by_cases hl : w < n+C.gates.length
              · let j := w-n
                have hj : j < C.gates.length := by dsimp [j]; omega
                have eq : w = n+j := by dsimp [j]; omega
                rw [eq,val_gate (by simp (config := {congrConsts := false}) : (List.ofFn x).length = n) hj,val_gate (lengths x) hj]
                apply congrArg (gateAt C j).op.eval
                apply List.map_congr_left
                intro i hii
                have earlier := hC.2.1 j hj i hii
                rw [ite_eq_left earlier,ite_eq_left earlier]
                exact ih i (by omega) (fun h => absent j hj (h ▸ hii))
              · rw [val_ge (by simp (config := {congrConsts := false}) : (List.ofFn x).length = n) (by omega),val_ge (lengths x) (by omega)]
        have same (x : Fin n → Bool) : C.eval (List.ofFn x) = C.eval (row x) := stable x C.output outNe
        refine ⟨C,hC,le_rfl,?_,same⟩
        rintro ⟨x,hx⟩
        exact (hx (same x)).elim
  intro x1 x2 x3 x4 h1 h2 h3
  exact pinZero x1 x2 x3 x4 h1 h2 h3


private def pairRow {a b : Nat} (e : Fin a × Fin b) (v : Fin (a+b)) : Bool :=
  decide (v = leftEnd e ∨ v = rightEnd e)

private theorem onPair {a b : Nat} (e f : Fin a × Fin b) : onEdge (pairRow e) f ↔ f = e := by
  constructor
  · rintro ⟨hl,hr⟩
    change decide (_ ∨ _) = true at hl hr
    rcases of_decide_eq_true hl with h|h
    · rcases of_decide_eq_true hr with g|g
      · exact False.elim (endsNe e f g.symm)
      · exact Prod.ext (leftEq h) (rightEq g)
    · exact False.elim (endsNe f e h)
  · rintro rfl
    simp [onEdge, pairRow]

private theorem pair_test {a b : Nat} (E : Finset (Fin a × Fin b)) (e : Fin a × Fin b) :
    edgeFun E (pairRow e) = decide (e ∈ E) := by
  apply Bool.eq_iff_iff.mpr
  simp only [edgeTrue, onPair, decide_eq_true_eq]
  simp

private theorem zero_test {a b : Nat} (E : Finset (Fin a × Fin b)) :
    edgeFun E (fun _ => false) = false := by simp [edgeFun]

private theorem leafEndpoint {a b : Nat} {E : Finset (Fin a × Fin b)} {e : Fin a × Fin b}
    (hle : leaf E e) : ∃ v : Fin (a+b), ∀ f ∈ E,
    (v = leftEnd f ∨ v = rightEnd f) ↔ f = e := by
  rcases hle with h|h
  · refine ⟨leftEnd e, fun f hf => ⟨?_,?_⟩⟩
    · rintro (eq|eq)
      · exact h f hf (leftEq eq.symm)
      · exact False.elim (endsNe e f eq)
    · rintro rfl
      exact Or.inl rfl
  · refine ⟨rightEnd e, fun f hf => ⟨?_,?_⟩⟩
    · rintro (eq|eq)
      · exact False.elim (endsNe f e eq.symm)
      · exact h f hf (rightEq eq.symm)
    · rintro rfl
      exact Or.inr rfl

private theorem leafPinned {a b : Nat} {E : Finset (Fin a × Fin b)} {e : Fin a × Fin b}
    {v : Fin (a+b)} (endp : ∀ f ∈ E, (v = leftEnd f ∨ v = rightEnd f) ↔ f = e)
    (x : Fin (a+b) → Bool) :
    edgeFun E (Function.update x v false) = edgeFun (E.erase e) x := by
  have eq : Function.update x v false = pinned v x := by
    funext k
    by_cases h : k = v
    · subst k
      simp [pinned]
    · simp [pinned, Function.update_of_ne h, h]
  rw [eq]
  apply Bool.eq_iff_iff.mpr
  rw [edgeTrue, edgeTrue]
  constructor
  · rintro ⟨f,hf,hx⟩
    obtain ⟨hl,hr,hh⟩ := pinEdge.mp hx
    refine ⟨f, Finset.mem_erase.mpr ⟨?_,hf⟩, hh⟩
    intro fe
    exact ((endp f hf).mpr fe).elim hl hr
  · rintro ⟨f,hf,hx⟩
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hf
    exact ⟨f,hm,pinEdge.mpr ⟨fun hl => hne ((endp f hm).mp (Or.inl hl)),
      fun hr => hne ((endp f hm).mp (Or.inr hr)),hx⟩⟩

theorem strictLeaf {a b : Nat} (E : Finset (Fin a × Fin b)) (C : Circuit)
    (rep : computes E C) (e : Fin a × Fin b) (he : e ∈ E) (hle : leaf E e)
    (non : (E.erase e).Nonempty) : ∃ S : Circuit, S.size < C.size ∧ computes (E.erase e) S := by
  obtain ⟨v,hv⟩ := leafEndpoint hle
  obtain ⟨f,hf⟩ := non
  have eq (x : Fin (a+b) → Bool) :
      C.eval (List.ofFn x) = edgeFun E x := congrFun rep.2 x
  have pin (x : Fin (a+b) → Bool) : C.eval (List.ofFn (Function.update x v false)) = edgeFun (E.erase e) x :=
    (eq _).trans (leafPinned hv x)
  have nc : ∃ x y : Fin (a+b) → Bool,
      C.eval (List.ofFn (Function.update x v false)) ≠ C.eval (List.ofFn (Function.update y v false)) := by
    refine ⟨pairRow f, fun _ => false, ?_⟩
    rw [pin, pin, pair_test, zero_test]
    simp [hf]
  have differs : ∃ x : Fin (a+b) → Bool, C.eval (List.ofFn x) ≠ C.eval (List.ofFn (Function.update x v false)) := by
    refine ⟨pairRow e, ?_⟩
    rw [pin, eq, pair_test, pair_test]
    simp [he]
  obtain ⟨S,law,_,cut,ev⟩ := pinOne (a+b) v C.size C rfl rep.1 nc
  exact ⟨S,cut differs,law,funext (fun x => (ev x).trans (pin x))⟩

theorem addEdge {a b : Nat} (E : Finset (Fin a × Fin b)) (C : Circuit) (rep : computes E C)
    (e : Fin a × Fin b) : ∃ S : Circuit, S.size ≤ C.size+2 ∧ computes (insert e E) S := by
  let n := a+b
  let base : Option Nat := if C.output < n+C.size then some C.output else none
  have av : available (n+C.size) base := by
    by_cases h : C.output < n+C.size <;> simp [base, h, available, h]
  have src (x : Fin (a+b) → Bool) : read C x base = edgeFun E x := by
    have hh : wire C x C.output = edgeFun E x := congrFun rep.2 x
    by_cases h : C.output < n+C.size
    · simpa [base,h,read] using hh
    · have bad : wire C x C.output = false := by
        unfold wire
        rw [List.getD_eq_default _ _ (by rw [wiresLen]; change a+b+C.size ≤ C.output; omega)]
      simpa [base,h,read,bad] using hh
  obtain ⟨S,legal,limit,ev⟩ := restore rep.1 (leftEnd e) (rightEnd e) [] base av
  refine ⟨S,by simpa using limit,legal,funext (fun x => ?_)⟩
  change circuitFun (a+b) S x = edgeFun (insert e E) x
  rw [ev, src]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, edgeTrue]
  change ((∃ f ∈ E, onEdge x f) ∨ onEdge x e) ↔ ∃ f ∈ insert e E, onEdge x f
  simp [or_comm]


open Sym2
private theorem girth (n m : ℕ) (E : Finset (Fin n × Fin m)) (G : SimpleGraph (Fin (n+m)))
    (adj : ∀ u v, G.Adj u v ↔ ∃ e ∈ E,
      (u = Fin.castAdd m e.1 ∧ v = Fin.natAdd n e.2) ∨
      (v = Fin.castAdd m e.1 ∧ u = Fin.natAdd n e.2))
    (cyc : ¬G.IsAcyclic)
    (rect : ∀ a b i j, a ≠ b → i ≠ j → ¬ ((a,i) ∈ E ∧ (a,j) ∈ E ∧ (b,i) ∈ E ∧ (b,j) ∈ E)) :
    6 ≤ E.card := by
  classical
  have sep (a : Fin n) (b : Fin m) : Fin.castAdd m a ≠ Fin.natAdd n b := by
    intro eq
    have h := congrArg Fin.val eq
    change a.val = n + b.val at h
    omega
  have left (a b : Fin n) : ¬G.Adj (Fin.castAdd m a) (Fin.castAdd m b) := by
    rintro h
    obtain ⟨e, _, ⟨_, bad⟩ | ⟨_, bad⟩⟩ := (adj _ _).1 h <;> exact sep _ _ bad
  have right (a b : Fin m) : ¬G.Adj (Fin.natAdd n a) (Fin.natAdd n b) := by
    intro h
    obtain ⟨e, _, ⟨bad,_⟩ | ⟨bad,_⟩⟩ := (adj _ _).1 h <;> exact sep _ _ bad.symm
  have lr (a : Fin n) (b : Fin m) (h : G.Adj (Fin.castAdd m a) (Fin.natAdd n b)) : (a,b) ∈ E := by
    obtain ⟨⟨c,d⟩, he, ⟨ac,bd⟩ | ⟨bad,_⟩⟩ := (adj _ _).1 h
    · have : a = c := Fin.castAdd_inj.mp ac
      have : b = d := by simpa [Fin.ext_iff] using congrArg Fin.val bd
      subst c; subst d; exact he
    · exact (sep _ _ bad.symm).elim
  have square (v w x y : Fin (n+m)) (hv : v ≠ x) (hw : w ≠ y)
      (h1 : G.Adj v w) (h2 : G.Adj w x) (h3 : G.Adj x y) (h4 : G.Adj y v) : False := by
    cases v using Fin.addCases <;> cases w using Fin.addCases <;> cases x using Fin.addCases <;>
      cases y using Fin.addCases <;> first
      | exact (left _ _) h1 | exact (right _ _) h1 | exact (left _ _) h2 | exact (right _ _) h2
      | exact (left _ _) h3 | exact (right _ _) h3
      | exact rect _ _ _ _ (fun h => hv (congrArg _ h)) (fun h => hw (congrArg _ h))
          ⟨lr _ _ h1,lr _ _ h4.symm,lr _ _ h2.symm,lr _ _ h3⟩
      | exact rect _ _ _ _ (fun h => hw (congrArg _ h)) (fun h => hv (congrArg _ h))
          ⟨lr _ _ h1.symm,lr _ _ h2,lr _ _ h4,lr _ _ h3.symm⟩
  obtain ⟨v,w,hw⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp cyc
  let col : G.Coloring Bool := SimpleGraph.Coloring.mk (fun u => decide (u.val < n)) (by
    intro i j hij
    obtain ⟨⟨a,b⟩, _, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := (adj _ _).1 hij <;> simp)
  have ev := (col.even_length_iff_congr w).2 Iff.rfl
  have three := hw.three_le_length
  have six : 6 ≤ w.length := by
    by_contra! h
    obtain ⟨k,hk⟩ := ev
    have four : w.length = 4 := by omega
    have neq (a b : ℕ) (ha : a < 4) (hb : b < 4) (ne : a ≠ b) : w.getVert a ≠ w.getVert b :=
      fun eq => ne (hw.getVert_injOn' (by change a ≤ w.length-1; omega) (by change b ≤ w.length-1; omega) eq)
    apply square (w.getVert 0) (w.getVert 1) (w.getVert 2) (w.getVert 3)
      (neq _ _ (by decide) (by decide) (by decide)) (neq _ _ (by decide) (by decide) (by decide))
      (w.adj_getVert_succ (by omega)) (w.adj_getVert_succ (by omega)) (w.adj_getVert_succ (by omega))
    simpa [←four, SimpleGraph.Walk.getVert_length] using (w.adj_getVert_succ (i:=3) (by omega))
  let edge := fun e : Fin n × Fin m => s(Fin.castAdd m e.1, Fin.natAdd n e.2)
  have sub : G.edgeSet ⊆ ↑(E.image edge) := by
    intro z hz
    induction z using Sym2.inductionOn with
    | _ i j =>
      obtain ⟨e, he, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := (adj i j).1 hz
      · exact Finset.mem_image_of_mem edge he
      · rw [Sym2.eq_swap]; exact Finset.mem_image_of_mem edge he
  exact six.trans (hw.isTrail.length_le_ncard_edgeSet.trans
    ((Set.ncard_le_ncard sub).trans (by simpa only [Set.ncard_coe_finset] using Finset.card_image_le (s:=E) (f:=edge))))


private def badGraph {a b : Nat} (E : Finset (Fin a × Fin b)) : Prop :=
  6 ≤ E.card ∧ ∃ C : Circuit, C.size + 3 ≤ 2 * E.card ∧ computes E C ∧
    (PEqualNP.ReadTwo.Lin fun i j => (i,j) ∈ E) ∧ ¬(graph E).IsAcyclic ∧ regular E C ∧
    Set.InjOn Prod.fst (goodEdges E C) ∧ Set.InjOn Prod.snd (goodEdges E C)

private theorem unmatched (n m : ℕ) (E M : Finset (Fin n × Fin m)) (G : SimpleGraph (Fin (n+m)))
    (adj : ∀ u v, G.Adj u v ↔ ∃ e ∈ E,
      (u = Fin.castAdd m e.1 ∧ v = Fin.natAdd n e.2) ∨
      (v = Fin.castAdd m e.1 ∧ u = Fin.natAdd n e.2))
    (cyc : ¬G.IsAcyclic)
    (ml : ∀ a ∈ M, ∀ b ∈ M, a.1 = b.1 → a = b)
    (mr : ∀ a ∈ M, ∀ b ∈ M, a.2 = b.2 → a = b) : ∃ e ∈ E, e ∉ M := by
  classical
  by_contra! allM
  have sep (a : Fin n) (b : Fin m) : Fin.castAdd m a ≠ Fin.natAdd n b := by
    intro eq
    have h := congrArg Fin.val eq
    change a.val = n + b.val at h
    omega
  have unique (v u w : Fin (n+m)) (hu : G.Adj v u) (hw : G.Adj v w) : u = w := by
    obtain ⟨e, he, ⟨ve,ue⟩ | ⟨ue,ve⟩⟩ := (adj _ _).mp hu <;>
      obtain ⟨f, hf, ⟨vf,wf⟩ | ⟨wf,vf⟩⟩ := (adj _ _).mp hw
    · have ef := ml e (allM e he) f (allM f hf) (Fin.castAdd_inj.mp (ve.symm.trans vf))
      simp [ue,wf,ef]
    · exact (sep _ _ (ve.symm.trans vf)).elim
    · exact (sep _ _ (vf.symm.trans ve)).elim
    · have eq := congrArg Fin.val (ve.symm.trans vf)
      have ef := mr e (allM e he) f (allM f hf) (by simpa [Fin.ext_iff] using eq)
      simp [ue,wf,ef]
  obtain ⟨v,w,hw⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp cyc
  have h3 := hw.three_le_length
  have eq := unique (w.getVert 1) (w.getVert 0) (w.getVert 2)
    (w.adj_getVert_succ (i:=0) (by omega)).symm (w.adj_getVert_succ (i:=1) (by omega))
  have bad := hw.getVert_injOn' (x₁:=0) (x₂:=2) (by change 0 ≤ w.length-1; omega)
    (by change 2 ≤ w.length-1; omega) eq
  contradiction


private def mat {a b : Nat} (T : Finset (Fin a × Fin b)) : Prop :=
  Set.InjOn Prod.fst (↑T : Set (Fin a × Fin b)) ∧ Set.InjOn Prod.snd (↑T : Set (Fin a × Fin b))

private def deficit {a b : Nat} (F : Finset (Fin a × Fin b)) : Prop :=
  ∃ (T : Finset (Fin a × Fin b)) (C : Circuit), T ⊆ F ∧ mat T ∧
    computes F C ∧ C.size+2 ≤ F.card+T.card

private theorem deficitCyclic {a b : Nat} (E : Finset (Fin a × Fin b)) (h : deficit E) :
    ¬(graph E).IsAcyclic := by
  obtain ⟨T,C,sub,⟨ml,mr⟩,rep,gap⟩ := h
  obtain ⟨G,adj,card,cover⟩ := PEqualNP.Outside.L_meta_17681.GraphSource a b E T sub
    (fun _ he _ hr h => ml he hr h) (fun _ he _ hr h => mr he hr h)
  have eq : G=graph E := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    exact (adj x y).trans (adj_graph E x y).symm
  subst G
  intro forest
  have mono : Monotone2 C := by
    intro g hg
    exact ⟨rep.1.1 g hg, Nat.le_of_eq (rep.1.2.2 g hg)⟩
  have dom (x : Fin (a+b) → Bool) :
      C.eval (List.ofFn x) = true ↔ ∃ u v, (graph E).Adj u v ∧ x u=true ∧ x v=true := by
    change circuitFun (a+b) C x = true ↔ _
    rw [congrFun rep.2 x]
    change edgeFun E x = true ↔ _
    rw [edgeTrue]
    constructor
    · rintro ⟨e,he,hx,hy⟩
      exact ⟨leftEnd e,rightEnd e,(adj_graph _ _ _).mpr ⟨e,he,Or.inl ⟨rfl,rfl⟩⟩,hx,hy⟩
    · rintro ⟨u,v,edge,hx,hy⟩
      obtain ⟨e,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := (adj_graph _ _ _).mp edge
      · exact ⟨e,he,hx,hy⟩
      · exact ⟨e,he,hy,hx⟩
  have lower := PEqualNP.Outside.L_meta_17681.ForestSource (a+b) T.card (graph E) C forest cover mono dom
  omega

theorem minimalDeficit {a b : Nat} (E : Finset (Fin a × Fin b)) (lin : PEqualNP.ReadTwo.Lin fun i j => (i,j) ∈ E)
    (h : deficit E) (subs : ∀ F ⊂ E, ¬deficit F) : badGraph E := by
  classical
  have cyc := deficitCyclic E h
  have six := girth a b E (graph E) (adj_graph E) cyc (by
    intro i k j l hik hjl hh
    exact lin i k j l hik hjl ⟨hh.1,hh.2.2.1,hh.2.1,hh.2.2.2⟩)
  obtain ⟨T,C,ss,⟨p,q⟩,rep,cost⟩ := h
  obtain ⟨unused,he,nt⟩ := unmatched a b E T (graph E) (adj_graph E) cyc
    (fun _ hm _ hm' z => p hm hm' z) (fun _ hm _ hm' z => q hm hm' z)
  have proper : T ⊂ E := ⟨ss,fun back => nt (back he)⟩
  have nlt := Finset.card_lt_card proper
  have mono : goodEdges E C ⊆ (↑T : Set (Fin a × Fin b)) := by
    intro e hg
    obtain ⟨he,why⟩ := hg
    by_contra ne
    have sub : T ⊆ E.erase e := by
      intro f hf
      exact Finset.mem_erase.mpr ⟨fun h => ne (h ▸ hf),ss hf⟩
    have small : ∃ B : Circuit, B.size < C.size ∧ computes (E.erase e) B := by
      rcases why with leaf|cheap
      · exact strictLeaf E C rep e he leaf (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem he]; omega))
      · exact cheap
    obtain ⟨D,lt,ok⟩ := small
    apply subs (E.erase e) (Finset.erase_ssubset he)
    exact ⟨T,D,sub,⟨p,q⟩,ok,by rw [Finset.card_erase_of_mem he]; omega⟩
  have pp := p.mono mono
  have qq := q.mono mono
  exact ⟨six,C,by omega,rep,lin,cyc,matchingForcesReaders E C rep pp qq,pp,qq⟩

theorem extractDescendant {a b : Nat} (E : Finset (Fin a × Fin b)) :
    (PEqualNP.ReadTwo.Lin fun i j => (i,j) ∈ E) → deficit E → ∃ F ⊆ E, badGraph F := by
  classical
  induction E using Finset.strongInductionOn
  rename_i E ih
  intro lin defic
  by_cases h : ∃ F ⊂ E, deficit F
  · obtain ⟨F,sub,hf⟩ := h
    have lf : PEqualNP.ReadTwo.Lin fun i j => (i,j) ∈ F := by
      intro i k j l hik hjl h
      exact lin i k j l hik hjl ⟨sub.1 h.1,sub.1 h.2.1,sub.1 h.2.2.1,sub.1 h.2.2.2⟩
    obtain ⟨Z,hz,ok⟩ := ih F sub lf hf
    exact ⟨Z,hz.trans sub.1,ok⟩
  · exact ⟨E,fun _ h => h,minimalDeficit E lin defic (fun F sub cheap => h ⟨F,sub,cheap⟩)⟩

def Posted : Prop := ∀ (x1 x2 : ℕ) (x3 x4 : Finset (Fin x1 × Fin x2)) (x5 : PEqualNP.CircuitLowerBounds.Circuit) (x6 : SimpleGraph (Fin (x1 + x2))),   have x7 : Finset (Fin x1 × Fin x2) → PEqualNP.CircuitLowerBounds.Circuit → Prop := fun (x7 : Finset (Fin x1 × Fin x2)) (x8 : PEqualNP.CircuitLowerBounds.Circuit) => PEqualNP.TopForm.IsAO2 (x1 + x2) x8 ∧ ∀ (x9 : Fin (x1 + x2) → Bool), PEqualNP.MetaComplexity.circuitFun (x1 + x2) x8 x9 = Decidable.decide (∃ (x10 : Fin x1) (x11 : Fin x2), (x10, x11) ∈ x7 ∧ x9 (Fin.castAdd x2 x10) = Bool.true ∧ x9 (Fin.natAdd x1 x11) = Bool.true);   have x8 : Prop :=     ∃ (x8 : Fin (x1 + x2)),       have x9 : ℕ := (x6.neighborSet x8).ncard;       have x10 : Finset ℕ := PEqualNP.TopForm.readers (0 : ℕ) x5 ↑x8;       (2 : ℕ) ≤ x9 ∧ (x9 < x10.card ∨ x9 = x10.card ∧ ∃ x11 ∈ x10, (PEqualNP.MetaComplexity.NestedCover.gateAt x5 x11).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ ¬PEqualNP.TopForm.readers (x1 + x2) x5 x11 ⊆ x10);   (∀ (x9 x10 : Fin (x1 + x2)), x6.Adj x9 x10 ↔ ∃ x11 ∈ x3, x9 = Fin.castAdd x2 x11.1 ∧ x10 = Fin.natAdd x1 x11.2 ∨ x10 = Fin.castAdd x2 x11.1 ∧ x9 = Fin.natAdd x1 x11.2) → ¬x6.IsAcyclic → x7 x3 x5 → (∀ x12 ∈ x4, ∀ x14 ∈ x4, x12.1 = x14.1 → x12 = x14) → (∀ x13 ∈ x4, ∀ x15 ∈ x4, x13.2 = x15.2 → x13 = x15) → x4 ⊆ x3 → (∀ (x15 x16 : Fin x1) (x17 x18 : Fin x2), x15 ≠ x16 → x17 ≠ x18 → ¬((x15, x17) ∈ x3 ∧ (x15, x18) ∈ x3 ∧ (x16, x17) ∈ x3 ∧ (x16, x18) ∈ x3)) → (∀ x16 ∈ x3, ((∀ x18 ∈ x3, x18.1 = x16.1 → x18 = x16) ∨ ∀ x18 ∈ x3, x18.2 = x16.2 → x18 = x16) → (x3.erase x16).Nonempty → x16 ∈ x4) → ¬x8 → ∃ x18 ∈ x3, x18 ∉ x4 ∧ ∃ (x19 : PEqualNP.CircuitLowerBounds.Circuit), x19.size < x5.size ∧ x7 (x3.erase x18) x19

theorem posted_no_bad (h : Posted) {a b : Nat} (E : Finset (Fin a × Fin b)) :
    ¬ badGraph E := by
  classical
  rintro ⟨_,C,_,rep,lin,cyc,reg,pp,qq⟩
  let M := Finset.univ.filter (fun f => f ∈ goodEdges E C)
  have mem (e : Fin a × Fin b) : e ∈ M ↔ e ∈ goodEdges E C := by simp [M]
  have row := fun (e : Fin a × Fin b) (he : e ∈ M) (f : Fin a × Fin b) (hf : f ∈ M) =>
    pp ((mem e).mp he) ((mem f).mp hf)
  have col := fun (e : Fin a × Fin b) (he : e ∈ M) (f : Fin a × Fin b) (hf : f ∈ M) =>
    qq ((mem e).mp he) ((mem f).mp hf)
  have ss : M ⊆ E := fun e he => ((mem e).mp he).1
  have no4 : ∀ i k j l, i ≠ k → j ≠ l →
      ¬((i,j) ∈ E ∧ (i,l) ∈ E ∧ (k,j) ∈ E ∧ (k,l) ∈ E) := by
    rintro i k j l ik jl ⟨a1,a2,a3,a4⟩
    exact lin i k j l ik jl ⟨a1,a3,a2,a4⟩
  have incl (e : Fin a × Fin b) (he : e ∈ E) (hl : leaf E e) (_ : (E.erase e).Nonempty) :
      e ∈ M := (mem e).mpr ⟨he,Or.inl hl⟩
  obtain ⟨e,he,out,D,sm,ao,ev⟩ := h a b E M C (graph E) (adj_graph E) cyc
    ⟨rep.1,fun x => congrFun rep.2 x⟩ row col ss no4 incl (by
      rintro ⟨v,hd,q⟩
      obtain ⟨le,cons⟩ := reg v hd
      rcases q with big|⟨eq,g,hg,op,out⟩
      · exact (not_lt_of_ge le) big
      · exact out (cons eq g hg op))
  exact out ((mem e).mpr ⟨he,Or.inr ⟨D,sm,ao,funext ev⟩⟩)

theorem posted_scalar_iff : Posted ↔
    ∀ (a b : Nat) (E : Finset (Fin a × Fin b)),
      (PEqualNP.ReadTwo.Lin fun i j => (i,j) ∈ E) →
      ∀ (T : Finset (Fin a × Fin b)) (C : Circuit), T ⊆ E → mat T → computes E C →
        E.card + T.card ≤ C.size + 1 := by
  constructor
  · intro h a b E lin T C sub mt rep
    by_contra! cheap
    have d : deficit E := ⟨T,C,sub,mt,rep,by omega⟩
    obtain ⟨F,_,bad⟩ := extractDescendant E lin d
    exact posted_no_bad h F bad
  · intro law a b E M C G fit high adj cyc rep ml mr ms no4 leaves quiet
    classical
    have lin : PEqualNP.ReadTwo.Lin fun i j => (i,j) ∈ E := by
      rintro i k j l ik jl ⟨a1,a2,a3,a4⟩
      exact no4 i k j l ik jl ⟨a1,a3,a2,a4⟩
    have six := girth a b E G adj cyc no4
    obtain ⟨e,he,out⟩ := unmatched a b E M G adj cyc ml mr
    obtain ⟨T,D,sub,r,c,cost,ok,ev⟩ := StarSource.matchingCircuitExplicit a b (E.erase e)
    have lo := law a b E lin T C (fun _ hz => Finset.mem_of_mem_erase (sub hz))
      ⟨fun _ h _ h' eq => r _ h _ h' eq,fun _ h _ h' eq => c _ h _ h' eq⟩
      ⟨rep.1,funext rep.2⟩
    rw [Finset.card_erase_of_mem he] at cost
    exact ⟨e,he,out,D,by omega,ok,ev⟩

end PEqualNP.Outside.L_meta_17681


namespace PEqualNP.Outside.L_meta_17681.starConstructor

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.EdgeOwnership PEqualNP.TopForm

-- The star circuit of a vertex cover of a bipartite edge set: every cover vertex with at
-- least one assigned edge gets an OR chain of its assigned neighbours ANDed with the vertex,
-- and the stars are ORed together. All gates have exactly two operands.

def wf (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

lemma wf_length (gs : List Gate) (w : List Bool) : (wf gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [wf]
  | cons g gs ih =>
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]
    simp
    omega

lemma wf_append (gs hs : List Gate) (w : List Bool) : wf (gs ++ hs) w = wf hs (wf gs w) := by
  simp [wf, List.foldl_append]

lemma wf_getD_lt (hs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (wf hs w).getD i false = w.getD i false := by
  induction hs generalizing w with
  | nil => rfl
  | cons g hs ih =>
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (by simp; omega)
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this, List.getD_append _ _ _ _ hi]

def val (n : ℕ) (gs : List Gate) (x : Fin n → Bool) (w : ℕ) : Bool :=
  (wf gs (List.ofFn x)).getD w false

def inp {n : ℕ} (x : Fin n → Bool) (i : ℕ) : Bool := (List.ofFn x).getD i false

lemma val_old (n : ℕ) (gs hs : List Gate) (x : Fin n → Bool) (w : ℕ) (hw : w < n + gs.length) :
    val n (gs ++ hs) x w = val n gs x w := by
  unfold val
  rw [wf_append]
  exact wf_getD_lt _ _ _ (by rw [wf_length]; simpa using hw)

lemma val_new (n : ℕ) (gs : List Gate) (op : GateOp) (a b : ℕ) (x : Fin n → Bool) :
    val n (gs ++ [⟨op, [a, b]⟩]) x (n + gs.length) = op.eval [val n gs x a, val n gs x b] := by
  unfold val
  rw [wf_append]
  have hl : (wf gs (List.ofFn x)).length = n + gs.length := by rw [wf_length]; simp
  have e : wf [⟨op, [a, b]⟩] (wf gs (List.ofFn x)) = wf gs (List.ofFn x) ++
      [op.eval [(wf gs (List.ofFn x)).getD a false, (wf gs (List.ofFn x)).getD b false]] := rfl
  rw [e, ← hl, List.getD_append_right _ _ _ _ le_rfl]
  simp

lemma val_lt (n : ℕ) (gs : List Gate) (x : Fin n → Bool) (i : ℕ) (hi : i < n) :
    val n gs x i = inp x i := by
  unfold val inp
  exact wf_getD_lt _ _ _ (by simpa using hi)

lemma inp_of_lt {n : ℕ} (x : Fin n → Bool) (i : ℕ) (hi : i < n) : inp x i = x ⟨i, hi⟩ := by
  unfold inp
  simp [List.getD_eq_getElem?_getD, hi]

def OK (n : ℕ) (gs : List Gate) : Prop :=
  (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∧
  ∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < n + j

lemma ok_snoc {n : ℕ} {gs : List Gate} (h : OK n gs) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or) (a b : ℕ) (ha : a < n + gs.length)
    (hb : b < n + gs.length) : OK n (gs ++ [⟨op, [a, b]⟩]) := by
  refine ⟨?_, ?_⟩
  · intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact h.1 g hg
    · simp only [List.mem_singleton] at hg
      subst hg
      exact ⟨hop, rfl⟩
  · intro j hj i hi
    rw [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · rw [List.getD_append _ _ _ _ hj] at hi
      exact h.2 j hj i hi
    · subst hj
      rw [List.getD_append_right _ _ _ _ le_rfl] at hi
      simp only [Nat.sub_self, List.getD_cons_zero, List.mem_cons, List.not_mem_nil,
        or_false] at hi
      rcases hi with rfl | rfl <;> assumption

lemma any_congr' {f g : ℕ → Bool} (ws : List ℕ) (h : ∀ w ∈ ws, f w = g w) :
    ws.any f = ws.any g := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.any_cons]
    rw [h w List.mem_cons_self, ih (fun w' hw' => h w' (List.mem_cons_of_mem _ hw'))]

lemma orAcc (n : ℕ) : ∀ (ws : List ℕ) (gs : List Gate) (o : ℕ), OK n gs → o < n + gs.length →
    (∀ w ∈ ws, w < n + gs.length) →
    ∃ (ext : List Gate) (o' : ℕ), OK n (gs ++ ext) ∧ ext.length = ws.length ∧
      o' < n + (gs ++ ext).length ∧
      ∀ x, val n (gs ++ ext) x o' = (val n gs x o || ws.any (fun w => val n gs x w)) := by
  intro ws
  induction ws with
  | nil =>
    intro gs o h ho _
    exact ⟨[], o, by simpa using h, rfl, by simpa using ho, fun x => by simp⟩
  | cons w ws ih =>
    intro gs o h ho hws
    have hw := hws w List.mem_cons_self
    have h1 := ok_snoc h GateOp.or (Or.inr rfl) o w ho hw
    obtain ⟨ext, o', hok, hlen, ho', hv⟩ := ih (gs ++ [⟨GateOp.or, [o, w]⟩]) (n + gs.length) h1
      (by simp) (fun w' hw' => by
        have := hws w' (List.mem_cons_of_mem _ hw')
        simp only [List.length_append, List.length_singleton]
        omega)
    have e : gs ++ (⟨GateOp.or, [o, w]⟩ : Gate) :: ext = (gs ++ [⟨GateOp.or, [o, w]⟩]) ++ ext := by
      simp
    refine ⟨⟨GateOp.or, [o, w]⟩ :: ext, o', by rw [e]; exact hok, by simp [hlen],
      by rw [e]; exact ho', fun x => ?_⟩
    rw [e, hv x, val_new]
    rw [any_congr' ws (fun w' hw' => val_old n gs _ x w' (hws w' (List.mem_cons_of_mem _ hw')))]
    simp [GateOp.eval, Bool.or_assoc]

lemma star (n : ℕ) (gs : List Gate) (c w0 : ℕ) (ws : List ℕ) (h : OK n gs)
    (hc : c < n + gs.length) (hw0 : w0 < n + gs.length) (hws : ∀ w ∈ ws, w < n + gs.length) :
    ∃ (ext : List Gate) (o' : ℕ), OK n (gs ++ ext) ∧ ext.length = ws.length + 1 ∧
      o' < n + (gs ++ ext).length ∧
      ∀ x, val n (gs ++ ext) x o' =
        (val n gs x c && (val n gs x w0 || ws.any (fun w => val n gs x w))) := by
  obtain ⟨ext, o1, hok, hlen, ho1, hv⟩ := orAcc n ws gs w0 h hw0 hws
  have hc' : c < n + (gs ++ ext).length := by
    simp only [List.length_append]
    omega
  refine ⟨ext ++ [⟨GateOp.and, [c, o1]⟩], n + (gs ++ ext).length, ?_, by simp [hlen], ?_,
    fun x => ?_⟩
  · rw [← List.append_assoc]
    exact ok_snoc hok GateOp.and (Or.inl rfl) c o1 hc' ho1
  · simp only [List.length_append, List.length_singleton]
    omega
  · rw [← List.append_assoc, val_new, hv x, val_old n gs ext x c hc]
    simp [GateOp.eval]

def starVal {n : ℕ} (x : Fin n → Bool) (s : ℕ × List ℕ) : Bool :=
  inp x s.1 && s.2.any (inp x)

lemma star_val (n : ℕ) (gs : List Gate) (x : Fin n → Bool) (s : ℕ × List ℕ) (w0 : ℕ)
    (ws : List ℕ) (hsw : s.2 = w0 :: ws) (h1 : s.1 < n) (h3 : ∀ w ∈ s.2, w < n) :
    (val n gs x s.1 && (val n gs x w0 || ws.any (fun w => val n gs x w))) = starVal x s := by
  unfold starVal
  rw [hsw] at h3 ⊢
  rw [val_lt n gs x s.1 h1, val_lt n gs x w0 (h3 w0 List.mem_cons_self),
    any_congr' ws (fun w hw => val_lt n gs x w (h3 w (List.mem_cons_of_mem _ hw)))]
  simp

lemma starsAcc (n : ℕ) : ∀ (sts : List (ℕ × List ℕ)) (gs : List Gate) (o : ℕ), OK n gs →
    o < n + gs.length → (∀ s ∈ sts, s.1 < n ∧ s.2 ≠ [] ∧ ∀ w ∈ s.2, w < n) →
    ∃ (ext : List Gate) (o' : ℕ), OK n (gs ++ ext) ∧
      ext.length = (sts.map (fun s => s.2.length)).sum + sts.length ∧
      o' < n + (gs ++ ext).length ∧
      ∀ x, val n (gs ++ ext) x o' = (val n gs x o || sts.any (starVal x)) := by
  intro sts
  induction sts with
  | nil =>
    intro gs o h ho _
    exact ⟨[], o, by simpa using h, rfl, by simpa using ho, fun x => by simp⟩
  | cons s sts ih =>
    intro gs o h ho hs
    obtain ⟨hs1, hs2, hs3⟩ := hs s List.mem_cons_self
    obtain ⟨w0, ws, hsw⟩ := List.exists_cons_of_ne_nil hs2
    have hw0 : w0 < n := hs3 w0 (by rw [hsw]; exact List.mem_cons_self)
    have hws : ∀ w ∈ ws, w < n := fun w hw => hs3 w (by rw [hsw]; exact List.mem_cons_of_mem _ hw)
    obtain ⟨e1, o1, hok1, hl1, ho1, hv1⟩ := star n gs s.1 w0 ws h (by omega) (by omega)
      (fun w hw => by have := hws w hw; omega)
    have ho' : o < n + (gs ++ e1).length := by
      simp only [List.length_append]
      omega
    have h2 := ok_snoc hok1 GateOp.or (Or.inr rfl) o o1 ho' ho1
    obtain ⟨e2, o2, hok2, hl2, ho2, hv2⟩ := ih (gs ++ e1 ++ [⟨GateOp.or, [o, o1]⟩])
      (n + (gs ++ e1).length) h2 (by simp) (fun s' hs' => hs s' (List.mem_cons_of_mem _ hs'))
    have e : gs ++ (e1 ++ [(⟨GateOp.or, [o, o1]⟩ : Gate)] ++ e2) =
        (gs ++ e1 ++ [⟨GateOp.or, [o, o1]⟩]) ++ e2 := by simp
    refine ⟨e1 ++ [⟨GateOp.or, [o, o1]⟩] ++ e2, o2, by rw [e]; exact hok2, ?_,
      by rw [e]; exact ho2, fun x => ?_⟩
    · simp only [List.length_append, List.length_singleton, hl1, hl2, List.map_cons,
        List.sum_cons, List.length_cons, List.length_nil, hsw]
      omega
    · rw [e, hv2 x, val_new, hv1 x, val_old n gs e1 x o ho,
        star_val n gs x s w0 ws hsw hs1 hs3]
      simp [GateOp.eval, Bool.or_assoc]

lemma build (n : ℕ) (sts : List (ℕ × List ℕ)) (hne : sts ≠ [])
    (hs : ∀ s ∈ sts, s.1 < n ∧ s.2 ≠ [] ∧ ∀ w ∈ s.2, w < n) :
    ∃ (gs : List Gate) (o : ℕ), OK n gs ∧
      gs.length + 1 = (sts.map (fun s => s.2.length)).sum + sts.length ∧
      ∀ x, val n gs x o = sts.any (starVal x) := by
  obtain ⟨s, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨hs1, hs2, hs3⟩ := hs s List.mem_cons_self
  obtain ⟨w0, ws, hsw⟩ := List.exists_cons_of_ne_nil hs2
  have hw0 : w0 < n := hs3 w0 (by rw [hsw]; exact List.mem_cons_self)
  have hws : ∀ w ∈ ws, w < n := fun w hw => hs3 w (by rw [hsw]; exact List.mem_cons_of_mem _ hw)
  have h0 : OK n [] := ⟨by simp, by simp⟩
  obtain ⟨e1, o1, hok1, hl1, ho1, hv1⟩ := star n [] s.1 w0 ws h0 (by simpa using hs1)
    (by simpa using hw0) (fun w hw => by simpa using hws w hw)
  obtain ⟨e2, o2, hok2, hl2, ho2, hv2⟩ := starsAcc n rest ([] ++ e1) o1 hok1 ho1
    (fun s' hs' => hs s' (List.mem_cons_of_mem _ hs'))
  refine ⟨[] ++ e1 ++ e2, o2, hok2, ?_, fun x => ?_⟩
  · simp only [List.length_append, List.length_nil, hl1, hl2, List.map_cons, List.sum_cons,
      List.length_cons, hsw]
    omega
  · rw [hv2 x, hv1 x, star_val n [] x s w0 ws hsw hs1 hs3]
    simp

noncomputable def stP (p l : ℕ) (F : Finset (Fin p × Fin l)) (P : Finset (Fin p)) : List (ℕ × List ℕ) :=
  P.toList.map (fun a => (a.val,
    (((F.filter (fun e => e.1 ∈ P)).filter (fun e => e.1 = a)).toList.map
      (fun e => p + e.2.val))))

noncomputable def stL (p l : ℕ) (F : Finset (Fin p × Fin l)) (P : Finset (Fin p)) (L : Finset (Fin l)) :
    List (ℕ × List ℕ) :=
  L.toList.map (fun b => (p + b.val,
    (((F.filter (fun e => e.1 ∉ P)).filter (fun e => e.2 = b)).toList.map
      (fun e => e.1.val))))

noncomputable def sts (p l : ℕ) (F : Finset (Fin p × Fin l)) (P : Finset (Fin p)) (L : Finset (Fin l)) :
    List (ℕ × List ℕ) :=
  (stP p l F P ++ stL p l F P L).filter (fun s => !s.2.isEmpty)

lemma not_isEmpty_of_mem {ws : List ℕ} {w : ℕ} (h : w ∈ ws) : (!ws.isEmpty) = true := by
  cases ws with
  | nil => simp at h
  | cons a t => rfl

lemma sts_wires (p l : ℕ) (F : Finset (Fin p × Fin l)) (P : Finset (Fin p))
    (L : Finset (Fin l)) :
    ∀ s ∈ sts p l F P L, s.1 < p + l ∧ s.2 ≠ [] ∧ ∀ w ∈ s.2, w < p + l := by
  intro s hs
  simp only [sts, List.mem_filter, List.mem_append, stP, stL, List.mem_map,
    Finset.mem_toList] at hs
  obtain ⟨hmem, hne⟩ := hs
  have hne' : s.2 ≠ [] := by
    intro h
    simp [h] at hne
  rcases hmem with ⟨a, _, rfl⟩ | ⟨b, _, rfl⟩
  · refine ⟨?_, hne', ?_⟩
    · show a.val < p + l
      have := a.isLt
      omega
    · intro w hw
      simp only [List.mem_map] at hw
      obtain ⟨e, _, rfl⟩ := hw
      have := e.2.isLt
      omega
  · refine ⟨?_, hne', ?_⟩
    · show p + b.val < p + l
      have := b.isLt
      omega
    · intro w hw
      simp only [List.mem_map] at hw
      obtain ⟨e, _, rfl⟩ := hw
      have := e.1.isLt
      omega

lemma sts_len (p l : ℕ) (F : Finset (Fin p × Fin l)) (P : Finset (Fin p))
    (L : Finset (Fin l)) : (sts p l F P L).length ≤ P.card + L.card := by
  calc (sts p l F P L).length ≤ (stP p l F P ++ stL p l F P L).length :=
        List.length_filter_le _ _
    _ = P.card + L.card := by simp [stP, stL]

lemma filter_sum (ss : List (ℕ × List ℕ)) :
    ((ss.filter (fun s => !s.2.isEmpty)).map (fun s => s.2.length)).sum =
      (ss.map (fun s => s.2.length)).sum := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    cases hs : s.2 with
    | nil => simp [hs, ih]
    | cons a t => simp [hs, ih]

lemma sts_sum (p l : ℕ) (F : Finset (Fin p × Fin l)) (P : Finset (Fin p))
    (L : Finset (Fin l)) (hcov : ∀ e ∈ F, e.1 ∈ P ∨ e.2 ∈ L) :
    ((sts p l F P L).map (fun s => s.2.length)).sum = F.card := by
  unfold sts
  rw [filter_sum]
  have h1 := Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
    (s := F.filter (fun e => e.1 ∈ P)) (t := P) (fun e he => (Finset.mem_filter.mp he).2)
  have h2 := Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
    (s := F.filter (fun e => e.1 ∉ P)) (t := L) (fun e he => by
      have he' := Finset.mem_filter.mp he
      exact (hcov e he'.1).resolve_left he'.2)
  have h3 := Finset.card_filter_add_card_filter_not (s := F) (fun e => e.1 ∈ P)
  simp only [List.map_append, List.sum_append, stP, stL, List.map_map, Function.comp_def,
    List.length_map, Finset.length_toList, Finset.sum_map_toList]
  omega

lemma sts_mem (p l : ℕ) (F : Finset (Fin p × Fin l)) (P : Finset (Fin p))
    (L : Finset (Fin l)) (hcov : ∀ e ∈ F, e.1 ∈ P ∨ e.2 ∈ L) (a : Fin p) (b : Fin l)
    (hab : (a, b) ∈ F) :
    ∃ s ∈ sts p l F P L, (s.1 = a.val ∧ p + b.val ∈ s.2) ∨ (s.1 = p + b.val ∧ a.val ∈ s.2) := by
  by_cases ha : a ∈ P
  · have hm : p + b.val ∈ (((F.filter (fun e => e.1 ∈ P)).filter (fun e => e.1 = a)).toList.map
        (fun e => p + e.2.val)) :=
      List.mem_map.2 ⟨(a, b), Finset.mem_toList.2 (Finset.mem_filter.2
        ⟨Finset.mem_filter.2 ⟨hab, ha⟩, rfl⟩), rfl⟩
    refine ⟨(a.val, _), ?_, Or.inl ⟨rfl, hm⟩⟩
    refine List.mem_filter.2 ⟨List.mem_append.2 (Or.inl ?_), not_isEmpty_of_mem hm⟩
    exact List.mem_map.2 ⟨a, Finset.mem_toList.2 ha, rfl⟩
  · have hb : b ∈ L := (hcov (a, b) hab).resolve_left ha
    have hm : a.val ∈ (((F.filter (fun e => e.1 ∉ P)).filter (fun e => e.2 = b)).toList.map
        (fun e => e.1.val)) :=
      List.mem_map.2 ⟨(a, b), Finset.mem_toList.2 (Finset.mem_filter.2
        ⟨Finset.mem_filter.2 ⟨hab, ha⟩, rfl⟩), rfl⟩
    refine ⟨(p + b.val, _), ?_, Or.inr ⟨rfl, hm⟩⟩
    refine List.mem_filter.2 ⟨List.mem_append.2 (Or.inr ?_), not_isEmpty_of_mem hm⟩
    exact List.mem_map.2 ⟨b, Finset.mem_toList.2 hb, rfl⟩

lemma inp_cast {p l : ℕ} (x : Fin (p + l) → Bool) (a : Fin p) :
    inp x a.val = x (Fin.castAdd l a) := by
  have h : a.val < p + l := by
    have := a.isLt
    omega
  rw [inp_of_lt x a.val h]
  rfl

lemma inp_nat {p l : ℕ} (x : Fin (p + l) → Bool) (b : Fin l) :
    inp x (p + b.val) = x (Fin.natAdd p b) := by
  have h : p + b.val < p + l := by
    have := b.isLt
    omega
  rw [inp_of_lt x (p + b.val) h]
  rfl

lemma sts_sem (p l : ℕ) (F : Finset (Fin p × Fin l)) (P : Finset (Fin p))
    (L : Finset (Fin l)) (hcov : ∀ e ∈ F, e.1 ∈ P ∨ e.2 ∈ L) (x : Fin (p + l) → Bool) :
    (sts p l F P L).any (starVal x) = true ↔
      ∃ a b, (a, b) ∈ F ∧ x (Fin.castAdd l a) = true ∧ x (Fin.natAdd p b) = true := by
  constructor
  · intro h
    obtain ⟨s, hs, hv⟩ := List.any_eq_true.1 h
    simp only [starVal, Bool.and_eq_true, List.any_eq_true] at hv
    obtain ⟨hv1, w, hw, hv2⟩ := hv
    simp only [sts, List.mem_filter, List.mem_append, stP, stL, List.mem_map,
      Finset.mem_toList] at hs
    rcases hs.1 with ⟨a, _, rfl⟩ | ⟨b, _, rfl⟩
    · simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter] at hw
      obtain ⟨e, ⟨⟨heF, _⟩, hea⟩, rfl⟩ := hw
      refine ⟨e.1, e.2, heF, ?_, ?_⟩
      · rw [← inp_cast x e.1, hea]
        exact hv1
      · rw [← inp_nat x e.2]
        exact hv2
    · simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter] at hw
      obtain ⟨e, ⟨⟨heF, _⟩, heb⟩, rfl⟩ := hw
      refine ⟨e.1, e.2, heF, ?_, ?_⟩
      · rw [← inp_cast x e.1]
        exact hv2
      · rw [← inp_nat x e.2, heb]
        exact hv1
  · rintro ⟨a, b, hab, hxa, hxb⟩
    obtain ⟨s, hs, hcase⟩ := sts_mem p l F P L hcov a b hab
    refine List.any_eq_true.2 ⟨s, hs, ?_⟩
    simp only [starVal, Bool.and_eq_true, List.any_eq_true]
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by rw [h1, inp_cast]; exact hxa, p + b.val, h2, by rw [inp_nat]; exact hxb⟩
    · exact ⟨by rw [h1, inp_nat]; exact hxb, a.val, h2, by rw [inp_cast]; exact hxa⟩

lemma stars : ∀ (p l : ℕ) (F : Finset (Fin p × Fin l)) (P : Finset (Fin p)) (L : Finset (Fin l)),
      F.Nonempty → (∀ e ∈ F, e.1 ∈ P ∨ e.2 ∈ L) →
      ∃ D : Circuit, IsAO2 (p+l) D ∧ D.size+1 ≤ F.card+P.card+L.card ∧
        ∀ x : Fin (p+l) → Bool, circuitFun (p+l) D x=decide (∃ a b, (a,b)∈F ∧
          x (Fin.castAdd l a)=true ∧ x (Fin.natAdd p b)=true) := by
  intro p l F P L hF hcov
  have hne : sts p l F P L ≠ [] := by
    obtain ⟨⟨a, b⟩, hab⟩ := hF
    obtain ⟨s, hs, _⟩ := sts_mem p l F P L hcov a b hab
    exact List.ne_nil_of_mem hs
  obtain ⟨gs, o, hok, hlen, hval⟩ := build (p + l) (sts p l F P L) hne (sts_wires p l F P L)
  refine ⟨⟨gs, o⟩, ⟨fun g hg => (hok.1 g hg).1, fun j hj i hi => hok.2 j hj i hi,
    fun g hg => (hok.1 g hg).2⟩, ?_, fun x => ?_⟩
  · have h1 := sts_sum p l F P L hcov
    have h2 := sts_len p l F P L
    show gs.length + 1 ≤ F.card + P.card + L.card
    omega
  · show val (p + l) gs x o = _
    rw [hval x]
    rw [Bool.eq_iff_iff, sts_sem p l F P L hcov x]
    simp

lemma cover_card (p l : ℕ) (T : Finset (Fin (p + l))) :
    (Finset.univ.filter (fun a : Fin p => Fin.castAdd l a ∈ T)).card +
      (Finset.univ.filter (fun b : Fin l => Fin.natAdd p b ∈ T)).card ≤ T.card := by
  classical
  have h1 : ((Finset.univ.filter (fun a : Fin p => Fin.castAdd l a ∈ T)).image (Fin.castAdd l)).card =
      (Finset.univ.filter (fun a : Fin p => Fin.castAdd l a ∈ T)).card :=
    Finset.card_image_of_injective _ (Fin.castAdd_injective p l)
  have h2 : ((Finset.univ.filter (fun b : Fin l => Fin.natAdd p b ∈ T)).image (Fin.natAdd p)).card =
      (Finset.univ.filter (fun b : Fin l => Fin.natAdd p b ∈ T)).card :=
    Finset.card_image_of_injective _ (Fin.natAdd_injective l p)
  have hd : Disjoint ((Finset.univ.filter (fun a : Fin p => Fin.castAdd l a ∈ T)).image (Fin.castAdd l))
      ((Finset.univ.filter (fun b : Fin l => Fin.natAdd p b ∈ T)).image (Fin.natAdd p)) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨b, _, hb⟩ := Finset.mem_image.1 hz'
    have := congrArg Fin.val hb
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    have := a.isLt
    omega
  have hsub : ((Finset.univ.filter (fun a : Fin p => Fin.castAdd l a ∈ T)).image (Fin.castAdd l)) ∪
      ((Finset.univ.filter (fun b : Fin l => Fin.natAdd p b ∈ T)).image (Fin.natAdd p)) ⊆ T := by
    intro z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
      exact (Finset.mem_filter.1 ha).2
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hz
      exact (Finset.mem_filter.1 hb).2
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, h1, h2] at this
  exact this

lemma main : ∀ (p l : ℕ) (F : Finset (Fin p × Fin l)) (T : Finset (Fin (p + l))),
    (∀ e ∈ F, Fin.castAdd l e.1 ∈ T ∨ Fin.natAdd p e.2 ∈ T) →
    ∃ D : Circuit, IsAO2 (p + l) D ∧ D.size ≤ F.card + T.card - 1 ∧
      ∀ x : Fin (p + l) → Bool, circuitFun (p + l) D x = true ↔
        ∃ a b, (a, b) ∈ F ∧ x (Fin.castAdd l a) = true ∧ x (Fin.natAdd p b) = true := by
  intro p l F T hcov
  by_cases hF : F.Nonempty
  · obtain ⟨D, hD, hsz, hfun⟩ := stars p l F
      (Finset.univ.filter (fun a : Fin p => Fin.castAdd l a ∈ T))
      (Finset.univ.filter (fun b : Fin l => Fin.natAdd p b ∈ T)) hF (by
        intro e he
        rcases hcov e he with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr (by simp [h]))
    have hc := cover_card p l T
    refine ⟨D, hD, by omega, fun x => ?_⟩
    rw [hfun x]
    simp
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    subst hF
    refine ⟨⟨[], p + l⟩, ⟨by simp [AndOrOnly], by simp [ReadsBack], by simp⟩, by simp [Circuit.size], fun x => ?_⟩
    constructor
    · intro h
      have : circuitFun (p + l) ⟨[], p + l⟩ x = false := by
        simp [circuitFun, Circuit.eval, Circuit.wires]
      rw [this] at h
      exact absurd h (by simp)
    · rintro ⟨a, b, hab, _⟩
      simp at hab

end PEqualNP.Outside.L_meta_17681.starConstructor

theorem PEqualNP.Outside.L_meta_17681.starConstructor : ∀ (x1 x2 : ℕ) (x3 : Finset (Fin x1 × Fin x2)) (x4 : Finset (Fin (x1 + x2))), (∀ x5 ∈ x3, Fin.castAdd x2 x5.1 ∈ x4 ∨ Fin.natAdd x1 x5.2 ∈ x4) → ∃ (x6 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.TopForm.IsAO2 (x1 + x2) x6 ∧ x6.size ≤ x3.card + x4.card - (1 : ℕ) ∧ ∀ (x7 : Fin (x1 + x2) → Bool), PEqualNP.MetaComplexity.circuitFun (x1 + x2) x6 x7 = Decidable.decide (∃ (x8 : Fin x1) (x9 : Fin x2), (x8, x9) ∈ x3 ∧ x7 (Fin.castAdd x2 x8) = Bool.true ∧ x7 (Fin.natAdd x1 x9) = Bool.true) := by
  intro p l F T hcov
  obtain ⟨D, hD, hsz, hfun⟩ := PEqualNP.Outside.L_meta_17681.starConstructor.main p l F T hcov
  refine ⟨D, hD, hsz, fun x => ?_⟩
  rw [Bool.eq_iff_iff, hfun x]
  simp
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.TopForm
open scoped Classical

theorem PEqualNP.Outside.L_meta_17681.fromCore
    (compileStars : ∀ (n m : ℕ) (E : Finset (Fin n × Fin m)) (T : Finset (Fin (n+m))),
      (∀ e ∈ E, Fin.castAdd m e.1 ∈ T ∨ Fin.natAdd n e.2 ∈ T) →
      ∃ D : Circuit, IsAO2 (n+m) D ∧ D.size ≤ E.card + T.card - 1 ∧
        ∀ z, circuitFun (n+m) D z = decide
          (∃ p l, (p,l) ∈ E ∧ z (Fin.castAdd m p) = true ∧ z (Fin.natAdd n l) = true))
    (core : ∀ (n m : ℕ) (E M : Finset (Fin n × Fin m)) (C : Circuit) (G : SimpleGraph (Fin (n+m))),
      let fit := fun (F : Finset (Fin n × Fin m)) (D : Circuit) =>
        IsAO2 (n+m) D ∧ ∀ x, circuitFun (n+m) D x = decide
          (∃ a b, (a,b) ∈ F ∧ x (Fin.castAdd m a) = true ∧ x (Fin.natAdd n b) = true)
      let high := ∃ v : Fin (n+m), let d := (G.neighborSet v).ncard
        let R := readers 0 C v.val
        2 ≤ d ∧ (d < R.card ∨ d = R.card ∧
          ∃ r ∈ R, (gateAt C r).op = .and ∧ ¬ readers (n+m) C r ⊆ R)
      (∀ u v, G.Adj u v ↔ ∃ e ∈ E,
        (u = Fin.castAdd m e.1 ∧ v = Fin.natAdd n e.2) ∨
        (v = Fin.castAdd m e.1 ∧ u = Fin.natAdd n e.2)) →
      ¬G.IsAcyclic → fit E C →
      (∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 ∨ e.2 = f.2 → e = f) →
      M ⊆ E →
      (∀ a a' b b', a ≠ a' → b ≠ b' → ¬((a,b) ∈ E ∧ (a,b') ∈ E ∧ (a',b) ∈ E ∧ (a',b') ∈ E)) →
      (∀ e ∈ E, ((∀ f ∈ E, f.1 = e.1 → f = e) ∨ ∀ f ∈ E, f.2 = e.2 → f = e) →
        (E.erase e).Nonempty → e ∈ M) →
      ¬high →
      (∀ e ∈ E \ M, ∃ f ∈ M, f.1 = e.1 ∨ f.2 = e.2) →
      (∀ e ∈ E \ M, ∀ T : Finset (Fin (n+m)),
        (∀ f ∈ E.erase e, Fin.castAdd m f.1 ∈ T ∨ Fin.natAdd n f.2 ∈ T) →
        C.size ≤ (E.erase e).card + T.card - 1) →
      ∃ e ∈ E, e ∉ M ∧ ∃ D : Circuit, D.size < C.size ∧ fit (E.erase e) D) : (∀ (x1 x2 : ℕ) (x3 x4 : Finset (Fin x1 × Fin x2)) (x5 : PEqualNP.CircuitLowerBounds.Circuit) (x6 : SimpleGraph (Fin (x1 + x2))),   have x7 : Finset (Fin x1 × Fin x2) → PEqualNP.CircuitLowerBounds.Circuit → Prop := fun (x7 : Finset (Fin x1 × Fin x2)) (x8 : PEqualNP.CircuitLowerBounds.Circuit) => PEqualNP.TopForm.IsAO2 (x1 + x2) x8 ∧ ∀ (x9 : Fin (x1 + x2) → Bool), PEqualNP.MetaComplexity.circuitFun (x1 + x2) x8 x9 = Decidable.decide (∃ (x10 : Fin x1) (x11 : Fin x2), (x10, x11) ∈ x7 ∧ x9 (Fin.castAdd x2 x10) = Bool.true ∧ x9 (Fin.natAdd x1 x11) = Bool.true);   have x8 : Prop :=     ∃ (x8 : Fin (x1 + x2)),       have x9 : ℕ := (x6.neighborSet x8).ncard;       have x10 : Finset ℕ := PEqualNP.TopForm.readers (0 : ℕ) x5 ↑x8;       (2 : ℕ) ≤ x9 ∧ (x9 < x10.card ∨ x9 = x10.card ∧ ∃ x11 ∈ x10, (PEqualNP.MetaComplexity.NestedCover.gateAt x5 x11).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ ¬PEqualNP.TopForm.readers (x1 + x2) x5 x11 ⊆ x10);   (∀ (x9 x10 : Fin (x1 + x2)), x6.Adj x9 x10 ↔ ∃ x11 ∈ x3, x9 = Fin.castAdd x2 x11.1 ∧ x10 = Fin.natAdd x1 x11.2 ∨ x10 = Fin.castAdd x2 x11.1 ∧ x9 = Fin.natAdd x1 x11.2) → ¬x6.IsAcyclic → x7 x3 x5 → (∀ x12 ∈ x4, ∀ x14 ∈ x4, x12.1 = x14.1 → x12 = x14) → (∀ x13 ∈ x4, ∀ x15 ∈ x4, x13.2 = x15.2 → x13 = x15) → x4 ⊆ x3 → (∀ (x15 x16 : Fin x1) (x17 x18 : Fin x2), x15 ≠ x16 → x17 ≠ x18 → ¬((x15, x17) ∈ x3 ∧ (x15, x18) ∈ x3 ∧ (x16, x17) ∈ x3 ∧ (x16, x18) ∈ x3)) → (∀ x16 ∈ x3, ((∀ x18 ∈ x3, x18.1 = x16.1 → x18 = x16) ∨ ∀ x18 ∈ x3, x18.2 = x16.2 → x18 = x16) → (x3.erase x16).Nonempty → x16 ∈ x4) → ¬x8 → ∃ x18 ∈ x3, x18 ∉ x4 ∧ ∃ (x19 : PEqualNP.CircuitLowerBounds.Circuit), x19.size < x5.size ∧ x7 (x3.erase x18) x19) := by

  classical
  intro n m E M C G fit high adj cyc hC ml mr mE no4 leaf low
  let eligible := E.powerset.filter (fun N =>
    M ⊆ N ∧ Set.InjOn Prod.fst (N : Set (Fin n × Fin m)) ∧ Set.InjOn Prod.snd (N : Set (Fin n × Fin m)))
  have init : M ∈ eligible := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr mE,
    Finset.Subset.rfl,fun _ ha _ hb eq => ml _ ha _ hb eq,fun _ ha _ hb eq => mr _ ha _ hb eq⟩
  obtain ⟨N,mem,largest⟩ := Finset.exists_max_image eligible Finset.card ⟨M,init⟩
  obtain ⟨ne',mn,rows,cols⟩ := Finset.mem_filter.mp mem
  have ne := Finset.mem_powerset.mp ne'
  have sat : ∀ e ∈ E \ N, ∃ f ∈ N, f.1 = e.1 ∨ f.2 = e.2 := by
    intro e he
    apply Classical.byContradiction
    intro apart
    obtain ⟨ee,en⟩ := Finset.mem_sdiff.mp he
    have insertInj {α : Type} (k : Fin n × Fin m → α) (inj : Set.InjOn k (N : Set (Fin n × Fin m)))
        (sep : ∀ f ∈ N, k f ≠ k e) : Set.InjOn k (↑(insert e N) : Set _) := by
      intro f hf g hg eq
      obtain ef | fn := Finset.mem_insert.mp hf
      · obtain eg | gn := Finset.mem_insert.mp hg
        · exact ef.trans eg.symm
        · exact False.elim (sep _ gn (eq.symm.trans (congrArg k ef)))
      · obtain eg | gn := Finset.mem_insert.mp hg
        · exact False.elim (sep _ fn (eq.trans (congrArg k eg)))
        · exact inj fn gn eq
    have mem' : insert e N ∈ eligible := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset ee ne), mn.trans (Finset.subset_insert _ _),
        insertInj Prod.fst rows (fun f hf eq => apart ⟨f,hf,Or.inl eq⟩),
        insertInj Prod.snd cols (fun f hf eq => apart ⟨f,hf,Or.inr eq⟩)⟩
    have card := largest _ mem'
    rw [Finset.card_insert_of_notMem en] at card
    omega
  let cheap := ∃ e ∈ E \ N, ∃ T : Finset (Fin (n+m)),
    (∀ f ∈ E.erase e, Fin.castAdd m f.1 ∈ T ∨ Fin.natAdd n f.2 ∈ T) ∧
    (E.erase e).card + T.card - 1 < C.size
  by_cases h : cheap
  · obtain ⟨e,he,T,cov,cost⟩ := h
    obtain ⟨D,ao,size,ev⟩ := compileStars n m (E.erase e) T cov
    obtain ⟨ee,en⟩ := Finset.mem_sdiff.mp he
    exact ⟨e,ee,fun hm => en (mn hm),D,size.trans_lt cost,ao,ev⟩
  · have expensive : ∀ e ∈ E \ N, ∀ T : Finset (Fin (n+m)),
        (∀ f ∈ E.erase e, Fin.castAdd m f.1 ∈ T ∨ Fin.natAdd n f.2 ∈ T) →
        C.size ≤ (E.erase e).card + T.card - 1 :=
      fun e he T cov => Nat.le_of_not_gt (fun cost => h ⟨e,he,T,cov,cost⟩)
    obtain ⟨e,ee,en,D,ds,df⟩ := core n m E N C G adj cyc hC (fun _ ha _ hb eq => eq.elim (rows ha hb) (cols ha hb)) ne no4
      (fun e ee l pos => mn (leaf e ee l pos)) low sat expensive
    exact ⟨e,ee,fun hm => en (mn hm),D,ds,df⟩

namespace PEqualNP.Outside.L_meta_17681
open PEqualNP.CircuitLowerBounds
def Child : Prop := ∀ (x1 x2 : ℕ) (x3 x4 : Finset (Fin x1 × Fin x2)) (x5 : PEqualNP.CircuitLowerBounds.Circuit) (x6 : SimpleGraph (Fin (x1 + x2))),   have x7 : Finset (Fin x1 × Fin x2) → PEqualNP.CircuitLowerBounds.Circuit → Prop := fun (x7 : Finset (Fin x1 × Fin x2)) (x8 : PEqualNP.CircuitLowerBounds.Circuit) => PEqualNP.TopForm.IsAO2 (x1 + x2) x8 ∧ ∀ (x9 : Fin (x1 + x2) → Bool), PEqualNP.MetaComplexity.circuitFun (x1 + x2) x8 x9 = Decidable.decide (∃ (x10 : Fin x1) (x11 : Fin x2), (x10, x11) ∈ x7 ∧ x9 (Fin.castAdd x2 x10) = Bool.true ∧ x9 (Fin.natAdd x1 x11) = Bool.true);   have x8 : Prop :=     ∃ (x8 : Fin (x1 + x2)),       have x9 : ℕ := (x6.neighborSet x8).ncard;       have x10 : Finset ℕ := PEqualNP.TopForm.readers (0 : ℕ) x5 ↑x8;       (2 : ℕ) ≤ x9 ∧ (x9 < x10.card ∨ x9 = x10.card ∧ ∃ x11 ∈ x10, (PEqualNP.MetaComplexity.NestedCover.gateAt x5 x11).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ ¬PEqualNP.TopForm.readers (x1 + x2) x5 x11 ⊆ x10);   (∀ (x9 x10 : Fin (x1 + x2)), x6.Adj x9 x10 ↔ ∃ x11 ∈ x3, x9 = Fin.castAdd x2 x11.1 ∧ x10 = Fin.natAdd x1 x11.2 ∨ x10 = Fin.castAdd x2 x11.1 ∧ x9 = Fin.natAdd x1 x11.2) → ¬x6.IsAcyclic → x7 x3 x5 → (∀ x12 ∈ x4, ∀ x14 ∈ x4, x12.1 = x14.1 ∨ x12.2 = x14.2 → x12 = x14) → x4 ⊆ x3 → (∀ (x14 x15 : Fin x1) (x16 x17 : Fin x2), x14 ≠ x15 → x16 ≠ x17 → ¬((x14, x16) ∈ x3 ∧ (x14, x17) ∈ x3 ∧ (x15, x16) ∈ x3 ∧ (x15, x17) ∈ x3)) → (∀ x15 ∈ x3, ((∀ x17 ∈ x3, x17.1 = x15.1 → x17 = x15) ∨ ∀ x17 ∈ x3, x17.2 = x15.2 → x17 = x15) → (x3.erase x15).Nonempty → x15 ∈ x4) → ¬x8 → (∀ x17 ∈ x3 \ x4, ∃ x19 ∈ x4, x19.1 = x17.1 ∨ x19.2 = x17.2) → (∀ x18 ∈ x3 \ x4, ∀ (x20 : Finset (Fin (x1 + x2))), (∀ x21 ∈ x3.erase x18, Fin.castAdd x2 x21.1 ∈ x20 ∨ Fin.natAdd x1 x21.2 ∈ x20) → x5.size ≤ (x3.erase x18).card + x20.card - (1 : ℕ)) → ∃ x19 ∈ x3, x19 ∉ x4 ∧ ∃ (x20 : PEqualNP.CircuitLowerBounds.Circuit), x20.size < x5.size ∧ x7 (x3.erase x19) x20
theorem core_iff_parent : Child ↔ Posted := by
  constructor
  · intro ch
    exact fromCore starConstructor ch
  · intro parent n m E M C G fit high adj cyc rep matching sub no4 leaf low saturated prices
    exact parent n m E M C G adj cyc rep
      (fun e he f hf h => matching e he f hf (Or.inl h))
      (fun e he f hf h => matching e he f hf (Or.inr h))
      sub no4 leaf low

theorem core_iff_global : Child ↔
    ∀ (a b : Nat) (E : Finset (Fin a × Fin b)),
      (PEqualNP.ReadTwo.Lin fun i j => (i,j) ∈ E) →
      ∀ (T : Finset (Fin a × Fin b)) (C : Circuit), T ⊆ E → mat T → computes E C →
        E.card + T.card ≤ C.size + 1 :=
  core_iff_parent.trans posted_scalar_iff
end PEqualNP.Outside.L_meta_17681
namespace PEqualNP.Outside.L_meta_17681
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm

theorem forest_puncture_price {a b : ℕ} (F T : Finset (Fin a × Fin b))
    (forest : (graph F).IsAcyclic) (sub : T ⊆ F) (mt : mat T)
    {D : Circuit} (rep : computes F D) : F.card + T.card ≤ D.size + 1 := by
  by_contra! cheap
  exact deficitCyclic F ⟨T,D,sub,mt,rep,by omega⟩ forest

end PEqualNP.Outside.L_meta_17681
namespace PEqualNP.Outside.L_meta_17681
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm

def atZero {a b : ℕ} (E : Finset (Fin a × Fin b)) (v : Fin (a+b)) :=
  E.filter fun e => leftEnd e ≠ v ∧ rightEnd e ≠ v

theorem atZeroFun {a b : ℕ} (E : Finset (Fin a × Fin b)) (v : Fin (a+b)) (x : Fin (a+b) → Bool) :
    edgeFun E (pinned v x) = edgeFun (atZero E v) x := by
  apply Bool.eq_iff_iff.mpr
  rw [edgeTrue,edgeTrue]
  constructor
  · rintro ⟨e,he,hh⟩
    obtain ⟨h1,h2,hx⟩ := pinEdge.mp hh
    exact ⟨e,Finset.mem_filter.mpr ⟨he,Ne.symm h1,Ne.symm h2⟩,hx⟩
  · rintro ⟨e,he,hx⟩
    obtain ⟨h,ha,hb⟩ := Finset.mem_filter.mp he
    exact ⟨e,h,pinEdge.mpr ⟨Ne.symm ha,Ne.symm hb,hx⟩⟩

theorem forestReaderBound {a b : ℕ} (E : Finset (Fin a × Fin b)) (v : Fin (a+b))
    {C : Circuit} (rep : computes E C)
    (forest : (graph (atZero E v)).IsAcyclic) (T : Finset (Fin a × Fin b))
    (sub : T ⊆ atZero E v) (mt : mat T) :
    (atZero E v).card + T.card + (readers 0 C v.val).card ≤ C.size + 1 := by
  let R := readers 0 C v.val
  have hr (j) (hj : j ∈ R) : j < C.size ∧ v.val ∈ (gateAt C j).inputs := by
    simpa only [R, memReaders, Nat.zero_add] using hj
  obtain ⟨S,u,hs,cost,_,ev⟩ := cutCircuit rep.1 v {v.val} R
    (by simp) (by intro j hj hz; simp at hz; have := v.isLt; omega)
    (fun j hj => ⟨v.val,(hr j hj).2,by simp⟩) (fun j hj => (hr j hj).1)
  have co : computes (atZero E v) (withOutput (a+b) S u) := by
    refine ⟨withOutputLegal hs u,funext fun x => ?_⟩
    rw [show circuitFun (a+b) (withOutput (a+b) S u) x = read S x u from withOutputEval S u x,ev x,congrFun rep.2 (pinned v x)]
    exact atZeroFun E v x
  have q := forest_puncture_price _ T forest sub mt co
  change (atZero E v).card + T.card ≤ S.size + 1 at q
  exact by change (atZero E v).card + T.card + R.card ≤ C.size + 1; omega

open scoped Sym2
theorem rankForest {V : Type} (G : SimpleGraph V) (r : V → Nat) (inj : Function.Injective r)
    (step : ∀ i j, G.Adj i j → r i + 1 = r j ∨ r j + 1 = r i) : G.IsAcyclic := by
  classical
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro u v uv
  rw [SimpleGraph.isBridge_iff]
  intro reach
  let k := min (r u) (r v)
  have sep (x y : V) (adj : G.Adj x y) (hx : r x ≤ k) (hy : ¬r y ≤ k) : s(x,y) = s(u,v) := by
    have h := step _ _ adj
    rcases step _ _ uv with pos|neg
    · have eq : k = r u := Nat.min_eq_left (by omega)
      have e1 : x = u := inj (by omega)
      have e2 : y = v := inj (by omega)
      rw [e1,e2]
    · have eq : k = r v := Nat.min_eq_right (by omega)
      have e1 : x = v := inj (by omega)
      have e2 : y = u := inj (by omega)
      rw [e1,e2,Sym2.eq_swap]
  have fixed (x y : V) (h : (G.deleteEdges {s(u,v)}).Adj x y) : r x ≤ k ↔ r y ≤ k := by
    obtain ⟨adj,no⟩ := SimpleGraph.deleteEdges_adj.mp h
    constructor
    · intro hx
      by_contra hy
      exact no (by simp [sep x y adj hx hy])
    · intro hy
      by_contra hx
      have e := sep y x adj.symm hy hx
      exact no (by simpa [Sym2.eq_swap] using (show s(y,x) ∈ ({s(u,v)} : Set (Sym2 V)) from by simp [e]))
  obtain ⟨w⟩ := reach
  have walk {x y : V} (p : (G.deleteEdges {s(u,v)}).Walk x y) : r x ≤ k ↔ r y ≤ k := by
    induction p with
    | nil => rfl
    | cons h p ih => exact (fixed _ _ h).trans ih
  have eq := walk w
  dsimp [k] at eq
  rcases step _ _ uv with h|h <;> omega

def ringBoard : Finset (Fin 5 × Fin 5) :=
  Finset.univ.filter fun e => e.1.val = e.2.val ∨ e.1.val = (e.2.val + 1) % 5
def ringMatch (v : Fin 10) : Finset (Fin 5 × Fin 5) :=
  (atZero ringBoard v).filter fun e => e.1.val = e.2.val
def cyclicIndex (v : Fin 10) := if v.val < 5 then 2*v.val else 2*(v.val-5)+1
def cyclicRank (v u : Fin 10) := (cyclicIndex u + 19 - cyclicIndex v) % 10

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem ringGeometry : ∀ v : Fin 10,
    (atZero ringBoard v).card = 8 ∧ (ringMatch v).card = 4 ∧
    (∀ i j, cyclicRank v i = cyclicRank v j → i = j) ∧
    ∀ e ∈ atZero ringBoard v, cyclicRank v (leftEnd e) + 1 = cyclicRank v (rightEnd e) ∨
      cyclicRank v (rightEnd e) + 1 = cyclicRank v (leftEnd e) := by decide +kernel

theorem tenRawReadPrice (C : Circuit) (rep : computes ringBoard C) (v : Fin 10) :
    11 + (readers 0 C v.val).card ≤ C.size := by
  obtain ⟨eight,four,inj,steps⟩ := ringGeometry v
  have forest : (graph (atZero ringBoard v)).IsAcyclic := by
    apply rankForest _ (cyclicRank v) (fun {x y} h => inj x y h)
    intro x y xy
    obtain ⟨e,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := (adj_graph _ _ _).mp xy
    · exact steps e he
    · exact (steps e he).symm
  have sub : ringMatch v ⊆ atZero ringBoard v := Finset.filter_subset _ _
  have di {e : Fin 5 × Fin 5} (he : e ∈ ringMatch v) : e.1 = e.2 :=
    Fin.ext (Finset.mem_filter.mp he).2
  have matchOK : mat (ringMatch v) := by
    constructor
    · intro x hx y hy h
      exact Prod.ext h ((di hx).symm.trans (h.trans (di hy)))
    · intro x hx y hy h
      exact Prod.ext ((di hx).trans (h.trans (di hy).symm)) h
  have h := forestReaderBound ringBoard v rep forest _ sub matchOK
  omega
end PEqualNP.Outside.L_meta_17681
namespace PEqualNP.Outside.L_meta_17681

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm

/-- Positive pin exposes the neighbors as singleton terms; remove all edges meeting them. -/
theorem absorbedPositive {n : ℕ} (G H : SimpleGraph (Fin n)) (v : Fin n) (A : Finset (Fin n))
    (nb : ∀ i, i ∈ A ↔ G.Adj v i)
    (remain : ∀ i j, H.Adj i j ↔ G.Adj i j ∧ i ≠ v ∧ j ≠ v ∧ i ∉ A ∧ j ∉ A)
    (x : Fin n → Bool) :
    ForestSource.F G ∅ (Function.update x v true) = ForestSource.F H A x := by
  apply Bool.eq_iff_iff.mpr
  rw [ForestSource.F_true,ForestSource.F_true]
  simp only [Finset.notMem_empty, false_and, exists_false, false_or]
  constructor
  · rintro ⟨i,j,ij,hi,hj⟩
    by_cases iv : i = v
    · subst i
      exact Or.inl ⟨j,(nb j).2 ij,by simpa [Function.update_of_ne ij.ne.symm] using hj⟩
    by_cases jv : j = v
    · subst j
      exact Or.inl ⟨i,(nb i).2 ij.symm,by simpa [Function.update_of_ne iv] using hi⟩
    rw [Function.update_of_ne iv] at hi
    rw [Function.update_of_ne jv] at hj
    by_cases ia : i ∈ A
    · exact Or.inl ⟨i,ia,hi⟩
    by_cases ja : j ∈ A
    · exact Or.inl ⟨j,ja,hj⟩
    exact Or.inr ⟨i,j,(remain i j).2 ⟨ij,iv,jv,ia,ja⟩,hi,hj⟩
  · rintro (⟨i,hi,hx⟩|⟨i,j,ij,hi,hj⟩)
    · have edge := (nb i).1 hi
      refine ⟨v,i,edge,by simp,?_⟩
      simpa [Function.update_of_ne edge.ne.symm] using hx
    · obtain ⟨e,iv,jv,_,_⟩ := (remain i j).1 ij
      exact ⟨i,j,e,by simpa [Function.update_of_ne iv] using hi,by simpa [Function.update_of_ne jv] using hj⟩

theorem positiveForestPrice {n : ℕ} (G H : SimpleGraph (Fin n)) (v : Fin n) (A : Finset (Fin n))
    (nb : ∀ i, i ∈ A ↔ G.Adj v i)
    (remain : ∀ i j, H.Adj i j ↔ G.Adj i j ∧ i ≠ v ∧ j ≠ v ∧ i ∉ A ∧ j ∉ A)
    (forest : H.IsAcyclic) (nonempty : A.Nonempty) (k : ℕ)
    (floor : ∀ T, ForestSource.Cov H T → k ≤ T.card)
    (D : Circuit) (ao : IsAO2 n D)
    (rep : ∀ x, circuitFun n D x = ForestSource.F G ∅ (Function.update x v true)) :
    A.card + H.edgeSet.ncard + k ≤ D.size+1 := by
  apply ForestSource.claimQ _ _ H A k _ rfl forest (fun i j h => ((remain i j).1 h).2.2.2.1)
    floor (Or.inl nonempty)
  refine ⟨D,fun g hg => ⟨?_,(ao.2.2 g hg).le⟩,le_rfl,?_⟩
  · rcases ao.1 g hg with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · intro x
    exact (rep x).trans (absorbedPositive G H v A nb remain x)

end PEqualNP.Outside.L_meta_17681
namespace PEqualNP.Outside.L_meta_17681

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm

def hood10 (v : Fin 10) : Finset (Fin 10) :=
  Finset.univ.filter fun w => (cyclicIndex w+1)%10=cyclicIndex v ∨ (cyclicIndex v+1)%10=cyclicIndex w

def residual10 (v : Fin 10) : Finset (Fin 5 × Fin 5) :=
  (atZero ringBoard v).filter fun e => leftEnd e ∉ hood10 v ∧ rightEnd e ∉ hood10 v

def residualMatch10 (v : Fin 10) :=
  (residual10 v).filter fun e => e.1.val = e.2.val

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem positiveCounts10 : ∀ v : Fin 10, (hood10 v).card=2 ∧
    (residual10 v).card=6 ∧ (residualMatch10 v).card=3 ∧
    ∀ i : Fin 10, i ∈ hood10 v ↔
      ∃ e ∈ ringBoard, (v=leftEnd e ∧ i=rightEnd e) ∨ (i=leftEnd e ∧ v=rightEnd e) := by
  decide +kernel

theorem trueCofactor10 (v : Fin 10) (D : Circuit) (ao : IsAO2 10 D)
    (rep : ∀ x, circuitFun 10 D x = ForestSource.F (graph ringBoard) ∅ (Function.update x v true)) :
    10 ≤ D.size := by
  obtain ⟨ac,ec,mc,hood⟩ := positiveCounts10 v
  let A := hood10 v
  let E := residual10 v
  let T := residualMatch10 v
  have sub : T ⊆ E := Finset.filter_subset _ _
  have diag {e : Fin 5 × Fin 5} (he : e ∈ T) : e.1 = e.2 := Fin.ext (Finset.mem_filter.mp he).2
  have mt : mat T := by
    constructor
    · intro x hx y hy h
      exact Prod.ext h ((diag hx).symm.trans (h.trans (diag hy)))
    · intro x hx y hy h
      exact Prod.ext ((diag hx).trans (h.trans (diag hy).symm)) h
  obtain ⟨H,adj,card,cov⟩ := GraphSource 5 5 E T sub
    (fun _ he _ hf h => mt.1 he hf h) (fun _ he _ hf h => mt.2 he hf h)
  have eq : H = graph E := by
    apply SimpleGraph.ext
    funext i j
    exact propext ((adj i j).trans (adj_graph E i j).symm)
  subst H
  have forest : (graph E).IsAcyclic := by
    obtain ⟨_,_,inj,steps⟩ := ringGeometry v
    apply rankForest _ (cyclicRank v) (fun {x y} h => inj x y h)
    intro i j h
    obtain ⟨e,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := (adj_graph E i j).mp h
    · exact steps e (Finset.mem_filter.mp he).1
    · exact (steps e (Finset.mem_filter.mp he).1).symm
  have nb (i : Fin 10) : i ∈ A ↔ (graph ringBoard).Adj v i := (hood i).trans (adj_graph _ _ _).symm
  have remain (i j : Fin 10) : (graph E).Adj i j ↔
      (graph ringBoard).Adj i j ∧ i ≠ v ∧ j ≠ v ∧ i ∉ A ∧ j ∉ A := by
    rw [adj_graph,adj_graph]
    constructor
    · rintro ⟨e,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · obtain ⟨h,ia,ja⟩ := Finset.mem_filter.mp he
        obtain ⟨m,iv,jv⟩ := Finset.mem_filter.mp h
        exact ⟨⟨e,m,Or.inl ⟨rfl,rfl⟩⟩,iv,jv,ia,ja⟩
      · obtain ⟨h,ia,ja⟩ := Finset.mem_filter.mp he
        obtain ⟨m,iv,jv⟩ := Finset.mem_filter.mp h
        exact ⟨⟨e,m,Or.inr ⟨rfl,rfl⟩⟩,jv,iv,ja,ia⟩
    · rintro ⟨⟨e,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩,iv,jv,ia,ja⟩
      · exact ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he,iv,jv⟩,ia,ja⟩,Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he,jv,iv⟩,ja,ia⟩,Or.inr ⟨rfl,rfl⟩⟩
  have nz : A.Nonempty := Finset.card_pos.mp (by change 0 < (hood10 v).card; omega)
  have p := positiveForestPrice (graph ringBoard) (graph E) v A nb remain forest nz T.card cov D ao rep
  change (hood10 v).card + (graph E).edgeSet.ncard + (residualMatch10 v).card ≤ D.size+1 at p
  change (graph E).edgeSet.ncard = (residual10 v).card at card
  omega

end PEqualNP.Outside.L_meta_17681


-- The evaluation preliminaries through val_ofFn_lt are from L_meta_3545 (Apache-2.0).
namespace PEqualNP.Outside.L_meta_17681.Weights


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def W (gs : List Gate) (w : List Bool) : List Bool := gs.foldl step w

theorem wires_W (C : Circuit) (x : List Bool) : C.wires x = W C.gates x := rfl

theorem eval_W (C : Circuit) (x : List Bool) : C.eval x = (W C.gates x).getD C.output false := rfl

theorem circuitFun_W (n : ℕ) (C : Circuit) (x : Fin n → Bool) :
    circuitFun n C x = (W C.gates (List.ofFn x)).getD C.output false := rfl

theorem W_nil (w : List Bool) : W [] w = w := rfl

theorem W_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    W (g :: gs) w = W gs (step w g) := rfl

theorem W_single (g : Gate) (w : List Bool) : W [g] w = step w g := rfl

theorem W_append (a b : List Gate) (w : List Bool) : W (a ++ b) w = W b (W a w) := by
  simp [W, List.foldl_append]

theorem W_snoc (gs : List Gate) (g : Gate) (w : List Bool) : W (gs ++ [g]) w = step (W gs w) g := by
  rw [W_append]; rfl

theorem W_split (gs : List Gate) (w : List Bool) (j : ℕ) :
    W gs w = W (gs.drop j) (W (gs.take j) w) := by
  rw [← W_append, List.take_append_drop]

theorem step_len (w : List Bool) (g : Gate) : (step w g).length = w.length + 1 := by
  simp [step]

theorem W_length (gs : List Gate) :
    ∀ w : List Bool, (W gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [W]
  | cons g gs ih =>
    intro w
    rw [W_cons, ih, step_len, List.length_cons]
    omega

theorem getD_app_lt (l l2 : List Bool) (i : ℕ) (h : i < l.length) :
    (l ++ l2).getD i false = l.getD i false := by
  simp [List.getD, List.getElem?_append_left h]

theorem getD_app_len (l : List Bool) (v : Bool) : (l ++ [v]).getD l.length false = v := by
  simp [List.getD]

theorem getD_ge (l : List Bool) (i : ℕ) (h : l.length ≤ i) : l.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem step_lt (w : List Bool) (g : Gate) (i : ℕ) (h : i < w.length) :
    (step w g).getD i false = w.getD i false := getD_app_lt w _ i h

theorem step_last (w : List Bool) (g : Gate) (k : ℕ) (hk : k = w.length) :
    (step w g).getD k false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  subst hk; exact getD_app_len w _

theorem W_prefix (gs : List Gate) :
    ∀ (w : List Bool) (i : ℕ), i < w.length → (W gs w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i hi
    rw [W_cons, ih (step w g) i (by rw [step_len]; omega)]
    exact getD_app_lt w _ i hi

theorem W_ge (gs : List Gate) (w : List Bool) (i : ℕ) (h : w.length + gs.length ≤ i) :
    (W gs w).getD i false = false := getD_ge _ _ (by rw [W_length]; exact h)

theorem W_snoc_getD (gs : List Gate) (g : Gate) (w : List Bool) (t : ℕ) :
    (W (gs ++ [g]) w).getD t false =
      if t = w.length + gs.length then g.op.eval (g.inputs.map fun i => (W gs w).getD i false)
      else (W gs w).getD t false := by
  rw [W_snoc]
  by_cases ht : t = w.length + gs.length
  · rw [if_pos ht, step_last _ _ _ (by rw [W_length]; exact ht)]
  · rw [if_neg ht]
    by_cases hlt : t < w.length + gs.length
    · exact step_lt _ _ _ (by rw [W_length]; exact hlt)
    · rw [getD_ge _ _ (by rw [step_len, W_length]; omega), getD_ge _ _ (by rw [W_length]; omega)]

theorem W_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
    (W gs w).getD (w.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i =>
        if i < w.length + j then (W gs w).getD i false else false) := by
  induction gs generalizing w j with
  | nil => simp at hj
  | cons g gs ih =>
    rw [W_cons]
    cases j with
    | zero =>
      have h1 : w.length < (step w g).length := by simp [step]
      rw [Nat.add_zero, W_prefix gs (step w g) w.length h1]
      simp only [List.getElem_cons_zero]
      rw [step_last w g w.length rfl]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < w.length
      · rw [if_pos hi, W_prefix gs (step w g) i (by simp [step]; omega)]
        exact (step_lt w g i hi).symm
      · rw [if_neg hi]; exact getD_ge w i (by omega)
    | succ j =>
      have hj' : j < gs.length := by simpa using hj
      have key := ih (step w g) j hj'
      have hl : (step w g).length = w.length + 1 := step_len w g
      rw [hl] at key
      have e : w.length + (j + 1) = w.length + 1 + j := by omega
      simp only [List.getElem_cons_succ]
      rw [e]
      exact key

theorem W_gate_pre (gs pre post : List Gate) (g : Gate) (w : List Bool)
    (h : gs = pre ++ g :: post) :
    (W gs w).getD (w.length + pre.length) false =
      g.op.eval (g.inputs.map fun i => (W pre w).getD i false) := by
  subst h
  rw [W_append, W_cons, W_prefix _ _ _ (by rw [step_len, W_length]; omega)]
  exact step_last _ _ _ (by rw [W_length])

theorem ofFn_getD {n : ℕ} (x : Fin n → Bool) (u : ℕ) (hu : u < n) :
    (List.ofFn x).getD u false = x ⟨u, hu⟩ := by
  simp [List.getD_eq_getElem?_getD, hu]

theorem ofFn_getD_ge {n : ℕ} (x : Fin n → Bool) (u : ℕ) (hu : n ≤ u) :
    (List.ofFn x).getD u false = false := getD_ge _ _ (by simpa using hu)

theorem split_gates (gs : List Gate) (j : ℕ) (hj : j < gs.length) :
    ∃ (pre post : List Gate), gs = pre ++ gs[j] :: post ∧ pre.length = j := by
  refine ⟨gs.take j, gs.drop (j + 1), ?_, by simp; omega⟩
  rw [List.cons_getElem_drop_succ, List.take_append_drop]

theorem split2 (gs : List Gate) : ∀ (j : ℕ) (g : Gate), gs[j]? = some g →
    ∃ pre post, pre.length = j ∧ gs = pre ++ g :: post ∧ ∀ g2, gs.set j g2 = pre ++ g2 :: post := by
  induction gs with
  | nil => intro j g h; simp at h
  | cons a gs ih =>
    intro j g h
    cases j with
    | zero =>
      have ha : a = g := by simpa using h
      subst ha
      exact ⟨[], gs, rfl, rfl, fun g2 => rfl⟩
    | succ j =>
      have h2 : gs[j]? = some g := by simpa using h
      obtain ⟨pre, post, hl, e1, e2⟩ := ih j g h2
      refine ⟨a :: pre, post, by rw [List.length_cons, hl], ?_, fun g2 => ?_⟩
      · exact congrArg (List.cons a) e1
      · exact congrArg (List.cons a) (e2 g2)

theorem step_congr (P : List Bool) (g1 g2 : Gate)
    (h : g1.op.eval (g1.inputs.map fun i => P.getD i false)
      = g2.op.eval (g2.inputs.map fun i => P.getD i false)) :
    step P g1 = step P g2 := by
  show P ++ [_] = P ++ [_]
  rw [h]

theorem gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j = C.gates[j] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hj]

theorem gateAt_mem {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j ∈ C.gates := by
  rw [gateAt_eq hj]; exact List.getElem_mem hj

theorem gateAt_ge {C : Circuit} {j : ℕ} (hj : C.gates.length ≤ j) :
    gateAt C j = ⟨GateOp.or, []⟩ := by
  simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]

theorem getElem?_gateAt {C : Circuit} {j : ℕ} {g : Gate} (h : C.gates[j]? = some g) :
    gateAt C j = g ∧ j < C.gates.length := by
  have hj : j < C.gates.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h
  refine ⟨?_, hj⟩
  rw [gateAt_eq hj]
  rw [List.getElem?_eq_getElem hj] at h
  exact Option.some.inj h

theorem eval_and_iff (l : List ℕ) (f : ℕ → Bool) :
    GateOp.and.eval (l.map f) = true ↔ ∀ i ∈ l, f i = true := by
  simp [GateOp.eval]

theorem eval_or_iff (l : List ℕ) (f : ℕ → Bool) :
    GateOp.or.eval (l.map f) = true ↔ ∃ i ∈ l, f i = true := by
  simp [GateOp.eval]

theorem eval_and2 (a b : Bool) : GateOp.and.eval [a, b] = (a && b) := by
  cases a <;> cases b <;> rfl

theorem eval_or2 (a b : Bool) : GateOp.or.eval [a, b] = (a || b) := by
  cases a <;> cases b <;> rfl

theorem eval_and1 (a : Bool) : GateOp.and.eval [a] = a := by cases a <;> rfl

theorem eval_or1 (a : Bool) : GateOp.or.eval [a] = a := by cases a <;> rfl


def val (C : Circuit) (x : List Bool) (u : ℕ) : Bool := (C.wires x).getD u false

theorem eval_eq_val (C : Circuit) (x : List Bool) : C.eval x = val C x C.output := rfl

theorem circuitFun_val (n : ℕ) (C : Circuit) (x : Fin n → Bool) :
    circuitFun n C x = val C (List.ofFn x) C.output := rfl

theorem val_input {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ} (hu : u < n) :
    val C x u = x.getD u false := W_prefix _ _ _ (by omega)

theorem val_ge {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ}
    (hu : n + C.gates.length ≤ u) : val C x u = false := W_ge _ _ _ (by omega)

theorem val_gate {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {j : ℕ}
    (hj : j < C.gates.length) :
    val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
      if i < n + j then val C x i else false) := by
  subst hx
  rw [gateAt_eq hj]
  exact W_gate C.gates x j hj

theorem val_gate_rb {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {j : ℕ}
    (hj : j < C.gates.length) (hrb : ∀ i ∈ (gateAt C j).inputs, i < n + j) :
    val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => val C x i) := by
  rw [val_gate hx hj]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [if_pos (hrb i hi)]

theorem val_ofFn {n : ℕ} (C : Circuit) (x : Fin n → Bool) (u : Fin n) :
    val C (List.ofFn x) u.val = x u := by
  rw [val_input (n := n) (by simp) u.isLt]
  simp [List.getD_eq_getElem?_getD]

theorem val_ofFn_lt {n : ℕ} (C : Circuit) (x : Fin n → Bool) (u : ℕ) (hu : u < n) :
    val C (List.ofFn x) u = x ⟨u, hu⟩ := val_ofFn C x ⟨u, hu⟩

open PEqualNP.TopForm

theorem first_reader {n : Nat} (C : Circuit) (rb : ReadsBack n C) (z : Fin n)
    (X Y : Fin n → Bool) (off : ∀ v : Fin n, v ≠ z → X v = Y v)
    (zero : X z = false) (out : C.output ≠ z.val)
    (diff : circuitFun n C X ≠ circuitFun n C Y)
    (andOnly : ∀ j < C.gates.length, z.val ∈ (gateAt C j).inputs →
      (gateAt C j).op = GateOp.and) :
    ∃ j < C.gates.length, z.val ∈ (gateAt C j).inputs ∧
      ∀ i ∈ (gateAt C j).inputs, i ≠ z.val → val C (List.ofFn X) i = true := by
  classical
  let old := val C (List.ofFn X)
  let new := val C (List.ofFn Y)
  have ex : ∃ w : Nat, w ≠ z.val ∧ old w ≠ new w := ⟨C.output,out,diff⟩
  let w := Nat.find ex
  obtain ⟨wz,wc⟩ : w ≠ z.val ∧ old w ≠ new w := Nat.find_spec ex
  have earlier (i : Nat) (hi : i < w) (iz : i ≠ z.val) : old i = new i := by
    by_contra h
    exact Nat.find_min ex hi ⟨iz,h⟩
  have lo : n ≤ w := by
    by_contra! small
    apply wc
    change val C (List.ofFn X) w = val C (List.ofFn Y) w
    rw [val_ofFn_lt _ _ _ small,val_ofFn_lt _ _ _ small]
    exact off _ (fun e => wz (congrArg Fin.val e))
  have hi : w < n+C.gates.length := by
    by_contra! big
    apply wc
    change val C (List.ofFn X) w = val C (List.ofFn Y) w
    rw [val_ge (by simp) (n:=n) big,val_ge (by simp) (n:=n) big]
  let j := w-n
  have wj : n+j=w := by dsimp only [j]; omega
  have valid : j<C.gates.length := by omega
  have leval : old w = (gateAt C j).op.eval ((gateAt C j).inputs.map old) := by
    rw [←wj]
    exact val_gate_rb (by simp) valid (rb j valid)
  have reval : new w = (gateAt C j).op.eval ((gateAt C j).inputs.map new) := by
    rw [←wj]
    exact val_gate_rb (by simp) valid (rb j valid)
  have before (i) (e : i ∈ (gateAt C j).inputs) : i < w := wj ▸ rb j valid i e
  have reads : z.val ∈ (gateAt C j).inputs := by
    by_contra h
    apply wc
    rw [leval,reval]
    congr 1
    apply List.map_congr_left
    intro i e
    exact earlier i (before i e) (fun eq => h (eq ▸ e))
  have hop := andOnly j valid reads
  have z0 : old z.val = false := (val_ofFn C X z).trans zero
  have low : old w ≠ true := by
    intro yes
    rw [leval,hop,eval_and_iff] at yes
    have h := yes z.val reads
    rw [z0] at h
    contradiction
  have high : new w = true := by
    cases l : old w <;> cases r : new w <;> simp_all
  rw [reval,hop,eval_and_iff] at high
  refine ⟨j,valid,reads,?_⟩
  intro i e iz
  exact (earlier i (before i e) iz).trans (high i e)

end PEqualNP.Outside.L_meta_17681.Weights

-- Wire bypass lemmas from the published L_meta_1485.
namespace PEqualNP.Outside.L_meta_17681.Weights.Bypass

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepWire x := rfl

lemma foldl_length (gs : List Gate) (w : List Bool) :
    (gs.foldl stepWire w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [stepWire]
    omega

lemma foldl_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl stepWire w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlt : i < (stepWire w g).length := by simp [stepWire]; omega
    rw [ih (stepWire w g) hlt]
    simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_ge (w : List Bool) (i : ℕ) (hi : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

lemma foldl_getD_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
    (gs.foldl stepWire w).getD (w.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i =>
        if i < w.length + j then (gs.foldl stepWire w).getD i false else false) := by
  induction gs generalizing w j with
  | nil => simp at hj
  | cons g gs ih =>
    rw [List.foldl_cons]
    cases j with
    | zero =>
      have h1 : w.length < (stepWire w g).length := by simp [stepWire]
      rw [Nat.add_zero, foldl_getD_lt gs (stepWire w g) w.length h1]
      simp only [List.getElem_cons_zero]
      have h2 : (stepWire w g).getD w.length false =
          g.op.eval (g.inputs.map fun i => w.getD i false) := by
        simp [stepWire, List.getD_eq_getElem?_getD]
      rw [h2]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < w.length
      · rw [if_pos hi, foldl_getD_lt gs (stepWire w g) i (by simp [stepWire]; omega)]
        simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      · rw [if_neg hi]; exact getD_ge w i (by omega)
    | succ j =>
      have hj' : j < gs.length := by simpa using hj
      have key := ih (stepWire w g) j hj'
      have hl : (stepWire w g).length = w.length + 1 := by simp [stepWire]
      rw [hl] at key
      have e : w.length + (j + 1) = w.length + 1 + j := by omega
      simp only [List.getElem_cons_succ]
      rw [e]
      exact key

def val (C : Circuit) (x : List Bool) (u : ℕ) : Bool := (C.wires x).getD u false

lemma eval_eq_val (C : Circuit) (x : List Bool) : C.eval x = val C x C.output := rfl

lemma gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j = C.gates[j] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hj]

lemma gateAt_mem {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j ∈ C.gates := by
  rw [gateAt_eq hj]; exact List.getElem_mem hj

lemma val_input {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ} (hu : u < n) :
    val C x u = x.getD u false := by
  unfold val; rw [wires_eq_foldl]; exact foldl_getD_lt _ _ _ (by omega)

lemma val_ge {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ}
    (hu : n + C.gates.length ≤ u) : val C x u = false := by
  unfold val; apply getD_ge; rw [wires_eq_foldl, foldl_length]; omega

lemma val_gate {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {j : ℕ}
    (hj : j < C.gates.length) :
    val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
      if i < n + j then val C x i else false) := by
  subst hx
  rw [gateAt_eq hj]
  exact foldl_getD_gate C.gates x j hj

def OpMono (R : Bool → Bool → Prop) : Prop :=
  ∀ (op : GateOp), (op = GateOp.and ∨ op = GateOp.or) → ∀ (l : List ℕ) (f g : ℕ → Bool),
    (∀ i ∈ l, R (f i) (g i)) → R (op.eval (l.map f)) (op.eval (l.map g))

lemma opMono_eq : OpMono Eq := by
  intro op _ l f g h
  rw [List.map_congr_left h]

lemma opMono_imp : OpMono (fun a b => a = true → b = true) := by
  intro op hop l f g h
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
    intro h1 i hi; exact h i hi (h1 i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
    rintro ⟨i, hi, h1⟩; exact ⟨i, hi, h i hi h1⟩

lemma val_or {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
    (hr : r < C.gates.length) (hop : (gateAt C r).op = GateOp.or) :
    val C x (n + r) = true ↔ ∃ i ∈ (gateAt C r).inputs, i < n + r ∧ val C x i = true := by
  rw [val_gate hx hr, hop]
  simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
  constructor
  · rintro ⟨i, hi, h⟩
    by_cases hlt : i < n + r
    · rw [if_pos hlt] at h; exact ⟨i, hi, hlt, h⟩
    · rw [if_neg hlt] at h; cases h
  · rintro ⟨i, hi, hlt, h⟩
    exact ⟨i, hi, by rw [if_pos hlt]; exact h⟩

lemma val_and {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
    (hr : r < C.gates.length) (hop : (gateAt C r).op = GateOp.and) :
    val C x (n + r) = true ↔ ∀ i ∈ (gateAt C r).inputs, i < n + r ∧ val C x i = true := by
  rw [val_gate hx hr, hop]
  simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
  constructor
  · intro h i hi
    have h' := h i hi
    by_cases hlt : i < n + r
    · rw [if_pos hlt] at h'; exact ⟨hlt, h'⟩
    · rw [if_neg hlt] at h'; cases h'
  · intro h i hi
    rw [if_pos (h i hi).1]; exact (h i hi).2

lemma val_prefix {n : ℕ} {C D : Circuit} {x : List Bool} (hx : x.length = n) {m : ℕ}
    (hmC : m ≤ C.gates.length) (hmD : m ≤ D.gates.length)
    (hg : ∀ k < m, gateAt D k = gateAt C k) : ∀ u, u < n + m → val D x u = val C x u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hu
    by_cases hun : u < n
    · rw [val_input hx hun, val_input hx hun]
    · obtain ⟨k, rfl⟩ : ∃ k, u = n + k := ⟨u - n, by omega⟩
      have hk : k < m := by omega
      rw [val_gate hx (by omega), val_gate hx (by omega), hg k hk]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < n + k
      · rw [if_pos hi, if_pos hi]; exact ih i hi (by omega)
      · rw [if_neg hi, if_neg hi]

def aliasWire (w i u : ℕ) : ℕ := if u = w then i else if w < u then u - 1 else u

def aliasGate (w i : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (aliasWire w i)⟩

def bypass (n : ℕ) (C : Circuit) (r i : ℕ) : Circuit :=
  ⟨(List.range (C.gates.length - 1)).map (fun k =>
      if k < r then gateAt C k else aliasGate (n + r) i (gateAt C (k + 1))),
    aliasWire (n + r) i C.output⟩

lemma bypass_length (n : ℕ) (C : Circuit) (r i : ℕ) :
    (bypass n C r i).gates.length = C.gates.length - 1 := by simp [bypass]

lemma bypass_output (n : ℕ) (C : Circuit) (r i : ℕ) :
    (bypass n C r i).output = aliasWire (n + r) i C.output := rfl

lemma gateAt_bypass {n : ℕ} {C : Circuit} {r i k : ℕ} (hk : k < C.gates.length - 1) :
    gateAt (bypass n C r i) k =
      if k < r then gateAt C k else aliasGate (n + r) i (gateAt C (k + 1)) := by
  have hk' : k < (bypass n C r i).gates.length := by rw [bypass_length]; exact hk
  rw [gateAt_eq hk']
  simp [bypass]

lemma bypass_val_lt {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r i : ℕ}
    (hr : r < C.gates.length) : ∀ u, u < n + r → val (bypass n C r i) x u = val C x u := by
  apply val_prefix hx (by omega) (by rw [bypass_length]; omega)
  intro k hk
  rw [gateAt_bypass (by omega), if_pos hk]

lemma aliasWire_self (w i : ℕ) : aliasWire w i w = i := by simp [aliasWire]

lemma aliasWire_lt_self {w i u : ℕ} (hu : u < w) : aliasWire w i u = u := by
  unfold aliasWire; rw [if_neg (by omega), if_neg (by omega)]

lemma aliasWire_gt_self {w i u : ℕ} (hu : w < u) : aliasWire w i u = u - 1 := by
  unfold aliasWire; rw [if_neg (by omega), if_pos hu]

lemma bypass_rel {R : Bool → Bool → Prop} (hrefl : ∀ b, R b b) (hmono : OpMono R)
    {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n)
    (hAO : ∀ k < C.gates.length,
      (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or)
    {r i : ℕ} (hr : r < C.gates.length) (hi : i < n + r ∨ n + C.gates.length ≤ i)
    (hR : (∃ k, k < C.gates.length ∧ n + r ∈ (gateAt C k).inputs) →
      R (val C x (n + r)) (val C x i)) :
    ∀ u, u ≠ n + r → R (val C x u) (val (bypass n C r i) x (aliasWire (n + r) i u)) := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hne
    by_cases hlt : u < n + r
    · rw [aliasWire_lt_self hlt, bypass_val_lt hx hr u hlt]; exact hrefl _
    · rw [aliasWire_gt_self (by omega)]
      by_cases hge : n + C.gates.length ≤ u
      · rw [val_ge hx hge, val_ge hx (by rw [bypass_length]; omega)]; exact hrefl _
      · obtain ⟨k, rfl⟩ : ∃ k, u = n + (k + 1) := ⟨u - n - 1, by omega⟩
        have hk1 : k + 1 < C.gates.length := by omega
        have hkr : ¬ k < r := by omega
        have e : n + (k + 1) - 1 = n + k := by omega
        rw [e, val_gate hx hk1, val_gate hx (by rw [bypass_length]; omega),
          gateAt_bypass (by omega), if_neg hkr]
        simp only [aliasGate, List.map_map]
        refine hmono _ (hAO _ hk1) _ _ _ ?_
        intro i' hi'
        simp only [Function.comp_apply]
        by_cases h1 : i' = n + r
        · subst h1
          rw [aliasWire_self, if_pos (by omega)]
          have hgi : (if i < n + k then val (bypass n C r i) x i else false) = val C x i := by
            rcases hi with hi | hi
            · rw [if_pos (by omega), bypass_val_lt hx hr i hi]
            · rw [if_neg (by omega), val_ge hx hi]
          rw [hgi]
          exact hR ⟨k + 1, hk1, hi'⟩
        · by_cases h2 : i' < n + r
          · rw [aliasWire_lt_self h2, if_pos (by omega), if_pos (by omega),
              bypass_val_lt hx hr i' h2]
            exact hrefl _
          · by_cases h3 : i' < n + (k + 1)
            · have key := ih i' h3 h1
              rw [aliasWire_gt_self (by omega)] at key
              rw [aliasWire_gt_self (by omega), if_pos h3, if_pos (by omega)]
              exact key
            · rw [aliasWire_gt_self (by omega), if_neg h3, if_neg (by omega)]
              exact hrefl _

lemma bypass_eval_rel {R : Bool → Bool → Prop} (hrefl : ∀ b, R b b) (hmono : OpMono R)
    {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n)
    (hAO : ∀ k < C.gates.length,
      (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or)
    {r i : ℕ} (hr : r < C.gates.length) (hi : i < n + r ∨ n + C.gates.length ≤ i)
    (hR : R (val C x (n + r)) (val C x i)) :
    R (C.eval x) ((bypass n C r i).eval x) := by
  rw [eval_eq_val, eval_eq_val, bypass_output]
  by_cases h : C.output = n + r
  · have hgi : val (bypass n C r i) x i = val C x i := by
      rcases hi with hi | hi
      · exact bypass_val_lt hx hr i hi
      · rw [val_ge hx hi, val_ge hx (by rw [bypass_length]; omega)]
    rw [h, aliasWire_self, hgi]; exact hR
  · exact bypass_rel hrefl hmono hx hAO hr hi (fun _ => hR) _ h

lemma bypass_eval_eq {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n)
    (hAO : ∀ k < C.gates.length,
      (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or)
    {r i : ℕ} (hr : r < C.gates.length) (hi : i < n + r ∨ n + C.gates.length ≤ i)
    (hR : val C x (n + r) = val C x i) :
    (bypass n C r i).eval x = C.eval x :=
  (bypass_eval_rel (R := Eq) (fun _ => rfl) opMono_eq hx hAO hr hi hR).symm

lemma bypass_eval_unread {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n)
    (hAO : ∀ k < C.gates.length,
      (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or)
    {r i : ℕ} (hr : r < C.gates.length) (hi : i < n + r ∨ n + C.gates.length ≤ i)
    (hout : C.output ≠ n + r)
    (hno : ∀ k < C.gates.length, n + r ∉ (gateAt C k).inputs) :
    (bypass n C r i).eval x = C.eval x := by
  rw [eval_eq_val, eval_eq_val, bypass_output]
  exact (bypass_rel (R := Eq) (fun _ => rfl) opMono_eq hx hAO hr hi
    (fun ⟨k, hk, hm⟩ => absurd hm (hno k hk)) _ hout).symm

lemma bypass_AO {n : ℕ} {C : Circuit} {r i : ℕ} (hr : r < C.gates.length)
    (hAO : ∀ k < C.gates.length,
      (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or) :
    ∀ k < (bypass n C r i).gates.length,
      (gateAt (bypass n C r i) k).op = GateOp.and ∨
        (gateAt (bypass n C r i) k).op = GateOp.or := by
  intro k hk
  rw [bypass_length] at hk
  rw [gateAt_bypass hk]
  split_ifs with h
  · exact hAO k (by omega)
  · exact hAO (k + 1) (by omega)

lemma bypass_mem {n : ℕ} {C : Circuit} {r i : ℕ} :
    ∀ g ∈ (bypass n C r i).gates, ∃ g' ∈ C.gates, g.op = g'.op ∧
      g.inputs.length = g'.inputs.length := by
  intro g hg
  simp only [bypass, List.mem_map, List.mem_range] at hg
  obtain ⟨k, hk, rfl⟩ := hg
  split_ifs with h
  · exact ⟨gateAt C k, gateAt_mem (by omega), rfl, rfl⟩
  · exact ⟨gateAt C (k + 1), gateAt_mem (by omega), rfl, by simp [aliasGate]⟩

lemma aliasWire_lt {w i u m : ℕ} (hi : i < w) (hwm : w ≤ m) (hu : u < m + 1) :
    aliasWire w i u < m := by
  unfold aliasWire; split_ifs <;> omega

lemma bypass_readsBack {n : ℕ} {C : Circuit} {r i : ℕ} (hi : i < n + r)
    (hRB : ∀ k < C.gates.length, ∀ u ∈ (gateAt C k).inputs, u < n + k) :
    ∀ k < (bypass n C r i).gates.length,
      ∀ u ∈ (gateAt (bypass n C r i) k).inputs, u < n + k := by
  intro k hk u hu
  rw [bypass_length] at hk
  rw [gateAt_bypass hk] at hu
  split_ifs at hu with h
  · exact hRB k (by omega) u hu
  · simp only [aliasGate, List.mem_map] at hu
    obtain ⟨u', hu', rfl⟩ := hu
    have := hRB (k + 1) (by omega) u' hu'
    exact aliasWire_lt hi (by omega) (by omega)

lemma isAO2_bypass {n : ℕ} {D : Circuit} {r i : ℕ} (hD : PEqualNP.TopForm.IsAO2 n D)
    (hi : i < n + r) : PEqualNP.TopForm.IsAO2 n (bypass n D r i) := by
  refine ⟨?_, bypass_readsBack hi hD.2.1, ?_⟩
  · intro g hg
    obtain ⟨g', hg', hop, _⟩ := bypass_mem g hg
    rw [hop]; exact hD.1 g' hg'
  · intro g hg
    obtain ⟨g', hg', _, hl⟩ := bypass_mem g hg
    rw [hl]; exact hD.2.2 g' hg'

end PEqualNP.Outside.L_meta_17681.Weights.Bypass

-- Slice compiler from the published L_meta_18145.
namespace PEqualNP.Outside.L_meta_17681.Weights.Slice

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open PEqualNP.ReadK

def scan {α : Type} (step : List α → Gate → α) (gs : List Gate) (w : List α) : List α :=
  gs.foldl (fun w g => w ++ [step w g]) w

lemma scan_cons {α : Type} (step : List α → Gate → α) (g : Gate) (gs : List Gate) (w : List α) :
    scan step (g :: gs) w = scan step gs (w ++ [step w g]) := rfl

lemma scan_append {α : Type} (step : List α → Gate → α) (gs hs : List Gate) (w : List α) :
    scan step (gs ++ hs) w = scan step hs (scan step gs w) := by
  simp [scan, List.foldl_append]

lemma scan_length {α : Type} (step : List α → Gate → α) (gs : List Gate) (w : List α) :
    (scan step gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [scan_cons, ih]
    simp
    omega

lemma scan_prefix {α : Type} (step : List α → Gate → α) (gs : List Gate) (w : List α)
    (d : α) (i : ℕ) (hi : i < w.length) :
    (scan step gs w).getD i d = w.getD i d := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [scan_cons, ih _ (by simp; omega)]
    exact List.getD_append _ _ _ _ hi

lemma scan_gate {α : Type} (step : List α → Gate → α) (gs : List Gate) (w : List α)
    (d : α) (j : ℕ) (hj : j < gs.length)
    (hstep : ∀ p p' : List α, (∀ i < w.length + j, p.getD i d = p'.getD i d) →
      step p gs[j] = step p' gs[j]) :
    (scan step gs w).getD (w.length + j) d = step (scan step gs w) gs[j] := by
  let pre := scan step (gs.take j) w
  have hp : pre.length = w.length + j := by
    simp [pre, scan_length, Nat.min_eq_left hj.le]
  have hs : scan step gs w = scan step (gs[j] :: gs.drop (j + 1)) pre := by
    have hsplit := List.take_append_drop j gs
    conv_lhs => rw [← hsplit, scan_append, List.drop_eq_getElem_cons hj]
  have hpre : ∀ i < w.length + j, (scan step gs w).getD i d = pre.getD i d := by
    intro i hi
    rw [hs]
    exact scan_prefix step (gs[j] :: gs.drop (j + 1)) pre d i (by omega)
  have hres : (scan step gs w).getD (w.length + j) d = step pre gs[j] := by
    rw [hs, scan_cons, scan_prefix step (gs.drop (j + 1)) (pre ++ [step pre gs[j]]) d (w.length + j) (by simp [hp])]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    have hsub : w.length + j - pre.length = 0 := by omega
    rw [hsub]
    simp only [List.getD_cons_zero]
  rw [hres]
  exact hstep pre (scan step gs w) (fun i hi => (hpre i hi).symm)

def boolStep (w : List Bool) (g : Gate) : Bool :=
  g.op.eval (g.inputs.map fun i => w.getD i false)

def linStep (w : List (Bool × Bool)) (g : Gate) : Bool × Bool :=
  let ins := g.inputs.map fun i => w.getD i (false, false)
  match g.op with
  | GateOp.or => (ins.any (·.1), ins.any (·.2))
  | GateOp.and => ins.foldl (fun (acc : Bool × Bool) p =>
        (acc.1 && p.1, (acc.1 && p.2) || (acc.2 && p.1))) (true, false)
  | _ => (false, false)

lemma wires_eq_scan (C : Circuit) (x : List Bool) :
    C.wires x = scan boolStep C.gates x := rfl

lemma linearParts_eq_scan (C : Circuit) (isLine : ℕ → Bool) (x : List Bool) :
    linearParts C isLine x =
      scan linStep C.gates ((x.zipIdx).map fun (b, i) => if isLine i then (false, b) else (b, false)) := rfl

lemma list_eq_two {l : List ℕ} (hl : l.length = 2) : l = [l.getD 0 0, l.getD 1 0] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp at hl ⊢

lemma gateAt_eq_getElem {C : Circuit} {j : ℕ} (hj : j < C.gates.length) :
    gateAt C j = C.gates[j] := by
  simp [gateAt, hj]

lemma ao2_gate_props {n : ℕ} {C : Circuit} (hAO2 : IsAO2 n C) {j : ℕ} (hj : j < C.gates.length) :
    ((gateAt C j).op = GateOp.and ∨ (gateAt C j).op = GateOp.or) ∧
    (gateAt C j).inputs = [opnd C j 0, opnd C j 1] ∧
    opnd C j 0 < n + j ∧ opnd C j 1 < n + j := by
  have hmem : C.gates[j] ∈ C.gates := List.getElem_mem hj
  have hop : (gateAt C j).op = GateOp.and ∨ (gateAt C j).op = GateOp.or := by
    rw [gateAt_eq_getElem hj]
    exact hAO2.1 C.gates[j] hmem
  have hlen : (gateAt C j).inputs.length = 2 := by
    rw [gateAt_eq_getElem hj]
    exact hAO2.2.2 C.gates[j] hmem
  have hin : (gateAt C j).inputs = [opnd C j 0, opnd C j 1] := by
    simpa [opnd] using list_eq_two hlen
  have hrb := hAO2.2.1 j hj
  have h0 : opnd C j 0 < n + j := hrb (opnd C j 0) (by rw [hin]; simp)
  have h1 : opnd C j 1 < n + j := hrb (opnd C j 1) (by rw [hin]; simp)
  exact ⟨hop, hin, h0, h1⟩

private abbrev W (n : ℕ) (gs : List Gate) (x : Fin n → Bool) : List Bool :=
  scan boolStep gs (List.ofFn x)

private theorem inputAt {n : ℕ} (gs : List Gate) (x : Fin n → Bool) (i : ℕ) (hi : i < n) :
    (W n gs x).getD i false = x ⟨i,hi⟩ := by
  rw [scan_prefix boolStep _ _ _ _ (by simpa using hi),List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_ofFn]

private theorem wireAtGate {n : ℕ} (C : Circuit) (h : IsAO2 n C) (j : ℕ)
    (hj : j < C.gates.length) (x : Fin n → Bool) :
    (W n C.gates x).getD (n+j) false = boolStep (W n C.gates x) C.gates[j] := by
  simpa only [List.length_ofFn] using
    (scan_gate boolStep C.gates (List.ofFn x) false j hj (fun r s he => by
      unfold boolStep
      congr 1
      apply List.map_congr_left
      intro i hi
      apply he
      have := h.2.1 j hj i (by rwa [gateAt_eq_getElem hj])
      simpa using this))

private def readOpt (w : List Bool) (ref : Option ℕ) : Bool :=
  (ref.map fun i => w.getD i false).getD false

private def validRef (lim : ℕ) (ref : Option ℕ) : Prop :=
  ∀ i, ref = some i → i < lim

private theorem optPrefix (w : List Bool) (v : Bool) (ref : Option ℕ) (ok : validRef w.length ref) :
    readOpt (w ++ [v]) ref = readOpt w ref := by
  cases ref with
  | none => rfl
  | some i => exact List.getD_append _ _ _ _ (ok i rfl)

private inductive Action where
  | reuse (ref : Option ℕ)
  | add (g : Gate)

private def Action.ref (lim : ℕ) : Action → Option ℕ
  | .reuse r => r
  | .add _ => some lim

private def Action.newGates : Action → List Gate
  | .reuse _ => []
  | .add g => [g]

private def Action.eval (w : List Bool) : Action → Bool
  | .reuse r => readOpt w r
  | .add g => boolStep w g

private def Action.Well (limit : ℕ) : Action → Prop
  | .reuse r => validRef limit r
  | .add g => (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2 ∧
      ∀ i ∈ g.inputs, i < limit

private theorem newGatesSmall (act : Action) : act.newGates.length ≤ 1 := by cases act <;> simp [Action.newGates]

private def pick (op : GateOp) (a b : Option ℕ) : Action :=
  match a, b with
  | some i, some j => .add ⟨op,[i,j]⟩
  | none, v | v, none => .reuse (if op.eval [false,true] then v else none)

private theorem pickSound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (a b : Option ℕ) (w : List Bool) : (pick op a b).eval w =
      op.eval [readOpt w a,readOpt w b] := by
  rcases hop with rfl | rfl <;> cases a <;> cases b <;>
    simp [pick,Action.eval,readOpt,GateOp.eval,boolStep]

private theorem pickWell (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (a b : Option ℕ) (lim : ℕ) (va : validRef lim a) (vb : validRef lim b) :
    (pick op a b).Well lim := by
  rcases hop with rfl | rfl <;> cases a <;> cases b <;>
    simp_all [pick,Action.Well,validRef,GateOp.eval]

private theorem actionApply {n : ℕ} (gs : List Gate) (legal : IsAO2 n (⟨gs,0⟩ : Circuit))
    (act : Action) (well : act.Well (n+gs.length)) :
    IsAO2 n (⟨gs++act.newGates,0⟩ : Circuit) := by
  cases act with
  | reuse r => simpa [Action.newGates] using legal
  | add g =>
    obtain ⟨hop,hlen,back⟩ := well
    refine ⟨?_,?_,?_⟩
    · intro g' hm
      rcases List.mem_append.mp hm with h | h
      · exact legal.1 _ h
      · obtain rfl := List.mem_singleton.mp h
        exact hop
    · intro j hj i hi
      change j < (gs ++ [g]).length at hj
      simp only [List.length_append,List.length_singleton] at hj
      by_cases hlt : j < gs.length
      · have he : gateAt ⟨gs++[g],0⟩ j = gateAt ⟨gs,0⟩ j := by
          rw [gateAt,gateAt,List.getD_append _ _ _ _ hlt]
        exact legal.2.1 j hlt i (he ▸ hi)
      · have heq : j = gs.length := by omega
        subst j
        have he : gateAt ⟨gs++[g],0⟩ gs.length = g := by
          rw [gateAt,List.getD_append_right _ _ _ _ (by simp),Nat.sub_self,List.getD_cons_zero]
        exact back i (he ▸ hi)
    · intro g' hm
      rcases List.mem_append.mp hm with h | h
      · exact legal.2.2 _ h
      · obtain rfl := List.mem_singleton.mp h
        exact hlen

private theorem oldSource (act : Action) (w : List Bool) (ref : Option ℕ)
    (vr : validRef w.length ref) :
    readOpt (scan boolStep act.newGates w) ref = readOpt w ref := by
  cases act with
  | reuse r => rfl
  | add g => exact optPrefix w _ ref vr

private theorem resultSource (act : Action) (w : List Bool) (ok : act.Well w.length) :
    readOpt (scan boolStep act.newGates w) (act.ref w.length) = act.eval w := by
  cases act with
  | reuse r => rfl
  | add g =>
    change (w ++ [boolStep w g]).getD w.length false = boolStep w g
    rw [List.getD_append_right _ _ _ _ (Nat.le_refl _),Nat.sub_self,List.getD_cons_zero]

private theorem refAvailable (act : Action) (lim : ℕ) (hw : act.Well lim) :
    validRef (lim+act.newGates.length) (act.ref lim) := by
  cases act with
  | reuse r => simpa [Action.ref,Action.newGates,Action.Well] using hw
  | add g => simp [Action.ref,Action.newGates,validRef]

private theorem validEnlarge (ref : Option ℕ) {a b : ℕ} (h : a ≤ b) (vr : validRef a ref) : validRef b ref :=
  fun i hi => Nat.lt_of_lt_of_le (vr i hi) h

private abbrev fixed {n : ℕ} (x : Fin n → Bool) (p : Fin n) := Function.update x p false

private structure Prefix (n : ℕ) (C : Circuit) (p : Fin n) (S : Finset ℕ) (j : ℕ) where
  gs : List Gate
  f : ℕ → Option ℕ
  legal : IsAO2 n (⟨gs,0⟩ : Circuit)
  cost : gs.length + (S.filter (· < j)).card ≤ j
  valids : ∀ i < n+j, validRef (n+gs.length) (f i)
  sound : ∀ i < n+j, ∀ x : Fin n → Bool,
    readOpt (W n gs x) (f i) = (W n C.gates (fixed x p)).getD i false

private theorem countFilterStep (S : Finset ℕ) (j : ℕ) :
    (S.filter (· < j+1)).card = (S.filter (· < j)).card + if j ∈ S then 1 else 0 := by
  by_cases hm : j ∈ S
  · have e : S.filter (· < j+1) = insert j (S.filter (· < j)) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_insert]
      constructor
      · rintro ⟨hi,hl⟩
        by_cases e : i = j
        · exact Or.inl e
        · exact Or.inr ⟨hi,by omega⟩
      · rintro (rfl | ⟨hi,hl⟩)
        · exact ⟨hm,by omega⟩
        · exact ⟨hi,by omega⟩
    rw [e,Finset.card_insert_of_notMem (by simp),ite_eq_left hm]
  · have e : S.filter (· < j+1) = S.filter (· < j) := by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hi,hl⟩
        exact ⟨hi,by have hn : i ≠ j := fun eq => hm (eq ▸ hi); omega⟩
      · rintro ⟨hi,hl⟩; exact ⟨hi,by omega⟩
    rw [e,ite_eq_right hm,Nat.add_zero]

private def Prefix.step {n : ℕ} {C : Circuit} {p : Fin n} {S : Finset ℕ} {j : ℕ}
    (P : Prefix n C p S j) (act : Action) (hw : act.Well (n+P.gs.length))
    (hshort : act.newGates.length + (if j ∈ S then 1 else 0) ≤ 1)
    (ok : ∀ x : Fin n → Bool, act.eval (W n P.gs x) =
      (W n C.gates (fixed x p)).getD (n+j) false) : Prefix n C p S (j+1) := by
  let new := P.gs ++ act.newGates
  let ff (i : ℕ) := if i = n+j then act.ref (n+P.gs.length) else P.f i
  refine ⟨new,ff,actionApply P.gs P.legal act hw,?_,?_,?_⟩
  · have hc := P.cost
    rw [countFilterStep]
    simp only [new,List.length_append]
    omega
  · intro i hi
    by_cases he : i = n+j
    · simpa [ff,new,he,Nat.add_assoc] using refAvailable act (n+P.gs.length) hw
    · change validRef _ (if i = n+j then _ else P.f i)
      rw [ite_eq_right he]
      exact validEnlarge _ (by simp [new]) (P.valids _ (by omega))
  · intro i hi x
    have len : (W n P.gs x).length = n+P.gs.length := by rw [scan_length,List.length_ofFn]
    rw [show W n new x = scan boolStep act.newGates (W n P.gs x) by exact scan_append boolStep _ _ _]
    by_cases he : i = n+j
    · subst i
      simp only [ff,ite_true]
      rw [← len,resultSource _ _ (by rw [len]; exact hw)]
      exact ok x
    · simp only [ff,he,ite_false]
      rw [oldSource _ _ _ (by rw [len]; exact P.valids _ (by omega))]
      exact P.sound _ (by omega) x

private theorem build {n : ℕ} {C : Circuit} (p : Fin n) (S : Finset ℕ)
    (hC : IsAO2 n C)
    (aliases : ∀ j ∈ S, ∃ i < n+j, ∀ x : Fin n → Bool,
      (W n C.gates (fixed x p)).getD (n+j) false = (W n C.gates (fixed x p)).getD i false)
    (j : ℕ) (bound : j ≤ C.gates.length) : Nonempty (Prefix n C p S j) := by
  induction j with
  | zero =>
    refine ⟨⟨[],fun i => if i = p.val then none else some i,by simp [IsAO2,PEqualNP.EdgeOwnership.AndOrOnly,ReadsBack],by simp,?_,?_⟩⟩
    · intro i hi
      by_cases he : i = p.val
      · simp [he,validRef]
      · simpa [he,validRef] using hi
    · intro i hi x
      have hi' : i < n := by simpa using hi
      rw [inputAt C.gates _ i hi']
      by_cases he : i = p.val
      · have hp : (⟨i,hi'⟩ : Fin n) = p := Fin.ext he
        simp [he,readOpt,fixed]
      · have hp : (⟨i,hi'⟩ : Fin n) ≠ p := fun h => he (congrArg Fin.val h)
        simp only [he,ite_false,readOpt,Option.map_some,Option.getD_some]
        rw [inputAt [] x i hi']
        simp [fixed,Function.update_of_ne hp]
  | succ j ih =>
    obtain ⟨P⟩ := ih (by omega)
    have hj : j < C.gates.length := by omega
    by_cases hm : j ∈ S
    · obtain ⟨i,hi,he⟩ := aliases j hm
      refine ⟨P.step (.reuse (P.f i)) (P.valids i hi) (by simp [Action.newGates,hm]) (fun x => ?_)⟩
      exact (P.sound i hi x).trans (he x).symm
    · obtain ⟨hop,hin,ha,hb⟩ := ao2_gate_props hC hj
      let g := gateAt C j
      let a := opnd C j 0
      let b := opnd C j 1
      let act := pick g.op (P.f a) (P.f b)
      refine ⟨P.step act (pickWell _ hop _ _ _ (P.valids a ha) (P.valids b hb)) ?_ (fun x => ?_)⟩
      · simpa [hm] using newGatesSmall act
      · rw [wireAtGate C hC j hj,← gateAt_eq_getElem hj]
        rw [pickSound g.op hop, P.sound a ha, P.sound b hb]
        change g.op.eval [_ , _] = boolStep _ g
        rw [boolStep,show g.inputs = [a,b] from hin]
        rfl



theorem compile : (∀ (x1 : ℕ) (x2 : PEqualNP.CircuitLowerBounds.Circuit) (x3 : Fin x1) (x4 : Finset ℕ),   PEqualNP.TopForm.IsAO2 x1 x2 →     (∀ x6 ∈ x4,         x6 < x2.size ∧           ∃ x8 < x1 + x6,             ∀ (x9 : Fin x1 → Bool),               have x10 : List Bool := x2.wires (List.ofFn (Function.update x9 x3 Bool.false));               x10.getD (x1 + x6) Bool.false = x10.getD x8 Bool.false) →       (∃ (x7 : Fin x1 → Bool) (x8 : Fin x1 → Bool), x2.eval (List.ofFn (Function.update x7 x3 Bool.false)) ≠ x2.eval (List.ofFn (Function.update x8 x3 Bool.false))) → ∃ (x8 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.TopForm.IsAO2 x1 x8 ∧ x8.size + x4.card ≤ x2.size ∧ ∀ (x9 : Fin x1 → Bool), x8.eval (List.ofFn x9) = x2.eval (List.ofFn (Function.update x9 x3 Bool.false))) := by
  open PEqualNP.CircuitLowerBounds PEqualNP.Outside.L_meta_17681.Weights.Slice in
  intro n C p S hC hAlias nconst
  obtain ⟨P⟩ := build p S hC (fun j hj => (hAlias j hj).2) C.gates.length (Nat.le_refl _)
  have within : C.output < n + C.gates.length := by
    by_contra! h
    obtain ⟨x,y,hn⟩ := nconst
    have zero (z : Fin n → Bool) : C.eval (List.ofFn (fixed z p)) = false := by
      change (W n C.gates (fixed z p)).getD C.output false = false
      apply List.getD_eq_default
      rwa [scan_length,List.length_ofFn]
    exact hn ((zero x).trans (zero y).symm)
  cases he : P.f C.output with
  | none =>
    obtain ⟨x,y,hn⟩ := nconst
    have zero (z : Fin n → Bool) : C.eval (List.ofFn (fixed z p)) = false := by
      have hz := P.sound C.output within z
      rw [he] at hz
      exact hz.symm
    exact False.elim (hn ((zero x).trans (zero y).symm))
  | some o =>
    have hsize := P.cost
    have hs : S.filter (· < C.gates.length) = S := Finset.filter_true_of_mem (fun _ hi => (hAlias _ hi).1)
    rw [hs] at hsize
    refine ⟨⟨P.gs,o⟩,P.legal,hsize,?_⟩
    intro x
    change (W n P.gs x).getD o false = (W n C.gates (fixed x p)).getD C.output false
    simpa only [he,readOpt,Option.map_some,Option.getD_some] using P.sound C.output within x

end PEqualNP.Outside.L_meta_17681.Weights.Slice

namespace PEqualNP.Outside.L_meta_17681.Weights.Reader

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.TopForm

variable {n : Nat} {C : Circuit}

private abbrev V (C : Circuit) (x : Fin n → Bool) (w : Nat) :=
  (C.wires (List.ofFn x)).getD w false

private theorem vin (x : Fin n → Bool) (p : Fin n) : V C x p.val = x p := by
  change Bypass.val C (List.ofFn x) p.val = x p
  rw [Bypass.val_input (List.length_ofFn) p.isLt, List.getD_eq_getElem _ _ (by simpa using p.isLt)]
  simp

private theorem vgate (hao : IsAO2 n C) (j : Nat) (hj : j < C.gates.length)
    (x : Fin n → Bool) :
    V C x (n+j) = (gateAt C j).op.eval
      [V C x (opnd C j 0), V C x (opnd C j 1)] := by
  obtain ⟨_, hin, ha, hb⟩ := Slice.ao2_gate_props hao hj
  change Bypass.val C _ _ = _
  rw [Bypass.val_gate (List.length_ofFn) hj, hin]
  simp only [List.map_cons, List.map_nil, if_pos ha, if_pos hb]
  rfl

private theorem inputs_pair (hao : IsAO2 n C) {j w : Nat} (hj : j < C.gates.length)
    (hw : w ∈ (gateAt C j).inputs) :
    ∃ t < n+j, (opnd C j 0 = w ∧ opnd C j 1 = t) ∨
      (opnd C j 0 = t ∧ opnd C j 1 = w) := by
  obtain ⟨_, hi, ha, hb⟩ := Slice.ao2_gate_props hao hj
  rw [hi] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with h | h
  · exact ⟨_,hb,Or.inl ⟨h.symm,rfl⟩⟩
  · exact ⟨_,ha,Or.inr ⟨rfl,h.symm⟩⟩

private theorem vseparate (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (least : IsLeastAO G C) {j w : Nat} (hj : j < C.gates.length) (hw : w < n+j) :
    ¬ ∀ (x : Fin n → Bool), V C x (n+j) = V C x w := by
  intro same
  let D := Bypass.bypass n C j w
  have eqv : circuitFun n D = circuitFun n C := by
    funext x
    exact Bypass.bypass_eval_eq List.length_ofFn
      (fun k hk => (Slice.ao2_gate_props least.1 hk).1) hj (Or.inl hw) (same x)
  have le := least.2.2 D (Bypass.isAO2_bypass least.1 hw) (eqv.trans least.2.1)
  change C.gates.length ≤ (Bypass.bypass n C j w).gates.length at le
  rw [Bypass.bypass_length] at le
  omega

private theorem live (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (least : IsLeastAO G C) (p : Fin n) {j : Nat} (hj : j < C.gates.length)
    (hout : C.output ≠ n+j) : ∃ k < C.gates.length, n+j ∈ (gateAt C k).inputs := by
  by_contra! h
  let D := Bypass.bypass n C j p.val
  have hp : p.val < n+j := by have := p.isLt; omega
  have eqv : circuitFun n D = circuitFun n C := by
    funext x
    exact Bypass.bypass_eval_unread List.length_ofFn
      (fun k hk => (Slice.ao2_gate_props least.1 hk).1) hj (Or.inl hp) hout h
  have le := least.2.2 D (Bypass.isAO2_bypass least.1 hp) (eqv.trans least.2.1)
  change C.gates.length ≤ (Bypass.bypass n C j p.val).gates.length at le
  rw [Bypass.bypass_length] at le
  omega

private def Zero (C : Circuit) (p : Fin n) (w : Nat) : Prop :=
  ∀ x : Fin n → Bool, x p = false → V C x w = false

private theorem inputZero (p : Fin n) : Zero C p p.val := by
  intro x hx
  simpa only [vin] using hx

private theorem zeroAnd (hao : IsAO2 n C) {p : Fin n} {j w : Nat}
    (hj : j < C.gates.length) (hand : (gateAt C j).op = .and)
    (hw : w ∈ (gateAt C j).inputs) (hz : Zero C p w) : Zero C p (n+j) := by
  obtain ⟨t,_,h | h⟩ := inputs_pair hao hj hw <;> intro x hx <;>
    rw [vgate hao j hj x, hand, h.1, h.2, hz x hx] <;> simp [GateOp.eval]

private theorem aliasOfZeroRead (hao : IsAO2 n C) {p : Fin n} {j w : Nat}
    (hj : j < C.gates.length) (hw : w ∈ (gateAt C j).inputs) (hz : Zero C p w) :
    ∃ i < n+j, ∀ (x : Fin n → Bool), x p = false → V C x (n+j) = V C x i := by
  rcases (Slice.ao2_gate_props hao hj).1 with hand | hor
  · exact ⟨p.val,by have := p.isLt; omega,fun x hx => (zeroAnd hao hj hand hw hz x hx).trans
      (by rw [vin,hx])⟩
  · obtain ⟨t,ht,h | h⟩ := inputs_pair hao hj hw <;> refine ⟨t,ht,?_⟩ <;> intro x hx <;>
      rw [vgate hao j hj x, hor, h.1, h.2, hz x hx] <;> simp [GateOp.eval]

private theorem noJointReader (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (least : IsLeastAO G C) (p : Fin n) {k j : Nat} (hk : k < C.gates.length)
    (pk : p.val ∈ (gateAt C k).inputs) (jk : n+j ∈ (gateAt C k).inputs)
    (hz : Zero C p (n+j)) : False := by
  obtain ⟨t,_,h | h⟩ := inputs_pair least.1 hk pk
  all_goals
    have ne : n+j ≠ p.val := by have := p.isLt; omega
    have hin := (Slice.ao2_gate_props least.1 hk).2.1
    rw [hin,h.1,h.2] at jk
    have ht : n+j = t := by simpa [ne] using jk
    subst t
    rcases (Slice.ao2_gate_props least.1 hk).1 with ha | ho
    · apply vseparate G least hk (w := n+j) (least.1.2.1 k hk _ (by rw [hin,h.1,h.2]; simp))
      intro x
      rw [vgate least.1 k hk x,ha,h.1,h.2,vin]
      cases hx : x p with
      | false => rw [hz x hx] <;> rfl
      | true => simp [GateOp.eval]
    · apply vseparate G least hk (w := p.val) (by have := p.isLt; omega)
      intro x
      rw [vgate least.1 k hk x,ho,h.1,h.2,vin]
      cases hx : x p with
      | false => rw [hz x hx] <;> rfl
      | true => simp [GateOp.eval]

noncomputable def direct (C : Circuit) (p : Fin n) : Finset Nat :=
  (Finset.range C.gates.length).filter fun j => p.val ∈ (gateAt C j).inputs

theorem count_direct_plus_one (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (least : IsLeastAO G C) (p : Fin n)
    (hpos : ∃ x : Fin n → Bool, x p = false ∧ circuitFun n C x = true)
    (hnc : ∃ x y : Fin n → Bool, C.eval (List.ofFn (Function.update x p false)) ≠
      C.eval (List.ofFn (Function.update y p false)))
    (reader : ∃ j < C.gates.length, (gateAt C j).op = .and ∧ p.val ∈ (gateAt C j).inputs) :
    ∃ D : Circuit, IsAO2 n D ∧ D.size + (direct C p).card + 1 ≤ C.size ∧
      ∀ x, circuitFun n D x = circuitFun n C (Function.update x p false) := by
  classical
  obtain ⟨j,hj,hand,hp⟩ := reader
  have hz := zeroAnd least.1 hj hand hp (inputZero p)
  obtain ⟨x,hx,hon⟩ := hpos
  have hout : C.output ≠ n+j := by
    intro eqv
    change V C x C.output = true at hon
    rw [eqv,hz x hx] at hon
    contradiction
  obtain ⟨k,hk,jk⟩ := live G least p hj hout
  have kn : k ∉ direct C p := by
    intro mem
    exact noJointReader G least p hk (Finset.mem_filter.mp mem).2 jk hz
  have aliases (g : Nat) (hg : g ∈ insert k (direct C p)) :
      g < C.size ∧ ∃ i < n+g, ∀ x : Fin n → Bool,
        V C (Function.update x p false) (n+g) = V C (Function.update x p false) i := by
    have pack (hgt : g < C.gates.length) (w : Nat) (hw : w ∈ (gateAt C g).inputs)
        (zero : Zero C p w) : g < C.size ∧ ∃ i < n+g, ∀ x : Fin n → Bool,
          V C (Function.update x p false) (n+g) = V C (Function.update x p false) i := by
      obtain ⟨i,hi,he⟩ := aliasOfZeroRead least.1 hgt hw zero
      exact ⟨hgt,i,hi,fun x => he _ (by simp)⟩
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact pack hk _ jk hz
    · obtain ⟨hg,hread⟩ := Finset.mem_filter.mp hg
      exact pack (Finset.mem_range.mp hg) p.val hread (inputZero p)
  obtain ⟨D,hao,hle,hfun⟩ := Slice.compile n C p (insert k (direct C p)) least.1 aliases hnc
  rw [Finset.card_insert_of_notMem kn] at hle
  exact ⟨D,hao,by omega,hfun⟩

end PEqualNP.Outside.L_meta_17681.Weights.Reader
namespace PEqualNP.Outside.L_meta_17681.Weights.Reader

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.TopForm

variable {n : Nat} {C : Circuit}

noncomputable def directWithOp (C : Circuit) (p : Fin n) (op : GateOp) : Finset Nat := by
  classical
  exact (direct C p).filter fun j => (gateAt C j).op = op

private theorem zerosAtBoth (hao : IsAO2 n C) {p : Fin n} {j : Nat} (hj : j < C.gates.length)
    (h0 : Zero C p (opnd C j 0)) (h1 : Zero C p (opnd C j 1)) : Zero C p (n+j) := by
  intro x hx
  rw [vgate hao j hj x, h0 x hx, h1 x hx]
  rcases (Slice.ao2_gate_props hao hj).1 with h | h <;> rw [h] <;> decide

private theorem orNotZero (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (least : IsLeastAO G C) (p : Fin n) {j : Nat} (hj : j < C.gates.length)
    (hor : (gateAt C j).op = .or) (hp : p.val ∈ (gateAt C j).inputs) :
    ¬ Zero C p (n+j) := by
  intro zero
  apply vseparate G least hj (w := p.val) (by have := p.isLt; omega)
  intro x
  cases hx : x p with
  | false => rw [zero x hx,vin,hx]
  | true =>
    obtain ⟨t,_,h | h⟩ := inputs_pair least.1 hj hp <;>
      rw [vgate least.1 j hj x,hor,h.1,h.2,vin,hx] <;> simp [GateOp.eval]

theorem weighted_reader_bound (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (least : IsLeastAO G C) (p : Fin n)
    (hpos : ∃ x : Fin n → Bool, x p = false ∧ circuitFun n C x = true)
    (hnc : ∃ x y : Fin n → Bool, C.eval (List.ofFn (Function.update x p false)) ≠
      C.eval (List.ofFn (Function.update y p false))) :
    ∃ D : Circuit, IsAO2 n D ∧
      D.size + 2 * (directWithOp C p .and).card + (directWithOp C p .or).card ≤ C.size ∧
      ∀ x, circuitFun n D x = circuitFun n C (Function.update x p false) := by
  classical
  let R := Finset.range C.gates.length
  let A := directWithOp C p .and
  let B := directWithOp C p .or
  let K := R.filter fun j => Zero C p (n+j)
  let W := K.image (fun j => n+j)
  let slots (j : Nat) := (gateAt C j).inputs.toFinset ∩ W
  let M := (R \ K).filter fun j => (slots j).Nonempty
  have inK (j : Nat) : j ∈ K ↔ j < C.gates.length ∧ Zero C p (n+j) := by simp [K,R]
  have inA (j : Nat) : j ∈ A ↔ (j < C.gates.length ∧ p.val ∈ (gateAt C j).inputs)
      ∧ (gateAt C j).op = .and := by simp [A,directWithOp,direct]
  have inB (j : Nat) : j ∈ B ↔ (j < C.gates.length ∧ p.val ∈ (gateAt C j).inputs)
      ∧ (gateAt C j).op = .or := by simp [B,directWithOp,direct]
  have inM (j : Nat) : j ∈ M ↔ (j < C.gates.length ∧ j ∉ K) ∧ (slots j).Nonempty := by
    simp [M,R]
  have slot (j w : Nat) : w ∈ slots j ↔ w ∈ (gateAt C j).inputs ∧ w ∈ W := by simp [slots]
  have wzero (w : Nat) (hw : w ∈ W) : Zero C p w := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
    exact ((inK j).mp hj).2
  have ak : A ⊆ K := by
    intro j hj
    obtain ⟨⟨hr,hp⟩,ha⟩ := (inA j).mp hj
    exact (inK j).mpr ⟨hr,zeroAnd least.1 hr ha hp (inputZero p)⟩
  have nopair (j : Nat) (hj : j < C.gates.length) (hp : p.val ∈ (gateAt C j).inputs) :
      ¬ (slots j).Nonempty := by
    rintro ⟨w,hw⟩
    obtain ⟨hread,hmem⟩ := (slot j w).mp hw
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hmem
    exact noJointReader G least p hj hp hread ((inK g).mp hg).2
  have oneslot (j : Nat) (hj : j ∈ M) : (slots j).card ≤ 1 := by
    obtain ⟨⟨hr,hn⟩,_⟩ := (inM j).mp hj
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra hne
    obtain ⟨ar,aw⟩ := (slot j a).mp ha
    obtain ⟨br,bw⟩ := (slot j b).mp hb
    have hi := (Slice.ao2_gate_props least.1 hr).2.1
    simp only [hi,List.mem_cons,List.not_mem_nil,or_false] at ar br
    apply hn
    apply (inK j).mpr
    refine ⟨hr,?_⟩
    rcases ar with ar | ar <;> rcases br with br | br
    · exact (hne (ar.trans br.symm)).elim
    · exact zerosAtBoth least.1 hr (ar ▸ wzero a aw) (br ▸ wzero b bw)
    · exact zerosAtBoth least.1 hr (br ▸ wzero b bw) (ar ▸ wzero a aw)
    · exact (hne (ar.trans br.symm)).elim
  have twoslot (j : Nat) (hj : j ∈ K \ A) : (slots j).card ≤ 2 := by
    have hr := ((inK j).mp (Finset.mem_sdiff.mp hj).1).1
    have hlen := least.1.2.2 _ (Bypass.gateAt_mem hr)
    calc
      _ ≤ (gateAt C j).inputs.toFinset.card := Finset.card_le_card Finset.inter_subset_left
      _ ≤ (gateAt C j).inputs.length := List.toFinset_card_le _
      _ = 2 := hlen
  have used : W ⊆ ((K \ A) ∪ M).biUnion slots := by
    intro w hw
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hr,hz⟩ := (inK g).mp hg
    obtain ⟨x,hx,hon⟩ := hpos
    have hout : C.output ≠ n+g := by
      intro eqv
      change V C x C.output = true at hon
      rw [eqv,hz x hx] at hon
      contradiction
    obtain ⟨j,hj,hread⟩ := live G least p hr hout
    have hs := (slot j (n+g)).mpr ⟨hread,Finset.mem_image_of_mem _ hg⟩
    refine Finset.mem_biUnion.mpr ⟨j,?_,hs⟩
    by_cases jk : j ∈ K
    · apply Finset.mem_union_left
      apply Finset.mem_sdiff.mpr
      refine ⟨jk,?_⟩
      intro ja
      exact nopair j hj (((inA j).mp ja).1.2) ⟨_,hs⟩
    · exact Finset.mem_union_right _ ((inM j).mpr ⟨⟨hj,jk⟩,_,hs⟩)
  have km : Disjoint K M := Finset.disjoint_left.mpr fun j hj hm => ((inM j).mp hm).1.2 hj
  have diffm : Disjoint (K \ A) M :=
    Finset.disjoint_left.mpr fun j hj hm => ((inM j).mp hm).1.2 (Finset.mem_sdiff.mp hj).1
  have limited : W.card ≤ 2*(K \ A).card + M.card := by
    calc
      W.card ≤ _ := Finset.card_le_card used
      _ ≤ ∑ j ∈ ((K \ A) ∪ M), (slots j).card := Finset.card_biUnion_le
      _ = (∑ j ∈ K \ A, (slots j).card) + ∑ j ∈ M, (slots j).card := Finset.sum_union diffm
      _ ≤ (∑ _j ∈ K \ A, 2) + ∑ _j ∈ M, 1 :=
        Nat.add_le_add (Finset.sum_le_sum twoslot) (Finset.sum_le_sum oneslot)
      _ = _ := by simp [Nat.mul_comm]
  have wc : W.card = K.card := Finset.card_image_of_injective _ (by
    intro i j eqv
    change n+i=n+j at eqv
    omega)
  have ka := Finset.card_sdiff_add_card_eq_card ak
  have kb : Disjoint (K ∪ M) B := by
    apply Finset.disjoint_left.mpr
    intro j hj jb
    obtain ⟨⟨hr,hp⟩,ho⟩ := (inB j).mp jb
    rcases Finset.mem_union.mp hj with jk | jm
    · exact orNotZero G least p hr ho hp ((inK j).mp jk).2
    · exact nopair j hr hp ((inM j).mp jm).2
  let S := (K ∪ M) ∪ B
  have sizeS : S.card = K.card + M.card + B.card := by
    dsimp only [S]
    rw [Finset.card_union_of_disjoint kb,Finset.card_union_of_disjoint km]
  have aliases (j : Nat) (hj : j ∈ S) : j < C.size ∧ ∃ i < n+j, ∀ x : Fin n → Bool,
        V C (Function.update x p false) (n+j) = V C (Function.update x p false) i := by
    have pack (hr : j < C.gates.length) (w : Nat) (hw : w ∈ (gateAt C j).inputs)
        (hz : Zero C p w) : j < C.size ∧ ∃ i < n+j, ∀ x : Fin n → Bool,
          V C (Function.update x p false) (n+j) = V C (Function.update x p false) i := by
      obtain ⟨i,hi,he⟩ := aliasOfZeroRead least.1 hr hw hz
      exact ⟨hr,i,hi,fun x => he _ (by simp)⟩
    rcases Finset.mem_union.mp hj with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨hr,hz⟩ := (inK j).mp h
        refine ⟨hr,p.val,by have := p.isLt; omega,?_⟩
        intro x
        rw [hz _ (by simp),vin]
        simp
      · obtain ⟨⟨hr,_⟩,w,hw⟩ := (inM j).mp h
        obtain ⟨hread,hmem⟩ := (slot j w).mp hw
        exact pack hr w hread (wzero _ hmem)
    · obtain ⟨⟨hr,hp⟩,_⟩ := (inB j).mp h
      exact pack hr p.val hp (inputZero p)
  obtain ⟨D,hao,hle,hfun⟩ := Slice.compile n C p S least.1 aliases hnc
  change ∃ D : Circuit, IsAO2 n D ∧ D.size + 2*A.card+B.card ≤ C.size ∧ _
  exact ⟨D,hao,by omega,hfun⟩

end PEqualNP.Outside.L_meta_17681.Weights.Reader
namespace PEqualNP.Outside.L_meta_17681.Weights.PositiveSlice

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open PEqualNP.ReadK

def scan {α : Type} (step : List α → Gate → α) (gs : List Gate) (w : List α) : List α :=
  gs.foldl (fun w g => w ++ [step w g]) w

lemma scan_cons {α : Type} (step : List α → Gate → α) (g : Gate) (gs : List Gate) (w : List α) :
    scan step (g :: gs) w = scan step gs (w ++ [step w g]) := rfl

lemma scan_append {α : Type} (step : List α → Gate → α) (gs hs : List Gate) (w : List α) :
    scan step (gs ++ hs) w = scan step hs (scan step gs w) := by
  simp [scan, List.foldl_append]

lemma scan_length {α : Type} (step : List α → Gate → α) (gs : List Gate) (w : List α) :
    (scan step gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [scan_cons, ih]
    simp
    omega

lemma scan_prefix {α : Type} (step : List α → Gate → α) (gs : List Gate) (w : List α)
    (d : α) (i : ℕ) (hi : i < w.length) :
    (scan step gs w).getD i d = w.getD i d := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [scan_cons, ih _ (by simp; omega)]
    exact List.getD_append _ _ _ _ hi

lemma scan_gate {α : Type} (step : List α → Gate → α) (gs : List Gate) (w : List α)
    (d : α) (j : ℕ) (hj : j < gs.length)
    (hstep : ∀ p p' : List α, (∀ i < w.length + j, p.getD i d = p'.getD i d) →
      step p gs[j] = step p' gs[j]) :
    (scan step gs w).getD (w.length + j) d = step (scan step gs w) gs[j] := by
  let pre := scan step (gs.take j) w
  have hp : pre.length = w.length + j := by
    simp [pre, scan_length, Nat.min_eq_left hj.le]
  have hs : scan step gs w = scan step (gs[j] :: gs.drop (j + 1)) pre := by
    have hsplit := List.take_append_drop j gs
    conv_lhs => rw [← hsplit, scan_append, List.drop_eq_getElem_cons hj]
  have hpre : ∀ i < w.length + j, (scan step gs w).getD i d = pre.getD i d := by
    intro i hi
    rw [hs]
    exact scan_prefix step (gs[j] :: gs.drop (j + 1)) pre d i (by omega)
  have hres : (scan step gs w).getD (w.length + j) d = step pre gs[j] := by
    rw [hs, scan_cons, scan_prefix step (gs.drop (j + 1)) (pre ++ [step pre gs[j]]) d (w.length + j) (by simp [hp])]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    have hsub : w.length + j - pre.length = 0 := by omega
    rw [hsub]
    simp only [List.getD_cons_zero]
  rw [hres]
  exact hstep pre (scan step gs w) (fun i hi => (hpre i hi).symm)

def boolStep (w : List Bool) (g : Gate) : Bool :=
  g.op.eval (g.inputs.map fun i => w.getD i false)

def linStep (w : List (Bool × Bool)) (g : Gate) : Bool × Bool :=
  let ins := g.inputs.map fun i => w.getD i (false, false)
  match g.op with
  | GateOp.or => (ins.any (·.1), ins.any (·.2))
  | GateOp.and => ins.foldl (fun (acc : Bool × Bool) p =>
        (acc.1 && p.1, (acc.1 && p.2) || (acc.2 && p.1))) (true, false)
  | _ => (false, false)

lemma wires_eq_scan (C : Circuit) (x : List Bool) :
    C.wires x = scan boolStep C.gates x := rfl

lemma linearParts_eq_scan (C : Circuit) (isLine : ℕ → Bool) (x : List Bool) :
    linearParts C isLine x =
      scan linStep C.gates ((x.zipIdx).map fun (b, i) => if isLine i then (false, b) else (b, false)) := rfl

lemma list_eq_two {l : List ℕ} (hl : l.length = 2) : l = [l.getD 0 0, l.getD 1 0] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp at hl ⊢

lemma gateAt_eq_getElem {C : Circuit} {j : ℕ} (hj : j < C.gates.length) :
    gateAt C j = C.gates[j] := by
  simp [gateAt, hj]

lemma ao2_gate_props {n : ℕ} {C : Circuit} (hAO2 : IsAO2 n C) {j : ℕ} (hj : j < C.gates.length) :
    ((gateAt C j).op = GateOp.and ∨ (gateAt C j).op = GateOp.or) ∧
    (gateAt C j).inputs = [opnd C j 0, opnd C j 1] ∧
    opnd C j 0 < n + j ∧ opnd C j 1 < n + j := by
  have hmem : C.gates[j] ∈ C.gates := List.getElem_mem hj
  have hop : (gateAt C j).op = GateOp.and ∨ (gateAt C j).op = GateOp.or := by
    rw [gateAt_eq_getElem hj]
    exact hAO2.1 C.gates[j] hmem
  have hlen : (gateAt C j).inputs.length = 2 := by
    rw [gateAt_eq_getElem hj]
    exact hAO2.2.2 C.gates[j] hmem
  have hin : (gateAt C j).inputs = [opnd C j 0, opnd C j 1] := by
    simpa [opnd] using list_eq_two hlen
  have hrb := hAO2.2.1 j hj
  have h0 : opnd C j 0 < n + j := hrb (opnd C j 0) (by rw [hin]; simp)
  have h1 : opnd C j 1 < n + j := hrb (opnd C j 1) (by rw [hin]; simp)
  exact ⟨hop, hin, h0, h1⟩

private abbrev W (n : ℕ) (gs : List Gate) (x : Fin n → Bool) : List Bool :=
  scan boolStep gs (List.ofFn x)

private theorem inputAt {n : ℕ} (gs : List Gate) (x : Fin n → Bool) (i : ℕ) (hi : i < n) :
    (W n gs x).getD i false = x ⟨i,hi⟩ := by
  rw [scan_prefix boolStep _ _ _ _ (by simpa using hi),List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_ofFn]

private theorem wireAtGate {n : ℕ} (C : Circuit) (h : IsAO2 n C) (j : ℕ)
    (hj : j < C.gates.length) (x : Fin n → Bool) :
    (W n C.gates x).getD (n+j) false = boolStep (W n C.gates x) C.gates[j] := by
  simpa only [List.length_ofFn] using
    (scan_gate boolStep C.gates (List.ofFn x) false j hj (fun r s he => by
      unfold boolStep
      congr 1
      apply List.map_congr_left
      intro i hi
      apply he
      have := h.2.1 j hj i (by rwa [gateAt_eq_getElem hj])
      simpa using this))

private def readOpt (w : List Bool) (ref : Option ℕ) : Bool :=
  (ref.map fun i => w.getD i false).getD true

private def validRef (lim : ℕ) (ref : Option ℕ) : Prop :=
  ∀ i, ref = some i → i < lim

private theorem optPrefix (w : List Bool) (v : Bool) (ref : Option ℕ) (ok : validRef w.length ref) :
    readOpt (w ++ [v]) ref = readOpt w ref := by
  cases ref with
  | none => rfl
  | some i => exact List.getD_append _ _ _ _ (ok i rfl)

private inductive Action where
  | reuse (ref : Option ℕ)
  | add (g : Gate)

private def Action.ref (lim : ℕ) : Action → Option ℕ
  | .reuse r => r
  | .add _ => some lim

private def Action.newGates : Action → List Gate
  | .reuse _ => []
  | .add g => [g]

private def Action.eval (w : List Bool) : Action → Bool
  | .reuse r => readOpt w r
  | .add g => boolStep w g

private def Action.Well (limit : ℕ) : Action → Prop
  | .reuse r => validRef limit r
  | .add g => (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2 ∧
      ∀ i ∈ g.inputs, i < limit

private theorem newGatesSmall (act : Action) : act.newGates.length ≤ 1 := by cases act <;> simp [Action.newGates]

private def pick (op : GateOp) (a b : Option ℕ) : Action :=
  match a, b with
  | some i, some j => .add ⟨op,[i,j]⟩
  | none, v | v, none => .reuse (if op.eval [false,true] then none else v)

private theorem pickSound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (a b : Option ℕ) (w : List Bool) : (pick op a b).eval w =
      op.eval [readOpt w a,readOpt w b] := by
  rcases hop with rfl | rfl <;> cases a <;> cases b <;>
    simp [pick,Action.eval,readOpt,GateOp.eval,boolStep]

private theorem pickWell (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (a b : Option ℕ) (lim : ℕ) (va : validRef lim a) (vb : validRef lim b) :
    (pick op a b).Well lim := by
  rcases hop with rfl | rfl <;> cases a <;> cases b <;>
    simp_all [pick,Action.Well,validRef,GateOp.eval]

private theorem actionApply {n : ℕ} (gs : List Gate) (legal : IsAO2 n (⟨gs,0⟩ : Circuit))
    (act : Action) (well : act.Well (n+gs.length)) :
    IsAO2 n (⟨gs++act.newGates,0⟩ : Circuit) := by
  cases act with
  | reuse r => simpa [Action.newGates] using legal
  | add g =>
    obtain ⟨hop,hlen,back⟩ := well
    refine ⟨?_,?_,?_⟩
    · intro g' hm
      rcases List.mem_append.mp hm with h | h
      · exact legal.1 _ h
      · obtain rfl := List.mem_singleton.mp h
        exact hop
    · intro j hj i hi
      change j < (gs ++ [g]).length at hj
      simp only [List.length_append,List.length_singleton] at hj
      by_cases hlt : j < gs.length
      · have he : gateAt ⟨gs++[g],0⟩ j = gateAt ⟨gs,0⟩ j := by
          rw [gateAt,gateAt,List.getD_append _ _ _ _ hlt]
        exact legal.2.1 j hlt i (he ▸ hi)
      · have heq : j = gs.length := by omega
        subst j
        have he : gateAt ⟨gs++[g],0⟩ gs.length = g := by
          rw [gateAt,List.getD_append_right _ _ _ _ (by simp),Nat.sub_self,List.getD_cons_zero]
        exact back i (he ▸ hi)
    · intro g' hm
      rcases List.mem_append.mp hm with h | h
      · exact legal.2.2 _ h
      · obtain rfl := List.mem_singleton.mp h
        exact hlen

private theorem oldSource (act : Action) (w : List Bool) (ref : Option ℕ)
    (vr : validRef w.length ref) :
    readOpt (scan boolStep act.newGates w) ref = readOpt w ref := by
  cases act with
  | reuse r => rfl
  | add g => exact optPrefix w _ ref vr

private theorem resultSource (act : Action) (w : List Bool) (ok : act.Well w.length) :
    readOpt (scan boolStep act.newGates w) (act.ref w.length) = act.eval w := by
  cases act with
  | reuse r => rfl
  | add g =>
    change (w ++ [boolStep w g]).getD w.length false = boolStep w g
    rw [List.getD_append_right _ _ _ _ (Nat.le_refl _),Nat.sub_self,List.getD_cons_zero]

private theorem refAvailable (act : Action) (lim : ℕ) (hw : act.Well lim) :
    validRef (lim+act.newGates.length) (act.ref lim) := by
  cases act with
  | reuse r => simpa [Action.ref,Action.newGates,Action.Well] using hw
  | add g => simp [Action.ref,Action.newGates,validRef]

private theorem validEnlarge (ref : Option ℕ) {a b : ℕ} (h : a ≤ b) (vr : validRef a ref) : validRef b ref :=
  fun i hi => Nat.lt_of_lt_of_le (vr i hi) h

private abbrev fixed {n : ℕ} (x : Fin n → Bool) (p : Fin n) := Function.update x p true

private structure Prefix (n : ℕ) (C : Circuit) (p : Fin n) (S : Finset ℕ) (j : ℕ) where
  gs : List Gate
  f : ℕ → Option ℕ
  legal : IsAO2 n (⟨gs,0⟩ : Circuit)
  cost : gs.length + (S.filter (· < j)).card ≤ j
  valids : ∀ i < n+j, validRef (n+gs.length) (f i)
  sound : ∀ i < n+j, ∀ x : Fin n → Bool,
    readOpt (W n gs x) (f i) = (W n C.gates (fixed x p)).getD i false

private theorem countFilterStep (S : Finset ℕ) (j : ℕ) :
    (S.filter (· < j+1)).card = (S.filter (· < j)).card + if j ∈ S then 1 else 0 := by
  by_cases hm : j ∈ S
  · have e : S.filter (· < j+1) = insert j (S.filter (· < j)) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_insert]
      constructor
      · rintro ⟨hi,hl⟩
        by_cases e : i = j
        · exact Or.inl e
        · exact Or.inr ⟨hi,by omega⟩
      · rintro (rfl | ⟨hi,hl⟩)
        · exact ⟨hm,by omega⟩
        · exact ⟨hi,by omega⟩
    rw [e,Finset.card_insert_of_notMem (by simp),ite_eq_left hm]
  · have e : S.filter (· < j+1) = S.filter (· < j) := by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hi,hl⟩
        exact ⟨hi,by have hn : i ≠ j := fun eq => hm (eq ▸ hi); omega⟩
      · rintro ⟨hi,hl⟩; exact ⟨hi,by omega⟩
    rw [e,ite_eq_right hm,Nat.add_zero]

private def Prefix.step {n : ℕ} {C : Circuit} {p : Fin n} {S : Finset ℕ} {j : ℕ}
    (P : Prefix n C p S j) (act : Action) (hw : act.Well (n+P.gs.length))
    (hshort : act.newGates.length + (if j ∈ S then 1 else 0) ≤ 1)
    (ok : ∀ x : Fin n → Bool, act.eval (W n P.gs x) =
      (W n C.gates (fixed x p)).getD (n+j) false) : Prefix n C p S (j+1) := by
  let new := P.gs ++ act.newGates
  let ff (i : ℕ) := if i = n+j then act.ref (n+P.gs.length) else P.f i
  refine ⟨new,ff,actionApply P.gs P.legal act hw,?_,?_,?_⟩
  · have hc := P.cost
    rw [countFilterStep]
    simp only [new,List.length_append]
    omega
  · intro i hi
    by_cases he : i = n+j
    · simpa [ff,new,he,Nat.add_assoc] using refAvailable act (n+P.gs.length) hw
    · change validRef _ (if i = n+j then _ else P.f i)
      rw [ite_eq_right he]
      exact validEnlarge _ (by simp [new]) (P.valids _ (by omega))
  · intro i hi x
    have len : (W n P.gs x).length = n+P.gs.length := by rw [scan_length,List.length_ofFn]
    rw [show W n new x = scan boolStep act.newGates (W n P.gs x) by exact scan_append boolStep _ _ _]
    by_cases he : i = n+j
    · subst i
      simp only [ff,ite_true]
      rw [← len,resultSource _ _ (by rw [len]; exact hw)]
      exact ok x
    · simp only [ff,he,ite_false]
      rw [oldSource _ _ _ (by rw [len]; exact P.valids _ (by omega))]
      exact P.sound _ (by omega) x

private theorem build {n : ℕ} {C : Circuit} (p : Fin n) (S : Finset ℕ)
    (hC : IsAO2 n C)
    (aliases : ∀ j ∈ S, ∃ i < n+j, ∀ x : Fin n → Bool,
      (W n C.gates (fixed x p)).getD (n+j) false = (W n C.gates (fixed x p)).getD i false)
    (j : ℕ) (bound : j ≤ C.gates.length) : Nonempty (Prefix n C p S j) := by
  induction j with
  | zero =>
    refine ⟨⟨[],fun i => if i = p.val then none else some i,by simp [IsAO2,PEqualNP.EdgeOwnership.AndOrOnly,ReadsBack],by simp,?_,?_⟩⟩
    · intro i hi
      by_cases he : i = p.val
      · simp [he,validRef]
      · simpa [he,validRef] using hi
    · intro i hi x
      have hi' : i < n := by simpa using hi
      rw [inputAt C.gates _ i hi']
      by_cases he : i = p.val
      · have hp : (⟨i,hi'⟩ : Fin n) = p := Fin.ext he
        simp [he,readOpt,fixed]
      · have hp : (⟨i,hi'⟩ : Fin n) ≠ p := fun h => he (congrArg Fin.val h)
        simp only [he,ite_false,readOpt,Option.map_some,Option.getD_some]
        rw [inputAt [] x i hi']
        simp [fixed,Function.update_of_ne hp]
  | succ j ih =>
    obtain ⟨P⟩ := ih (by omega)
    have hj : j < C.gates.length := by omega
    by_cases hm : j ∈ S
    · obtain ⟨i,hi,he⟩ := aliases j hm
      refine ⟨P.step (.reuse (P.f i)) (P.valids i hi) (by simp [Action.newGates,hm]) (fun x => ?_)⟩
      exact (P.sound i hi x).trans (he x).symm
    · obtain ⟨hop,hin,ha,hb⟩ := ao2_gate_props hC hj
      let g := gateAt C j
      let a := opnd C j 0
      let b := opnd C j 1
      let act := pick g.op (P.f a) (P.f b)
      refine ⟨P.step act (pickWell _ hop _ _ _ (P.valids a ha) (P.valids b hb)) ?_ (fun x => ?_)⟩
      · simpa [hm] using newGatesSmall act
      · rw [wireAtGate C hC j hj,← gateAt_eq_getElem hj]
        rw [pickSound g.op hop, P.sound a ha, P.sound b hb]
        change g.op.eval [_ , _] = boolStep _ g
        rw [boolStep,show g.inputs = [a,b] from hin]
        rfl



theorem compile : (∀ (x1 : ℕ) (x2 : PEqualNP.CircuitLowerBounds.Circuit) (x3 : Fin x1) (x4 : Finset ℕ),   PEqualNP.TopForm.IsAO2 x1 x2 →     (∀ x6 ∈ x4,         x6 < x2.size ∧           ∃ x8 < x1 + x6,             ∀ (x9 : Fin x1 → Bool),               have x10 : List Bool := x2.wires (List.ofFn (Function.update x9 x3 Bool.true));               x10.getD (x1 + x6) Bool.false = x10.getD x8 Bool.false) →       (∃ (x7 : Fin x1 → Bool) (x8 : Fin x1 → Bool), x2.eval (List.ofFn (Function.update x7 x3 Bool.true)) ≠ x2.eval (List.ofFn (Function.update x8 x3 Bool.true))) → ∃ (x8 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.TopForm.IsAO2 x1 x8 ∧ x8.size + x4.card ≤ x2.size ∧ ∀ (x9 : Fin x1 → Bool), x8.eval (List.ofFn x9) = x2.eval (List.ofFn (Function.update x9 x3 Bool.true))) := by
  open PEqualNP.CircuitLowerBounds PEqualNP.Outside.L_meta_17681.Weights.PositiveSlice in
  intro n C p S hC hAlias nconst
  obtain ⟨P⟩ := build p S hC (fun j hj => (hAlias j hj).2) C.gates.length (Nat.le_refl _)
  have within : C.output < n + C.gates.length := by
    by_contra! h
    obtain ⟨x,y,hn⟩ := nconst
    have zero (z : Fin n → Bool) : C.eval (List.ofFn (fixed z p)) = false := by
      change (W n C.gates (fixed z p)).getD C.output false = false
      apply List.getD_eq_default
      rwa [scan_length,List.length_ofFn]
    exact hn ((zero x).trans (zero y).symm)
  cases he : P.f C.output with
  | none =>
    obtain ⟨x,y,hn⟩ := nconst
    have zero (z : Fin n → Bool) : C.eval (List.ofFn (fixed z p)) = true := by
      have hz := P.sound C.output within z
      rw [he] at hz
      exact hz.symm
    exact False.elim (hn ((zero x).trans (zero y).symm))
  | some o =>
    have hsize := P.cost
    have hs : S.filter (· < C.gates.length) = S := Finset.filter_true_of_mem (fun _ hi => (hAlias _ hi).1)
    rw [hs] at hsize
    refine ⟨⟨P.gs,o⟩,P.legal,hsize,?_⟩
    intro x
    change (W n P.gs x).getD o false = (W n C.gates (fixed x p)).getD C.output false
    simpa only [he,readOpt,Option.map_some,Option.getD_some] using P.sound C.output within x

end PEqualNP.Outside.L_meta_17681.Weights.PositiveSlice

namespace PEqualNP.Outside.L_meta_17681.Weights.PositiveReader

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.TopForm

variable {n : Nat} {C : Circuit}

private abbrev V (C : Circuit) (x : Fin n → Bool) (w : Nat) :=
  (C.wires (List.ofFn x)).getD w false

private theorem vin (x : Fin n → Bool) (p : Fin n) : V C x p.val = x p := by
  change Bypass.val C (List.ofFn x) p.val = x p
  rw [Bypass.val_input (List.length_ofFn) p.isLt, List.getD_eq_getElem _ _ (by simpa using p.isLt)]
  simp

private theorem vgate (hao : IsAO2 n C) (j : Nat) (hj : j < C.gates.length)
    (x : Fin n → Bool) :
    V C x (n+j) = (gateAt C j).op.eval
      [V C x (opnd C j 0), V C x (opnd C j 1)] := by
  obtain ⟨_, hin, ha, hb⟩ := PositiveSlice.ao2_gate_props hao hj
  change Bypass.val C _ _ = _
  rw [Bypass.val_gate (List.length_ofFn) hj, hin]
  simp only [List.map_cons, List.map_nil, if_pos ha, if_pos hb]
  rfl

private theorem inputs_pair (hao : IsAO2 n C) {j w : Nat} (hj : j < C.gates.length)
    (hw : w ∈ (gateAt C j).inputs) :
    ∃ t < n+j, (opnd C j 0 = w ∧ opnd C j 1 = t) ∨
      (opnd C j 0 = t ∧ opnd C j 1 = w) := by
  obtain ⟨_, hi, ha, hb⟩ := PositiveSlice.ao2_gate_props hao hj
  rw [hi] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with h | h
  · exact ⟨_,hb,Or.inl ⟨h.symm,rfl⟩⟩
  · exact ⟨_,ha,Or.inr ⟨rfl,h.symm⟩⟩

private theorem vseparate (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (least : IsLeastAO G C) {j w : Nat} (hj : j < C.gates.length) (hw : w < n+j) :
    ¬ ∀ (x : Fin n → Bool), V C x (n+j) = V C x w := by
  intro same
  let D := Bypass.bypass n C j w
  have eqv : circuitFun n D = circuitFun n C := by
    funext x
    exact Bypass.bypass_eval_eq List.length_ofFn
      (fun k hk => (PositiveSlice.ao2_gate_props least.1 hk).1) hj (Or.inl hw) (same x)
  have le := least.2.2 D (Bypass.isAO2_bypass least.1 hw) (eqv.trans least.2.1)
  change C.gates.length ≤ (Bypass.bypass n C j w).gates.length at le
  rw [Bypass.bypass_length] at le
  omega

private theorem live (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (least : IsLeastAO G C) (p : Fin n) {j : Nat} (hj : j < C.gates.length)
    (hout : C.output ≠ n+j) : ∃ k < C.gates.length, n+j ∈ (gateAt C k).inputs := by
  by_contra! h
  let D := Bypass.bypass n C j p.val
  have hp : p.val < n+j := by have := p.isLt; omega
  have eqv : circuitFun n D = circuitFun n C := by
    funext x
    exact Bypass.bypass_eval_unread List.length_ofFn
      (fun k hk => (PositiveSlice.ao2_gate_props least.1 hk).1) hj (Or.inl hp) hout h
  have le := least.2.2 D (Bypass.isAO2_bypass least.1 hp) (eqv.trans least.2.1)
  change C.gates.length ≤ (Bypass.bypass n C j p.val).gates.length at le
  rw [Bypass.bypass_length] at le
  omega

private def One (C : Circuit) (p : Fin n) (w : Nat) : Prop :=
  ∀ x : Fin n → Bool, x p = true → V C x w = true

private theorem inputOne (p : Fin n) : One C p p.val := by
  intro x hx
  simpa only [vin] using hx

private theorem oneOr (hao : IsAO2 n C) {p : Fin n} {j w : Nat}
    (hj : j < C.gates.length) (hand : (gateAt C j).op = .or)
    (hw : w ∈ (gateAt C j).inputs) (hz : One C p w) : One C p (n+j) := by
  obtain ⟨t,_,h | h⟩ := inputs_pair hao hj hw <;> intro x hx <;>
    rw [vgate hao j hj x, hand, h.1, h.2, hz x hx] <;> simp [GateOp.eval]

private theorem aliasOfOneRead (hao : IsAO2 n C) {p : Fin n} {j w : Nat}
    (hj : j < C.gates.length) (hw : w ∈ (gateAt C j).inputs) (hz : One C p w) :
    ∃ i < n+j, ∀ (x : Fin n → Bool), x p = true → V C x (n+j) = V C x i := by
  rcases (PositiveSlice.ao2_gate_props hao hj).1.symm with hand | hor
  · exact ⟨p.val,by have := p.isLt; omega,fun x hx => (oneOr hao hj hand hw hz x hx).trans
      (by rw [vin,hx])⟩
  · obtain ⟨t,ht,h | h⟩ := inputs_pair hao hj hw <;> refine ⟨t,ht,?_⟩ <;> intro x hx <;>
      rw [vgate hao j hj x, hor, h.1, h.2, hz x hx] <;> simp [GateOp.eval]

private theorem noJointReader (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (least : IsLeastAO G C) (p : Fin n) {k j : Nat} (hk : k < C.gates.length)
    (pk : p.val ∈ (gateAt C k).inputs) (jk : n+j ∈ (gateAt C k).inputs)
    (hz : One C p (n+j)) : False := by
  obtain ⟨t,_,h | h⟩ := inputs_pair least.1 hk pk
  all_goals
    have ne : n+j ≠ p.val := by have := p.isLt; omega
    have hin := (PositiveSlice.ao2_gate_props least.1 hk).2.1
    rw [hin,h.1,h.2] at jk
    have ht : n+j = t := by simpa [ne] using jk
    subst t
    rcases (PositiveSlice.ao2_gate_props least.1 hk).1.symm with ha | ho
    · apply vseparate G least hk (w := n+j) (least.1.2.1 k hk _ (by rw [hin,h.1,h.2]; simp))
      intro x
      rw [vgate least.1 k hk x,ha,h.1,h.2,vin]
      cases hx : x p with
      | true => rw [hz x hx] <;> rfl
      | false => simp [GateOp.eval]
    · apply vseparate G least hk (w := p.val) (by have := p.isLt; omega)
      intro x
      rw [vgate least.1 k hk x,ho,h.1,h.2,vin]
      cases hx : x p with
      | true => rw [hz x hx] <;> rfl
      | false => simp [GateOp.eval]

noncomputable def direct (C : Circuit) (p : Fin n) : Finset Nat :=
  (Finset.range C.gates.length).filter fun j => p.val ∈ (gateAt C j).inputs

end PEqualNP.Outside.L_meta_17681.Weights.PositiveReader
namespace PEqualNP.Outside.L_meta_17681.Weights.PositiveReader

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.TopForm

variable {n : Nat} {C : Circuit}

noncomputable def directWithOp (C : Circuit) (p : Fin n) (op : GateOp) : Finset Nat := by
  classical
  exact (direct C p).filter fun j => (gateAt C j).op = op

private theorem onesAtBoth (hao : IsAO2 n C) {p : Fin n} {j : Nat} (hj : j < C.gates.length)
    (h0 : One C p (opnd C j 0)) (h1 : One C p (opnd C j 1)) : One C p (n+j) := by
  intro x hx
  rw [vgate hao j hj x, h0 x hx, h1 x hx]
  rcases (PositiveSlice.ao2_gate_props hao hj).1 with h | h <;> rw [h] <;> decide

private theorem andNotOne (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (least : IsLeastAO G C) (p : Fin n) {j : Nat} (hj : j < C.gates.length)
    (hor : (gateAt C j).op = .and) (hp : p.val ∈ (gateAt C j).inputs) :
    ¬ One C p (n+j) := by
  intro zero
  apply vseparate G least hj (w := p.val) (by have := p.isLt; omega)
  intro x
  cases hx : x p with
  | true => rw [zero x hx,vin,hx]
  | false =>
    obtain ⟨t,_,h | h⟩ := inputs_pair least.1 hj hp <;>
      rw [vgate least.1 j hj x,hor,h.1,h.2,vin,hx] <;> simp [GateOp.eval]

theorem weighted_true_reader_bound (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (least : IsLeastAO G C) (p : Fin n)
    (hpos : ∃ x : Fin n → Bool, x p = true ∧ circuitFun n C x = false)
    (hnc : ∃ x y : Fin n → Bool, C.eval (List.ofFn (Function.update x p true)) ≠
      C.eval (List.ofFn (Function.update y p true))) :
    ∃ D : Circuit, IsAO2 n D ∧
      D.size + 2 * (directWithOp C p .or).card + (directWithOp C p .and).card ≤ C.size ∧
      ∀ x, circuitFun n D x = circuitFun n C (Function.update x p true) := by
  classical
  let R := Finset.range C.gates.length
  let A := directWithOp C p .or
  let B := directWithOp C p .and
  let K := R.filter fun j => One C p (n+j)
  let W := K.image (fun j => n+j)
  let slots (j : Nat) := (gateAt C j).inputs.toFinset ∩ W
  let M := (R \ K).filter fun j => (slots j).Nonempty
  have inK (j : Nat) : j ∈ K ↔ j < C.gates.length ∧ One C p (n+j) := by simp [K,R]
  have inA (j : Nat) : j ∈ A ↔ (j < C.gates.length ∧ p.val ∈ (gateAt C j).inputs)
      ∧ (gateAt C j).op = .or := by simp [A,directWithOp,direct]
  have inB (j : Nat) : j ∈ B ↔ (j < C.gates.length ∧ p.val ∈ (gateAt C j).inputs)
      ∧ (gateAt C j).op = .and := by simp [B,directWithOp,direct]
  have inM (j : Nat) : j ∈ M ↔ (j < C.gates.length ∧ j ∉ K) ∧ (slots j).Nonempty := by
    simp [M,R]
  have slot (j w : Nat) : w ∈ slots j ↔ w ∈ (gateAt C j).inputs ∧ w ∈ W := by simp [slots]
  have wzero (w : Nat) (hw : w ∈ W) : One C p w := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
    exact ((inK j).mp hj).2
  have ak : A ⊆ K := by
    intro j hj
    obtain ⟨⟨hr,hp⟩,ha⟩ := (inA j).mp hj
    exact (inK j).mpr ⟨hr,oneOr least.1 hr ha hp (inputOne p)⟩
  have nopair (j : Nat) (hj : j < C.gates.length) (hp : p.val ∈ (gateAt C j).inputs) :
      ¬ (slots j).Nonempty := by
    rintro ⟨w,hw⟩
    obtain ⟨hread,hmem⟩ := (slot j w).mp hw
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hmem
    exact noJointReader G least p hj hp hread ((inK g).mp hg).2
  have oneslot (j : Nat) (hj : j ∈ M) : (slots j).card ≤ 1 := by
    obtain ⟨⟨hr,hn⟩,_⟩ := (inM j).mp hj
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra hne
    obtain ⟨ar,aw⟩ := (slot j a).mp ha
    obtain ⟨br,bw⟩ := (slot j b).mp hb
    have hi := (PositiveSlice.ao2_gate_props least.1 hr).2.1
    simp only [hi,List.mem_cons,List.not_mem_nil,or_false] at ar br
    apply hn
    apply (inK j).mpr
    refine ⟨hr,?_⟩
    rcases ar with ar | ar <;> rcases br with br | br
    · exact (hne (ar.trans br.symm)).elim
    · exact onesAtBoth least.1 hr (ar ▸ wzero a aw) (br ▸ wzero b bw)
    · exact onesAtBoth least.1 hr (br ▸ wzero b bw) (ar ▸ wzero a aw)
    · exact (hne (ar.trans br.symm)).elim
  have twoslot (j : Nat) (hj : j ∈ K \ A) : (slots j).card ≤ 2 := by
    have hr := ((inK j).mp (Finset.mem_sdiff.mp hj).1).1
    have hlen := least.1.2.2 _ (Bypass.gateAt_mem hr)
    calc
      _ ≤ (gateAt C j).inputs.toFinset.card := Finset.card_le_card Finset.inter_subset_left
      _ ≤ (gateAt C j).inputs.length := List.toFinset_card_le _
      _ = 2 := hlen
  have used : W ⊆ ((K \ A) ∪ M).biUnion slots := by
    intro w hw
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hr,hz⟩ := (inK g).mp hg
    obtain ⟨x,hx,hon⟩ := hpos
    have hout : C.output ≠ n+g := by
      intro eqv
      change V C x C.output = false at hon
      rw [eqv,hz x hx] at hon
      contradiction
    obtain ⟨j,hj,hread⟩ := live G least p hr hout
    have hs := (slot j (n+g)).mpr ⟨hread,Finset.mem_image_of_mem _ hg⟩
    refine Finset.mem_biUnion.mpr ⟨j,?_,hs⟩
    by_cases jk : j ∈ K
    · apply Finset.mem_union_left
      apply Finset.mem_sdiff.mpr
      refine ⟨jk,?_⟩
      intro ja
      exact nopair j hj (((inA j).mp ja).1.2) ⟨_,hs⟩
    · exact Finset.mem_union_right _ ((inM j).mpr ⟨⟨hj,jk⟩,_,hs⟩)
  have km : Disjoint K M := Finset.disjoint_left.mpr fun j hj hm => ((inM j).mp hm).1.2 hj
  have diffm : Disjoint (K \ A) M :=
    Finset.disjoint_left.mpr fun j hj hm => ((inM j).mp hm).1.2 (Finset.mem_sdiff.mp hj).1
  have limited : W.card ≤ 2*(K \ A).card + M.card := by
    calc
      W.card ≤ _ := Finset.card_le_card used
      _ ≤ ∑ j ∈ ((K \ A) ∪ M), (slots j).card := Finset.card_biUnion_le
      _ = (∑ j ∈ K \ A, (slots j).card) + ∑ j ∈ M, (slots j).card := Finset.sum_union diffm
      _ ≤ (∑ _j ∈ K \ A, 2) + ∑ _j ∈ M, 1 :=
        Nat.add_le_add (Finset.sum_le_sum twoslot) (Finset.sum_le_sum oneslot)
      _ = _ := by simp [Nat.mul_comm]
  have wc : W.card = K.card := Finset.card_image_of_injective _ (by
    intro i j eqv
    change n+i=n+j at eqv
    omega)
  have ka := Finset.card_sdiff_add_card_eq_card ak
  have kb : Disjoint (K ∪ M) B := by
    apply Finset.disjoint_left.mpr
    intro j hj jb
    obtain ⟨⟨hr,hp⟩,ho⟩ := (inB j).mp jb
    rcases Finset.mem_union.mp hj with jk | jm
    · exact andNotOne G least p hr ho hp ((inK j).mp jk).2
    · exact nopair j hr hp ((inM j).mp jm).2
  let S := (K ∪ M) ∪ B
  have sizeS : S.card = K.card + M.card + B.card := by
    dsimp only [S]
    rw [Finset.card_union_of_disjoint kb,Finset.card_union_of_disjoint km]
  have aliases (j : Nat) (hj : j ∈ S) : j < C.size ∧ ∃ i < n+j, ∀ x : Fin n → Bool,
        V C (Function.update x p true) (n+j) = V C (Function.update x p true) i := by
    have pack (hr : j < C.gates.length) (w : Nat) (hw : w ∈ (gateAt C j).inputs)
        (hz : One C p w) : j < C.size ∧ ∃ i < n+j, ∀ x : Fin n → Bool,
          V C (Function.update x p true) (n+j) = V C (Function.update x p true) i := by
      obtain ⟨i,hi,he⟩ := aliasOfOneRead least.1 hr hw hz
      exact ⟨hr,i,hi,fun x => he _ (by simp)⟩
    rcases Finset.mem_union.mp hj with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨hr,hz⟩ := (inK j).mp h
        refine ⟨hr,p.val,by have := p.isLt; omega,?_⟩
        intro x
        rw [hz _ (by simp),vin]
        simp
      · obtain ⟨⟨hr,_⟩,w,hw⟩ := (inM j).mp h
        obtain ⟨hread,hmem⟩ := (slot j w).mp hw
        exact pack hr w hread (wzero _ hmem)
    · obtain ⟨⟨hr,hp⟩,_⟩ := (inB j).mp h
      exact pack hr p.val hp (inputOne p)
  obtain ⟨D,hao,hle,hfun⟩ := PositiveSlice.compile n C p S least.1 aliases hnc
  change ∃ D : Circuit, IsAO2 n D ∧ D.size + 2*A.card+B.card ≤ C.size ∧ _
  exact ⟨D,hao,by omega,hfun⟩

end PEqualNP.Outside.L_meta_17681.Weights.PositiveReader

namespace PEqualNP.Outside.L_meta_17681.Weights

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm

theorem two_sided_cycle_price {n k : ℕ} (hk : 2 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit) (least : IsLeastAO G C)
    (p : Fin n) (reread : 2 ≤ (Reader.directWithOp C p .and).card + (Reader.directWithOp C p .or).card)
    (nonconstant : ∀ b : Bool, ∃ x y : Fin n → Bool,
      circuitFun n C (Function.update x p b) ≠ circuitFun n C (Function.update y p b))
    (zeroPrice : ∀ D : Circuit, IsAO2 n D →
      (∀ x, circuitFun n D x = circuitFun n C (Function.update x p false)) → 3*k-4 ≤ D.size)
    (onePrice : ∀ D : Circuit, IsAO2 n D →
      (∀ x, circuitFun n D x = circuitFun n C (Function.update x p true)) → 3*k-5 ≤ D.size) :
    3*k-1 ≤ C.size := by
  have both (b t : Bool) : ∃ x : Fin n → Bool, x p = b ∧ circuitFun n C x = t := by
    obtain ⟨x,y,ne⟩ := nonconstant b
    by_cases hit : circuitFun n C (Function.update x p b) = t
    · exact ⟨Function.update x p b,by simp,hit⟩
    · refine ⟨Function.update y p b,by simp,?_⟩
      cases a : circuitFun n C (Function.update x p b) <;>
        cases z : circuitFun n C (Function.update y p b) <;> cases t <;> simp_all
  obtain ⟨D,ao,zd,ev⟩ := Reader.weighted_reader_bound G least p (both false true) (nonconstant false)
  obtain ⟨T,bo,od,ee⟩ := PositiveReader.weighted_true_reader_bound G least p (both true false) (nonconstant true)
  have zbound := zeroPrice D ao ev
  have obound := onePrice T bo ee
  change T.size+2*(Reader.directWithOp C p .or).card+(Reader.directWithOp C p .and).card ≤ C.size at od
  omega

end PEqualNP.Outside.L_meta_17681.Weights
namespace PEqualNP.Outside.L_meta_17681

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm

end PEqualNP.Outside.L_meta_17681

open PEqualNP.CircuitLowerBounds
namespace PEqualNP.Outside.L_meta_17681.Grouped

def addWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def agree (vtx : ℕ) (v w : List Bool) : Prop :=
  v.length = w.length ∧ ∀ i, i ≠ vtx → v.getD i false = w.getD i false

lemma agreeAppend {vtx : ℕ} {v w : List Bool} (h : agree vtx v w) (b : Bool) : agree vtx (v ++ [b]) (w ++ [b]) := by
  rcases h with ⟨hlen, eq⟩
  refine ⟨by simp [hlen], fun i hi => ?_⟩
  by_cases h : i < v.length
  · rw [List.getD_append _ _ _ _ h, List.getD_append _ _ _ _ (hlen ▸ h)]
    exact eq i hi
  · rw [List.getD_append_right _ _ _ _ (Nat.le_of_not_gt h),
        List.getD_append_right _ _ _ _ (hlen ▸ Nat.le_of_not_gt h), hlen]

lemma agreeFold {vtx : ℕ} (gs : List Gate) (free : ∀ g ∈ gs, vtx ∉ g.inputs)
    {v w : List Bool} (h : agree vtx v w) : agree vtx (gs.foldl addWire v) (gs.foldl addWire w) := by
  induction gs generalizing v w with
  | nil => exact h
  | cons g gs ih =>
    have he : g.inputs.map (fun i => v.getD i false) = g.inputs.map (fun i => w.getD i false) := by
      apply List.map_congr_left
      intro i hi
      exact h.2 i (fun e => free g (by simp) (e ▸ hi))
    change agree vtx (gs.foldl addWire (addWire v g)) (gs.foldl addWire (addWire w g))
    apply ih (fun a ha => free a (List.mem_cons_of_mem _ ha))
    unfold addWire
    rw [he]
    exact agreeAppend h _


abbrev S4 {n : Nat} (G : SimpleGraph (Fin n)) := ∀ i j a b,
  i ≠ j → a ≠ b → G.Adj i a → G.Adj i b → G.Adj j a → G.Adj j b → False

def hasEdge {n : Nat} (G : SimpleGraph (Fin n)) (x : Fin n → Bool) : Prop :=
  ∃ i j, G.Adj i j ∧ x i = true ∧ x j = true

theorem toggleSet {n : Nat} (G : SimpleGraph (Fin n)) (square : S4 G)
    (i j : Fin n) (ij : i ≠ j) (d : Bool)
    (branch : ∃ a b, a ≠ b ∧ G.Adj i a ∧ G.Adj i b) :
    ∃ (S : Finset (Fin n)), i ∉ S ∧ (decide (j∈S) = d) ∧
      (∀ a ∈ S, ∀ b ∈ S, ¬G.Adj a b) ∧ ∃ a ∈ S, G.Adj i a := by
  classical
  obtain ⟨a,b,ab,ia,ib⟩ := branch
  have ai : i ≠ a := ia.ne
  have bi : i ≠ b := ib.ne
  cases d with
  | false =>
    obtain ⟨k,ik,kj⟩ : ∃ k, G.Adj i k ∧ k ≠ j := by
      by_cases e : a=j
      · exact ⟨b,ib,fun h => ab (e.trans h.symm)⟩
      · exact ⟨a,ia,e⟩
    refine ⟨{k},by simpa using ik.ne,by simp [Ne.symm kj],?_,k,by simp,ik⟩
    intro x hx y hy
    have ex : x=k := by simpa using hx
    have ey : y=k := by simpa using hy
    subst x
    subst y
    simp
  | true =>
    by_cases adj : G.Adj i j
    · refine ⟨{j},by simpa using ij,by simp,?_,j,by simp,adj⟩
      intro x hx y hy
      have ex : x=j := by simpa using hx
      have ey : y=j := by simpa using hy
      subst x
      subst y
      simp
    · obtain ⟨k,ik,jk⟩ : ∃ k, G.Adj i k ∧ ¬G.Adj j k := by
        by_cases ha : G.Adj j a
        · exact ⟨b,ib,fun hb => square i j a b ij ab ia ib ha hb⟩
        · exact ⟨a,ia,ha⟩
      refine ⟨{j,k},by simp [ij,ik.ne],by simp,?_,k,by simp,ik⟩
      intro x hx y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · simp
      · exact jk
      · exact fun h => jk h.symm
      · simp

def raw {n : Nat} (i j : Fin n) (d rev : Bool) : Gate :=
  ⟨if d then .or else .and,if rev then [j.val,i.val] else [i.val,j.val]⟩

theorem satGate (i j : Bool) (d rev : Bool) (h : j=d) :
    (if d then GateOp.or else .and).eval (if rev then [j,i] else [i,j]) = d := by
  subst j
  cases d <;> cases i <;> cases rev <;> decide

theorem firstReader {n : Nat} (G : SimpleGraph (Fin n))
    (square : S4 G) (i j : Fin n) (ij : i ≠ j) (d rev : Bool)
    (branch : ∃ a b, a≠b ∧ G.Adj i a ∧ G.Adj i b)
    (gs : List Gate) (o : Nat) (hout : o ≠ i.val)
    (eval : ∀ x, (Circuit.mk (raw i j d rev :: gs) o).eval (List.ofFn x) = true ↔ hasEdge G x) :
    ∃ g ∈ gs, i.val ∈ g.inputs := by
  classical
  by_contra! never
  obtain ⟨S,hi,hj,stable,k,hk,hik⟩ := toggleSet G square i j ij d branch
  let x (b : Bool) (v : Fin n) := if v=i then b else decide (v∈S)
  have sr (b : Bool) (v : Fin n) : (List.ofFn (x b)).getD v.val false = x b v := by
    rw [List.getD_eq_getElem _ _ (by simpa using v.isLt)]
    simp
  have fj (b : Bool) : x b j=d := by simpa [x,Ne.symm ij] using hj
  have wire (b : Bool) : (raw i j d rev).op.eval ((raw i j d rev).inputs.map
      (fun k => (List.ofFn (x b)).getD k false)) = d := by
    cases rev
    · simpa [raw,sr] using satGate (x b i) (x b j) d false (fj b)
    · simpa [raw,sr] using satGate (x b i) (x b j) d true (fj b)
  have inputs : agree i.val (List.ofFn (x false)) (List.ofFn (x true)) := by
    refine ⟨by simp,fun k neq => ?_⟩
    by_cases h : k<n
    · let v : Fin n := ⟨k,h⟩
      change (List.ofFn (x false)).getD v.val false = (List.ofFn (x true)).getD v.val false
      rw [sr,sr]
      have ne : v ≠ i := fun eq => neq (congrArg Fin.val eq)
      simp [x,ne]
    · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none,h,Nat.le_of_not_gt h]
  have ht : agree i.val (addWire (List.ofFn (x false)) (raw i j d rev))
      (addWire (List.ofFn (x true)) (raw i j d rev)) := by
    unfold addWire
    rw [wire,wire]
    exact agreeAppend inputs _
  have hh := (agreeFold gs never ht).2 o hout
  change (Circuit.mk (raw i j d rev :: gs) o).eval (List.ofFn (x false)) =
    (Circuit.mk (raw i j d rev :: gs) o).eval (List.ofFn (x true)) at hh
  have hits : hasEdge G (x true) := ⟨i,k,hik,by simp [x],by simp [x,hik.ne.symm,hk]⟩
  obtain ⟨a,b,adj,ha,hb⟩ := (eval _).mp (hh.trans ((eval _).mpr hits))
  have mem (v : Fin n) (h : x false v = true) : v∈S := by
    by_cases e : v=i <;> simp_all [x]
  exact stable a (mem _ ha) b (mem _ hb) adj

end PEqualNP.Outside.L_meta_17681.Grouped

namespace PEqualNP.Outside.L_meta_17681
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open Grouped

theorem graphFun_iff {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n → Bool) : graphFun G ∅ x = true ↔ hasEdge G x := by
  simp [graphFun,hasEdge]

theorem leastReread {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (square : S4 G) (nonempty : ∃ a b, G.Adj a b)
    (degree : ∀ p, ∃ a b, a ≠ b ∧ G.Adj p a ∧ G.Adj p b)
    (C : Circuit) (least : IsLeastAO G C) :
    ∃ p : Fin n, 2 ≤ (Weights.Reader.directWithOp C p .and).card +
      (Weights.Reader.directWithOp C p .or).card := by
  classical
  have target (x : Fin n → Bool) : circuitFun n C x = true ↔ hasEdge G x := by
    rw [congrFun least.2.1]; exact graphFun_iff G x
  have nonraw (i : Fin n) : C.output ≠ i.val := by
    intro eq
    let x := fun u : Fin n => decide (u=i)
    have hb : circuitFun n C x = true := by
      change Weights.Reader.V C x C.output = true
      rw [eq,Weights.Reader.vin]
      simp [x]
    obtain ⟨a,b,ab,ha,hb⟩ := (target _).mp hb
    have av : a=i := by simpa [x] using ha
    have bv : b=i := by simpa [x] using hb
    exact ab.ne (av.trans bv.symm)
  have nonemptyG : 0 < C.gates.length := by
    by_contra! h
    have nil : C.gates=[] := List.length_eq_zero_iff.mp (by omega)
    have oor : n ≤ C.output := by
      by_contra! lt
      exact nonraw ⟨C.output,lt⟩ rfl
    obtain ⟨a,b,ab⟩ := nonempty
    have bad := (target (fun _ => true)).mpr ⟨a,b,ab,rfl,rfl⟩
    change (C.wires _).getD C.output false = true at bad
    have len : (C.wires (List.ofFn (fun _ : Fin n => true))).length=n := by
      rw [Weights.Slice.wires_eq_scan,Weights.Slice.scan_length,nil]
      simp
    rw [List.getD_eq_default _ _ (by rw [len]; exact oor)] at bad
    contradiction
  obtain ⟨hop,ins,hp,hq⟩ := Weights.Slice.ao2_gate_props least.1 nonemptyG
  let i : Fin n := ⟨opnd C 0 0,by omega⟩
  let j : Fin n := ⟨opnd C 0 1,by omega⟩
  have distinct : i ≠ j := by
    intro eq
    apply Weights.Reader.vseparate G least nonemptyG (w:=i.val) hp
    intro x
    rw [Weights.Reader.vgate least.1 0 nonemptyG x]
    have same : opnd C 0 0 = opnd C 0 1 := congrArg Fin.val eq
    change (gateAt C 0).op.eval [_,_] = Weights.Reader.V C x (opnd C 0 0)
    rcases hop with af|ofn
    · simp [af,same,GateOp.eval]
    · simp [ofn,same,GateOp.eval]
  obtain ⟨b,hg⟩ : ∃ d, gateAt C 0 = raw i j d false := by
    rcases hop with a|o
    · refine ⟨false,?_⟩
      cases h : gateAt C 0 with | mk op xs =>
        rw [h] at a ins
        change op = .and at a
        change xs = _ at ins
        simp [raw,a,ins,i,j]
    · refine ⟨true,?_⟩
      cases h : gateAt C 0 with | mk op xs =>
        rw [h] at o ins
        change op = .or at o
        change xs = _ at ins
        simp [raw,o,ins,i,j]
  let gs := C.gates.drop 1
  have listEq : C.gates = raw i j b false :: gs := by
    have h := List.drop_eq_getElem_cons nonemptyG
    rw [←Weights.Slice.gateAt_eq_getElem nonemptyG,hg] at h
    simpa [gs] using h
  have circuitEq : C = ⟨raw i j b false :: gs,C.output⟩ := by
    obtain ⟨xs,o⟩ := C
    exact congrArg (fun ys => Circuit.mk ys o) listEq
  obtain ⟨g,gm,reads⟩ := firstReader G square i j distinct b false (degree i) gs _ (nonraw i)
    (fun x => by rw [←circuitEq]; exact target x)
  obtain ⟨t,ht,rfl⟩ := List.mem_iff_getElem.mp gm
  have later : t+1 < C.gates.length := by rw [listEq]; simp; omega
  have getLater : gateAt C (t+1) = gs[t] := by
    rw [Weights.Slice.gateAt_eq_getElem later]
    simp [listEq]
  let R := Weights.Reader.direct C i
  have zeroMem : 0 ∈ R := by simp [R,Weights.Reader.direct,nonemptyG,hg,raw]
  have laterMem : t+1 ∈ R := by simp [R,Weights.Reader.direct,later,getLater,reads]
  have sub : ({0,t+1} : Finset ℕ) ⊆ R := by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact zeroMem
    · exact laterMem
  have two := Finset.card_le_card sub
  have eqcard : ({0,t+1} : Finset ℕ).card=2 := by simp
  rw [eqcard] at two
  have allops : R ⊆ Weights.Reader.directWithOp C i .and ∪ Weights.Reader.directWithOp C i .or := by
    intro u hu
    have lt : u < C.gates.length := (Finset.mem_range.mp (Finset.mem_filter.mp hu).1)
    rcases (Weights.Slice.ao2_gate_props least.1 lt).1 with a|o
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu,a⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu,o⟩)
  exact ⟨i,two.trans ((Finset.card_le_card allops).trans (Finset.card_union_le _ _))⟩

def pinPrice {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p : Fin n)
    (b : Bool) (s : Nat) : Prop := ∀ D : Circuit, IsAO2 n D →
      (∀ x, circuitFun n D x = graphFun G ∅ (Function.update x p b)) → s ≤ D.size

theorem jointPrices {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (square : S4 G) (active : ∃ a b, G.Adj a b)
    (degree : ∀ p, ∃ a b, a ≠ b ∧ G.Adj p a ∧ G.Adj p b)
    (nc : ∀ p : Fin n, ∀ b t : Bool, ∃ x : Fin n → Bool, x p=b ∧ graphFun G ∅ x=t)
    (lo hi : Fin n → Nat) (zero : ∀ p, pinPrice G p false (lo p))
    (one : ∀ p, pinPrice G p true (hi p))
    (C : Circuit) (ao : IsAO2 n C) (val : circuitFun n C = graphFun G ∅) :
    ∃ p, lo p + hi p + 6 ≤ 2*C.size := by
  classical
  let P (s : ℕ) := ∃ D : Circuit, IsAO2 n D ∧ circuitFun n D = graphFun G ∅ ∧ D.size=s
  have ex : ∃ s, P s := ⟨C.size,C,ao,val,rfl⟩
  obtain ⟨D,dao,dval,dsize⟩ := Nat.find_spec ex
  have least : IsLeastAO G D := by
    refine ⟨dao,dval,fun X hX eX => ?_⟩
    rw [dsize]
    exact Nat.find_min' ex (show P X.size from ⟨X,hX,eX,rfl⟩)
  obtain ⟨p,read⟩ := leastReread G square active degree D least
  have both (b t : Bool) : ∃ x : Fin n → Bool, x p=b ∧ circuitFun n D x=t := by
    rw [dval]; exact nc p b t
  have ne (b : Bool) : ∃ x y : Fin n → Bool, circuitFun n D (Function.update x p b) ≠
      circuitFun n D (Function.update y p b) := by
    obtain ⟨x,xp,xv⟩ := both b false
    obtain ⟨y,yp,yv⟩ := both b true
    have xeq : Function.update x p b = x := by rw [←xp]; simp
    have yeq : Function.update y p b = y := by rw [←yp]; simp
    exact ⟨x,y,by rw [xeq,yeq,xv,yv]; decide⟩
  obtain ⟨Z,za,zs,ze⟩ := Weights.Reader.weighted_reader_bound G least p (both false true) (ne false)
  obtain ⟨O,oa,os,oe⟩ := Weights.PositiveReader.weighted_true_reader_bound G least p (both true false) (ne true)
  have lz := zero p Z za (fun x => (ze x).trans (congrFun dval _))
  have ho := one p O oa (fun x => (oe x).trans (congrFun dval _))
  have best := least.2.2 C ao val
  change O.size+2*(Weights.Reader.directWithOp D p .or).card+(Weights.Reader.directWithOp D p .and).card ≤ D.size at os
  exact ⟨p,by omega⟩

end PEqualNP.Outside.L_meta_17681
namespace PEqualNP.Outside.L_meta_17681.Circular

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
structure Order {n : Nat} (G : SimpleGraph (Fin n)) (p : Fin n) where
  rank : Fin n → Nat
  atRank : Nat → Fin n
  lt : ∀ u, rank u < n
  inj : Function.Injective rank
  label : ∀ i, i < n → rank (atRank i)=i
  start : rank p=0
  adj : ∀ u v, G.Adj u v ↔ rank u+1=rank v ∨ rank v+1=rank u ∨
    rank u=0 ∧ rank v+1=n ∨ rank v=0 ∧ rank u+1=n

def segment {n : Nat} (G : SimpleGraph (Fin n)) (r : Fin n → Nat)
    (start stop : Nat) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ start ≤ r u ∧ r u < stop ∧ start ≤ r v ∧ r v < stop
  symm := ⟨by rintro x y ⟨xy,a,b,c,d⟩; exact ⟨xy.symm,c,d,a,b⟩⟩
  loopless := ⟨by intro u h; exact h.1.ne rfl⟩

variable {n : Nat} {G : SimpleGraph (Fin n)} {p : Fin n}

theorem segmentForest (ord : Order G p) {s h : Nat} (hs : 0<s) :
    (segment G ord.rank s h).IsAcyclic := by
  apply PEqualNP.Outside.L_meta_17681.rankForest _ ord.rank ord.inj
  rintro i j ⟨adj,li,hi,lj,hj⟩
  have eq := (ord.adj i j).mp adj
  omega

theorem intervalEdge (ord : Order G p) {s h i : Nat} (si : s ≤ i) (ih : i+1<h)
    (hn : h ≤ n) : (segment G ord.rank s h).Adj (ord.atRank i) (ord.atRank (i+1)) := by
  have i0 := ord.label i (by omega)
  have i1 := ord.label (i+1) (by omega)
  exact ⟨(ord.adj _ _).mpr (Or.inl (by omega)),by omega,by omega,by omega,by omega⟩

theorem intervalCount (ord : Order G p) (s m : Nat) (hn : s+m+1 ≤ n) :
    m ≤ (segment G ord.rank s (s+m+1)).edgeSet.ncard := by
  classical
  let edge (i : Fin m) := s(ord.atRank (s+i.val),ord.atRank (s+i.val+1))
  have inj : Function.Injective edge := by
    intro i j eq
    have il := i.isLt
    have jl := j.isLt
    have e0 := ord.label (s+i.val) (by omega)
    have e1 := ord.label (s+i.val+1) (by omega)
    have e2 := ord.label (s+j.val) (by omega)
    have e3 := ord.label (s+j.val+1) (by omega)
    rcases Sym2.eq_iff.mp eq with a|a
    · have eq1 := congrArg ord.rank a.1
      exact Fin.ext (by omega)
    · have eq1 := congrArg ord.rank a.1
      have eq2 := congrArg ord.rank a.2
      omega
  let S := Finset.univ.image edge
  have num : S.card=m := by simp [S,Finset.card_image_of_injective _ inj]
  have sub : (S : Set (Sym2 (Fin n))) ⊆ (segment G ord.rank s (s+m+1)).edgeSet := by
    rintro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    change (segment G ord.rank s (s+m+1)).Adj (ord.atRank (s+i.val)) (ord.atRank (s+i.val+1))
    exact intervalEdge ord (s:=s) (h:=s+m+1) (i:=s+i.val) (by omega) (by have := i.isLt; omega) hn
  calc
    m = S.card := num.symm
    _ ≤ _ := (Set.ncard_coe_finset _).symm.le.trans (Set.ncard_le_ncard sub)

theorem intervalCover (ord : Order G p) (s m t : Nat) (hn : s+m+1 ≤ n) (fit : 2*t ≤ m+1)
    (S : Finset (Fin n)) (cov : ∀ u v, (segment G ord.rank s (s+m+1)).Adj u v → u∈S ∨ v∈S) :
    t ≤ S.card := by
  classical
  let f (i : Fin t) := if ord.atRank (s+2*i.val)∈S then ord.atRank (s+2*i.val)
    else ord.atRank (s+2*i.val+1)
  have mem (i : Fin t) : f i∈S := by
    have lt := i.isLt
    have adj := intervalEdge ord (s:=s) (h:=s+m+1) (i:=s+2*i.val) (by omega) (by omega) hn
    have take := cov _ _ adj
    dsimp [f]
    split_ifs <;> tauto
  have inj : Function.Injective f := by
    intro i j same
    have il := i.isLt
    have jl := j.isLt
    have a := ord.label (s+2*i.val) (by omega)
    have b := ord.label (s+2*i.val+1) (by omega)
    have c := ord.label (s+2*j.val) (by omega)
    have d := ord.label (s+2*j.val+1) (by omega)
    have eq := congrArg ord.rank same
    dsimp [f] at eq
    split_ifs at eq <;> apply Fin.ext <;> omega
  calc
    t = (Finset.univ : Finset (Fin t)).card := by simp
    _ ≤ S.card := Finset.card_le_card_of_injOn f (fun i _ => mem i) (fun _ _ _ _ h => inj h)

theorem cycleSquare {k : Nat} (hk : 3 ≤ k) (K : SimpleGraph (Fin (2*k)))
    (all : ∀ v, Nonempty (Order K v)) :
    ∀ i j a b, i≠j → a≠b → K.Adj i a → K.Adj i b → K.Adj j a → K.Adj j b → False := by
  intro i j a b ij ab ia ib ja jb
  obtain ⟨o⟩ := all i
  have h0 := o.start
  have neq : o.rank i ≠ o.rank j := fun h => ij (o.inj h)
  have diff : o.rank a ≠ o.rank b := fun h => ab (o.inj h)
  have ha := (o.adj _ _).mp ia
  have hb := (o.adj _ _).mp ib
  have hc := (o.adj _ _).mp ja
  have hd := (o.adj _ _).mp jb
  omega

end PEqualNP.Outside.L_meta_17681.Circular
namespace PEqualNP.Outside.L_meta_17681.Circular

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open PEqualNP.Outside.L_meta_17681.Grouped

theorem nonconstantPins {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Fin n) (avoids : ∃ u v, G.Adj u v ∧ u≠p ∧ v≠p)
    (b t : Bool) : ∃ x : Fin n → Bool, x p=b ∧ graphFun G ∅ x=t := by
  let x : Fin n → Bool := fun u => if u=p then b else t
  refine ⟨x,by simp [x],?_⟩
  cases t with
  | true =>
    obtain ⟨u,v,uv,up,vp⟩ := avoids
    exact (graphFun_iff G x).mpr ⟨u,v,uv,by simp_all [x],by simp_all [x]⟩
  | false =>
    by_contra! wrong
    have yes : graphFun G ∅ x = true := by cases h : graphFun G ∅ x <;> simp_all
    obtain ⟨u,v,uv,hu,hv⟩ := (graphFun_iff G x).mp yes
    have up : u=p := by by_contra h; simp_all [x]
    have vp : v=p := by by_contra h; simp_all [x]
    exact uv.ne (up.trans vp.symm)

variable {k : Nat} {G : SimpleGraph (Fin (2*k))} [DecidableRel G.Adj] {p : Fin (2*k)}

theorem zeroArc (ord : Order G p) (hk : 3 ≤ k) : pinPrice G p false (3*k-4) := by
  classical
  intro D ao ev
  let m := 2*k-2
  let H := segment G ord.rank 1 (1+m+1)
  have nd : 1+m+1=2*k := by dsimp [m]; omega
  have start := ord.start
  have alive (u : Fin (2*k)) : 1 ≤ ord.rank u ↔ u≠p := by
    constructor
    · rintro positive rfl; omega
    · intro different
      by_contra! zero
      exact different (ord.inj (by omega))
  have sem (x : Fin (2*k) → Bool) : D.eval (List.ofFn x)=true ↔ hasEdge H x := by
    change circuitFun (2*k) D x=true ↔ _
    rw [ev,graphFun_iff]
    constructor
    · rintro ⟨u,v,uv,xu,xv⟩
      have up : u≠p := by rintro rfl; simp at xu
      have vp : v≠p := by rintro rfl; simp at xv
      have uh := ord.lt u
      have vh := ord.lt v
      exact ⟨u,v,⟨uv,(alive u).mpr up,by omega,(alive v).mpr vp,by omega⟩,
        by simpa [Function.update_of_ne up] using xu,by simpa [Function.update_of_ne vp] using xv⟩
    · rintro ⟨u,v,uv,xu,xv⟩
      exact ⟨u,v,uv.1,by simpa [Function.update_of_ne ((alive _).mp uv.2.1)] using xu,
        by simpa [Function.update_of_ne ((alive _).mp uv.2.2.2.1)] using xv⟩
  have mono : Monotone2 D := by
    intro g hg; exact ⟨ao.1 g hg,(ao.2.2 g hg).le⟩
  have bound := ForestSource (2*k) (k-1) H D (segmentForest ord (by decide))
    (intervalCover ord 1 m (k-1) nd.le (by dsimp [m]; omega)) mono sem
  have edges := intervalCount ord 1 m nd.le
  change H.edgeSet.ncard + (k-1) ≤ D.size + 1 at bound
  change m ≤ H.edgeSet.ncard at edges
  dsimp [m] at edges
  omega

theorem oneArc (ord : Order G p) (hk : 3 ≤ k) : pinPrice G p true (3*k-5) := by
  classical
  intro D ao ev
  let m := 2*k-4
  let H := segment G ord.rank 2 (2+m+1)
  let A := ({ord.atRank 1,ord.atRank (2*k-1)} : Finset (Fin (2*k)))
  have one := ord.label 1 (by omega)
  have last := ord.label (2*k-1) (by omega)
  have start := ord.start
  have al : A.card=2 := by
    have neq : ord.atRank 1 ≠ ord.atRank (2*k-1) := fun h => by have := congrArg ord.rank h; omega
    simp [A,neq]
  have nb (v : Fin (2*k)) : v∈A ↔ G.Adj p v := by
    rw [ord.adj]
    change v∈{ord.atRank 1, ord.atRank (2*k-1)} ↔ _
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (rfl|rfl) <;> omega
    · intro h
      by_cases e : ord.rank v=1
      · exact Or.inl (ord.inj (by omega))
      · exact Or.inr (ord.inj (by omega))
  have nd : 2+m+1=2*k-1 := by dsimp [m]; omega
  have alive (u : Fin (2*k)) : (2 ≤ ord.rank u ∧ ord.rank u<2+m+1) ↔ u≠p ∧ u∉A := by
    have lu := ord.lt u
    change _ ↔ u≠p ∧ u∉{ord.atRank 1,ord.atRank (2*k-1)}
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro h
      refine ⟨fun eq => ?_,fun eq => ?_⟩
      · have := congrArg ord.rank eq; omega
      · rcases eq with eq|eq <;> have := congrArg ord.rank eq <;> omega
    · rintro ⟨up,uA⟩
      have p0 : ord.rank u≠0 := fun e => up (ord.inj (e.trans start.symm))
      have p1 : ord.rank u≠1 := fun e => uA (Or.inl (ord.inj (e.trans one.symm)))
      have ph : ord.rank u≠2*k-1 := fun e => uA (Or.inr (ord.inj (e.trans last.symm)))
      omega
  have remain (i j) : H.Adj i j ↔ G.Adj i j ∧ i≠p ∧ j≠p ∧ i∉A ∧ j∉A := by
    change G.Adj i j ∧ _ ∧ _ ∧ _ ∧ _ ↔ _
    have ai := alive i
    have aj := alive j
    tauto
  have eqF (x : Fin (2*k) → Bool) : graphFun G ∅ x=ForestSource.F G ∅ x := by
    rw [Bool.eq_iff_iff,ForestSource.F_true]
    simp only [graphFun,Bool.or_eq_true,decide_eq_true_eq,Finset.notMem_empty,false_and,exists_false,false_or]
  have bound := positiveForestPrice G H p A nb remain (segmentForest ord (by decide))
    (Finset.card_pos.mp (by omega)) (k-2)
    (intervalCover ord 2 m (k-2) (by omega) (by dsimp [m]; omega)) D ao
    (fun x => (ev x).trans (eqF _))
  have edges := intervalCount ord 2 m (by omega)
  change m ≤ H.edgeSet.ncard at edges
  dsimp [m] at edges
  omega

theorem everyEvenCycle (hk : 3 ≤ k) (rooted : ∀ p, Nonempty (Order G p))
    (C : Circuit) (ao : IsAO2 (2*k) C) (rep : circuitFun (2*k) C=graphFun G ∅) :
    3*k-1 ≤ C.size := by
  classical
  have degree (p : Fin (2*k)) : ∃ a b, a≠b ∧ G.Adj p a ∧ G.Adj p b := by
    obtain ⟨o⟩ := rooted p
    have a := o.label 1 (by omega)
    have b := o.label (2*k-1) (by omega)
    have z := o.start
    refine ⟨o.atRank 1,o.atRank (2*k-1),fun h => ?_,(o.adj _ _).mpr ?_,(o.adj _ _).mpr ?_⟩
    · have := congrArg o.rank h; omega
    · omega
    · omega
  have avoids (p : Fin (2*k)) : ∃ u v, G.Adj u v ∧ u≠p ∧ v≠p := by
    obtain ⟨o⟩ := rooted p
    have a := o.label 1 (by omega)
    have b := o.label 2 (by omega)
    have s := o.start
    refine ⟨o.atRank 1,o.atRank 2,(o.adj _ _).mpr (Or.inl (by omega)),fun h => ?_,fun h => ?_⟩ <;>
      have := congrArg o.rank h <;> omega
  let p : Fin (2*k) := ⟨0,by omega⟩
  obtain ⟨u,v,adj,_,_⟩ := avoids p
  obtain ⟨w,price⟩ := jointPrices G (cycleSquare hk G rooted) ⟨u,v,adj⟩ degree
    (fun q => nonconstantPins G q (avoids q)) (fun _ => 3*k-4) (fun _ => 3*k-5)
    (fun q => (rooted q).elim (fun o => zeroArc o hk)) (fun q => (rooted q).elim (fun o => oneArc o hk))
    C ao rep
  omega

end PEqualNP.Outside.L_meta_17681.Circular

namespace PEqualNP.Outside.L_meta_17681.Circular

def roll (n a u : Nat) : Nat := if a ≤ u then u-a else n-a+u

def unroll (n a u : Nat) : Nat := if a+u<n then a+u else a+u-n

def cyclicNext (n a b : Nat) : Prop := a+1=b ∨ a+1=n ∧ b=0

theorem roll_next {n a u v : Nat} (ha : a<n) (hu : u<n) (hv : v<n) :
    cyclicNext n (roll n a u) (roll n a v) ↔ cyclicNext n u v := by
  unfold roll cyclicNext
  split_ifs <;> omega

theorem rotate {n : Nat} {G : SimpleGraph (Fin n)} {p : Fin n} (o : Order G p) (q : Fin n) :
    Nonempty (Order G q) := by
  let a := o.rank q
  have ha : a<n := o.lt q
  have inv (i : Nat) (h : i<n) : unroll n a (roll n a i)=i ∧ roll n a (unroll n a i)=i :=
    by unfold roll unroll; split_ifs <;> omega
  have ni (i : Nat) (h : i<n) : unroll n a i<n := by unfold unroll; split_ifs <;> omega
  refine ⟨⟨fun u => roll n a (o.rank u),fun i => o.atRank (unroll n a i),?_,?_,?_,?_,?_⟩⟩
  · intro u
    have lt := o.lt u
    dsimp [roll]
    split_ifs <;> omega
  · intro u v eq
    apply o.inj
    exact (inv _ (o.lt u)).1.symm.trans ((congrArg (unroll n a) eq).trans (inv _ (o.lt v)).1)
  · intro i h
    rw [o.label _ (ni i h)]
    exact (inv i h).2
  · simp [a,roll]
  · intro u v
    have f := roll_next ha (o.lt u) (o.lt v)
    have b := roll_next ha (o.lt v) (o.lt u)
    dsimp only [cyclicNext] at f b
    rw [o.adj]
    tauto

theorem next_unique {n i j l : Nat} (hn : i<n) (hj : j<n) (hl : l<n)
    (x : cyclicNext n i j) (y : cyclicNext n i l) : j=l := by unfold cyclicNext at *; omega

theorem prev_unique {n i j l : Nat} (hn : i<n) (hj : j<n) (hl : l<n)
    (x : cyclicNext n j i) (y : cyclicNext n l i) : j=l := by unfold cyclicNext at *; omega

end PEqualNP.Outside.L_meta_17681.Circular
namespace PEqualNP.Outside.L_meta_17681.Circular

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm

theorem boardUpper {k : Nat} (E : Finset (Fin k × Fin k)) {p : Fin (k+k)}
    (o : Order (graph E) p) : E.card ≤ 2*k := by
  classical
  let f (e : Fin k × Fin k) : Fin k × Bool :=
    (e.1,decide (cyclicNext (k+k) (o.rank (leftEnd e)) (o.rank (rightEnd e))))
  have dir (e : Fin k × Fin k) (mem : e∈E) :
      cyclicNext (k+k) (o.rank (leftEnd e)) (o.rank (rightEnd e)) ∨
      cyclicNext (k+k) (o.rank (rightEnd e)) (o.rank (leftEnd e)) := by
    have adj := (adj_graph E (leftEnd e) (rightEnd e)).mpr ⟨e,mem,Or.inl ⟨rfl,rfl⟩⟩
    have turns := (o.adj _ _).mp adj
    unfold cyclicNext
    tauto
  have count : E.card ≤ (Finset.univ : Finset (Fin k × Bool)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro x hx; exact Finset.mem_univ _
    · rintro ⟨i,j⟩ h₁ ⟨i',j'⟩ h₂ eq
      have l : i=i' := congrArg Prod.fst eq
      subst i'
      have decision := congrArg Prod.snd eq
      change decide (cyclicNext (k+k) (o.rank (Fin.castAdd k i)) (o.rank (Fin.natAdd k j))) =
        decide (cyclicNext (k+k) (o.rank (Fin.castAdd k i)) (o.rank (Fin.natAdd k j'))) at decision
      have h1 := dir (i,j) h₁
      have h2 := dir (i,j') h₂
      dsimp only [leftEnd,rightEnd] at h1 h2
      have out : o.rank (Fin.natAdd k j)=o.rank (Fin.natAdd k j') := by
        by_cases before : cyclicNext (k+k) (o.rank (Fin.castAdd k i)) (o.rank (Fin.natAdd k j))
        · have same : cyclicNext (k+k) (o.rank (Fin.castAdd k i)) (o.rank (Fin.natAdd k j')) :=
            of_decide_eq_true ((decide_eq_true before).symm.trans decision).symm
          exact next_unique (o.lt _) (o.lt _) (o.lt _) before same
        · have other : ¬cyclicNext (k+k) (o.rank (Fin.castAdd k i)) (o.rank (Fin.natAdd k j')) := by
            intro yes
            exact before (of_decide_eq_true (decision.trans (decide_eq_true yes)))
          exact prev_unique (o.lt _) (o.lt _) (o.lt _) (h1.resolve_left before) (h2.resolve_left other)
      have eq' := congrArg Fin.val (o.inj out)
      have col : j=j' := Fin.ext (by simpa using eq')
      subst j'
      rfl
  simpa [Nat.mul_comm] using count

theorem circle_row_price {k : Nat} (hk : 3 ≤ k)
    (E : Finset (Fin k × Fin k)) (p : Fin (k+k)) (ord : Order (graph E) p)
    (C : Circuit) (ao : IsAO2 (k+k) C)
    (spec : ∀ x, circuitFun (k+k) C x = decide (∃ e ∈ E, x (Fin.castAdd k e.1)=true ∧ x (Fin.natAdd k e.2)=true)) :
    E.card + k ≤ C.size+1 := by
  classical
  have rep : computes E C := by
    refine ⟨ao,funext fun x => ?_⟩
    rw [spec x]
    apply Bool.eq_iff_iff.mpr
    simp only [ReadTwo.fpl,decide_eq_true_eq]
    exact ⟨fun ⟨⟨i,j⟩,hm,hi,hj⟩ => ⟨i,j,hm,hi,hj⟩,fun ⟨i,j,hm,hi,hj⟩ => ⟨(i,j),hm,hi,hj⟩⟩
  have eq : circuitFun (k+k) C = graphFun (graph E) ∅ := by
    funext x
    rw [congrFun rep.2 x]
    change edgeFun E x = graphFun (graph E) ∅ x
    rw [Bool.eq_iff_iff,edgeTrue,graphFun_iff]
    constructor
    · rintro ⟨a,ha,u,v⟩
      exact ⟨leftEnd a,rightEnd a,(adj_graph _ _ _).mpr ⟨a,ha,Or.inl ⟨rfl,rfl⟩⟩,u,v⟩
    · rintro ⟨u,v,uv,hu,hv⟩
      obtain ⟨a,ha,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := (adj_graph _ _ _).mp uv
      · exact ⟨a,ha,hu,hv⟩
      · exact ⟨a,ha,hv,hu⟩
  have applyLower {n : Nat} (hn : n=2*k) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (roots : ∀ q, Nonempty (Order G q)) (D : Circuit) (ao : IsAO2 n D)
      (ev : circuitFun n D=graphFun G ∅) : 3*k-1 ≤ D.size := by
    subst n
    exact everyEvenCycle (G:=G) hk roots D ao ev
  have lower := applyLower (n:=k+k) (by omega) (graph E) (fun q => rotate ord q) C rep.1 eq
  have edgeCount := boardUpper E ord
  omega

end PEqualNP.Outside.L_meta_17681.Circular
namespace PEqualNP.Outside.L_meta_17681.Puncture

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.TopForm PEqualNP.EdgeOwnership

private def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private lemma foldl_stepW_len (gs : List Gate) (inp : List Bool) :
    (gs.foldl stepW inp).length = inp.length + gs.length := by
  induction gs generalizing inp with
  | nil => simp
  | cons g rest ih =>
    simp [List.foldl, stepW, ih]
    omega

private lemma getD_append_left (l1 l2 : List Bool) (i : ℕ) (hi : i < l1.length) :
    (l1 ++ l2).getD i false = l1.getD i false := by
  simp [List.getD, List.getElem?_append_left hi]

private lemma getD_append_self (l1 : List Bool) (b : Bool) :
    (l1 ++ [b]).getD l1.length false = b := by
  simp [List.getD]

private lemma getD_of_ge (l : List Bool) (i : ℕ) (hi : l.length ≤ i) :
    l.getD i false = false := by
  simp [List.getD, List.getElem?_eq_none hi]

private lemma getD_ofFn {n : ℕ} (z : Fin n → Bool) (i : ℕ) (hi : i < n) :
    (List.ofFn z).getD i false = z ⟨i, hi⟩ := by
  simp [List.getD, hi]

private def wireVal (n : ℕ) (gs : List Gate) (z : Fin n → Bool) (i : ℕ) : Bool :=
  (gs.foldl stepW (List.ofFn z)).getD i false

private lemma wireVal_append_gate_lt (n : ℕ) (gs : List Gate) (g : Gate) (z : Fin n → Bool)
    (i : ℕ) (hi : i < n + gs.length) :
    wireVal n (gs ++ [g]) z i = wireVal n gs z i := by
  unfold wireVal
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : (gs.foldl stepW (List.ofFn z)).length = n + gs.length := by
    rw [foldl_stepW_len, List.length_ofFn]
  exact getD_append_left _ _ i (by omega)

private lemma wireVal_append_gate_self (n : ℕ) (gs : List Gate) (g : Gate) (z : Fin n → Bool) :
    wireVal n (gs ++ [g]) z (n + gs.length) =
      g.op.eval (g.inputs.map (fun i => wireVal n gs z i)) := by
  unfold wireVal
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : (gs.foldl stepW (List.ofFn z)).length = n + gs.length := by
    rw [foldl_stepW_len, List.length_ofFn]
  rw [← hlen]
  exact getD_append_self (gs.foldl stepW (List.ofFn z)) _

private def gateAtL (gs : List Gate) (j : ℕ) : Gate :=
  gs.getD j ⟨GateOp.or, []⟩

private lemma gateAtL_append_lt (gs : List Gate) (g : Gate) (j : ℕ) (hj : j < gs.length) :
    gateAtL (gs ++ [g]) j = gateAtL gs j := by
  simp [gateAtL, List.getD, List.getElem?_append_left hj]

private lemma gateAtL_append_self (gs : List Gate) (g : Gate) :
    gateAtL (gs ++ [g]) gs.length = g := by
  simp [gateAtL, List.getD]

private def Good (x1 x2 : ℕ) (S : Bool → Finset ℕ) (gs : List Gate) : Prop :=
  (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∧
  (∀ j < gs.length, ∀ i ∈ (gateAtL gs j).inputs, i < x1 + x2 + j) ∧
  (∀ b : Bool, ∀ w ∈ S b, w < x1 + x2 + gs.length) ∧
  (∀ b : Bool, ∀ w ∈ S b,
    (w < x1 + x2 ∧ decide (x1 ≤ w) = b) ∨
    ∃ j < gs.length, w = x1 + x2 + j ∧ (gateAtL gs j).op = GateOp.or ∧
      ∀ u ∈ (gateAtL gs j).inputs, u ∈ S b) ∧
  (∀ j < gs.length, (gateAtL gs j).op = GateOp.and →
    ∃ a c : ℕ, ∃ b : Bool, (gateAtL gs j).inputs = [a, c] ∧ a ∈ S b ∧ c ∈ S (!b))

private def S0 (x1 x2 : ℕ) (b : Bool) : Finset ℕ :=
  if b then Finset.Ico x1 (x1 + x2) else Finset.range x1

private lemma good_init (x1 x2 : ℕ) : Good x1 x2 (S0 x1 x2) [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g hg; cases hg
  · intro j hj; simp at hj
  · intro b w hw
    cases b <;> simp [S0] at hw <;> omega
  · intro b w hw
    left
    cases b <;> simp [S0] at hw
    · exact ⟨by omega, by simp [show ¬(x1 ≤ w) by omega]⟩
    · exact ⟨hw.2, by simp [hw.1]⟩
  · intro j hj; simp at hj

private lemma mem_S0_false {x1 x2 : ℕ} (p : Fin x1) : p.1 ∈ S0 x1 x2 false := by
  simp [S0, p.2]

private lemma mem_S0_true {x1 x2 : ℕ} (l : Fin x2) : x1 + l.1 ∈ S0 x1 x2 true := by
  simp [S0]

private lemma good_append_or_side {x1 x2 : ℕ} {S : Bool → Finset ℕ} {gs : List Gate}
    (hG : Good x1 x2 S gs) (b : Bool) {u v : ℕ} (hu : u ∈ S b) (hv : v ∈ S b) :
    let w := x1 + x2 + gs.length
    let S' : Bool → Finset ℕ := fun b' => if b' = b then insert w (S b') else S b'
    Good x1 x2 S' (gs ++ [⟨GateOp.or, [u, v]⟩]) := by
  rcases hG with ⟨hAO, hRB, hLt, hSide, hAnd⟩
  have hu_lt : u < x1 + x2 + gs.length := hLt b u hu
  have hv_lt : v < x1 + x2 + gs.length := hLt b v hv
  dsimp only
  have hSub : ∀ b' : Bool, S b' ⊆ (if b' = b then insert (x1 + x2 + gs.length) (S b') else S b') := by
    intro b'
    by_cases hbb : b' = b
    · simp [hbb]
    · simp [hbb]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact hAO g hg
    · exact ⟨Or.inr rfl, rfl⟩
  · intro j hj i hi
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · rw [gateAtL_append_lt _ _ _ hlt] at hi
      exact hRB j hlt i hi
    · have hjeq : j = gs.length := by omega
      subst hjeq
      rw [gateAtL_append_self] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> omega
  · intro b' w hw
    simp only [List.length_append, List.length_singleton]
    by_cases hbb : b' = b
    · simp only [hbb, ite_true, Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · omega
      · have := hLt b w hw; omega
    · simp only [hbb, ite_false] at hw
      have := hLt b' w hw; omega
  · intro b' w hw
    by_cases hbb : b' = b
    · subst hbb
      simp only [ite_true, Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · right
        refine ⟨gs.length, by simp, rfl, ?_, ?_⟩
        · rw [gateAtL_append_self]
        · rw [gateAtL_append_self]
          intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact hSub b' hu
          · exact hSub b' hv
      · rcases hSide b' w hw with h1 | ⟨j, hj, hweq, hop, hin⟩
        · exact Or.inl h1
        · right
          refine ⟨j, by simp; omega, hweq, ?_, ?_⟩
          · rw [gateAtL_append_lt _ _ _ hj]; exact hop
          · rw [gateAtL_append_lt _ _ _ hj]
            intro t ht
            exact hSub b' (hin t ht)
    · simp only [hbb, ite_false] at hw
      rcases hSide b' w hw with h1 | ⟨j, hj, hweq, hop, hin⟩
      · exact Or.inl h1
      · right
        refine ⟨j, by simp; omega, hweq, ?_, ?_⟩
        · rw [gateAtL_append_lt _ _ _ hj]; exact hop
        · rw [gateAtL_append_lt _ _ _ hj]
          intro t ht
          simp only [hbb, ite_false]
          exact hin t ht
  · intro j hj hop
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · rw [gateAtL_append_lt _ _ _ hlt] at hop ⊢
      rcases hAnd j hlt hop with ⟨a, c, b0, hin, ha, hc⟩
      exact ⟨a, c, b0, hin, hSub b0 ha, hSub (!b0) hc⟩
    · have hjeq : j = gs.length := by omega
      subst hjeq
      rw [gateAtL_append_self] at hop
      cases hop

private lemma good_append_or_top {x1 x2 : ℕ} {S : Bool → Finset ℕ} {gs : List Gate}
    (hG : Good x1 x2 S gs) {u v : ℕ} (hu : u < x1 + x2 + gs.length) (hv : v < x1 + x2 + gs.length) :
    Good x1 x2 S (gs ++ [⟨GateOp.or, [u, v]⟩]) := by
  rcases hG with ⟨hAO, hRB, hLt, hSide, hAnd⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact hAO g hg
    · exact ⟨Or.inr rfl, rfl⟩
  · intro j hj i hi
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · rw [gateAtL_append_lt _ _ _ hlt] at hi
      exact hRB j hlt i hi
    · have hjeq : j = gs.length := by omega
      subst hjeq
      rw [gateAtL_append_self] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> omega
  · intro b w hw
    simp only [List.length_append, List.length_singleton]
    have := hLt b w hw; omega
  · intro b w hw
    rcases hSide b w hw with h1 | ⟨j, hj, hweq, hop, hin⟩
    · exact Or.inl h1
    · right
      refine ⟨j, by simp; omega, hweq, ?_, ?_⟩
      · rw [gateAtL_append_lt _ _ _ hj]; exact hop
      · rw [gateAtL_append_lt _ _ _ hj]; exact hin
  · intro j hj hop
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · rw [gateAtL_append_lt _ _ _ hlt] at hop ⊢
      exact hAnd j hlt hop
    · have hjeq : j = gs.length := by omega
      subst hjeq
      rw [gateAtL_append_self] at hop
      cases hop

private lemma good_append_and {x1 x2 : ℕ} {S : Bool → Finset ℕ} {gs : List Gate}
    (hG : Good x1 x2 S gs) (b : Bool) {a c : ℕ} (ha : a ∈ S b) (hc : c ∈ S (!b)) :
    Good x1 x2 S (gs ++ [⟨GateOp.and, [a, c]⟩]) := by
  rcases hG with ⟨hAO, hRB, hLt, hSide, hAnd⟩
  have ha_lt : a < x1 + x2 + gs.length := hLt b a ha
  have hc_lt : c < x1 + x2 + gs.length := hLt (!b) c hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact hAO g hg
    · exact ⟨Or.inl rfl, rfl⟩
  · intro j hj i hi
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · rw [gateAtL_append_lt _ _ _ hlt] at hi
      exact hRB j hlt i hi
    · have hjeq : j = gs.length := by omega
      subst hjeq
      rw [gateAtL_append_self] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> omega
  · intro b' w hw
    simp only [List.length_append, List.length_singleton]
    have := hLt b' w hw; omega
  · intro b' w hw
    rcases hSide b' w hw with h1 | ⟨j, hj, hweq, hop, hin⟩
    · exact Or.inl h1
    · right
      refine ⟨j, by simp; omega, hweq, ?_, ?_⟩
      · rw [gateAtL_append_lt _ _ _ hj]; exact hop
      · rw [gateAtL_append_lt _ _ _ hj]; exact hin
  · intro j hj hop
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · rw [gateAtL_append_lt _ _ _ hlt] at hop ⊢
      exact hAnd j hlt hop
    · have hjeq : j = gs.length := by omega
      subst hjeq
      rw [gateAtL_append_self]
      exact ⟨a, c, b, rfl, ha, hc⟩

private lemma addOrInSide {x1 x2 : ℕ} (b : Bool) (ws : List ℕ) (hne : ws ≠ []) :
    ∀ (S : Bool → Finset ℕ) (gs : List Gate),
      Good x1 x2 S gs →
      (∀ u ∈ ws, u ∈ S b) →
      ∃ (S' : Bool → Finset ℕ) (gs' : List Gate) (w : ℕ),
        gs'.length = gs.length + (ws.length - 1) ∧
        Good x1 x2 S' gs' ∧
        (∀ b', S b' ⊆ S' b') ∧
        w ∈ S' b ∧
        (∀ z i, i < x1 + x2 + gs.length → wireVal (x1 + x2) gs' z i = wireVal (x1 + x2) gs z i) ∧
        (∀ z, wireVal (x1 + x2) gs' z w = ws.any (fun u => wireVal (x1 + x2) gs z u)) := by
  induction ws with
  | nil => exact absurd rfl hne
  | cons u rest ih =>
    intro S gs hG hws
    cases rest with
    | nil =>
      refine ⟨S, gs, u, by simp, hG, fun _ => Finset.Subset.rfl, hws u (by simp), ?_, ?_⟩
      · intro z i _; rfl
      · intro z; simp
    | cons v rest' =>
      have hne' : v :: rest' ≠ [] := List.cons_ne_nil v rest'
      have hws' : ∀ t ∈ v :: rest', t ∈ S b := fun t ht => hws t (List.mem_cons_of_mem u ht)
      rcases ih hne' S gs hG hws' with ⟨S1, gs1, w1, hlen1, hG1, hSub1, hw1, hPres1, hVal1⟩
      have hu1 : u ∈ S1 b := hSub1 b (hws u (by simp))
      let w := x1 + x2 + gs1.length
      let gs2 := gs1 ++ [⟨GateOp.or, [u, w1]⟩]
      let S2 : Bool → Finset ℕ := fun b' => if b' = b then insert w (S1 b') else S1 b'
      have hG2 : Good x1 x2 S2 gs2 := good_append_or_side hG1 b hu1 hw1
      have hSub2 : ∀ b', S b' ⊆ S2 b' := by
        intro b'
        refine Finset.Subset.trans (hSub1 b') ?_
        by_cases hbb : b' = b
        · simp [S2, hbb]
        · simp [S2, hbb]
      have hw2 : w ∈ S2 b := by simp [S2]
      have hu_lt : u < x1 + x2 + gs.length := hG.2.2.1 b u (hws u (by simp))
      refine ⟨S2, gs2, w, ?_, hG2, hSub2, hw2, ?_, ?_⟩
      · simp [gs2, hlen1]; omega
      · intro z i hi
        have hi1 : i < x1 + x2 + gs1.length := by omega
        rw [wireVal_append_gate_lt _ _ _ _ _ hi1]
        exact hPres1 z i hi
      · intro z
        rw [wireVal_append_gate_self]
        simp only [List.map, GateOp.eval, List.any_cons]
        rw [hPres1 z u hu_lt, hVal1 z]
        simp

private lemma addOrTop {x1 x2 : ℕ} (ws : List ℕ) (hne : ws ≠ []) :
    ∀ (S : Bool → Finset ℕ) (gs : List Gate),
      Good x1 x2 S gs →
      (∀ u ∈ ws, u < x1 + x2 + gs.length) →
      ∃ (gs' : List Gate) (w : ℕ),
        gs'.length = gs.length + (ws.length - 1) ∧
        Good x1 x2 S gs' ∧
        w < x1 + x2 + gs'.length ∧
        (∀ z i, i < x1 + x2 + gs.length → wireVal (x1 + x2) gs' z i = wireVal (x1 + x2) gs z i) ∧
        (∀ z, wireVal (x1 + x2) gs' z w = ws.any (fun u => wireVal (x1 + x2) gs z u)) := by
  induction ws with
  | nil => exact absurd rfl hne
  | cons u rest ih =>
    intro S gs hG hws
    cases rest with
    | nil =>
      refine ⟨gs, u, by simp, hG, hws u (by simp), ?_, ?_⟩
      · intro z i _; rfl
      · intro z; simp
    | cons v rest' =>
      have hne' : v :: rest' ≠ [] := List.cons_ne_nil v rest'
      have hws' : ∀ t ∈ v :: rest', t < x1 + x2 + gs.length :=
        fun t ht => hws t (List.mem_cons_of_mem u ht)
      rcases ih hne' S gs hG hws' with ⟨gs1, w1, hlen1, hG1, hw1, hPres1, hVal1⟩
      have hu_lt : u < x1 + x2 + gs.length := hws u (by simp)
      have hu1 : u < x1 + x2 + gs1.length := by omega
      let w := x1 + x2 + gs1.length
      let gs2 := gs1 ++ [⟨GateOp.or, [u, w1]⟩]
      have hG2 : Good x1 x2 S gs2 := good_append_or_top hG1 hu1 hw1
      refine ⟨gs2, w, ?_, hG2, ?_, ?_, ?_⟩
      · simp [gs2, hlen1]; omega
      · simp [gs2, w]
      · intro z i hi
        have hi1 : i < x1 + x2 + gs1.length := by omega
        rw [wireVal_append_gate_lt _ _ _ _ _ hi1]
        exact hPres1 z i hi
      · intro z
        rw [wireVal_append_gate_self]
        simp only [List.map, GateOp.eval, List.any_cons]
        rw [hPres1 z u hu_lt, hVal1 z]
        simp

private abbrev Star (x1 x2 : ℕ) := (Fin x1 × List (Fin x2)) ⊕ (Fin x2 × List (Fin x1))

private def starSize {x1 x2 : ℕ} : Star x1 x2 → ℕ
  | Sum.inl (_, ls) => ls.length
  | Sum.inr (_, ps) => ps.length

private def starEval {x1 x2 : ℕ} (z : Fin (x1 + x2) → Bool) : Star x1 x2 → Bool
  | Sum.inl (p, ls) => z (Fin.castAdd x2 p) && ls.any (fun l => z (Fin.natAdd x1 l))
  | Sum.inr (l, ps) => ps.any (fun p => z (Fin.castAdd x2 p)) && z (Fin.natAdd x1 l)

private lemma wireVal_input_left {x1 x2 : ℕ} (gs : List Gate) (z : Fin (x1 + x2) → Bool)
    (p : Fin x1) :
    wireVal (x1 + x2) gs z p.1 = z (Fin.castAdd x2 p) := by
  induction gs using List.reverseRecOn with
  | nil =>
    unfold wireVal
    simp only [List.foldl_nil]
    have hlt : p.1 < x1 + x2 := by omega
    rw [getD_ofFn z p.1 hlt]
    rfl
  | append_singleton gs g ih =>
    rw [wireVal_append_gate_lt _ _ _ _ _ (by omega)]
    exact ih

private lemma wireVal_input_right {x1 x2 : ℕ} (gs : List Gate) (z : Fin (x1 + x2) → Bool)
    (l : Fin x2) :
    wireVal (x1 + x2) gs z (x1 + l.1) = z (Fin.natAdd x1 l) := by
  induction gs using List.reverseRecOn with
  | nil =>
    unfold wireVal
    simp only [List.foldl_nil]
    have hlt : x1 + l.1 < x1 + x2 := by omega
    rw [getD_ofFn z (x1 + l.1) hlt]
    rfl
  | append_singleton gs g ih =>
    rw [wireVal_append_gate_lt _ _ _ _ _ (by omega)]
    exact ih

private lemma addStar {x1 x2 : ℕ} (st : Star x1 x2) (hpos : 0 < starSize st)
    (S : Bool → Finset ℕ) (gs : List Gate)
    (hG : Good x1 x2 S gs) (hBase : ∀ b, S0 x1 x2 b ⊆ S b) :
    ∃ (S' : Bool → Finset ℕ) (gs' : List Gate) (w : ℕ),
      gs'.length = gs.length + starSize st ∧
      Good x1 x2 S' gs' ∧
      (∀ b, S b ⊆ S' b) ∧
      w < x1 + x2 + gs'.length ∧
      (∀ z i, i < x1 + x2 + gs.length → wireVal (x1 + x2) gs' z i = wireVal (x1 + x2) gs z i) ∧
      (∀ z, wireVal (x1 + x2) gs' z w = starEval z st) := by
  cases st with
  | inl pl =>
    rcases pl with ⟨p, ls⟩
    have hne_ls : ls ≠ [] := by
      intro h; simp [starSize, h] at hpos
    let ws : List ℕ := ls.map (fun l => x1 + l.1)
    have hne_ws : ws ≠ [] := by
      simp [ws, hne_ls]
    have hws_mem : ∀ u ∈ ws, u ∈ S true := by
      intro u hu
      simp only [ws, List.mem_map] at hu
      rcases hu with ⟨l, _, rfl⟩
      exact hBase true (mem_S0_true l)
    rcases addOrInSide true ws hne_ws S gs hG hws_mem with
      ⟨S1, gs1, wL, hlen1, hG1, hSub1, hwL, hPres1, hVal1⟩
    have hp1 : p.1 ∈ S1 false := hSub1 false (hBase false (mem_S0_false p))
    let w := x1 + x2 + gs1.length
    let gs2 := gs1 ++ [⟨GateOp.and, [p.1, wL]⟩]
    have hG2 : Good x1 x2 S1 gs2 := good_append_and hG1 false hp1 hwL
    refine ⟨S1, gs2, w, ?_, hG2, hSub1, ?_, ?_, ?_⟩
    · simp only [gs2, List.length_append, List.length_singleton, hlen1, ws, List.length_map,
        starSize]
      have : 0 < ls.length := by simpa [starSize] using hpos
      omega
    · simp [gs2, w]
    · intro z i hi
      have hi1 : i < x1 + x2 + gs1.length := by omega
      rw [wireVal_append_gate_lt _ _ _ _ _ hi1]
      exact hPres1 z i hi
    · intro z
      rw [wireVal_append_gate_self]
      simp only [List.map, GateOp.eval, starEval]
      rw [wireVal_input_left, hVal1 z]
      simp only [ws, List.any_map]
      have hfn : (fun l : Fin x2 => wireVal (x1 + x2) gs z (x1 + l.1)) =
          (fun l : Fin x2 => z (Fin.natAdd x1 l)) := by
        funext l
        exact wireVal_input_right gs z l
      simp [Function.comp_def, hfn]
  | inr lp =>
    rcases lp with ⟨l, ps⟩
    have hne_ps : ps ≠ [] := by
      intro h; simp [starSize, h] at hpos
    let ws : List ℕ := ps.map (fun p => p.1)
    have hne_ws : ws ≠ [] := by
      simp [ws, hne_ps]
    have hws_mem : ∀ u ∈ ws, u ∈ S false := by
      intro u hu
      simp only [ws, List.mem_map] at hu
      rcases hu with ⟨p, _, rfl⟩
      exact hBase false (mem_S0_false p)
    rcases addOrInSide false ws hne_ws S gs hG hws_mem with
      ⟨S1, gs1, wP, hlen1, hG1, hSub1, hwP, hPres1, hVal1⟩
    have hl1 : x1 + l.1 ∈ S1 true := hSub1 true (hBase true (mem_S0_true l))
    let w := x1 + x2 + gs1.length
    let gs2 := gs1 ++ [⟨GateOp.and, [wP, x1 + l.1]⟩]
    have hG2 : Good x1 x2 S1 gs2 := good_append_and hG1 false hwP hl1
    refine ⟨S1, gs2, w, ?_, hG2, hSub1, ?_, ?_, ?_⟩
    · simp only [gs2, List.length_append, List.length_singleton, hlen1, ws, List.length_map,
        starSize]
      have : 0 < ps.length := by simpa [starSize] using hpos
      omega
    · simp [gs2, w]
    · intro z i hi
      have hi1 : i < x1 + x2 + gs1.length := by omega
      rw [wireVal_append_gate_lt _ _ _ _ _ hi1]
      exact hPres1 z i hi
    · intro z
      rw [wireVal_append_gate_self]
      simp only [List.map, GateOp.eval, starEval]
      rw [wireVal_input_right, hVal1 z]
      simp only [ws, List.any_map]
      have hfn : (fun p : Fin x1 => wireVal (x1 + x2) gs z p.1) =
          (fun p : Fin x1 => z (Fin.castAdd x2 p)) := by
        funext p
        exact wireVal_input_left gs z p
      simp [Function.comp_def, hfn]

private lemma addStars {x1 x2 : ℕ} (stars : List (Star x1 x2))
    (hpos : ∀ st ∈ stars, 0 < starSize st) :
    ∀ (S : Bool → Finset ℕ) (gs : List Gate),
      Good x1 x2 S gs →
      (∀ b, S0 x1 x2 b ⊆ S b) →
      ∃ (S' : Bool → Finset ℕ) (gs' : List Gate) (ws : List ℕ),
        gs'.length = gs.length + (stars.map starSize).sum ∧
        ws.length = stars.length ∧
        Good x1 x2 S' gs' ∧
        (∀ w ∈ ws, w < x1 + x2 + gs'.length) ∧
        (∀ z i, i < x1 + x2 + gs.length → wireVal (x1 + x2) gs' z i = wireVal (x1 + x2) gs z i) ∧
        (∀ z, ws.any (fun w => wireVal (x1 + x2) gs' z w) = stars.any (fun st => starEval z st)) := by
  induction stars with
  | nil =>
    intro S gs hG _
    refine ⟨S, gs, [], by simp, rfl, hG, by simp, ?_, ?_⟩
    · intro z i _; rfl
    · intro z; simp
  | cons st rest ih =>
    intro S gs hG hBase
    rcases addStar st (hpos st (by simp)) S gs hG hBase with
      ⟨S1, gs1, w1, hlen1, hG1, hSub1, hw1, hPres1, hVal1⟩
    have hBase1 : ∀ b, S0 x1 x2 b ⊆ S1 b := fun b => Finset.Subset.trans (hBase b) (hSub1 b)
    have hpos_rest : ∀ s ∈ rest, 0 < starSize s := fun s hs => hpos s (List.mem_cons_of_mem st hs)
    rcases ih hpos_rest S1 gs1 hG1 hBase1 with
      ⟨S2, gs2, ws2, hlen2, hwslen2, hG2, hws2_lt, hPres2, hVal2⟩
    refine ⟨S2, gs2, w1 :: ws2, ?_, ?_, hG2, ?_, ?_, ?_⟩
    · simp [hlen2, hlen1, Nat.add_assoc]
    · simp [hwslen2]
    · intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · omega
      · exact hws2_lt w hw
    · intro z i hi
      have hi1 : i < x1 + x2 + gs1.length := by omega
      rw [hPres2 z i hi1]
      exact hPres1 z i hi
    · intro z
      simp only [List.any_cons]
      rw [hPres2 z w1 hw1, hVal1 z, hVal2 z]

private lemma circuit_from_good {x1 x2 : ℕ} (S : Bool → Finset ℕ) (gs : List Gate) (out : ℕ)
    (hG : Good x1 x2 S gs) :
    let C : Circuit := ⟨gs, out⟩
    IsAO2 (x1 + x2) C ∧
    (∀ b : Bool, ∀ w ∈ S b,
      (w < x1 + x2 ∧ decide (x1 ≤ w) = b) ∨
      ∃ j < C.size, w = x1 + x2 + j ∧ (gateAt C j).op = GateOp.or ∧
        ∀ u ∈ (gateAt C j).inputs, u ∈ S b) ∧
    (∀ j < C.size, (gateAt C j).op = GateOp.and →
      ∃ a c : ℕ, ∃ b : Bool, (gateAt C j).inputs = [a, c] ∧ a ∈ S b ∧ c ∈ S (!b)) := by
  rcases hG with ⟨hAO, hRB, _, hSide, hAnd⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro g hg; exact (hAO g hg).1
  · intro j hj i hi; exact hRB j hj i hi
  · intro g hg; exact (hAO g hg).2
  · intro b w hw; exact hSide b w hw
  · intro j hj hop; exact hAnd j hj hop

end PEqualNP.Outside.L_meta_17681.Puncture

open PEqualNP.Outside.L_meta_17681.Puncture in
theorem PEqualNP.Outside.L_meta_17681.Puncture.stars :
    ∀ (x1 x2 : ℕ) (x3 : Finset (Fin x1 × Fin x2)) (x4 : Finset (Fin x1)) (x5 : Finset (Fin x2)),
      (∀ x6 ∈ x3, x6.1 ∈ x4 ∨ x6.2 ∈ x5) →
        ∃ (x7 : PEqualNP.CircuitLowerBounds.Circuit) (x8 : Bool → Finset ℕ),
          PEqualNP.TopForm.IsAO2 (x1 + x2) x7 ∧
            x7.size ≤ x3.card + x4.card + x5.card - (1 : ℕ) ∧
              (∀ (x9 : Fin (x1 + x2) → Bool),
                PEqualNP.MetaComplexity.circuitFun (x1 + x2) x7 x9 =
                  Decidable.decide
                    (∃ (x10 : Fin x1) (x11 : Fin x2),
                      (x10, x11) ∈ x3 ∧
                        x9 (Fin.castAdd x2 x10) = Bool.true ∧
                          x9 (Fin.natAdd x1 x11) = Bool.true)) ∧
                have x9 : ℕ → PEqualNP.CircuitLowerBounds.Gate :=
                  PEqualNP.MetaComplexity.NestedCover.gateAt x7;
                (∀ (x10 : Bool), ∀ x11 ∈ x8 x10,
                  x11 < x1 + x2 ∧ Decidable.decide (x1 ≤ x11) = x10 ∨
                    ∃ x13 < x7.size,
                      x11 = x1 + x2 + x13 ∧
                        (x9 x13).op = PEqualNP.CircuitLowerBounds.GateOp.or ∧
                          ∀ x14 ∈ (x9 x13).inputs, x14 ∈ x8 x10) ∧
                  ∀ x10 < x7.size,
                    (x9 x10).op = PEqualNP.CircuitLowerBounds.GateOp.and →
                      ∃ (x13 : ℕ) (x14 : ℕ) (x15 : Bool),
                        (x9 x10).inputs = [x13, x14] ∧ x13 ∈ x8 x15 ∧ x14 ∈ x8 !x15 := by
  intro x1 x2 E A B hcov
  by_cases hE : E = ∅
  · subst hE
    refine ⟨⟨[], x1 + x2⟩, fun _ => ∅, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro g hg; cases hg
      · intro j hj; simp at hj
      · intro g hg; cases hg
    · simp [PEqualNP.CircuitLowerBounds.Circuit.size]
    · intro z
      simp only [PEqualNP.MetaComplexity.circuitFun, PEqualNP.CircuitLowerBounds.Circuit.eval,
        PEqualNP.CircuitLowerBounds.Circuit.wires, List.foldl_nil, Finset.notMem_empty,
        false_and, exists_false, decide_false]
      exact getD_of_ge (List.ofFn z) (x1 + x2) (by simp)
    · intro b w hw; simp at hw
    · intro j hj; simp [PEqualNP.CircuitLowerBounds.Circuit.size] at hj
  · have hE_ne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
    let NA : Fin x1 → Finset (Fin x2) := fun p => Finset.univ.filter (fun l => (p, l) ∈ E)
    let NB : Fin x2 → Finset (Fin x1) := fun l => Finset.univ.filter (fun p => (p, l) ∈ E ∧ p ∉ A)
    let A' : Finset (Fin x1) := A.filter (fun p => (NA p).Nonempty)
    let B' : Finset (Fin x2) := B.filter (fun l => (NB l).Nonempty)
    let starsA : List (Star x1 x2) := A'.toList.map (fun p => Sum.inl (p, (NA p).toList))
    let starsB : List (Star x1 x2) := B'.toList.map (fun l => Sum.inr (l, (NB l).toList))
    let stars : List (Star x1 x2) := starsA ++ starsB
    have hpos : ∀ st ∈ stars, 0 < starSize st := by
      intro st hst
      simp only [stars, starsA, starsB, List.mem_append, List.mem_map, Finset.mem_toList] at hst
      rcases hst with ⟨p, hp, rfl⟩ | ⟨l, hl, rfl⟩
      · simp only [starSize, Finset.length_toList]
        exact Finset.card_pos.mpr (Finset.mem_filter.mp hp).2
      · simp only [starSize, Finset.length_toList]
        exact Finset.card_pos.mpr (Finset.mem_filter.mp hl).2
    have hsumA : (starsA.map starSize).sum = ∑ p ∈ A', (NA p).card := by
      have h1 : (starsA.map starSize) = A'.toList.map (fun p => (NA p).card) := by
        simp [starsA, starSize, Function.comp_def]
      rw [h1, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    have hsumB : (starsB.map starSize).sum = ∑ l ∈ B', (NB l).card := by
      have h1 : (starsB.map starSize) = B'.toList.map (fun l => (NB l).card) := by
        simp [starsB, starSize, Function.comp_def]
      rw [h1, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    have hcardE : (∑ p ∈ A', (NA p).card) + (∑ l ∈ B', (NB l).card) = E.card := by
      let EA : Finset (Fin x1 × Fin x2) := A'.biUnion (fun p => (NA p).image (fun l => (p, l)))
      let EB : Finset (Fin x1 × Fin x2) := B'.biUnion (fun l => (NB l).image (fun p => (p, l)))
      have hEA_card : EA.card = ∑ p ∈ A', (NA p).card := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl ?_
          intro p _
          exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
        · intro p1 _ p2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro e he1 he2
          simp only [Finset.mem_image] at he1 he2
          rcases he1 with ⟨l1, _, rfl⟩
          rcases he2 with ⟨l2, _, heq⟩
          exact hne (Prod.mk.inj heq).1.symm
      have hEB_card : EB.card = ∑ l ∈ B', (NB l).card := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl ?_
          intro l _
          exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
        · intro l1 _ l2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro e he1 he2
          simp only [Finset.mem_image] at he1 he2
          rcases he1 with ⟨p1, _, rfl⟩
          rcases he2 with ⟨p2, _, heq⟩
          exact hne (Prod.mk.inj heq).2.symm
      have hdisj : Disjoint EA EB := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [EA, EB, Finset.mem_biUnion, Finset.mem_image] at he1 he2
        rcases he1 with ⟨p1, hp1, l1, _, rfl⟩
        rcases he2 with ⟨l2, _, p2, hp2, heq⟩
        have hp_eq : p2 = p1 := (Prod.mk.inj heq).1
        subst hp_eq
        have hp1A : p2 ∈ A := (Finset.mem_filter.mp hp1).1
        have hp2nA : p2 ∉ A := (Finset.mem_filter.mp hp2).2.2
        exact hp2nA hp1A
      have hunion : EA ∪ EB = E := by
        ext ⟨p, l⟩
        simp only [EA, EB, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro (⟨p1, _, l1, hl1, heq⟩ | ⟨l1, _, p1, hp1, heq⟩)
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact (Finset.mem_filter.mp hl1).2
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact (Finset.mem_filter.mp hp1).2.1
        · intro hpl
          by_cases hpA : p ∈ A
          · left
            refine ⟨p, Finset.mem_filter.mpr ⟨hpA, ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hpl⟩⟩⟩,
              l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hpl⟩, rfl⟩
          · right
            have hlB : l ∈ B := (hcov (p, l) hpl).resolve_left hpA
            refine ⟨l, Finset.mem_filter.mpr ⟨hlB, ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpl, hpA⟩⟩⟩,
              p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpl, hpA⟩, rfl⟩
      rw [← hEA_card, ← hEB_card, ← Finset.card_union_of_disjoint hdisj, hunion]
    have hsum_stars : (stars.map starSize).sum = E.card := by
      simp only [stars, List.map_append, List.sum_append, hsumA, hsumB, hcardE]
    have hstars_len : stars.length = A'.card + B'.card := by
      simp [stars, starsA, starsB]
    have hstars_ne : stars ≠ [] := by
      intro hnil
      have h0 : E.card = 0 := by
        rw [← hsum_stars, hnil]; rfl
      exact (Finset.card_pos.mpr hE_ne).ne' h0
    rcases addStars stars hpos (S0 x1 x2) [] (good_init x1 x2) (fun _ => Finset.Subset.rfl) with
      ⟨S1, gs1, ws1, hlen1, hwslen1, hG1, hws1_lt, _, hVal1⟩
    have hws1_ne : ws1 ≠ [] := by
      intro hnil
      apply hstars_ne
      apply List.eq_nil_of_length_eq_zero
      rw [← hwslen1, hnil]
      rfl
    rcases addOrTop ws1 hws1_ne S1 gs1 hG1 hws1_lt with
      ⟨gs2, wOut, hlen2, hG2, _, hPres2, hVal2⟩
    let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨gs2, wOut⟩
    have hC := circuit_from_good S1 gs2 wOut hG2
    refine ⟨C, S1, hC.1, ?_, ?_, hC.2.1, hC.2.2⟩
    · have hA' : A'.card ≤ A.card := Finset.card_filter_le _ _
      have hB' : B'.card ≤ B.card := Finset.card_filter_le _ _
      have hk_pos : 1 ≤ ws1.length := by
        cases ws1 with
        | nil => exact absurd rfl hws1_ne
        | cons _ _ => simp
      simp only [C, PEqualNP.CircuitLowerBounds.Circuit.size, hlen2, hlen1, List.length_nil,
        Nat.zero_add, hsum_stars, hwslen1, hstars_len]
      omega
    · intro z
      have hcf : PEqualNP.MetaComplexity.circuitFun (x1 + x2) C z = wireVal (x1 + x2) gs2 z wOut := rfl
      rw [hcf, hVal2 z, hVal1 z]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨st, hst, hst_eval⟩
        simp only [stars, starsA, starsB, List.mem_append, List.mem_map, Finset.mem_toList] at hst
        rcases hst with ⟨p, _, rfl⟩ | ⟨l, _, rfl⟩
        · simp only [starEval, Bool.and_eq_true, List.any_eq_true, Finset.mem_toList] at hst_eval
          rcases hst_eval with ⟨hzp, l, hl, hzl⟩
          exact ⟨p, l, (Finset.mem_filter.mp hl).2, hzp, hzl⟩
        · simp only [starEval, Bool.and_eq_true, List.any_eq_true, Finset.mem_toList] at hst_eval
          rcases hst_eval with ⟨⟨p, hp, hzp⟩, hzl⟩
          exact ⟨p, l, (Finset.mem_filter.mp hp).2.1, hzp, hzl⟩
      · rintro ⟨p, l, hpl, hzp, hzl⟩
        by_cases hpA : p ∈ A
        · refine ⟨Sum.inl (p, (NA p).toList), ?_, ?_⟩
          · simp only [stars, starsA, List.mem_append, List.mem_map, Finset.mem_toList]
            left
            exact ⟨p, Finset.mem_filter.mpr ⟨hpA, ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hpl⟩⟩⟩, rfl⟩
          · simp only [starEval, Bool.and_eq_true, List.any_eq_true, Finset.mem_toList]
            exact ⟨hzp, l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hpl⟩, hzl⟩
        · have hlB : l ∈ B := (hcov (p, l) hpl).resolve_left hpA
          refine ⟨Sum.inr (l, (NB l).toList), ?_, ?_⟩
          · simp only [stars, starsB, List.mem_append, List.mem_map, Finset.mem_toList]
            right
            exact ⟨l, Finset.mem_filter.mpr ⟨hlB, ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpl, hpA⟩⟩⟩, rfl⟩
          · simp only [starEval, Bool.and_eq_true, List.any_eq_true, Finset.mem_toList]
            exact ⟨⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpl, hpA⟩, hzp⟩, hzl⟩

/- The star construction above follows L-meta-2874. The matching and cover
   construction below follows the Hall argument of R-meta-2685-41. -/

namespace PEqualNP.Outside.L_meta_17681
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
abbrev inc {n m : ℕ} (u : Fin (n+m)) (e : Fin n × Fin m) :=
  Fin.castAdd m e.1 = u ∨ Fin.natAdd n e.2 = u
def board {n m : ℕ} (E : Finset (Fin n × Fin m)) (x : Fin (n+m) → Bool) :=
  decide (∃ e ∈ E, x (Fin.castAdd m e.1)=true ∧ x (Fin.natAdd n e.2)=true)
def paid {n m : ℕ} (E : Finset (Fin n × Fin m)) (C : Circuit) : Prop :=
  ∃ v : Fin (n+m), (E.filter (inc v)).Nonempty ∧ ∃ D : Circuit, Monotone2 D ∧
    circuitFun (n+m) D = board (E.filter (fun e => ¬ inc v e)) ∧
    D.size + (E.filter (inc v)).card + 1 ≤ C.size

theorem cover_peel {n m : ℕ} (E : Finset (Fin n × Fin m)) (C : Circuit)
    (A : Finset (Fin n)) (B : Finset (Fin m)) (covers : ∀ e ∈ E, e.1∈A ∨ e.2∈B)
    (budget : E.card+A.card+B.card ≤ C.size+1)
    (leaf : ∃ u, (E.filter (inc u)).card=1)
    (rem : ∀ v, (E.filter (fun e => ¬ inc v e)).Nonempty) : paid E C := by
  classical
  obtain ⟨u,hu⟩ := leaf
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp hu
  have em : e ∈ E.filter (inc u) := he ▸ Finset.mem_singleton_self e
  obtain ⟨ein,touch⟩ := Finset.mem_filter.mp em
  have unique (f) (hf : f∈E) (uf : inc u f) : f=e := by
    have member := Finset.mem_filter.mpr ⟨hf,uf⟩
    exact Finset.mem_singleton.mp (he ▸ member)
  have hub : ∃ v : Fin (n+m), inc v e ∧ ∀ f∈E, ¬ inc v f → f.1≠e.1 ∧ f.2≠e.2 := by
    rcases touch with le|ri
    · refine ⟨Fin.natAdd n e.2,Or.inr rfl,?_⟩
      intro f hf away
      constructor
      · intro eq
        have ident := unique f hf (Or.inl ((congrArg (Fin.castAdd m) eq).trans le))
        exact away (Or.inr (congrArg (fun z : Fin n × Fin m => Fin.natAdd n z.2) ident))
      · exact fun eq => away (Or.inr (congrArg (Fin.natAdd n) eq))
    · refine ⟨Fin.castAdd m e.1,Or.inl rfl,?_⟩
      intro f hf away
      constructor
      · exact fun eq => away (Or.inl (congrArg (Fin.castAdd m) eq))
      · intro eq
        have ident := unique f hf (Or.inr ((congrArg (Fin.natAdd n) eq).trans ri))
        exact away (Or.inl (congrArg (fun z : Fin n × Fin m => Fin.castAdd m z.1) ident))
  obtain ⟨v,ev,iso⟩ := hub
  let R := E.filter (fun f => ¬ inc v f)
  have rcov : ∃ (P : Finset (Fin n)) (Q : Finset (Fin m)),
      (∀ f∈R, f.1∈P ∨ f.2∈Q) ∧ P.card+Q.card+1≤A.card+B.card := by
    rcases covers e ein with p|q
    · refine ⟨A.erase e.1,B,?_,?_⟩
      · intro f hf
        obtain ⟨mem,away⟩ := Finset.mem_filter.mp hf
        exact (covers f mem).imp (fun x => Finset.mem_erase.mpr ⟨(iso f mem away).1,x⟩) id
      · have := Finset.card_erase_add_one p
        omega
    · refine ⟨A,B.erase e.2,?_,?_⟩
      · intro f hf
        obtain ⟨mem,away⟩ := Finset.mem_filter.mp hf
        exact (covers f mem).imp id (fun x => Finset.mem_erase.mpr ⟨(iso f mem away).2,x⟩)
      · have := Finset.card_erase_add_one q
        omega
  obtain ⟨P,Q,cover,less⟩ := rcov
  obtain ⟨D,_,ao,size,sem,_⟩ := PEqualNP.Outside.L_meta_17681.Puncture.stars n m R P Q cover
  have partition : (E.filter (inc v)).card+R.card=E.card := by
    have disj : Disjoint (E.filter (inc v)) R := by
      rw [Finset.disjoint_left]
      exact fun f h k => (Finset.mem_filter.mp k).2 (Finset.mem_filter.mp h).2
    have uni : E.filter (inc v) ∪ R=E := by
      ext f
      simp only [R,Finset.mem_union,Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint disj,uni]
  have pos : 0<R.card := Finset.card_pos.mpr (rem v)
  refine ⟨v,⟨e,Finset.mem_filter.mpr ⟨ein,ev⟩⟩,D,fun g hg => ⟨ao.1 g hg,(ao.2.2 g hg).le⟩,?_,by omega⟩
  funext x
  rw [sem x]
  unfold board
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨i,j,mem,hi,hj⟩
    exact ⟨(i,j),mem,hi,hj⟩
  · rintro ⟨⟨i,j⟩,mem,hi,hj⟩
    exact ⟨i,j,mem,hi,hj⟩
end PEqualNP.Outside.L_meta_17681
namespace PEqualNP.Outside.L_meta_17681
namespace GridCircuit
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
def Good (base : ℕ) (gs : List Gate) := ∀ j (hj : j<gs.length),
  (gs[j].op = .and ∨ gs[j].op = .or) ∧ gs[j].inputs.length = 2 ∧ ∀ i ∈ gs[j].inputs, i < base+j
theorem good_iff (n) (C : Circuit) : Good n C.gates ↔ IsAO2 n C := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro g hg; obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hg; exact (h j hj).1
    · intro j hj k hk
      have eq : gateAt C j = C.gates[j] := by simp [gateAt,List.getD,hj]
      exact (h j hj).2.2 k (eq ▸ hk)
    · intro g hg; obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hg; exact (h j hj).2.1
  · rintro ⟨hm,hb,ha⟩ j hj
    have eq : gateAt C j = C.gates[j] := by simp [gateAt,List.getD,hj]
    exact ⟨hm _ (List.getElem_mem hj),ha _ (List.getElem_mem hj),fun k hk => hb j hj k (eq ▸ hk)⟩

theorem good_append {n} {a b : List Gate} (ha : Good n a) (hb : Good (n+a.length) b) : Good n (a++b) := by
  intro j hj
  by_cases h : j<a.length
  · simpa only [List.getElem_append_left h] using ha j h
  · have hy : j-a.length < b.length := by simp at hj; omega
    have h1 := hb (j-a.length) hy
    rw [show n+a.length+(j-a.length)=n+j by omega] at h1
    simpa only [List.getElem_append_right (by omega : a.length≤j)] using h1

def name {n m} (f : Fin n → Fin m) (base i : ℕ) :=
  if hi : i<n then (f ⟨i,hi⟩).val else base+(i-n)
def renameG {n m} (f : Fin n → Fin m) (base : ℕ) (g : Gate) : Gate :=
  ⟨g.op,g.inputs.map (name f base)⟩
theorem name_lt {n m} (f : Fin n → Fin m) {base j i : ℕ} (hb : m≤base) (hi : i<n+j) :
    name f base i < base+j := by
  unfold name
  split
  next h => have := (f ⟨i,h⟩).isLt; omega
  next => omega

theorem good_rename {n m base gs} (f : Fin n → Fin m) (hb : m≤base) (h : Good n gs) :
    Good base (gs.map (renameG f base)) := by
  intro j hj
  have hj' : j<gs.length := by simpa using hj
  simp only [List.getElem_map,renameG,List.length_map]
  obtain ⟨ho,hl,hi⟩ := h j hj'
  refine ⟨ho,hl,?_⟩
  intro k hk
  obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hk
  exact name_lt f hb (hi i hi')

def step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def run (gs : List Gate) (w : List Bool) := gs.foldl step w
theorem len (gs : List Gate) (w : List Bool) : (run gs w).length = w.length+gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (step w g)).length = _
    rw [ih]; simp [step]; omega
theorem old (gs : List Gate) (w : List Bool) (k : ℕ) (hk : k<w.length) : (run gs w).getD k false = w.getD k false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (step w g)).getD k false = _
    rw [ih (step w g) (by simp [step]; omega)]
    exact List.getD_append _ _ _ _ hk

theorem lookup {n m} (f : Fin n → Fin m) (W : List Bool) (hw : m ≤ W.length)
    (x : Fin n → Bool) (ag : ∀ p, W.getD (f p).val false = x p) (z : List Bool) (i : Nat) :
    (W++z).getD (name f W.length i) false = (List.ofFn x++z).getD i false := by
  unfold name
  split
  next hi =>
    rw [List.getD_append _ _ _ _ (by have := (f ⟨i,hi⟩).isLt; omega),List.getD_append _ _ _ _ (by simpa)]
    simpa [List.getD,hi] using ag ⟨i,hi⟩
  next hi =>
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega : W.length ≤ W.length+(i-n)),
      List.getElem?_append_right (by simp;omega : (List.ofFn x).length ≤ i),List.length_ofFn,Nat.add_sub_cancel_left]

theorem sim {n m} (f : Fin n → Fin m) (W : List Bool) (hw : m≤W.length)
    (x : Fin n → Bool) (ag : ∀ p, W.getD (f p).val false = x p) (gs : List Gate) (z : List Bool) :
    ∃ endBits, run gs (List.ofFn x ++ z) = List.ofFn x ++ endBits ∧
      run (gs.map (renameG f W.length)) (W++z) = W++endBits := by
  induction gs generalizing z with
  | nil => exact ⟨z,rfl,rfl⟩
  | cons g gs ih =>
    let bit := g.op.eval (g.inputs.map fun i => (List.ofFn x ++ z).getD i false)
    obtain ⟨t,h1,h2⟩ := ih (z++[bit])
    refine ⟨t,?_,?_⟩
    · simpa [run,step,bit,List.append_assoc] using h1
    · have hstep : step (W++z) (renameG f W.length g) = W++(z++[bit]) := by
        simp only [step,renameG,List.map_map,Function.comp_def,lookup f W hw x ag,List.append_assoc,bit]
      change run _ (step (W++z) (renameG f W.length g)) = _
      rw [hstep];exact h2

theorem copy_val {n m} (f : Fin n → Fin m) (W : List Bool) (hw : m≤W.length)
    (x : Fin n → Bool) (ag : ∀ p, W.getD (f p).val false = x p) (C : Circuit) :
    (run (C.gates.map (renameG f W.length)) W).getD (name f W.length C.output) false = circuitFun n C x := by
  obtain ⟨z,h1,h2⟩ := sim f W hw x ag C.gates []
  simp only [List.append_nil] at h1 h2
  change _ = (run C.gates (List.ofFn x)).getD C.output false
  rw [h1,h2,lookup _ _ hw x ag]

def Gadget {n} (f : (Fin n → Bool) → Bool) (k : ℕ) := ∃ C : Circuit, IsAO2 n C ∧
  C.output < n + C.gates.length ∧ C.size = k ∧ circuitFun n C = f

theorem output_valid {n} (C : Circuit) (yes : ∃ x, circuitFun n C x = true) :
    C.output<n+C.gates.length := by
  by_contra! h
  obtain ⟨x,hx⟩ := yes
  change (run C.gates (List.ofFn x)).getD C.output false = true at hx
  rw [List.getD_eq_default _ _ (by simpa [len] using h)] at hx;contradiction

theorem relabel {n m} (C : Circuit) (ok : IsAO2 n C) (valid : C.output<n+C.gates.length)
    (f : Fin n → Fin m) :
    Gadget (fun x => circuitFun n C (x ∘ f)) C.size := by
  let D : Circuit := ⟨C.gates.map (renameG f m),name f m C.output⟩
  refine ⟨D,(good_iff m D).mp (good_rename f le_rfl ((good_iff n C).mpr ok)),?_,?_,?_⟩
  · simpa only [D,List.length_map] using name_lt f le_rfl valid
  · simp [Circuit.size,D]
  · funext x
    have h := copy_val f (List.ofFn x) (by simp) (x ∘ f) (fun i => by simp [List.getD]) C
    change (run (C.gates.map (renameG f m)) (List.ofFn x)).getD (name f m C.output) false = _
    simpa only [List.length_ofFn] using h

end GridCircuit
end PEqualNP.Outside.L_meta_17681
namespace PEqualNP.Outside.L_meta_17681.Rake
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
abbrev L {n m : ℕ} (i : Fin n) : Fin (n+m) := Fin.castAdd m i
abbrev J {n m : ℕ} (j : Fin m) : Fin (n+m) := Fin.natAdd n j
theorem sep {n m : ℕ} (i : Fin n) (j : Fin m) : (L (m:=m) i) ≠ J j := by
  intro eq
  have h := congrArg Fin.val eq
  simp only [L,J,Fin.val_castAdd,Fin.val_natAdd] at h
  have := i.isLt
  omega
theorem linj {n m : ℕ} : Function.Injective (L (n:=n) (m:=m)) := by
  intro a b h
  have e := congrArg Fin.val h
  exact Fin.ext (by simpa [L] using e)
theorem rinj {n m : ℕ} : Function.Injective (J (n:=n) (m:=m)) := by
  intro a b e
  have h := congrArg Fin.val e
  simp only [J,Fin.val_natAdd] at h
  exact Fin.ext (by omega)
def board {n m} (E : Finset (Fin n × Fin m)) (x : (Fin (n+m) → Bool)) :=
  decide (∃ e∈E, x (L e.1)=true ∧ x (J e.2)=true)
theorem board_on {n m} (E : Finset (Fin n × Fin m)) (x : (Fin (n+m) → Bool)) : board E x=true ↔
    ∃ i j, (i,j)∈E ∧ x (L i)=true ∧ x (J j)=true := by
  rw [board,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i,j⟩,mem,hi,hj⟩
    exact ⟨i,j,mem,hi,hj⟩
  · rintro ⟨i,j,mem,hi,hj⟩
    exact ⟨(i,j),mem,hi,hj⟩
end PEqualNP.Outside.L_meta_17681.Rake
namespace PEqualNP.Outside.L_meta_17681.Extension
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
open Rake
abbrev without {n m} (E : Finset (Fin n × Fin m)) (j : Fin m) :=
    E.filter (fun e => e.2 ≠ j)
theorem pinCol {n m} (E : Finset (Fin n × Fin m)) (j : Fin m) (x : Fin (n+m) → Bool) :
    Rake.board E (Function.update x (J j) false) = Rake.board (without E j) x := by
  apply Bool.eq_iff_iff.mpr
  rw [board_on,board_on]
  constructor
  · rintro ⟨i,k,h,hi,hk⟩
    have kj : k≠j := by rintro rfl; simp at hk
    exact ⟨i,k,Finset.mem_filter.mpr ⟨h,kj⟩,by simpa only [Function.update_of_ne (sep i j)] using hi,
      by simpa only [Function.update_of_ne (fun eq => kj (rinj eq))] using hk⟩
  · rintro ⟨i,k,h,hi,hk⟩
    obtain ⟨mem,kj⟩:=Finset.mem_filter.mp h
    exact ⟨i,k,mem,by rwa [Function.update_of_ne (sep i j)],
      by rwa [Function.update_of_ne (fun eq => kj (rinj eq))]⟩

theorem col_removal {n m} (E : Finset (Fin n × Fin m)) (i : Fin n) (j : Fin m) (hit : (i,j)∈E)
    (other : (without E j).Nonempty) (C : Circuit) (ao : IsAO2 (n+m) C)
    (rep : circuitFun (n+m) C = Rake.board E) :
    ∃ D : Circuit, IsAO2 (n+m) D ∧ D.size<C.size ∧ circuitFun (n+m) D = Rake.board (without E j) := by
  let R := without E j
  have erased (x : Fin (n+m) → Bool) : C.eval (List.ofFn (Function.update x (J j) false)) = Rake.board R x :=
    (congrFun rep _).trans (pinCol E j x)
  have allOn : Rake.board R (fun _ => true)=true := by
    obtain ⟨e,he⟩ := other
    exact (board_on _ _).mpr ⟨e.1,e.2,he,rfl,rfl⟩
  have allOff : Rake.board R (fun _ => false)=false := by simp [Rake.board]
  have nc : ∃ x y : Fin (n+m) → Bool, C.eval (List.ofFn (Function.update x (J j) false)) ≠
      C.eval (List.ofFn (Function.update y (J j) false)) := by
    refine ⟨fun _ => true,fun _ => false,?_⟩
    rw [erased,erased,allOn,allOff]
    decide
  let x : Fin (n+m) → Bool := fun z => decide (z=L i ∨ z=J j)
  have lit : Rake.board E x=true := (board_on E _).mpr ⟨i,j,hit,by simp [x],by simp [x]⟩
  have dark : Rake.board R x=false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨ii,kk,h,_,hc⟩ := (board_on _ _).mp yes
    have eq : J (n:=n) kk = J j := (of_decide_eq_true hc).resolve_left (sep i kk).symm
    exact (Finset.mem_filter.mp h).2 (rinj eq)
  obtain ⟨D,legal,_,less,sem⟩ := PEqualNP.Outside.L_meta_17681.pinOne (n+m) (J j) C.size C rfl ao nc
  refine ⟨D,legal,less ⟨x,?_⟩,funext fun y => (sem y).trans (erased y)⟩
  change circuitFun (n+m) C x ≠ _
  rw [rep,lit,erased,dark]
  decide

theorem peel_private_columns {n m} (B : Finset (Fin n × Fin m)) (U : Finset (Fin m))
    (parent : Fin m → Fin n) (fresh : ∀ e∈B,e.2∉U) (bn : B.Nonempty)
    (C : Circuit) (ao : IsAO2 (n+m) C) (rep : circuitFun (n+m) C=Rake.board (B ∪ U.image (fun j => (parent j,j)))) :
    ∃ D : Circuit, IsAO2 (n+m) D ∧ circuitFun (n+m) D=Rake.board B ∧ D.size+U.card≤C.size := by
  classical
  have run : ∀ S ⊆ U, ∀ D : Circuit, IsAO2 (n+m) D →
      circuitFun (n+m) D=Rake.board (B ∪ S.image (fun j => (parent j,j))) →
      ∃ D' : Circuit, IsAO2 (n+m) D' ∧ circuitFun (n+m) D'=Rake.board B ∧ D'.size+S.card≤D.size := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ D ok eq
      exact ⟨D,ok,by simpa using eq,by simp⟩
    | @insert j S miss ih =>
      intro sub D ok eq
      let F := B ∪ (insert j S).image (fun t => (parent t,t))
      have inc : (parent j,j) ∈ F := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
      have reduced : without F j = B ∪ S.image (fun t => (parent t,t)) := by
        ext e
        simp only [without,F,Finset.image_insert,Finset.mem_filter,Finset.mem_union,Finset.mem_insert]
        have bj : e∈B → e.2≠j := fun eb h => fresh e eb (h.symm ▸ sub (Finset.mem_insert_self _ _))
        have sj : e ∈ S.image (fun t => (parent t,t)) → e.2≠j := by
          rintro he h
          obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp he
          exact miss (h ▸ ht)
        constructor
        · rintro ⟨h,out⟩
          rcases h with h|same|y
          · exact Or.inl h
          · exact (out (congrArg Prod.snd same)).elim
          · exact Or.inr y
        · rintro (eb|es)
          · exact ⟨Or.inl eb,bj eb⟩
          · exact ⟨Or.inr (Or.inr es),sj es⟩
      have remains : (without F j).Nonempty := by
        rw [reduced]
        exact bn.mono (Finset.subset_union_left)
      obtain ⟨X,ax,lx,rx⟩ := col_removal F (parent j) j inc remains D ok eq
      rw [reduced] at rx
      obtain ⟨Y,ay,ry,ly⟩ := ih (fun v hv => sub (Finset.mem_insert_of_mem hv)) X ax rx
      refine ⟨Y,ay,ry,?_⟩
      rw [Finset.card_insert_of_notMem miss]
      omega
  exact run U (by intro q h;exact h) C ao rep

end PEqualNP.Outside.L_meta_17681.Extension
namespace PEqualNP.Outside.L_meta_17681.Extension
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
theorem from_row_price {n m} (B : Finset (Fin n × Fin m)) (U : Finset (Fin m))
    (f : Fin m → Fin n) (fresh : ∀ e∈B,e.2∉U) (bn : B.Nonempty)
    (core : ∀ D : Circuit, IsAO2 (n+m) D → circuitFun (n+m) D=Rake.board B →
      B.card+n≤D.size+1)
    (E : Finset (Fin n × Fin m)) (eq : E=B∪U.image (fun j => (f j,j)))
    (C : Circuit) (ao : IsAO2 (n+m) C) (rep : circuitFun (n+m) C=Rake.board E)
    (leaf : ∃ u, (E.filter (inc u)).card=1)
    (rem : ∀ v, (E.filter (fun e => ¬inc v e)).Nonempty) : paid E C := by
  classical
  subst E
  obtain ⟨D,legal,dr,save⟩ := peel_private_columns B U f fresh bn C ao rep
  have price := core D legal dr
  have upper := Finset.card_union_le B (U.image (fun j => (f j,j)))
  have hits := Finset.card_image_le (s:=U) (f:=fun j => (f j,j))
  apply cover_peel _ C Finset.univ ∅ (fun e _ => Or.inl (Finset.mem_univ _)) _ leaf rem
  simp only [Finset.card_univ,Fintype.card_fin,Finset.card_empty,Nat.add_zero]
  omega
end PEqualNP.Outside.L_meta_17681.Extension

namespace PEqualNP.Outside.L_meta_17681.Circular
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
theorem decorated_circular {k m} (hk : 3≤k) (F : Finset (Fin k × Fin k))
    (root : Fin (k+k)) (ord : Order (graph F) root)
    (col : Fin k → Fin m) (back : Fin m → Fin k) (inv : ∀ j,back (col j)=j)
    (G : Finset (Fin k × Fin m)) (ge : G=F.image (fun e => (e.1,col e.2)))
    (U : Finset (Fin m)) (f : Fin m → Fin k) (fresh : ∀ e∈G,e.2∉U) (ne : G.Nonempty)
    (E : Finset (Fin k × Fin m)) (eq : E=G∪U.image (fun j => (f j,j)))
    (C : Circuit) (ao : IsAO2 (k+m) C) (rep : circuitFun (k+m) C=Rake.board E)
    (leaf : ∃ u, (E.filter (inc u)).card=1)
    (rem : ∀ v, (E.filter (fun e => ¬inc v e)).Nonempty) : paid E C := by
  apply Extension.from_row_price G U f fresh ne _ E eq C ao rep leaf rem
  intro D legal dr
  let h : Fin (k+m) → Fin (k+k) :=
    Fin.addCases (Fin.castAdd k) (fun j => Fin.natAdd k (back j))
  have valid : D.output<k+m+D.gates.length := by
    apply GridCircuit.output_valid
    refine ⟨fun _ => true,?_⟩
    rw [dr]
    obtain ⟨e,he⟩ := ne
    exact (Rake.board_on _ _).mpr ⟨e.1,e.2,he,rfl,rfl⟩
  obtain ⟨A,la,_,size,ar⟩ := GridCircuit.relabel D legal valid h
  have equiv (x : Fin (k+k) → Bool) : Rake.board G (x ∘ h)=Rake.board F x := by
    apply Bool.eq_iff_iff.mpr
    rw [Rake.board_on,Rake.board_on,ge]
    constructor
    · rintro ⟨i,j,mem,hi,hj⟩
      obtain ⟨⟨a,b⟩,orig,ev⟩ := Finset.mem_image.mp mem
      have ea : a=i := congrArg Prod.fst ev
      have eb : col b=j := congrArg Prod.snd ev
      subst i
      subst j
      exact ⟨a,b,orig,by simpa [h,Rake.L] using hi,by simpa [h,Rake.J,inv] using hj⟩
    · rintro ⟨i,j,mem,hi,hj⟩
      exact ⟨i,col j,Finset.mem_image.mpr ⟨(i,j),mem,rfl⟩,by simpa [h,Rake.L] using hi,
        by simpa [h,Rake.J,inv] using hj⟩
  have aspec (x : Fin (k+k) → Bool) : circuitFun (k+k) A x=Rake.board F x :=
    (congrFun ar x).trans ((congrFun dr _).trans (equiv x))
  have bound := circle_row_price hk F root ord A la aspec
  have card : G.card≤F.card := ge ▸ Finset.card_image_le
  omega
end PEqualNP.Outside.L_meta_17681.Circular
