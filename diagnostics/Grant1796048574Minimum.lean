import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace P8953Star

open PEqualNP.CircuitLowerBounds

-- A vertex cover circuit: for each cover vertex c (in increasing order) an OR chain of the
-- neighbours of c not already handled, ANDed with c; the AND gates are ORed together.

def wf (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wf_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    wf (gs ++ [g]) w = wf gs w ++ [g.op.eval (g.inputs.map fun i => (wf gs w).getD i false)] := by
  simp [wf, List.foldl_append]

def V {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (x : Fin n → Bool) : List Bool :=
  List.ofFn x ++ fs.map (fun f => f x)

def Sem {n : ℕ} (gs : List Gate) (fs : List ((Fin n → Bool) → Bool)) : Prop :=
  ∀ x : Fin n → Bool, wf gs (List.ofFn x) = V fs x

def Val {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (i : ℕ) (F : (Fin n → Bool) → Bool) : Prop :=
  i < n + fs.length ∧ ∀ x, (V fs x).getD i false = F x

theorem V_append {n : ℕ} (fs fs' : List ((Fin n → Bool) → Bool)) (x : Fin n → Bool) :
    V (fs ++ fs') x = V fs x ++ fs'.map (fun f => f x) := by
  simp [V]

theorem V_length {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (x : Fin n → Bool) :
    (V fs x).length = n + fs.length := by simp [V]

theorem V_read {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (x : Fin n → Bool) (j : ℕ)
    (hj : j < fs.length) : (V fs x).getD (n + j) false = fs.getD j (fun _ => false) x := by
  simp only [V]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD, hj]

theorem val_ext {n : ℕ} {fs : List ((Fin n → Bool) → Bool)} {i : ℕ} {F : (Fin n → Bool) → Bool}
    (h : Val fs i F) (fs' : List ((Fin n → Bool) → Bool)) : Val (fs ++ fs') i F := by
  refine ⟨by have := h.1; simp; omega, fun x => ?_⟩
  rw [V_append, List.getD_append _ _ _ _ (by rw [V_length]; exact h.1)]
  exact h.2 x

theorem val_congr {n : ℕ} {fs : List ((Fin n → Bool) → Bool)} {i : ℕ}
    {F F' : (Fin n → Bool) → Bool} (h : Val fs i F) (e : ∀ x, F x = F' x) : Val fs i F' :=
  ⟨h.1, fun x => by rw [h.2 x, e x]⟩

theorem val_in {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (a : Fin n) :
    Val fs a.val (fun x => x a) := by
  refine ⟨by omega, fun x => ?_⟩
  simp only [V]
  rw [List.getD_append _ _ _ _ (by simp)]
  simp

theorem val_new {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (f : (Fin n → Bool) → Bool) :
    Val (fs ++ [f]) (n + fs.length) f := by
  refine ⟨by simp, fun x => ?_⟩
  rw [V_read _ _ _ (by simp)]
  rw [List.getD_append_right _ _ _ _ le_rfl]
  simp

theorem sem_snoc {n : ℕ} {gs : List Gate} {fs : List ((Fin n → Bool) → Bool)} (h : Sem gs fs)
    (op : GateOp) (a b : ℕ) (A B : (Fin n → Bool) → Bool) (ha : Val fs a A) (hb : Val fs b B) :
    Sem (gs ++ [⟨op, [a, b]⟩]) (fs ++ [fun x => op.eval [A x, B x]]) := by
  intro x
  rw [wf_snoc, h x, V_append]
  simp only [List.map_cons, List.map_nil, ha.2 x, hb.2 x]

def Mono (gs : List Gate) : Prop :=
  ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

def St {n : ℕ} (G : SimpleGraph (Fin n)) (P : Fin n → Prop) (gs : List Gate)
    (fs : List ((Fin n → Bool) → Bool)) : Prop :=
  Sem gs fs ∧ fs.length = gs.length ∧ Mono gs ∧
  (∀ j < gs.length, (gs.getD j ⟨GateOp.or, []⟩).op = GateOp.and →
    ∃ l, P l ∧ ∀ x, fs.getD j (fun _ => false) x = true → x l = true) ∧
  (∀ j < gs.length, (gs.getD j ⟨GateOp.or, []⟩).op = GateOp.and →
    ∃ c v : Fin n, G.Adj c v ∧
      fs.getD j (fun _ => false) (PEqualNP.EdgeOwnership.pairInput c v) = true ∧
      ∀ i < j, (gs.getD i ⟨GateOp.or, []⟩).op = GateOp.and →
        fs.getD i (fun _ => false) (PEqualNP.EdgeOwnership.pairInput c v) = false)

theorem st_nil {n : ℕ} (G : SimpleGraph (Fin n)) (P : Fin n → Prop) : St G P [] [] := by
  refine ⟨fun x => by simp [wf, V], rfl, by simp [Mono], ?_, ?_⟩ <;> simp

theorem st_weak {n : ℕ} {G : SimpleGraph (Fin n)} {P Q : Fin n → Prop} {gs fs}
    (h : St G P gs fs) (hPQ : ∀ l, P l → Q l) : St G Q gs fs := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, fun j hj hand => ?_, h5⟩
  obtain ⟨l, hl, hl2⟩ := h4 j hj hand
  exact ⟨l, hPQ l hl, hl2⟩

theorem push {n : ℕ} {G : SimpleGraph (Fin n)} {P : Fin n → Prop} {gs : List Gate}
    {fs : List ((Fin n → Bool) → Bool)} (h : St G P gs fs) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or) (a b : ℕ) (A B : (Fin n → Bool) → Bool)
    (ha : Val fs a A) (hb : Val fs b B)
    (nA : op = GateOp.and → ∃ l, P l ∧ ∀ x, op.eval [A x, B x] = true → x l = true)
    (nB : op = GateOp.and → ∃ c v : Fin n, G.Adj c v ∧
      op.eval [A (PEqualNP.EdgeOwnership.pairInput c v), B (PEqualNP.EdgeOwnership.pairInput c v)]
        = true ∧
      ∀ i < gs.length, (gs.getD i ⟨GateOp.or, []⟩).op = GateOp.and →
        fs.getD i (fun _ => false) (PEqualNP.EdgeOwnership.pairInput c v) = false) :
    St G P (gs ++ [⟨op, [a, b]⟩]) (fs ++ [fun x => op.eval [A x, B x]]) ∧
      Val (fs ++ [fun x => op.eval [A x, B x]]) (n + fs.length) (fun x => op.eval [A x, B x]) := by
  obtain ⟨hs, hl, hm, hA, hB⟩ := h
  refine ⟨⟨sem_snoc hs op a b A B ha hb, by simp [hl], ?_, ?_, ?_⟩, val_new _ _⟩
  · intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact hm g hg
    · simp only [List.mem_singleton] at hg
      subst hg
      rcases hop with e | e <;> simp [e]
  · intro j hj hand
    rw [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · rw [List.getD_append _ _ _ _ hj] at hand
      obtain ⟨l, hl1, hl2⟩ := hA j hj hand
      refine ⟨l, hl1, fun x hx => hl2 x ?_⟩
      rwa [List.getD_append _ _ _ _ (by omega)] at hx
    · subst hj
      rw [List.getD_append_right _ _ _ _ le_rfl] at hand
      simp only [Nat.sub_self, List.getD_cons_zero] at hand
      obtain ⟨l, hl1, hl2⟩ := nA hand
      refine ⟨l, hl1, fun x hx => hl2 x ?_⟩
      rw [← hl, List.getD_append_right _ _ _ _ le_rfl] at hx
      simpa using hx
  · intro j hj hand
    rw [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · rw [List.getD_append _ _ _ _ hj] at hand
      obtain ⟨c, v, hadj, h1, h2⟩ := hB j hj hand
      refine ⟨c, v, hadj, ?_, fun i hi hand' => ?_⟩
      · rw [List.getD_append _ _ _ _ (by omega)]; exact h1
      · rw [List.getD_append _ _ _ _ (by omega)] at hand'
        rw [List.getD_append _ _ _ _ (by omega)]
        exact h2 i hi hand'
    · subst hj
      rw [List.getD_append_right _ _ _ _ le_rfl] at hand
      simp only [Nat.sub_self, List.getD_cons_zero] at hand
      obtain ⟨c, v, hadj, h1, h2⟩ := nB hand
      refine ⟨c, v, hadj, ?_, fun i hi hand' => ?_⟩
      · rw [← hl, List.getD_append_right _ _ _ _ le_rfl]
        simpa using h1
      · rw [List.getD_append _ _ _ _ hi] at hand'
        rw [List.getD_append _ _ _ _ (by omega)]
        exact h2 i hi hand'

theorem chain {n : ℕ} {G : SimpleGraph (Fin n)} {P : Fin n → Prop} :
    ∀ (rest : List (Fin n)) (gs : List Gate) (fs : List ((Fin n → Bool) → Bool)) (a : ℕ)
      (A : (Fin n → Bool) → Bool), St G P gs fs → Val fs a A →
      ∃ gs' fs' o, St G P gs' fs' ∧ (∃ fsn, fs' = fs ++ fsn) ∧
        gs'.length = gs.length + rest.length ∧
        Val fs' o (fun x => A x || rest.any (fun w => x w))
  | [], gs, fs, a, A, h, ha => ⟨gs, fs, a, h, ⟨[], by simp⟩, by simp, by simpa using ha⟩
  | w :: rest, gs, fs, a, A, h, ha => by
    obtain ⟨h1, h2⟩ := push h GateOp.or (Or.inr rfl) a w.val A (fun x => x w) ha (val_in fs w)
      (fun e => by simp at e) (fun e => by simp at e)
    obtain ⟨gs', fs', o, h3, ⟨fsn, hfs⟩, hlen, hv⟩ := chain rest _ _ _ _ h1 h2
    refine ⟨gs', fs', o, h3, ⟨(fun x => GateOp.or.eval [A x, x w]) :: fsn, by rw [hfs]; simp⟩, ?_, ?_⟩
    · rw [hlen]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    refine ⟨hv.1, fun x => ?_⟩
    rw [hv.2 x]
    simp [GateOp.eval, Bool.or_assoc]

def N {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Finset (Fin n)) (c : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter (fun w => G.Adj c w ∧ ¬ (w ∈ C ∧ w < c))

def gad {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Finset (Fin n)) (c : Fin n)
    (x : Fin n → Bool) : Bool :=
  x c && decide (∃ w ∈ N G C c, x w = true)

theorem gad_empty {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {C : Finset (Fin n)}
    {c : Fin n} (h : N G C c = ∅) (x : Fin n → Bool) : gad G C c x = false := by
  simp [gad, h]

theorem gadget {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {C : Finset (Fin n)}
    {P : Fin n → Prop} (c : Fin n) (hP : ∀ l, P l → l ∈ C ∧ l < c) (hne : (N G C c).Nonempty)
    (gs : List Gate) (fs : List ((Fin n → Bool) → Bool)) (h : St G P gs fs) :
    ∃ gs' fs' o, St G (fun l => P l ∨ l = c) gs' fs' ∧ (∃ fsn, fs' = fs ++ fsn) ∧
      gs'.length = gs.length + (N G C c).card ∧ Val fs' o (gad G C c) := by
  have hL : (N G C c).toList ≠ [] := by
    rw [Ne, Finset.toList_eq_nil]; exact hne.ne_empty
  obtain ⟨w0, rest, hL⟩ := List.exists_cons_of_ne_nil hL
  have hw0 : w0 ∈ N G C c := by
    rw [← Finset.mem_toList, hL]; exact List.mem_cons_self
  have hcard : (N G C c).card = rest.length + 1 := by
    rw [← Finset.length_toList, hL]; simp
  have key : ∀ x : Fin n → Bool,
      (x w0 || rest.any (fun w => x w)) = decide (∃ w ∈ N G C c, x w = true) := by
    intro x
    have : (x w0 || rest.any (fun w => x w)) = (N G C c).toList.any (fun w => x w) := by
      rw [hL]; simp
    rw [this, Bool.eq_iff_iff]
    simp [List.any_eq_true, Finset.mem_toList]
  obtain ⟨gs1, fs1, o1, h1, ⟨fsn, hfs⟩, hlen1, hv1⟩ :=
    chain rest gs fs w0.val (fun x => x w0) h (val_in fs w0)
  have hlab := h1.2.2.2.1
  have hl1 := h1.2.1
  obtain ⟨h2, hv2⟩ := push (st_weak (Q := fun l => P l ∨ l = c) h1 (fun l hl => Or.inl hl)) GateOp.and (Or.inl rfl) c.val o1
    (fun x => x c) _ (val_in fs1 c) hv1
    (fun _ => ⟨c, Or.inr rfl, fun x hx => by simp [GateOp.eval] at hx; exact hx.1⟩)
    (fun _ => ⟨c, w0, by
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hw0; exact hw0.1, by
        simp [GateOp.eval, PEqualNP.EdgeOwnership.pairInput], by
        intro i hi hand
        obtain ⟨l, hl, hl2⟩ := hlab i hi hand
        obtain ⟨hlC, hlc⟩ := hP l hl
        cases hval : fs1.getD i (fun _ => false) (PEqualNP.EdgeOwnership.pairInput c w0) with
        | false => rfl
        | true =>
          exfalso
          have := hl2 _ hval
          simp only [PEqualNP.EdgeOwnership.pairInput, decide_eq_true_eq] at this
          rcases this with rfl | rfl
          · exact lt_irrefl _ hlc
          · simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hw0
            exact hw0.2 ⟨hlC, hlc⟩⟩)
  refine ⟨_, _, n + fs1.length, h2, ⟨fsn ++ [fun x => GateOp.and.eval [x c, x w0 || rest.any fun w => x w]], by rw [hfs]; simp⟩, ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton, hlen1, hcard]; omega
  refine val_congr hv2 (fun x => ?_)
  simp only [GateOp.eval, gad, ← key x]
  simp

theorem build {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Finset (Fin n))
    (S : Finset (Fin n)) : S ⊆ C →
    ∃ gs fs, St G (fun l => l ∈ S) gs fs ∧
      ((gs = [] ∧ ∀ c ∈ S, N G C c = ∅) ∨
       ∃ o, Val fs o (fun x => decide (∃ c ∈ S, gad G C c x = true)) ∧
         gs.length + 1 ≤ (∑ c ∈ S, (N G C c).card) + S.card) := by
  induction S using Finset.induction_on_max with
  | empty => intro _; exact ⟨[], [], st_nil G _, Or.inl ⟨rfl, by simp⟩⟩
  | insert c S hlt ih =>
    intro hsub
    have hcS : c ∉ S := fun hc => lt_irrefl _ (hlt c hc)
    obtain ⟨gs, fs, h, hcase⟩ := ih (fun x hx => hsub (Finset.mem_insert_of_mem hx))
    have hP : ∀ l, l ∈ S → l ∈ C ∧ l < c :=
      fun l hl => ⟨hsub (Finset.mem_insert_of_mem hl), hlt l hl⟩
    by_cases hN : N G C c = ∅
    · refine ⟨gs, fs, st_weak h (fun l hl => Finset.mem_insert_of_mem hl), ?_⟩
      rcases hcase with ⟨hg, hall⟩ | ⟨o, hv, hlen⟩
      · left
        refine ⟨hg, ?_⟩
        intro c' hc'
        rcases Finset.mem_insert.1 hc' with rfl | hc'
        · exact hN
        · exact hall c' hc'
      · right
        refine ⟨o, val_congr hv ?_, ?_⟩
        · intro x
          simp [Finset.mem_insert, gad_empty hN]
        · rw [Finset.sum_insert hcS, Finset.card_insert_of_notMem hcS]; omega
    · have hne : (N G C c).Nonempty := Finset.nonempty_iff_ne_empty.2 hN
      obtain ⟨gs1, fs1, o1, h1, ⟨fsn, hfs⟩, hlen1, hv1⟩ := gadget c hP hne gs fs h
      have h1' : St G (fun l => l ∈ insert c S) gs1 fs1 := by
        refine st_weak h1 ?_
        intro l hl
        rcases hl with hl | rfl
        · exact Finset.mem_insert_of_mem hl
        · exact Finset.mem_insert_self _ _
      rcases hcase with ⟨hg, hall⟩ | ⟨o, hv, hlen⟩
      · refine ⟨gs1, fs1, h1', Or.inr ⟨o1, val_congr hv1 ?_, ?_⟩⟩
        · intro x
          have : ¬ ∃ c' ∈ S, gad G C c' x = true := by
            rintro ⟨c', hc', hg'⟩
            rw [gad_empty (hall c' hc')] at hg'
            exact Bool.false_ne_true hg'
          rw [Bool.eq_iff_iff]
          simp only [decide_eq_true_eq, Finset.mem_insert]
          constructor
          · intro hx; exact ⟨c, Or.inl rfl, hx⟩
          · rintro ⟨c', hc' | hc', hx⟩
            · subst hc'; exact hx
            · exact absurd ⟨c', hc', hx⟩ this
        · subst hg
          rw [Finset.sum_insert hcS, Finset.card_insert_of_notMem hcS]
          simp at hlen1
          omega
      · obtain ⟨h2, hv2⟩ := push h1' GateOp.or (Or.inr rfl) o o1 _ _
          (by rw [hfs]; exact val_ext hv fsn) hv1 (fun e => by simp at e) (fun e => by simp at e)
        refine ⟨_, _, h2, Or.inr ⟨_, val_congr hv2 ?_, ?_⟩⟩
        · intro x
          rw [Bool.eq_iff_iff]
          simp only [GateOp.eval, List.any_cons, List.any_nil, Bool.or_false, id,
            Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert]
          constructor
          · rintro (⟨c', hc', hx⟩ | hx)
            · exact ⟨c', Or.inr hc', hx⟩
            · exact ⟨c, Or.inl rfl, hx⟩
          · rintro ⟨c', hc' | hc', hx⟩
            · subst hc'; exact Or.inr hx
            · exact Or.inl ⟨c', hc', hx⟩
        · rw [Finset.sum_insert hcS, Finset.card_insert_of_notMem hcS]
          simp only [List.length_append, List.length_singleton]
          omega

theorem edge_N {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {C : Finset (Fin n)}
    (hC : ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C) {u v : Fin n} (h : G.Adj u v) :
    ∃ c ∈ C, ∃ w ∈ N G C c, (c = u ∧ w = v) ∨ (c = v ∧ w = u) := by
  simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hC u v h with hu | hv
  · by_cases hv' : v ∈ C ∧ v < u
    · refine ⟨v, hv'.1, u, ⟨h.symm, fun hh => lt_asymm hh.2 hv'.2⟩, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨u, hu, v, ⟨h, hv'⟩, Or.inl ⟨rfl, rfl⟩⟩
  · by_cases hu' : u ∈ C ∧ u < v
    · exact ⟨u, hu'.1, v, ⟨h, fun hh => lt_asymm hh.2 hu'.2⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨v, hv, u, ⟨h.symm, hu'⟩, Or.inr ⟨rfl, rfl⟩⟩

theorem any_gad {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {C : Finset (Fin n)}
    (hC : ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C) (x : Fin n → Bool) :
    decide (∃ c ∈ C, gad G C c x = true) = PEqualNP.MetaComplexity.NestedCover.graphFun G ∅ x := by
  rw [Bool.eq_iff_iff]
  simp only [PEqualNP.MetaComplexity.NestedCover.graphFun, gad, decide_eq_true_eq,
    Bool.and_eq_true, Bool.or_eq_true, Finset.notMem_empty, false_and, exists_false,
    false_or]
  constructor
  · rintro ⟨c, -, hc, w, hw, hxw⟩
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact ⟨c, w, hw.1, hc, hxw⟩
  · rintro ⟨u, v, h, hu, hv⟩
    obtain ⟨c, hc, w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := edge_N hC h
    · exact ⟨c, hc, hu, w, hw, hv⟩
    · exact ⟨c, hc, hv, w, hw, hu⟩

theorem sumN_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Finset (Fin n)) :
    ∑ c ∈ C, (N G C c).card ≤ G.edgeSet.ncard := by
  rw [← Finset.card_sigma]
  have : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [this]
  apply Finset.card_le_card_of_injOn (fun p => s(p.1, p.2))
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_sigma, N, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp
    simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact hp.2.1
  · rintro ⟨c, w⟩ hp ⟨c', w'⟩ hq hpq
    simp only [Finset.mem_coe, Finset.mem_sigma, N, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp hq
    rcases Sym2.eq_iff.1 hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1; subst h2; rfl
    · exfalso
      subst h1; subst h2
      have e1 : ¬ w < c := fun hl => hp.2.2 ⟨hq.1, hl⟩
      have e2 : ¬ c < w := fun hl => hq.2.2 ⟨hp.1, hl⟩
      have : c = w := le_antisymm (not_lt.1 e1) (not_lt.1 e2)
      subst this
      exact G.irrefl hp.2.1

theorem main (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Finset (Fin n))
    (hC : PEqualNP.MetaComplexity.CoverPromise.IsVertexCover G C) :
    ∃ D : Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧
      PEqualNP.MetaComplexity.circuitFun n D = PEqualNP.MetaComplexity.NestedCover.graphFun G ∅ ∧
      D.size ≤ G.edgeSet.ncard + C.card - 1 ∧
      ∀ j < D.size, (PEqualNP.MetaComplexity.NestedCover.gateAt D j).op = GateOp.and →
        ∃ u v : Fin n, G.Adj u v ∧ PEqualNP.EdgeOwnership.Owns n D j u v := by
  have hC' : ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C := hC
  obtain ⟨gs, fs, ⟨hs, hl, hm, -, hB⟩, hcase⟩ := build G C C (subset_refl _)
  rcases hcase with ⟨hg, hall⟩ | ⟨o, hv, hlen⟩
  · subst hg
    refine ⟨⟨[], n⟩, by simp [PEqualNP.MetaComplexity.Monotone2], ?_, by simp [Circuit.size], ?_⟩
    · funext x
      rw [← any_gad hC' x]
      have : ¬ ∃ c ∈ C, gad G C c x = true := by
        rintro ⟨c', hc', hg'⟩
        rw [gad_empty (hall c' hc')] at hg'
        exact Bool.false_ne_true hg'
      simp only [this, decide_false]
      show (wf [] (List.ofFn x)).getD n false = false
      simp only [wf, List.foldl_nil]
      exact List.getD_eq_default _ _ (by simp)
    · intro j hj
      simp [Circuit.size] at hj
  · refine ⟨⟨gs, o⟩, hm, ?_, ?_, ?_⟩
    · funext x
      show (wf gs (List.ofFn x)).getD o false = _
      rw [hs x, hv.2 x]
      exact any_gad hC' x
    · have h1 := sumN_le G C
      show gs.length ≤ _
      omega
    · intro j hj hand
      have hj' : j < gs.length := hj
      obtain ⟨c, v, hadj, h1, h2⟩ := hB j hj' hand
      have gv : ∀ i, i < gs.length → ∀ y : Fin n → Bool,
          PEqualNP.EdgeOwnership.gateVal n ⟨gs, o⟩ i y = fs.getD i (fun _ => false) y := by
        intro i hi y
        show (wf gs (List.ofFn y)).getD (n + i) false = _
        rw [hs y, V_read _ _ _ (by omega)]
      refine ⟨c, v, hadj, hj', hand, by rw [gv j hj']; exact h1, ?_⟩
      intro i hi _ hand'
      rw [gv i (by omega)]
      exact h2 i hi hand'


end P8953Star

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace Pair8953
namespace Builder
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

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2


theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp


theorem getD_ofFn {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (List.ofFn x).getD (i : ℕ) false = x i := by simp


def Bld (n : ℕ) (F : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∀ m, n ≤ m → ∃ (gs : List Gate) (out : ℕ), (∀ g ∈ gs, Ok g) ∧ gs.length ≤ s ∧
    out < m + gs.length ∧ ∀ w : List Bool, w.length = m →
      (wiresFrom gs w).getD out false = F (fun i => w.getD i false)

theorem bld_mono {n : ℕ} {F : (Fin n → Bool) → Bool} {s s' : ℕ} (h : Bld n F s) (hs : s ≤ s') :
    Bld n F s' := by
  intro m hm
  obtain ⟨gs, out, ok, len, ho, ev⟩ := h m hm
  exact ⟨gs, out, ok, le_trans len hs, ho, ev⟩

theorem bld_congr {n : ℕ} {F H : (Fin n → Bool) → Bool} {s : ℕ} (h : Bld n F s)
    (e : ∀ x, F x = H x) : Bld n H s := by
  intro m hm
  obtain ⟨gs, out, ok, len, ho, ev⟩ := h m hm
  exact ⟨gs, out, ok, len, ho, fun w hw => by rw [ev w hw, e]⟩

theorem bld_var {n : ℕ} (i : Fin n) : Bld n (fun x => x i) 0 := by
  intro m hm
  refine ⟨[], i, by simp, le_rfl, by simp; omega, ?_⟩
  intro w _
  simp [wiresFrom]

theorem bld_bin {n : ℕ} (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (c : Bool → Bool → Bool) (hc : ∀ a b, op.eval [a, b] = c a b)
    {F H : (Fin n → Bool) → Bool} {s1 s2 : ℕ} (h1 : Bld n F s1) (h2 : Bld n H s2) :
    Bld n (fun x => c (F x) (H x)) (s1 + s2 + 1) := by
  intro m hm
  obtain ⟨gs1, o1, ok1, len1, ho1, ev1⟩ := h1 m hm
  obtain ⟨gs2, o2, ok2, len2, ho2, ev2⟩ := h2 (m + gs1.length) (by omega)
  refine ⟨gs1 ++ gs2 ++ [⟨op, [o1, o2]⟩], m + gs1.length + gs2.length, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with (hg | hg) | hg
    · exact ok1 g hg
    · exact ok2 g hg
    · subst hg; rcases hop with h | h <;> simp [Ok, h]
  · simp; omega
  · simp; omega
  · intro w hw
    rw [wiresFrom_append, wiresFrom_append]
    set v := wiresFrom gs1 w with hv
    have lv : v.length = m + gs1.length := by rw [hv, length_wiresFrom, hw]
    set u := wiresFrom gs2 v with hu
    have lu : u.length = m + gs1.length + gs2.length := by rw [hu, length_wiresFrom, lv]
    have step : wiresFrom [⟨op, [o1, o2]⟩] u
        = u ++ [op.eval ([o1, o2].map fun i => u.getD i false)] := rfl
    rw [step, ← lu, getD_snoc_eq]
    simp only [List.map_cons, List.map_nil, hc]
    have e1 : u.getD o1 false = F (fun i => w.getD i false) := by
      rw [hu, getD_wiresFrom _ _ _ (by omega), hv, ev1 w hw]
    have e2 : u.getD o2 false = H (fun i => w.getD i false) := by
      rw [hu, ev2 v lv]
      congr 1
      funext i
      rw [hv, getD_wiresFrom _ _ _ (by have := i.2; omega)]
    rw [e1, e2]

theorem bld_or {n : ℕ} {F H : (Fin n → Bool) → Bool} {s1 s2 : ℕ} (h1 : Bld n F s1)
    (h2 : Bld n H s2) : Bld n (fun x => F x || H x) (s1 + s2 + 1) :=
  bld_bin GateOp.or (Or.inr rfl) (· || ·) (by intro a b; simp [GateOp.eval]) h1 h2

theorem bld_and {n : ℕ} {F H : (Fin n → Bool) → Bool} {s1 s2 : ℕ} (h1 : Bld n F s1)
    (h2 : Bld n H s2) : Bld n (fun x => F x && H x) (s1 + s2 + 1) :=
  bld_bin GateOp.and (Or.inl rfl) (· && ·) (by intro a b; simp [GateOp.eval]) h1 h2

theorem bld_hasCircuitSize {n : ℕ} {F : (Fin n → Bool) → Bool} {s : ℕ} (h : Bld n F s) :
    HasCircuitSize n F s := by
  obtain ⟨gs, out, ok, len, _, ev⟩ := h n le_rfl
  refine ⟨⟨gs, out⟩, ok, len, ?_⟩
  intro x
  have e := ev (List.ofFn x) (by simp)
  simp only [Circuit.eval, wires_eq, e]
  congr 1
  funext i
  exact getD_ofFn x i

theorem bld_anyList {n : ℕ} (vs : List (Fin n)) : ∀ v : Fin n,
    Bld n (fun x => (v :: vs).any fun j => x j) vs.length := by
  induction vs with
  | nil => intro v; exact bld_congr (bld_var v) (by intro x; simp)
  | cons w ws ih =>
    intro v
    have := bld_or (bld_var v) (ih w)
    refine bld_congr (bld_mono this (by simp)) ?_
    intro x
    simp

theorem bld_anyFinset {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) :
    Bld n (fun x => decide (∃ v ∈ S, x v = true)) (S.card - 1) := by
  obtain ⟨v, vs, hl⟩ : ∃ v vs, S.toList = v :: vs := by
    cases h : S.toList with
    | nil => simp at h; exact absurd h hS.ne_empty
    | cons v vs => exact ⟨v, vs, rfl⟩
  have hc : S.card = vs.length + 1 := by rw [← Finset.length_toList, hl]; rfl
  refine bld_congr (bld_mono (bld_anyList vs v) (by omega)) ?_
  intro x
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← hl, List.any_eq_true]
  simp

theorem appendTerm {n s k : ℕ} {f t : (Fin n → Bool) → Bool} (c : HasCircuitSize n f s) (term : Bld n t k) :
    HasCircuitSize n (fun x => f x || t x) (s+k+1) := by
  obtain ⟨C,fan,cheap,correct⟩ := c
  let m := n+C.gates.length
  obtain ⟨gs,wout,ok,budget,range,computes⟩ := term m (by dsimp [m]; omega)
  let old := if C.output < m then C.output else m+gs.length+1
  let D : Circuit := ⟨C.gates++gs++[⟨.or,[old,wout]⟩],m+gs.length⟩
  refine ⟨D,?_,?_,?_⟩
  · intro g hg
    change g ∈ C.gates++gs++[_] at hg
    rcases List.mem_append.mp hg with h|h
    · rcases List.mem_append.mp h with h|h
      · exact fan _ h
      · exact ok _ h
    · obtain rfl := List.mem_singleton.mp h
      simp
  · change (C.gates++gs++[_]).length ≤ s+k+1
    change C.gates.length ≤ s at cheap
    simp
    omega
  · intro x
    let w := wiresFrom C.gates (List.ofFn x)
    let finalW := wiresFrom gs w
    have lengthW : w.length=m := by simp [w,m,length_wiresFrom]
    have lengthFinal : finalW.length=m+gs.length := by simp [finalW,length_wiresFrom,lengthW]
    have first : finalW.getD old false = f x := by
      have eq : w.getD C.output false = f x := correct x
      rw [← eq]
      by_cases existsWire : C.output < m
      · change (wiresFrom gs w).getD old false = _
        rw [show old=C.output by simp [old,existsWire],getD_wiresFrom _ _ _ (by omega)]
      · rw [show old=m+gs.length+1 by simp [old,existsWire]]
        rw [List.getD_eq_default _ _ (by omega),List.getD_eq_default _ _ (by omega)]
    have same : (fun i : Fin n => w.getD i.val false)=x := by
      funext i
      change (wiresFrom C.gates (List.ofFn x)).getD i.val false = _
      rw [getD_wiresFrom _ _ _ (by simp),getD_ofFn]
    have second : finalW.getD wout false = t x := (computes w lengthW).trans (congrArg t same)
    change (wiresFrom (C.gates++gs++[_]) (List.ofFn x)).getD (m+gs.length) false = _
    rw [wiresFrom_append,wiresFrom_append]
    change (finalW++[GateOp.or.eval [finalW.getD old false,finalW.getD wout false]]).getD (m+gs.length) false = _
    rw [← lengthFinal,getD_snoc_eq,first,second]
    simp [GateOp.eval]


open PEqualNP.MetaComplexity.NestedCover
variable {n : Nat}
def zeroPair (u v:Fin n) (x:Fin n→Bool) := Function.update (Function.update x u false) v false

lemma true_zero (x:Fin n→Bool) (u v i:Fin n) :
    zeroPair u v x i=true ↔ i≠u ∧ i≠v ∧ x i=true := by
  by_cases h:i=v
  · subst i; simp [zeroPair]
  · by_cases q:i=u
    · subst i; simp [zeroPair,h]
    · simp [zeroPair,h,q]

def hit (S:Finset (Fin n)) (x:Fin n→Bool) := decide (∃i∈S,x i=true)
def term (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v:Fin n) (x:Fin n→Bool) :=
  (x u && hit (G.neighborFinset u) x) || (x v && hit ((G.neighborFinset v).erase u) x)

lemma termCost (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v:Fin n) (edge:G.Adj u v)
    (uc:(G.neighborFinset u).card=3) (vc:(G.neighborFinset v).card=3) :
    Bld n (term G u v) 6 := by
  have mem : u∈G.neighborFinset v := (G.mem_neighborFinset _ _).mpr edge.symm
  have er : ((G.neighborFinset v).erase u).card=2 := by rw [Finset.card_erase_of_mem mem,vc]
  have a := bld_anyFinset (G.neighborFinset u) (Finset.card_pos.mp (by omega))
  have b := bld_anyFinset ((G.neighborFinset v).erase u) (Finset.card_pos.mp (by omega))
  have t := bld_or (bld_and (bld_var u) a) (bld_and (bld_var v) b)
  rwa [uc,er] at t

lemma termOff (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v:Fin n) (x:Fin n→Bool) :
    term G u v (zeroPair u v x)=false := by
  have a := Bool.eq_false_iff.mpr (fun h => ((true_zero x u v u).mp h).1 rfl)
  have b := Bool.eq_false_iff.mpr (fun h => ((true_zero x u v v).mp h).2.1 rfl)
  simp [term,a,b]

lemma splitGraph (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (A:Finset (Fin n))
    (u v:Fin n) (ha:u∉A) (hb:v∉A) (x:Fin n→Bool) :
    (graphFun G A (zeroPair u v x) || term G u v x) = graphFun G A x := by
  have spec (y:Fin n→Bool) : graphFun G A y=true ↔ (∃a∈A,y a=true) ∨ ∃a b,G.Adj a b ∧ y a=true ∧ y b=true := by
    simp [graphFun]
  have le (i:Fin n) (h:zeroPair u v x i=true) := ((true_zero x u v i).mp h).2.2
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,Bool.and_eq_true,spec,term,hit,decide_eq_true_eq]
  constructor
  · rintro (h|h)
    · rcases h with ⟨a,aa,xa⟩ | ⟨a,b,ab,xa,xb⟩
      · exact Or.inl ⟨a,aa,le a xa⟩
      · exact Or.inr ⟨a,b,ab,le a xa,le b xb⟩
    · rcases h with ⟨xu,j,hj,xj⟩|⟨xv,j,hj,xj⟩
      · exact Or.inr ⟨u,j,(G.mem_neighborFinset _ _).mp hj,xu,xj⟩
      · exact Or.inr ⟨v,j,(G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hj).2,xv,xj⟩
  · rintro (⟨a,aa,xa⟩|⟨a,b,ab,xa,xb⟩)
    · exact Or.inl (Or.inl ⟨a,aa,(true_zero _ _ _ _).mpr ⟨fun e=>ha (e ▸ aa),fun e=>hb (e ▸ aa),xa⟩⟩)
    · by_cases au:a=u
      · subst a
        exact Or.inr (Or.inl ⟨xa,b,(G.mem_neighborFinset _ _).mpr ab,xb⟩)
      by_cases bu:b=u
      · subst b
        exact Or.inr (Or.inl ⟨xb,a,(G.mem_neighborFinset _ _).mpr ab.symm,xa⟩)
      by_cases av:a=v
      · subst a
        exact Or.inr (Or.inr ⟨xa,b,Finset.mem_erase.mpr ⟨bu,(G.mem_neighborFinset _ _).mpr ab⟩,xb⟩)
      by_cases bv:b=v
      · subst b
        exact Or.inr (Or.inr ⟨xb,a,Finset.mem_erase.mpr ⟨au,(G.mem_neighborFinset _ _).mpr ab.symm⟩,xa⟩)
      exact Or.inl (Or.inr ⟨a,b,ab,(true_zero _ _ _ _).mpr ⟨au,av,xa⟩,
        (true_zero _ _ _ _).mpr ⟨bu,bv,xb⟩⟩)

lemma neighbors_cost (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (A:Finset (Fin n))
    (rule:∀i,(G.neighborSet i).ncard=if i∈A then 0 else 3) (u v:Fin n) (edge:G.Adj u v) :
    u∉A ∧ (G.neighborFinset u).card=3 := by
  have h := rule u
  have eq : (G.neighborSet u).ncard=(G.neighborFinset u).card := by
    symm
    rw [←Set.ncard_coe_finset,SimpleGraph.coe_neighborFinset]
  rw [eq] at h
  have pos := Finset.card_pos.mpr (show (G.neighborFinset u).Nonempty from ⟨v,(G.mem_neighborFinset _ _).mpr edge⟩)
  by_cases hu:u∈A
  · rw [if_pos hu] at h
    omega
  · simpa [hu] using And.intro hu h

def zero₂ {n:Nat} (u v:Fin n) (x:Fin n→Bool) := Function.update (Function.update x u false) v false


def ordinary {n:Nat} (C:Circuit) (u v:Fin n) := ∃D:Circuit, FanInTwo D ∧ D.size+7≤C.size ∧
    circuitFun n D=(fun x => circuitFun n C (zero₂ u v x))

variable {n:Nat}
def prune (G:SimpleGraph (Fin n)) (u v:Fin n) : SimpleGraph (Fin n) where
  Adj a b := G.Adj a b ∧ a≠u ∧ a≠v ∧ b≠u ∧ b≠v
  symm := ⟨by rintro a b ⟨ab,au,av,bu,bv⟩; exact ⟨ab.symm,bu,bv,au,av⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩

instance (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v:Fin n) : DecidableRel (prune G u v).Adj :=
  fun a b => inferInstanceAs (Decidable (G.Adj a b ∧ a≠u ∧ a≠v ∧ b≠u ∧ b≠v))

theorem prune_card (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v:Fin n) (uv:G.Adj u v)
    (hu:(G.neighborFinset u).card=3) (hv:(G.neighborFinset v).card=3) :
    (prune G u v).edgeFinset.card + 5 ≤ G.edgeFinset.card := by
  classical
  let P := (prune G u v).edgeFinset
  let L := (G.neighborFinset u).image (fun i => s(u,i))
  let R := ((G.neighborFinset v).erase u).image (fun i => s(v,i))
  have inj (z:Fin n) : Function.Injective (fun i:Fin n => s(z,i)) := by
    intro i j h
    rcases Sym2.eq_iff.mp h with h|h <;> grind
  have cl : L.card=3 := (Finset.card_image_of_injective _ (inj u)).trans hu
  have cr : R.card=2 := by
    have e : u∈G.neighborFinset v := (G.mem_neighborFinset _ _).mpr uv.symm
    change (Finset.image _ _).card=2
    rw [Finset.card_image_of_injective _ (inj v),Finset.card_erase_of_mem e,hv]
  have pl : Disjoint P L := by
    apply Finset.disjoint_left.mpr
    intro e he hl
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
    have bad : (prune G u v).Adj u i := SimpleGraph.mem_edgeFinset.mp he
    exact bad.2.1 rfl
  have pr : Disjoint (P ∪ L) R := by
    apply Finset.disjoint_left.mpr
    intro e h hl
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
    rcases Finset.mem_union.mp h with h|h
    · have bad : (prune G u v).Adj v i := SimpleGraph.mem_edgeFinset.mp h
      exact bad.2.2.1 rfl
    · obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp h
      rcases Sym2.eq_iff.mp eq with h|h
      · exact uv.ne h.1
      · exact (Finset.mem_erase.mp hi).1 h.1.symm
  have sub : (P∪L)∪R ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_union.mp he with h|h
    · rcases Finset.mem_union.mp h with p|l
      · revert p
        induction e using Sym2.inductionOn with
        | _ a b =>
          intro p
          have ab : (prune G u v).Adj a b := SimpleGraph.mem_edgeFinset.mp p
          exact SimpleGraph.mem_edgeFinset.mpr ab.1
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp l
        exact SimpleGraph.mem_edgeFinset.mpr ((G.mem_neighborFinset _ _).mp hi)
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact SimpleGraph.mem_edgeFinset.mpr ((G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hi).2)
  have count := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint pr, Finset.card_union_of_disjoint pl,cl,cr] at count
  omega

theorem oddCover {n k:Nat} (G:SimpleGraph (Fin n)) (pick:Fin k→Fin n) (hk:Odd k)
    (cycle:∀i j:Fin k,G.Adj (pick i) (pick j) ↔ (i.val+1)%k=j.val ∨ (j.val+1)%k=i.val)
    (T:Finset (Fin n)) (cover:∀a b,G.Adj a b→a∈T∨b∈T) :
    ∃i j:Fin k, G.Adj (pick i) (pick j) ∧ pick i∈T ∧ pick j∈T := by
  obtain ⟨q,qk⟩ := hk
  have kp:0<k := by omega
  let atN (t:Nat) : Fin k := ⟨t%k,Nat.mod_lt _ kp⟩
  have adj (t:Nat) : G.Adj (pick (atN t)) (pick (atN (t+1))) := by
    apply (cycle _ _).mpr
    left
    change (t%k+1)%k=(t+1)%k
    exact Nat.mod_add_mod _ _ _
  by_contra bad
  have swap (t:Nat) : pick (atN (t+1))∈T ↔ pick (atN t)∉T := by
    constructor
    · intro a b
      exact bad ⟨_,_,adj t,b,a⟩
    · intro a
      exact (cover _ _ (adj t)).resolve_left a
  have dbl (m:Nat) : pick (atN (2*m))∈T ↔ pick (atN 0)∈T := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show 2*(m+1)=2*m+1+1 by omega,swap,swap,not_not,ih]
  have endeq : atN k=atN 0 := by
    apply Fin.ext
    simp [atN]
  have diff : pick (atN 0)∈T ↔ pick (atN 0)∉T := by
    calc
      _ ↔ pick (atN k)∈T := by rw [endeq]
      _ ↔ pick (atN (2*q+1))∈T := by rw [show k=2*q+1 by omega]
      _ ↔ pick (atN (2*q))∉T := swap _
      _ ↔ _ := not_congr (dbl q)
  tauto

theorem starUpper (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (A T:Finset (Fin n))
    (cover:∀a b,G.Adj a b→a∈T∨b∈T) :
    HasCircuitSize n (graphFun G A) (G.edgeFinset.card+T.card-1+A.card) := by
  obtain ⟨D,mon,ev,le,_⟩ := P8953Star.main n G T cover
  have co : G.edgeSet.ncard=G.edgeFinset.card := by rw [←SimpleGraph.coe_edgeFinset,Set.ncard_coe_finset]
  rw [co] at le
  have df : FanInTwo D := by
    intro g h
    obtain ⟨op,len⟩ := mon g h
    refine ⟨?_,len⟩
    rcases op with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have orig : HasCircuitSize n (graphFun G ∅) (G.edgeFinset.card+T.card-1) :=
    ⟨D,df,le,fun x=>congrFun ev x⟩
  by_cases az:A=∅
  · subst A; simpa using orig
  have ap := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr az)
  obtain ⟨F,ff,fs,fe⟩ := appendTerm orig (bld_anyFinset A (Finset.nonempty_iff_ne_empty.mpr az))
  refine ⟨F,ff,by omega,?_⟩
  intro x
  rw [fe]
  simp [graphFun,Bool.or_comm]

lemma prune_eval (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (A:Finset (Fin n))
    (u v:Fin n) (ha:u∉A) (hb:v∉A) (x:Fin n→Bool) :
    graphFun (prune G u v) A x=graphFun G A (zeroPair u v x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [graphFun,Bool.or_eq_true,decide_eq_true_eq,true_zero]
  constructor
  · rintro (⟨a,aa,xa⟩|⟨a,b,h,xa,xb⟩)
    · exact Or.inl ⟨a,aa,fun e=>ha (e ▸ aa),fun e=>hb (e ▸ aa),xa⟩
    · exact Or.inr ⟨a,b,h.1,⟨h.2.1,h.2.2.1,xa⟩,h.2.2.2.1,h.2.2.2.2,xb⟩
  · rintro (⟨a,aa,_,_,xa⟩|⟨a,b,h,⟨au,av,xa⟩,bu,bv,xb⟩)
    · exact Or.inl ⟨a,aa,xa⟩
    · exact Or.inr ⟨a,b,⟨h,au,av,bu,bv⟩,xa,xb⟩

lemma survives (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (A:Finset (Fin n))
    (rule:∀i,(G.neighborSet i).ncard=if i∈A then 0 else 3)
    (u v:Fin n) (uv:G.Adj u v) : (prune G u v).edgeFinset.Nonempty := by
  have outside (a:Fin n) (ca:(G.neighborFinset a).card=3) : ∃b,G.Adj a b ∧ b≠u ∧ b≠v := by
    by_contra! no
    have sub : G.neighborFinset a ⊆ {u,v} := by
      intro b hb
      by_cases bu:b=u
      · simp [bu]
      · have bv := no b ((G.mem_neighborFinset _ _).mp hb) bu
        simpa [bv]
    have card := Finset.card_le_card sub
    have pair : ({u,v}:Finset (Fin n)).card≤2 := by
      simpa using (Finset.card_insert_le u ({v}:Finset (Fin n)))
    omega
  obtain ⟨a,ua,au,av⟩ := outside u (neighbors_cost G A rule u v uv).2
  obtain ⟨b,ab,bu,bv⟩ := outside a (neighbors_cost G A rule a u ua.symm).2
  have res : (prune G u v).Adj a b := ⟨ab,au,av,bu,bv⟩
  exact ⟨s(a,b),SimpleGraph.mem_edgeFinset.mpr res⟩

theorem star_to_ordinary (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (A:Finset (Fin n))
    (rule:∀i,(G.neighborSet i).ncard=if i∈A then 0 else 3)
    (T:Finset (Fin n)) (cover:∀a b,G.Adj a b→a∈T∨b∈T)
    (C:Circuit) (same:circuitFun n C=graphFun G A)
    (budget:G.edgeFinset.card+T.card-1+A.card≤C.size)
    (u v:Fin n) (uv:G.Adj u v) (ut:u∈T) (vt:v∈T) : ordinary C u v := by
  let S := (T.erase u).erase v
  obtain ⟨ua,uc⟩ := neighbors_cost G A rule u v uv
  obtain ⟨va,vc⟩ := neighbors_cost G A rule v u uv.symm
  have ve : v∈T.erase u := Finset.mem_erase.mpr ⟨uv.ne.symm,vt⟩
  have sc : S.card+2=T.card := by
    change ((T.erase u).erase v).card+2=_
    rw [Finset.card_erase_of_mem ve,Finset.card_erase_of_mem ut]
    have sc1 := Finset.card_pos.mpr (show (T.erase u).Nonempty from ⟨v,ve⟩)
    rw [Finset.card_erase_of_mem ut] at sc1
    omega
  have cov : ∀a b,(prune G u v).Adj a b → a∈S ∨ b∈S := by
    intro a b h
    rcases cover a b h.1 with p|p
    · exact Or.inl (Finset.mem_erase.mpr ⟨h.2.2.1,Finset.mem_erase.mpr ⟨h.2.1,p⟩⟩)
    · exact Or.inr (Finset.mem_erase.mpr ⟨h.2.2.2.2,Finset.mem_erase.mpr ⟨h.2.2.2.1,p⟩⟩)
  have ec := prune_card G u v uv uc vc
  have pos := Finset.card_pos.mpr (survives G A rule u v uv)
  obtain ⟨D,df,ds,ev⟩ := starUpper (prune G u v) A S cov
  refine ⟨D,df,by omega,?_⟩
  funext x
  exact (ev x).trans ((prune_eval G A u v ua va x).trans (congrFun same _).symm)

theorem star_cycle {k:Nat} (pick:Fin k→Fin n) (hk:Odd k) (G:SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (cycle:∀i j:Fin k,G.Adj (pick i) (pick j) ↔ (i.val+1)%k=j.val ∨ (j.val+1)%k=i.val)
    (A T:Finset (Fin n)) (rule:∀i,(G.neighborSet i).ncard=if i∈A then 0 else 3)
    (cover:∀a b,G.Adj a b→a∈T∨b∈T) (C:Circuit) (same:circuitFun n C=graphFun G A)
    (budget:G.edgeFinset.card+T.card-1+A.card≤C.size) :
    ∃i j,G.Adj (pick i) (pick j) ∧ ordinary C (pick i) (pick j) := by
  obtain ⟨i,j,ij,ic,jc⟩ := oddCover G pick hk cycle T cover
  exact ⟨i,j,ij,star_to_ordinary G A rule T cover C same budget _ _ ij ic jc⟩

end Builder
end Pair8953


namespace PEqualNP.Outside.L_meta_8953.erase

open PEqualNP.CircuitLowerBounds

def F (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl F x := rfl

lemma len_foldl (gs : List Gate) : ∀ w : List Bool, (gs.foldl F w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp
  | cons g gs ih => intro w; simp only [List.foldl_cons, ih, F]; simp; omega

lemma getD_F (w : List Bool) (g : Gate) (i : ℕ) : (F w g).getD i false =
    if i < w.length then w.getD i false
    else if i = w.length then g.op.eval (g.inputs.map fun i => w.getD i false) else false := by
  unfold F
  split_ifs with h1 h2
  · exact List.getD_append _ _ _ _ h1
  · subst h2; rw [List.getD_append_right _ _ _ _ (le_refl _)]; simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]

lemma pref (gs : List Gate) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (gs.foldl F w).getD i false = w.getD i false := by
  induction gs with
  | nil => intros; rfl
  | cons g gs ih =>
    intro w i h
    rw [List.foldl_cons, ih _ i (by simp [F]; omega), getD_F, if_pos h]

lemma gateval (gs : List Gate) : ∀ (w : List Bool) (k : ℕ) (hk : k < gs.length),
    (gs.foldl F w).getD (w.length + k) false =
      (gs[k]).op.eval ((gs[k]).inputs.map fun i =>
        if i < w.length + k then (gs.foldl F w).getD i false else false) := by
  induction gs with
  | nil => intro w k hk; simp at hk
  | cons g gs ih =>
    intro w k hk
    cases k with
    | zero =>
      simp only [List.foldl_cons, List.getElem_cons_zero, Nat.add_zero]
      rw [pref gs (F w g) w.length (by simp [F]), getD_F, if_neg (lt_irrefl _), if_pos rfl]
      congr 1
      apply List.map_congr_left
      intro i _
      split_ifs with h
      · rw [pref gs (F w g) i (by simp [F]; omega), getD_F, if_pos h]
      · rw [List.getD_eq_default _ _ (by omega)]
    | succ k =>
      simp only [List.foldl_cons, List.getElem_cons_succ]
      have h1 := ih (F w g) k (by simpa using hk)
      have hl : (F w g).length = w.length + 1 := by simp [F]
      rw [hl] at h1
      rw [show w.length + (k + 1) = w.length + 1 + k by omega, h1]

def rnk (R : Finset ℕ) (j : ℕ) : ℕ := ((List.range j).filter (fun i => decide (i ∉ R))).length

lemma rnk_le (R : Finset ℕ) (j : ℕ) : rnk R j ≤ j := by
  unfold rnk; exact le_trans (List.length_filter_le _ _) (by simp)

lemma rnk_mono (R : Finset ℕ) {i j : ℕ} (h : i ≤ j) : rnk R i ≤ rnk R j := by
  unfold rnk
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.range_add, List.filter_append, List.length_append]
  omega

lemma rnk_succ_of_not_mem (R : Finset ℕ) {j : ℕ} (h : j ∉ R) : rnk R (j + 1) = rnk R j + 1 := by
  unfold rnk
  rw [List.range_succ, List.filter_append, List.length_append]
  simp [h]

lemma rnk_lt (R : Finset ℕ) {i j : ℕ} (hi : i ∉ R) (h : i < j) : rnk R i < rnk R j := by
  have := rnk_mono R (show i + 1 ≤ j by omega)
  rw [rnk_succ_of_not_mem R hi] at this
  omega

def mu (n L : ℕ) (R : Finset ℕ) (t : ℕ → ℕ) (a b : ℕ) (w : ℕ) : ℕ :=
  if w < n then (if w = a ∨ w = b then n + L else w)
  else if w < n + L then
    (if w - n ∈ R then (if t (w - n) < w then mu n L R t a b (t (w - n)) else n + L)
     else n + rnk R (w - n))
  else n + L
termination_by w

lemma mu_inv (n L : ℕ) (R : Finset ℕ) (t : ℕ → ℕ) (a b : ℕ) : ∀ w,
    mu n L R t a b w = n + L ∨ mu n L R t a b w < n ∨
      ∃ j, j ∉ R ∧ n + j ≤ w ∧ mu n L R t a b w = n + rnk R j := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  rw [mu]
  split_ifs with h1 h2 h3 h4 h5
  · left; rfl
  · right; left; exact h1
  · rcases ih _ h5 with h | h | ⟨j, hj, hle, heq⟩
    · left; rw [mu] at h ⊢; exact h
    · right; left; exact h
    · right; right; exact ⟨j, hj, by omega, heq⟩
  · left; rfl
  · right; right; exact ⟨w - n, h4, by omega, rfl⟩
  · left; rfl

lemma filt_get (R : Finset ℕ) (L j : ℕ) (hj : j < L) (hjR : j ∉ R) :
    ∃ h : rnk R j < ((List.range L).filter (fun i => decide (i ∉ R))).length,
      ((List.range L).filter (fun i => decide (i ∉ R)))[rnk R j] = j := by
  obtain ⟨m, rfl⟩ : ∃ m, L = j + (m + 1) := ⟨L - j - 1, by omega⟩
  have hsplit : (List.range (j + (m + 1))).filter (fun i => decide (i ∉ R)) =
      (List.range j).filter (fun i => decide (i ∉ R)) ++
        (j :: ((List.range m).map (fun k => j + (k + 1))).filter (fun i => decide (i ∉ R))) := by
    rw [List.range_add, List.filter_append, List.range_succ_eq_map]
    simp [hjR, List.map_map, Function.comp_def]
  have hl : rnk R j < ((List.range (j + (m + 1))).filter (fun i => decide (i ∉ R))).length := by
    rw [hsplit]; simp [rnk]
  refine ⟨hl, ?_⟩
  simp only [hsplit]
  rw [List.getElem_append_right (by simp [rnk])]
  simp [rnk]

lemma filt_len (R : Finset ℕ) (L : ℕ) (hR : ∀ r ∈ R, r < L) :
    ((List.range L).filter (fun i => decide (i ∉ R))).length = L - R.card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter,
    List.toFinset_range]
  have hsub : R ⊆ Finset.range L := fun r hr => Finset.mem_range.mpr (hR r hr)
  have : (Finset.range L).filter (fun i => decide (i ∉ R) = true) = Finset.range L \ R := by
    ext i; simp
  rw [this, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
  simp

end PEqualNP.Outside.L_meta_8953.erase

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_8953.erase : ∀ (x1 : ℕ) (x2 : PEqualNP.CircuitLowerBounds.Circuit) (x3 x4 : Fin x1) (x5 : Finset ℕ),   PEqualNP.MetaComplexity.FanInTwo x2 →     (∀ x7 ∈ x5, x7 < x2.size) →       (∀ x8 ∈ x5,           ∃ (x10 : ℕ),             (x10 < x1 + x8 ∨ x1 + x2.size ≤ x10) ∧               ∀ (x11 : Fin x1 → Bool),                 have x12 : List Bool := x2.wires (List.ofFn (Function.update (Function.update x11 x3 Bool.false) x4 Bool.false));                 x12.getD (x1 + x8) Bool.false = x12.getD x10 Bool.false) →         PEqualNP.MetaComplexity.HasCircuitSize x1 (fun (x9 : Fin x1 → Bool) => x2.eval (List.ofFn (Function.update (Function.update x9 x3 Bool.false) x4 Bool.false))) (x2.size - x5.card) := by
  intro n C a b R hfan hR hyp
  classical
  open PEqualNP.Outside.L_meta_8953.erase in
  let L := C.gates.length
  let upd : (Fin n → Bool) → (Fin n → Bool) := fun x => Function.update (Function.update x a false) b false
  let tt : ℕ → ℕ := fun j => if h : j ∈ R then Classical.choose (hyp j h) else 0
  have ht : ∀ j ∈ R, (tt j < n + j ∨ n + C.size ≤ tt j) ∧ ∀ x : Fin n → Bool,
      (C.wires (List.ofFn (upd x))).getD (n + j) false = (C.wires (List.ofFn (upd x))).getD (tt j) false := by
    intro j hj
    have := Classical.choose_spec (hyp j hj)
    simp only [tt, dif_pos hj]
    exact this
  let μ : ℕ → ℕ := PEqualNP.Outside.L_meta_8953.erase.mu n L R tt a.val b.val
  let mk : ℕ → Gate := fun j => ⟨(C.gates.getD j ⟨GateOp.or, []⟩).op,
    (C.gates.getD j ⟨GateOp.or, []⟩).inputs.map (fun i => if i < n + j then μ i else n + L)⟩
  let ks := (List.range L).filter (fun i => decide (i ∉ R))
  refine ⟨⟨ks.map mk, μ C.output⟩, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have hjL : j < L := List.mem_range.mp (List.mem_filter.mp hj).1
    have hmem : C.gates.getD j ⟨GateOp.or, []⟩ ∈ C.gates := by
      rw [List.getD_eq_getElem _ _ hjL]; exact List.getElem_mem hjL
    obtain ⟨h1, h2⟩ := hfan _ hmem
    exact ⟨h1, by simpa [mk] using h2⟩
  · show (ks.map mk).length ≤ C.gates.length - R.card
    rw [List.length_map, PEqualNP.Outside.L_meta_8953.erase.filt_len R L (fun r hr => hR r hr)]
  · intro x
    let W := C.gates.foldl PEqualNP.Outside.L_meta_8953.erase.F (List.ofFn (upd x))
    let W' := (ks.map mk).foldl PEqualNP.Outside.L_meta_8953.erase.F (List.ofFn x)
    have hWlen : W.length = n + L := by
      simp only [W, PEqualNP.Outside.L_meta_8953.erase.len_foldl, List.length_ofFn]; rfl
    have hW'len : W'.length ≤ n + L := by
      simp only [W', PEqualNP.Outside.L_meta_8953.erase.len_foldl, List.length_ofFn, List.length_map]
      have h0 : ks.length ≤ L := by
        have := List.length_filter_le (fun i => decide (i ∉ R)) (List.range L)
        rw [List.length_range] at this
        exact this
      omega
    have big : W'.getD (n + L) false = false := List.getD_eq_default _ _ hW'len
    have hWout : ∀ w, n + L ≤ w → W.getD w false = false := fun w hw =>
      List.getD_eq_default _ _ (by omega)
    have claim : ∀ w, W'.getD (μ w) false = W.getD w false := by
      intro w
      induction w using Nat.strong_induction_on with
      | _ w ih =>
      show W'.getD (PEqualNP.Outside.L_meta_8953.erase.mu n L R tt a.val b.val w) false = _
      rw [PEqualNP.Outside.L_meta_8953.erase.mu]
      split_ifs with h1 h2 h3 h4 h5
      · rw [big]
        have hp : W.getD w false = (List.ofFn (upd x)).getD w false :=
          PEqualNP.Outside.L_meta_8953.erase.pref _ _ _ (by simp; omega)
        rw [hp, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
        have key : ∀ c : Fin n, (c = a ∨ c = b) → upd x c = false := by
          intro c hc
          by_cases hcb : c = b
          · subst hcb; simp [upd]
          · rcases hc with rfl | rfl
            · simp [upd, Function.update_of_ne hcb]
            · exact absurd rfl hcb
        refine (key _ ?_).symm
        rcases h2 with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      · have hp : W.getD w false = (List.ofFn (upd x)).getD w false :=
          PEqualNP.Outside.L_meta_8953.erase.pref _ _ _ (by simp; omega)
        have hp' : W'.getD w false = (List.ofFn x).getD w false :=
          PEqualNP.Outside.L_meta_8953.erase.pref _ _ _ (by simp; omega)
        rw [hp, hp', List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn,
          List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
        have ha : (⟨w, h1⟩ : Fin n) ≠ a := fun e => h2 (Or.inl (congrArg Fin.val e))
        have hb : (⟨w, h1⟩ : Fin n) ≠ b := fun e => h2 (Or.inr (congrArg Fin.val e))
        simp [upd, Function.update_of_ne ha, Function.update_of_ne hb]
      · rw [ih _ h5]
        have := (ht (w - n) h4).2 x
        rw [show n + (w - n) = w by omega] at this
        exact this.symm
      · rw [big]
        rcases (ht (w - n) h4).1 with hl | hl
        · omega
        · have := (ht (w - n) h4).2 x
          rw [show n + (w - n) = w by omega] at this
          show false = W.getD w false
          rw [show W = C.wires (List.ofFn (upd x)) from rfl, this]
          exact (List.getD_eq_default _ _ (by
            rw [show C.wires (List.ofFn (upd x)) = W from rfl, hWlen]; simp [Circuit.size] at hl; omega)).symm
      · obtain ⟨j, rfl⟩ : ∃ j, w = n + j := ⟨w - n, by omega⟩
        simp only [Nat.add_sub_cancel_left] at h4 ⊢
        have hjL : j < L := by omega
        obtain ⟨hk, hkj⟩ := PEqualNP.Outside.L_meta_8953.erase.filt_get R L j hjL h4
        have hk' : PEqualNP.Outside.L_meta_8953.erase.rnk R j < (ks.map mk).length := by simpa [ks] using hk
        have gv' := PEqualNP.Outside.L_meta_8953.erase.gateval (ks.map mk) (List.ofFn x) _ hk'
        have gv := PEqualNP.Outside.L_meta_8953.erase.gateval C.gates (List.ofFn (upd x)) j hjL
        simp only [List.length_ofFn] at gv' gv
        have hmk : (ks.map mk)[PEqualNP.Outside.L_meta_8953.erase.rnk R j] = mk j := by
          rw [List.getElem_map]; congr 1
        rw [hmk] at gv'
        show W'.getD (n + PEqualNP.Outside.L_meta_8953.erase.rnk R j) false = W.getD (n + j) false
        rw [show W'.getD (n + PEqualNP.Outside.L_meta_8953.erase.rnk R j) false = _ from gv',
          show W.getD (n + j) false = _ from gv]
        have hgd : C.gates.getD j ⟨GateOp.or, []⟩ = C.gates[j] := List.getD_eq_getElem _ _ hjL
        simp only [mk, hgd, List.map_map]
        congr 1
        apply List.map_congr_left
        intro i _
        simp only [Function.comp]
        have hrl : PEqualNP.Outside.L_meta_8953.erase.rnk R j < L :=
          lt_of_le_of_lt (PEqualNP.Outside.L_meta_8953.erase.rnk_le R _) hjL
        by_cases hi : i < n + j
        · rw [if_pos hi, if_pos hi]
          rcases PEqualNP.Outside.L_meta_8953.erase.mu_inv n L R tt a.val b.val i with he | he | ⟨j', hj', hle, he⟩
          · have : ¬ (μ i < n + PEqualNP.Outside.L_meta_8953.erase.rnk R j) := by
              show ¬ (PEqualNP.Outside.L_meta_8953.erase.mu n L R tt a.val b.val i < _); rw [he]; omega
            rw [if_neg this, ← ih i hi]
            show false = W'.getD (PEqualNP.Outside.L_meta_8953.erase.mu n L R tt a.val b.val i) false
            rw [he, big]
          · have : μ i < n + PEqualNP.Outside.L_meta_8953.erase.rnk R j := by
              show PEqualNP.Outside.L_meta_8953.erase.mu n L R tt a.val b.val i < _; omega
            rw [if_pos this, ih i hi]
          · have hlt := PEqualNP.Outside.L_meta_8953.erase.rnk_lt R hj' (show j' < j by omega)
            have : μ i < n + PEqualNP.Outside.L_meta_8953.erase.rnk R j := by
              show PEqualNP.Outside.L_meta_8953.erase.mu n L R tt a.val b.val i < _; rw [he]; omega
            rw [if_pos this, ih i hi]
        · rw [if_neg hi, if_neg hi, if_neg (by omega)]
      · rw [big, hWout w (by omega)]
    exact claim C.output

namespace PEqualNP.Outside.L_meta_8953.Normal
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open Pair8953.Builder
variable {n:ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)) (C:Circuit)
def cofactorWin := ∃u v, G.Adj u v ∧ ∃ s, s+7≤C.size ∧ HasCircuitSize n
    (fun x => graphFun G A (Function.update (Function.update x u false) v false)) s
def priceSmall := ∀ T:Finset (Fin n), (∀a b,G.Adj a b → a∈T∨b∈T) →
    C.size+1 < A.card+G.edgeSet.ncard+T.card
def fewAlias := ∀u v:Fin n,G.Adj u v → ∀ S:Finset ℕ,
    (∀k∈S,k<C.size) →
    (∀k∈S,∃w,(w<n+k ∨ n+C.size≤w) ∧ ∀x:Fin n→Bool,
      let W:=C.wires (List.ofFn (Function.update (Function.update x u false) v false))
      W.getD (n+k) false = W.getD w false) → S.card<7

theorem internalEdge (nb:¬G.Colorable 2) (T:Finset (Fin n)) (cov:∀a b,G.Adj a b → a∈T∨b∈T) :
    ∃u v,G.Adj u v ∧ u∈T ∧ v∈T := by
  classical
  by_contra! no
  apply nb
  let f : Fin n → Fin 2 := fun a=>if a∈T then 0 else 1
  refine ⟨⟨f,?_⟩⟩
  intro a b ab
  change f a ≠ f b
  rcases cov _ _ ab with ha|hb
  · have hb:=no a b ab ha
    simp [f,ha,hb]
  · have ha:=no b a ab.symm hb
    simp [f,ha,hb]

theorem invert (nb:¬G.Colorable 2) (deg:∀i∉A,(G.neighborSet i).ncard=3)
    (iso:∀i j,G.Adj i j → i∉A) (hedge:∃i j,G.Adj i j)
    (fan:FanInTwo C) (ev:∀x:Fin n→Bool,C.eval (List.ofFn x)=graphFun G A x) :
    (priceSmall G A C → fewAlias G C → cofactorWin G A C) ↔ cofactorWin G A C := by
  classical
  refine ⟨?_,fun h _ _=>h⟩
  intro sub
  by_cases price:priceSmall G A C
  · by_cases al:fewAlias G C
    · exact sub price al
    · unfold fewAlias at al
      push_neg at al
      obtain ⟨u,v,uv,S,valid,aliases,seven⟩:=al
      have card:S.card≤C.size := by
        have h:= Finset.card_le_card (show S ⊆ Finset.range C.size from
          fun k hk=>Finset.mem_range.mpr (valid k hk))
        simpa using h
      have red:=PEqualNP.Outside.L_meta_8953.erase n C u v S fan valid aliases
      rw [show (fun x=>C.eval (List.ofFn (Function.update (Function.update x u false) v false))) =
          (fun x=>graphFun G A (Function.update (Function.update x u false) v false)) from funext fun _=>ev _] at red
      exact ⟨u,v,uv,C.size-S.card,by omega,red⟩
  · unfold priceSmall at price
    push_neg at price
    obtain ⟨T,cover,cost⟩:=price
    obtain ⟨u,v,uv,ut,vt⟩:=internalEdge G nb T cover
    have rule : ∀i,(G.neighborSet i).ncard = if i∈A then 0 else 3 := by
      intro i
      by_cases h:i∈A
      · rw [if_pos h]
        have z:G.neighborSet i = ∅ := by
          ext j
          constructor
          · intro m
            exact (iso i j m h).elim
          · simp
        simp [z]
      · simpa [h] using deg i h
    have cnt:G.edgeSet.ncard=G.edgeFinset.card := by rw [←SimpleGraph.coe_edgeFinset,Set.ncard_coe_finset]
    have pos:0<G.edgeFinset.card := by
      apply Finset.card_pos.mpr
      exact ⟨s(u,v),SimpleGraph.mem_edgeFinset.mpr uv⟩
    have same:circuitFun n C=graphFun G A := funext ev
    obtain ⟨D,df,sz,de⟩:=star_to_ordinary G A rule T cover C same (by omega) u v uv ut vt
    refine ⟨u,v,uv,D.size,sz,D,df,le_rfl,?_⟩
    intro x
    exact (congrFun de x).trans (ev _)
end PEqualNP.Outside.L_meta_8953.Normal


namespace PEqualNP.Outside.L_meta_8953.twoLow

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open scoped BigOperators

private def inputs (g : Gate) : List ℕ :=
  g.inputs.take (bif g.op.eval [false] then 1 else 2)

private lemma inputs_length (g : Gate) : (inputs g).length ≤ 2 := by
  unfold inputs
  refine (List.length_take_le _ _).trans ?_
  cases g.op.eval [false] <;> decide

private def Legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

private lemma eval_inputs {g : Gate} (hg : Legal g) (f : ℕ → Bool) :
    g.op.eval (g.inputs.map f) = g.op.eval ((inputs g).map f) := by
  obtain ⟨hop, hlen⟩ := hg
  rcases hop with h | h | h
  · change g.op = GateOp.and at h
    have he : inputs g = g.inputs := by
      unfold inputs
      rw [h]
      exact List.take_of_length_le hlen
    rw [he]
  · change g.op = GateOp.or at h
    have he : inputs g = g.inputs := by
      unfold inputs
      rw [h]
      exact List.take_of_length_le hlen
    rw [he]
  · change g.op = GateOp.not at h
    unfold inputs
    rw [h]
    cases g.inputs <;> rfl

private def value (g : Gate) (w : List Bool) : Bool :=
  g.op.eval (g.inputs.map fun i => w.getD i false)

private def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun ws g => ws ++ [value g ws]) w

private lemma run_length (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (w ++ [value g w])).length = _
    rw [ih]
    simp
    omega

private lemma getD_left (a b : List Bool) {i : ℕ} (hi : i < a.length) :
    (a ++ b).getD i false = a.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_right (a b : List Bool) {i : ℕ} (hi : a.length ≤ i) :
    (a ++ b).getD i false = b.getD (i - a.length) false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private lemma run_prefix (gs : List Gate) (w : List Bool) {i : ℕ} (hi : i < w.length) :
    (run gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (w ++ [value g w])).getD i false = _
    rw [ih _ (by simpa using Nat.lt_succ_of_lt hi), getD_left _ _ hi]

private def shift (k i : ℕ) : ℕ := if i < k then i else i - 1

private def renumber (k : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (shift k)⟩

private lemma legal_renumber (k : ℕ) {g : Gate} (hg : Legal g) :
    Legal (renumber k g) := by
  simpa [Legal, renumber] using hg

private lemma getD_skip (a b : List Bool) (bit : Bool) {i : ℕ} (hi : i ≠ a.length) :
    (a ++ b).getD (shift a.length i) false = (a ++ bit :: b).getD i false := by
  by_cases h : i < a.length
  · simp only [shift, h, ite_true, getD_left _ _ h]
  · have hlt : a.length < i := by omega
    have hpred : a.length ≤ i - 1 := by omega
    have hindex : i - a.length = (i - 1 - a.length) + 1 := by omega
    simp only [shift, h, ite_false]
    rw [getD_right _ _ hpred, getD_right _ _ (Nat.le_of_lt hlt), hindex]
    rfl

private lemma value_renumber (a b : List Bool) (bit : Bool) {g : Gate}
    (hg : Legal g) (hskip : a.length ∉ inputs g) :
    value (renumber a.length g) (a ++ b) = value g (a ++ bit :: b) := by
  unfold value
  change g.op.eval ((g.inputs.map (shift a.length)).map _) = _
  rw [List.map_map]
  simp only [Function.comp_def]
  rw [eval_inputs hg (fun i => (a ++ b).getD (shift a.length i) false),
    eval_inputs hg (fun i => (a ++ bit :: b).getD i false)]
  congr 1
  apply List.map_congr_left
  intro i hi
  apply getD_skip
  intro he
  exact hskip (he ▸ hi)

-- The two evaluations agree after deleting the selected wire and shifting later indices.
private lemma run_skip (a : List Bool) (bit : Bool) (gs : List Gate) (b : List Bool)
    (hlegal : ∀ g ∈ gs, Legal g) (hskip : ∀ g ∈ gs, a.length ∉ inputs g)
    {i : ℕ} (hi : i ≠ a.length) :
    (run (gs.map (renumber a.length)) (a ++ b)).getD (shift a.length i) false =
      (run gs (a ++ bit :: b)).getD i false := by
  induction gs generalizing b with
  | nil => exact getD_skip a b bit hi
  | cons g gs ih =>
    have he := value_renumber a b bit (hlegal g (by simp)) (hskip g (by simp))
    change (run (gs.map (renumber a.length))
      ((a ++ b) ++ [value (renumber a.length g) (a ++ b)])).getD _ _ =
      (run gs ((a ++ bit :: b) ++ [value g (a ++ bit :: b)])).getD _ _
    rw [he]
    simpa only [List.append_assoc, List.cons_append] using
      ih (b ++ [value g (a ++ bit :: b)])
        (fun h hh => hlegal h (List.mem_cons_of_mem _ hh))
        (fun h hh => hskip h (List.mem_cons_of_mem _ hh))

private lemma gate_read {n : ℕ} {C : Circuit} (hmin : IsMinimalCircuit n C)
    {j : ℕ} (hj : j < C.size) (hout : n + j ≠ C.output) :
    ∃ g ∈ C.gates, n + j ∈ inputs g := by
  by_contra! hskip
  let p := C.gates.take j
  let g := C.gates[j]'hj
  let s := C.gates.drop (j + 1)
  have hp : p.length = j := List.length_take_of_le (Nat.le_of_lt hj)
  have hgs : C.gates = p ++ g :: s := by
    change C.gates = C.gates.take j ++ C.gates[j]'hj :: C.gates.drop (j + 1)
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  let D : Circuit := ⟨p ++ s.map (renumber (n + j)), shift (n + j) C.output⟩
  have hs : ∀ h ∈ s, h ∈ C.gates := fun h hh => by simp [hgs, hh]
  have hf : FanInTwo D := by
    intro h hh
    change h ∈ p ++ s.map (renumber (n + j)) at hh
    rcases List.mem_append.mp hh with hh | hh
    · exact hmin.1 h (by simp [hgs, hh])
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hh
      exact legal_renumber _ (hmin.1 q (hs _ hq))
  have he : circuitFun n D = circuitFun n C := by
    funext x
    let a := run p (List.ofFn x)
    have ha : a.length = n + j := by simp [a, run_length, hp]
    change (run (p ++ s.map (renumber (n + j))) (List.ofFn x)).getD _ _ =
      (run C.gates (List.ofFn x)).getD _ _
    simp only [hgs, run, List.foldl_append, List.foldl_cons]
    change (run (s.map (renumber (n + j))) a).getD (shift (n + j) C.output) false =
      (run s (a ++ [value g a])).getD C.output false
    rw [← ha]
    simpa using run_skip a (value g a) s []
      (fun q hq => hmin.1 q (hs _ hq))
      (fun q hq => ha ▸ hskip q (hs _ hq))
      (fun hh => hout (ha.symm.trans hh.symm))
  have hsize := hmin.2 D hf he
  simp [D, Circuit.size, hgs] at hsize

private def reads (gs : List Gate) (i : ℕ) : ℕ :=
  (gs.filter fun g => (inputs g).contains i).length

private lemma reads_pos {gs : List Gate} {i : ℕ} :
    0 < reads gs i ↔ ∃ g ∈ gs, i ∈ inputs g := by
  simp only [reads, List.length_pos_iff_exists_mem, List.mem_filter, List.contains_iff_mem]

private lemma run_congr (gs : List Gate) (a b : List Bool) (i : ℕ)
    (hlen : a.length = b.length) (he : ∀ j ≠ i, a.getD j false = b.getD j false)
    (hlegal : ∀ g ∈ gs, Legal g) (hskip : ∀ g ∈ gs, i ∉ inputs g) :
    ∀ j ≠ i, (run gs a).getD j false = (run gs b).getD j false := by
  induction gs generalizing a b with
  | nil => exact he
  | cons g gs ih =>
    have hv : value g a = value g b := by
      unfold value
      rw [eval_inputs (hlegal g (by simp)), eval_inputs (hlegal g (by simp))]
      congr 1
      exact List.map_congr_left (fun j hj => he j (fun h => hskip g (by simp) (h ▸ hj)))
    change ∀ j ≠ i, (run gs (a ++ [value g a])).getD j false =
      (run gs (b ++ [value g b])).getD j false
    apply ih _ _ (by simp [hlen]) ?_
      (fun h hh => hlegal h (List.mem_cons_of_mem _ hh))
      (fun h hh => hskip h (List.mem_cons_of_mem _ hh))
    intro j hj
    by_cases h : j < a.length
    · rw [getD_left _ _ h, getD_left _ _ (hlen ▸ h), he j hj]
    · have ha := Nat.le_of_not_lt h
      rw [getD_right _ _ ha, getD_right _ _ (hlen ▸ ha), hv, hlen]


-- Each gate contributes at most the number of effective input slots it has.
private lemma sum_reads (gs : List Gate) (S : Finset ℕ) :
    (∑ i ∈ S, reads gs i) ≤ 2 * gs.length := by
  induction gs with
  | nil => simp [reads]
  | cons g gs ih =>
    have hcons (i : ℕ) : reads (g :: gs) i =
        (if i ∈ inputs g then 1 else 0) + reads gs i := by
      by_cases hi : i ∈ inputs g <;> simp [reads, hi, Nat.add_comm]
    have hrow : (∑ i ∈ S, if i ∈ inputs g then 1 else 0) ≤ 2 := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.mul_one]
      calc
        (S.filter fun i => i ∈ inputs g).card ≤ (inputs g).toFinset.card := by
          apply Finset.card_le_card
          intro i hi
          exact List.mem_toFinset.mpr (Finset.mem_filter.mp hi).2
        _ ≤ (inputs g).length := List.toFinset_card_le _
        _ ≤ 2 := inputs_length g
    simp only [hcons, Finset.sum_add_distrib, List.length_cons]
    omega

private lemma input_bound {n : ℕ} {C : Circuit} (hmin : IsMinimalCircuit n C) :
    (∑ v : Fin n, reads C.gates v.val) ≤ C.size + 1 := by
  have hall := sum_reads C.gates (Finset.range (n + C.size))
  change (∑ i ∈ Finset.range (n + C.size), reads C.gates i) ≤ 2 * C.size at hall
  rw [Finset.sum_range_add, ← Fin.sum_univ_eq_sum_range] at hall
  let R := (Finset.range C.size).erase (C.output - n)
  have hcard : C.size ≤ R.card + 1 := by
    by_cases h : C.output - n ∈ Finset.range C.size
    · simpa [R] using (Finset.card_erase_add_one h).ge
    · simp [R, Finset.erase_eq_of_notMem h]
  have hR : R.card ≤ ∑ j ∈ Finset.range C.size, reads C.gates (n + j) := by
    calc
      R.card = ∑ _j ∈ R, 1 := Finset.card_eq_sum_ones R
      _ ≤ ∑ j ∈ R, reads C.gates (n + j) := by
        apply Finset.sum_le_sum
        intro j hj
        have ⟨hne, hlt⟩ := Finset.mem_erase.mp hj
        exact reads_pos.mpr (gate_read hmin (Finset.mem_range.mp hlt) (by omega))
      _ ≤ ∑ j ∈ Finset.range C.size, reads C.gates (n + j) :=
        Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  omega

private lemma circuit_input {n : ℕ} (C : Circuit) (x : Fin n → Bool) (h : C.output < n) :
    circuitFun n C x = x ⟨C.output, h⟩ := by
  change (run C.gates (List.ofFn x)).getD C.output false = _
  rw [run_prefix _ _ (by simpa using h)]
  simp [List.getD_eq_getElem?_getD, h]

private lemma input_read {n : ℕ} {C : Circuit} (hf : FanInTwo C) (hout : n ≤ C.output)
    (v : Fin n) {x y : Fin n → Bool} (hxy : ∀ w ≠ v, x w = y w)
    (hne : circuitFun n C x ≠ circuitFun n C y) :
    0 < reads C.gates v.val := by
  by_contra! h
  have hskip : ∀ g ∈ C.gates, v.val ∉ inputs g := by
    intro g hg hv
    exact (Nat.not_lt_of_ge h) (reads_pos.mpr ⟨g, hg, hv⟩)
  apply hne
  exact run_congr C.gates (List.ofFn x) (List.ofFn y) v.val (by simp) (by
    intro i hi
    by_cases hlt : i < n
    · simpa [List.getD_eq_getElem?_getD, hlt] using
        hxy ⟨i, hlt⟩ (fun h => hi (congrArg Fin.val h))
    · simp [List.getD_eq_getElem?_getD, hlt])
    hf hskip C.output (by
      have hv := v.isLt
      omega)

private lemma degree_eq_ncard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : G.degree v = (G.neighborSet v).ncard := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
    SimpleGraph.coe_neighborFinset]

private lemma edge_cover_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (hcover : ∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S) :
    G.edgeFinset.card ≤ ∑ v ∈ S, G.degree v := by
  classical
  calc
    G.edgeFinset.card ≤ (S.biUnion (fun v => G.incidenceFinset v)).card := by
      apply Finset.card_le_card
      intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        apply Finset.mem_biUnion.mpr
        rcases hcover u v hadj with hu | hv
        · exact ⟨u, hu, SimpleGraph.mem_incidenceFinset.mpr
            (G.mk'_mem_incidenceSet_left_iff.mpr hadj)⟩
        · exact ⟨v, hv, SimpleGraph.mem_incidenceFinset.mpr
            (G.mk'_mem_incidenceSet_right_iff.mpr hadj)⟩
    _ ≤ ∑ v ∈ S, G.degree v := by
      simpa only [SimpleGraph.card_incidenceFinset_eq_degree] using
        (Finset.card_biUnion_le (s := S) (t := fun v => G.incidenceFinset v))

private lemma essential {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (v : Fin n)
    (h : v ∈ A ∨ ∃ w ∉ A, G.Adj v w) :
    ∃ x y : Fin n → Bool, (∀ w ≠ v, x w = y w) ∧
      graphFun G A x ≠ graphFun G A y := by
  rcases h with hv | ⟨w, hw, hvw⟩
  · refine ⟨fun t => decide (t = v), fun _ => false, fun t ht => by simp [ht], ?_⟩
    simp [graphFun, hv]
  · refine ⟨fun t => decide (t = v ∨ t = w), fun t => decide (t = w),
      fun t ht => by simp [ht], ?_⟩
    have ht : ∃ a b, G.Adj a b ∧ decide (a = v ∨ a = w) = true ∧
        decide (b = v ∨ b = w) = true := ⟨v, w, hvw, by simp, by simp⟩
    have hf : ¬ ∃ a ∈ A, decide (a = w) = true := by simpa using hw
    have he : ¬ ∃ a b, G.Adj a b ∧ decide (a = w) = true ∧ decide (b = w) = true := by
      rintro ⟨a, b, hab, ha, hb⟩
      simp only [decide_eq_true_eq] at ha hb
      subst a
      subst b
      exact G.ne_of_adj hab rfl
    simp only [graphFun, decide_eq_true ht, decide_eq_false hf, decide_eq_false he,
      Bool.or_true, Bool.or_false]
    decide

private lemma solve (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (C : Circuit)
    (hdeg : ∀ v ∉ A, (G.neighborSet v).ncard = 3)
    (hiso : ∀ u v, G.Adj u v → u ∉ A)
    (hedge : ∃ u v, G.Adj u v)
    (hmin : IsMinimalCircuit n C) (hfun : circuitFun n C = graphFun G A)
    (hsmall : ∀ S : Finset (Fin n), Disjoint A S →
      (∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S) →
      C.size + 1 < A.card + G.edgeFinset.card + S.card) :
    ∃ u v, G.Adj u v ∧ reads C.gates u.val ≤ 2 ∧ reads C.gates v.val ≤ 2 := by
  have hd v (hv : v ∉ A) : G.degree v = 3 := (degree_eq_ncard G v).trans (hdeg v hv)
  have he v : ∃ x y : Fin n → Bool, (∀ w ≠ v, x w = y w) ∧
      circuitFun n C x ≠ circuitFun n C y := by
    rw [hfun]
    apply essential G A v
    by_cases hv : v ∈ A
    · exact Or.inl hv
    · obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [hd v hv]; decide)
      exact Or.inr ⟨w, hiso _ _ hw.symm, hw⟩
  have hout : n ≤ C.output := by
    by_contra! h
    let out : Fin n := ⟨C.output, h⟩
    obtain ⟨u, v, huv⟩ := hedge
    have hne : ∃ w : Fin n, w ≠ out := by
      by_cases hu : u = out
      · exact ⟨v, fun hv => huv.ne (hu.trans hv.symm)⟩
      · exact ⟨u, hu⟩
    obtain ⟨w, hw⟩ := hne
    obtain ⟨x, y, hxy, hdiff⟩ := he w
    exact hdiff ((circuit_input C x h).trans ((hxy out (Ne.symm hw)).trans
      (circuit_input C y h).symm))
  have hp (v : Fin n) : 0 < reads C.gates v.val := by
    obtain ⟨x, y, hxy, hdiff⟩ := he v
    exact input_read hmin.1 hout v hxy hdiff
  by_contra! hn
  let S : Finset (Fin n) := Finset.univ.filter fun v => v ∉ A ∧ 2 < reads C.gates v.val
  have hs v : v ∈ S ↔ v ∉ A ∧ 2 < reads C.gates v.val := by simp [S]
  have hdis : Disjoint A S :=
    Finset.disjoint_left.mpr (fun _ hv hS => ((hs _).mp hS).1 hv)
  have hcov u v (huv : G.Adj u v) : u ∈ S ∨ v ∈ S := by
    by_cases hu : 2 < reads C.gates u.val
    · exact Or.inl ((hs u).mpr ⟨hiso _ _ huv, hu⟩)
    · exact Or.inr ((hs v).mpr ⟨hiso _ _ huv.symm, hn u v huv (by omega)⟩)
  have hE : G.edgeFinset.card ≤ 3 * S.card := by
    calc
      _ ≤ ∑ v ∈ S, G.degree v := edge_cover_bound G S hcov
      _ = 3 * S.card := by
        rw [Finset.sum_congr rfl (fun v hv => hd v ((hs v).mp hv).1)]
        simp [Nat.mul_comm]
  let B : Finset (Fin n) := Finset.univ \ A
  have hB : B.card + A.card = n := by
    simpa [B] using (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A))
  -- Vertices in A are isolated, and each remaining vertex has degree three.
  have hdegree :
      2 * G.edgeFinset.card = 3 * B.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    calc
      (∑ v : Fin n, G.degree v) = ∑ v : Fin n, if v ∉ A then 3 else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv : v ∈ A
        · have hz := (G.degree_eq_zero v).mpr (fun w h => hiso v w h hv)
          simp [hv, hz]
        · simp [hv, hd v hv]
      _ = 3 * B.card := by
        rw [← Finset.sum_filter]
        simp [B, Finset.sdiff_eq_filter, Nat.mul_comm]
  have hlower : n + 2 * S.card ≤ ∑ v : Fin n, reads C.gates v.val := by
    calc
      n + 2 * S.card = ∑ v : Fin n, (1 + if v ∈ S then 2 else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp [Nat.mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro v _
        by_cases hv : v ∈ S
        · have hh := ((hs v).mp hv).2
          simp only [hv, ite_true]
          omega
        · have hh := hp v
          simp only [hv, ite_false, add_zero]
          omega
  have hupper := input_bound hmin
  have hstrict := hsmall S hdis hcov
  omega

end PEqualNP.Outside.L_meta_8953.twoLow


theorem PEqualNP.Outside.L_meta_8953.twoLow :
    ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [x3 : DecidableRel x2.Adj] (x4 : Finset (Fin x1)) (x5 : PEqualNP.CircuitLowerBounds.Circuit), (∀ x6 ∉ x4, (x2.neighborSet x6).ncard = (3 : ℕ)) → (∀ (x7 x8 : Fin x1), x2.Adj x7 x8 → x7 ∉ x4) → (∃ (x8 : Fin x1) (x9 : Fin x1), x2.Adj x8 x9) → PEqualNP.MetaComplexity.IsMinimalCircuit x1 x5 → PEqualNP.MetaComplexity.circuitFun x1 x5 = PEqualNP.MetaComplexity.NestedCover.graphFun x2 x4 → (∀ (x11 : Finset (Fin x1)), Disjoint x4 x11 → (∀ (x13 x14 : Fin x1), x2.Adj x13 x14 → x13 ∈ x11 ∨ x14 ∈ x11) → x5.size + (1 : ℕ) < x4.card + x2.edgeFinset.card + x11.card) → ∃ (x12 : Fin x1) (x13 : Fin x1), x2.Adj x12 x13 ∧ (List.filter (fun (x14 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x14.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x14.inputs).contains ↑x12) x5.gates).length ≤ (2 : ℕ) ∧ (List.filter (fun (x14 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x14.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x14.inputs).contains ↑x13) x5.gates).length ≤ (2 : ℕ) := by
  exact PEqualNP.Outside.L_meta_8953.twoLow.solve
namespace PEqualNP.Outside.L_meta_8953.Normal
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
variable {n:Nat} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (A:Finset (Fin n))
def lowPair (C:Circuit) :=
 let count (u:Fin n) := (C.gates.filter fun g=>(g.inputs.take (bif g.op.eval [false] then 1 else 2)).contains u.val).length
 ∃u v,G.Adj u v ∧ count u ≤ 2 ∧ count v ≤ 2
theorem minRestriction
    (nb:¬G.Colorable 2) (deg:∀i∉A,(G.neighborSet i).ncard=3)
    (iso:∀i j,G.Adj i j → i∉A) (edge:∃u v,G.Adj u v) :
    (∀ C:Circuit,FanInTwo C → (∀x:Fin n→Bool,C.eval (List.ofFn x)=graphFun G A x) →
      priceSmall G A C → fewAlias G C → cofactorWin G A C) ↔
    (∀ C:Circuit, IsMinimalCircuit n C → circuitFun n C=graphFun G A →
      lowPair G C → priceSmall G A C → fewAlias G C → cofactorWin G A C) := by
  classical
  constructor
  · intro h C hm eq _ cheap al
    exact h C hm.1 (congrFun eq) cheap al
  · intro h C fan ev _ _
    let f:=graphFun G A
    have reach : ∃s,HasCircuitSize n f s := ⟨C.size,C,fan,le_rfl,ev⟩
    obtain ⟨D,df,ds,de⟩:=Nat.find_spec reach
    have optD : IsMinimalCircuit n D := by
      refine ⟨df,?_⟩
      intro E ef eq
      have hE:HasCircuitSize n f E.size := ⟨E,ef,le_rfl,fun x=>(congrFun eq x).trans (de x)⟩
      exact le_trans ds (Nat.find_min' reach hE)
    have deq:circuitFun n D=graphFun G A:=funext de
    have decrease:D.size≤C.size:=le_trans ds (Nat.find_min' reach (show HasCircuitSize n f C.size from ⟨C,fan,le_rfl,ev⟩))
    have win : cofactorWin G A D := by
      apply (invert G A D nb deg iso edge df de).1
      intro small al
      apply h D optD deq _ small al
      apply PEqualNP.Outside.L_meta_8953.twoLow n G A D deg iso edge optD deq
      intro T _ cover
      have co :G.edgeSet.ncard=G.edgeFinset.card := by rw [←SimpleGraph.coe_edgeFinset,Set.ncard_coe_finset]
      simpa only [co] using small T cover
    obtain ⟨u,v,uv,k,ku,ck⟩:=win
    exact ⟨u,v,uv,k,by omega,ck⟩
end PEqualNP.Outside.L_meta_8953.Normal
