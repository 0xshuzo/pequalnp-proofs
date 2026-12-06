import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2220_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

private abbrev Query (n m : ℕ) := Fin n × Fin m

private def val {n m : ℕ} (g : List Gate) (i : ℕ) (x : Query n m) : Bool :=
  (Circuit.wires ⟨g,0⟩ (PEqualNP.Represents.oneEach x.1 x.2)).getD i false

private lemma wire_len (g : List Gate) (x : List Bool) :
    (Circuit.wires ⟨g,0⟩ x).length = x.length+g.length := by
  induction g generalizing x with
  | nil => simp [Circuit.wires]
  | cons a g ih =>
    simp only [Circuit.wires, List.foldl_cons]
    change (Circuit.wires ⟨g,0⟩ (x ++ [_])).length = _
    rw [ih]
    simp
    omega

private lemma wire_get (g : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (Circuit.wires ⟨g,0⟩ x).getD i false = x.getD i false := by
  induction g generalizing x with
  | nil => rfl
  | cons a g ih =>
    change (Circuit.wires ⟨g,0⟩ (x++[_])).getD i false = _
    rw [ih _ (by simp; omega)]
    exact List.getD_append _ _ _ _ hi

private lemma val_old {n m : ℕ} (p q : List Gate) (i : ℕ)
    (hi : i < n+m+p.length) (x : Query n m) : val (p++q) i x = val p i x := by
  unfold val Circuit.wires
  rw [List.foldl_append]
  apply wire_get
  change i < (Circuit.wires ⟨p,0⟩ (PEqualNP.Represents.oneEach x.1 x.2)).length
  simpa [wire_len, PEqualNP.Represents.oneEach] using hi

private lemma val_gate {n m : ℕ} (p : List Gate) (g : Gate) (x : Query n m) :
    val (p++[g]) (n+m+p.length) x = g.op.eval (g.inputs.map (fun i => val p i x)) := by
  have h : (Circuit.wires ⟨p,0⟩ (PEqualNP.Represents.oneEach x.1 x.2)).length =
      n+m+p.length := by simp [wire_len, PEqualNP.Represents.oneEach]
  simp only [val, Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil] at h ⊢
  rw [← h]
  simp

private def legal (N : ℕ) (g : List Gate) : Prop :=
  (∀ z ∈ g, (z.op = .and ∨ z.op = .or) ∧ z.inputs.length ≤ 2) ∧ ReadsBack N ⟨g,0⟩

private lemma legal_push {N : ℕ} {p : List Gate} (hp : legal N p) (g : Gate)
    (hg : (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
    (hb : ∀ i ∈ g.inputs, i < N+p.length) : legal N (p++[g]) := by
  refine ⟨?_,?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hp.1 z hz
    · rw [List.mem_singleton] at hz
      exact hz ▸ hg
  · intro j hj i hi
    change i ∈ ((p++[g]).getD j ⟨.or,[]⟩).inputs at hi
    by_cases h : j < p.length
    · rw [List.getD_append _ _ _ _ h] at hi
      exact hp.2 j h i hi
    · have he : j = p.length := by simp only [List.length_append,List.length_singleton] at hj; omega
      subst j
      simp at hi
      exact hb i hi

private def Has {n m : ℕ} (p : List Gate) (i : ℕ) (f : Query n m → Bool) : Prop :=
  i < n+m+p.length ∧ ∀ x, val p i x = f x

private lemma keep {n m : ℕ} {p : List Gate} {i : ℕ} {f : Query n m → Bool}
    (h : Has p i f) (q : List Gate) : Has (p++q) i f := by
  refine ⟨?_,fun x => (val_old p q i h.1 x).trans (h.2 x)⟩
  have hb := h.1
  simp only [List.length_append]
  omega

private lemma left_wire {n m : ℕ} (p : List Gate) (i : Fin n) :
    Has p i.val (fun x : Query n m => decide (i = x.1)) := by
  refine ⟨by have := i.isLt; omega, ?_⟩
  intro x
  unfold val
  rw [wire_get p _ _ (by simp [PEqualNP.Represents.oneEach]; have := i.isLt; omega)]
  simp only [PEqualNP.Represents.oneEach]
  rw [List.getD_append _ _ _ _ (by simpa using i.isLt)]
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt)]
  simp

private lemma right_wire {n m : ℕ} (p : List Gate) (i : Fin m) :
    Has p (n+i.val) (fun x : Query n m => decide (i = x.2)) := by
  refine ⟨by have := i.isLt; omega, ?_⟩
  intro x
  unfold val
  rw [wire_get p _ _ (by simp [PEqualNP.Represents.oneEach])]
  simp only [PEqualNP.Represents.oneEach, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp)]
  simp

private def bin (b : Bool) (x y : Bool) := if b then x && y else x || y

private def gate (b : Bool) (i j : ℕ) : Gate := ⟨if b then .and else .or,[i,j]⟩

private lemma add_bin {n m : ℕ} {p : List Gate} {i j : ℕ} {f h : Query n m → Bool}
    (b : Bool) (hi : Has p i f) (hj : Has p j h) :
    Has (p++[gate b i j]) (n+m+p.length) (fun x => bin b (f x) (h x)) := by
  refine ⟨by simp, ?_⟩
  intro x
  rw [val_gate]
  cases b <;> simp [gate, GateOp.eval, bin, hi.2, hj.2]

private lemma legal_bin {N : ℕ} {p : List Gate} (h : legal N p) (b : Bool) {i j : ℕ}
    (hi : i < N+p.length) (hj : j < N+p.length) : legal N (p++[gate b i j]) := by
  apply legal_push h
  · cases b <;> simp [gate]
  · intro k hk
    change k ∈ [i,j] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> assumption

private def Gen {n m : ℕ} (p : List Gate) (budget : ℕ) (f : Query n m → Bool) : Prop :=
  ∀ q, legal (n+m) (p++q) → ∃ r i, legal (n+m) ((p++q)++r) ∧ r.length ≤ budget ∧
    Has ((p++q)++r) i f

private lemma from_wire {n m : ℕ} {p : List Gate} {i : ℕ} {f : Query n m → Bool}
    (h : Has p i f) : Gen p 0 f := by
  intro q hq
  exact ⟨[],i,by simpa using hq,by simp,by simpa using keep h q⟩

private lemma gen_le {n m : ℕ} {p : List Gate} {b c : ℕ} {f : Query n m → Bool}
    (h : Gen p b f) (hbc : b ≤ c) : Gen p c f := by
  intro q hq
  obtain ⟨r,i,hr,hl,hi⟩ := h q hq
  exact ⟨r,i,hr,hl.trans hbc,hi⟩

private lemma gen_eq {n m : ℕ} {p : List Gate} {b : ℕ} {f g : Query n m → Bool}
    (h : Gen p b f) (e : ∀ x, f x = g x) : Gen p b g := by
  intro q hq
  obtain ⟨r,i,hr,hl,hi⟩ := h q hq
  exact ⟨r,i,hr,hl,hi.1,fun x => (hi.2 x).trans (e x)⟩

private lemma gen_bin {n m : ℕ} {p : List Gate} {a b : ℕ} {f g : Query n m → Bool}
    (x : Bool) (hf : Gen p a f) (hg : Gen p b g) :
    Gen p (a+b+1) (fun y => bin x (f y) (g y)) := by
  intro q hq
  obtain ⟨r,i,hr,hrl,hi⟩ := hf q hq
  obtain ⟨s,j,hs,hsl,hj⟩ := hg (q++r) (by simpa only [List.append_assoc] using hr)
  simp only [← List.append_assoc] at hs hj
  have hi' := keep hi s
  refine ⟨r++s++[gate x i j],n+m+(((p++q)++r)++s).length,?_,?_,?_⟩
  · simpa only [List.append_assoc] using legal_bin hs x hi'.1 hj.1
  · simp only [List.length_append,List.length_singleton]
    omega
  · simpa only [List.append_assoc] using add_bin x hi' hj

private lemma gen_any_list {n m : ℕ} {p : List Gate} {z : ℕ} {α : Type}
    (hz : Has p z (fun _ : Query n m => false)) (f : α → Query n m → Bool)
    (xs : List α) (w : α → ℕ) (hi : ∀ i ∈ xs, Has p (w i) (f i)) :
    Gen p (xs.length-1) (fun x => xs.any (fun i => f i x)) := by
  induction xs with
  | nil => simpa using from_wire hz
  | cons a xs ih =>
    cases xs with
    | nil => simpa using from_wire (hi a (by simp))
    | cons b xs =>
      have hx := gen_bin false (from_wire (hi a (by simp)))
        (ih (fun i hm => hi i (List.mem_cons_of_mem _ hm)))
      simpa [bin,Nat.add_comm] using hx

private lemma gen_any {n m : ℕ} {p : List Gate} {z : ℕ} {α : Type}
    (hz : Has p z (fun _ : Query n m => false)) (f : α → Query n m → Bool)
    (s : Finset α) (w : α → ℕ) (hi : ∀ i ∈ s, Has p (w i) (f i)) :
    Gen p (s.card-1) (fun x => decide (∃ i ∈ s, f i x = true)) := by
  classical
  have h := gen_any_list hz f s.toList w (fun i hm => hi i (Finset.mem_toList.mp hm))
  have e (x : Query n m) :
      s.toList.any (fun i => f i x) = decide (∃ i ∈ s, f i x = true) := by
    apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true]
  simpa only [Finset.length_toList,e] using h

private lemma gen_union {n m : ℕ} {p : List Gate} {z : ℕ} {α : Type}
    (hz : Has p z (fun _ : Query n m => false)) (f : α → Query n m → Bool)
    (s : Finset α) (b : α → ℕ) (hi : ∀ i ∈ s, Gen p (b i) (f i)) :
    Gen p (∑ i ∈ s, (b i+1)) (fun x => decide (∃ i ∈ s, f i x = true)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using from_wire hz
  | insert a s ha ih =>
    have ht := gen_bin false (hi a (by simp))
      (ih (fun i hm => hi i (Finset.mem_insert_of_mem hm)))
    have e (x : Query n m) :
        bin false (f a x) (decide (∃ i ∈ s, f i x = true)) =
          decide (∃ i ∈ insert a s, f i x = true) := by
      apply Bool.eq_iff_iff.mpr
      simp [bin,Finset.mem_insert,exists_eq_or_imp]
    simpa only [e,Finset.sum_insert ha, Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

private lemma gen_many {n m : ℕ} {p : List Gate} {α : Type} (s : Finset α)
    (f : α → Query n m → Bool) (b : α → ℕ) (hi : ∀ i ∈ s, Gen p (b i) (f i))
    (hp : legal (n+m) p) :
    ∃ (q : List Gate) (v : α → ℕ), legal (n+m) (p++q) ∧ q.length ≤ ∑ i ∈ s, b i ∧
      ∀ i ∈ s, Has (p++q) (v i) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[],fun _ => 0,by simpa using hp,by simp,by simp⟩
  | insert a s ha ih =>
    obtain ⟨q,v,hq,hql,hv⟩ := ih (fun i hm => hi i (Finset.mem_insert_of_mem hm))
    obtain ⟨r,j,hr,hrl,hj⟩ := hi a (by simp) q hq
    refine ⟨q++r,fun i => if i = a then j else v i,?_,?_,?_⟩
    · simpa only [List.append_assoc] using hr
    · simp only [List.length_append, Finset.sum_insert ha]
      omega
    · intro i hm
      by_cases h : i = a
      · subst i
        simpa only [ite_true, List.append_assoc] using hj
      · simpa only [h, ite_false, List.append_assoc] using
          keep (hv i (Finset.mem_of_mem_insert_of_ne hm h)) r


private def Growth (N : ℕ) (G H : List Gate) (c : ℕ) :=
  ∃ E : List Gate, H = G++E ∧ legal N H ∧ E.length ≤ c

private theorem grow_self {N : ℕ} {G : List Gate} (hG : legal N G) (b : ℕ) : Growth N G G b :=
  ⟨[],by simp,hG,by simp⟩

private theorem grow_more {N a b : ℕ} {G H : List Gate} (h : Growth N G H a) (hL : a ≤ b) : Growth N G H b :=
  ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1,h.choose_spec.2.2.trans hL⟩

private theorem grow_chain {N a b : ℕ} {G H J : List Gate}
    (h : Growth N G H a) (h' : Growth N H J b) : Growth N G J (a+b) := by
  obtain ⟨E,rfl,h₁,hE⟩ := h
  obtain ⟨F,rfl,h₂,hF⟩ := h'
  exact ⟨E++F,by rw [List.append_assoc],h₂,by simpa using Nat.add_le_add hE hF⟩

private abbrev Carry {n m : ℕ} (G : List Gate) (f : Query n m → Bool) := ∃ i, Has G i f

private theorem carry_same {n m : ℕ} {G : List Gate} {f g : Query n m → Bool}
    (h : Carry G f) (e : ∀ x, f x = g x) : Carry G g := funext e ▸ h

private theorem carry_after {n m s : ℕ} {G H : List Gate} {f : Query n m → Bool}
    (hG : Growth (n+m) G H s) (hf : Carry G f) : Carry H f := by
  obtain ⟨E,rfl,_,_⟩ := hG
  obtain ⟨i,hi⟩ := hf
  exact ⟨i,keep hi E⟩

private theorem grow_or {n m : ℕ} {G : List Gate} {f h : Query n m → Bool} (hG : legal (n+m) G)
    (hf : Carry G f) (hh : Carry G h) :
    ∃ H, Growth (n+m) G H 1 ∧ Carry H (fun x => f x || h x) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hh
  exact ⟨G++[gate false i j],⟨_,rfl,legal_bin hG false hi.1 hj.1,le_rfl⟩,
    n+m+G.length,by simpa only [bin,Bool.false_eq_true,if_false] using add_bin false hi hj⟩

private theorem consts (n m : ℕ) :
    ∃ G, legal (n+m) G ∧ G.length = 2 ∧ ∀ b, Carry G (fun _ : Query n m => b) := by
  let F : Gate := ⟨.or,[]⟩
  let T : Gate := ⟨.and,[]⟩
  have h0 : legal (n+m) ([] : List Gate) := by simp [legal,ReadsBack]
  have h1 := legal_push h0 F (by simp [F]) (by simp [F])
  have h2 := legal_push h1 T (by simp [T]) (by simp [T])
  have valF : Has [F] (n+m) (fun _ : Query n m => false) := by
    refine ⟨by simp,fun x => ?_⟩
    simpa [F,GateOp.eval] using val_gate ([] : List Gate) F x
  have valT : Has [F,T] (n+m+1) (fun _ : Query n m => true) := by
    refine ⟨by simp,fun x => ?_⟩
    simpa [T,GateOp.eval] using val_gate [F] T x
  refine ⟨[F,T],h2,rfl,fun b => ?_⟩
  cases b
  · exact ⟨_,keep valF [T]⟩
  · exact ⟨_,valT⟩

private inductive Tree (α : Type) where
  | leaf (i : α)
  | fork (l r : Tree α)

private def crown {α : Type} [DecidableEq α] : Tree α → Finset α
  | .leaf i => {i}
  | .fork L R => crown L ∪ crown R

private def branches {α : Type} [DecidableEq α] : Tree α → Finset (Finset α)
  | .leaf i => {{i}}
  | .fork L R => insert (crown L∪crown R) (branches L∪branches R)

private def Split {α : Type} [DecidableEq α] : Tree α → Prop
  | .leaf _ => True
  | .fork L R => Split L ∧ Split R ∧ Disjoint (crown L) (crown R)

private theorem crown_hit {α : Type} [DecidableEq α] (T : Tree α) : (crown T).Nonempty := by
  induction T with
  | leaf i => exact ⟨i,Finset.mem_singleton_self _⟩
  | fork L R hL hR => obtain ⟨i,hi⟩ := hL; exact ⟨i,Finset.mem_union_left _ hi⟩

private theorem own_branch {α : Type} [DecidableEq α] (T : Tree α) : crown T ∈ branches T := by
  cases T <;> simp [crown,branches]

private def Laminar {α : Type} [DecidableEq α] (F : Finset (Finset α)) :=
  ∀ s∈F, ∀ t∈F, Disjoint s t ∨ s ⊆ t ∨ t ⊆ s

private theorem laminar_tree {α : Type} [DecidableEq α] (F : Finset (Finset α)) (hf : Laminar F)
    (U : Finset α) (hu : U.Nonempty) : ∃ T : Tree α, Split T ∧ crown T = U ∧
      ∀ S∈F, S.Nonempty → S ⊆ U → S ∈ branches T := by
  classical
  induction U using Finset.strongInductionOn
  · rename_i U ih
    obtain ⟨a,ha⟩ := hu
    by_cases h : U = {a}
    · refine ⟨.leaf a,trivial,h.symm,fun S _ hs hS => ?_⟩
      obtain ⟨x,hx⟩ := hs
      have hx' : x=a := Finset.mem_singleton.mp (h ▸ hS hx)
      subst x
      have ht : S⊆{a} := h ▸ hS
      have e : S={a} := ht.antisymm (Finset.singleton_subset_iff.mpr hx)
      simp [branches,e]
    let proper := F.filter (fun S => S.Nonempty ∧ S ⊂ U)
    have wk : ∃ W : Finset α, W.Nonempty ∧ W ⊂ U ∧
        ∀ S∈F, S.Nonempty → S ⊂ U → (S ⊆ W ∨ Disjoint S W) := by
      by_cases hP : proper.Nonempty
      · obtain ⟨W,hW,hmax⟩ := Finset.exists_max_image proper Finset.card hP
        obtain ⟨hw,he,hsub⟩ := Finset.mem_filter.mp hW
        refine ⟨W,he,hsub,fun S hS hN ht => ?_⟩
        rcases hf S hS W hw with hd|hs|hs
        · exact Or.inr hd
        · exact Or.inl hs
        · have le := hmax S (Finset.mem_filter.mpr ⟨hS,hN,ht⟩)
          exact Or.inl (Finset.eq_of_subset_of_card_le hs le).symm.subset
      · have he : ¬ ∃ S, S∈F ∧ S.Nonempty ∧ S ⊂ U := fun ⟨S,hs,he,ht⟩ =>
          hP ⟨S,Finset.mem_filter.mpr ⟨hs,he,ht⟩⟩
        exact ⟨{a},⟨a,Finset.mem_singleton_self _⟩,
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr ha,Ne.symm h⟩,
          fun S hS hN ht => (he ⟨S,hS,hN,ht⟩).elim⟩
    obtain ⟨W,hW,hsmall,hsep⟩ := wk
    let R := U\W
    have hR : R.Nonempty := by
      by_contra hn
      exact hsmall.ne ((Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hn)).antisymm hsmall.subset).symm
    have hsR : R ⊂ U := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.sdiff_subset,?_⟩
      intro he
      obtain ⟨x,hx⟩ := hW
      exact (Finset.mem_sdiff.mp (he.symm ▸ hsmall.subset hx : x∈R)).2 hx
    obtain ⟨T,hT,hTc,hTl⟩ := ih W hsmall hW
    obtain ⟨P,hP,hPc,hPl⟩ := ih R hsR hR
    have e : W∪R=U := by rw [Finset.union_comm,Finset.sdiff_union_of_subset hsmall.subset]
    refine ⟨.fork T P,⟨hT,hP,by rw [hTc,hPc]; exact Finset.sdiff_disjoint.symm⟩,by
      change crown T ∪ crown P = U
      rw [hTc,hPc,e],?_⟩
    intro S hS hN hs
    simp only [branches,hTc,hPc,e,Finset.mem_insert,Finset.mem_union]
    by_cases hs' : S=U
    · exact Or.inl hs'
    · rcases hsep S hS hN (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hs'⟩) with hk|hd
      · exact Or.inr (Or.inl (hTl S hS hN hk))
      · exact Or.inr (Or.inr (hPl S hS hN fun i hi => Finset.mem_sdiff.mpr ⟨hs hi,fun h' =>
          Finset.disjoint_left.mp hd hi h'⟩))

private def bitOf {α : Type} [DecidableEq α] {n m : ℕ} (read : Query n m → α) (S : Finset α)
    (x : Query n m) : Bool := decide (read x ∈ S)

private theorem bottom_up {α : Type} [DecidableEq α] {n m : ℕ} (read : Query n m → α)
    (atoms : ∀ G i, Carry G (bitOf read {i})) (T : Tree α) (ht : Split T)
    (G : List Gate) (hG : legal (n+m) G) :
    ∃ H, Growth (n+m) G H ((crown T).card-1) ∧
      ∀ S∈branches T, Carry H (bitOf read S) := by
  induction T generalizing G with
  | leaf i =>
    refine ⟨G,grow_self hG _,fun S hS => ?_⟩
    have he : S={i} := Finset.mem_singleton.mp hS
    exact he.symm ▸ atoms G i
  | fork L R ihL ihR =>
    obtain ⟨hL,hR,hd⟩ := ht
    obtain ⟨I,hI,rI⟩ := ihL hL G hG
    obtain ⟨J,hJ,rJ⟩ := ihR hR I hI.choose_spec.2.1
    obtain ⟨H,hH,hi⟩ := grow_or hJ.choose_spec.2.1
      (carry_after hJ (rI _ (own_branch L))) (rJ _ (own_branch R))
    have hcount :
        (crown L).card-1+((crown R).card-1)+1 ≤ (crown (.fork L R)).card-1 := by
      change _ ≤ (crown L∪crown R).card-1
      rw [Finset.card_union_of_disjoint hd]
      have hL := Finset.card_pos.mpr (crown_hit L)
      have hR := Finset.card_pos.mpr (crown_hit R)
      omega
    refine ⟨H,grow_more (grow_chain (grow_chain hI hJ) hH) hcount,fun S hS => ?_⟩
    rcases Finset.mem_insert.mp hS with rfl|hS
    · exact carry_same hi (fun x => by
        by_cases hL : read x∈crown L <;> by_cases hR : read x∈crown R <;>
          simp [bitOf,Finset.mem_union,hL,hR])
    · rcases Finset.mem_union.mp hS with hS|hS
      · exact carry_after hH (carry_after hJ (rI _ hS))
      · exact carry_after hH (rJ _ hS)

private theorem complement_child {α : Type} [DecidableEq α] {n m : ℕ} (read : Query n m → α)
    {L R : Finset α} (h : Disjoint L R) (x : Query n m) :
    (!bitOf read (L∪R) x || bitOf read R x) = !bitOf read L x := by
  by_cases hl : read x ∈ L
  · have hr : read x ∉ R := fun hr => Finset.disjoint_left.mp h hl hr
    simp [bitOf,Finset.mem_union,hl,hr]
  · by_cases hr : read x ∈ R <;> simp [bitOf,Finset.mem_union,hl,hr]

private theorem top_down {α : Type} [DecidableEq α] {n m : ℕ} (read : Query n m → α)
    (T : Tree α) (ht : Split T) (G : List Gate) (hG : legal (n+m) G)
    (win : ∀ S∈branches T, Carry G (bitOf read S))
    (out : Carry G (fun x => !bitOf read (crown T) x)) :
    ∃ H, Growth (n+m) G H (2*((crown T).card-1)) ∧
      ∀ S∈branches T, Carry H (fun x => !bitOf read S x) := by
  induction T generalizing G with
  | leaf i =>
    refine ⟨G,grow_self hG _,fun S hS => ?_⟩
    have he : S={i} := Finset.mem_singleton.mp hS
    exact he.symm ▸ out
  | fork L R ihL ihR =>
    obtain ⟨hL,hR,hd⟩ := ht
    have incL (S : Finset α) (hS : S ∈ branches L) : S ∈ branches (.fork L R) :=
      Finset.mem_insert_of_mem (Finset.mem_union_left _ hS)
    have incR (S : Finset α) (hS : S ∈ branches R) : S ∈ branches (.fork L R) :=
      Finset.mem_insert_of_mem (Finset.mem_union_right _ hS)
    obtain ⟨I,hI,tI⟩ := grow_or hG out (win _ (incR _ (own_branch R)))
    have oL : Carry I (fun x => !bitOf read (crown L) x) :=
      carry_same tI (complement_child read hd)
    obtain ⟨J,hJ,tJ⟩ := grow_or hI.choose_spec.2.1 (carry_after hI out)
      (carry_after hI (win _ (incL _ (own_branch L))))
    have oR : Carry J (fun x => !bitOf read (crown R) x) :=
      carry_same tJ (fun x => by
        simpa only [crown,Finset.union_comm] using complement_child read hd.symm x)
    have hIJ := grow_chain hI hJ
    obtain ⟨K,hK,tK⟩ := ihL hL J hJ.choose_spec.2.1
      (fun S hS => carry_after hIJ (win _ (incL S hS))) (carry_after hJ oL)
    obtain ⟨H,hH,tH⟩ := ihR hR K hK.choose_spec.2.1
      (fun S hS => carry_after hK (carry_after hIJ (win _ (incR S hS)))) (carry_after hK oR)
    have budget :
        1+1+2*((crown L).card-1)+2*((crown R).card-1) ≤ 2*((crown (.fork L R)).card-1) := by
      change _ ≤ 2*((crown L∪crown R).card-1)
      rw [Finset.card_union_of_disjoint hd]
      have x := Finset.card_pos.mpr (crown_hit L)
      have y := Finset.card_pos.mpr (crown_hit R)
      omega
    have deploy := grow_chain (grow_chain hIJ hK) hH
    refine ⟨H,grow_more deploy budget,fun S hS => ?_⟩
    rcases Finset.mem_insert.mp hS with rfl|hS
    · exact carry_after deploy out
    · rcases Finset.mem_union.mp hS with hS|hS
      · exact carry_after hH (tK S hS)
      · exact tH S hS

private def Cross {α : Type} [Fintype α] [DecidableEq α] (S T : Finset α) :=
  Disjoint S T ∨ S ⊆ T ∨ T ⊆ S ∨ S∪T = Finset.univ

private def FamilyOK {α : Type} [Fintype α] [DecidableEq α] (F : Finset (Finset α)) :=
  ∀ S∈F, ∀ T∈F, Cross S T

private theorem cross_comm {α : Type} [Fintype α] [DecidableEq α] {S T : Finset α} :
    Cross S T ↔ Cross T S := by
  unfold Cross
  rw [Finset.union_comm]
  have h : Disjoint S T ↔ Disjoint T S := disjoint_comm
  tauto

private theorem cross_single {α : Type} [Fintype α] [DecidableEq α] (i : α) (S : Finset α) :
    Cross {i} S := by
  by_cases hi : i ∈ S
  · exact Or.inr (Or.inl (Finset.singleton_subset_iff.mpr hi))
  · exact Or.inl (Finset.disjoint_left.mpr fun x hx hm => hi (Finset.mem_singleton.mp hx ▸ hm))

private theorem cross_four {α : Type} [Fintype α] [DecidableEq α] (S T : Finset α) :
    Cross S T ↔ Disjoint S T ∨ Disjoint S Tᶜ ∨ Disjoint Sᶜ T ∨ Disjoint Sᶜ Tᶜ := by
  classical
  have sub (S T : Finset α) : S⊆T ↔ Disjoint S Tᶜ := by
    constructor
    · exact fun h => Finset.disjoint_left.mpr (fun _ hs hn => Finset.mem_compl.mp hn (h hs))
    · intro h x hx
      by_contra hn
      exact Finset.disjoint_left.mp h hx (Finset.mem_compl.mpr hn)
  have e : S∪T = Finset.univ ↔ Disjoint Sᶜ Tᶜ := by
    constructor
    · intro h
      apply Finset.disjoint_left.mpr
      intro x hs ht
      have hu : x∈S∪T := h.symm ▸ Finset.mem_univ _
      exact (Finset.mem_union.mp hu).elim (Finset.mem_compl.mp hs) (Finset.mem_compl.mp ht)
    · intro h
      apply Finset.eq_univ_of_forall
      intro x
      by_cases hx : x∈S
      · exact Finset.mem_union_left _ hx
      · by_cases hy : x∈T
        · exact Finset.mem_union_right _ hy
        · exact (Finset.disjoint_left.mp h (Finset.mem_compl.mpr hx) (Finset.mem_compl.mpr hy)).elim
  unfold Cross
  have d : Disjoint T Sᶜ ↔ Disjoint Sᶜ T := disjoint_comm
  rw [sub S T,sub T S,d,e]

private def away {α : Type} [Fintype α] [DecidableEq α] (r : α) (S : Finset α) :=
  if r∈S then Sᶜ else S

private theorem not_away {α : Type} [Fintype α] [DecidableEq α] (r : α) (S : Finset α) :
    r ∉ away r S := by
  by_cases h : r∈S <;> simp [away,h]

private theorem away_cross {α : Type} [Fintype α] [DecidableEq α] {S T : Finset α}
    (r : α) (h : Cross S T) : Cross (away r S) (away r T) := by
  rw [cross_four] at h ⊢
  by_cases hs : r∈S <;> by_cases ht : r∈T <;>
    simp only [away,hs,ht,if_true,if_false,compl_compl] <;> tauto

private theorem away_laminar {α : Type} [Fintype α] [DecidableEq α]
    (r : α) {F : Finset (Finset α)} (hF : FamilyOK F) : Laminar (F.image (away r)) := by
  intro A hA B hB
  obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hB
  rcases away_cross r (hF _ hs _ hT) with h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · have hr : r∈away r S∪away r T := h.symm ▸ Finset.mem_univ _
    exact ((Finset.mem_union.mp hr).elim (not_away r S) (not_away r T)).elim

private theorem bit_compl {α : Type} [Fintype α] [DecidableEq α] {n m : ℕ}
    (read : Query n m → α) (S : Finset α) (x : Query n m) :
    bitOf read Sᶜ x = !bitOf read S x := by
  by_cases h : read x∈S <;> simp [bitOf,Finset.mem_compl,h]

private def Both {α : Type} [DecidableEq α] {n m : ℕ} (G : List Gate) (read : Query n m → α)
    (S : Finset α) : Prop := Carry G (bitOf read S) ∧ Carry G (fun x => !bitOf read S x)

private theorem both_keep {α : Type} [DecidableEq α] {n m b : ℕ}
    {G H : List Gate} {read : Query n m → α} {S : Finset α} (h : Growth (n+m) G H b)
    (hs : Both G read S) : Both H read S := ⟨carry_after h hs.1,carry_after h hs.2⟩

private theorem compile_deck {a n m : ℕ} (ha : 2 ≤ a) (read : Query n m → Fin a)
    (atoms : ∀ G i, Carry G (bitOf read {i}))
    (F : Finset (Finset (Fin a))) (hF : FamilyOK F)
    (G : List Gate) (hG : legal (n+m) G) (cnst : ∀ b, Carry G (fun _ : Query n m => b)) :
    ∃ H, Growth (n+m) G H (3*a-6) ∧ ∀ S, S∈F ∨ (∃ i : Fin a, S={i}) → Both H read S := by
  classical
  let p : Fin a := ⟨0,by omega⟩
  let U := ({p} : Finset (Fin a))ᶜ
  let D := F∪(Finset.univ : Finset (Fin a)).image (fun i => ({i} : Finset (Fin a)))
  have sizeU : U.card=a-1 := by rw [Finset.card_compl]; simp
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  have hD : FamilyOK D := by
    intro S hS T hT
    rcases Finset.mem_union.mp hS with hs|hs
    · rcases Finset.mem_union.mp hT with ht|ht
      · exact hF _ hs _ ht
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
        exact cross_comm.mp (cross_single i S)
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
      exact cross_single i T
  obtain ⟨T,hT,hc,hcover⟩ := laminar_tree (D.image (away p)) (away_laminar p hD) U hU
  obtain ⟨I,hI,inside⟩ := bottom_up read atoms T hT G hG
  have out : Carry I (fun x => !bitOf read (crown T) x) := by
    rw [hc]
    apply carry_same (atoms I p)
    intro x
    rw [bit_compl]
    simp
  obtain ⟨H,hH,outside⟩ := top_down read T hT I hI.choose_spec.2.1 inside out
  have hAll := grow_chain hI hH
  have hSize : (crown T).card-1+2*((crown T).card-1) ≤ 3*a-6 := by
    rw [hc,sizeU]
    omega
  refine ⟨H,grow_more hAll hSize,fun S hs => ?_⟩
  have hS : S∈D := Finset.mem_union.mpr (hs.imp id (fun ⟨i,e⟩ => Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e.symm⟩))
  have hA : Both H read (away p S) := by
    by_cases he : (away p S).Nonempty
    · have hS' : away p S ⊆ U := by
        intro t ht
        apply Finset.mem_compl.mpr
        exact fun hp => not_away p S (Finset.mem_singleton.mp hp ▸ ht)
      have hb := hcover _ (Finset.mem_image.mpr ⟨S,hS,rfl⟩) he hS'
      exact ⟨carry_after hH (inside _ hb),outside _ hb⟩
    · have he' := Finset.not_nonempty_iff_eq_empty.mp he
      rw [he']
      exact ⟨carry_same (carry_after hAll (cnst false)) (fun _ => by simp [bitOf]),
        carry_same (carry_after hAll (cnst true)) (fun _ => by simp [bitOf])⟩
  by_cases hp : p∈S
  · have hv : Both H read Sᶜ := by simpa only [away,if_pos hp] using hA
    exact ⟨carry_same hv.2 (fun x => by simp [bit_compl]),
      carry_same hv.1 (bit_compl read S)⟩
  · simpa only [away,if_neg hp] using hA

private theorem many_decks {ι : Type} {a n m : ℕ} (ha : 2 ≤ a) (read : Query n m → Fin a)
    (atoms : ∀ G i, Carry G (bitOf read {i}))
    (S : Finset ι) (F : ι → Finset (Finset (Fin a))) (hF : ∀ j∈S, FamilyOK (F j))
    (G : List Gate) (hG : legal (n+m) G) (cnst : ∀ b, Carry G (fun _ : Query n m => b)) :
    ∃ H, Growth (n+m) G H (S.card*(3*a-6)) ∧
      ∀ j∈S, ∀ U, U∈F j ∨ (∃ i : Fin a, U={i}) → Both H read U := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨G,grow_self hG _,by simp⟩
  | insert j S hj ih =>
    obtain ⟨I,hI,hH⟩ := ih (fun t ht => hF t (Finset.mem_insert_of_mem ht))
    obtain ⟨H,hK,hK'⟩ := compile_deck ha read atoms (F j) (hF j (Finset.mem_insert_self ..))
      I hI.choose_spec.2.1 (fun b => carry_after hI (cnst b))
    refine ⟨H,by simpa only [Finset.card_insert_of_notMem hj,Nat.add_mul,one_mul] using grow_chain hI hK,?_⟩
    intro i hi U hU
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hK' _ hU
    · exact both_keep hK (hH _ hi _ hU)

private theorem wire_list {n m : ℕ} (G : List Gate) (F : List (Query n m → Bool))
    (h : ∀ f∈F, Carry G f) :
    ∃ I : List ℕ, I.length=F.length ∧
      (∀ w∈I, w<n+m+G.length) ∧
      ∀ x, I.map (fun i => val G i x) = F.map (fun f => f x) := by
  induction F with
  | nil => exact ⟨[],rfl,by simp,fun _ => rfl⟩
  | cons f L ih =>
    obtain ⟨u,hu⟩ := h f (List.mem_cons_self ..)
    obtain ⟨I,hI,hB,hF⟩ := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    refine ⟨u::I,by simp [hI],?_,fun x => by simp only [List.map_cons,hu.2,hF]⟩
    intro w hw
    exact (List.mem_cons.mp hw).elim (fun e => e.symm ▸ hu.1) (fun h => hB _ h)

private theorem emit {n m : ℕ} (G : List Gate) (hG : legal (n+m) G) (op : GateOp)
    (hop : op = .and ∨ op = .or) (F : List (Query n m → Bool)) (hF : F.length ≤ 2)
    (hf : ∀ f∈F, Carry G f) :
    ∃ H, Growth (n+m) G H 1 ∧ Carry H (fun x => op.eval (F.map (fun f => f x))) := by
  obtain ⟨I,hI,hs,hV⟩ := wire_list G F hf
  let g : Gate := ⟨op,I⟩
  have legalH : legal (n+m) (G++[g]) := legal_push hG g ⟨hop,hI.symm ▸ hF⟩ hs
  refine ⟨G++[g],⟨[g],rfl,legalH,le_rfl⟩,n+m+G.length,by simp,fun x => ?_⟩
  rw [val_gate]
  exact congrArg op.eval (hV x)

private def signBit (s b : Bool) : Bool := if s then b else !b

private noncomputable def signedOp (s : Bool) (o : GateOp) := by
  classical
  exact if s then o else if o = .and then GateOp.or else GateOp.and

private theorem signed_op_good (s : Bool) (o : GateOp) (h : o=.and ∨ o=.or) :
    signedOp s o=.and ∨ signedOp s o=.or := by
  rcases h with rfl|rfl <;> cases s <;> simp [signedOp]

private theorem signed_eval (s : Bool) (o : GateOp) (ho : o=.and ∨ o=.or) (L : List Bool) :
    (signedOp s o).eval (L.map (signBit s)) = signBit s (o.eval L) := by
  cases s
  · rcases ho with rfl|rfl <;> induction L with
    | nil => simp [signedOp,signBit,GateOp.eval]
    | cons a L ih =>
      cases a <;> simp [signedOp,signBit,GateOp.eval] at ih ⊢ <;> assumption
  · have e : signBit true = id := by funext b; rfl
    simp [signedOp,signBit,e]

private theorem grow_values {n m b : ℕ} {G : List Gate} (D : Finset Bool)
    (F : Bool → Query n m → Bool) (hG : legal (n+m) G)
    (h : ∀ s∈D, ∀ X z, Growth (n+m) G X z → ∃ J, Growth (n+m) X J b ∧ Carry J (F s)) :
    ∃ H, Growth (n+m) G H (D.card*b) ∧ ∀ s∈D, Carry H (F s) := by
  induction D using Finset.induction_on with
  | empty => exact ⟨G,grow_self hG _,by simp⟩
  | insert s D hs ih =>
    obtain ⟨I,hI,hT⟩ := ih (fun t ht => h t (Finset.mem_insert_of_mem ht))
    obtain ⟨J,hJ,hU⟩ := h s (Finset.mem_insert_self ..) I _ hI
    refine ⟨J,by simpa only [Finset.card_insert_of_notMem hs,Nat.add_mul,one_mul] using grow_chain hI hJ,?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact hU
    · exact carry_after hJ (hT _ ht)

private theorem org_value {n m : ℕ} (C : Circuit) (hC : ReadsBack (n+m) C)
    (j : Fin C.size) (x : Query n m) :
    val C.gates (n+m+j.val) x = (gateAt C j.val).op.eval
      ((gateAt C j.val).inputs.map (fun w => val C.gates w x)) := by
  let A := C.gates.take j.val
  let B := C.gates.drop (j.val+1)
  let g := gateAt C j.val
  have hA : A.length=j.val := by
    have h : j.val ≤ C.gates.length := j.isLt.le
    simp [A,Nat.min_eq_left h]
  have hL : C.gates=(A++[g])++B := by
    have h := List.take_append_drop j.val C.gates
    have hj : j.val < C.gates.length := j.isLt
    rw [List.drop_eq_getElem_cons hj] at h
    simpa [A,B,g,gateAt,List.getD_eq_getElem?_getD,hj,List.append_assoc] using h.symm
  have eq : val C.gates (n+m+j.val) x = val (A++[g]) (n+m+A.length) x := by
    rw [hA,hL]
    exact val_old _ _ _ (by simp [hA]) _
  rw [eq,val_gate]
  apply congrArg g.op.eval
  apply List.map_congr_left
  intro w hw
  have hs := hC j.val j.isLt w hw
  rw [hL,List.append_assoc]
  exact (val_old _ _ _ (by rw [hA]; exact hs) _).symm

private def Demand (N : ℕ) (C : Circuit) (cut : Finset (Fin C.size)) (need : ℕ → Bool → Bool) :=
  ∀ i ∉ cut, ∀ s : Bool, need (N+i.val) s = true →
    (((gateAt C i.val).op = .not → ∀ w ∈ (gateAt C i.val).inputs.take 1, need w (!s) = true) ∧
      ((gateAt C i.val).op ≠ .not → ∀ w ∈ (gateAt C i.val).inputs, need w s = true))

private noncomputable def signSet (need : ℕ → Bool → Bool) (w : ℕ) : Finset Bool :=
  Finset.univ.filter (fun s => need w s = true)

private theorem sign_mem {need : ℕ → Bool → Bool} {w : ℕ} {s : Bool} :
    s ∈ signSet need w ↔ need w s = true := by simp [signSet]

private noncomputable def stepCost (C : Circuit) (cut : Finset (Fin C.size)) (i : Fin C.size) : ℕ := by
  classical
  exact if i ∈ cut ∨ (gateAt C i.val).op = .not then 0 else 1

private def Charge (N : ℕ) (C : Circuit) (cut : Finset (Fin C.size)) (need : ℕ → Bool → Bool)
    (z : Fin C.size × Bool) : Prop :=
  z.1 ∉ cut ∧ (gateAt C z.1.val).op ≠ .not ∧ need (N+z.1.val) z.2 = true

private noncomputable def used (N : ℕ) (C : Circuit) (cut : Finset (Fin C.size)) (need : ℕ → Bool → Bool)
    (j : ℕ) : Finset (Fin C.size × Bool) := by
  classical
  exact Finset.univ.filter (fun z => z.1.val < j ∧ Charge N C cut need z)

private theorem used_mem {N : ℕ} {C : Circuit} {cut : Finset (Fin C.size)}
    {need : ℕ → Bool → Bool} {j : ℕ} {z : Fin C.size × Bool} :
    z ∈ used N C cut need j ↔ z.1.val < j ∧ Charge N C cut need z := by simp [used]

private theorem used_step (N : ℕ) (C : Circuit) (cut : Finset (Fin C.size)) (need : ℕ → Bool → Bool)
    (i : Fin C.size) :
    (used N C cut need (i.val+1)).card =
      (used N C cut need i.val).card+(signSet need (N+i.val)).card*stepCost C cut i := by
  classical
  let P := used N C cut need i.val
  let Q := (signSet need (N+i.val)).image (fun s => (i,s))
  have hP : P ⊆ used N C cut need (i.val+1) :=
    fun _ h => used_mem.mpr ⟨Nat.lt_succ_of_lt (used_mem.mp h).1,(used_mem.mp h).2⟩
  by_cases hh : i ∈ cut ∨ (gateAt C i.val).op = .not
  · have e : used N C cut need (i.val+1) = P := by
      refine Finset.Subset.antisymm ?_ hP
      intro z hz
      obtain ⟨h,hz⟩ := used_mem.mp hz
      by_cases he : z.1.val = i.val
      · have hi : z.1=i := Fin.ext he
        exact (hh.elim (fun h => hz.1 (hi.symm ▸ h)) (fun h => hz.2.1 (he.symm ▸ h))).elim
      · exact used_mem.mpr ⟨by omega,hz⟩
    rw [e,stepCost,if_pos hh,Nat.mul_zero,Nat.add_zero]
  · have e : used N C cut need (i.val+1) = P∪Q := by
      ext z
      constructor
      · intro hz
        obtain ⟨h,hz⟩ := used_mem.mp hz
        by_cases he : z.1.val = i.val
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z.2,sign_mem.mpr (he ▸ hz.2.2),?_⟩)
          exact Prod.ext (Fin.ext he.symm) rfl
        · exact Finset.mem_union_left _ (used_mem.mpr ⟨by omega,hz⟩)
      · intro hz
        rcases Finset.mem_union.mp hz with h|h
        · exact hP h
        · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp h
          exact used_mem.mpr ⟨Nat.lt_succ_self _,fun h => hh (Or.inl h),
            fun h => hh (Or.inr h),sign_mem.mp hs⟩
    have hd : Disjoint P Q := by
      apply Finset.disjoint_left.mpr
      intro z hP hQ
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hQ
      exact (Nat.lt_irrefl _) (used_mem.mp hP).1
    rw [e,Finset.card_union_of_disjoint hd,stepCost,if_neg hh,Nat.mul_one]
    rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)]

private theorem replace_demands {n m : ℕ} (C : Circuit) (cf : PEqualNP.MetaComplexity.FanInTwo C)
    (cb : ReadsBack (n+m) C) (cut : Finset (Fin C.size)) (need : ℕ → Bool → Bool)
    (rules : Demand (n+m) C cut need)
    (G : List Gate) (hG : legal (n+m) G) (cons : ∀ b, Carry G (fun _ : Query n m => b))
    (ins : ∀ w<n+m, ∀ s, Carry G (fun x : Query n m => signBit s (val C.gates w x)))
    (marks : ∀ i∈cut, ∀ s, Carry G (fun x : Query n m => signBit s (val C.gates (n+m+i.val) x)))
    (j : ℕ) (hj : j≤C.size) :
    ∃ H, Growth (n+m) G H (used (n+m) C cut need j).card ∧
      ∀ w<n+m+j, ∀ s, need w s = true → Carry H (fun x : Query n m => signBit s (val C.gates w x)) := by
  induction j with
  | zero =>
    exact ⟨G,grow_self hG _,fun w hw s _ => ins w (by simpa using hw) s⟩
  | succ j ih =>
    have hj' : j<C.size := by omega
    let i : Fin C.size := ⟨j,hj'⟩
    let D := signSet need (n+m+j)
    let g := gateAt C i.val
    obtain ⟨I,hI,hI'⟩ := ih hj'.le
    have make (s : Bool) (hs : s ∈ D) (X : List Gate) (z : ℕ) (hX : Growth (n+m) I X z) :
        ∃ H, Growth (n+m) X H (stepCost C cut i) ∧ Carry H
          (fun x : Query n m => signBit s (val C.gates (n+m+j) x)) := by
      have hIX := grow_chain hI hX
      have hs' : need (n+m+i.val) s = true := sign_mem.mp hs
      by_cases hin : i ∈ cut
      · exact ⟨X,grow_self hX.choose_spec.2.1 _,carry_after hIX (marks i hin s)⟩
      · by_cases hnot : g.op = .not
        · cases hIn : g.inputs with
          | nil =>
            refine ⟨X,grow_self hX.choose_spec.2.1 _,carry_same (carry_after hIX (cons (signBit s true))) ?_⟩
            intro x
            rw [org_value C cb i]
            change _ = signBit s (g.op.eval (g.inputs.map (fun w => val C.gates w x)))
            rw [hnot,hIn]
            rfl
          | cons w L =>
            have hm : w∈g.inputs := by rw [hIn]; simp
            have hw : w<n+m+j := cb j hj' w hm
            have hA : w∈g.inputs.take 1 := by rw [hIn]; simp
            have hn := (rules i hin s hs').1 hnot w hA
            refine ⟨X,grow_self hX.choose_spec.2.1 _,carry_same (carry_after hX (hI' w hw (!s) hn)) ?_⟩
            intro x
            rw [org_value C cb i]
            change _ = signBit s (g.op.eval (g.inputs.map (fun w => val C.gates w x)))
            rw [hnot,hIn]
            change signBit (!s) (val C.gates w x) = signBit s (!(val C.gates w x))
            cases s <;> cases val C.gates w x <;> rfl
        · have gm : g ∈ C.gates := by
            change gateAt C j ∈ C.gates
            simp [gateAt,List.getD_eq_getElem?_getD,show j<C.gates.length from hj']
          have ho : g.op = .and ∨ g.op = .or := by
            have h := (cf g gm).1
            simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
            tauto
          let F := g.inputs.map (fun w => fun x : Query n m => signBit s (val C.gates w x))
          obtain ⟨J,hJ,hV⟩ := emit X hX.choose_spec.2.1 (signedOp s g.op) (signed_op_good s _ ho) F
            (by simpa [F] using (cf g gm).2) (fun f hf => by
              obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hf
              exact carry_after hX (hI' w (cb j hj' w hw) s ((rules i hin s hs').2 hnot w hw)))
          have cost : stepCost C cut i=1 := by simp [stepCost,hin,show (gateAt C i.val).op ≠ .not from hnot]
          refine ⟨J,cost.symm ▸ hJ,carry_same hV (fun x => ?_)⟩
          rw [org_value C cb i]
          change (signedOp s g.op).eval (F.map (fun f => f x)) =
            signBit s (g.op.eval (g.inputs.map (fun w => val C.gates w x)))
          simpa only [F,List.map_map,Function.comp_def] using
            signed_eval s g.op ho (g.inputs.map (fun w => val C.gates w x))
    obtain ⟨H,hH,hH'⟩ := grow_values (G:=I) D _ hI.choose_spec.2.1 make
    refine ⟨H,?_,fun w hw s hs => ?_⟩
    · have hc := used_step (n+m) C cut need i
      change (used (n+m) C cut need (j+1)).card =
        (used (n+m) C cut need j).card+D.card*stepCost C cut i at hc
      rw [hc]
      exact grow_chain hI hH
    · by_cases he : w=n+m+j
      · subst w
        exact hH' s (sign_mem.mpr hs)
      · exact carry_after hH (hI' w (by omega) s hs)

private theorem count_used (N : ℕ) (C : Circuit) (cut : Finset (Fin C.size)) (need : ℕ → Bool → Bool) :
    (used N C cut need C.size).card = {z : Fin C.size × Bool | Charge N C cut need z}.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext z
  rw [used_mem,Set.mem_toFinset]
  change z.1.val < C.size ∧ Charge N C cut need z ↔ Charge N C cut need z
  exact and_iff_right z.1.isLt

private theorem rails {α : Type} [DecidableEq α] {n m : ℕ} {G : List Gate} {read : Query n m → α}
    {S : Finset α} (h : Both G read S) (s : Bool) : Carry G (fun x => signBit s (bitOf read S x)) := by
  cases s
  · exact h.2
  · exact h.1

private theorem signs_match : ∀ s p b : Bool, signBit s (b==p) = signBit (s==p) b := by decide +kernel

private theorem sign_for_marks {α : Type} [DecidableEq α] {n m : ℕ} {G : List Gate} {read : Query n m → α}
    {S : Finset α} (h : Both G read S) (s p : Bool) {F : Query n m → Bool}
    (hf : ∀ x, F x = (bitOf read S x == p)) : Carry G (fun x => signBit s (F x)) :=
  carry_same (rails h (s==p)) (fun x => by rw [hf,signs_match])

private def Marks {n m d e : ℕ} (C : Circuit) (X : Fin d → Finset (Finset (Fin n)))
    (Y : Fin e → Finset (Finset (Fin m))) (cut : Finset (Fin C.size)) :=
  ∀ i∈cut,
    (∃ j : Fin d, ∃ S∈X j, ∃ p : Bool, ∀ x : Query n m,
      val C.gates (n+m+i.val) x = (bitOf Prod.fst S x == p)) ∨
    (∃ j : Fin e, ∃ S∈Y j, ∃ p : Bool, ∀ x : Query n m,
      val C.gates (n+m+i.val) x = (bitOf Prod.snd S x == p))

private theorem make_program {n m d e : ℕ} (A : Fin n → Fin m → Bool) (C : Circuit)
    (X : Fin d → Finset (Finset (Fin n))) (Y : Fin e → Finset (Finset (Fin m)))
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hd : 0 < d) (he : 0 < e)
    (cf : PEqualNP.MetaComplexity.FanInTwo C) (cb : ReadsBack (n+m) C)
    (co : C.output < n+m+C.size) (cr : PEqualNP.Represents.Represents A C)
    (hX : ∀ i, FamilyOK (X i)) (hY : ∀ i, FamilyOK (Y i))
    (cut : Finset (Fin C.size)) (need : ℕ → Bool → Bool)
    (hMarks : Marks C X Y cut) (ho : need C.output true = true) (hr : Demand (n+m) C cut need) :
    ∃ D : Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧ ReadsBack (n+m) D ∧
      D.output < n+m+D.size ∧ PEqualNP.Represents.Represents A D ∧
      D.size ≤ {z : Fin C.size × Bool | Charge (n+m) C cut need z}.ncard +
        d*(3*n-6)+e*(3*m-6)+2 := by
  have row_atoms (G : List Gate) (i : Fin n) : Carry G (bitOf (Prod.fst : Query n m → Fin n) {i}) := by
    apply carry_same ⟨i.val,left_wire G i⟩
    intro x
    simp [bitOf,eq_comm]
  have col_atoms (G : List Gate) (i : Fin m) : Carry G (bitOf (Prod.snd : Query n m → Fin m) {i}) := by
    apply carry_same ⟨n+i.val,right_wire G i⟩
    intro x
    simp [bitOf,eq_comm]
  obtain ⟨B,hB,bSize,hConst⟩ := consts n m
  obtain ⟨I,hI,hRow⟩ := many_decks hn (Prod.fst : Query n m → Fin n) row_atoms Finset.univ X (fun j _ => hX j)
    B hB hConst
  obtain ⟨G,hG,hCol⟩ := many_decks hm (Prod.snd : Query n m → Fin m) col_atoms Finset.univ Y (fun j _ => hY j)
    I hI.choose_spec.2.1 (fun b => carry_after hI (hConst b))
  have hRow' (j : Fin d) (S : Finset (Fin n)) (h : S∈X j ∨ (∃ i, S={i})) :
      Both G (Prod.fst : Query n m → Fin n) S := both_keep hG (hRow j (Finset.mem_univ _) S h)
  have hCol' (j : Fin e) (S : Finset (Fin m)) (h : S∈Y j ∨ (∃ i, S={i})) :
      Both G (Prod.snd : Query n m → Fin m) S := hCol j (Finset.mem_univ _) S h
  have fresh (w : ℕ) (hw : w < n+m) (s : Bool) :
      Carry G (fun x : Query n m => signBit s (val C.gates w x)) := by
    by_cases hl : w<n
    · let i : Fin n := ⟨w,hl⟩
      apply carry_same (rails (hRow' ⟨0,hd⟩ {i} (Or.inr ⟨i,rfl⟩)) s)
      intro x
      apply congrArg (signBit s)
      have h := (left_wire (m:=m) C.gates i).2 x
      simpa [bitOf,eq_comm] using h.symm
    · let j : Fin m := ⟨w-n,by omega⟩
      apply carry_same (rails (hCol' ⟨0,he⟩ {j} (Or.inr ⟨j,rfl⟩)) s)
      intro x
      apply congrArg (signBit s)
      have h := (right_wire (n:=n) C.gates j).2 x
      have eq : n+j.val=w := by dsimp [j]; omega
      rw [eq] at h
      simpa [bitOf,eq_comm] using h.symm
  have marks (i : Fin C.size) (hi : i∈cut) (s : Bool) :
      Carry G (fun x : Query n m => signBit s (val C.gates (n+m+i.val) x)) := by
    rcases hMarks i hi with ⟨j,S,hS,p,hp⟩|⟨j,S,hS,p,hp⟩
    · exact sign_for_marks (hRow' j S (Or.inl hS)) s p hp
    · exact sign_for_marks (hCol' j S (Or.inl hS)) s p hp
  have pref := grow_chain hI hG
  obtain ⟨H,hH,hVals⟩ := replace_demands C cf cb cut need hr G hG.choose_spec.2.1
    (fun b => carry_after pref (hConst b)) fresh marks C.size le_rfl
  obtain ⟨j,hj,hf⟩ := hVals C.output co true ho
  have hLegal := hH.choose_spec.2.1
  refine ⟨⟨H,j⟩,?_,hLegal.2,hj,fun u v => ?_,?_⟩
  · intro g hg
    have hh := hLegal.1 g hg
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hh
  · change val H j (u,v) = A u v
    rw [hf (u,v)]
    exact cr u v
  · have total := grow_chain pref hH
    obtain ⟨E,hE,_,hSz⟩ := total
    change H.length ≤ _
    rw [hE,List.length_append,bSize]
    rw [count_used] at hSz
    simp only [Finset.card_univ,Fintype.card_fin] at hSz
    omega

end PEqualNP.Outside.L_lib_2220_aux

theorem PEqualNP.Outside.L_lib_2220 :
    ∀ (n m d e : Nat) (A : Fin n → Fin m → Bool)
  (C : PEqualNP.CircuitLowerBounds.Circuit)
  (X : Fin d → Finset (Finset (Fin n))) (Y : Fin e → Finset (Finset (Fin m))),
  2 ≤ n → 2 ≤ m → 0 < d → 0 < e →
  PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C →
  C.output < n+m+C.size → PEqualNP.Represents.Represents A C →
  let compatible := fun (a : Nat) (F : Finset (Finset (Fin a))) =>
    ∀ S ∈ F, ∀ T ∈ F, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S ∨ S ∪ T = Finset.univ
  (∀ h : Fin d, compatible n (X h)) → (∀ h : Fin e, compatible m (Y h)) →
  let wire := fun (i : Fin C.size) => n+m+i.val
  let gate := fun (i : Fin C.size) => PEqualNP.MetaComplexity.NestedCover.gateAt C i.val
  let valAt := fun (i : Fin C.size) (u : Fin n) (v : Fin m) =>
    (C.wires (PEqualNP.Represents.oneEach u v)).getD (wire i) false
  ∀ (cut : Finset (Fin C.size)) (need : Nat → Bool → Bool),
    (∀ i ∈ cut,
      (∃ h : Fin d, ∃ S ∈ X h, ∃ pol : Bool, ∀ u v, valAt i u v = (decide (u ∈ S) == pol)) ∨
      (∃ h : Fin e, ∃ T ∈ Y h, ∃ pol : Bool, ∀ u v, valAt i u v = (decide (v ∈ T) == pol))) →
    need C.output true = true →
    (∀ (i : Fin C.size), i ∉ cut → ∀ s : Bool, need (wire i) s = true →
      (((gate i).op = PEqualNP.CircuitLowerBounds.GateOp.not →
         ∀ w ∈ (gate i).inputs.take 1, need w (!s) = true) ∧
       ((gate i).op ≠ PEqualNP.CircuitLowerBounds.GateOp.not →
         ∀ w ∈ (gate i).inputs, need w s = true))) →
    let q := {z : Fin C.size × Bool |
      z.1 ∉ cut ∧ (gate z.1).op ≠ PEqualNP.CircuitLowerBounds.GateOp.not ∧
      need (wire z.1) z.2 = true}.ncard
    ∃ D : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) D ∧
      D.output < n+m+D.size ∧ PEqualNP.Represents.Represents A D ∧
      D.size ≤ q + d*(3*n-6) + e*(3*m-6) + 2 := by
  intro n m d e A C X Y hn hm hd he cf cb co cr
  intro compatible hX hY wire gate valAt cut need marked ho propagates q
  apply PEqualNP.Outside.L_lib_2220_aux.make_program A C X Y hn hm hd he cf cb co cr hX hY cut need ?_ ho propagates
  intro i hi
  rcases marked i hi with ⟨j,S,hS,p,hp⟩|⟨j,S,hS,p,hp⟩
  · exact Or.inl ⟨j,S,hS,p,fun x => hp x.1 x.2⟩
  · exact Or.inr ⟨j,S,hS,p,fun x => hp x.1 x.2⟩
