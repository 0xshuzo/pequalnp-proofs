import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace PEqualNP.Outside.L_lib_25659

open Classical

variable {V : Type} [Fintype V] [DecidableEq V]

private def cross (U : Finset V) (e : V × V) : Prop :=
  (e.1 ∈ U ∧ e.2 ∉ U) ∨ (e.2 ∈ U ∧ e.1 ∉ U)

private noncomputable def cost (E : Finset (V × V)) (w : V × V → Nat) (U : Finset V) :=
  ∑ e ∈ E, if cross U e then w e else 0

private def adm (C : Finset V) (i : V) (U : Finset V) :=
  i ∈ U ∧ Disjoint U (C.erase i)

private noncomputable def price (E : Finset (V × V)) (w : V × V → Nat) (C : Finset V) (i : V) :=
  sInf {b : Nat | ∃ U, adm C i U ∧ cost E w U = b}

private theorem min_shores (E : Finset (V × V)) (w : V × V → Nat) (C : Finset V) :
    ∃ S : V → Finset V, (∀ i, adm C i (S i) ∧ cost E w (S i) = price E w C i) ∧
      ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (S i) (S j) := by
  classical
  have ex (i : V) : ∃ U, adm C i U ∧ cost E w U = price E w C i := by
    apply Nat.sInf_mem (s := {b : Nat | ∃ U, adm C i U ∧ cost E w U = b})
    exact ⟨_, {i}, ⟨by simp, by simp⟩, rfl⟩
  let good (i : V) (k : Nat) := ∃ U, (adm C i U ∧ cost E w U = price E w C i) ∧ U.card = k
  have g (i : V) : ∃ k, good i k := by
    obtain ⟨U,hU⟩ := ex i
    exact ⟨_, U, hU, rfl⟩
  choose S hs hk using fun i => Nat.find_spec (g i)
  refine ⟨S, hs, ?_⟩
  intro i hi j hj hij
  have diff {i j : V} (hi : i ∈ C) (hn : i ≠ j) : adm C i (S i \ S j) := by
    exact ⟨Finset.mem_sdiff.mpr ⟨(hs i).1.1, fun h => Finset.disjoint_left.mp (hs j).1.2 h (Finset.mem_erase.mpr ⟨hn, hi⟩)⟩,
      (hs i).1.2.mono_left Finset.sdiff_subset⟩
  have low {i U} (h : adm C i U) : price E w C i ≤ cost E w U :=
    Nat.sInf_le ⟨U,h,rfl⟩
  have sub : cost E w (S i \ S j) + cost E w (S j \ S i) ≤ cost E w (S i) + cost E w (S j) := by
    unfold cost
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e _
    by_cases a : e.1 ∈ S i <;> by_cases b : e.2 ∈ S i <;>
      by_cases c : e.1 ∈ S j <;> by_cases d : e.2 ∈ S j <;> simp [cross,a,b,c,d]
  have l := low (diff hi hij)
  have r := low (diff hj hij.symm)
  rw [(hs i).2, (hs j).2] at sub
  have eqc : cost E w (S i \ S j) = price E w C i := by omega
  have small := Nat.find_min' (g i) (show good i (S i \ S j).card from
    ⟨_, ⟨diff hi hij, eqc⟩, rfl⟩)
  rw [← hk i] at small
  have eqs := Finset.eq_of_subset_of_card_le (Finset.sdiff_subset (s := S i) (t := S j)) small
  exact Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_sdiff.mp (eqs.symm ▸ hx : x ∈ S i \ S j)).2 hy

private noncomputable def mass (E : Finset (V × V)) (w : V × V → Nat) (f : V × V → Nat) :=
  ∑ e ∈ E, w e * f e

private noncomputable def cnt (H : Finset V) (S : V → Finset V) (e : V × V) :=
  (H.filter fun i => cross (S i) e).card

private theorem total (E : Finset (V × V)) (w : V × V → Nat) (H : Finset V) (S : V → Finset V) :
    mass E w (fun e => 2 + cnt H S e) = 2 * (∑ e ∈ E, w e) + ∑ i ∈ H, cost E w (S i) := by
  classical
  simp only [mass, Nat.mul_add, Finset.sum_add_distrib, cost]
  congr 1
  · rw [Finset.mul_sum]
    simp [Nat.mul_comm]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp only [cnt, Finset.card_filter, Finset.mul_sum, mul_ite, mul_one, mul_zero]

private def extra (a b : Option V) : Nat :=
  if a = b then 0 else (if a.isSome then 1 else 0) + (if b.isSome then 1 else 0)

private theorem cnt_tag (H : Finset V) (S : V → Finset V) (t : V → Option V)
    (tag : ∀ u i, t u = some i ↔ i ∈ H ∧ u ∈ S i) (u v : V) :
    cnt H S (u,v) = extra (t u) (t v) := by
  classical
  have f : H.filter (fun i => cross (S i) (u,v)) =
      Finset.univ.filter (fun i => (t u = some i ∧ t v ≠ some i) ∨ (t v = some i ∧ t u ≠ some i)) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ,true_and,cross,ne_eq,tag]
    tauto
  unfold cnt
  rw [f]
  have one (j : V) : (Finset.univ.filter fun k => j = k).card = 1 := by
    apply Finset.card_eq_one.mpr
    exact ⟨j, by ext k; simp [eq_comm]⟩
  cases a : t u with
  | none =>
    cases b : t v <;> simp [extra,one]
  | some i =>
    cases b : t v with
    | none => simp [extra,one]
    | some j =>
      by_cases h : i = j
      · subst j; simp [extra]
      · have eqf : (Finset.univ.filter fun k : V =>
            (some i = some k ∧ (some j : Option V) ≠ some k) ∨
            (some j = some k ∧ (some i : Option V) ≠ some k)) = {i,j} := by
          ext k; simp; grind
        rw [eqf]
        simp [extra,h]

private theorem parent (T : SimpleGraph V) (ht : T.IsTree) (i : V) :
    ∃ down : V → V → Prop,
      (∀ u v, T.Adj u v → (down u v ↔ ¬ down v u)) ∧
      (∀ u v z, T.Adj u v → T.Adj u z → down u v → down u z → v = z) ∧
      ∀ v, T.Adj i v → ¬ down i v := by
  let p (u : V) := ((ht.connected i u).some.toPath : T.Walk i u)
  have hp (u : V) : (p u).IsPath := ((ht.connected i u).some.toPath).isPath
  refine ⟨fun u v => v ∈ (p u).support, ?_, ?_, ?_⟩
  · intro u v h
    exact ⟨fun h₁ => ht.isAcyclic.ne_mem_support_of_support_of_adj_of_isPath (hp u) (hp v) h h₁,
      ht.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath (hp u) (hp v) h⟩
  · intro u v z hv hz dv dz
    exact (ht.isAcyclic.eq_penultimate_of_adj_end (hp u) hv dv).trans
      (ht.isAcyclic.eq_penultimate_of_adj_end (hp u) hz dz).symm
  · intro v h
    have eqp : p i = .nil := (ht.existsUnique_path i i).unique (hp i) SimpleGraph.Walk.IsPath.nil
    simpa [eqp] using h.ne'

private theorem no_leaf_pair (T : SimpleGraph V) (ht : T.IsTree) (L : Finset V)
    (uniq : ∀ u ∈ L, ∀ v z, T.Adj u v → T.Adj u z → v = z) (size : 3 ≤ L.card)
    {u v : V} (hu : u ∈ L) (hv : v ∈ L) (ha : T.Adj u v) : False := by
  have stay {a b : V} (p : T.Walk a b) (h : a = u ∨ a = v) : b = u ∨ b = v := by
    induction p with
    | nil => exact h
    | cons h' _ ih =>
      apply ih
      rcases h with rfl | rfl
      · exact Or.inr (uniq _ hu _ _ h' ha)
      · exact Or.inl (uniq _ hv _ _ h' ha.symm)
  have sub : L ⊆ {u,v} := by
    intro a _
    simpa using stay (ht.connected u a).some (Or.inl rfl)
  have := Finset.card_le_card sub
  simp [ha.ne] at this
  omega

private def half (a b : Option V) (d : V → Prop) [DecidablePred d] : Nat :=
  match a with
  | none => 1
  | some i => if b = some i ∧ d i then 0 else 2

private theorem upper (T : SimpleGraph V) (ht : T.IsTree) (E : Finset (V × V))
    (edges : ∀ e ∈ E, T.Adj e.1 e.2) (w : V × V → Nat) (L C H : Finset V)
    (uniq : ∀ u ∈ L, ∀ v z, T.Adj u v → T.Adj u z → v = z) (size : 3 ≤ L.card)
    (hc : H ⊆ C) :
    ∃ x : V → V → Nat,
      ((∀ u v, T.Adj u v → x u v ≤ 2 ∧ 2 ≤ x u v + x v u) ∧
      (∀ u v z, T.Adj u v → T.Adj u z → v ≠ z → 2 ≤ x u v + x u z) ∧
      ∀ u ∈ L, ∀ v, T.Adj u v → x u v = if u ∈ H then 2 else if u ∈ C then 1 else 0) ∧
      mass E w (fun e => x e.1 e.2 + x e.2 e.1) ≤ 2 * (∑ e ∈ E, w e) + ∑ i ∈ H, price E w C i := by
  classical
  obtain ⟨S,hs,dis⟩ := min_shores E w C
  choose d hd hu hr using parent T ht
  let t (u : V) : Option V := if h : ∃ i ∈ H, u ∈ S i then some h.choose else none
  have tag (u i : V) : t u = some i ↔ i ∈ H ∧ u ∈ S i := by
    dsimp only [t]
    split
    next h =>
      have k := h.choose_spec
      simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact k
      · rintro ⟨hi,hui⟩
        by_contra ne
        exact Finset.disjoint_left.mp (dis _ (hc k.1) i (hc hi) ne) k.2 hui
    next h => grind
  let y (u v : V) := half (t u) (t v) (fun i => d i u v)
  have sumy {u v} (h : T.Adj u v) : y u v + y v u = 2 + extra (t u) (t v) := by
    dsimp only [y]
    cases a : t u <;> cases b : t v <;> simp [half,extra]
    rename_i i j
    by_cases he : i = j
    · subst j; have hh := hd i u v h; simp only [true_and,ite_true]; split_ifs <;> grind
    · simp [he, Ne.symm he]
  have cap (u v) : y u v ≤ 2 := by
    dsimp only [y]; cases t u <;> simp [half] <;> split_ifs <;> omega
  have pair {u v z} (hv : T.Adj u v) (hz : T.Adj u z) (hn : v ≠ z) :
      2 ≤ y u v + y u z := by
    dsimp only [y]; cases t u <;> simp [half]
    rename_i i
    have := hu i u v z hv hz
    split_ifs <;> grind
  let cold (u : V) := u ∈ L ∧ u ∉ C
  let x (u v : V) := if cold u then 0 else if cold v then 2 else y u v
  have single {u v} (h : T.Adj u v) : u ∈ L → v ∉ L := fun a b => no_leaf_pair T ht L uniq size a b h
  have xs {u v} (h : T.Adj u v) :
      2 ≤ x u v + x v u ∧ x u v + x v u ≤ 2 + extra (t u) (t v) := by
    have := single h
    have := sumy h
    unfold x cold
    split_ifs <;> grind
  refine ⟨x, ⟨fun u v h => ⟨?_,(xs h).1⟩, ?_, ?_⟩, ?_⟩
  · dsimp only [x]; split_ifs <;> first | omega | exact cap _ _
  · intro u v z hv hz hn
    have nL : u ∉ L := fun h => hn (uniq u h v z hv hz)
    have := pair hv hz hn
    simp only [x,cold,nL,false_and,if_false]
    split_ifs <;> omega
  · intro u hL v h
    have nv := single h hL
    by_cases hh : u ∈ H
    · have a := (tag u u).2 ⟨hh,(hs u).1.1⟩
      simp [x,cold,hL,nv,hc hh,y,a,half,hr u v h,hh]
    · by_cases cc : u ∈ C
      · have a : t u = none := by
          cases eqt : t u with
          | none => rfl
          | some i =>
            obtain ⟨hi,hiu⟩ := (tag u i).1 eqt
            have ne : u ≠ i := fun e => hh (e ▸ hi)
            exact False.elim (Finset.disjoint_left.mp (hs i).1.2 hiu (Finset.mem_erase.mpr ⟨ne,cc⟩))
        simp [x,cold,hL,nv,cc,y,a,half,hh]
      · simp [x,cold,hL,cc,hh]
  · rw [← Finset.sum_congr rfl (fun i (_ : i ∈ H) => (hs i).2), ← total]
    apply Finset.sum_le_sum
    intro e he
    apply Nat.mul_le_mul_left
    simpa only [← cnt_tag H S t tag] using (xs (edges e he)).2

private theorem lower_shores (T : SimpleGraph V) (L C H : Finset V) (hc : H ⊆ C) (cl : C ⊆ L)
    (x : V → V → Nat) (cap : ∀ u v, T.Adj u v → x u v ≤ 2 ∧ 2 ≤ x u v + x v u)
    (pair : ∀ u v z, T.Adj u v → T.Adj u z → v ≠ z → 2 ≤ x u v + x u z)
    (leaf : ∀ u ∈ L, ∀ v, T.Adj u v → x u v = if u ∈ H then 2 else if u ∈ C then 1 else 0) :
    ∃ S : V → Finset V, (∀ i ∈ H, adm C i (S i)) ∧
      (∀ i ∈ H, ∀ j ∈ H, i ≠ j → Disjoint (S i) (S j)) ∧
      ∀ u v, T.Adj u v → 2 + cnt H S (u,v) ≤ x u v + x v u := by
  classical
  let zero (u v : V) := T.Adj u v ∧ x u v = 0
  have zu {u v z} (a : zero u v) (b : zero u z) : v = z := by
    by_contra h
    have := pair u v z a.1 b.1 h
    simp [a.2,b.2] at this
  let f (u : V) := if h : ∃ v, zero u v then h.choose else u
  have step {u v} (a : zero u v) : f u = v := by
    dsimp only [f]; split
    next h => exact zu h.choose_spec a
    next h => exact False.elim (h ⟨v,a⟩)
  have step' (u) (h : f u ≠ u) : zero u (f u) := by
    unfold f at *; split at * <;> grind [Exists.choose_spec]
  have fixed {u} (h : u ∈ C) : f u = u := by
    by_contra hn
    have a := step' u hn
    have := leaf u (cl h) _ a.1
    have := a.2
    split_ifs at * <;> omega
  let S (i : V) := Finset.univ.filter fun u => ∃ k : Nat, f^[k] u = i
  have reach {i u} : u ∈ S i ↔ ∃ k : Nat, f^[k] u = i := by simp [S]
  have same {u i} : f u ∈ S i → u ∈ S i := by
    rw [reach,reach]; rintro ⟨k,hk⟩
    exact ⟨k+1, by rwa [Function.iterate_succ_apply]⟩
  have forward {u i} (hi : i ∈ H) (h : u ∈ S i) : f u ∈ S i := by
    obtain ⟨k,hk⟩ := reach.mp h
    apply reach.mpr
    exact ⟨k, by rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hk, fixed (hc hi)]⟩
  have dis {i j} (hi : i ∈ H) (hj : j ∈ H) (hn : i ≠ j) : Disjoint (S i) (S j) := by
    apply Finset.disjoint_left.mpr
    intro u a b
    obtain ⟨k,hk⟩ := reach.mp a
    obtain ⟨m,hm⟩ := reach.mp b
    have eq1 : f^[m+k] u = i := by rw [Function.iterate_add_apply,hk,(show Function.IsFixedPt f i from fixed (hc hi)).iterate m]
    have eq2 : f^[k+m] u = j := by rw [Function.iterate_add_apply,hm,(show Function.IsFixedPt f j from fixed (hc hj)).iterate k]
    rw [Nat.add_comm,eq2] at eq1
    exact hn eq1.symm
  have ad (i) (_ : i ∈ H) : adm C i (S i) := by
    refine ⟨reach.mpr ⟨0,rfl⟩, Finset.disjoint_left.mpr ?_⟩
    intro j a b
    obtain ⟨k,hk⟩ := reach.mp a
    obtain ⟨ne,hj⟩ := Finset.mem_erase.mp b
    exact ne (((show Function.IsFixedPt f j from fixed hj).iterate k).symm.trans hk)
  let t (u : V) : Option V := if h : ∃ i ∈ H, u ∈ S i then some h.choose else none
  have tag (u i : V) : t u = some i ↔ i ∈ H ∧ u ∈ S i := by
    dsimp only [t]; split
    next h =>
      have k := h.choose_spec
      simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact k
      · rintro ⟨hi,hu⟩
        by_contra ne
        exact Finset.disjoint_left.mp (dis k.1 hi ne) k.2 hu
    next h => grind
  have shift (u) : t (f u) = t u := by
    cases a : t (f u) with
    | some i =>
      have k := (tag _ _).1 a
      exact ((tag _ _).2 ⟨k.1,same k.2⟩).symm
    | none =>
      cases b : t u with
      | none => rfl
      | some i =>
        have k := (tag _ _).1 b
        have := (tag _ _).2 ⟨k.1,forward k.1 k.2⟩
        grind
  have pos {u v} (h : T.Adj u v) (ne : t u ≠ t v) : 1 ≤ x u v := by
    by_contra! hz
    have e := step (show zero u v from ⟨h,by omega⟩)
    exact ne (by simpa [e] using (shift u).symm)
  have full {u v i} (h : T.Adj u v) (ti : t u = some i) (ne : t u ≠ t v) : 2 ≤ x u v := by
    obtain ⟨hi,hr⟩ := (tag _ _).1 ti
    by_cases fix : f u = u
    · obtain ⟨k,hk⟩ := reach.mp hr
      have eq := ((show Function.IsFixedPt f u from fix).iterate k).symm.trans hk
      have hU : u ∈ H := eq.symm ▸ hi
      simp [leaf u (cl (hc hU)) v h,hU]
    · have z := step' u fix
      have fn : f u ≠ v := fun he => ne (he ▸ (shift u).symm)
      have := pair u (f u) v z.1 h fn
      simpa [z.2] using this
  refine ⟨S,ad,fun _ hi _ hj hn => dis hi hj hn, ?_⟩
  intro u v h
  rw [cnt_tag H S t tag]
  by_cases eq : t u = t v
  · simpa [extra,eq] using (cap u v h).2
  · have p := pos h eq
    have q := pos h.symm (Ne.symm eq)
    have a := fun i (e : t u = some i) => full h e eq
    have b := fun i (e : t v = some i) => full h.symm e (Ne.symm eq)
    simp only [extra,if_neg eq]
    cases tu : t u <;> cases tv : t v <;> simp <;> grind

end PEqualNP.Outside.L_lib_25659

open PEqualNP.Outside.L_lib_25659

theorem PEqualNP.Outside.L_lib_25659 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat) (T : SimpleGraph (Fin n)) (_tree : T.IsTree),
  let E := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2)
  let degree := fun u : Fin n => (Finset.univ.filter (fun v => T.Adj u v)).card
  let L := Finset.univ.filter (fun u => degree u = 1)
  3 ≤ L.card → ∀ (w : Fin n × Fin n → Nat), (∀ e ∈ E, 0 < w e) →
    let W := ∑ e ∈ E, w e
    let legal := fun (q : Nat) (h : Fin n → Nat) (x : Fin n → Fin n → Nat) =>
      (∀ u v, T.Adj u v → x u v ≤ q ∧ q ≤ x u v + x v u) ∧
      (∀ u v z, T.Adj u v → T.Adj u z → v ≠ z → q ≤ x u v + x u z) ∧
      ∀ i ∈ L, ∀ j, T.Adj i j → x i j = h i
    let fee := fun (x : Fin n → Fin n → Nat) => ∑ e ∈ E, w e * (x e.1 e.2 + x e.2 e.1)
    let crosses := fun (U : Finset (Fin n)) (e : Fin n × Fin n) =>
      (e.1 ∈ U ∧ e.2 ∉ U) ∨ (e.2 ∈ U ∧ e.1 ∉ U)
    let cut := fun U => ∑ e ∈ E, if crosses U e then w e else 0
    ∀ (C H : Finset (Fin n)), H ⊆ C → C ⊆ L →
      let h := fun i => if i ∈ H then 2 else if i ∈ C then 1 else 0
      let iso := fun i => sInf {B : Nat | ∃ U : Finset (Fin n),
        i ∈ U ∧ Disjoint U (C.erase i) ∧ cut U = B}
      let P := 2*W + ∑ i ∈ H, iso i
      (∃ x, legal 2 h x ∧ fee x = P) ∧
      ∀ x, legal 2 h x → P ≤ fee x ∧
        (fee x = P ↔ ∃ shore : Fin n → Finset (Fin n),
          (∀ i ∈ H, i ∈ shore i ∧ Disjoint (shore i) (C.erase i) ∧ cut (shore i) = iso i) ∧
          (∀ i ∈ H, ∀ j ∈ H, i ≠ j → Disjoint (shore i) (shore j)) ∧
          ∀ e ∈ E, x e.1 e.2 + x e.2 e.1 = 2 + (H.filter (fun i => crosses (shore i) e)).card)) := by
  classical
  intro n T ht E degree L size w pos W legal fee crosses cut C H hc cl h iso P
  letI (p : Prop) : Decidable p := Classical.propDecidable p
  have edges (e) (he : e ∈ E) : T.Adj e.1 e.2 := (Finset.mem_filter.mp he).2.2
  have uniq (u) (hu : u ∈ L) (v z) (hv : T.Adj u v) (hz : T.Adj u z) : v = z := by
    have k : (Finset.univ.filter fun v => T.Adj u v).card = 1 := (Finset.mem_filter.mp hu).2
    exact (Finset.card_eq_one_iff_existsUnique.mp k).unique (by simpa using hv) (by simpa using hz)
  have ip (i) : iso i = price E w C i := by
    unfold iso price
    congr 1
    ext b
    simp only [Set.mem_setOf_eq,adm,and_assoc]
    congr!
  have proveBound (x) (hx : legal 2 h x) : P ≤ fee x ∧
      (fee x = P ↔ ∃ S : Fin n → Finset (Fin n),
        (∀ i ∈ H, i ∈ S i ∧ Disjoint (S i) (C.erase i) ∧ cut (S i) = iso i) ∧
        (∀ i ∈ H, ∀ j ∈ H, i ≠ j → Disjoint (S i) (S j)) ∧
        ∀ e ∈ E, x e.1 e.2 + x e.2 e.1 = 2 + cnt H S e) := by
    have leaf := hx.2.2
    obtain ⟨S,ad,dis,pt⟩ := lower_shores T L C H hc cl x hx.1 hx.2.1 (by
      intro u hu v hv
      rw [leaf u hu v hv]
      by_cases a : u ∈ H <;> by_cases b : u ∈ C <;> simp [h,a,b])
    have lo (i) (hi : i ∈ H) : iso i ≤ cut (S i) := by
      rw [ip]
      exact Nat.sInf_le ⟨_,ad i hi,rfl⟩
    have point (e) (he : e ∈ E) : 2 + cnt H S e ≤ x e.1 e.2 + x e.2 e.1 := pt _ _ (edges e he)
    have lb : P ≤ mass E w (fun e => 2 + cnt H S e) := by
      rw [total]
      exact Nat.add_le_add_left (Finset.sum_le_sum lo) _
    have ub : mass E w (fun e => 2 + cnt H S e) ≤ fee x := by
      apply Finset.sum_le_sum
      exact fun e he => Nat.mul_le_mul_left _ (point e he)
    refine ⟨lb.trans ub, ?_, ?_⟩
    · intro eq
      have m := Nat.le_antisymm lb (ub.trans eq.le)
      have sumeq : ∑ i ∈ H, iso i = ∑ i ∈ H, cut (S i) := by
        rw [total] at m
        exact Nat.add_left_cancel m
      have leq (i) (hi : i ∈ H) : iso i = cut (S i) := by
        by_contra ne
        have := Finset.sum_lt_sum lo ⟨i,hi,lt_of_le_of_ne (lo i hi) ne⟩
        exact (ne_of_lt this) sumeq
      refine ⟨S,fun i hi => ⟨(ad i hi).1,(ad i hi).2,(leq i hi).symm⟩,dis,?_⟩
      intro e he
      apply Eq.symm
      by_contra ne
      have strict := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne (point e he) ne) (pos e he)
      have bad : mass E w (fun e => 2 + cnt H S e) < fee x := Finset.sum_lt_sum
        (fun j hj => Nat.mul_le_mul_left _ (point j hj)) ⟨e,he,strict⟩
      exact (ne_of_lt bad) (m.symm.trans eq.symm)
    · rintro ⟨R,hr,_,er⟩
      calc
        fee x = mass E w (fun e => 2 + cnt H R e) := Finset.sum_congr rfl fun e he => congrArg (w e * ·) (er e he)
        _ = _ := by
          rw [total]
          exact congrArg (_ + ·) (Finset.sum_congr rfl fun i hi => (hr i hi).2.2)
  obtain ⟨x,hx,ub⟩ := upper T ht E edges w L C H uniq size hc
  have hx' : legal 2 h x := by
    refine ⟨hx.1,hx.2.1,?_⟩
    intro u hu v hv
    rw [hx.2.2 u hu v hv]
    by_cases a : u ∈ H <;> by_cases b : u ∈ C <;> simp [h,a,b]
  have b := (proveBound x hx').1
  have pEq : P = 2 * W + ∑ i ∈ H, price E w C i := by simp only [P,ip]
  exact ⟨⟨x,hx',le_antisymm (pEq ▸ ub) b⟩,proveBound⟩
