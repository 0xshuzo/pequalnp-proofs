import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2333

open Finset Relation

variable {n m q d : Nat}
abbrev V := Fin n × Fin d
abbrev Fam (m d : Nat) := Fin m → Equiv.Perm (Fin d)

noncomputable def count {A : Type*} [Fintype A] (p : A → Prop) : Nat := by
  classical
  exact (univ.filter p).card

lemma count_transport {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B)
    {p : A → Prop} {r : B → Prop} (h : ∀ a, p a ↔ r (e a)) : count p = count r := by
  classical
  exact card_equiv e (by simpa [mem_filter] using h)

lemma count_fiber {A B : Type*} [Fintype A] [Fintype B] {r : A → Prop}
    (e : {a // r a} ≃ B) : count r = Fintype.card B := by
  classical
  simpa [Fintype.card_subtype, count] using Fintype.card_congr e

lemma fiber_first {A : Type*} [Fintype A] {B : Type*} (C : B → Type*)
    (u : A ≃ Sigma C) (i : B) [Fintype (C i)] :
    count (fun a => (u a).1 = i) = Fintype.card (C i) := by
  apply count_fiber
  refine (Equiv.subtypeEquivOfSubtype (p := fun x : Sigma C => x.1 = i) u).trans ?_
  exact {
    toFun := fun a => a.property ▸ a.val.2
    invFun := fun z => ⟨⟨i,z⟩,rfl⟩
    left_inv := by rintro ⟨⟨j,z⟩,rfl⟩; rfl
    right_inv := fun _ => rfl }

abbrev Valid (src dst : Fin m → Fin n) (f : Fin n → Fin d → Fin q)
    (T : Fin m → Fin q → Fin q → Nat) (π : Fam m d) :=
  ∀ e i j, count (fun t => f (src e) t = i ∧ f (dst e) (π e t) = j) = T e i j

lemma initial (src dst : Fin m → Fin n) (P : Fin n → Fin q → Nat)
    (T : Fin m → Fin q → Fin q → Nat) (hp : ∀ v, ∑ c, P v c = d)
    (ht : ∀ e c, (∑ j, T e c j) = P (src e) c ∧ (∑ j, T e j c) = P (dst e) c) :
    ∃ f : Fin n → Fin d → Fin q, (∀ v c, count (fun t => f v t = c) = P v c) ∧
      ∃ π, Valid src dst f T π := by
  classical
  let u (v) : Fin d ≃ Σ c, Fin (P v c) := Fintype.equivOfCardEq (by simp [hp])
  let f v (t : Fin d) := (u v t).1
  refine ⟨f, fun v c => (fiber_first _ (u v) c).trans (Fintype.card_fin _), ?_⟩
  let r e i : Fin (P (src e) i) ≃ Σ j, Fin (T e i j) :=
    Fintype.equivOfCardEq (by simp [(ht e i).1])
  let s e j : Fin (P (dst e) j) ≃ Σ i, Fin (T e i j) :=
    Fintype.equivOfCardEq (by simp [(ht e j).2])
  let l e := (u (src e)).trans (Equiv.sigmaCongrRight (r e))
  let k e := (u (dst e)).trans (Equiv.sigmaCongrRight (s e))
  let flip e : (Σ i, Σ j, Fin (T e i j)) ≃ (Σ j, Σ i, Fin (T e i j)) :=
    ⟨fun x => ⟨x.2.1,x.1,x.2.2⟩, fun x => ⟨x.2.1,x.1,x.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  let π e := ((l e).trans (flip e)).trans (k e).symm
  refine ⟨π, fun e i j => ?_⟩
  have h t : k e (π e t) = flip e (l e t) := (k e).apply_symm_apply _
  have h' t : f (dst e) (π e t) = (l e t).2.1 := congrArg Sigma.fst (h t)
  let pack : (Σ i, Σ j, Fin (T e i j)) ≃ Σ p : Fin q × Fin q, Fin (T e p.1 p.2) :=
    ⟨fun x => ⟨(x.1,x.2.1),x.2.2⟩, fun x => ⟨x.1.1,x.1.2,x.2⟩, fun _ => rfl, fun _ => rfl⟩
  calc
    _ = count (fun t => (((l e).trans pack) t).1 = (i,j)) := by
      apply count_transport (Equiv.refl _)
      intro t
      rw [h']
      exact (Prod.mk.injEq ..).symm.to_iff
    _ = _ := (fiber_first _ ((l e).trans pack) (i,j)).trans (Fintype.card_fin _)

variable (src dst : Fin m → Fin n)

def Edge (π : Fam m d) (x y : V (n := n) (d := d)) := ∃ e,
  (x.1 = src e ∧ y.1 = dst e ∧ π e x.2 = y.2) ∨
  (y.1 = src e ∧ x.1 = dst e ∧ π e y.2 = x.2)

abbrev R (π : Fam m d) := ReflTransGen (Edge src dst π)

lemma arc (π : Fam m d) (e) (a) : R src dst π (src e,a) (dst e,π e a) :=
  .single ⟨e, Or.inl ⟨rfl,rfl,rfl⟩⟩

lemma rev {π : Fam m d} {x y} (h : R src dst π x y) : R src dst π y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨e,h⟩ := h
    exact .head ⟨e,h.symm⟩ ih

lemma extend {π : Fam m d} {A : Type*} {S : A → A → Prop} (g : V → A)
    (hs : ∀ {x y}, S x y → S y x) (hr : ∀ a, S a a)
    (ht : ∀ {a b c}, S a b → S b c → S a c)
    (he : ∀ e t, S (g (src e,t)) (g (dst e,π e t))) {x y}
    (h : R src dst π x y) : S (g x) (g y) := by
  induction h with
  | refl => exact hr _
  | @tail u v _ h ih =>
    apply ht ih
    obtain ⟨e,h | h⟩ := h
    · obtain ⟨a,b,c⟩ := h
      simpa only [← a, ← b, c] using he e u.2
    · obtain ⟨a,b,c⟩ := h
      apply hs
      simpa only [← a, ← b, c] using he e v.2

def Without (e : Fin m) (x y : Fin n) := ∃ j, j ≠ e ∧
  ((src j = x ∧ dst j = y) ∨ (src j = y ∧ dst j = x))

lemma balance {e : Fin m} {v w} (path : ReflTransGen (Without src dst e) v w)
    (π : Fam m d) (C : V → Prop)
    (hc : ∀ j, j ≠ e → ∀ t, C (src j,t) ↔ C (dst j,π j t)) :
    count (fun t => C (v,t)) = count (fun t => C (w,t)) := by
  induction path with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨j,hj,h | h⟩ := h
    all_goals obtain ⟨rfl,rfl⟩ := h
    · exact ih.trans (count_transport (π j) (hc j hj))
    · exact ih.trans (count_transport (π j) (hc j hj)).symm

lemma last_slot {A : Type*} [Fintype A] (p r : A → Prop) (a : A)
    (h : count p = count r) (hh : ∀ t, t ≠ a → (p t ↔ r t)) : p a ↔ r a := by
  classical
  have one (P Q : A → Prop) (hh : ∀ t, t ≠ a → (P t ↔ Q t)) (h : count P = count Q)
      (ha : P a) : Q a := by
    by_contra hn
    have sub : univ.filter Q ⊂ univ.filter P := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨?_, ?_⟩
      · intro t ht
        have hq := (mem_filter.mp ht).2
        exact mem_filter.mpr ⟨mem_univ _, (hh t (by rintro rfl; contradiction)).mpr hq⟩
      · intro eq
        have : a ∈ univ.filter Q := eq ▸ mem_filter.mpr ⟨mem_univ _,ha⟩
        exact hn (mem_filter.mp this).2
    exact (Nat.ne_of_lt (card_lt_card sub)) h.symm
  exact ⟨one p r hh h, one r p (fun t ht => (hh t ht).symm) h.symm⟩

lemma along {π : Fam m d} {x y z} (h : R src dst π y z) :
    R src dst π x y ↔ R src dst π x z :=
  ⟨fun k => k.trans h, fun k => k.trans (rev src dst h)⟩

lemma restore {π ρ : Fam m d} {e : Fin m} {a b : Fin d}
    (path : ReflTransGen (Without src dst e) (src e) (dst e))
    (sep : ¬R src dst π (src e,a) (src e,b))
    (other : ∀ j t, (j ≠ e ∨ (t ≠ a ∧ t ≠ b)) → ρ j t = π j t) :
    R src dst ρ (src e,a) (dst e,π e a) := by
  let C (x : V) := R src dst π (src e,a) x ∧ R src dst ρ (src e,a) x
  have good j t (h : j ≠ e ∨ (t ≠ a ∧ t ≠ b)) : C (src j,t) ↔ C (dst j,π j t) := by
    apply and_congr (along src dst (arc src dst π j t))
    rw [← other j t h]
    exact along src dst (arc src dst ρ j t)
  have eq := balance src dst path π C (fun j hj t => good j t (.inl hj))
  let p t := C (src e,t)
  let r t := C (dst e,π e t)
  have eq' : count p = count r :=
    eq.trans (count_transport (π e) (p := r) (r := fun t => C (dst e,t)) (fun _ => Iff.rfl)).symm
  have hb : ¬R src dst π (src e,a) (dst e,π e b) :=
    fun h => sep ((along src dst (arc src dst π e b)).mpr h)
  have ha := last_slot p r a eq' (by
    intro t hta
    by_cases htb : t = b
    · subst t
      exact ⟨fun h => (sep h.1).elim, fun h => (hb h.1).elim⟩
    · exact good e t (.inr ⟨hta,htb⟩))
  exact (ha.mp ⟨.refl,.refl⟩).2

noncomputable def switch (π : Fam m d) (e : Fin m) (a b : Fin d) : Fam m d :=
  fun j => if j = e then (Equiv.swap a b).trans (π j) else π j

lemma switched {π : Fam m d} {e : Fin m} {a b : Fin d}
    (path : ReflTransGen (Without src dst e) (src e) (dst e))
    (sep : ¬R src dst π (src e,a) (src e,b)) :
    (∀ x y, R src dst π x y → R src dst (switch π e a b) x y) ∧
      R src dst (switch π e a b) (src e,a) (src e,b) := by
  let ρ := switch π e a b
  have other j t (h : j ≠ e ∨ (t ≠ a ∧ t ≠ b)) : ρ j t = π j t := by
    rcases h with h | ⟨ha,hb⟩
    · simp [ρ,switch,h]
    · by_cases hj : j = e <;> simp [ρ,switch,hj,Equiv.swap_apply_of_ne_of_ne ha hb]
  have ra := restore src dst path sep other
  have rb := restore src dst (ρ := ρ) path (a := b) (b := a)
    (fun h => sep (rev src dst h)) (fun j t h => other j t (h.imp_right And.symm))
  constructor
  · intro x y h
    apply extend src dst (S := R src dst ρ) id (rev src dst) (fun _ => .refl)
      (fun h k => h.trans k) _ h
    intro j t
    by_cases hj : j = e
    · subst j
      by_cases ha : t = a
      · subst t; exact ra
      by_cases hb : t = b
      · subst t; exact rb
      simpa only [id_eq,other e t (.inr ⟨ha,hb⟩)] using arc src dst ρ e t
    · simpa only [id_eq,other j t (.inl hj)] using arc src dst ρ j t
  · have cross := arc src dst ρ e a
    have eq : ρ e a = π e b := by simp [ρ,switch]
    rw [eq] at cross
    exact cross.trans (rev src dst rb)

lemma valid_switch {f : Fin n → Fin d → Fin q} {T π} (valid : Valid src dst f T π)
    (e) (a b : Fin d)
    (color : f (src e) a = f (src e) b ∨ f (dst e) (π e a) = f (dst e) (π e b)) :
    Valid src dst f T (switch π e a b) := by
  intro j i k
  rw [← valid j i k]
  by_cases hj : j = e
  · subst j
    rcases color with hc | hc
    · apply count_transport (Equiv.swap a b)
      intro t
      by_cases ha : t = a
      · simp [ha,switch,hc]
      by_cases hb : t = b
      · simp [hb,switch,hc]
      simp [switch,Equiv.swap_apply_of_ne_of_ne ha hb]
    · apply count_transport (Equiv.refl _)
      intro t
      by_cases ha : t = a
      · simp [ha,switch,hc]
      by_cases hb : t = b
      · simp [hb,switch,hc]
      simp [switch,Equiv.swap_apply_of_ne_of_ne ha hb]
  · simp [switch,hj]

noncomputable def pairs (π : Fam m d) : Finset (V (n := n) (d := d) × V (n := n) (d := d)) := by
  classical
  exact univ.filter (fun z => R src dst π z.1 z.2)

lemma optimal {f : Fin n → Fin d → Fin q} {T}
    (ex : ∃ π, Valid src dst f T π)
    (cover : ∀ v, ∃ e, (src e = v ∨ dst e = v) ∧
      ReflTransGen (Without src dst e) (src e) (dst e)) :
    ∃ π, Valid src dst f T π ∧
      ∀ v a b, f v a = f v b → R src dst π (v,a) (v,b) := by
  classical
  let opts := univ.filter (Valid src dst f T)
  obtain ⟨π₀,h₀⟩ := ex
  obtain ⟨π,hπ,maxi⟩ := opts.exists_max_image (fun π => (pairs src dst π).card)
    ⟨π₀,mem_filter.mpr ⟨mem_univ _,h₀⟩⟩
  have ok : Valid src dst f T π := (mem_filter.mp hπ).2
  have merge e a b (path : ReflTransGen (Without src dst e) (src e) (dst e))
      (color : f (src e) a = f (src e) b ∨ f (dst e) (π e a) = f (dst e) (π e b)) :
      R src dst π (src e,a) (src e,b) := by
    by_contra sep
    let ρ := switch π e a b
    obtain ⟨keep,new⟩ := switched src dst path sep
    have le := maxi ρ (mem_filter.mpr ⟨mem_univ _,valid_switch src dst ok e a b color⟩)
    apply (Nat.not_lt_of_ge le)
    apply card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro z hz
      exact mem_filter.mpr ⟨mem_univ _, keep _ _ (mem_filter.mp hz).2⟩
    · intro eq
      have hz : ((src e,a),(src e,b)) ∈ pairs src dst ρ := mem_filter.mpr ⟨mem_univ _,new⟩
      rw [← eq] at hz
      exact sep (mem_filter.mp hz).2
  refine ⟨π,ok,?_⟩
  intro v a b hc
  obtain ⟨e,h | h,path⟩ := cover v
  · subst v
    exact merge e a b path (.inl hc)
  · subst v
    let u := (π e).symm a
    let w := (π e).symm b
    have h := merge e u w path (.inr (by simpa [u,w] using hc))
    simpa [u,w] using ((rev src dst (arc src dst π e u)).trans h).trans (arc src dst π e w)

def Link (T : Fin m → Fin q → Fin q → Nat) (x y : Fin n × Fin q) := ∃ e,
  (x.1 = src e ∧ y.1 = dst e ∧ 0 < T e x.2 y.2) ∨
  (y.1 = src e ∧ x.1 = dst e ∧ 0 < T e y.2 x.2)

lemma result {f : Fin n → Fin d → Fin q} {T π} (ok : Valid src dst f T π)
    (same : ∀ v a b, f v a = f v b → R src dst π (v,a) (v,b)) (x y : V) :
    R src dst π x y ↔ ReflTransGen (Link src dst T) (x.1,f x.1 x.2) (y.1,f y.1 y.2) := by
  classical
  let g (x : V) := (x.1,f x.1 x.2)
  have witness e i j : 0 < T e i j ↔ ∃ t, f (src e) t = i ∧ f (dst e) (π e t) = j := by
    rw [← ok, count, card_pos]
    simp [Finset.Nonempty]
  constructor
  · intro h
    apply extend src dst (S := ReflTransGen (Link src dst T)) g _ (fun _ => .refl)
      (fun h k => h.trans k) _ h
    · intro p q hp
      induction hp with
      | refl => exact .refl
      | tail _ hh ih =>
        obtain ⟨e,hh⟩ := hh
        exact .head ⟨e,hh.symm⟩ ih
    · intro e t
      exact .single ⟨e,.inl ⟨rfl,rfl,(witness e _ _).mpr ⟨t,rfl,rfl⟩⟩⟩
  · intro h
    let seen (z : Fin n × Fin q) := ∃ t, f z.1 t = z.2 ∧ R src dst π x (z.1,t)
    have step {p q} (hh : Link src dst T p q) (hp : seen p) : seen q := by
      obtain ⟨u,hu,reach⟩ := hp
      obtain ⟨e,⟨hp,hq,pos⟩ | ⟨hq,hp,pos⟩⟩ := hh
      · obtain ⟨t,ht,kt⟩ := (witness e _ _).mp pos
        rw [hp] at hu reach
        exact ⟨π e t,hq ▸ kt,hq ▸ (reach.trans (same _ _ _ (hu.trans ht.symm))).trans (arc src dst π e t)⟩
      · obtain ⟨t,ht,kt⟩ := (witness e _ _).mp pos
        rw [hp] at hu reach
        exact ⟨t,hq ▸ ht,hq ▸ (reach.trans (same _ _ _ (hu.trans kt.symm))).trans (rev src dst (arc src dst π e t))⟩
    have walk {z} (path : ReflTransGen (Link src dst T) (g x) z) : seen z := by
      induction path with
      | refl => exact ⟨x.2,rfl,.refl⟩
      | tail _ hh ih => exact step hh ih
    obtain ⟨t,ht,reach⟩ := walk h
    exact reach.trans (same _ _ _ ht)

end PEqualNP.Outside.L_lib_2333

open PEqualNP.Outside.L_lib_2333

theorem PEqualNP.Outside.L_lib_2333 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n m q d : Nat) (src dst : Fin m → Fin n), 0 < n → 0 < d → (∀ e, src e ≠ dst e) →
  let adjWithout := fun (e : Fin m) (x y : Fin n) =>
    ∃ j : Fin m, j ≠ e ∧ ((src j = x ∧ dst j = y) ∨ (src j = y ∧ dst j = x))
  (∀ v : Fin n, ∃ e, (src e = v ∨ dst e = v) ∧
    Relation.ReflTransGen (adjWithout e) (src e) (dst e)) →
  let joined := fun (s : Nat) (π : Fin m → Equiv.Perm (Fin s))
      (x y : Fin n × Fin s) =>
    ∃ e, (x.1 = src e ∧ y.1 = dst e ∧ π e x.2 = y.2) ∨
      (y.1 = src e ∧ x.1 = dst e ∧ π e y.2 = x.2)
  ∀ (P : Fin n → Fin q → Nat) (T : Fin m → Fin q → Fin q → Nat),
    (∀ v, (∑ c, P v c) = d) →
    (∀ e c, (∑ j, T e c j) = P (src e) c ∧ (∑ j, T e j c) = P (dst e) c) →
    let link := fun (x y : Fin n × Fin q) => ∃ e,
      (x.1 = src e ∧ y.1 = dst e ∧ 0 < T e x.2 y.2) ∨
      (y.1 = src e ∧ x.1 = dst e ∧ 0 < T e y.2 x.2)
    ∃ (π : Fin m → Equiv.Perm (Fin d)) (f : Fin n → Fin d → Fin q),
      (∀ v c, (Finset.univ.filter (fun t => f v t = c)).card = P v c) ∧
      (∀ e i j, (Finset.univ.filter (fun t =>
        f (src e) t = i ∧ f (dst e) (π e t) = j)).card = T e i j) ∧
      ∀ x y : Fin n × Fin d, Relation.ReflTransGen (joined d π) x y ↔
        Relation.ReflTransGen link (x.1, f x.1 x.2) (y.1, f y.1 y.2)) := by
  classical
  intro n m q d src dst _ _ _ adj cover joined P T hp ht link
  obtain ⟨f,hf,ex⟩ := initial src dst P T hp ht
  obtain ⟨π,ok,same⟩ := optimal src dst ex cover
  exact ⟨π,f,hf,ok,result src dst ok same⟩
