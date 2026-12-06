import Mathlib.Data.Fintype.Perm
namespace PEqualNP.Outside.L_lib_2245_aux
-- SPDX-License-Identifier: Apache-2.0
-- bose317. Original proof by detours around a missing matched edge.
open Relation
variable {α : Type} [Fintype α] [DecidableEq α]
abbrev Perm (α : Type) := Equiv.Perm α
abbrev Path (R : α → α → Prop) := ReflTransGen R

theorem escape (p : Perm α) (D : α → Prop) (a : α) (ha : ¬D a) (hb : D (p a)) :
    ∃ x, D x ∧ ¬ D (p x) := by
  classical
  by_contra! closed
  let f : Subtype D → Subtype D := fun z => ⟨p z.val, closed z.val z.property⟩
  have hi : Function.Injective f := by
    intro u v e
    exact Subtype.ext (p.injective (congrArg Subtype.val e))
  obtain ⟨x,hx⟩ := Finite.injective_iff_surjective.mp hi ⟨p a,hb⟩
  have e : x.val = a := p.injective (congrArg Subtype.val hx)
  exact ha (e ▸ x.property)

-- Close a directed path with the reverse edge. Keep a pool of routable
-- vertices so that revisits never require a walk with repeated vertices.
def route (R : α → α → Prop) (a b : α) (p : Perm α) :=
  p b = a ∧ ∀ x, x ≠ b → p x ≠ x → R x (p x)
theorem closePath {R : α → α → Prop} {a b} (h : Path R a b) :
    ∃ p, route R a b p := by
  classical
  have aux : ∃ D : Set α, b ∈ D ∧ ∀ z ∈ D, ∃ p, route R a z p ∧ ∀ x, x ∉ D → p x = x := by
    induction h with
    | refl =>
      refine ⟨{a}, by simp,?_⟩
      rintro _ rfl
      exact ⟨Equiv.refl _,⟨rfl,by simp⟩,by simp⟩
    | @tail u v h e ih =>
      obtain ⟨D,hu,hd⟩ := ih
      by_cases hv : v ∈ D
      · exact ⟨D,hv,hd⟩
      refine ⟨insert v D,by simp,?_⟩
      intro z hz
      rcases Set.mem_insert_iff.mp hz with hz|hz
      · subst z
        obtain ⟨p,⟨pa,pr⟩,pn⟩ := hd u hu
        let q := (Equiv.swap u v).trans p
        have qa : q v = a := by simp [q,pa]
        have qb : q u = v := by simp [q,pn _ hv]
        have same (x) (l : x ≠ u) (r : x ≠ v) : q x = p x := by
          simp [q,Equiv.swap_apply_of_ne_of_ne l r]
        refine ⟨q,⟨qa,?_⟩,?_⟩
        · intro x r m
          by_cases l : x = u
          · subst x; rwa [qb]
          rw [same x l r] at m ⊢
          exact pr _ l m
        · intro x hx
          simp only [Set.mem_insert_iff,not_or] at hx
          rw [same x (by rintro rfl; exact hx.2 hu) hx.1,pn _ hx.2]
      · obtain ⟨p,hr,hs⟩ := hd z hz
        exact ⟨p,hr,fun x hx => hs x (fun h => hx (Set.mem_insert_of_mem _ h))⟩
  obtain ⟨D,hb,hD⟩ := aux
  obtain ⟨p,hr,_⟩ := hD b hb
  exact ⟨p,hr⟩
def strip (E : α → α → Prop) (h x y : α) := E x y ∧ x ≠ h ∧ y ≠ h
theorem avoid {E : α → α → Prop} {h a b} (ha : a ≠ h) (p : Path (strip E h) a b) : b ≠ h := by
  cases p with
  | refl => exact ha
  | tail _ e => exact e.2.2
def corridor (R : α → α → Prop) (a b x : α) := Path R a x ∧ Path R x b
theorem liftWalk {R F : α → α → Prop} {a b} (p : Path R a b)
    (hf : ∀ x y, R x y → corridor R a b x → corridor R a b y → F x y) : Path F a b := by
  have aux : ∀ z, Path R a z → Path R z b → Path F a z := by
    intro z h
    induction h with
    | refl => exact fun _ => .refl
    | @tail u v h e ih =>
      intro q
      exact (ih (.head e q)).tail (hf _ _ e ⟨h,.head e q⟩ ⟨h.tail e,q⟩)
  exact aux b p .refl
def single (E : α → α → Prop) (u v : α) :=
  ∃ p : Perm α, p u = v ∧ ∀ x, x ≠ u → E x (p x)
def paired (E : α → α → Prop) (u v k l : α) :=
  ∃ p : Perm α, p u = v ∧ p k = l ∧ ∀ x, x ≠ u → x ≠ k → E x (p x)
variable {E : α → α → Prop} {h u v k l : α}
theorem noShort (diag : ∀ x, x ≠ h → E x x) (hu : u ≠ h)
    (bad : ¬paired E u v h h) : ¬Path (strip E h) v u := by
  intro p
  obtain ⟨f,fu,fr⟩ := closePath p
  have fix : f h = h := by
    by_contra e
    exact (fr h hu.symm e).2.1 rfl
  apply bad
  refine ⟨f,fu,fix,?_⟩
  intro x a b
  by_cases m : f x = x
  · rw [m];exact diag x b
  · exact (fr _ a m).1
theorem via (hu : u ≠ h) (hv : v ≠ h)
    (no : ¬Path (strip E h) v u) (s : single E u v) :
    (∃ b, Path (strip E h) v b ∧ E b h) ∧ (∃ a, E h a ∧ Path (strip E h) a u) := by
  obtain ⟨p,pu,pg⟩ := s
  constructor
  · obtain ⟨x,hx,hy⟩ := escape p (fun x => Path (strip E h) v x) u no (pu ▸ .refl)
    have m := pg x (by rintro rfl;exact no hx)
    have e : p x = h := by
      by_contra e
      exact hy (hx.tail ⟨m,avoid hv hx,e⟩)
    exact ⟨x,hx,e ▸ m⟩
  · classical
    obtain ⟨x,hx,hy⟩ := escape p (fun x => ¬Path (strip E h) x u) u (by exact not_not.mpr .refl) (by rwa [pu])
    have z := not_not.mp hy
    have m := pg x (by rintro rfl;exact hx .refl)
    have pnh : p x ≠ h := by
      intro a
      rw [a] at z
      rcases z.cases_head with t|⟨_,e,_⟩
      · exact hu t.symm
      · exact e.2.1 rfl
    have xe : x = h := by
      by_contra e
      exact hx (.head ⟨m,e,pnh⟩ z)
    subst x
    exact ⟨_,m,z⟩
theorem noRound (diag : ∀ x, x ≠ h → E x x) (nb : ¬∃ p : Perm α, ∀ x, E x (p x))
    {a b} (ea : E h a) (eb : E b h) (q : Path (strip E h) a b) : False := by
  have t : Path E a b := liftWalk q (fun _ _ e _ _ => e.1)
  obtain ⟨p,ph,pr⟩ := closePath (t.tail eb)
  apply nb
  refine ⟨p,?_⟩
  intro x
  by_cases e : x = h
  · subst x; rwa [ph]
  by_cases g : p x = x
  · rw [g];exact diag _ e
  exact pr x e g
-- An off-diagonal shortcut, together with two paths to the missing
-- row, forces a perfect matching using exactly the two controls.
theorem bridge (diag : ∀ x, x ≠ h → E x x) (nb : ¬∃ p : Perm α, ∀ x, E x (p x))
    (hu : u ≠ h) (hv : v ≠ h) (hk : k ≠ h) (hl : l ≠ h)
    (su : single E u v) (sk : single E k l)
    (no : ¬Path (strip E h) v u) (nk : ¬Path (strip E h) l k)
    (q : Path (strip E h) v k) : paired E u v k l := by
  classical
  obtain ⟨a,ea,pa⟩ := (via hu hv no su).2
  obtain ⟨b,pb,eb⟩ := (via hk hl nk sk).1
  let R := strip E h
  let A := corridor R a u
  let B := corridor R l b
  let Z := corridor R v k
  have au : A u := ⟨pa,.refl⟩
  have aa : A a := ⟨.refl,pa⟩
  have bl : B l := ⟨.refl,pb⟩
  have bb : B b := ⟨pb,.refl⟩
  have zv : Z v := ⟨.refl,q⟩
  have zk : Z k := ⟨q,.refl⟩
  have az {x} (j : A x) (t : Z x) : False := no (t.1.trans j.2)
  have bz {x} (j : B x) (t : Z x) : False := nk (j.1.trans t.2)
  have ab {x} (j : A x) (t : B x) : False := noRound diag nb ea eb (j.1.trans t.2)
  have zh : ¬Z h := fun t => avoid hv t.1 rfl
  have ah : ¬A h := by
    intro t
    rcases t.2.cases_head with e|⟨_,e,_⟩
    · exact hu e.symm
    · exact e.2.1 rfl
  let F := fun x y => (E x y ∧ (Z x → Z y) ∧ (A y → A x ∨ x = h)) ∨ (x = k ∧ y = l)
  have z' : Path F v k := liftWalk q (fun _ _ e _ hy =>
    Or.inl ⟨e.1,fun _ => hy,fun g => (az g hy).elim⟩)
  have b' : Path F l b := liftWalk pb (fun _ _ e hx hy =>
    Or.inl ⟨e.1,fun g => (bz hx g).elim,fun g => (ab g hy).elim⟩)
  have a' : Path F a u := liftWalk pa (fun _ _ e hx _ =>
    Or.inl ⟨e.1,fun g => (az hx g).elim,fun _ => Or.inl hx⟩)
  have fkl : F k l := Or.inr ⟨rfl,rfl⟩
  have fbh : F b h := Or.inl ⟨eb,fun g => (bz bb g).elim,fun g => (ah g).elim⟩
  have fha : F h a := Or.inl ⟨ea,fun g => (zh g).elim,fun _ => Or.inr rfl⟩
  obtain ⟨p,pu,pr⟩ := closePath (((((z'.tail fkl).trans b').tail fbh).tail fha).trans a')
  have pk : p k = l := by
    obtain ⟨x,hx,hy⟩ := escape p Z u (az au) (by rwa [pu])
    rcases pr x (by rintro rfl;exact az au hx) (by intro e;rw [e] at hy;exact hy hx) with t|⟨rfl,t⟩
    · exact (hy (t.2.1 hx)).elim
    · exact t
  have ph : p h ≠ h := by
    obtain ⟨x,hx,hy⟩ := escape p (fun x => ¬A x) u (not_not.mpr au) (by rw [pu];exact fun g => az g zv)
    have pos : A (p x) := not_not.mp hy
    have neg : p x ≠ x := by intro e;rw [e] at pos;exact hx pos
    rcases pr x (by rintro rfl;exact hx au) neg with t|⟨_,t⟩
    · rcases t.2.2 pos with a|rfl
      · exact (hx a).elim
      · exact neg
    · rw [t] at pos; exact (ab pos bl).elim
  refine ⟨p,pu,pk,?_⟩
  intro x u' k'
  by_cases m : p x = x
  · rw [m];exact diag _ (by rintro rfl;exact ph m)
  rcases pr x u' m with t|t
  · exact t.1
  · exact (k' t.1).elim
theorem uniqueDefect (p : Perm α) (nb : ¬∃ q : Perm α, ∀ x, E x (q x))
    (hs : ∀ x, ¬E x (p x) → single E x (p x))
    (ht : ∀ x z, x ≠ z → ¬E x (p x) → ¬E z (p z) → ¬paired E x (p x) z (p z))
    (hh : ¬ E h (p h)) : ∀ u, u ≠ h → E u (p u) := by
  classical
  obtain ⟨f,fh,fg⟩ := hs h hh
  let F := fun x y => E x (f y)
  let t := p.trans f.symm
  have fp (x) : f (t x) = p x := by simp [t]
  have th : t h = h := f.injective ((fp h).trans fh.symm)
  have apart {x} (hx : x ≠ h) : t x ≠ h := fun e => hx (t.injective (e.trans th.symm))
  have diag : ∀ x, x ≠ h → F x x := fg
  have empty : ¬∃ r : Perm α, ∀ x, F x (r x) := by
    rintro ⟨r,hr⟩
    exact nb ⟨r.trans f,hr⟩
  have one {x} (hx : ¬E x (p x)) : single F x (t x) := by
    obtain ⟨r,rx,rg⟩ := hs x hx
    refine ⟨r.trans f.symm,by simp [t,rx],?_⟩
    intro w e
    simpa [F] using rg w e
  have two {x z} (d : x ≠ z) (hx : ¬E x (p x)) (hz : ¬E z (p z)) :
      ¬paired F x (t x) z (t z) := by
    rintro ⟨r,rx,rz,rg⟩
    exact ht x z d hx hz ⟨r.trans f,by simp [rx,fp],by simp [rz,fp],rg⟩
  have ns {x} (d : x ≠ h) (hx : ¬E x (p x)) : ¬Path (strip F h) (t x) x := by
    apply noShort diag d
    simpa [th] using two d hx hh
  intro u du
  by_contra hu
  obtain ⟨k,q,w⟩ := escape t (fun z => Path (strip F h) (t u) z) u (ns du hu) .refl
  have dk : k ≠ h := avoid (apart du) q
  have hk : ¬E k (p k) := by
    intro e
    exact w (q.tail ⟨by simpa [F,fp] using e, dk, apart dk⟩)
  have d : u ≠ k := by rintro rfl;exact ns du hu q
  exact two d hu hk (bridge diag empty du (apart du) dk (apart dk) (one hu) (one hk)
    (ns du hu) (ns dk hk) q)
theorem counts (B T : Finset (α × α)) (M : Finset (α × α) → Finset (Perm α))
    (spec : ∀ X p, p ∈ M X ↔ ∀ x, (x,p x) ∈ B ∨ (x,p x) ∈ X)
    (H : ∀ X ⊆ T, X.card ≤ 2 → (M X).card = X.card) (X) (hX : X ⊆ T) :
    (M X).card = X.card := by
  classical
  let E := fun x y => (x,y) ∈ B
  have emp : M ∅ = ∅ := Finset.card_eq_zero.mp (H _ (by simp) (by simp))
  have nb : ¬∃ p : Perm α, ∀ x, E x (p x) := by
    rintro ⟨p,hp⟩
    have hi := (spec ∅ p).mpr (fun x => .inl (hp x))
    simp [emp] at hi
  have bad (p : Perm α) : ∃ x, ¬E x (p x) := by
    by_contra! c
    exact nb ⟨p,c⟩
  have pick (e) (hh : e ∈ T) : ∃ p, M {e} = {p} :=
    Finset.card_eq_one.mp (by simpa using H {e} (by simpa using hh) (by simp))
  choose f F using pick
  have fs (e) (he : e ∈ T) : f e he ∈ M {e} := by rw [F e he];simp
  have mono {U W : Finset (α × α)} (d : U ⊆ W) : M U ⊆ M W := by
    intro p hp
    exact (spec W p).mpr (fun x => ((spec U p).mp hp x).imp_right (fun z => d z))
  have loc {e p} (hp : p ∈ M {e}) {x} (d : ¬E x (p x)) : (x,p x) = e :=
    Finset.mem_singleton.mp (((spec _ _).mp hp x).resolve_left d)
  have inj (e) (he : e ∈ T) (z) (hz : z ∈ T) (q : f e he = f z hz) : e = z := by
    obtain ⟨x,b⟩ := bad (f e he)
    have m := fs z hz
    rw [←q] at m
    exact (loc (fs e he) b).symm.trans (loc m b)
  have pair (e) (he : e ∈ T) (z) (hz : z ∈ T) (d : e ≠ z) :
      M {e,z} = {f e he,f z hz} := by
    have diff : f e he ≠ f z hz := fun q => d (inj _ he _ hz q)
    have sub : ({e,z} : Finset _) ⊆ T := by simp [Finset.insert_subset_iff,he,hz]
    have eq := H {e,z} sub (by simp [d])
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨mono (by simp) (fs e he),mono (by simp) (fs z hz)⟩
    · rw [eq];simp [d,diff]
  symm
  refine Finset.card_bij (fun e he => f e (hX he)) ?_ ?_ ?_
  · intro e he; exact mono (by simpa using he) (fs _ (hX he))
  · intro e he z hz q;exact inj _ _ _ _ q
  · intro p hp
    have hit {x} (hx : ¬ E x (p x)) : (x,p x) ∈ X := ((spec _ _).mp hp x).resolve_left hx
    have single' (x) (hx : ¬ E x (p x)) : single E x (p x) := by
      let t := f (x,p x) (hX (hit hx))
      have m : t ∈ M {(x,p x)} := fs _ _
      obtain ⟨u,b⟩ := bad t
      have i := loc m b
      have ux : u = x := congrArg Prod.fst i
      subst u
      refine ⟨t,congrArg Prod.snd i,?_⟩
      intro v hv
      by_contra c
      exact hv (congrArg Prod.fst (loc m c))
    have deny (x z) (d : x ≠ z) (hx : ¬ E x (p x)) (hz : ¬ E z (p z)) :
        ¬paired E x (p x) z (p z) := by
      rintro ⟨r,rx,rz,hr⟩
      have a := hX (hit hx)
      have b := hX (hit hz)
      have neq : (x,p x) ≠ (z,p z) := fun e => d (congrArg Prod.fst e)
      have m : r ∈ M {(x,p x),(z,p z)} := by
        apply (spec _ _).mpr
        intro w
        by_cases e : w = x
        · subst w;right;simp [rx]
        by_cases j : w = z
        · subst w;right;simp [rz]
        exact .inl (hr _ e j)
      rw [pair _ a _ b neq,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with m|m
      · have fz : ¬E z (r z) := by rwa [rz]
        have h : r ∈ M {(x,p x)} := by rw [m];exact fs _ _
        exact d (congrArg Prod.fst (loc h fz)).symm
      · have fx : ¬E x (r x) := by rwa [rx]
        have h : r ∈ M {(z,p z)} := by rw [m];exact fs _ _
        exact d (congrArg Prod.fst (loc h fx))
    obtain ⟨x,hx⟩ := bad p
    have alone := uniqueDefect p nb single' deny hx
    have m : p ∈ M {(x,p x)} := by
      apply (spec _ _).mpr
      intro w
      by_cases e : w = x
      · right;simp [e]
      · exact .inl (alone w e)
    rw [F _ (hX (hit hx)),Finset.mem_singleton] at m
    exact ⟨_,hit hx,m.symm⟩
end PEqualNP.Outside.L_lib_2245_aux
theorem PEqualNP.Outside.L_lib_2245 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : ℕ) (E T : Finset (Fin n × Fin n)),
  let count := fun X : Finset (Fin n × Fin n) =>
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun σ => ∀ i : Fin n, (i, σ i) ∈ E ∪ X)).card
  (∀ X : Finset (Fin n × Fin n), X ⊆ T → X.card ≤ 2 → count X = X.card) →
  ∀ X : Finset (Fin n × Fin n), X ⊆ T → count X = X.card := by
  classical
  intro n E T count H X hX
  let M := fun U : Finset (Fin n × Fin n) =>
    (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun σ => ∀ i : Fin n, (i,σ i) ∈ E ∪ U)
  have eq (U) : count U = (M U).card := by unfold count M; apply congrArg Finset.card; ext; simp
  rw [eq]
  apply PEqualNP.Outside.L_lib_2245_aux.counts E T M _ _ X hX
  · simp [M]
  · simpa only [eq] using H
