import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2316_aux

open Finset

private def fiber {d q : ℕ} (f : Fin d → Fin q) (c : Fin q) : Finset (Fin d) :=
  univ.filter (fun j => f j = c)

private theorem mf {d q : ℕ} {f : Fin d → Fin q} {c : Fin q} {j : Fin d} :
    j ∈ fiber f c ↔ f j = c := by simp [fiber]

private theorem canPair {d q : ℕ} (f g : Fin d → Fin q) :
    (∃ π : Equiv.Perm (Fin d), ∀ j, f j ≠ g (π j)) ↔
    ∀ c, (fiber f c).card + (fiber g c).card ≤ d := by
  classical
  constructor
  · rintro ⟨π,hπ⟩ c
    have hd : Disjoint ((fiber f c).map π.toEmbedding) (fiber g c) := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨j,hj,hx⟩ := mem_map.mp hx
      change π j = x at hx
      exact hπ j ((mf.mp hj).trans ((mf.mp hy).symm.trans (congrArg g hx.symm)))
    simpa only [card_union_of_disjoint hd,card_map,Fintype.card_fin] using
      (card_le_univ (((fiber f c).map π.toEmbedding) ∪ fiber g c))
  · intro h
    have hall : ∀ A : Finset (Fin d), A.card ≤
        ((univ : Finset (Fin d)).filter (fun k => ∃ j ∈ A, f j ≠ g k)).card := by
      intro A
      by_cases hA : A.Nonempty
      · obtain ⟨j,hj⟩ := hA
        by_cases hh : ∀ i ∈ A, f i = f j
        · have nA : A ⊆ fiber f (f j) := fun i hi => mf.mpr (hh i hi)
          have nn : (fiber g (f j))ᶜ ⊆
              ((univ : Finset (Fin d)).filter (fun k => ∃ j ∈ A, f j ≠ g k)) := by
            intro i hi
            exact mem_filter.mpr ⟨mem_univ _,j,hj,fun e => mem_compl.mp hi (mf.mpr e.symm)⟩
          have hcard : (fiber f (f j)).card ≤ ((fiber g (f j))ᶜ).card := by
            rw [card_compl,Fintype.card_fin]
            have := h (f j)
            omega
          exact (card_le_card nA).trans (hcard.trans (card_le_card nn))
        · push_neg at hh
          obtain ⟨i,hi,he⟩ := hh
          have hfull : ((univ : Finset (Fin d)).filter (fun k => ∃ j ∈ A, f j ≠ g k)) = univ := by
            apply eq_univ_of_forall
            intro k
            refine mem_filter.mpr ⟨mem_univ _,?_⟩
            by_cases hk : f j = g k
            · exact ⟨i,hi,fun hk' => he (hk'.trans hk.symm)⟩
            · exact ⟨j,hj,hk⟩
          rw [hfull]
          exact card_le_univ _
      · rcases not_nonempty_iff_eq_empty.mp hA with rfl
        simp
    obtain ⟨p,hp,hp'⟩ :=
      (Fintype.all_card_le_filter_rel_iff_exists_injective (fun i j => f i ≠ g j)).mp (by
        intro A
        refine (hall A).trans (le_of_eq ?_)
        apply congrArg Finset.card
        ext j
        simp only [mem_filter])
    exact ⟨Equiv.ofBijective p ⟨hp,Finite.surjective_of_injective hp⟩,hp'⟩

private theorem noneFiber {d q : ℕ} {f : Fin d → Fin q} {c : Fin q}
    (h : ¬∃ j, f j = c) : (fiber f c).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  exact fun _ hj => h ⟨_,mf.mp hj⟩

private theorem support_one {d q : ℕ} {f : Fin d → Fin q} {S : Finset (Fin q)}
    (h : ∀ c, c ∈ S ↔ ∃ j, f j = c) (hs : S.card = 1) (c : Fin q) (hc : c ∈ S) :
    (fiber f c).card = d := by
  have he : S = {c} := by
    symm
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr hc) (by simp [hs])
  have ht : fiber f c = univ := by
    apply eq_univ_of_forall
    intro j
    have hh : f j ∈ S := (h _).mpr ⟨j,rfl⟩
    exact mf.mpr (by simpa [he] using hh)
  simp [ht]

private theorem majority {d q : ℕ} {f : Fin d → Fin q} {S : Finset (Fin q)}
    (h : ∀ c, c ∈ S ↔ ∃ j, f j = c) (hs : S.card = 2) (hd : d%2 ≠ 0) :
    ∃ c ∈ S, d/2 < (fiber f c).card := by
  obtain ⟨a,b,hab,hS⟩ := card_eq_two.mp hs
  have hdisj : Disjoint (fiber f a) (fiber f b) :=
    disjoint_left.mpr (fun _ ha hb => hab ((mf.mp ha).symm.trans (mf.mp hb)))
  have huniv : fiber f a ∪ fiber f b = univ := by
    apply eq_univ_of_forall
    intro j
    have hh := (h (f j)).mpr ⟨j,rfl⟩
    rw [hS,mem_insert,mem_singleton] at hh
    exact mem_union.mpr (hh.imp mf.mpr mf.mpr)
  have hsum := congrArg Finset.card huniv
  simp only [card_union_of_disjoint hdisj,card_univ,Fintype.card_fin] at hsum
  by_cases hA : d/2 < (fiber f a).card
  · exact ⟨a,by simp [hS],hA⟩
  · exact ⟨b,by simp [hS],by omega⟩

private theorem fiber_bound {d q k base : ℕ} {f : Fin d → Fin q} {c : Fin q}
    (hq : ∀ j ∈ fiber f c, j.val/base < k)
    (hr : ∀ i ∈ fiber f c, ∀ j ∈ fiber f c, i.val % base = j.val % base) :
    (fiber f c).card ≤ k := by
  let F : ↥(fiber f c) → Fin k := fun j => ⟨j.val.val/base,hq j.val j.property⟩
  have hi : Function.Injective F := by
    intro u v he
    apply Subtype.ext
    apply Fin.ext
    have hq' : u.val.val/base = v.val.val/base := congrArg Fin.val he
    have hr' := hr u.val u.property v.val v.property
    have hm := Nat.mod_add_div u.val.val base
    rw [hr',hq',Nat.mod_add_div] at hm
    exact hm.symm
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective F hi

private theorem distribution {d q : ℕ} (S : Finset (Fin q))
    (hS : S.Nonempty) (hs : S.card ≤ d) (p : Fin q)
    (hp : d%2 ≠ 0 → S.card = 2 → p ∈ S) :
    ∃ f : Fin d → Fin q, (∀ c, c ∈ S ↔ ∃ j, f j = c) ∧
      (2 ≤ S.card → ∀ c, (fiber f c).card ≤
        d/2+(if d%2 ≠ 0 ∧ S.card=2 ∧ p=c then 1 else 0)) := by
  classical
  let s := S.card
  have hpos : 0 < s := card_pos.mpr hS
  let z : Fin s := ⟨0,hpos⟩
  let b : Fin s ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let e : Fin s ≃ ↥S := if h : d%2≠0 ∧ s=2 then
    (Equiv.swap z (b.symm ⟨p,hp h.1 h.2⟩)).trans b else b
  have e₀ (h : d%2≠0 ∧ s=2) : (e z).val = p := by
    simp [e,h,Equiv.swap_apply_left]
  let r (j : Fin d) : Fin s := ⟨j.val % s, Nat.mod_lt _ hpos⟩
  let f (j : Fin d) := (e (r j)).val
  have hf (c : Fin q) : c ∈ S ↔ ∃ j, f j = c := by
    constructor
    · intro hc
      obtain ⟨i,hi⟩ := e.surjective ⟨c,hc⟩
      let j : Fin d := ⟨i.val,lt_of_lt_of_le i.isLt hs⟩
      have hEq : r j = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      exact ⟨j,by simp only [f,hEq,hi]⟩
    · rintro ⟨j,rfl⟩
      exact (e (r j)).property
  refine ⟨f,hf,?_⟩
  intro hlarge c
  have modEq (i : Fin d) (hi : i ∈ fiber f c) (j : Fin d) (hj : j ∈ fiber f c) :
      i.val % s = j.val % s :=
    congrArg Fin.val (e.injective (Subtype.ext ((mf.mp hi).trans (mf.mp hj).symm)))
  have cap (k : ℕ) (h : d ≤ s*k) : (fiber f c).card ≤ k := by
    apply fiber_bound (base := s) (hr := modEq)
    intro j _
    exact (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [Nat.mul_comm]; exact j.isLt.trans_le h)
  by_cases special : d%2≠0 ∧ s=2
  · by_cases hc : p = c
    · have h : d ≤ s*(d/2+1) := by rw [special.2,Nat.mul_add]; omega
      simpa [s, special.1, special.2, hc] using cap (d/2+1) h
    · suffices hh : (fiber f c).card ≤ d/2 by simpa [hc] using hh
      apply fiber_bound (base := s) (hr := modEq)
      intro j hj
      have jnz : j.val % s ≠ 0 := by
        intro hh
        have hEq : r j = z := Fin.ext hh
        have hh' : f j = p := (congrArg (fun i => (e i).val) hEq).trans (e₀ special)
        exact hc (hh'.symm.trans (mf.mp hj))
      rw [special.2] at jnz ⊢
      omega
  · have hlarge' : 2 ≤ s := hlarge
    have h : d ≤ s*(d/2) := by
      by_cases he : d%2 = 0
      · exact (show d ≤ 2*(d/2) by omega).trans (Nat.mul_le_mul_right _ hlarge')
      · have h3 : 3 ≤ s := by
          have ht : s ≠ 2 := fun ht => special ⟨he,ht⟩
          omega
        have h3d : 3 ≤ d := le_trans h3 hs
        exact (show d ≤ 3*(d/2) by omega).trans (Nat.mul_le_mul_right _ h3)
    exact (cap _ h).trans (Nat.le_add_right _ _)

private theorem theoremMain {n q d : ℕ} (hd : 0 < d)
    (E : Fin n → Fin n → Prop) (L S : Fin n → Finset (Fin q)) :
    (∃ (π : Fin n → Fin n → Equiv.Perm (Fin d)) (f : Fin n → Fin d → Fin q),
      (∀ u j, f u j ∈ L u) ∧
      (∀ u v, E u v → ∀ j, f u j ≠ f v (π u v j)) ∧
      ∀ u c, c ∈ S u ↔ ∃ j, f u j = c) ↔
    (∀ u, (S u).Nonempty ∧ S u ⊆ L u ∧ (S u).card ≤ d) ∧
    (∀ u v, E u v →
      ((S u).card = 1 → Disjoint (S u) (S v)) ∧
      ((S v).card = 1 → Disjoint (S u) (S v))) ∧
    (d % 2 = 0 ∨ ∃ pick : Fin n → Fin q,
      (∀ u, (S u).card = 2 → pick u ∈ S u) ∧
      ∀ u v, E u v → (S u).card = 2 → (S v).card = 2 → pick u ≠ pick v) := by
  classical
  constructor
  · rintro ⟨π,f,hL,hE,hS⟩
    have pair (u v : Fin n) (he : E u v) (c : Fin q) :
        (fiber (f u) c).card + (fiber (f v) c).card ≤ d :=
      (canPair _ _).mp ⟨π u v,hE u v he⟩ c
    refine ⟨?_,?_,?_⟩
    · intro u
      refine ⟨⟨f u ⟨0,hd⟩,(hS u _).mpr ⟨_,rfl⟩⟩,?_,?_⟩
      · intro c hc
        obtain ⟨j,rfl⟩ := (hS u c).mp hc
        exact hL u j
      · have hh : S u = univ.image (f u) := by ext c; simp [hS]
        rw [hh]
        exact card_image_le.trans_eq (by simp)
    · intro u v he
      constructor <;> intro hSize <;> apply disjoint_left.mpr <;> intro c h₁ h₂
      · obtain ⟨j,hj⟩ := (hS v c).mp h₂
        have hpos := card_pos.mpr ⟨j,mf.mpr hj⟩
        have hh := pair u v he c
        rw [support_one (hS u) hSize c h₁] at hh
        omega
      · obtain ⟨j,hj⟩ := (hS u c).mp h₁
        have hpos := card_pos.mpr ⟨j,mf.mpr hj⟩
        have hh := pair u v he c
        rw [support_one (hS v) hSize c h₂] at hh
        omega
    · by_cases hEven : d%2 =0
      · exact Or.inl hEven
      · right
        have M (u : Fin n) : ∃ c, (S u).card=2 → c ∈ S u ∧ d/2 < (fiber (f u) c).card := by
          by_cases hSize : (S u).card=2
          · obtain ⟨c,hc,hd⟩ := majority (hS u) hSize hEven
            exact ⟨c,fun _ => ⟨hc,hd⟩⟩
          · exact ⟨f u ⟨0,hd⟩,fun h => (hSize h).elim⟩
        choose p hp using M
        refine ⟨p,fun u h => (hp u h).1,?_⟩
        intro u v he hu hv h
        have h₁ := (hp u hu).2
        have h₂ := (hp v hv).2
        have h₃ := pair u v he (p v)
        rw [h] at h₁
        omega
  · rintro ⟨hS,hE,hParity⟩
    have anyPick : ∃ p : Fin n → Fin q,
        (d%2≠0 → ∀ u, (S u).card=2 → p u ∈ S u) ∧
        (d%2≠0 → ∀ u v, E u v → (S u).card=2 → (S v).card=2 → p u ≠ p v) := by
      rcases hParity with hEven | ⟨p,hp,hp'⟩
      · exact ⟨fun u => (hS u).1.choose,fun h => (h hEven).elim,fun h => (h hEven).elim⟩
      · exact ⟨p,fun _ => hp,fun _ => hp'⟩
    obtain ⟨p,hp,hp'⟩ := anyPick
    have ran (u : Fin n) := distribution (S u) (hS u).1 (hS u).2.2 (p u)
      (fun h => hp h u)
    choose f hf hcap using ran
    have pair (u v : Fin n) (he : E u v) (c : Fin q) :
        (fiber (f u) c).card + (fiber (f v) c).card ≤ d := by
      by_cases hu : c ∈ S u
      · by_cases hv : c ∈ S v
        · have hPosU := card_pos.mpr (hS u).1
          have hPosV := card_pos.mpr (hS v).1
          have hneU : (S u).card ≠ 1 := fun h => disjoint_left.mp ((hE u v he).1 h) hu hv
          have hneV : (S v).card ≠ 1 := fun h => disjoint_left.mp ((hE u v he).2 h) hu hv
          have h₁ := hcap u (by omega) c
          have h₂ := hcap v (by omega) c
          by_cases h₃ : d%2≠0 ∧ (S u).card=2 ∧ p u=c 
          · have hn : ¬(d%2≠0 ∧ (S v).card=2 ∧ p v=c) :=
              fun hh => hp' h₃.1 u v he h₃.2.1 hh.2.1 (h₃.2.2.trans hh.2.2.symm)
            rw [ite_eq_left h₃] at h₁
            rw [ite_eq_right hn] at h₂
            omega
          · rw [ite_eq_right h₃] at h₁
            split_ifs at h₂ with hh
            · have := hh.1
              omega
            · omega
        · have hh := noneFiber (f := f v) (c := c) (fun h => hv ((hf v c).mpr h))
          simpa only [hh,add_zero,Fintype.card_fin] using (card_le_univ (fiber (f u) c))
      · have hh := noneFiber (f := f u) (c := c) (fun h => hu ((hf u c).mpr h))
        simpa only [hh,zero_add,Fintype.card_fin] using (card_le_univ (fiber (f v) c))
    have hMatch (u v) (he : E u v) := (canPair (f u) (f v)).mpr (pair u v he)
    refine ⟨fun u v => if he : E u v then (hMatch u v he).choose else Equiv.refl _,f,?_,?_,hf⟩
    · intro u j
      exact (hS u).2.1 ((hf u _).mpr ⟨j,rfl⟩)
    · intro u v he j
      simpa only [dite_eq_left he] using (hMatch u v he).choose_spec j

end PEqualNP.Outside.L_lib_2316_aux

theorem PEqualNP.Outside.L_lib_2316 :
    ∀ (n q d : Nat), 0 < d →
  ∀ (E : Fin n → Fin n → Prop), (∀ u v, E u v → u.val < v.val) →
  ∀ L S : Fin n → Finset (Fin q),
    (∃ (π : Fin n → Fin n → Equiv.Perm (Fin d)) (f : Fin n → Fin d → Fin q),
      (∀ u j, f u j ∈ L u) ∧
      (∀ u v, E u v → ∀ j, f u j ≠ f v (π u v j)) ∧
      ∀ u c, c ∈ S u ↔ ∃ j, f u j = c) ↔
    (∀ u, (S u).Nonempty ∧ S u ⊆ L u ∧ (S u).card ≤ d) ∧
    (∀ u v, E u v →
      ((S u).card = 1 → Disjoint (S u) (S v)) ∧
      ((S v).card = 1 → Disjoint (S u) (S v))) ∧
    (d % 2 = 0 ∨ ∃ pick : Fin n → Fin q,
      (∀ u, (S u).card = 2 → pick u ∈ S u) ∧
      ∀ u v, E u v → (S u).card = 2 → (S v).card = 2 → pick u ≠ pick v) := by
  intro n q d hd E _
  exact PEqualNP.Outside.L_lib_2316_aux.theoremMain hd E
