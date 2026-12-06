import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3492_aux

def tri (v : Nat) := v*(v-1)/2
abbrev Edge (v : Nat) := {e : Fin v × Fin v // e.1 < e.2}
abbrev Graph (v : Nat) := Fin (tri v) → Bool

theorem tri_mono : Monotone tri := by
  intro i j h
  simpa only [tri, ← Nat.choose_two_right] using Nat.choose_le_choose 2 h

theorem tri_succ (j : Nat) : tri (j+1) = tri j + j := by
  simp only [tri, ← Nat.choose_two_right]
  rw [show (2 : Nat) = 1+1 from rfl, Nat.choose_succ_succ', Nat.choose_one_right]
  omega

def idx {v : Nat} (e : Edge v) : Fin (tri v) :=
  ⟨tri e.val.2.val + e.val.1.val, by
    have h := tri_mono (Nat.succ_le_of_lt e.val.2.isLt)
    rw [tri_succ] at h
    have h' : e.val.1.val < e.val.2.val := e.property
    omega⟩

theorem idx_inj {v : Nat} : Function.Injective (@idx v) := by
  intro e f h
  have hv : tri e.val.2.val + e.val.1.val = tri f.val.2.val + f.val.1.val :=
    congrArg Fin.val h
  have hE : e.val.1.val < e.val.2.val := e.property
  have hF : f.val.1.val < f.val.2.val := f.property
  have hh : e.val.2.val = f.val.2.val := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with ht|ht
    · have hm := tri_mono (Nat.succ_le_of_lt ht)
      rw [tri_succ] at hm
      omega
    · have hm := tri_mono (Nat.succ_le_of_lt ht)
      rw [tri_succ] at hm
      omega
  apply Subtype.ext
  exact Prod.ext (Fin.ext (by rw [hh] at hv; omega)) (Fin.ext hh)

theorem count_support {n : Nat} (x : Fin n → Bool) :
    ((Finset.univ : Finset (Fin n)).filter (fun i => x i = true)).card =
      (List.ofFn x).count true := by
  rw [Finset.card_filter]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ,List.ofFn_succ,List.count_cons,ih]
    cases x 0 <;> simp [Nat.add_comm]

def cross {v : Nat} (W : Finset (Fin v)) (e : Edge v) :=
  (e.val.1 ∈ W ↔ e.val.2 ∉ W)

theorem singleton_cross {v : Nat} (i : Fin v) (e : Edge v) :
    cross {i} e ↔ e.val.1 = i ∨ e.val.2 = i := by
  have h : ¬ (e.val.1 = i ∧ e.val.2 = i) := fun ⟨hl,hr⟩ => e.property.ne (hl.trans hr.symm)
  simp only [cross,Finset.mem_singleton]
  tauto

theorem small_cut {v : Nat} (hv : 4 ≤ v) (M : Finset (Edge v)) (hm : M.card ≤ 2) :
    ∃ W : Finset (Fin v), W.Nonempty ∧ (∃ z, z ∉ W) ∧ ∀ e ∈ M, cross W e := by
  classical
  have hc : M.card = 0 ∨ M.card = 1 ∨ M.card = 2 := by omega
  rcases hc with h|h|h
  · have he := Finset.card_eq_zero.mp h
    subst M
    let a : Fin v := ⟨0,by omega⟩
    let b : Fin v := ⟨1,by omega⟩
    refine ⟨{a},by simp,⟨b,?_⟩,by simp⟩
    simp only [Finset.mem_singleton]
    intro he
    have hh := congrArg Fin.val he
    simp [a,b] at hh
  · obtain ⟨e,rfl⟩ := Finset.card_eq_one.mp h
    exact ⟨{e.val.1},by simp,⟨e.val.2,by simpa using e.property.ne.symm⟩,
      fun f hf => (singleton_cross _ _).mpr (Or.inl (congrArg (fun e : Edge v => e.val.1)
        (Finset.mem_singleton.mp hf)))⟩
  · obtain ⟨e,f,_,rfl⟩ := Finset.card_eq_two.mp h
    by_cases h₁ : cross {e.val.1} f
    · refine ⟨{e.val.1},by simp,⟨e.val.2,by simpa using e.property.ne.symm⟩,?_⟩
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl|he
      · exact (singleton_cross _ _).mpr (Or.inl rfl)
      · exact (Finset.mem_singleton.mp he) ▸ h₁
    · by_cases h₂ : cross {e.val.2} f
      · refine ⟨{e.val.2},by simp,⟨e.val.1,by simpa using e.property.ne⟩,?_⟩
        intro g hg
        rcases Finset.mem_insert.mp hg with rfl|he
        · exact (singleton_cross _ _).mpr (Or.inr rfl)
        · exact (Finset.mem_singleton.mp he) ▸ h₂
      · rw [singleton_cross,not_or] at h₁ h₂
        refine ⟨{e.val.1,f.val.1},by simp,⟨e.val.2,by simp [e.property.ne.symm,Ne.symm h₂.1]⟩,?_⟩
        intro g hg
        rcases Finset.mem_insert.mp hg with he|he
        · subst g
          simp [cross,e.property.ne.symm,Ne.symm h₂.1]
        · have hg' : g = f := Finset.mem_singleton.mp he
          subst g
          simp [cross,h₁.2,f.property.ne.symm]

theorem cut_card {v : Nat} (hv : 4 ≤ v) (W : Finset (Fin v)) (hp : W.Nonempty)
    (hq : ∃ b, b ∉ W) (C : Finset (Edge v)) (hC : ∀ e, e ∈ C ↔ cross W e) :
    3 ≤ C.card := by
  classical
  let S := W.product Wᶜ
  have S_mem (z : S) : z.val.1 ∈ W ∧ z.val.2 ∉ W := by
    have hh := Finset.mem_product.mp z.property
    exact ⟨hh.1, Finset.mem_compl.mp hh.2⟩
  let e (z : S) : Edge v :=
    if h : z.val.1 < z.val.2 then ⟨z.val,h⟩
    else ⟨z.val.swap, lt_of_le_of_ne (le_of_not_gt h)
      (fun he => (S_mem z).2 (by
        have h' : z.val.2 = z.val.1 := he
        rw [h']
        exact (S_mem z).1))⟩
  have he (z : S) : e z ∈ C := by
    apply (hC _).mpr
    have hs := S_mem z
    by_cases hh : z.val.1 < z.val.2 <;> simp [e,hh,cross,hs.1,hs.2]
  let f (z : S) : C := ⟨e z, he z⟩
  let read (p : Edge v) : Fin v × Fin v := if p.val.1 ∈ W then p.val else p.val.swap
  have back (z : S) : read (e z) = z.val := by
    have hs := S_mem z
    by_cases hh : z.val.1 < z.val.2 <;> simp [e,hh,read,hs.1,hs.2]
  have inj : Function.Injective f := by
    intro x y hh
    apply Subtype.ext
    rw [← back x,← back y]
    exact congrArg read (congrArg (fun e : C => e.val) hh)
  have hec := Fintype.card_le_of_injective f inj
  have hs₁ : 1 ≤ W.card := hp.card_pos
  have hs₂ : 1 ≤ Wᶜ.card := (show Wᶜ.Nonempty from ⟨Classical.choose hq,
    Finset.mem_compl.mpr (Classical.choose_spec hq)⟩).card_pos
  have hsum : W.card + Wᶜ.card = v := by simp
  have hsprod : S.card = W.card * Wᶜ.card := Finset.card_product _ _
  have hbig : 3 ≤ S.card := by
    rw [hsprod]
    calc
      3 ≤ W.card + Wᶜ.card - 1 := by omega
      _ = W.card + (Wᶜ.card-1) := by omega
      _ ≤ W.card + W.card*(Wᶜ.card-1) := by
        have hh := Nat.mul_le_mul_right (Wᶜ.card-1) hs₁
        simpa using Nat.add_le_add_left hh W.card
      _ = W.card * (1+(Wᶜ.card-1)) := by ring
      _ = W.card * Wᶜ.card := by
        congr 1
        omega
  rw [Fintype.card_coe,Fintype.card_coe] at hec
  exact hbig.trans hec

def triangle {v : Nat} (x : Graph v) :=
  ∃ i j k : Fin v, ∃ (hij : i<j) (hjk : j<k),
    x (idx ⟨(i,j),hij⟩) = true ∧ x (idx ⟨(i,k),lt_trans hij hjk⟩) = true ∧
      x (idx ⟨(j,k),hjk⟩) = true

def cuts {v : Nat} (W : Finset (Fin v)) (x : Graph v) :=
  ∀ e : Edge v, x (idx e) = true → cross W e

theorem no_triangle {v : Nat} {x : Graph v} {W : Finset (Fin v)} (h : cuts W x) :
    ¬triangle x := by
  rintro ⟨i,j,k,hij,hjk,hI,hJ,hK⟩
  have h₁ : i ∈ W ↔ j ∉ W := h _ hI
  have h₂ : i ∈ W ↔ k ∉ W := h _ hJ
  have h₃ : j ∈ W ↔ k ∉ W := h _ hK
  tauto

theorem cover {v m : Nat} (hv : 4 ≤ v) (A : Finset (Graph v)) (W : Fin m → Finset (Fin v))
    (hA : ∀ x : Graph v, x ∈ A ↔ 3 < (List.ofFn x).count true ∨
      ((List.ofFn x).count true = 3 ∧ triangle x))
    (hW : ∀ x : Graph v, x ∉ A → (List.ofFn x).count true = 3 → ∃ t, cuts (W t) x) :
    ∀ x : Graph v, x ∉ A → ∃ t, cuts (W t) x := by
  classical
  intro x hx
  have hn : (List.ofFn x).count true ≤ 3 := by
    by_contra! h
    exact hx ((hA x).mpr (Or.inl h))
  by_cases hc : (List.ofFn x).count true = 3
  · exact hW x hx hc
  let equivIdx : Edge v ↪ Fin (tri v) := ⟨idx,idx_inj⟩
  let M := (Finset.univ : Finset (Edge v)).filter (fun e => x (idx e) = true)
  have hmem (e : Edge v) : e ∈ M ↔ x (idx e) = true := by simp [M]
  have hm : (M.map equivIdx) ⊆ (Finset.univ : Finset (Fin (tri v))).filter (fun j => x j = true) := by
    intro j hj
    obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hmem e).mp he⟩
  have hM := Finset.card_le_card hm
  rw [Finset.card_map,count_support] at hM
  obtain ⟨V,hV,hV',hcut⟩ := small_cut hv M (by omega)
  let C := (Finset.univ : Finset (Edge v)).filter (cross V)
  have hC (e : Edge v) : e ∈ C ↔ cross V e := by simp [C]
  obtain ⟨T,hMT,hTC,hT⟩ := Finset.exists_subsuperset_card_eq
    (fun e he => (hC e).mpr (hcut e he)) (by omega : M.card ≤ 3) (cut_card hv V hV hV' C hC)
  let y : Graph v := fun i => decide (i ∈ T.map equivIdx)
  have y_on (e : Edge v) : y (idx e) = true ↔ e ∈ T := by
    simp only [y,decide_eq_true_eq,Finset.mem_map]
    exact ⟨fun ⟨j,hj,h⟩ => idx_inj h ▸ hj,fun h => ⟨e,h,rfl⟩⟩
  have hyc : (List.ofFn y).count true = 3 := by
    rw [← count_support]
    have he : (Finset.univ.filter fun i => y i = true) = T.map equivIdx := by ext i; simp [y]
    rw [he,Finset.card_map,hT]
  have hy : cuts V y := fun e hy => (hC e).mp (hTC ((y_on e).mp hy))
  have hny : y ∉ A := by
    rw [hA,hyc]
    exact fun h => (no_triangle hy) (h.resolve_left (by decide)).2
  obtain ⟨t,ht⟩ := hW y hny hyc
  exact ⟨t,fun e he => ht e ((y_on e).mpr (hMT ((hmem e).mpr he)))⟩

theorem solve {v m : Nat} (hv : 4 ≤ v) (A : Finset (Graph v)) (W : Fin m → Finset (Fin v))
    (hA : ∀ x : Graph v, x ∈ A ↔ 3 < (List.ofFn x).count true ∨
      ((List.ofFn x).count true = 3 ∧ triangle x))
    (hW : ∀ x : Graph v, x ∉ A → (List.ofFn x).count true = 3 → ∃ t, cuts (W t) x) :
    ∃ P : List (Finset (Graph v) × Finset (Graph v)),
      P.length ≤ m - 1 ∧ (∀ p ∈ P, p.1 ⊆ Aᶜ ∧ p.2 ⊆ Aᶜ) ∧
      ∀ y ∈ A, ∀ F : Finset (Graph v) → Prop,
        (∃ S, F S) → (∀ S, F S → S ⊆ Aᶜ) → (∀ S T, F S → S ⊆ T → T ⊆ Aᶜ → F T) → ¬ F ∅ →
        (∀ i : Fin (tri v), y i = true → F ((Finset.univ.filter fun x : Graph v => x i = true) \ A)) →
        (∀ j : Fin (tri v), j.val+1 ≤ (List.ofFn y).count true →
          F ((Finset.univ.filter fun x : Graph v => j.val+1 ≤ (List.ofFn x).count true) \ A)) →
        ∃ p ∈ P, F p.1 ∧ F p.2 ∧ ¬ F (p.1 ∩ p.2) := by
  classical
  let T := Aᶜ
  let C (j : Fin m) := T.filter fun x => ¬ cuts (W j) x
  let sub (i : Nat) := T.filter fun x => ∀ j : Fin m, j.val < i → x ∈ C j
  have hC (j : Fin m) : C j ⊆ T := Finset.filter_subset _ _
  have hsub (i : Nat) : sub i ⊆ T := Finset.filter_subset _ _
  let ix (j : Fin (m-1)) : Fin m := ⟨j.val+1,by have := j.isLt; omega⟩
  let P := (List.finRange (m-1)).map (fun j => (sub (j.val+1), C (ix j)))
  refine ⟨P,by simp [P],?_,?_⟩
  · intro p hp
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨hsub _,hC _⟩
  · intro y hy F _ _ hUp hEmp hEdges hCounts
    rcases (hA y).mp hy with hlarge | ⟨_,htri⟩
    · have hlen := List.count_le_length (a := true) (l := List.ofFn y)
      rw [List.length_ofFn] at hlen
      let j : Fin (tri v) := ⟨3,by omega⟩
      have hF := hCounts j (by dsimp [j]; omega)
      have he : ((Finset.univ.filter fun x : Graph v => j.val+1 ≤ (List.ofFn x).count true) \ A) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hx' := Finset.mem_sdiff.mp hx
        exact hx'.2 ((hA x).mpr (Or.inl (Finset.mem_filter.mp hx'.1).2))
      exact False.elim (hEmp (he ▸ hF))
    · have hF (j : Fin m) : F (C j) := by
        have hn : ¬ cuts (W j) y := fun h => (no_triangle h) htri
        unfold cuts at hn
        push Not at hn
        obtain ⟨e,he,he'⟩ := hn
        apply hUp _ _ (hEdges (idx e) he) _ (hC j)
        intro x hx
        have hx' := Finset.mem_sdiff.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hx'.2,
          fun hh => he' (hh e (Finset.mem_filter.mp hx'.1).2)⟩
      have cov := cover hv A W hA hW
      have hm : 0 < m := by
        have hx : (fun _ : Fin (tri v) => false) ∉ A := by
          rw [hA, ← count_support]
          simp
        obtain ⟨t,_⟩ := cov _ hx
        exact Nat.zero_lt_of_lt t.isLt
      have he : sub m = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hx',hall⟩ := Finset.mem_filter.mp hx
        obtain ⟨j,hj⟩ := cov x (Finset.mem_compl.mp hx')
        exact (Finset.mem_filter.mp (hall j j.isLt)).2 hj
      by_contra hno
      have no (p : Finset (Graph v) × Finset (Graph v)) (hp : p ∈ P)
          (h₁ : F p.1) (h₂ : F p.2) : F (p.1 ∩ p.2) := by
        by_contra hF
        exact hno ⟨p,hp,h₁,h₂,hF⟩
      have push (i : Nat) (hpos : 0 < i) (hmax : i ≤ m) : F (sub i) := by
        induction i with
        | zero => omega
        | succ i ih =>
          let j : Fin m := ⟨i,by omega⟩
          by_cases hi : i = 0
          · subst i
            have hS : sub 1 = C j := by
              ext x
              constructor
              · intro hx
                exact (Finset.mem_filter.mp hx).2 j (by show 0 < 1; omega)
              · intro hx
                refine Finset.mem_filter.mpr ⟨hC _ hx,fun j' h' => ?_⟩
                have hJ : j' = j := Fin.ext (by show j'.val = 0; omega)
                exact hJ.symm ▸ hx
            rw [hS]
            exact hF j
          · let k : Fin (m-1) := ⟨i-1,by omega⟩
            have hk : k.val+1 = i := by dsimp [k]; omega
            have hJ : ix k = j := Fin.ext hk
            have hp : (sub i, C j) ∈ P :=
              List.mem_map.mpr ⟨k,List.mem_finRange _,by rw [hk,hJ]⟩
            have hS : sub (i+1) = sub i ∩ C j := by
              ext x
              simp only [sub,Finset.mem_filter,Finset.mem_inter]
              constructor
              · intro h
                exact ⟨⟨h.1,fun l hl => h.2 l (by omega)⟩,h.2 j (by show i < i+1; omega)⟩
              · rintro ⟨⟨hT,hx⟩,hj⟩
                refine ⟨hT,fun l hl => ?_⟩
                by_cases hli : l.val < i
                · exact hx l hli
                · have hEq : l = j := Fin.ext (by show l.val = i; omega)
                  exact hEq.symm ▸ hj
            rw [hS]
            exact no _ hp (ih (by omega) (by omega)) (hF j)
      exact hEmp (he ▸ push m hm (le_refl _))

end PEqualNP.Outside.L_lib_3492_aux

theorem PEqualNP.Outside.L_lib_3492 :
    ∀ v : ℕ, 4 ≤ v → ∀ A : Finset (Fin (v * (v - 1) / 2) → Bool),
  (∀ x : Fin (v * (v - 1) / 2) → Bool, x ∈ A ↔
    (3 < (List.ofFn x).count true ∨
      ((List.ofFn x).count true = 3 ∧
        ∃ i j k : Fin v, i < j ∧ j < k ∧
          (∀ e : Fin (v * (v - 1) / 2), e.val = j.val * (j.val - 1) / 2 + i.val → x e = true) ∧
          (∀ e : Fin (v * (v - 1) / 2), e.val = k.val * (k.val - 1) / 2 + i.val → x e = true) ∧
          (∀ e : Fin (v * (v - 1) / 2), e.val = k.val * (k.val - 1) / 2 + j.val → x e = true)))) →
  ∀ (m : ℕ) (W : Fin m → Finset (Fin v)),
    (∀ x : Fin (v * (v - 1) / 2) → Bool, x ∉ A → (List.ofFn x).count true = 3 →
      ∃ t : Fin m, ∀ a b : Fin v, a < b → ∀ e : Fin (v * (v - 1) / 2),
        e.val = b.val * (b.val - 1) / 2 + a.val → x e = true → (a ∈ W t ↔ b ∉ W t)) →
  ∃ P : List (Finset (Fin (v * (v - 1) / 2) → Bool) × Finset (Fin (v * (v - 1) / 2) → Bool)),
    P.length ≤ m - 1 ∧ (∀ p ∈ P, p.1 ⊆ Aᶜ ∧ p.2 ⊆ Aᶜ) ∧
    ∀ y ∈ A, ∀ F : Finset (Fin (v * (v - 1) / 2) → Bool) → Prop,
      (∃ S, F S) → (∀ S, F S → S ⊆ Aᶜ) → (∀ S T, F S → S ⊆ T → T ⊆ Aᶜ → F T) → ¬ F ∅ →
      (∀ i : Fin (v * (v - 1) / 2), y i = true →
        F ((Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => x i = true) \ A)) →
      (∀ j : Fin (v * (v - 1) / 2), j.val + 1 ≤ (List.ofFn y).count true →
        F ((Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => j.val + 1 ≤ (List.ofFn x).count true) \ A)) →
      ∃ p ∈ P, F p.1 ∧ F p.2 ∧ ¬ F (p.1 ∩ p.2) := by
  open PEqualNP.Outside.L_lib_3492_aux in
  intro v hv A hA m W hW
  apply solve hv A W
  · intro x
    refine (hA x).trans ?_
    refine or_congr Iff.rfl (and_congr_right fun _ => ?_)
    constructor
    · rintro ⟨i,j,k,hij,hjk,h1,h2,h3⟩
      exact ⟨i,j,k,hij,hjk,h1 _ rfl,h2 _ rfl,h3 _ rfl⟩
    · rintro ⟨i,j,k,hij,hjk,h1,h2,h3⟩
      refine ⟨i,j,k,hij,hjk,?_,?_,?_⟩
      · intro e he
        have h : e = idx (⟨(i,j),hij⟩ : Edge v) := Fin.ext he
        exact h.symm ▸ h1
      · intro e he
        have h : e = idx (⟨(i,k),lt_trans hij hjk⟩ : Edge v) := Fin.ext he
        exact h.symm ▸ h2
      · intro e he
        have h : e = idx (⟨(j,k),hjk⟩ : Edge v) := Fin.ext he
        exact h.symm ▸ h3
  · intro x hx hc
    obtain ⟨t,ht⟩ := hW x hx hc
    exact ⟨t,fun e he => ht _ _ e.property (idx e) rfl he⟩
