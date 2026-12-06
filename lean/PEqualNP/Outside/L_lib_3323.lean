import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3323_aux

private abbrev Row (m : ℕ) := ZMod m
private abbrev Column (q : ℕ) := Fin q
private abbrev Grid (q m : ℕ) := Column q × Row m
private abbrev Coloring (q m : ℕ) := Grid q m → Column q

private def fixedBy {m : ℕ} {β : Type} (s : Row m→β) (d : Row m) :=
  ∀ x,s (x+d)=s x

private theorem fixed_one {m : ℕ} [NeZero m] {β : Type} {s : Row m→β} (h : fixedBy s 1) :
    ∀ x,s x=s 0 := by
  have H (n : ℕ) : s (n:Row m)=s 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,h,ih]
  intro x
  simpa only [ZMod.natCast_zmod_val] using H x.val

private theorem consecutive_fixed {m : ℕ} {β : Type} {s : Row m→β} (j : ℕ)
    (h₁ : fixedBy s ((j+1:ℕ):Row m)) (h₂ : fixedBy s ((j+2:ℕ):Row m)) : fixedBy s 1 := by
  intro x
  calc
    _ = s ((x+1)+((j+1:ℕ):Row m)) := (h₁ (x+1)).symm
    _ = s (x+((j+2:ℕ):Row m)) := by
      push_cast
      congr 1
      ring
    _ = _ := h₂ x

private theorem no_short_cast_zero {m d : ℕ} [NeZero m] (h₁ : 0 < d) (h₂ : d < m) :
    (d:Row m)≠0 := by
  intro h
  have he := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt h₂,ZMod.val_zero] at he
  omega

private noncomputable def crossings {m : ℕ} [NeZero m] {β : Type} [DecidableEq β]
    (s : Row m→β) (d : Row m) : Finset (Row m) :=
  Finset.univ.filter (fun x => s x≠s (x+d))

private theorem cross_mem {m : ℕ} [NeZero m] {β : Type} [DecidableEq β]
    {s : Row m→β} {d x : Row m} : x∈crossings s d ↔ s x≠s (x+d) := by simp [crossings]

private theorem cross_nonempty {m : ℕ} [NeZero m] {β : Type} [DecidableEq β] {s : Row m→β} {d : Row m}
    (h : ¬fixedBy s d) : (crossings s d).Nonempty := by
  classical
  by_contra h'
  apply h
  intro x
  by_contra h''
  exact h' ⟨x,cross_mem.mpr (fun he => h'' he.symm)⟩

private def up {m : ℕ} [NeZero m] (s : Row m→Bool) (d : Row m) :=
  Finset.univ.filter (fun x => s x=false ∧ s (x+d)=true)

private def down {m : ℕ} [NeZero m] (s : Row m→Bool) (d : Row m) :=
  Finset.univ.filter (fun x => s x=true ∧ s (x+d)=false)

private theorem cross_eq {m : ℕ} [NeZero m] (s : Row m→Bool) (d : Row m) :
    crossings s d=up s d∪down s d := by
  ext x
  rw [Finset.mem_union,cross_mem]
  cases h₁ : s x <;> cases h₂ : s (x+d) <;> simp [up,down,h₁,h₂]

private theorem up_down {m : ℕ} [NeZero m] (s : Row m→Bool) (d : Row m) :
    (up s d).card=(down s d).card := by
  classical
  have h (x : Row m) : ((s (x+d)).toNat:ℤ)-((s x).toNat:ℤ)=
      (if s x=false ∧ s (x+d)=true then (1:ℤ) else 0)-
      (if s x=true ∧ s (x+d)=false then (1:ℤ) else 0) := by
    cases s x <;> cases s (x+d) <;> decide
  have he : (∑ x : Row m,((s (x+d)).toNat:ℤ))=∑ x : Row m,((s x).toNat:ℤ) :=
    Fintype.sum_equiv (Equiv.addRight d) _ _ (fun _ => rfl)
  have h₀ : (∑ x : Row m,(((s (x+d)).toNat:ℤ)-((s x).toNat:ℤ)))=0 := by
    rw [Finset.sum_sub_distrib,he,sub_self]
  simp_rw [h,Finset.sum_sub_distrib,Finset.sum_boole] at h₀
  change ((up s d).card:ℤ)-((down s d).card:ℤ)=0 at h₀
  omega

private theorem cross_twice {m : ℕ} [NeZero m] (s : Row m→Bool) (d : Row m) :
    (crossings s d).card=2*(up s d).card := by
  have hd : Disjoint (up s d) (down s d) := Finset.disjoint_left.mpr (by
    intro x h₁ h₂
    simp [up,down] at h₁ h₂
    simp_all)
  rw [cross_eq,Finset.card_union_of_disjoint hd,←up_down]
  omega

private theorem cross_ge_two {m : ℕ} [NeZero m] {s : Row m→Bool} {d : Row m} (h : ¬fixedBy s d) :
    2 ≤ (crossings s d).card := by
  have hn := Finset.card_pos.mpr (cross_nonempty h)
  rw [cross_twice] at hn ⊢
  omega

private theorem cross_ge_four {m : ℕ} [NeZero m] {s : Row m→Bool} {e d : Row m}
    (he : e≠0) (hE : fixedBy s e) (hD : ¬fixedBy s d) : 4 ≤ (crossings s d).card := by
  have hn := cross_ge_two hD
  rw [cross_twice] at hn ⊢
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (up s d).card by omega)
  have hX : x+e∈up s d := by
    simp only [up,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
    rw [hE,show x+e+d=x+d+e by abel,hE]
    exact hx
  have hd : x≠x+e := fun h => he (add_left_cancel (h.symm.trans (add_zero x).symm))
  have ht : 1 < (up s d).card := Finset.one_lt_card.mpr ⟨x,hx,x+e,hX,hd⟩
  omega

private theorem first_moves {m : ℕ} [NeZero m] {β : Type} {s : Row m→β}
    (h : ∃ x y,s x≠s y) : ¬fixedBy s 1 := by
  intro h'
  obtain ⟨x,y,hn⟩ := h
  exact hn ((fixed_one h' x).trans (fixed_one h' y).symm)

private theorem symmetric_cut {m : ℕ} [NeZero m] (s : Row m→Bool) (r : ℕ) (hr : r < m)
    (hs : ∃ x y,s x≠s y) :
    2*r≤∑ i∈Finset.range r,(crossings s ((i+1:ℕ):Row m)).card := by
  classical
  let L := Finset.range r
  let T := L.filter (fun i => ¬fixedBy s ((i+1:ℕ):Row m))
  let E := L\T
  let score (i : ℕ) := (crossings s ((i+1:ℕ):Row m)).card
  have tm {i : ℕ} : i∈T ↔ i < r ∧ ¬fixedBy s ((i+1:ℕ):Row m) := by simp [T,L]
  have em {i : ℕ} : i∈E ↔ i < r ∧ fixedBy s ((i+1:ℕ):Row m) := by
    rw [Finset.mem_sdiff,tm,show i∈L ↔ i < r from Finset.mem_range]
    tauto
  by_cases hE : E.Nonempty
  · obtain ⟨j,hj⟩ := hE
    have h₀ : ¬fixedBy s 1 := first_moves hs
    have h2 (i : ℕ) (hi : i∈E) : i≠0 := by
      intro he
      subst i
      exact h₀ (by simpa using (em.mp hi).2)
    have hprev (i : ℕ) (hi : i∈E) : i-1∈T := by
      have hh := em.mp hi
      have hi₀ : (i-1)+1=i := by have := h2 i hi; omega
      have hi₁ : (i-1)+2=i+1 := by omega
      exact tm.mpr ⟨by omega,fun h => h₀ (consecutive_fixed (i-1) (hi₀ ▸ h) (hi₁ ▸ hh.2))⟩
    have hinj : Set.InjOn (fun i : ℕ => i-1) (E:Set ℕ) := by
      intro a ha b hb h
      have hA := h2 a ha
      have hB := h2 b hb
      change a-1=b-1 at h
      omega
    have hCard : E.card ≤ T.card := by
      have he : E.image (fun i=>i-1)⊆T := fun a ha => by
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
        exact hprev i hi
      have hh := Finset.card_le_card he
      rwa [Finset.card_image_of_injOn hinj] at hh
    have hEQ : E.card+T.card=r := by rw [Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _),Finset.card_range]
    have hLower (i : ℕ) (hi : i∈T) : 4 ≤ score i :=
      cross_ge_four (no_short_cast_zero (by omega) (by have := (em.mp hj).1; omega))
        (em.mp hj).2 (tm.mp hi).2
    calc
      2*r ≤ 4*T.card := by omega
      _ = ∑ _i∈T,(4:ℕ) := by simp [mul_comm]
      _ ≤ ∑ i∈T,score i := Finset.sum_le_sum hLower
      _ ≤ ∑ i∈L,score i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by simp)
  · have HH (i : ℕ) (hi : i∈L) : ¬fixedBy s ((i+1:ℕ):Row m) :=
      fun h => hE ⟨i,em.mpr ⟨Finset.mem_range.mp hi,h⟩⟩
    calc
      2*r = ∑ _i∈L,(2:ℕ) := by simp [L,mul_comm]
      _ ≤ ∑ i∈L,score i := Finset.sum_le_sum (fun i hi => cross_ge_two (HH i hi))

private theorem chain_without {m : ℕ} [NeZero m] {β : Type} (s : Row m→β) (x : Row m)
    (b : ℕ) (hb : b < m)
    (hs : ∀ j : ℕ, b≤j → j+1 < m → s (x+((j+1:ℕ):Row m))=s (x+(j:Row m))) :
    ∀ y,(y-x).val≥b → s y=s (x+(b:Row m)) := by
  have hh (j : ℕ) (ha : b≤j) (hJ : j < m) : s (x+(j:Row m))=s (x+(b:Row m)) := by
    induction j with
    | zero =>
      have h : b=0 := by omega
      rw [h]
    | succ j ih =>
      by_cases h : j+1=b
      · rw [h]
      · exact (hs j (by omega) hJ).trans (ih (by omega) (by omega))
  intro y hy
  have h := hh (y-x).val hy (ZMod.val_lt _)
  rw [ZMod.natCast_zmod_val,show x+(y-x)=y by ring] at h
  exact h

private def half (k : ℕ) := (k-1)/2
private abbrev extra (k : ℕ) := k%2=0

private theorem half_sum {k : ℕ} (hk : 0 < k) : k=half k+1+(half k+(if extra k then 1 else 0)) := by
  unfold half extra
  split <;> omega

private theorem half_lt {k m : ℕ} (hk : 2≤k) (hm : k ≤ m) : half k < m := by unfold half; omega

private theorem half_pos {k : ℕ} (h : 3≤k) : 0 < half k := by unfold half; omega

private noncomputable def offsets {m : ℕ} [NeZero m] (k : ℕ) : Finset (Row m) :=
  (Finset.range k).image (fun i : ℕ => (i:Row m)-(half k:Row m))

private theorem offset_inj {m k : ℕ} [NeZero m] (h : k ≤ m) :
    Set.InjOn (fun i : ℕ => (i:Row m)-(half k:Row m)) (↑(Finset.range k):Set ℕ) := by
  intro a ha b hb he
  have ha' := (Finset.mem_range.mp ha).trans_le h
  have hb' := (Finset.mem_range.mp hb).trans_le h
  have hcast : (a:Row m)=(b:Row m) := by
    change (a:Row m)-(half k:Row m)=(b:Row m)-(half k:Row m) at he
    linear_combination he
  have hh := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt ha',ZMod.val_natCast_of_lt hb'] at hh

private theorem offsets_card {m k : ℕ} [NeZero m] (h : k ≤ m) : (offsets (m:=m) k).card=k := by
  unfold offsets
  rw [Finset.card_image_of_injOn (offset_inj h),Finset.card_range]

private theorem zero_offset {m k : ℕ} [NeZero m] (h : 0 < k) : (0:Row m)∈offsets k := by
  apply Finset.mem_image.mpr
  have hk : half k < k := by unfold half; omega
  exact ⟨half k,Finset.mem_range.mpr hk,sub_self _⟩

private theorem signed_offset {m k d : ℕ} [NeZero m] (h : 0 < k) (hd : d ≤ half k) :
    (d:Row m)∈offsets k ∧ -(d:Row m)∈offsets k := by
  have hK := half_sum h
  have hT : half k+d < k := by split_ifs at hK <;> omega
  have hN : half k-d < k := by
    have h' : half k < k := by unfold half; omega
    omega
  constructor <;> apply Finset.mem_image.mpr
  · refine ⟨half k+d,Finset.mem_range.mpr hT,?_⟩
    push_cast
    ring
  · refine ⟨half k-d,Finset.mem_range.mpr hN,?_⟩
    try rw [Nat.cast_sub hd]
    ring

private theorem extra_offset {m k : ℕ} [NeZero m] (h : 0 < k) (he : extra k) :
    (((half k+1):ℕ):Row m)∈offsets k := by
  have hK := half_sum h
  rw [if_pos he] at hK
  apply Finset.mem_image.mpr
  refine ⟨2*half k+1,Finset.mem_range.mpr (by omega),?_⟩
  push_cast
  ring

private theorem offsets_all {m : ℕ} [NeZero m] : offsets (m:=m) m=Finset.univ := by
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [offsets_card le_rfl,Finset.card_univ,ZMod.card]

private theorem offset_count {m k : ℕ} [NeZero m] (hk : 0 < k) (hm : k ≤ m) (f : Row m→ℕ) :
    (∑ d∈offsets k,f d)=f 0+(∑ i∈Finset.range (half k),
      (f ((i+1:ℕ):Row m)+f (-((i+1:ℕ):Row m))))+
      (if extra k then f (((half k+1):ℕ):Row m) else 0) := by
  classical
  unfold offsets
  rw [Finset.sum_image (offset_inj hm)]
  let r := half k
  let δ := if extra k then 1 else 0
  have hh : k=r+1+(r+δ) := half_sum hk
  let g (i : ℕ) := f ((i:Row m)-(r:Row m))
  change (∑ i∈Finset.range k,g i)=_
  conv_lhs => rw [hh,Finset.sum_range_add,Finset.sum_range_succ g r,
    Finset.sum_range_add (fun i => g (r+1+i)) r δ]
  have g₀ : g r=f 0 := by simp [g]
  have g₁ (i : ℕ) : g (r+1+i)=f ((i+1:ℕ):Row m) := by
    unfold g
    push_cast
    congr 1
    ring
  have g₂ : (∑ i∈Finset.range r,g i)=∑ i∈Finset.range r,f (-((i+1:ℕ):Row m)) := by
    rw [←Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    have he : r-1-i=r-(i+1) := by omega
    rw [he]
    unfold g
    rw [Nat.cast_sub (by omega : i+1≤r)]
    congr 1
    ring
  have g₃ : (∑ i∈Finset.range δ,g (r+1+(r+i)))=
      (if extra k then f (((r+1):ℕ):Row m) else 0) := by
    by_cases he : extra k
    · rw [show δ=1 from if_pos he,Finset.sum_range_one,Nat.add_zero,g₁,if_pos he]
    · rw [show δ=0 from if_neg he,if_neg he]
      simp
  rw [g₂,g₀,g₃]
  simp only [g₁,Finset.sum_add_distrib]
  dsimp only [r]
  omega

private def orderedEdge {q : ℕ} {V : Type} (z : V → Column q) (E : Finset (V×V)) :=
  ∀ e∈E,z e.1 < z e.2

private noncomputable def clashes {q : ℕ} {V : Type} (w : V → Column q) (E : Finset (V×V)) :=
  (E.filter (fun a => w a.1=w a.2)).card

private noncomputable def gridEdges (q m k : ℕ) [NeZero m] : Finset (Grid q m×Grid q m) :=
  Finset.univ.filter (fun a => a.1.1 < a.2.1 ∧ a.2.2-a.1.2∈offsets k)

private theorem gm {q m k : ℕ} [NeZero m] {a b : Grid q m} :
    (a,b)∈gridEdges q m k ↔ a.1 < b.1 ∧ b.2-a.2∈offsets k := by simp [gridEdges]

private theorem ordered_grid (q m k : ℕ) [NeZero m] : orderedEdge Prod.fst (gridEdges q m k) :=
  fun a ha => (gm.mp ha).1

private noncomputable def innerCost {q m : ℕ} (w : Coloring q m) (s t : Row m) : ℕ :=
  (Finset.univ.filter (fun ij : Column q×Column q => ij.1 < ij.2 ∧ w (ij.1,s)=w (ij.2,t))).card

private noncomputable def acrossCost {q m : ℕ} (w : Coloring q m) (s t : Row m) : ℕ :=
  (Finset.univ.filter (fun ij : Column q×Column q => ij.1≠ij.2 ∧ w (ij.1,s)=w (ij.2,t))).card

private theorem across_sym {q m : ℕ} (w : Coloring q m) (s t : Row m) :
    acrossCost w s t=acrossCost w t s := by
  classical
  unfold acrossCost
  apply Finset.card_bij (fun (ij : Column q×Column q) _ => (ij.2,ij.1))
  · intro p hp
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hp ⊢
    exact ⟨hp.1.symm,hp.2.symm⟩
  · rintro ⟨i,j⟩ _ ⟨a,b⟩ _ he
    exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
  · rintro ⟨i,j⟩ h
    refine ⟨(j,i),?_,rfl⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at h ⊢
    exact ⟨h.1.symm,h.2.symm⟩

private theorem across_split {q m : ℕ} (w : Coloring q m) (s t : Row m) :
    acrossCost w s t=innerCost w s t+innerCost w t s := by
  classical
  let U := (Finset.univ : Finset (Column q×Column q)).filter
    (fun ij => ij.1 < ij.2 ∧ w (ij.1,s)=w (ij.2,t))
  let V := (Finset.univ : Finset (Column q×Column q)).filter
    (fun ij => ij.2 < ij.1 ∧ w (ij.1,s)=w (ij.2,t))
  have hV : V.card=innerCost w t s := by
    unfold innerCost
    apply Finset.card_bij (fun (ij : Column q×Column q) _ => (ij.2,ij.1))
    · intro p hp
      simp only [V,Finset.mem_filter,Finset.mem_univ,true_and] at hp ⊢
      exact ⟨hp.1,hp.2.symm⟩
    · rintro ⟨i,j⟩ _ ⟨a,b⟩ _ he
      exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
    · rintro ⟨i,j⟩ h
      refine ⟨(j,i),?_,rfl⟩
      simp only [V,Finset.mem_filter,Finset.mem_univ,true_and] at h ⊢
      exact ⟨h.1,h.2.symm⟩
  have hd : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro p h₁ h₂
    exact lt_asymm (Finset.mem_filter.mp h₁).2.1 (Finset.mem_filter.mp h₂).2.1
  have he : (Finset.univ.filter (fun ij : Column q×Column q =>
      ij.1≠ij.2 ∧ w (ij.1,s)=w (ij.2,t)))=U∪V := by
    ext p
    simp only [U,V,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
    rw [ne_iff_lt_or_gt]
    tauto
  rw [acrossCost,he,Finset.card_union_of_disjoint hd,hV]
  rfl

private def differenceEquiv (q m : ℕ) :
    (Grid q m×Grid q m) ≃ Row m×Row m×(Column q×Column q) where
  toFun a := (a.2.2-a.1.2,a.1.2,a.1.1,a.2.1)
  invFun p := ((p.2.2.1,p.2.1),(p.2.2.2,p.2.1+p.1))
  left_inv a := by rcases a with ⟨⟨i,s⟩,⟨j,t⟩⟩; simp
  right_inv a := by rcases a with ⟨d,s,i,j⟩; simp

private theorem cost_offsets {q m k : ℕ} [NeZero m] (w : Coloring q m) :
    clashes w (gridEdges q m k)=∑ d∈offsets k,∑ s : Row m,innerCost w s (s+d) := by
  classical
  let F (d s : Row m) (ij : Column q×Column q) := if ij.1 < ij.2 ∧ w (ij.1,s)=w (ij.2,s+d) then 1 else 0
  have h (a : Grid q m×Grid q m) :
      (if (a.1.1 < a.2.1 ∧ a.2.2-a.1.2∈offsets k) ∧ w a.1=w a.2 then (1:ℕ) else 0) =
        (if (differenceEquiv q m a).1∈offsets k then
          F (differenceEquiv q m a).1 (differenceEquiv q m a).2.1 (differenceEquiv q m a).2.2 else 0) := by
    rcases a with ⟨⟨i,s⟩,⟨j,t⟩⟩
    simp only [differenceEquiv,Equiv.coe_fn_mk,Prod.mk.eta,F,add_sub_cancel_left]
    split_ifs <;> simp_all
  have hf (d s : Row m) : (∑ ij : Column q×Column q,F d s ij)=innerCost w s (s+d) := by
    unfold F innerCost
    rw [Finset.card_filter]
  unfold clashes
  simp only [gridEdges,Finset.filter_filter,Finset.card_filter]
  let funD (p : Row m×Row m×(Column q×Column q)) := if p.1∈offsets k then F p.1 p.2.1 p.2.2 else 0
  rw [Fintype.sum_equiv (differenceEquiv q m) _ funD h,Fintype.sum_prod_type]
  unfold funD
  simp only [Fintype.sum_prod_type,hf,Finset.sum_ite_irrel,Finset.sum_const_zero]
  rw [←Finset.sum_filter]
  congr 1
  ext d
  simp

private theorem cost_formula {q m k : ℕ} [NeZero m] (hk : 0 < k) (hm : k ≤ m) (w : Coloring q m) :
    clashes w (gridEdges q m k)=(∑ s : Row m,innerCost w s s)+
      (∑ j∈Finset.range (half k),∑ s : Row m,acrossCost w s (s+((j+1:ℕ):Row m)))+
      (if extra k then ∑ s : Row m,innerCost w s (s+((half k+1:ℕ):Row m)) else 0) := by
  rw [cost_offsets,offset_count hk hm]
  simp only [add_zero]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  let d : Row m := ((j+1:ℕ):Row m)
  have h (s : Row m) : innerCost w (s+d) (s+d+(-d))=innerCost w (s+d) s := by simp
  have he : (∑ s : Row m,innerCost w s (s+(-d)))=∑ s : Row m,innerCost w (s+d) s :=
    (Fintype.sum_equiv (Equiv.addRight d) _ _ (fun _ => rfl)).symm.trans
      (Finset.sum_congr rfl (fun s _ => h s))
  rw [he,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun s _ => (across_split w s (s+d)).symm)

private def rowMap {q m : ℕ} (w : Coloring q m) (s : Row m) : Column q → Column q := fun i => w (i,s)
private def rowGood {q m : ℕ} (w : Coloring q m) (s : Row m) := Function.Injective (rowMap w s)

private noncomputable def badRows {q m : ℕ} [NeZero m] (w : Coloring q m) : Finset (Row m) := by
  classical
  exact (Finset.univ : Finset (Row m)).filter (fun s => ¬rowGood w s)

private theorem bad_mem {q m : ℕ} [NeZero m] {w : Coloring q m} {s : Row m} :
    s∈badRows w ↔ ¬rowGood w s := by simp [badRows]

private def planted {q : ℕ} {V : Type} (z w : V → Column q) :=
  ∃ g : Equiv.Perm (Column q), ∀ x,w x=g (z x)

private def singleWrong {q : ℕ} {V : Type} (z w : V → Column q) :=
  ∃ (g : Equiv.Perm (Column q)) (v : V), w v≠g (z v) ∧ ∀ u,u≠v → w u=g (z u)

private theorem good_zero {q m : ℕ} {w : Coloring q m} {s : Row m} :
    rowGood w s ↔ innerCost w s s=0 := by
  classical
  unfold innerCost
  rw [Finset.card_eq_zero]
  constructor
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have h' := (Finset.mem_filter.mp hp).2
    exact h'.1.ne (h h'.2)
  · intro h i j he
    by_contra! hn
    rcases lt_or_gt_of_ne hn with hlt|hlt
    · have he' : (i,j)∈(Finset.univ.filter (fun ij : Column q×Column q =>
          ij.1 < ij.2 ∧ w (ij.1,s)=w (ij.2,s))) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt,he⟩
      simpa [h] using he'
    · have he' : (j,i)∈(Finset.univ.filter (fun ij : Column q×Column q =>
          ij.1 < ij.2 ∧ w (ij.1,s)=w (ij.2,s))) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt,he.symm⟩
      simpa [h] using he'

private theorem row_cost_bad {q m : ℕ} [NeZero m] (w : Coloring q m) :
    (badRows w).card≤∑ s : Row m,innerCost w s s := by
  classical
  calc
    _ = ∑ _s∈badRows w,(1:ℕ) := by simp
    _ ≤ ∑ s∈badRows w,innerCost w s s := Finset.sum_le_sum (fun s hs =>
      by have h : innerCost w s s≠0 := fun h => bad_mem.mp hs (good_zero.mpr h); omega)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

private theorem across_disagree {q m : ℕ} {w : Coloring q m} {s t : Row m} (hs : rowGood w s) :
    acrossCost w s t=(Finset.univ.filter (fun i : Column q => w (i,s)≠w (i,t))).card := by
  classical
  have hSur : Function.Surjective (rowMap w s) := Finite.injective_iff_surjective.mp hs
  unfold acrossCost
  apply Finset.card_bij (fun (ij : Column q×Column q) _ => ij.2)
  · intro a ha
    obtain ⟨h1,h2⟩ := (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => h1 (hs (h2.trans h.symm))⟩
  · rintro ⟨i,j⟩ h₁ ⟨a,b⟩ h₂ he
    change j=b at he
    subst b
    exact Prod.ext (hs ((Finset.mem_filter.mp h₁).2.2.trans (Finset.mem_filter.mp h₂).2.2.symm)) rfl
  · intro j hj
    obtain ⟨i,hi⟩ := hSur (w (j,t))
    have he : w (i,s)=w (j,t) := hi
    refine ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,he⟩,rfl⟩
    intro h
    change i=j at h
    exact (Finset.mem_filter.mp hj).2 (h ▸ he)

private theorem across_pos {q m : ℕ} {w : Coloring q m} {s t : Row m} (hs : rowGood w s)
    (h : rowMap w s≠rowMap w t) : 1 ≤ acrossCost w s t := by
  classical
  rw [across_disagree hs]
  obtain ⟨i,hi⟩ : ∃ i,w (i,s)≠w (i,t) := by by_contra! h'; exact h (funext h')
  exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩

private theorem across_two {q m : ℕ} {w : Coloring q m} {s t : Row m} (hs : rowGood w s) (ht : rowGood w t)
    (h : rowMap w s≠rowMap w t) : 2 ≤ acrossCost w s t := by
  classical
  rw [across_disagree hs]
  obtain ⟨i,hi⟩ : ∃ i,w (i,s)≠w (i,t) := by by_contra! h'; exact h (funext h')
  obtain ⟨j,hj'⟩ := Finite.injective_iff_surjective.mp hs (w (i,t))
  have hj : w (j,s)=w (i,t) := hj'
  have hne : i≠j := fun h => hi (h.symm ▸ hj)
  have hn : w (j,s)≠w (j,t) := fun h => hne (ht (hj.symm.trans h))
  exact Finset.one_lt_card.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,
    j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩,hne⟩

private theorem directed_pos {q m : ℕ} {w : Coloring q m} {s t : Row m} (hs : rowGood w s) (ht : rowGood w t)
    (hne : rowMap w s≠rowMap w t) : 1 ≤ innerCost w s t := by
  classical
  let E : Equiv.Perm (Column q) := Equiv.ofBijective (rowMap w t) ⟨ht,Finite.injective_iff_surjective.mp ht⟩
  let P : Equiv.Perm (Column q) :=
    (Equiv.ofBijective (rowMap w s) ⟨hs,Finite.injective_iff_surjective.mp hs⟩).trans E.symm
  have hp (i : Column q) : w (i,s)=w (P i,t) := (E.apply_symm_apply _).symm
  obtain ⟨i,hi⟩ : ∃ i : Column q,i < P i := by
    by_contra! h
    have hle (i : Column q) : (P i).val ≤ i.val := h i
    have hsum : (∑ i : Column q,(P i).val)=∑ i : Column q,i.val :=
      Fintype.sum_equiv P _ _ (fun _ => rfl)
    obtain ⟨i,hi⟩ : ∃ i : Column q,P i≠i := by
      by_contra! h'
      apply hne
      funext i
      have hh := hp i
      change w (i,s)=w (i,t)
      simpa only [h' i] using hh
    have hLt : (P i).val < i.val := lt_of_le_of_ne (hle i) (fun e => hi (Fin.ext e))
    have hcontra := Finset.sum_lt_sum (fun i _ => hle i) ⟨i,Finset.mem_univ _,hLt⟩
    exact (ne_of_lt hcontra) hsum
  apply Finset.card_pos.mpr
  exact ⟨(i,P i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hp i⟩⟩

private noncomputable def symSum {q m : ℕ} [NeZero m] (w : Coloring q m) (r : ℕ) :=
  ∑ j∈Finset.range r,∑ s : Row m,acrossCost w s (s+((j+1:ℕ):Row m))

private noncomputable def cutSum {q m : ℕ} [NeZero m] (f : Row m→Bool) (r : ℕ) :=
  ∑ j∈Finset.range r,(crossings f ((j+1:ℕ):Row m)).card

private theorem compare_sym {q m : ℕ} [NeZero m] (w : Coloring q m) (r : ℕ) (f : Row m→Bool) (b : ℕ)
    (hf : ∀ s t,f s≠f t → b ≤ acrossCost w s t) : b*cutSum (q:=q) f r ≤ symSum w r := by
  unfold cutSum symSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  let d := ((i+1:ℕ):Row m)
  calc
    b*(crossings f d).card = ∑ s∈crossings f d,b := by simp [mul_comm]
    _ ≤ ∑ s∈crossings f d,acrossCost w s (s+d) :=
      Finset.sum_le_sum (fun s hs => hf _ _ (cross_mem.mp hs))
    _ ≤ ∑ s : Row m,acrossCost w s (s+d) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

private noncomputable def flag {q m : ℕ} [NeZero m] (w : Coloring q m) (s : Row m) : Bool :=
  decide (s∈badRows w)

private theorem flag_unequal {q m : ℕ} [NeZero m] {w : Coloring q m} {s t : Row m} (h : flag w s≠flag w t) :
    1 ≤ acrossCost w s t := by
  classical
  by_cases hs : rowGood w s <;> by_cases ht : rowGood w t
  · exact (h (by simp [flag,bad_mem,hs,ht])).elim
  · exact across_pos hs (fun he => ht (by unfold rowGood at *; rwa [←he]))
  · rw [across_sym]
    exact across_pos ht (fun he => hs (by unfold rowGood at *; rwa [←he]))
  · exact (h (by simp [flag,bad_mem,hs,ht])).elim

private theorem flag_surplus {q m : ℕ} [NeZero m] (w : Coloring q m) (r d : ℕ) (hd : d < r)
    (s : Row m) (hF : flag w s=flag w (s+((d+1:ℕ):Row m))) :
    cutSum (q:=q) (flag w) r+acrossCost w s (s+((d+1:ℕ):Row m)) ≤ symSum w r := by
  classical
  let D := Finset.range r
  let t (i : ℕ) := ((i+1:ℕ):Row m)
  let J (i : ℕ) := crossings (flag w) (t i)
  let A (i : ℕ) := ∑ x∈J i,acrossCost w x (x+t i)
  let B (i : ℕ) := ∑ x∈Finset.univ\J i,acrossCost w x (x+t i)
  have hEq (i : ℕ) : (∑ x : Row m,acrossCost w x (x+t i))=A i+B i := by
    dsimp [A,B]
    have eq : (Finset.univ\J i)=(Finset.univ : Finset (Row m)).filter (fun x => ¬x∈J i) := by ext x; simp
    rw [eq]
    have eq' : J i=(Finset.univ : Finset (Row m)).filter (fun x => x∈J i) := by ext x; simp
    conv_rhs => enter [1,1]; rw [eq']
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hAQ : cutSum (q:=q) (flag w) r≤∑ i∈D,A i := by
    apply Finset.sum_le_sum
    intro i _
    calc
      (J i).card = ∑ _x∈J i,(1:ℕ) := by simp
      _ ≤ A i := Finset.sum_le_sum (fun _ h => flag_unequal (cross_mem.mp h))
  have hB : acrossCost w s (s+t d)≤∑ i∈D,B i := by
    have hs : s∈Finset.univ\J d := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => (cross_mem.mp h) hF⟩
    have hh : acrossCost w s (s+t d) ≤ B d :=
      Finset.single_le_sum (f:=fun x => acrossCost w x (x+t d)) (fun _ _ => Nat.zero_le _) hs
    exact hh.trans (Finset.single_le_sum (f:=B) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hd))
  change _≤∑ i∈D,∑ x : Row m,acrossCost w x (x+t i)
  simp only [hEq,Finset.sum_add_distrib]
  exact Nat.add_le_add hAQ hB

private def orient {q : ℕ} {V : Type} (z : V → Column q) (a b : V) : V×V :=
  if z a < z b then (a,b) else (b,a)

private noncomputable def neighbourRows {q m k : ℕ} [NeZero m]
    (p : Grid q m) (j : Column q) : Finset (Row m) :=
  (Finset.univ : Finset (Row m)).filter (fun t => orient Prod.fst p (j,t)∈gridEdges q m k)

private theorem neighbour_card {q m k : ℕ} [NeZero m] (hm : k ≤ m) (p : Grid q m) (j : Column q)
    (h : p.1≠j) : (neighbourRows (k:=k) p j).card=k := by
  classical
  rcases lt_or_gt_of_ne h with hl|hl
  · have he : neighbourRows (k:=k) p j=(offsets (m:=m) k).image (fun d => p.2+d) := by
      ext t
      simp only [neighbourRows,Finset.mem_filter,Finset.mem_univ,true_and,orient,if_pos hl,if_true,gm,hl,
        Finset.mem_image,Prod.fst]
      constructor
      · exact fun h => ⟨t-p.2,h,by ring⟩
      · rintro ⟨d,hd,rfl⟩
        simpa only [add_comm p.2 d,add_sub_cancel_right] using hd
    rw [he,Finset.card_image_of_injective _ (fun _ _ e => add_left_cancel e),offsets_card hm]
  · have hn : ¬p.1 < j := hl.not_gt
    have he : neighbourRows (k:=k) p j=(offsets (m:=m) k).image (fun d => p.2-d) := by
      ext t
      simp only [neighbourRows,Finset.mem_filter,Finset.mem_univ,true_and,orient,if_neg hn,gm,hl,
        Finset.mem_image,Prod.fst]
      constructor
      · exact fun h => ⟨p.2-t,h,by ring⟩
      · rintro ⟨d,hd,rfl⟩
        simpa only [sub_sub_cancel] using hd
    have hi : Function.Injective (fun d : Row m => p.2-d) := by
      intro a b e
      linear_combination -e
    rw [he,Finset.card_image_of_injective _ hi,offsets_card hm]

private noncomputable def disagreed {q m : ℕ} [NeZero m] (w : Coloring q m) (g : Equiv.Perm (Column q)) :
    Finset (Grid q m) := Finset.univ.filter (fun p => w p≠g p.1)

private theorem disagreed_mem {q m : ℕ} [NeZero m] {w : Coloring q m} {g : Equiv.Perm (Column q)} {p : Grid q m} :
    p∈disagreed w g ↔ w p≠g p.1 := by simp [disagreed]

private theorem diagonal_mem {q m : ℕ} [NeZero m] {p t : Grid q m} :
    (p,t)∈gridEdges q m 1 ↔ p.1 < t.1 ∧ p.2=t.2 := by
  have he : offsets (m:=m) 1={0} := by simp [offsets,half,Finset.range_one]
  rw [gm,he,Finset.mem_singleton,sub_eq_zero]
  tauto

private theorem cross_repair {q m k : ℕ} [NeZero m] (hk : 0 < k) (hm : k ≤ m)
    (w : Coloring q m) (g : Equiv.Perm (Column q)) (B : Finset (Row m))
    (hG : ∀ s∉B, ∀ j,w (j,s)=g j) :
    (∑ s : Row m,innerCost w s s)+(k-B.card)*(disagreed w g).card ≤ clashes w (gridEdges q m k) := by
  classical
  let W := disagreed w g
  let j (p : Grid q m) := g.symm (w p)
  let Ns (p : Grid q m) := neighbourRows (k:=k) p (j p)\B
  let Z (p : Grid q m) := (Ns p).image (fun t => orient Prod.fst p (j p,t))
  let diag := (gridEdges q m 1).filter (fun (p,t) => w p=w t)
  let good := (gridEdges q m k).filter (fun (p,t) => w p=w t)
  have allB (p : Grid q m) (hp : p∈W) : p.2∈B := by
    by_contra h
    exact disagreed_mem.mp hp (hG p.2 h p.1)
  have hZ (p : Grid q m) (hp : p∈W) : k-B.card ≤ (Z p).card := by
    have hj : p.1≠j p := fun h => disagreed_mem.mp hp ((g.apply_symm_apply _).symm.trans (congrArg g h).symm)
    have hh := neighbour_card hm p (j p) hj
    have hi : Function.Injective (fun t : Row m => orient Prod.fst p (j p,t)) := by
      intro a b e
      by_cases h : p.1 < j p
      · simpa only [orient,if_pos h,Prod.mk.injEq,true_and,and_true,eq_self] using e
      · simpa only [orient,if_neg h,Prod.mk.injEq,and_true,true_and,eq_self] using e
    unfold Z
    rw [Finset.card_image_of_injective _ hi]
    have h := Finset.card_sdiff_add_card_inter (neighbourRows (k:=k) p (j p)) B
    have hC := Finset.card_le_card (Finset.inter_subset_right :
      neighbourRows (k:=k) p (j p)∩B⊆B)
    dsimp [Ns]
    omega
  have prop (p : Grid q m) (hp : p∈W) (z : Grid q m×Grid q m) (hz : z∈Z p) :
      z∈good ∧ ((z.1=p ∧ z.1.2∈B ∧ z.2.2∉B) ∨ (z.2=p ∧ z.2.2∈B ∧ z.1.2∉B)) := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ht',hB⟩ := Finset.mem_sdiff.mp ht
    have hG' := (Finset.mem_filter.mp ht').2
    have he : w (j p,t)=w p := (hG _ hB _).trans (g.apply_symm_apply _)
    by_cases h : p.1 < j p
    · exact ⟨Finset.mem_filter.mpr ⟨hG',by simpa [orient,h] using he.symm⟩,
        Or.inl (by simpa [orient,h] using ⟨allB p hp,hB⟩)⟩
    · exact ⟨Finset.mem_filter.mpr ⟨hG',by simpa [orient,h] using he⟩,
        Or.inr (by simpa [orient,h] using ⟨allB p hp,hB⟩)⟩
  have disj : (W:Set (Grid q m)).PairwiseDisjoint Z := by
    intro p hp t ht hne
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    rcases (prop p hp z hz).2 with h₁|h₁ <;> rcases (prop t ht z hz').2 with h₂|h₂
    · exact hne (h₁.1.symm.trans h₂.1)
    · exact h₁.2.2 h₂.2.1
    · exact h₁.2.2 h₂.2.1
    · exact hne (h₁.1.symm.trans h₂.1)
  have hs : W.biUnion Z⊆good := by
    intro a ha
    obtain ⟨p,hp,ha⟩ := Finset.mem_biUnion.mp ha
    exact (prop p hp a ha).1
  have hd : diag⊆good := by
    intro a ha
    obtain ⟨hm',hc⟩ := Finset.mem_filter.mp ha
    obtain ⟨hl,he⟩ := diagonal_mem.mp hm'
    exact Finset.mem_filter.mpr ⟨gm.mpr ⟨hl,by rw [he,sub_self]; exact zero_offset hk⟩,hc⟩
  have dj : Disjoint diag (W.biUnion Z) := by
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    obtain ⟨p,hp,ha'⟩ := Finset.mem_biUnion.mp ha'
    have he := (diagonal_mem.mp (Finset.mem_filter.mp ha).1).2
    rcases (prop p hp a ha').2 with h|h
    · exact h.2.2 (he ▸ h.2.1)
    · exact h.2.2 (he.symm ▸ h.2.1)
  have hDc : diag.card=∑ s : Row m,innerCost w s s := by
    change clashes w (gridEdges q m 1)=_
    rw [cost_formula (by omega : 0 < 1) (show 1 ≤ m from by omega)]
    simp [half,extra]
  have hC := Finset.card_le_card (Finset.union_subset hd hs)
  rw [Finset.card_union_of_disjoint dj,Finset.card_biUnion disj,hDc] at hC
  apply le_trans _ hC
  apply Nat.add_le_add_left
  calc
    _ = ∑ _p∈W,(k-B.card) := by simp [W,mul_comm]
    _ ≤ _ := Finset.sum_le_sum hZ

private theorem no_two_period {m d : ℕ} [NeZero m] {x y : Row m} (hxy : x≠y)
    {f : Row m→Bool} (hf : ∀ z,f z=true ↔ z=x ∨ z=y)
    (hd : 0 < d) (hm : 2*d < m) : ¬fixedBy f (d:Row m) := by
  intro h
  let v := (d:Row m)
  have hn : v≠0 := no_short_cast_zero hd (by omega)
  have hx : x+v=y := by
    rcases (hf _).mp ((h x).trans ((hf x).mpr (Or.inl rfl))) with hx|hx
    · exact (hn (add_left_cancel (hx.trans (add_zero x).symm))).elim
    · exact hx
  have hy : y+v=x := by
    rcases (hf _).mp ((h y).trans ((hf y).mpr (Or.inr rfl))) with hy|hy
    · exact hy
    · exact (hn (add_left_cancel (hy.trans (add_zero y).symm))).elim
  have hv : v+v=0 := by
    apply add_left_cancel (a:=x)
    rw [←add_assoc,hx,hy,add_zero]
  exact no_short_cast_zero (m:=m) (d:=2*d) (by omega) hm (by push_cast; simpa [v,two_mul] using hv)

private theorem two_cross_four {m : ℕ} [NeZero m] {x y d : Row m} (hxy : x≠y) (hd : d≠0)
    {f : Row m→Bool} (hf : ∀ z,f z=true ↔ z=x ∨ z=y)
    (hx : x+d≠y) (hy : y+d≠x) : 4 ≤ (crossings f d).card := by
  have ho (z : Row m) (h : z+d≠x) (h' : z+d≠y) : f (z+d)=false := by
    cases hh : f (z+d)
    · rfl
    · exact ((hf _).mp hh |>.elim h h').elim
  have xx : x+d≠x := fun he => hd (add_left_cancel (he.trans (add_zero x).symm))
  have yy : y+d≠y := fun he => hd (add_left_cancel (he.trans (add_zero y).symm))
  have hx' : x∈down f d := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(hf _).mpr (Or.inl rfl),ho _ xx hx⟩
  have hy' : y∈down f d := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(hf _).mpr (Or.inr rfl),ho _ hy yy⟩
  have H : 1 < (down f d).card := Finset.one_lt_card.mpr ⟨x,hx',y,hy',hxy⟩
  rw [cross_twice,up_down]
  omega

private theorem close_pair {m : ℕ} [NeZero m] {x y : Row m} (hxy : x≠y)
    {f : Row m→Bool} (hf : ∀ z,f z=true ↔ z=x ∨ z=y) (r : ℕ) (hm : 2*r < m)
    (h : cutSum (q:=0) f r≤2*r) (hr : 0 < r) :
    r=1 ∧ (x+1=y ∨ y+1=x) := by
  have lo (i : ℕ) (hi : i∈Finset.range r) : 2 ≤ (crossings f ((i+1:ℕ):Row m)).card :=
    cross_ge_two (no_two_period hxy hf (by omega) (by have := Finset.mem_range.mp hi; omega))
  have sharp (i : ℕ) (hi : i∈Finset.range r) : (crossings f ((i+1:ℕ):Row m)).card≤2 := by
    let L := Finset.range r
    let G (i : ℕ) := (crossings f ((i+1:ℕ):Row m)).card
    have eq := Finset.sum_erase_add (s:=L) G hi
    have bound : 2*(r-1)≤∑ j∈L.erase i,G j := by
      calc
        _ = ∑ _j∈L.erase i,(2:ℕ) := by
          rw [Finset.sum_const,Finset.card_erase_of_mem hi]
          simp [L,mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun j hj => lo _ (Finset.mem_erase.mp hj).2)
    change (∑ j∈L,G j)≤2*r at h
    change G i≤2
    omega
  have incident (i : ℕ) (hi : i∈Finset.range r) :
      x+((i+1:ℕ):Row m)=y ∨ y+((i+1:ℕ):Row m)=x := by
    by_contra! hn
    have hpos := two_cross_four hxy (no_short_cast_zero (m:=m) (d:=i+1) (by omega)
      (by have := Finset.mem_range.mp hi; omega)) hf hn.1 hn.2
    have hcut := sharp i hi
    omega
  have h0 : x+1=y ∨ y+1=x := by simpa using incident 0 (Finset.mem_range.mpr hr)
  refine ⟨?_,h0⟩
  by_contra hn
  have hr' : 1 < r := by omega
  have h1 : x+(2:Row m)=y ∨ y+(2:Row m)=x := by simpa using incident 1 (Finset.mem_range.mpr hr')
  have ha : (1:Row m)≠(2:Row m) := by
    intro he
    have h' := congrArg ZMod.val he
    rw [show (1:Row m)=(1:ℕ) by norm_num,show (2:Row m)=(2:ℕ) by norm_num,
      ZMod.val_natCast_of_lt (by omega : 1 < m),ZMod.val_natCast_of_lt (by omega : 2 < m)] at h'
    omega
  have hb : (1:Row m)+2≠0 := by
    have hh : (1:Row m)+2=(3:ℕ) := by norm_num
    rw [hh]
    exact no_short_cast_zero (by omega) (by omega)
  rcases h0 with h0|h0 <;> rcases h1 with h1|h1
  · exact ha (add_left_cancel (h0.trans h1.symm))
  · exact hb (by apply add_left_cancel (a:=x); rw [←add_assoc,h0,h1,add_zero])
  · exact hb (by apply add_left_cancel (a:=y); rw [←add_assoc,h0,h1,add_zero])
  · exact ha (add_left_cancel (h0.trans h1.symm))

private theorem even_stays {m : ℕ} [NeZero m] {β : Type} (F : Row m→β)
    (h₂ : fixedBy F 2) (h : ¬fixedBy F 1) :
    ∀ x,F x≠F (x+1) := by
  let G (x : Row m) : Prop := F x=F (x+1)
  have hg : fixedBy G 1 := by
    intro x
    change (F (x+1)=F (x+1+1))=(F x=F (x+1))
    rw [show x+1+1=x+2 by ring,h₂]
    exact propext eq_comm
  intro x hx
  apply h
  intro y
  have e : G y=G x := (fixed_one hg y).trans (fixed_one hg x).symm
  exact ((e.symm ▸ hx) : G y).symm

private theorem val_zero_iff {m : ℕ} [NeZero m] (a : Row m) : a.val=0 ↔ a=0 := by
  constructor
  · intro h
    rw [←ZMod.natCast_zmod_val a,h,Nat.cast_zero]
  · rintro rfl
    exact ZMod.val_zero

private theorem bad_regular {q m b : ℕ} [NeZero m] (w : Coloring q m) (x : Row m)
    (hb : b < m) (hB : ∀ s,s∈badRows w ↔ (s-x).val < b)
    (hAdj : ∀ s,s∉badRows w → s+1∉badRows w → rowMap w s=rowMap w (s+1)) :
    ∃ g : Equiv.Perm (Column q), ∀ s∉badRows w,∀ j,w (j,s)=g j := by
  have hR (j : ℕ) (hj : b≤j) (hh : j < m) : x+(j:Row m)∉badRows w := by
    rw [hB,show x+(j:Row m)-x=(j:Row m) by ring,ZMod.val_natCast_of_lt hh]
    exact not_lt_of_ge hj
  let anchor := x+(b:Row m)
  have hg : rowGood w anchor := Classical.byContradiction (fun h => hR b le_rfl hb (bad_mem.mpr h))
  let g := Equiv.ofBijective (rowMap w anchor) ⟨hg,Finite.injective_iff_surjective.mp hg⟩
  refine ⟨g,fun s hs j => ?_⟩
  have hchain : ∀ t : ℕ,b≤t → t+1 < m → rowMap w (x+((t+1:ℕ):Row m))=rowMap w (x+(t:Row m)) := by
    intro t ht ht'
    have eq : x+((t+1:ℕ):Row m)=x+(t:Row m)+1 := by push_cast; ring
    rw [eq]
    exact (hAdj _ (hR _ ht (by omega)) (eq ▸ hR _ (by omega) ht')).symm
  exact congrFun (chain_without (rowMap w) x b hb hchain s
    (Nat.le_of_not_gt (fun h => hs ((hB s).mpr h)))) j

private theorem one_set_data {m : ℕ} [NeZero m] (x s : Row m) :
    s∈({x}:Finset (Row m)) ↔ (s-x).val < 1 := by
  simp only [Finset.mem_singleton,Nat.lt_one_iff,val_zero_iff,sub_eq_zero]

private theorem adjacent_set_data {m : ℕ} [NeZero m] (hm : 2 ≤ m) (x s : Row m) :
    s∈({x,x+1}:Finset (Row m)) ↔ (s-x).val < 2 := by
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (rfl|rfl)
    · rw [sub_self,ZMod.val_zero]
      omega
    · rw [show x+1-x=1 by ring,show (1:Row m)=(1:ℕ) by norm_num,ZMod.val_natCast_of_lt (by omega)]
      omega
  · intro h
    have hh : (s-x).val=0 ∨ (s-x).val=1 := by omega
    rcases hh with hh|hh
    · exact Or.inl (sub_eq_zero.mp ((val_zero_iff _).mp hh))
    · right
      have h0 : s-x=1 := by rw [←ZMod.natCast_zmod_val (s-x),hh,Nat.cast_one]
      exact (sub_eq_iff_eq_add.mp h0).trans (add_comm _ _)

private theorem row_one_missing {q m : ℕ} {w : Coloring q m} {s : Row m} (hq : 2≤q)
    (h : innerCost w s s=1) {a b : Column q} (hab : a≠b)
    (ha : ∀ i,w (i,s)≠a) (hb : ∀ i,w (i,s)≠b) : False := by
  classical
  let S := (Finset.univ : Finset (Column q×Column q)).filter (fun ij =>
    ij.1 < ij.2 ∧ w (ij.1,s)=w (ij.2,s))
  have hS : S.card=1 := h
  obtain ⟨⟨i,j⟩,hij⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let D := Finset.univ.erase i
  have hD : D.card=q-1 := by simp [D]
  have hInj : Set.InjOn (rowMap w s) (D:Set (Column q)) := by
    intro x hx y hy he
    by_contra hn
    have hX : x≠i := (Finset.mem_erase.mp hx).1
    have hY : y≠i := (Finset.mem_erase.mp hy).1
    rcases lt_or_gt_of_ne hn with hlo|hlo
    · have hh : (x,y)∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlo,he⟩
      exact hX (congrArg Prod.fst (Finset.card_le_one_iff.mp hS.le hh hij))
    · have hh : (y,x)∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlo,he.symm⟩
      exact hY (congrArg Prod.fst (Finset.card_le_one_iff.mp hS.le hh hij))
  have hsub : D.image (rowMap w s) ⊆ (Finset.univ.erase a).erase b := by
    intro v hv
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_erase.mpr ⟨hb p,Finset.mem_erase.mpr ⟨ha p,Finset.mem_univ _⟩⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hInj,hD,Finset.card_erase_of_mem (by simp [hab.symm]),
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at hc
  omega

private theorem duplicate {q m : ℕ} {w : Coloring q m} {s : Row m} (h : 0 < innerCost w s s) :
    ∃ i j : Column q,i≠j ∧ w (i,s)=w (j,s) := by
  unfold innerCost at h
  obtain ⟨⟨i,j⟩,hs⟩ := Finset.card_pos.mp h
  have h' := (Finset.mem_filter.mp hs).2
  exact ⟨i,j,h'.1.ne,h'.2⟩

private theorem duplicate_absent {q m : ℕ} {w : Coloring q m} {s t : Row m} (h : acrossCost w s t=0)
    {i j : Column q} (hij : i≠j) (he : w (i,s)=w (j,s)) :
    ∀ a,w (a,t)≠w (i,s) := by
  unfold acrossCost at h
  intro a ha
  by_cases hi : i=a
  · have hh : (j,a)∈Finset.univ.filter (fun uv : Column q×Column q =>
        uv.1≠uv.2 ∧ w (uv.1,s)=w (uv.2,t)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => hij (hi.trans h.symm),he.symm.trans ha.symm⟩
    have he : 0 < (Finset.univ.filter (fun uv : Column q×Column q =>
        uv.1≠uv.2 ∧ w (uv.1,s)=w (uv.2,t))).card := Finset.card_pos.mpr ⟨_,hh⟩
    omega
  · have hh : (i,a)∈Finset.univ.filter (fun uv : Column q×Column q =>
        uv.1≠uv.2 ∧ w (uv.1,s)=w (uv.2,t)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,ha.symm⟩
    have he : 0 < (Finset.univ.filter (fun uv : Column q×Column q =>
        uv.1≠uv.2 ∧ w (uv.1,s)=w (uv.2,t))).card := Finset.card_pos.mpr ⟨_,hh⟩
    omega

private theorem all_bad_impossible {q m : ℕ} [NeZero m] (hq : 2≤q) (hm : 3 ≤ m)
    (w : Coloring q m) (hBad : badRows w=Finset.univ) (hCost : clashes w (gridEdges q m m) ≤ m) : False := by
  classical
  have hPos (s : Row m) : 1 ≤ innerCost w s s := by
    have h := bad_mem.mp (hBad.symm ▸ Finset.mem_univ s)
    exact Nat.pos_of_ne_zero (fun h' => h (good_zero.mpr h'))
  have hSum := row_cost_bad w
  rw [hBad,Finset.card_univ,ZMod.card] at hSum
  let F (d : Row m) := ∑ s : Row m,innerCost w s (s+d)
  have hF : (∑ d : Row m,F d) ≤ m := by
    rw [cost_offsets,offsets_all] at hCost
    exact hCost
  have h₀ : m ≤ F 0 := by simpa [F] using hSum
  have hz (d : Row m) (hd : d≠0) : F d=0 := by
    have h₁ := Finset.sum_erase_add (s:=(Finset.univ : Finset (Row m))) F (Finset.mem_univ 0)
    have h₂ : F d ≤ ∑ j∈Finset.univ.erase 0,F j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hd,Finset.mem_univ _⟩)
    omega
  have ac (s t : Row m) (hn : s≠t) : acrossCost w s t=0 := by
    have H (s t : Row m) (hn : s≠t) : innerCost w s t=0 := by
      have ht := hz (t-s) (fun h => hn (sub_eq_zero.mp h).symm)
      have he : innerCost w s (s+(t-s)) ≤ F (t-s) :=
        Finset.single_le_sum (f:=fun a => innerCost w a (a+(t-s))) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
      rw [show s+(t-s)=t by ring] at he
      omega
    simp [across_split,H s t hn,H t s hn.symm]
  have hrow (s : Row m) : innerCost w s s=1 := by
    have hA : F 0 ≤ ∑ d : Row m,F d :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
    by_contra h
    have hL : 1 < innerCost w s s := by have := hPos s; omega
    have hh : (∑ _d : Row m,(1:ℕ)) < ∑ d : Row m,innerCost w d d :=
      Finset.sum_lt_sum (fun t _ => hPos t) ⟨s,Finset.mem_univ _,hL⟩
    have hF0 : F 0=∑ d : Row m,innerCost w d d := by simp [F]
    have hM : (∑ _d : Row m,(1:ℕ))=m := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,ZMod.card,mul_one] <;> rfl
    rw [←hF0,hM] at hh
    omega
  have n01 : (0:Row m)≠1 := by
    intro h
    exact no_short_cast_zero (m:=m) (d:=1) (by omega) (by omega) (by simpa using h.symm)
  have n02 : (0:Row m)≠2 := by
    intro h
    exact no_short_cast_zero (m:=m) (d:=2) (by omega) (by omega) (by simpa using h.symm)
  have n12 : (1:Row m)≠2 := by
    intro h
    have h' := congrArg ZMod.val h
    rw [show (1:Row m)=(1:ℕ) by norm_num,show (2:Row m)=(2:ℕ) by norm_num,
      ZMod.val_natCast_of_lt (by omega : 1 < m),ZMod.val_natCast_of_lt (by omega : 2 < m)] at h'
    omega
  obtain ⟨a,b,h₁,h₂⟩ := duplicate (hPos 0)
  obtain ⟨c,d,h₃,h₄⟩ := duplicate (hPos 1)
  have e : w (a,0)≠w (c,1) := fun he => duplicate_absent (ac 0 1 n01) h₁ h₂ c he.symm
  exact row_one_missing hq (hrow 2) e
    (duplicate_absent (ac 0 2 n02) h₁ h₂) (duplicate_absent (ac 1 2 n12) h₃ h₄)

private theorem grid_near {q m k : ℕ} [NeZero m] (hq : 2≤q) (hk : 2≤k) (hm : k ≤ m)
    (w : Coloring q m) (hC : clashes w (gridEdges q m k) ≤ k)
    (hc : clashes w (gridEdges q m k) < k ∨ 3≤k) :
    planted Prod.fst w ∨ (singleWrong Prod.fst w ∧ k≤clashes w (gridEdges q m k)) := by
  classical
  let B := badRows w
  let r := half k
  let U := ∑ s : Row m,innerCost w s s
  let V := symSum w r
  let E := ∑ s : Row m,innerCost w s (s+((r+1:ℕ):Row m))
  let C := clashes w (gridEdges q m k)
  have hF : C=U+V+(if extra k then E else 0) := cost_formula (by omega) hm w
  have hK : k=r+1+(r+(if extra k then 1 else 0)) := half_sum (by omega)
  have h1 : B.card ≤ U := row_cost_bad w
  have hU : U≤C := by omega
  have hUV : U+V≤C := by omega
  have hClose : C≤k := hC
  have hLimit : C < k ∨ 3 ≤ k := hc
  have hRM : r < m := half_lt hk hm
  by_cases hb : B=∅
  · have all (s : Row m) : rowGood w s := Classical.byContradiction (fun h => by
        have hh : s∈B := bad_mem.mpr h
        simpa [hb] using hh)
    by_cases const : ∀ s,rowMap w s=rowMap w 0
    · exact Or.inl ⟨Equiv.ofBijective (rowMap w 0) ⟨all _,Finite.injective_iff_surjective.mp (all _)⟩,
        fun ⟨j,s⟩ => congrFun (const s) j⟩
    · push_neg at const
      obtain ⟨s,hs⟩ := const
      let f (t : Row m) : Bool := decide (rowMap w t=rowMap w 0)
      have Hf : ∃ x y,f x≠f y := ⟨s,0,by simp [f,hs]⟩
      have Hne (s t : Row m) (h : f s≠f t) : rowMap w s≠rowMap w t :=
        fun h' => h (by simp [f,h'])
      by_cases ht : k=2
      · have hr : r=0 := by simp [r,ht,half]
        have he : extra k := by simp [ht,extra]
        have hl : 2≤(crossings f 1).card := cross_ge_two (first_moves Hf)
        have hh : (crossings f 1).card ≤ E := by
          dsimp [E]
          rw [hr]
          simp only [Nat.zero_add,Nat.cast_one]
          calc
            _ = ∑ _t∈crossings f 1,(1:ℕ) := by simp
            _ ≤ ∑ t∈crossings f 1,innerCost w t (t+1) :=
              Finset.sum_le_sum (fun t ht => directed_pos (all _) (all _) (Hne _ _ (cross_mem.mp ht)))
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
        rw [if_pos he] at hF
        omega
      · have hh := compare_sym w r f 2 (fun s t h => across_two (all _) (all _) (Hne _ _ h))
        have hcut : 2*r ≤ cutSum (q:=q) f r := symmetric_cut f r hRM Hf
        have hV : 4*r≤V := by omega
        have ht4 : k=4 := by
          have hR := show r=(k-1)/2 from rfl
          omega
        have hr1 : r=1 := by simp [r,half,ht4]
        have he : extra k := by simp [ht4,extra]
        rw [if_pos he] at hF
        have hf : ¬fixedBy (rowMap w) 1 := first_moves ⟨s,0,hs⟩
        by_cases hf2 : fixedBy (rowMap w) 2
        · have hA := even_stays (rowMap w) hf2 hf
          have heq : V=∑ t : Row m,acrossCost w t (t+1) := by simp [V,symSum,hr1,Finset.range_one]
          have hM : 2*m≤V := by
            rw [heq]
            calc
              _ = ∑ _t : Row m,(2:ℕ) := by simp [ZMod.card,mul_comm]
              _ ≤ _ := Finset.sum_le_sum (fun t _ => across_two (all _) (all _) (hA t))
          omega
        · unfold fixedBy at hf2
          push_neg at hf2
          obtain ⟨t,ht⟩ := hf2
          have hE : 1 ≤ E := by
            dsimp [E]
            rw [hr1]
            norm_num
            exact (directed_pos (all _) (all _) ht.symm).trans
              (Finset.single_le_sum (f:=fun s => innerCost w s (s+2)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t))
          omega
  · by_cases hall : B=Finset.univ
    · have he : B.card=m := by simp [hall,ZMod.card]
      have hEq : m=k := by omega
      have hm' : 3 ≤ m := by omega
      have hb' : clashes w (gridEdges q m m) ≤ m := calc
        _ = C := congrArg (fun t => clashes w (gridEdges q m t)) hEq
        _ ≤ m := by omega
      exact (all_bad_impossible hq hm' w hall hb').elim
    · have haveBad : B.Nonempty := Classical.byContradiction (fun h => hb (Finset.not_nonempty_iff_eq_empty.mp h))
      obtain ⟨a,ha⟩ := haveBad
      have notSub : ¬ (Finset.univ : Finset (Row m))⊆B :=
        fun h => hall (Finset.Subset.antisymm (Finset.subset_univ _) h)
      obtain ⟨b,hb',hb⟩ := Finset.not_subset.mp notSub
      let T := cutSum (q:=q) (flag w) r
      have hFlag : ∃ x y,flag w x≠flag w y := ⟨a,b,by
        change (decide (a∈B):Bool)≠decide (b∈B)
        simp [ha,hb]⟩
      have hT : 2*r≤T := symmetric_cut (flag w) r hRM hFlag
      have hVT : T≤V := by
        simpa [T,V] using compare_sym w r (flag w) 1 (fun _ _ h => flag_unequal h)
      have ho : 0 < B.card := Finset.card_pos.mpr ⟨a,ha⟩
      have h2 : B.card≤2 := by split_ifs at hK <;> omega
      have hAdj (s : Row m) (hs : s∉B) (ht : s+1∉B) : rowMap w s=rowMap w (s+1) := by
        have hG₁ : rowGood w s := Classical.byContradiction (fun h => hs (bad_mem.mpr h))
        have hG₂ : rowGood w (s+1) := Classical.byContradiction (fun h => ht (bad_mem.mpr h))
        by_contra hn
        by_cases h0 : r=0
        · have hk2 : k=2 := by have hh : r=(k-1)/2 := rfl; omega
          have he : extra k := by simp [hk2,extra]
          have hE : 1 ≤ E := by
            dsimp [E]
            rw [h0]
            simp only [Nat.zero_add,Nat.cast_one]
            exact (directed_pos hG₁ hG₂ hn).trans
              (Finset.single_le_sum (f:=fun s => innerCost w s (s+1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s))
          rw [if_pos he] at hF
          omega
        · have hf : flag w s=flag w (s+((0+1:ℕ):Row m)) := by simpa [flag,B] using
            (show (decide (s∈B) : Bool)=decide (s+1∈B) from by simp [hs,ht])
          have hs' := flag_surplus w r 0 (by omega) s hf
          have hh := across_two hG₁ hG₂ hn
          simp only [Nat.zero_add,Nat.cast_one] at hs'
          change T+acrossCost w s (s+1) ≤ V at hs'
          split_ifs at hK <;> omega
      by_cases hOne : B.card=1
      · obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hOne
        obtain ⟨g,hg⟩ := bad_regular w x (by omega : 1 < m) (by
          intro s
          change s∈B ↔ _
          rw [hx]
          exact one_set_data x s) hAdj
        let W := disagreed w g
        by_cases hN : W.Nonempty
        · obtain ⟨p,hp⟩ := hN
          have he : U+(k-1)*W.card ≤ C := by
            have h := cross_repair (by omega : 0 < k) hm w g B hg
            rwa [hOne] at h
          have hp' : 1 ≤ W.card := Finset.card_pos.mpr ⟨p,hp⟩
          have hMul := Nat.mul_le_mul_left (k-1) hp'
          have hk₁ : k≤C := by omega
          have hW : W.card≤1 := by
            by_contra hn
            have hMul := Nat.mul_le_mul_left (k-1) (show 2 ≤ W.card by omega)
            omega
          refine Or.inr ⟨⟨g,p,disagreed_mem.mp hp,fun t ht => ?_⟩,hk₁⟩
          by_contra h
          exact ht (Finset.card_le_one_iff.mp hW (disagreed_mem.mpr h) hp)
        · exact Or.inl ⟨g,fun p => Classical.byContradiction (fun hp => hN ⟨p,disagreed_mem.mpr hp⟩)⟩
      · have hPair : B.card=2 := by omega
        have he : extra k := by by_contra hn; rw [if_neg hn] at hK; omega
        rw [if_pos he] at hK
        have hr : 0 < r := by omega
        have hT' : T≤2*r := by omega
        obtain ⟨x,y,hxy,hPairEq⟩ := Finset.card_eq_two.mp hPair
        have hF' (z : Row m) : flag w z=true ↔ z=x ∨ z=y := by
          change decide (z∈B)=true ↔ _
          rw [decide_eq_true_eq,hPairEq]
          simp
        have hClose' : cutSum (q:=0) (flag w) r≤2*r := hT'
        obtain ⟨hr1,hAdj'⟩ := close_pair hxy hF' r (by omega) hClose' hr
        have hBase : ∃ x : Row m,B={x,x+1} := by
          rcases hAdj' with h|h
          · exact ⟨x,hPairEq.trans (by rw [h])⟩
          · exact ⟨y,hPairEq.trans (by rw [h,Finset.pair_comm])⟩
        obtain ⟨p,hp⟩ := hBase
        obtain ⟨g,hg⟩ := bad_regular w p (by omega : 2 < m) (by
          intro s
          change s∈B ↔ _
          rw [hp]
          exact adjacent_set_data (by omega) p s) hAdj
        have hW (s : Row m) (hs : s∈B) : ∃ j,w (j,s)≠g j := by
          by_contra! h
          apply bad_mem.mp hs
          intro x y he
          apply g.injective
          exact (h x).symm.trans (he.trans (h y))
        obtain ⟨a,ha⟩ := hW x (hPairEq.symm ▸ Finset.mem_insert_self _ _)
        obtain ⟨b,hb⟩ := hW y (hPairEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hW2 : 2≤(disagreed w g).card := Finset.one_lt_card.mpr
          ⟨(a,x),disagreed_mem.mpr ha,(b,y),disagreed_mem.mpr hb,fun h => hxy (congrArg Prod.snd h)⟩
        have hCost := cross_repair (by omega : 0 < k) hm w g B hg
        rw [hPair] at hCost
        have hh := Nat.mul_le_mul_left (k-2) hW2
        omega

private theorem equal_stable {q m k : ℕ} [NeZero m] (hq : 2≤q) (hk : 2≤k) (hm : k ≤ m) :
    (∀ w : Coloring q m, ¬planted Prod.fst w → k≤clashes w (gridEdges q m k)) ∧
      (3≤k → ∀ w : Coloring q m, clashes w (gridEdges q m k)=k → singleWrong Prod.fst w) := by
  constructor
  · intro w hw
    by_contra! h
    rcases grid_near hq hk hm w h.le (Or.inl h) with he|he
    · exact hw he
    · omega
  · intro h w hw
    rcases grid_near hq hk hm w hw.le (Or.inr h) with he|he
    · obtain ⟨g,hg⟩ := he
      have h0 : clashes w (gridEdges q m k)=0 := by
        unfold clashes
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e h
        obtain ⟨hh,hh'⟩ := Finset.mem_filter.mp h
        exact (ordered_grid _ _ _ e hh).ne (g.injective ((hg e.1).symm.trans (hh'.trans (hg e.2))))
      omega
    · exact he.1

private def adjE {A : Type} (E : Finset (A×A)) (x y : A) := (x,y)∈E ∨ (y,x)∈E
private def clean {A : Type} (E : Finset (A×A)) :=
  ∀ p∈E,p.1≠p.2 ∧ (p.2,p.1)∉E

private theorem clean_of_order {q : ℕ} {A : Type} {z : A → Column q} {E : Finset (A×A)}
    (ho : orderedEdge z E) : clean E := by
  intro p hp
  exact ⟨fun h => (ho p hp).ne (congrArg z h),fun h => lt_asymm (ho p hp) (ho _ h)⟩

private noncomputable def fibre {q : ℕ} {A : Type} [Fintype A] (z : A → Column q) (i : Column q) :=
  (Finset.univ : Finset A).filter (fun a => z a=i)

private theorem fm {q : ℕ} {A : Type} [Fintype A] {z : A → Column q} {i : Column q} {a : A} :
    a∈fibre z i ↔ z a=i := by simp [fibre]

private noncomputable def between {q : ℕ} {A : Type} (E : Finset (A×A)) (z : A → Column q)
    (i j : Column q) := E.filter (fun p => (z p.1=i ∧ z p.2=j) ∨ (z p.1=j ∧ z p.2=i))

private theorem bm {q : ℕ} {A : Type} {E : Finset (A×A)} {z : A → Column q} {i j : Column q} {p : A×A} :
    p∈between E z i j ↔ p∈E ∧ ((z p.1=i ∧ z p.2=j) ∨ (z p.1=j ∧ z p.2=i)) := by simp [between]

private theorem between_sym {q : ℕ} {A : Type} (E : Finset (A×A)) (z : A → Column q) (i j : Column q) :
    between E z i j=between E z j i := by ext p; simp only [bm]; tauto

private noncomputable def neighbours {q : ℕ} {A : Type} [Fintype A] (E : Finset (A×A))
    (z : A → Column q) (a : A) (j : Column q) := by
  classical
  exact (Finset.univ : Finset A).filter (fun b => z b=j ∧ adjE E a b)

private theorem nm {q : ℕ} {A : Type} [Fintype A] {E : Finset (A×A)} {z : A → Column q}
    {a b : A} {j : Column q} : b∈neighbours E z a j ↔ z b=j ∧ adjE E a b := by simp [neighbours]

private noncomputable def permuteEdge {A : Type} (E : Finset (A×A)) (a b : A) : A×A := by
  classical
  exact if (a,b)∈E then (a,b) else (b,a)

private theorem pair_sums {q : ℕ} {A : Type} [Fintype A] (E : Finset (A×A)) (z : A → Column q)
    (hclean : clean E) {i j : Column q} (hne : i≠j) :
    (between E z i j).card=∑ a∈fibre z i,(neighbours E z a j).card := by
  classical
  let S := (Finset.univ : Finset (A×A)).filter (fun p => z p.1=i ∧ z p.2=j ∧ adjE E p.1 p.2)
  have sm (p : A×A) : p∈S ↔ z p.1=i ∧ z p.2=j ∧ adjE E p.1 p.2 := by simp [S]
  have hS : S.card=(between E z i j).card := by
    apply Finset.card_bij (fun p _ => permuteEdge E p.1 p.2)
    · intro p hp
      obtain ⟨hz,hz',h⟩ := (sm p).mp hp
      by_cases h' : p∈E
      · simpa [permuteEdge,h',bm] using And.intro h' (Or.inl ⟨hz,hz'⟩ : _ ∨ _)
      · have hh := h.resolve_left h'
        simpa [permuteEdge,h',bm] using And.intro hh (Or.inr ⟨hz',hz⟩ : _ ∨ _)
    · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
      obtain ⟨ha,hb,_⟩ := (sm _).mp hp
      obtain ⟨hc,hd,_⟩ := (sm _).mp hq
      by_cases hx : (a,b)∈E <;> by_cases hy : (c,d)∈E <;> simp [permuteEdge,hx,hy] at he
      · exact Prod.ext he.1 he.2
      · exact (hne (ha.symm.trans ((congrArg z he.1).trans hd))).elim
      · exact (hne (hc.symm.trans ((congrArg z he.1).symm.trans hb))).elim
      · exact Prod.ext he.2 he.1
    · rintro ⟨a,b⟩ h
      obtain ⟨he,hp⟩ := bm.mp h
      rcases hp with ⟨ha,hb⟩|⟨ha,hb⟩
      · exact ⟨(a,b),(sm _).mpr ⟨ha,hb,Or.inl he⟩,by simp [permuteEdge,he]⟩
      · have h' := (hclean (a,b) he).2
        exact ⟨(b,a),(sm _).mpr ⟨hb,ha,Or.inr he⟩,by simp [permuteEdge,h']⟩
  rw [←hS]
  rw [Finset.card_eq_sum_card_fiberwise (f:=Prod.fst) (s:=S) (t:=fibre z i)
    (fun p hp => fm.mpr ((sm p).mp hp).1)]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.card_bij (fun p _ => p.2)
  · intro p hp
    obtain ⟨hp,hA⟩ := Finset.mem_filter.mp hp
    exact nm.mpr ⟨((sm p).mp hp).2.1,hA ▸ ((sm p).mp hp).2.2⟩
  · intro p hp t ht h
    exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp ht).2.symm) h
  · intro b hb
    obtain ⟨hz,hb'⟩ := nm.mp hb
    exact ⟨(a,b),Finset.mem_filter.mpr ⟨(sm _).mpr ⟨fm.mp ha,hz,hb'⟩,rfl⟩,rfl⟩

private noncomputable def graphOf {A : Type} (E : Finset (A×A)) (h : clean E) : SimpleGraph A where
  Adj := adjE E
  symm := ⟨fun {_ _} h => h.elim Or.inr Or.inl⟩
  loopless := ⟨fun a => fun h' => (h _ (h'.elim id id)).1 rfl⟩

private theorem edge_card {A : Type} [Fintype A] (E : Finset (A×A)) (hc : clean E) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (graphOf E hc).edgeFinset.card=E.card := by
  classical
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  have h : (graphOf E hc).edgeFinset=E.image (fun p => Sym2.mk p.1 p.2) := by
    ext e
    obtain ⟨⟨a,b⟩,rfl⟩ := Sym2.mk_surjective e
    change Sym2.mk a b∈(graphOf E hc).edgeFinset ↔ _
    rw [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,Finset.mem_image]
    constructor
    · rintro (h|h)
      · exact ⟨(a,b),h,rfl⟩
      · exact ⟨(b,a),h,Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)⟩
    · rintro ⟨⟨x,y⟩,hx,he⟩
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl hx
      · exact Or.inr hx
  rw [h,Finset.card_image_of_injOn]
  rintro ⟨a,b⟩ hab ⟨s,t⟩ hst he
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact ((hc _ hab).2 hst).elim

private noncomputable def graphCost {q n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → Column q) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ((Finset.univ : Finset (Fin n×Fin n)).filter (fun p =>
    p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ w p.1=w p.2)).card

private theorem graph_cost {q n : ℕ} (F : Finset (Fin n×Fin n)) (hf : clean F) (w : Fin n → Column q) :
    graphCost (graphOf F hf) w=clashes w F := by
  classical
  let S := (Finset.univ : Finset (Fin n×Fin n)).filter (fun p =>
    p.1 < p.2 ∧ (graphOf F hf).Adj p.1 p.2 ∧ w p.1=w p.2)
  have sm (p : Fin n×Fin n) : p∈S ↔ p.1 < p.2 ∧ adjE F p.1 p.2 ∧ w p.1=w p.2 := by
    exact ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have hSame : graphCost (graphOf F hf) w=S.card := by
    unfold graphCost
    congr 1
    ext p
    simp [S]
  rw [hSame]
  unfold clashes
  symm
  apply Finset.card_bij (fun p _ => if p.1 < p.2 then p else (p.2,p.1))
  · intro p hp
    obtain ⟨ha,hw⟩ := Finset.mem_filter.mp hp
    by_cases h : p.1 < p.2
    · rw [if_pos h]
      exact (sm p).mpr ⟨h,Or.inl ha,hw⟩
    · have h' := lt_of_le_of_ne (le_of_not_gt h) (hf p ha).1.symm
      rw [if_neg h]
      exact (sm _).mpr ⟨h',Or.inr ha,hw.symm⟩
  · intro a ha b hb he
    have ha' := (Finset.mem_filter.mp ha).1
    have hb' := (Finset.mem_filter.mp hb).1
    by_cases h : a.1 < a.2 <;> by_cases h' : b.1 < b.2 <;> simp [h,h'] at he
    · exact he
    · exact False.elim ((hf _ hb').2 (he ▸ ha'))
    · exact False.elim ((hf _ ha').2 (he.symm ▸ hb'))
    · exact Prod.ext he.2 he.1
  · rintro ⟨a,b⟩ h
    obtain ⟨h₁,h₂,h₃⟩ := (sm _).mp h
    rcases h₂ with h|h
    · exact ⟨(a,b),Finset.mem_filter.mpr ⟨h,h₃⟩,if_pos h₁⟩
    · exact ⟨(b,a),Finset.mem_filter.mpr ⟨h,h₃.symm⟩,if_neg h₁.not_gt⟩

private noncomputable def price {q : ℕ} {A : Type} [Fintype A] (z : A → Column q) (k : ℕ) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  k*∑ ij : Column q×Column q, if ij.1 < ij.2 then max (fibre z ij.1).card (fibre z ij.2).card else 0

private theorem partition_edges {q : ℕ} {A : Type} (F : Finset (A×A)) (z : A → Column q)
    (hp : ∀ a b,adjE F a b → z a≠z b) :
    F.card=∑ ij : Column q×Column q, if ij.1 < ij.2 then (between F z ij.1 ij.2).card else 0 := by
  classical
  let key (p : A×A) : Column q×Column q := (min (z p.1) (z p.2),max (z p.1) (z p.2))
  rw [Finset.card_eq_sum_card_fiberwise (f:=key) (s:=F) (t:=Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  have data (p : A×A) (h : p∈F) : (key p=(i,j)) ↔
      i < j ∧ ((z p.1=i ∧ z p.2=j) ∨ (z p.1=j ∧ z p.2=i)) := by
    have hne := hp p.1 p.2 (Or.inl h)
    rcases lt_or_gt_of_ne hne with h₁|h₁
    · simp only [key,min_eq_left h₁.le,max_eq_right h₁.le,Prod.mk.injEq]
      constructor
      · rintro ⟨rfl,rfl⟩
        exact ⟨h₁,Or.inl ⟨rfl,rfl⟩⟩
      · rintro ⟨he,hh|hh⟩
        · exact hh
        · exact False.elim (lt_asymm h₁ (hh.2.symm ▸ hh.1.symm ▸ he))
    · simp only [key,min_eq_right h₁.le,max_eq_left h₁.le,Prod.mk.injEq]
      constructor
      · rintro ⟨rfl,rfl⟩
        exact ⟨h₁,Or.inr ⟨rfl,rfl⟩⟩
      · rintro ⟨he,hh|hh⟩
        · exact False.elim (lt_asymm h₁ (hh.2.symm ▸ hh.1.symm ▸ he))
        · exact ⟨hh.2,hh.1⟩
  by_cases h : i < j
  · rw [if_pos h]
    congr 1
    ext p
    simp only [Finset.mem_filter,bm]
    exact ⟨fun hc => ⟨hc.1,((data p hc.1).mp hc.2).2⟩,
      fun hc => ⟨hc.1,(data p hc.1).mpr ⟨h,hc.2⟩⟩⟩
  · rw [if_neg h]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hf,hk⟩ := Finset.mem_filter.mp hp
    exact h ((data p hf).mp hk).1

private theorem recolor {q : ℕ} {A : Type} [Fintype A] {z : A → Column q} {F : Finset (A×A)}
    (hc : clean F) (hprop : ∀ a b,adjE F a b → z a≠z b)
    (hsize : ∀ i,2≤(fibre z i).card)
    (v : A) (j : Column q) (hj : z v≠j) :
    ∃ w,¬planted z w ∧ clashes w F=(neighbours F z v j).card := by
  classical
  let w := Function.update z v j
  have hv : v∈fibre z (z v) := fm.mpr rfl
  obtain ⟨u,hu,hu'⟩ : ∃ u∈fibre z (z v),u≠v := by
    obtain ⟨a,ha,b,hb,hn⟩ := Finset.one_lt_card.mp (hsize (z v))
    by_cases h : a=v
    · exact ⟨b,hb,fun e => hn (h.trans e.symm)⟩
    · exact ⟨a,ha,h⟩
  have hn : ¬planted z w := by
    rintro ⟨g,hg⟩
    have h0 := hg v
    have h1 := hg u
    rw [show w v=j from Function.update_self _ _ _] at h0
    rw [show w u=z u from Function.update_of_ne hu' _ _,fm.mp hu] at h1
    exact hj (h1.trans h0.symm)
  have hcost : clashes w F=(neighbours F z v j).card := by
    unfold clashes
    have H (a : A×A) (ha : a∈F.filter (fun p => w p.1=w p.2)) :
        (a.1=v ∧ a.2∈neighbours F z v j) ∨ (a.2=v ∧ a.1∈neighbours F z v j) := by
      obtain ⟨hF,hw⟩ := Finset.mem_filter.mp ha
      by_cases h : a.1=v
      · have h' : a.2≠v := fun e => (hc _ hF).1 (h.trans e.symm)
        rw [show w a.1=j from h.symm ▸ Function.update_self _ _ _,show w a.2=z a.2 from Function.update_of_ne h' _ _] at hw
        exact Or.inl ⟨h,nm.mpr ⟨hw.symm,Or.inl (by rw [←h]; exact hF)⟩⟩
      · by_cases h' : a.2=v
        · rw [show w a.1=z a.1 from Function.update_of_ne h _ _,show w a.2=j from h'.symm ▸ Function.update_self _ _ _] at hw
          exact Or.inr ⟨h',nm.mpr ⟨hw,Or.inr (by rw [←h']; exact hF)⟩⟩
        · rw [show w a.1=z a.1 from Function.update_of_ne h _ _,show w a.2=z a.2 from Function.update_of_ne h' _ _] at hw
          exact (hprop _ _ (Or.inl hF) hw).elim
    apply Finset.card_bij (fun a _ => if a.1=v then a.2 else a.1)
    · intro a ha
      rcases H a ha with ⟨h,hh⟩|⟨h,hh⟩
      · rwa [if_pos h]
      · have h' : a.1≠v := fun e => (hc _ (Finset.mem_filter.mp ha).1).1 (e.trans h.symm)
        rwa [if_neg h']
    · rintro ⟨a,b⟩ ha ⟨c,d⟩ hd he
      have ha' := (Finset.mem_filter.mp ha).1
      have hd' := (Finset.mem_filter.mp hd).1
      rcases H _ ha with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rcases H _ hd with ⟨rfl,_⟩|⟨rfl,_⟩
      · have hh : b=d := by simpa using he
        subst d
        rfl
      · have h : c≠d := (hc _ hd').1
        have hh : b=c := by simpa [h] using he
        subst c
        exact ((hc _ ha').2 hd').elim
      · have h : a≠c := (hc _ ha').1
        have hh : a=d := by simpa [h] using he
        subst d
        exact ((hc _ ha').2 hd').elim
      · have hh : a=c := by simpa [(hc _ ha').1,(hc _ hd').1] using he
        subst c
        rfl
    · intro u hu
      obtain ⟨hZ,hF⟩ := nm.mp hu
      have hU : u≠v := fun h => hj (h ▸ hZ)
      have hW : w v=w u := by rw [show w v=j from Function.update_self _ _ _,show w u=z u from Function.update_of_ne hU _ _,hZ]
      rcases hF with hu|hu
      · exact ⟨(v,u),Finset.mem_filter.mpr ⟨hu,hW⟩,by simp⟩
      · exact ⟨(u,v),Finset.mem_filter.mpr ⟨hu,hW.symm⟩,by simp [hU]⟩
  exact ⟨w,hn,hcost⟩

private theorem degree_lower {q : ℕ} {A : Type} [Fintype A] {z : A → Column q} {F : Finset (A×A)}
    (hc : clean F) (hprop : ∀ a b,adjE F a b → z a≠z b)
    (hsize : ∀ i,2≤(fibre z i).card) (k : ℕ) (hs : ∀ w,¬planted z w → k ≤ clashes w F)
    (v : A) (j : Column q) (hj : z v≠j) : k ≤ (neighbours F z v j).card := by
  obtain ⟨w,hw,hc⟩ := recolor hc hprop hsize v j hj
  rw [←hc]
  exact hs w hw

private noncomputable def orientGraph {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n×Fin n) := by
  classical
  exact Finset.univ.filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)

private theorem orient_mem {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n) :
    (a,b)∈orientGraph G ↔ a < b ∧ G.Adj a b := by simp [orientGraph]

private theorem clean_graph {n : ℕ} (G : SimpleGraph (Fin n)) : clean (orientGraph G) :=
  clean_of_order (z:=id) (fun a ha => ((orient_mem _ _ _).mp ha).1)

private theorem original_adj {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n) :
    adjE (orientGraph G) a b ↔ G.Adj a b := by
  constructor
  · exact fun h => h.elim (fun h => ((orient_mem _ _ _).mp h).2) (fun h => G.symm.symm _ _ ((orient_mem _ _ _).mp h).2)
  · intro h
    rcases lt_or_gt_of_ne (G.ne_of_adj h) with hl|hl
    · exact Or.inl ((orient_mem _ _ _).mpr ⟨hl,h⟩)
    · exact Or.inr ((orient_mem _ _ _).mpr ⟨hl,G.symm.symm _ _ h⟩)

private theorem original_cost {q n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → Column q) :
    clashes w (orientGraph G)=graphCost G w := by
  unfold clashes graphCost
  congr 1
  ext p
  simp [orientGraph,and_assoc]

private theorem original_card {n : ℕ} (G : SimpleGraph (Fin n)) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    G.edgeFinset.card=(orientGraph G).card := by
  try dsimp only
  have h : graphOf (orientGraph G) (clean_graph G)=G := by
    ext a b
    exact original_adj G a b
  have e := edge_card (orientGraph G) (clean_graph G)
  rw [h] at e
  exact e

private theorem universal_degree {q : ℕ} {A : Type} [Fintype A] {z : A → Column q}
    {F : Finset (A×A)} (hc : clean F) (hprop : ∀ a b,adjE F a b → z a≠z b)
    (hs : ∀ i,2≤(fibre z i).card) (k : ℕ) (hS : ∀ w,¬planted z w → k ≤ clashes w F) :
    price z k ≤ F.card := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  have hl (i j : Column q) (hn : i≠j) : k*(fibre z i).card ≤ (between F z i j).card := by
    rw [pair_sums F z hc hn]
    calc
      _ = ∑ _a∈fibre z i,k := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun a ha => degree_lower hc hprop hs k hS a j (fun h => hn ((fm.mp ha).symm.trans h)))
  have hp (i j : Column q) (hne : i≠j) :
      k*max (fibre z i).card (fibre z j).card ≤ (between F z i j).card := by
    by_cases h : (fibre z i).card≤(fibre z j).card
    · rw [max_eq_right h,between_sym]
      exact hl j i hne.symm
    · rw [max_eq_left (le_of_lt (lt_of_not_ge h))]
      exact hl i j hne
  unfold price
  rw [Finset.mul_sum,partition_edges F z hprop]
  exact Finset.sum_le_sum (fun p _ => by by_cases h : p.1 < p.2 <;> simp only [h,if_true,if_false,mul_zero,le_refl]
                                          <;> exact hp _ _ h.ne)

private def sizes {q : ℕ} (large : Bool) (d : Column q) (m N : ℕ) (j : Column q) :=
  if (j=d ↔ large=true) then N else m

private def extras {q : ℕ} (large : Bool) (d : Column q) (m N : ℕ) (j : Column q) :=
  sizes large d m N j-m

private abbrev Extra {q : ℕ} (large : Bool) (d : Column q) (m N : ℕ) :=
  (j : Column q) × Fin (extras large d m N j)

private abbrev Board {q : ℕ} (large : Bool) (d : Column q) (m N : ℕ) :=
  Grid q m ⊕ Extra large d m N

private def plant {q m N : ℕ} {large : Bool} {d : Column q} : Board large d m N → Column q
  | .inl p => p.1
  | .inr e => e.1

private theorem sizes_ge {q m N : ℕ} (h : m≤N) (large : Bool) (d j : Column q) :
    m ≤ sizes large d m N j := by unfold sizes; split <;> omega

private theorem extra_exists {q m N : ℕ} {large : Bool} {d : Column q} (e : Extra large d m N) :
    (e.1=d ↔ large=true) ∧ m < N := by
  have h := e.2.isLt
  unfold extras sizes at h
  split at h
  · exact ⟨by assumption,by omega⟩
  · omega

private def longRows {m : ℕ} [NeZero m] (k : ℕ) : Finset (Row m) :=
  (Finset.range k).image (fun i : ℕ => (i:Row m))

private theorem long_card {m k : ℕ} [NeZero m] (hm : k ≤ m) : (longRows (m:=m) k).card=k := by
  unfold longRows
  rw [Finset.card_image_of_injOn,Finset.card_range]
  intro a ha b hb he
  have h := congrArg (ZMod.val (n:=m)) he
  rwa [ZMod.val_natCast_of_lt ((Finset.mem_range.mp ha).trans_le hm),
    ZMod.val_natCast_of_lt ((Finset.mem_range.mp hb).trans_le hm)] at h

private theorem shift_rows {m k : ℕ} [NeZero m] (hm : k ≤ m) (a : Row m) :
    ((Finset.univ : Finset (Row m)).filter (fun s => s-a∈longRows k)).card=k := by
  have h : ((Finset.univ : Finset (Row m)).filter (fun s => s-a∈longRows k))=
      (longRows k).map (Equiv.addRight a).toEmbedding := by
    ext s
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · exact fun hs => ⟨s-a,hs,by change s-a+a=s; ring⟩
    · rintro ⟨t,ht,rfl⟩
      simpa using ht
  rw [h,Finset.card_map,long_card hm]

private theorem split_lengths (k m r N : ℕ) (hm : k ≤ m) (h₀ : r*k ≤ N) (h₁ : N ≤ r*m) :
    ∃ L : List ℕ, L.sum=N ∧ ∀ l∈L,k ≤ l ∧ l ≤ m := by
  induction r generalizing N with
  | zero =>
    have he : N=0 := by simpa using h₁
    exact ⟨[],by simp [he]⟩
  | succ r ih =>
    rw [Nat.succ_mul] at h₀ h₁
    let l := max k (N-r*m)
    have ha : k ≤ l := le_max_left _ _
    have hb : l ≤ m := max_le hm (by omega)
    have hc : N-r*m ≤ l := le_max_right _ _
    have hd : l ≤ N-r*k := max_le (by omega) (Nat.sub_le_sub_left (Nat.mul_le_mul_left r hm) _)
    obtain ⟨L,hL,hb'⟩ := ih (N-l) (by omega) (by omega)
    refine ⟨l::L,by simp [hL]; omega,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨ha,hb⟩
    · exact hb' _ hx

private theorem words_len (L : List ℕ) : (L.flatMap List.range).length=L.sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

private theorem words_le (L : List ℕ) (i : ℕ) (hi : i < (L.flatMap List.range).length) :
    (L.flatMap List.range)[i] ≤ i := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a L ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_range] at hi ⊢
    by_cases h : i < a
    · rw [List.getElem_append_left (by simpa using h),List.getElem_range]
    · rw [List.getElem_append_right (by simpa using (le_of_not_gt h) : (List.range a).length ≤ i)]
      simpa only [List.length_range] using (ih (i-a) (by omega)).trans (Nat.sub_le _ _)

private theorem words_spaced (k : ℕ) (L : List ℕ) (hk : ∀ n∈L,k ≤ n) :
    ∀ (i j : ℕ) (hij : i < j) (hj : j < (L.flatMap List.range).length),
      (L.flatMap List.range)[i]'(hij.trans hj)=(L.flatMap List.range)[j] → k ≤ j-i := by
  induction L with
  | nil => intro i j hij hj; simp at hj
  | cons a L ih =>
    intro i j hij hj he
    have ha := hk a (List.mem_cons_self ..)
    simp only [List.flatMap_cons,List.length_append,List.length_range] at hj
    have hp : ∀ n∈L,k ≤ n := fun n hn => hk n (List.mem_cons_of_mem _ hn)
    change (List.range a++L.flatMap List.range)[i]'_=(List.range a++L.flatMap List.range)[j]'_ at he
    by_cases h : j < a
    · rw [List.getElem_append_left (by simpa using show i < a by omega),
        List.getElem_append_left (by simpa using h),List.getElem_range,List.getElem_range] at he
      omega
    · have hJ : (List.range a).length ≤ j := by
        simpa only [List.length_range] using le_of_not_gt h
      by_cases hI : i < a
      · rw [List.getElem_append_left (by simpa using hI),List.getElem_range,
          List.getElem_append_right hJ] at he
        have hw := words_le L (j-a) (by omega)
        simp only [List.length_range] at he
        omega
      · have hI' : (List.range a).length ≤ i := by
          simpa only [List.length_range] using le_of_not_gt hI
        rw [List.getElem_append_right hI',List.getElem_append_right hJ] at he
        simp only [List.length_range] at he
        have hh := ih hp (i-a) (j-a) (by omega) (by omega) he
        omega

private theorem get_eq {α : Type} (L : List α) {i j : ℕ} (h : i=j) {hi : i < L.length} {hj : j < L.length} :
    L[i]'hi=L[j]'hj := by subst j; rfl

private theorem spacing_map {k m N : ℕ} [NeZero N] (hk : 0 < k) (hm : k ≤ m) (hmN : m ≤ N)
    (hN : N ≤ m*(N/k)) :
    ∃ f : Row N→Fin m, ∀ s d, 0 < d → d < k → f s≠f (s+(d:Row N)) := by
  classical
  obtain ⟨L,hL,hbounds⟩ := split_lengths k m (N/k) N hm (Nat.div_mul_le_self _ _) (by simpa only [mul_comm] using hN)
  let W := L.flatMap List.range
  have hW : W.length=N := (words_len L).trans hL
  have hWS (a : ℕ) (ha : a∈W) : a < m := by
    obtain ⟨b,hb,hb'⟩ := List.mem_flatMap.mp ha
    exact (List.mem_range.mp hb').trans_le (hbounds b hb).2
  let f (s : Row N) : Fin m := ⟨W[s.val]'(by rw [hW]; exact ZMod.val_lt _),
    hWS _ (List.getElem_mem (by rw [hW]; exact ZMod.val_lt _))⟩
  refine ⟨f,fun s d hd hd' h => ?_⟩
  let i := s.val
  have hi : i < N := ZMod.val_lt s
  let j := i+d
  have hj : j < 2*N := by omega
  have hv : (s+(d:Row N)).val=j%N := calc
    _ = (((s.val:Row N)+(d:Row N))).val := by rw [ZMod.natCast_zmod_val]
    _ = j%N := by rw [←Nat.cast_add,ZMod.val_natCast]
  have hE : W[i]'(by omega)=W[j%N]'(by rw [hW]; exact Nat.mod_lt _ (by omega)) := by
    have hh := congrArg Fin.val h
    change W[i]'_=W[(s+(d:Row N)).val]'_ at hh
    exact hh.trans (get_eq W hv)
  have hWW : (W++W).length=2*N := by simp [hW]; omega
  have hJ : j < (W++W).length := hWW.symm ▸ hj
  have hI : i < (W++W).length := by omega
  have hVal : (W++W)[j]'hJ=W[j%N]'(by rw [hW]; exact Nat.mod_lt _ (by omega)) := by
    by_cases hj' : j < N
    · have he := Nat.mod_eq_of_lt hj'
      rw [List.getElem_append_left (by omega)]
      exact get_eq W he.symm
    · have he : j%N=j-N := by
        have e : j=N+(j-N) := by omega
        calc
          j%N = (N+(j-N))%N := congrArg (fun x => x%N) e
          _ = j-N := by simp [Nat.add_mod,Nat.mod_eq_of_lt (show j-N < N by omega)]
      rw [List.getElem_append_right (by omega)]
      exact get_eq W (by omega)
  have hBoth : (W++W)[i]'hI=(W++W)[j]'hJ := by
    rw [List.getElem_append_left (by omega),hVal]
    exact hE
  have hh : W++W=(L++L).flatMap List.range := by simp only [W,List.flatMap_append]
  have hS := words_spaced k (L++L) (fun b hb => (hbounds b ((List.mem_append.mp hb).elim id id)).1)
  rw [←hh] at hS
  have hn := hS i j (by dsimp [j]; omega) hJ hBoth
  dsimp [j] at hn
  omega

private def spaced {m N : ℕ} (k : ℕ) (f : Row N→Fin m) :=
  ∀ (s : Row N) (d : ℕ), 0 < d → d < k → f s≠f (s+(d:Row N))

private theorem spacing_surj {k m N : ℕ} [NeZero N] (hmN : m≤N)
    (h : ∃ f : Row N→Fin m, spaced k f) :
    ∃ f : Row N→Fin m, spaced k f ∧ Function.Surjective f := by
  classical
  let C := (Finset.univ : Finset (Row N→Fin m)).filter (spaced k)
  let score (f : Row N→Fin m) := (Finset.univ.image f).card
  have hC : C.Nonempty := by obtain ⟨f,hf⟩ := h; exact ⟨f,by simp [C,hf]⟩
  obtain ⟨f,hf,hM⟩ := Finset.exists_max_image C score hC
  have hF : spaced k f := (Finset.mem_filter.mp hf).2
  refine ⟨f,hF,?_⟩
  intro j
  by_contra hj
  have hj' : j∉Finset.univ.image f := by simpa using hj
  have hlt : score f < m := by
    have h' : Finset.univ.image f ⊂ (Finset.univ : Finset (Fin m)) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,
        fun he => hj' (he.symm ▸ Finset.mem_univ j)⟩
    simpa [score] using Finset.card_lt_card h'
  have hini : ¬Function.Injective f := by
    intro hi
    have he : score f=N := by
      change (Finset.univ.image f).card=N
      rw [Finset.card_image_of_injective _ hi,Finset.card_univ,ZMod.card]
    omega
  obtain ⟨a,b,hne,he⟩ : ∃ a b,a≠b ∧ f a=f b := by
    by_contra! ht
    exact hini (fun a b he => by by_contra hn; exact ht a b hn he)
  let g := Function.update f a j
  have hG : spaced k g := by
    intro s d hd hd' h
    let t := s+(d:Row N)
    have he' : f s≠f t := hF s d hd hd'
    change g s=g t at h
    by_cases h₁ : s=a <;> by_cases h₂ : t=a
    · exact he' (congrArg f (h₁.trans h₂.symm))
    · exact hj ⟨t,by simpa [g,h₁,h₂] using h.symm⟩
    · exact hj ⟨s,by simpa [g,h₁,h₂] using h⟩
    · exact he' (by simpa [g,h₁,h₂] using h)
  have hImage : Finset.univ.image g=insert j (Finset.univ.image f) := by
    ext c
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert]
    constructor
    · rintro ⟨t,ht⟩
      by_cases h : t=a
      · exact Or.inl (by simpa [g,h] using ht.symm)
      · exact Or.inr ⟨t,by simpa [g,h] using ht⟩
    · rintro (rfl|⟨t,rfl⟩)
      · exact ⟨a,Function.update_self _ _ _⟩
      · by_cases he' : t=a
        · subst t
          exact ⟨b,(Function.update_of_ne hne.symm _ _).trans he.symm⟩
        · exact ⟨t,Function.update_of_ne he' _ _⟩
  have hg := hM g (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hG⟩)
  unfold score at hg
  rw [hImage,Finset.card_insert_of_notMem hj'] at hg
  omega

private def ProdMap {A B : Type} (f : A→B) (p : A×A) : B×B := (f p.1,f p.2)

private theorem map_clashes {q : ℕ} {A B : Type} [DecidableEq B] (f : A→B) (F : Finset (A×A))
    (hf : Set.InjOn (ProdMap f) (F:Set (A×A))) (w : B → Column q) :
    clashes w (F.image (ProdMap f))=clashes (w∘f) F := by
  classical
  unfold clashes
  have he : (F.image (ProdMap f)).filter (fun p => w p.1=w p.2)=
      (F.filter (fun p => (w∘f) p.1=(w∘f) p.2)).image (ProdMap f) := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,h⟩
      exact ⟨p,⟨hp,h⟩,rfl⟩
    · rintro ⟨p,⟨hp,h⟩,rfl⟩
      exact ⟨⟨p,hp,rfl⟩,h⟩
  rw [he,Finset.card_image_of_injOn]
  exact fun a ha b hb => hf (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1

private theorem map_between {q : ℕ} {A B : Type} [DecidableEq B] (f : A→B) (F : Finset (A×A))
    (hf : Set.InjOn (ProdMap f) (F:Set (A×A))) (z : B → Column q) (i j : Column q) :
    (between (F.image (ProdMap f)) z i j).card=(between F (z∘f) i j).card := by
  classical
  have he : between (F.image (ProdMap f)) z i j=(between F (z∘f) i j).image (ProdMap f) := by
    ext a
    simp only [bm,Finset.mem_image]
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,h⟩
      exact ⟨p,⟨hp,h⟩,rfl⟩
    · rintro ⟨p,⟨hp,h⟩,rfl⟩
      exact ⟨⟨p,hp,rfl⟩,h⟩
  rw [he,Finset.card_image_of_injOn]
  exact fun a ha b hb => hf (bm.mp ha).1 (bm.mp hb).1

private theorem map_ordered {q : ℕ} {A B : Type} [DecidableEq B] (f : A→B) (F : Finset (A×A)) (z : B → Column q)
    (hz : orderedEdge (z∘f) F) : orderedEdge z (F.image (ProdMap f)) :=
  fun a ha => by obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha; exact hz b hb

private theorem pull_plant {q : ℕ} {A B : Type} {f : A→B} (hf : Function.Surjective f) (z w : B → Column q) :
    planted (z∘f) (w∘f) → planted z w := by
  rintro ⟨g,h⟩
  exact ⟨g,fun a => by obtain ⟨x,rfl⟩ := hf a; exact h x⟩

private theorem pull_single {q : ℕ} {A B : Type} {f : A→B} (hf : Function.Surjective f) (z w : B → Column q) :
    singleWrong (z∘f) (w∘f) → singleWrong z w := by
  rintro ⟨g,x,hx,hg⟩
  refine ⟨g,f x,hx,fun a ha => ?_⟩
  obtain ⟨y,rfl⟩ := hf a
  exact hg y (fun h => ha (congrArg f h))

private theorem grid_fibre_card (q m : ℕ) [NeZero m] (i : Column q) :
    (fibre (Prod.fst : Grid q m → Column q) i).card=m := by
  let f : Row m↪Grid q m := ⟨fun s => (i,s),fun _ _ h => congrArg Prod.snd h⟩
  have h : fibre (Prod.fst : Grid q m → Column q) i=(Finset.univ : Finset (Row m)).map f := by
    ext p
    rw [fm,Finset.mem_map]
    constructor
    · intro h
      exact ⟨p.2,Finset.mem_univ _,Prod.ext h.symm rfl⟩
    · rintro ⟨s,_,rfl⟩
      rfl
  rw [h,Finset.card_map,Finset.card_univ,ZMod.card]

private theorem grid_degree {q m k : ℕ} [NeZero m] (hk : k ≤ m) (a : Grid q m) (j : Column q) (h : a.1≠j) :
    (neighbours (gridEdges q m k) Prod.fst a j).card=k := by
  let f : Row m↪Grid q m := ⟨fun s => (j,s),fun _ _ h => congrArg Prod.snd h⟩
  have hEq : neighbours (gridEdges q m k) Prod.fst a j=(neighbourRows (k:=k) a j).map f := by
    ext b
    rw [nm,Finset.mem_map]
    have same (s : Row m) : s∈neighbourRows (k:=k) a j ↔ adjE (gridEdges q m k) a (j,s) := by
      have hh : s∈neighbourRows (k:=k) a j ↔ orient Prod.fst a (j,s)∈gridEdges q m k := by simp [neighbourRows]
      rw [hh]
      change (if a.1 < j then (a,(j,s)) else ((j,s),a))∈gridEdges q m k ↔
        (a,(j,s))∈gridEdges q m k ∨ ((j,s),a)∈gridEdges q m k
      rcases lt_or_gt_of_ne h with h|h
      · rw [if_pos h]
        exact ⟨Or.inl,fun h' => h'.resolve_right (fun hh => h.not_gt (gm.mp hh).1)⟩
      · rw [if_neg h.not_gt]
        exact ⟨Or.inr,fun h' => h'.resolve_left (fun hh => h.not_gt (gm.mp hh).1)⟩
    constructor
    · rintro ⟨hb,h'⟩
      refine ⟨b.2,(same b.2).mpr ?_,Prod.ext hb.symm rfl⟩
      convert h' using 1
      exact Prod.ext hb.symm rfl
    · rintro ⟨s,hs,rfl⟩
      exact ⟨rfl,(same s).mp hs⟩
  rw [hEq,Finset.card_map,neighbour_card hk a j h]

private theorem grid_between {q m k : ℕ} [NeZero m] (hm : k ≤ m) {i j : Column q} (hi : i≠j) :
    (between (gridEdges q m k) Prod.fst i j).card=k*m := by
  rw [pair_sums _ _ (clean_of_order (ordered_grid _ _ _)) hi]
  calc
    _ = ∑ _a∈fibre (Prod.fst : Grid q m → Column q) i,k := Finset.sum_congr rfl
      (fun a ha => grid_degree hm a j (fun he => hi ((fm.mp ha).symm.trans he)))
    _ = _ := by simp [grid_fibre_card,mul_comm]

private def built {q : ℕ} {A : Type} [Fintype A] (z : A → Column q) (k : ℕ) (F : Finset (A×A)) :=
  orderedEdge z F ∧
  (∀ i j,i≠j → (between F z i j).card=k*max (fibre z i).card (fibre z j).card) ∧
  (∀ w,¬planted z w → k ≤ clashes w F) ∧
  (3≤k → ∀ w,clashes w F=k → singleWrong z w)

private theorem small_shift_inj {N m k : ℕ} [NeZero N] {f : Row N→Fin m} (hf : spaced k f)
    (s a b : Row N) (h : f a=f b)
    (hD : (a-s∈offsets k ∧ b-s∈offsets k) ∨ (s-a∈offsets k ∧ s-b∈offsets k)) : a=b := by
  have run (u v : Row N) (H : f u=f v) (i j : ℕ) (hi : i < k) (hj : j < k)
      (hrel : u+((j-i:ℕ):Row N)=v ∨ v+((j-i:ℕ):Row N)=u) (hlt : i < j) : False := by
    have h₀ : 0 < j-i := by omega
    have h₁ : j-i < k := by omega
    rcases hrel with hU|hU
    · exact hf u _ h₀ h₁ (hU.symm ▸ H)
    · exact hf v _ h₀ h₁ (hU.symm ▸ H.symm)
  rcases hD with ⟨ha,hb⟩|⟨ha,hb⟩
  · obtain ⟨i,hi,ha⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,hb⟩ := Finset.mem_image.mp hb
    rcases lt_trichotomy i j with hlt|rfl|hlt
    · have hrel : a+((j-i:ℕ):Row N)=b := by rw [Nat.cast_sub hlt.le]; linear_combination hb-ha
      exact (run a b h i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) (Or.inl hrel) hlt).elim
    · linear_combination hb-ha
    · have hrel : b+((i-j:ℕ):Row N)=a := by rw [Nat.cast_sub hlt.le]; linear_combination ha-hb
      exact (run b a h.symm j i (Finset.mem_range.mp hj) (Finset.mem_range.mp hi) (Or.inl hrel) hlt).elim
  · obtain ⟨i,hi,ha⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,hb⟩ := Finset.mem_image.mp hb
    rcases lt_trichotomy i j with hlt|rfl|hlt
    · have hrel : b+((j-i:ℕ):Row N)=a := by rw [Nat.cast_sub hlt.le]; linear_combination hb-ha
      exact (run a b h i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) (Or.inr hrel) hlt).elim
    · linear_combination ha-hb
    · have hrel : a+((i-j:ℕ):Row N)=b := by rw [Nat.cast_sub hlt.le]; linear_combination ha-hb
      exact (run b a h.symm j i (Finset.mem_range.mp hj) (Finset.mem_range.mp hi) (Or.inr hrel) hlt).elim

private abbrev Small {q : ℕ} (d : Column q) (m N : ℕ) := Fin m ⊕ ({i : Column q // i≠d}×Row N)

private def shortLabel {q m N : ℕ} (d : Column q) : Small d m N → Column q
  | .inl _ => d
  | .inr p => p.1.val

private noncomputable def shrink {q m N : ℕ} (d : Column q) (f : Row N→Fin m) (p : Grid q N) : Small d m N :=
  if h : p.1=d then .inl (f p.2) else .inr (⟨p.1,h⟩,p.2)

private theorem shrink_col {q m N : ℕ} (d : Column q) (f : Row N→Fin m) (p : Grid q N) :
    shortLabel d (shrink d f p)=p.1 := by
  by_cases h : p.1=d <;> simp [shrink,h,shortLabel] <;> exact h.symm

private theorem shrink_same {q m N : ℕ} {d : Column q} {f : Row N→Fin m}
    {i : Column q} {a b : Row N} (h : shrink d f (i,a)=shrink d f (i,b)) :
    (i=d → f a=f b) ∧ (i≠d → a=b) := by
  constructor <;> intro hi <;> simpa [shrink,hi] using h

private theorem shrink_surj {q m N : ℕ} {d : Column q} {f : Row N→Fin m} (h : Function.Surjective f) :
    Function.Surjective (shrink d f) := by
  rintro (p|⟨⟨i,hi⟩,p⟩)
  · obtain ⟨s,rfl⟩ := h p
    exact ⟨(d,s),by simp [shrink]⟩
  · exact ⟨(i,p),by simp [shrink,hi]⟩

private theorem shrink_inj_edge {q k m N : ℕ} [NeZero N] {d : Column q} {f : Row N→Fin m} (hf : spaced k f) :
    Set.InjOn (ProdMap (shrink d f)) (gridEdges q N k : Set (Grid q N×Grid q N)) := by
  rintro ⟨⟨i,a⟩,⟨j,b⟩⟩ he ⟨⟨s,c⟩,⟨t,e⟩⟩ hg hh
  have h₁ : shrink d f (i,a)=shrink d f (s,c) := congrArg Prod.fst hh
  have h₂ : shrink d f (j,b)=shrink d f (t,e) := congrArg Prod.snd hh
  have hI : i=s := by simpa only [shrink_col] using congrArg (shortLabel d) h₁
  have hJ : j=t := by simpa only [shrink_col] using congrArg (shortLabel d) h₂
  subst s t
  obtain ⟨hij,he⟩ := gm.mp he
  obtain ⟨_,hg⟩ := gm.mp hg
  have sa := shrink_same h₁
  have sb := shrink_same h₂
  by_cases h : i=d
  · have hb : b=e := sb.2 (fun hi => hij.ne (h.trans hi.symm))
    subst e
    exact Prod.ext (Prod.ext rfl (small_shift_inj hf b a c (sa.1 h) (Or.inr ⟨he,hg⟩))) rfl
  · have ha : a=c := sa.2 h
    subst c
    by_cases h' : j=d
    · exact Prod.ext rfl (Prod.ext rfl (small_shift_inj hf a b e (sb.1 h') (Or.inl ⟨he,hg⟩)))
    · exact Prod.ext rfl (Prod.ext rfl (sb.2 h'))

private theorem sigma_fibre {q : ℕ} (B : Column q→Type) [∀ i,Fintype (B i)] (i : Column q) :
    (fibre (Sigma.fst : Sigma B → Column q) i).card=Fintype.card (B i) := by
  classical
  let e : B i↪Sigma B := ⟨Sigma.mk i,fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  have h : fibre (Sigma.fst : Sigma B → Column q) i=(Finset.univ : Finset (B i)).map e := by
    ext p
    rw [fm,Finset.mem_map]
    constructor
    · rcases p with ⟨a,b⟩
      intro h
      change a=i at h
      subst a
      exact ⟨b,Finset.mem_univ _,rfl⟩
    · rintro ⟨b,_,rfl⟩
      rfl
  rw [h,Finset.card_map,Finset.card_univ]

private theorem small_fibre {q m N : ℕ} [NeZero N] (d i : Column q) :
    (fibre (shortLabel (m:=m) (N:=N) d) i).card=(if i=d then m else N) := by
  classical
  by_cases hi : i=d
  · subst i
    let e : Fin m↪Small d m N := ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩
    have hx : fibre (shortLabel d) d=Finset.univ.map e := by
      ext t
      rw [fm,Finset.mem_map]
      cases t with
      | inl t => exact ⟨fun _ => ⟨t,Finset.mem_univ _,rfl⟩,fun _ => rfl⟩
      | inr p =>
        have hp : shortLabel (m:=m) d (.inr p)≠d := p.1.property
        refine ⟨fun h => (hp h).elim,?_⟩
        rintro ⟨a,_,ha⟩
        cases ha
    rw [hx,Finset.card_map,Finset.card_univ,Fintype.card_fin,if_pos rfl]
  · let e : Row N↪Small d m N := ⟨fun t => .inr (⟨i,hi⟩,t),
      fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)⟩
    have hx : fibre (shortLabel d) i=Finset.univ.map e := by
      ext t
      rw [fm,Finset.mem_map]
      cases t with
      | inl t =>
        refine ⟨fun h => (hi h.symm).elim,?_⟩
        rintro ⟨a,_,ha⟩
        cases ha
      | inr p =>
        constructor
        · intro hp
          exact ⟨p.2,Finset.mem_univ _,congrArg Sum.inr (Prod.ext (Subtype.ext hp.symm) rfl)⟩
        · rintro ⟨a,_,ha⟩
          exact (congrArg (shortLabel d) ha).symm
    rw [hx,Finset.card_map,Finset.card_univ,ZMod.card,if_neg hi]

private theorem small_built {q m N k : ℕ} [NeZero N] (hq : 2≤q) (hk : 2≤k) (hm : k ≤ m)
    (hmN : m≤N) (hN : N ≤ m*(N/k)) (d : Column q) :
    ∃ F : Finset (Small d m N×Small d m N), built (shortLabel d) k F := by
  classical
  obtain ⟨f,hf,hSur⟩ := spacing_surj hmN (spacing_map (by omega : 0 < k) hm hmN hN)
  let F := gridEdges q N k
  let g := shrink d f
  let G := F.image (ProdMap g)
  have hi : Set.InjOn (ProdMap g) (F:Set (Grid q N×Grid q N)) := shrink_inj_edge hf
  have hz : shortLabel d ∘ g=Prod.fst := funext (shrink_col d f)
  have hh : ∀ w : Small d m N → Column q, clashes w G=clashes (w∘g) F := map_clashes g F hi
  have hs := equal_stable hq hk (hm.trans hmN)
  refine ⟨G,map_ordered g F (shortLabel d) (hz.symm ▸ ordered_grid _ _ _),?_,?_,?_⟩
  · intro i j h
    rw [map_between g F hi,hz,grid_between (hm.trans hmN) h,small_fibre,small_fibre]
    by_cases he : i=d
    · have he' : j≠d := fun h' => h (he.trans h'.symm)
      simp [he,he',max_eq_right hmN]
    · simp [he,max_eq_left (show (if j=d then m else N) ≤ N by split <;> omega)]
  · intro w hw
    rw [hh]
    exact hs.1 _ (fun he => hw (pull_plant (shrink_surj hSur) (shortLabel d) w (hz.symm ▸ he)))
  · intro hk' w hw
    exact pull_single (shrink_surj hSur) (shortLabel d) w (hz.symm ▸ hs.2 hk' _ ((hh w).symm.trans hw))

private abbrev Large (q m N : ℕ) := Grid q m ⊕ Fin (N-m)
private def label {q m N : ℕ} (d : Column q) : Large q m N → Column q
  | .inl p => p.1
  | .inr _ => d

private def extendRel {q m N k : ℕ} [NeZero m] (d : Column q) : Large q m N→Large q m N→Prop
  | .inl a,.inl b => adjE (gridEdges q m k) a b
  | .inr _,.inl b => b.1≠d ∧ b.2∈longRows k
  | .inl b,.inr _ => b.1≠d ∧ b.2∈longRows k
  | .inr _,.inr _ => False

private noncomputable def largeEdges {q m N k : ℕ} [NeZero m] (d : Column q) : Finset (Large q m N×Large q m N) := by
  classical
  exact Finset.univ.filter (fun p => label d p.1 < label d p.2 ∧ extendRel (k:=k) d p.1 p.2)

private theorem large_mem {q m N k : ℕ} [NeZero m] {d : Column q} {p t : Large q m N} :
    (p,t)∈largeEdges (k:=k) d ↔ label d p < label d t ∧ extendRel (k:=k) d p t := by simp [largeEdges]

private theorem large_adj {q m N k : ℕ} [NeZero m] (d : Column q) (p t : Large q m N) :
    adjE (largeEdges (k:=k) d) p t ↔ extendRel (k:=k) d p t := by
  have hSym (p t : Large q m N) : extendRel (k:=k) d p t → extendRel (k:=k) d t p := by
    cases p <;> cases t <;> simp only [extendRel,adjE] <;> tauto
  have hNe : extendRel (k:=k) d p t → label d p≠label d t := by
    cases p with
    | inr p =>
      cases t with
      | inl a => exact fun h => h.1.symm
      | inr a => exact fun h => h.elim
    | inl a =>
      cases t with
      | inr t => exact fun h => h.1
      | inl b => exact fun h => h.elim (fun h => (gm.mp h).1.ne) (fun h => (gm.mp h).1.ne.symm)
  constructor
  · exact fun h => h.elim (fun h => (large_mem.mp h).2) (fun h => hSym _ _ (large_mem.mp h).2)
  · intro h
    exact (lt_or_gt_of_ne (hNe h)).elim (fun h' => Or.inl (large_mem.mpr ⟨h',h⟩))
      (fun h' => Or.inr (large_mem.mpr ⟨h',hSym _ _ h⟩))

private theorem large_fibre {q m N : ℕ} [NeZero m] (h : m ≤ N) (d i : Column q) :
    (fibre (label (m:=m) (N:=N) d) i).card=(if i=d then N else m) := by
  classical
  let a : Grid q m↪Large q m N := ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩
  let b : Fin (N-m)↪Large q m N := ⟨Sum.inr,fun _ _ h => Sum.inr.inj h⟩
  let A := (fibre (Prod.fst : Grid q m → Column q) i).map a
  let B := (Finset.univ : Finset (Fin (N-m))).map b
  have eq : fibre (label d) i=A∪(if i=d then B else ∅) := by
    ext p
    rw [fm,Finset.mem_union]
    cases p with
    | inl p =>
      have ha : Sum.inl p∈A ↔ p.1=i := by
        simp only [A,Finset.mem_map]
        constructor
        · rintro ⟨t,ht,ht'⟩
          have hh : t=p := Sum.inl.inj ht'
          exact hh ▸ fm.mp ht
        · exact fun h => ⟨p,fm.mpr h,rfl⟩
      rw [ha]
      by_cases h : i=d
      · rw [if_pos h]
        have hb : Sum.inl p∉B := by
          rintro hb
          obtain ⟨t,_,ht⟩ := Finset.mem_map.mp hb
          cases ht
        exact ⟨Or.inl,fun h => h.resolve_right hb⟩
      · simp [h,label]
    | inr p =>
      have hh : Sum.inr p∉A := by
        intro h
        obtain ⟨t,_,h⟩ := Finset.mem_map.mp h
        cases h
      have hb : Sum.inr p∈B := Finset.mem_map.mpr ⟨p,Finset.mem_univ _,rfl⟩
      by_cases h : i=d <;> simp [hh,hb,h,label,Ne.symm]
  have dis : Disjoint A (if i=d then B else ∅) := by
    by_cases h : i=d
    · rw [if_pos h]
      apply Finset.disjoint_left.mpr
      intro p hp hp'
      obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨y,_,he⟩ := Finset.mem_map.mp hp'
      cases he
    · simp [h]
  rw [eq,Finset.card_union_of_disjoint dis]
  simp only [A,Finset.card_map,grid_fibre_card]
  by_cases h' : i=d <;> simp [h',B] <;> omega

private theorem large_deg {q m N k : ℕ} [NeZero m] (hm : k ≤ m) (d j : Column q) (hj : j≠d)
    (a : Large q m N) (ha : label d a≠j) :
    (neighbours (largeEdges (k:=k) d) (label d) a j).card=k := by
  classical
  let inl : Grid q m↪Large q m N := ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩
  cases a with
  | inl a =>
    have he : neighbours (largeEdges (k:=k) d) (label d) (.inl a) j =
        (neighbours (gridEdges q m k) Prod.fst a j).map inl := by
      ext b
      rw [nm,large_adj,Finset.mem_map]
      cases b with
      | inl b =>
        constructor
        · intro h
          exact ⟨b,nm.mpr h,rfl⟩
        · rintro ⟨t,ht,he⟩
          have hT : t=b := Sum.inl.inj he
          subst t
          exact nm.mp ht
      | inr b =>
        constructor
        · exact fun h => (hj h.1.symm).elim
        · rintro ⟨t,_,he⟩
          cases he
    rw [he,Finset.card_map,grid_degree hm a j ha]
  | inr a =>
    let f : Row m↪Large q m N := ⟨fun t => .inl (j,t),fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)⟩
    have he : neighbours (largeEdges (k:=k) d) (label d) (.inr a) j = (longRows k).map f := by
      ext b
      cases b with
      | inr b' =>
        rw [nm,large_adj,Finset.mem_map]
        constructor
        · exact fun h => h.2.elim
        · rintro ⟨t,_,h⟩
          cases h
      | inl b' =>
        rcases b' with ⟨i,s⟩
        rw [nm,large_adj,Finset.mem_map]
        change (i=j ∧ i≠d ∧ s∈longRows k) ↔ ∃ t∈longRows k,Sum.inl (j,t)=(Sum.inl (i,s):Large q m N)
        constructor
        · rintro ⟨rfl,_,h⟩
          exact ⟨s,h,rfl⟩
        · rintro ⟨t,ht,he⟩
          have hh := Sum.inl.inj he
          cases hh
          exact ⟨rfl,hj,ht⟩
    rw [he,Finset.card_map,long_card hm]

private theorem extend_cost {q m N k : ℕ} [NeZero m] (w : Large q m N → Column q) (d : Column q)
    (S : Finset (Large q m N×Large q m N))
    (hS : ∀ e∈S,e∈largeEdges (k:=k) d ∧ w e.1=w e.2 ∧ (∃ i,e.1=Sum.inr i ∨ e.2=Sum.inr i)) :
    clashes (w∘Sum.inl) (gridEdges q m k)+S.card ≤ clashes w (largeEdges (k:=k) d) := by
  classical
  let F := (gridEdges q m k).filter (fun e => w (.inl e.1)=w (.inl e.2))
  let f : (Grid q m×Grid q m)↪(Large q m N×Large q m N) :=
    ⟨ProdMap Sum.inl,fun x y h => Prod.ext (Sum.inl.inj (congrArg Prod.fst h)) (Sum.inl.inj (congrArg Prod.snd h))⟩
  have hs : F.map f ∪ S ⊆ (largeEdges (k:=k) d).filter (fun e => w e.1=w e.2) := by
    intro e he
    rcases Finset.mem_union.mp he with h|h
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp h
      rcases p with ⟨a,b⟩
      have hh : (a,b)∈F := hp
      obtain ⟨he,hw⟩ := Finset.mem_filter.mp hh
      exact Finset.mem_filter.mpr ⟨large_mem.mpr ⟨(gm.mp he).1,Or.inl he⟩,hw⟩
    · exact Finset.mem_filter.mpr ⟨(hS e h).1,(hS e h).2.1⟩
  have hd : Disjoint (F.map f) S := by
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    obtain ⟨⟨p,t⟩,_,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨i,hi|hi⟩ := (hS _ ha').2.2 <;> cases hi
  have hh := Finset.card_le_card hs
  rwa [Finset.card_union_of_disjoint hd,Finset.card_map] at hh

private theorem ext_errors {q m N k : ℕ} [NeZero m] (hm : k ≤ m)
    (w : Large q m N → Column q) (d : Column q) (g : Equiv.Perm (Column q))
    (i : Fin (N-m)) (hi : w (.inr i)≠g d) (s : ℕ) (hW : ∀ j, (Finset.univ.filter (fun t : Row m =>
      w (.inl (j,t))≠g j)).card ≤ s) :
    ∃ S : Finset (Large q m N×Large q m N), k-s≤S.card ∧
      ∀ e∈S,e∈largeEdges (k:=k) d ∧ w e.1=w e.2 ∧ (e.1=Sum.inr i ∨ e.2=Sum.inr i) := by
  classical
  let j := g.symm (w (.inr i))
  have hj : j≠d := fun e => hi ((g.apply_symm_apply _).symm.trans (congrArg g e))
  let T := longRows (m:=m) k
  let V := (Finset.univ : Finset (Row m)).filter (fun t => w (.inl (j,t))≠g j)
  let S := (T\V).image (fun t => orient (label d) (.inr i) (.inl (j,t)))
  have hInj : Function.Injective (fun t : Row m => orient (label d) (.inr i) (.inl (j,t))) := by
    intro x y h
    by_cases hD : d < j
    · have he : ((Sum.inl (j,x)) : Large q m N)=(Sum.inl (j,y)) := by
        simpa [orient,label,hD] using h
      exact congrArg Prod.snd (Sum.inl.inj he)
    · have he : ((Sum.inl (j,x)) : Large q m N)=(Sum.inl (j,y)) := by
        simpa [orient,label,hD] using h
      exact congrArg Prod.snd (Sum.inl.inj he)
  have hC : k-s≤S.card := by
    change k-s≤((T\V).image _).card
    rw [Finset.card_image_of_injective _ hInj]
    have h₁ := Finset.card_sdiff_add_card_inter T V
    have h₂ := Finset.card_le_card (Finset.inter_subset_right : T∩V⊆V)
    have h₃ : T.card=k := long_card hm
    have h₄ : V.card ≤ s := hW j
    omega
  refine ⟨S,hC,fun e he => ?_⟩
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨ht,ht'⟩ := Finset.mem_sdiff.mp ht
  have ht' : w (.inl (j,t))=g j := by simpa [V] using ht'
  have hw : w (.inl (j,t))=w (.inr i) := ht'.trans (g.apply_symm_apply _)
  rcases lt_or_gt_of_ne hj.symm with hD|hD
  · rw [orient,if_pos (show label d (.inr i) < label d (.inl (j,t)) from hD)]
    exact ⟨large_mem.mpr ⟨hD,hj,ht⟩,hw.symm,Or.inl rfl⟩
  · rw [orient,if_neg (show ¬label d (.inr i) < label d (.inl (j,t)) from hD.not_gt)]
    exact ⟨large_mem.mpr ⟨hD,hj,ht⟩,hw,Or.inr rfl⟩

private theorem extra_sets_disjoint {q m N : ℕ} {S T : Finset (Large q m N×Large q m N)}
    {d : Column q} {F : Finset (Large q m N×Large q m N)} (ho : orderedEdge (label d) F)
    {i j : Fin (N-m)} (h : i≠j)
    (hs : ∀ a∈S,a∈F ∧ (a.1=Sum.inr i ∨ a.2=Sum.inr i))
    (ht : ∀ a∈T,a∈F ∧ (a.1=Sum.inr j ∨ a.2=Sum.inr j)) :
    Disjoint S T := by
  apply Finset.disjoint_left.mpr
  intro a h₁ h₂
  have hl := ho a (hs _ h₁).1
  rcases (hs _ h₁).2 with hu|hu <;> rcases (ht _ h₂).2 with hv|hv
  · exact h (Sum.inr.inj (hu.symm.trans hv))
  · rw [hu,hv] at hl
    exact (lt_irrefl _) hl
  · rw [hu,hv] at hl
    exact (lt_irrefl _) hl
  · exact h (Sum.inr.inj (hu.symm.trans hv))

private theorem large_built {q m N k : ℕ} [NeZero m] (hq : 2≤q) (hk : 2≤k) (hm : k ≤ m)
    (hmN : m≤N) (d : Column q) :
    built (label (m:=m) (N:=N) d) k (largeEdges (k:=k) d) := by
  classical
  let F := largeEdges (m:=m) (N:=N) (k:=k) d
  let z := label (m:=m) (N:=N) d
  have ho : orderedEdge z F := fun p hp => (large_mem.mp hp).1
  have hs := equal_stable hq hk hm
  have hpair (i j : Column q) (hne : i≠j) (hj : j≠d) :
      (between F z i j).card=k*(fibre z i).card := by
    rw [pair_sums _ _ (clean_of_order ho) hne]
    calc
      _ = ∑ _a∈fibre z i,k := Finset.sum_congr rfl
        (fun a ha => large_deg hm d j hj a (fun e => hne ((fm.mp ha).symm.trans e)))
      _ = _ := by simp [mul_comm]
  have near (w : Large q m N → Column q) (hw : clashes w F ≤ k)
      (hx : clashes w F < k ∨ 3≤k) :
      planted z w ∨ (singleWrong z w ∧ k ≤ clashes w F) := by
    let W := w∘(Sum.inl : Grid q m→Large q m N)
    have hbase : clashes W (gridEdges q m k) ≤ clashes w F := by
      have h := extend_cost (k:=k) w d (∅ : Finset (Large q m N×Large q m N)) (by simp)
      simpa only [Finset.card_empty,add_zero] using h
    have hg := grid_near hq hk hm W (hbase.trans hw)
      (hx.elim (fun h => Or.inl (hbase.trans_lt h)) Or.inr)
    rcases hg with ⟨g,hg⟩|⟨⟨g,v,hv,hv'⟩,hvC⟩
    · have he (j : Column q) : (Finset.univ.filter (fun t : Row m=>w (.inl (j,t))≠g j)).card≤0 := by
        have h (t : Row m) : w (.inl (j,t))=g j := hg (j,t)
        simp [h]
      by_cases hex : ∃ i : Fin (N-m),w (.inr i)≠g d
      · obtain ⟨i,hi⟩ := hex
        obtain ⟨S,hS,hMem⟩ := ext_errors (k:=k) hm w d g i hi 0 he
        have hC := extend_cost (k:=k) w d S (fun e he => ⟨(hMem _ he).1,(hMem _ he).2.1,i,(hMem _ he).2.2⟩)
        change clashes W (gridEdges q m k)+S.card≤clashes w F at hC
        refine Or.inr ⟨⟨g,.inr i,hi,?_⟩,by omega⟩
        intro x hx
        cases x with
        | inl t => exact hg t
        | inr j =>
          by_contra hh
          have hj : i≠j := fun h => hx (congrArg Sum.inr h.symm)
          obtain ⟨T,hT,hTmem⟩ := ext_errors (k:=k) hm w d g j hh 0 he
          have hD := extra_sets_disjoint ho hj (fun e he => ⟨(hMem _ he).1,(hMem _ he).2.2⟩)
            (fun e he => ⟨(hTmem _ he).1,(hTmem _ he).2.2⟩)
          have hE := extend_cost (k:=k) w d (S∪T) (fun e he => by
            rcases Finset.mem_union.mp he with he|he
            · exact ⟨(hMem _ he).1,(hMem _ he).2.1,i,(hMem _ he).2.2⟩
            · exact ⟨(hTmem _ he).1,(hTmem _ he).2.1,j,(hTmem _ he).2.2⟩)
          rw [Finset.card_union_of_disjoint hD] at hE
          change clashes W (gridEdges q m k)+(S.card+T.card)≤clashes w F at hE
          omega
      · exact Or.inl ⟨g,fun a => by cases a with
           | inl t => exact hg t
           | inr j => exact Classical.byContradiction (fun h => hex ⟨j,h⟩)⟩
    · have he (j : Column q) : (Finset.univ.filter (fun t : Row m=>w (.inl (j,t))≠g j)).card≤1 := by
        refine Finset.card_le_one_iff.mpr (fun {a b} ha hb => ?_)
        have h₁ : (j,a)=v := Classical.byContradiction (fun h =>
          (Finset.mem_filter.mp ha).2 (hv' (j,a) h))
        have h₂ : (j,b)=v := Classical.byContradiction (fun h =>
          (Finset.mem_filter.mp hb).2 (hv' (j,b) h))
        exact congrArg Prod.snd (h₁.trans h₂.symm)
      refine Or.inr ⟨⟨g,.inl v,hv,?_⟩,hvC.trans hbase⟩
      intro a ha
      cases a with
      | inl t => exact hv' t (fun h => ha (congrArg Sum.inl h))
      | inr i =>
        by_contra hi
        obtain ⟨S,hS,hM⟩ := ext_errors (k:=k) hm w d g i hi 1 he
        have hL := extend_cost (k:=k) w d S (fun e he => ⟨(hM _ he).1,(hM _ he).2.1,i,(hM _ he).2.2⟩)
        change clashes W (gridEdges q m k)+S.card≤clashes w F at hL
        omega
  refine ⟨ho,?_,?_,?_⟩
  · intro i j h
    by_cases hj : j=d
    · have hi : i≠d := fun e => h (e.trans hj.symm)
      rw [between_sym, hpair j i h.symm hi]
      simp [z,large_fibre hmN,hi,hj,max_eq_right hmN]
    · rw [hpair i j h hj]
      have hm' : m≤(fibre z i).card := by
        change m≤(fibre (label d) i).card
        rw [large_fibre hmN]
        split <;> omega
      have hCard : (fibre z j).card=m := by simp [z,large_fibre hmN,hj]
      rw [hCard,max_eq_left hm']
  · intro w hw
    by_contra! h
    exact (near w h.le (Or.inl h)).elim hw (fun h' => (not_le_of_gt h) h'.2)
  · intro hk' w hw
    change clashes w F=k at hw
    rcases near w hw.le (Or.inr hk') with h|h
    · obtain ⟨g,hg⟩ := h
      have he : clashes w F=0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        have h := Finset.mem_filter.mp hp
        exact (ho p h.1).ne (g.injective ((hg p.1).symm.trans (h.2.trans (hg p.2))))
      omega
    · exact h.1

private theorem class_equiv {q : ℕ} {A B : Type} [Fintype A] [Fintype B] (z : A → Column q)
    (u : B → Column q) (h : ∀ i,(fibre z i).card=(fibre u i).card) :
    ∃ e : A ≃ B, ∀ a,u (e a)=z a := by
  classical
  have he (i : Column q) : Nonempty ({a // z a=i} ≃ {b // u b=i}) := by
    let f : {a // z a=i} ≃ ↥(fibre z i) := Equiv.subtypeEquivRight (fun a => fm.symm)
    let g : {b // u b=i} ≃ ↥(fibre u i) := Equiv.subtypeEquivRight (fun b => fm.symm)
    exact ⟨f.trans ((Finset.equivOfCardEq (h i)).trans g.symm)⟩
  let E (i : Column q) := Classical.choice (he i)
  let e := (Equiv.sigmaFiberEquiv z).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv u))
  exact ⟨e,fun a => (E (z a) ⟨a,rfl⟩).property⟩

private theorem transport_built {q : ℕ} {A B : Type} [Fintype A] [Fintype B] {z : A → Column q}
    {u : B → Column q} {k : ℕ} {F : Finset (A×A)} (h : built z k F)
    (he : ∀ i,(fibre z i).card=(fibre u i).card) :
    ∃ G : Finset (B×B), built u k G := by
  classical
  obtain ⟨e,hEq⟩ := class_equiv z u he
  have hl : u∘e=z := funext hEq
  have hi : Set.InjOn (ProdMap e) (F:Set (A×A)) := fun a _ b _ h =>
    Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))
  let G := F.image (ProdMap e)
  refine ⟨G,map_ordered e F u (hl.symm ▸ h.1),?_,?_,?_⟩
  · intro i j hij
    rw [map_between e F hi,hl,h.2.1 i j hij,he,he]
  · intro w hw
    rw [map_clashes e F hi]
    exact h.2.2.1 _ (fun hf => hw (pull_plant e.surjective u w (hl.symm ▸ hf)))
  · intro hk w hw
    rw [map_clashes e F hi] at hw
    exact pull_single e.surjective u w (hl.symm ▸ h.2.2.2 hk _ hw)

private theorem built_witness {q : ℕ} {A : Type} [Fintype A] {z : A → Column q} {k : ℕ}
    {F : Finset (A×A)} (hq : 2≤q) (hz : ∀ i,2 ≤ (fibre z i).card) (h : built z k F) :
    ∃ w,¬planted z w ∧ clashes w F=k := by
  classical
  let i : Column q := ⟨0,by omega⟩
  let j : Column q := ⟨1,by omega⟩
  have hne : i≠j := fun e => by have hh : (0:ℕ)=1 := congrArg Fin.val e; omega
  have hr (i j : Column q) (hne : i≠j) (hle : (fibre z j).card≤(fibre z i).card) :
      ∃ w,¬planted z w ∧ clashes w F=k := by
    have hp (a b : A) (h' : adjE F a b) : z a≠z b :=
      h'.elim (fun ha => (h.1 _ ha).ne) (fun hb => (h.1 _ hb).ne.symm)
    have hc := clean_of_order h.1
    have heq := h.2.1 i j hne
    rw [pair_sums F z hc hne,max_eq_left hle] at heq
    have deg (a : A) (ha : a∈fibre z i) : k≤(neighbours F z a j).card :=
      degree_lower hc hp hz k h.2.2.1 a j (fun e => hne ((fm.mp ha).symm.trans e))
    have h₁ : (fibre z i).Nonempty := Finset.card_pos.mp (by have := hz i; omega)
    obtain ⟨v,hv⟩ := h₁
    have hV : (neighbours F z v j).card=k := by
      by_contra hn
      have hl : k < (neighbours F z v j).card := lt_of_le_of_ne (deg v hv) (Ne.symm hn)
      have hh := Finset.sum_lt_sum (s:=fibre z i) (f:=fun _ => k)
        (g:=fun a => (neighbours F z a j).card) deg ⟨v,hv,hl⟩
      rw [heq] at hh
      simpa [mul_comm] using hh
    obtain ⟨w,hw,hw'⟩ := recolor hc hp hz v j (fun he => hne ((fm.mp hv).symm.trans he))
    exact ⟨w,hw,hw'.trans hV⟩
  exact (le_total (fibre z i).card (fibre z j).card).elim (hr j i hne.symm) (hr i j hne)

private theorem built_price {q : ℕ} {A : Type} [Fintype A] {z : A → Column q} {k : ℕ}
    {F : Finset (A×A)} (h : built z k F) : F.card=price z k := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  have hp (a b : A) (h' : adjE F a b) : z a≠z b :=
    h'.elim (fun ha => (h.1 _ ha).ne) (fun hb => (h.1 _ hb).ne.symm)
  unfold price
  rw [Finset.mul_sum,partition_edges F z hp]
  apply Finset.sum_congr rfl
  intro p _
  by_cases he : p.1 < p.2
  · simp only [if_pos he,h.2.1 _ _ he.ne]
  · simp only [if_neg he,Nat.mul_zero]

private def stable {n q : ℕ} (z : Fin n → Column q) (k : ℕ) (G : SimpleGraph (Fin n)) :=
  (∀ u v,G.Adj u v → z u≠z v) ∧ (∀ w,¬planted z w → k≤graphCost G w)

private noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  G.edgeFinset.card

private theorem main {n q m N k : ℕ} (hq : 2≤q) (hk : 2≤k) (hm : k ≤ m) (hmN : m ≤ N)
    (z : Fin n → Column q) (d : Column q)
    (h : ((fibre z d).card=N ∧ ∀ i,i≠d → (fibre z i).card=m) ∨
      ((fibre z d).card=m ∧ (∀ i,i≠d → (fibre z i).card=N) ∧ N ≤ m*(N/k))) :
    (∀ G,stable z k G → price z k ≤ edgeCount G) ∧
      ∃ G,stable z k G ∧ edgeCount G=price z k ∧
        (∃ w,¬planted z w ∧ graphCost G w=k) ∧
        (3≤k → ∀ w,graphCost G w=k → singleWrong z w) := by
  classical
  have hs (i : Column q) : 2≤(fibre z i).card := by
    rcases h with h|h
    · by_cases hi : i=d
      · subst i; rw [h.1]; omega
      · rw [h.2 i hi]; omega
    · by_cases hi : i=d
      · subst i; rw [h.1]; omega
      · rw [h.2.1 i hi]; omega
  constructor
  · intro G hG
    have he : edgeCount G=(orientGraph G).card := original_card G
    rw [he]
    exact universal_degree (clean_graph G) (fun a b ha => hG.1 a b ((original_adj _ _ _).mp ha))
      hs k (fun w hw => (hG.2 w hw).trans_eq (original_cost _ _).symm)
  have hb : ∃ F : Finset (Fin n×Fin n),built z k F := by
    rcases h with hp|hp
    · haveI : NeZero m := ⟨by omega⟩
      apply transport_built (large_built hq hk hm hmN d)
      intro i
      rw [large_fibre hmN]
      by_cases hi : i=d
      · simpa [hi] using hp.1.symm
      · simp [hi,hp.2 i hi]
    · haveI : NeZero N := ⟨by omega⟩
      obtain ⟨F,hF⟩ := small_built hq hk hm hmN hp.2.2 d
      apply transport_built hF
      intro i
      rw [small_fibre]
      by_cases hi : i=d
      · simpa [hi] using hp.1.symm
      · simp [hi,hp.2.1 i hi]
  obtain ⟨F,hF⟩ := hb
  let G := graphOf F (clean_of_order hF.1)
  have hc (w : Fin n → Column q) : graphCost G w=clashes w F := graph_cost _ _ _
  have hCard : edgeCount G=price z k := (edge_card F (clean_of_order hF.1)).trans (built_price hF)
  obtain ⟨w,hw,hCost⟩ := built_witness hq hs hF
  refine ⟨G,⟨?_,fun w hw => (hF.2.2.1 w hw).trans_eq (hc w).symm⟩,hCard,
    ⟨w,hw,(hc w).trans hCost⟩,fun hk w hw => hF.2.2.2 hk w ((hc w).symm.trans hw)⟩
  intro a b h
  exact (show adjE F a b from h).elim (fun ha => (hF.1 _ ha).ne) (fun ha => (hF.1 _ ha).ne.symm)

private noncomputable def publicSize {n q : ℕ} (z : Fin n → Column q) (i : Column q) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ((Finset.univ : Finset (Fin n)).filter (fun v => z v=i)).card

private theorem public_size {n q : ℕ} (z : Fin n → Column q) (i : Column q) :
    publicSize z i=(fibre z i).card := by
  unfold publicSize fibre
  congr 1
  ext a
  simp

private noncomputable def publicPrice {n q : ℕ} (z : Fin n → Column q) (k : ℕ) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  k*∑ ij : Column q×Column q, if ij.1 < ij.2 then max (publicSize z ij.1) (publicSize z ij.2) else 0

private theorem public_price {n q : ℕ} (z : Fin n → Column q) (k : ℕ) :
    publicPrice z k=price z k := by
  unfold publicPrice price
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.1 < i.2
  · simp only [if_pos hi,public_size]
  · simp only [if_neg hi]

end PEqualNP.Outside.L_lib_3323_aux

theorem PEqualNP.Outside.L_lib_3323 :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (n q m N k : Nat), 2 ≤ q → 2 ≤ k → k ≤ m → m ≤ N →
∀ (z : Fin n → Fin q) (d : Fin q),
  let a := fun i : Fin q => (Finset.univ.filter (fun v : Fin n => z v = i)).card
  ((a d = N ∧ ∀ i, i ≠ d → a i = m) ∨
   (a d = m ∧ (∀ i, i ≠ d → a i = N) ∧ N ≤ m*(N/k))) →
  let price := k * (Finset.univ : Finset (Fin q × Fin q)).sum (fun ij =>
    if ij.1 < ij.2 then max (a ij.1) (a ij.2) else 0)
  let V := Fin n
  let C := Fin q
  let cost := fun (G : SimpleGraph V) (w : V → C) =>
    ((Finset.univ : Finset (V × V)).filter (fun uv =>
      uv.1 < uv.2 ∧ G.Adj uv.1 uv.2 ∧ w uv.1 = w uv.2)).card
  let planted := fun (w : V → C) => ∃ g : Equiv.Perm C, ∀ v, w v = g (z v)
  let stable := fun (G : SimpleGraph V) =>
    (∀ u v, G.Adj u v → z u ≠ z v) ∧ (∀ w, ¬ planted w → k ≤ cost G w)
  (∀ H : SimpleGraph V, stable H → price ≤ H.edgeFinset.card) ∧
  ∃ G : SimpleGraph V, stable G ∧ G.edgeFinset.card = price ∧
    (∃ w, ¬ planted w ∧ cost G w = k) ∧
    (3 ≤ k → ∀ w, cost G w = k → ∃ (g : Equiv.Perm C) (v : V),
      w v ≠ g (z v) ∧ ∀ u : V, u ≠ v → w u = g (z u)) := by
  dsimp only
  intro n q m N k hq hk hm hN z d h
  change ((L_lib_3323_aux.publicSize z d=N ∧ ∀ i,i≠d → L_lib_3323_aux.publicSize z i=m) ∨
    (L_lib_3323_aux.publicSize z d=m ∧ (∀ i,i≠d → L_lib_3323_aux.publicSize z i=N) ∧ N ≤ m*(N/k))) at h
  simp only [L_lib_3323_aux.public_size] at h
  change (∀ H,L_lib_3323_aux.stable z k H → L_lib_3323_aux.publicPrice z k≤L_lib_3323_aux.edgeCount H) ∧
    ∃ G,L_lib_3323_aux.stable z k G ∧ L_lib_3323_aux.edgeCount G=L_lib_3323_aux.publicPrice z k ∧
      (∃ w,¬L_lib_3323_aux.planted z w ∧ L_lib_3323_aux.graphCost G w=k) ∧
      (3≤k → ∀ w,L_lib_3323_aux.graphCost G w=k → L_lib_3323_aux.singleWrong z w)
  rw [L_lib_3323_aux.public_price]
  exact L_lib_3323_aux.main hq hk hm hN z d h
