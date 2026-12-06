import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1906_aux
namespace RectBank

open Finset Function

abbrev Perm (m : ℕ) := Equiv.Perm (Fin m)
abbrev Rect (m : ℕ) := Finset (Fin m) × Finset (Fin m)

noncomputable def raw {m : ℕ} (p : Perm m) (r : Rect m) : ℕ := by
  classical
  exact (univ.filter (fun z : Fin m → Bool => ∀ i,
    (i ∈ r.1 ∨ p i ∈ r.2) → z i=true)).card

noncomputable def dist {m q : ℕ} (bank : Fin q → Rect m) (p r : Perm m) : ℕ := by
  classical
  exact (univ.filter fun i => raw p (bank i) ≠ raw r (bank i)).card

abbrev Hits {m : ℕ} (p : Perm m) (r : Rect m) :=
  r.1.filter (fun i => p i∈r.2)

theorem raw_count {m : ℕ} (p : Perm m) (r : Rect m) :
    raw p r = 2^(m-(r.1 ∪ univ.filter (fun i => p i∈r.2)).card) := by
  classical
  let S := r.1 ∪ univ.filter (fun i => p i∈r.2)
  let C := univ \ S
  let G := (univ : Finset (Fin m → Bool)).filter (fun z => ∀ i, (i∈r.1 ∨ p i∈r.2) → z i=true)
  have all (i : Fin m) : i ∈ S ↔ i∈r.1 ∨ p i∈r.2 := by simp [S]
  let e : (↥G) ≃ (↥C → Bool) :=
   { toFun := fun (f : ↥G) (i : ↥C) => f.val i.val
     invFun := fun f => ⟨fun i => if hi : i∈C then f ⟨i,hi⟩ else true,by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      intro i hi
      exact dif_neg (by simp [C,all,hi])⟩
     left_inv := by
      intro f
      apply Subtype.ext
      funext i
      by_cases hi : i∈C
      · simp [hi]
      · have he : i∈S := by simpa [C] using hi
        simp [hi,(mem_filter.mp f.property).2 i (all i |>.mp he)]
     right_inv := by intro f; funext i; dsimp; rw [if_pos i.property] }
  have h := Fintype.card_congr e
  change G.card = 2^(m-S.card)
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at h
  simpa [C,card_sdiff_of_subset (subset_univ S)] using h

theorem card_preimage {m : ℕ} (p : Perm m) (B : Finset (Fin m)) :
    (univ.filter (fun i => p i∈B)).card=B.card := by
  apply card_bij (fun i _ => p i)
  · intro i hi
    exact (mem_filter.mp hi).2
  · intro i _ j _ e
    exact p.injective e
  · intro j hj
    exact ⟨p.symm j,by simpa using hj,p.apply_symm_apply j⟩

theorem differs {m : ℕ} (p r : Perm m) (R : Rect m) :
    raw p R≠raw r R ↔ (Hits p R).card ≠ (Hits r R).card := by
  classical
  let P := univ.filter (fun i => p i∈R.2)
  let Q := univ.filter (fun i => r i∈R.2)
  have ep : Hits p R = R.1 ∩ P := by ext i; simp [P]
  have eq : Hits r R = R.1 ∩ Q := by ext i; simp [Q]
  rw [raw_count,raw_count,ep,eq]
  change 2^(m-(R.1 ∪ P).card) ≠ 2^(m-(R.1 ∪ Q).card) ↔ (R.1 ∩ P).card ≠ (R.1 ∩ Q).card
  have hp := card_union_add_card_inter R.1 P
  have hq := card_union_add_card_inter R.1 Q
  have ap := card_le_univ (R.1 ∪ P)
  have aq := card_le_univ (R.1 ∪ Q)
  simp only [Fintype.card_fin] at ap aq
  rw [card_preimage] at hp hq
  have h : Injective (fun n : ℕ => 2^n) := (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective
  constructor
  · intro H hn
    apply H
    congr 1
    omega
  · intro H hn
    have e := h hn
    apply H
    omega

theorem hit_add {m : ℕ} (p : Perm m) (R : Rect m) :
    ((Hits p R).card : ℤ) =
      ∑ i : Fin m, if i∈R.1 ∧ p i∈R.2 then 1 else 0 := by
  classical
  rw [show Hits p R = univ.filter (fun i => i∈R.1 ∧ p i∈R.2) by ext i; simp]
  simp [Finset.sum_boole]

theorem signed_change {m : ℕ} (p r : Perm m) (R : Rect m) :
    ((Hits p R).card : ℤ) - ((Hits r R).card : ℤ) =
      ∑ i : Fin m, (if i∈R.1 then 1 else 0) *
        ((if p i∈R.2 then 1 else 0) - (if r i∈R.2 then 1 else 0)) := by
  rw [hit_add,hit_add,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i∈R.1 <;> simp [h]

def flip {m : ℕ} (R : Rect m) (i : Fin m) : Rect m :=
  ((if i∈R.1 then R.1.erase i else insert i R.1),R.2)

theorem flip_same {m : ℕ} (R : Rect m) (i j : Fin m) (h : j≠i) :
    j ∈ (flip R i).1 ↔ j ∈ R.1 := by
  by_cases hi : i∈R.1 <;> simp [flip,hi,h]

theorem flip_own {m : ℕ} (R : Rect m) (i : Fin m) : i ∈ (flip R i).1 ↔ i ∉ R.1 := by
  by_cases hi : i∈R.1 <;> simp [flip,hi]

theorem flip_inv {m : ℕ} (R : Rect m) (i : Fin m) : flip (flip R i) i=R := by
  apply Prod.ext
  · ext a
    by_cases h : a=i
    · subst a
      rw [flip_own,flip_own]
      simp
    · rw [flip_same _ _ _ h,flip_same _ _ _ h]
  · rfl

theorem separated_fibers {A : Type*} [Fintype A] [DecidableEq A] (f : A → A)
    (invo : Involutive f) (S : Finset A) (disjoint : ∀ a∈S, f a∉S) :
    2*S.card ≤ Fintype.card A := by
  have dis : Disjoint S (S.image f) := disjoint_left.mpr (by
    intro a H ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact disjoint b hb H)
  have h := card_le_univ (S ∪ S.image f)
  rw [card_union_of_disjoint dis,card_image_of_injective _ invo.injective] at h
  omega

theorem anti {m : ℕ} (p r : Perm m) (h : p≠r) :
    4 * ((univ : Finset (Rect m)).filter (fun R => raw p R≠raw r R)).card ≥ Fintype.card (Rect m) := by
  classical
  have ex : ∃ i : Fin m, p i≠r i := by
    by_contra! hh
    exact h (Equiv.ext hh)
  obtain ⟨i,hi⟩ := ex
  let B := (univ : Finset (Finset (Fin m))).filter
    (fun T => (p i∈T ∧ r i∉T) ∨ (r i∈T ∧ p i∉T))
  let S (T : Finset (Fin m)) := (univ : Finset (Finset (Fin m))).filter
    (fun X => raw p (X,T) ≠ raw r (X,T))
  let flipAt (i : Fin m) (X : Finset (Fin m)) := (flip (X,∅) i).1
  have inv (i : Fin m) : Involutive (flipAt i) := fun X => congrArg Prod.fst (flip_inv (X,∅) i)
  have bsize : Fintype.card (Finset (Fin m)) ≤ 2*B.card := by
    have alt (T : Finset (Fin m)) : T∉B → flipAt (p i) T∈B := by
      intro hn
      have a : p i ∈ flipAt (p i) T ↔ p i∉T := flip_own (T,∅) _
      have b : r i ∈ flipAt (p i) T ↔ r i∈T := flip_same (T,∅) _ _ hi.symm
      simp only [B,mem_filter,mem_univ,true_and] at hn ⊢
      rw [a,b]
      tauto
    have c : (univ : Finset (Finset (Fin m))) ⊆ B ∪ B.image (flipAt (p i)) := by
      intro T _
      by_cases hT : T∈B
      · exact mem_union_left _ hT
      · apply mem_union_right
        exact mem_image.mpr ⟨flipAt (p i) T,alt T hT,inv _ _⟩
    have d := card_le_card c
    rw [card_univ] at d
    have cc := card_union_le B (B.image (flipAt (p i)))
    rw [card_image_of_injective _ (inv _).injective] at cc
    omega
  have ssize (T : Finset (Fin m)) (hT : T∈B) : Fintype.card (Finset (Fin m)) ≤ 2*(S T).card := by
    have ht : (p i∈T ∧ r i∉T) ∨ (r i∈T ∧ p i∉T) := (mem_filter.mp hT).2
    have alt (X : Finset (Fin m)) : X∉S T → flipAt i X∈S T := by
      intro sx
      have hn : ¬ ((Hits p (X,T)).card ≠ (Hits r (X,T)).card) := by
        intro h
        exact sx (mem_filter.mpr ⟨mem_univ _,(differs p r (X,T)).mpr h⟩)
      have A : ((Hits p (X,T)).card : ℤ) - ((Hits r (X,T)).card : ℤ)=0 :=
        sub_eq_zero.mpr (by exact_mod_cast not_ne_iff.mp hn)
      rw [signed_change] at A
      let Y := flipAt i X
      have eq : ((Hits p (Y,T)).card : ℤ) - ((Hits r (Y,T)).card : ℤ) ≠ 0 := by
        rw [signed_change]
        let t (j : Fin m) : ℤ := (if p j∈T then 1 else 0) - (if r j∈T then 1 else 0)
        let f (U : Finset (Fin m)) (j : Fin m) : ℤ := (if j∈U then 1 else 0) * t j
        change ∑ j : Fin m, f X j=0 at A
        change (∑ j : Fin m, f Y j)≠0
        have F (j : Fin m) (j' : j≠i) : f X j=f Y j := by
          unfold f
          exact congrArg (· * t j) (if_congr (flip_same (X,∅) i j j').symm rfl rfl)
        have ase : (∑ j : Fin m, f Y j) = f Y i - f X i := by
          calc
            _ = (∑ j : Fin m, f X j) + (f Y i - f X i) := by
              have h₁ := sum_erase_add (univ : Finset (Fin m)) (f Y) (mem_univ i)
              have h₂ := sum_erase_add (univ : Finset (Fin m)) (f X) (mem_univ i)
              have H : ∑ j ∈ univ.erase i, f X j = ∑ j ∈ univ.erase i, f Y j :=
                sum_congr rfl (fun j hj => F j (mem_erase.mp hj).1)
              omega
            _ = _ := by rw [A,zero_add]
        rw [ase]
        have hown : i∈Y ↔ i∉X := flip_own (X,∅) i
        by_cases ix : i∈X
        · have iy : i∉Y := fun z => hown.mp z ix
          rcases ht with h|h <;> norm_num [f,t,ix,iy,h.1,h.2]
        · have iy : i∈Y := hown.mpr ix
          rcases ht with h|h <;> norm_num [f,t,ix,iy,h.1,h.2]
      exact mem_filter.mpr ⟨mem_univ _,(differs p r _).mpr (fun h => eq (by rw [h,sub_self]))⟩
    have c : (univ : Finset (Finset (Fin m))) ⊆ S T ∪ (S T).image (flipAt i) := by
      intro X _
      by_cases hX : X∈S T
      · exact mem_union_left _ hX
      · apply mem_union_right
        exact mem_image.mpr ⟨flipAt i X,alt X hX,inv _ _⟩
    have d := card_le_card c
    rw [card_univ] at d
    have cc := card_union_le (S T) ((S T).image (flipAt i))
    rw [card_image_of_injective _ (inv _).injective] at cc
    omega
  let Good := ((univ : Finset (Rect m)).filter (fun R => raw p R≠raw r R))
  let V := Fintype.card (Finset (Fin m))
  have fibre : Good.card = ∑ T : Finset (Fin m), (S T).card := by
    let E (T : Finset (Fin m)) := (S T).image (fun X => (X,T))
    have he : Good = univ.biUnion E := by
      ext R
      rcases R with ⟨X,T⟩
      simp [Good,E,S,mem_biUnion,mem_image]
    rw [he,card_biUnion]
    · apply sum_congr rfl
      intro T _
      exact card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)
    · intro X _ Y _ hxy
      apply disjoint_left.mpr
      intro R h₁ h₂
      obtain ⟨U,_,e⟩ := mem_image.mp h₁
      obtain ⟨W,_,e'⟩ := mem_image.mp h₂
      exact hxy (congrArg Prod.snd (e.trans e'.symm))
  have le : B.card*V ≤ 2*Good.card := by
    calc
      _ = ∑ T ∈ B, V := by simp
      _ ≤ ∑ T ∈ B, 2*(S T).card := sum_le_sum (fun T hT => ssize T hT)
      _ ≤ ∑ T : Finset (Fin m), 2*(S T).card := sum_le_sum_of_subset (subset_univ B)
      _ = _ := by rw [← mul_sum,← fibre]
  rw [Fintype.card_prod]
  change V*V ≤ 4*Good.card
  change V ≤ 2*B.card at bsize
  have hh := Nat.mul_le_mul_right V bsize
  rw [mul_assoc] at hh
  omega

abbrev Two (m : ℕ) := {U : Finset (Fin m) // U.card=2}
abbrev Samples (m : ℕ) := Two m × Perm m

theorem mem_2 {m : ℕ} (U : Two m) : ∃ a b : Fin m, a≠b ∧ U.val={a,b} := by
  exact card_eq_two.mp U.property

noncomputable def swapped {m : ℕ} (U : Two m) : Perm m :=
  Equiv.swap (Classical.choose (mem_2 U)) (Classical.choose (Classical.choose_spec (mem_2 U)))

theorem swapped_pair {m : ℕ} (U : Two m) :
    ∃ a b : Fin m, a≠b ∧ U.val={a,b} ∧ swapped U=Equiv.swap a b := by
  exact ⟨_,_,(Classical.choose_spec (Classical.choose_spec (mem_2 U))).1,
    (Classical.choose_spec (Classical.choose_spec (mem_2 U))).2,rfl⟩

def crossing {m : ℕ} (U : Two m) (A : Finset (Fin m)) : Prop := (U.val ∩ A).card=1

instance {m : ℕ} (U : Two m) (A : Finset (Fin m)) : Decidable (crossing U A) :=
  inferInstanceAs (Decidable (_ = _))

theorem cross_pair {m : ℕ} {a b : Fin m} (ab : a≠b) (A : Finset (Fin m)) :
    (({a,b} : Finset (Fin m)) ∩ A).card=1 ↔ (a∈A ∧ b∉A) ∨ (b∈A ∧ a∉A) := by
  by_cases ha : a∈A <;> by_cases hb : b∈A <;>
    simp [insert_inter,ha,hb,ab]

def twoImage {m : ℕ} (U : Two m) (p : Perm m) : Two m :=
  ⟨U.val.image p, card_image_of_injective _ p.injective |>.trans U.property⟩

theorem swap_diff {m : ℕ} (U : Two m) (p : Perm m) (R : Rect m) :
    raw p R ≠ raw ((swapped U).trans p) R ↔ crossing U R.1 ∧ crossing (twoImage U p) R.2 := by
  classical
  obtain ⟨a,b,ab,hu,hq⟩ := swapped_pair U
  let r := (Equiv.swap a b).trans p
  rw [hq,differs]
  have CC : ((Hits p R).card : ℤ) - ((Hits r R).card : ℤ) =
      (if a∈R.1 then 1 else 0)*((if p a∈R.2 then 1 else 0)-(if p b∈R.2 then 1 else 0)) +
      (if b∈R.1 then 1 else 0)*((if p b∈R.2 then 1 else 0)-(if p a∈R.2 then 1 else 0)) := by
    rw [signed_change]
    let f (i : Fin m) : ℤ := (if i∈R.1 then 1 else 0) *
      ((if p i∈R.2 then 1 else 0)-(if r i∈R.2 then 1 else 0))
    have atA : f a = (if a∈R.1 then 1 else 0)*((if p a∈R.2 then 1 else 0)-(if p b∈R.2 then 1 else 0)) := by
      simp [f,r,Equiv.swap_apply_left]
    have atB : f b = (if b∈R.1 then 1 else 0)*((if p b∈R.2 then 1 else 0)-(if p a∈R.2 then 1 else 0)) := by
      simp [f,r,Equiv.swap_apply_right]
    change ∑ i, f i = _
    rw [← atA,← atB]
    rw [← sum_erase_add (univ : Finset (Fin m)) f (mem_univ a),
      ← sum_erase_add ((univ : Finset (Fin m)).erase a) f (show b ∈ univ.erase a by simp [ab.symm])]
    have zero : (∑ x ∈ (univ.erase a).erase b, f x) = 0 := by
      apply sum_eq_zero
      intro x hx
      have h₁ := (mem_erase.mp hx).1
      have h₂ := (mem_erase.mp (mem_erase.mp hx).2).1
      simp [f,r,Equiv.swap_apply_of_ne_of_ne h₂ h₁]
    rw [zero]
    ring
  change (Hits p R).card ≠ (Hits r R).card ↔ _
  have cast : (Hits p R).card ≠ (Hits r R).card ↔
      ((Hits p R).card : ℤ) - (Hits r R).card ≠ 0 := by
    rw [sub_ne_zero]
    exact not_congr Int.natCast_inj.symm
  have e : (twoImage U p).val = {p a,p b} := by simp [twoImage,hu]
  rw [cast,CC]
  unfold crossing
  rw [hu,e,cross_pair ab,cross_pair (fun e => ab (p.injective e))]
  by_cases ha : a∈R.1 <;> by_cases hb : b∈R.1 <;>
    by_cases hp : p a∈R.2 <;> by_cases hr : p b∈R.2 <;> norm_num [ha,hb,hp,hr]

theorem card_two (m : ℕ) : Fintype.card (Two m) = m.choose 2 := by
  classical
  let E := (univ : Finset (Fin m)).powersetCard 2
  have e : Two m ≃ E := Equiv.subtypeEquivRight (fun _ => by simp [E])
  rw [Fintype.card_congr e,Fintype.card_coe]
  simp [E,card_powersetCard]

noncomputable def XCross {m : ℕ} (A : Finset (Fin m)) := (univ : Finset (Two m)).filter (fun U => crossing U A)

theorem cross_card {m : ℕ} (A : Finset (Fin m)) :
    (XCross A).card=A.card*(m-A.card) := by
  classical
  let AC := (univ : Finset (Fin m)) \ A
  let P := A ×ˢ AC
  let e (x : P) : Two m :=
    ⟨{x.val.1,x.val.2},card_eq_two.mpr ⟨_,_,by
      intro he
      have a := (mem_product.mp x.property).1
      have b := (mem_sdiff.mp (mem_product.mp x.property).2).2
      exact b (he ▸ a),rfl⟩⟩
  have eq : Fintype.card P=(XCross A).card := by
    have im : (univ : Finset P).image e=XCross A := by
      ext U
      constructor
      · rintro h
        obtain ⟨x,_,rfl⟩ := mem_image.mp h
        have h₁ := (mem_product.mp x.property).1
        have h₂ := (mem_sdiff.mp (mem_product.mp x.property).2).2
        have ne : x.val.1 ≠ x.val.2 := fun h => h₂ (h ▸ h₁)
        exact mem_filter.mpr ⟨mem_univ _,(cross_pair ne A).mpr (.inl ⟨h₁,h₂⟩)⟩
      · intro h
        obtain ⟨a,b,ab,hab⟩ := mem_2 U
        have ch := (mem_filter.mp h).2
        unfold crossing at ch
        rw [hab,cross_pair ab] at ch
        rcases ch with ⟨ha,hb⟩|⟨hb,ha⟩
        · exact mem_image.mpr ⟨⟨(a,b),mem_product.mpr ⟨ha,mem_sdiff.mpr ⟨mem_univ _,hb⟩⟩⟩,
            mem_univ _,Subtype.ext hab.symm⟩
        · exact mem_image.mpr ⟨⟨(b,a),mem_product.mpr ⟨hb,mem_sdiff.mpr ⟨mem_univ _,ha⟩⟩⟩,
            mem_univ _,Subtype.ext ((pair_comm _ _).trans hab.symm)⟩
    have inj : Injective e := by
      intro x y h
      obtain ⟨hx,hx'⟩ := mem_product.mp x.property
      obtain ⟨hy,hy'⟩ := mem_product.mp y.property
      have hf : ({x.val.1,x.val.2} : Finset (Fin m))={y.val.1,y.val.2} := congrArg Subtype.val h
      have H : x.val.1=y.val.1 := by
        have hv : x.val.1∈({y.val.1,y.val.2} : Finset (Fin m)) := hf ▸ mem_insert_self _ _
        rcases mem_insert.mp hv with e|e
        · exact e
        · exact ((mem_sdiff.mp hy').2 (mem_singleton.mp e ▸ hx)).elim
      have h' : x.val.2=y.val.2 := by
        have hv : x.val.2 ∈ ({y.val.1,y.val.2} : Finset (Fin m)) := hf ▸ (by simp)
        rcases mem_insert.mp hv with e|e
        · exact ((mem_sdiff.mp hx').2 (e.symm ▸ hy)).elim
        · exact mem_singleton.mp e
      exact Subtype.ext (Prod.ext H h')
    rw [← im,card_image_of_injective _ inj,card_univ]
  rw [← eq,Fintype.card_coe,card_product,card_sdiff_of_subset (subset_univ A),card_univ,Fintype.card_fin]

theorem two_transport {m : ℕ} (X Y : Two m) : ∃ p : Perm m, twoImage X p=Y := by
  classical
  obtain ⟨a,b,ab,hx⟩ := mem_2 X
  obtain ⟨c,d,cd,hy⟩ := mem_2 Y
  let e := Equiv.swap a c
  let f := Equiv.swap (e b) d
  let p := e.trans f
  have ec : e a=c := Equiv.swap_apply_left _ _
  have ebc : e b ≠ c := fun h => ab (e.injective (ec.trans h.symm))
  have pa : p a=c := by
    change f (e a)=c
    rw [ec]
    exact Equiv.swap_apply_of_ne_of_ne ebc.symm cd
  have pb : p b=d := Equiv.swap_apply_left _ _
  refine ⟨p,Subtype.ext ?_⟩
  change X.val.image p=Y.val
  simp [hx,hy,pa,pb]

theorem image_comp {m : ℕ} (X : Two m) (p r : Perm m) :
    twoImage (twoImage X p) r=twoImage X (p.trans r) := by
  apply Subtype.ext
  simp [twoImage,image_image,Function.comp_def]

noncomputable def fibre {m : ℕ} (X Y : Two m) : Finset (Perm m) :=
  univ.filter (fun p => twoImage X p=Y)

theorem fibre_const {m : ℕ} (X Y Z : Two m) : (fibre X Y).card=(fibre X Z).card := by
  classical
  obtain ⟨p,hp⟩ := two_transport Y Z
  apply card_bij (fun r _ => r.trans p)
  · intro r hr
    have ef := (mem_filter.mp hr).2
    exact mem_filter.mpr ⟨mem_univ _,by rw [← image_comp,ef,hp]⟩
  · intro r _ s _ eq
    apply Equiv.ext
    intro a
    exact p.injective (congrArg (fun w : Perm m => w a) eq)
  · intro r hr
    have ef := (mem_filter.mp hr).2
    refine ⟨r.trans p.symm,mem_filter.mpr ⟨mem_univ _,?_⟩,by ext a; simp⟩
    rw [← image_comp,ef,← hp,image_comp]
    apply Subtype.ext
    change Y.val.image (p.trans p.symm) = Y.val
    simp

theorem fibre_fill {m : ℕ} (X Y : Two m) :
    Fintype.card (Perm m) = (m.choose 2)*(fibre X Y).card := by
  classical
  have h : (univ : Finset (Perm m)) = (univ : Finset (Two m)).biUnion (fibre X) := by
    ext p
    exact ⟨fun _ => mem_biUnion.mpr ⟨twoImage X p,mem_univ _,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩,
      fun _ => mem_univ _⟩
  rw [← card_univ,h,card_biUnion]
  · simp_rw [fibre_const X _ Y]
    rw [sum_const,nsmul_eq_mul,card_univ,card_two]
    rfl
  · intro A _ B _ hAB
    apply disjoint_left.mpr
    intro p ha hb
    exact hAB ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)

theorem row_changes {m : ℕ} (R : Rect m) (hm : 2 ≤ m) :
    ((univ : Finset (Samples m)).filter (fun x => raw x.2 R ≠ raw ((swapped x.1).trans x.2) R)).card *
        (m.choose 2)^2 ≤ Fintype.card (Samples m) * ((m/2)*((m+1)/2))^2 := by
  classical
  obtain ⟨X,_,hX⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m))) (n := 2) (by simpa using hm)
  let X₂ : Two m := ⟨X,hX⟩
  let L := (fibre X₂ X₂).card
  have same (U W : Two m) : (fibre U W).card=L := by
    have A := fibre_fill U W
    have B := fibre_fill X₂ X₂
    exact Nat.eq_of_mul_eq_mul_left (Nat.choose_pos hm) (A.symm.trans B)
  let Good (U : Two m) := (XCross R.2).biUnion (fibre U)
  have gb (U : Two m) : (Good U).card=(XCross R.2).card*L := by
    unfold Good
    rw [card_biUnion]
    · simp [same,nsmul_eq_mul]
    · intro A _ B _ hAB
      exact disjoint_left.mpr (fun p hp hq =>
        hAB ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2))
  have gm (U : Two m) (p : Perm m) : p∈Good U ↔ crossing (twoImage U p) R.2 := by
    simp [Good,mem_biUnion,XCross,fibre]
  let Cut := (univ : Finset (Samples m)).filter (fun x => raw x.2 R ≠ raw ((swapped x.1).trans x.2) R)
  have eq : Cut.card=(XCross R.1).card*(XCross R.2).card*L := by
    let G (U : Two m) := (Good U).image (fun p => (U,p))
    have ei : Cut=(XCross R.1).biUnion G := by
      ext x
      rcases x with ⟨U,p⟩
      simp only [Cut,mem_filter,mem_univ,true_and,swap_diff,mem_biUnion,G,mem_image,Prod.mk.injEq]
      constructor
      · rintro ⟨a,b⟩
        exact ⟨U,mem_filter.mpr ⟨mem_univ _,a⟩,p,(gm U p).mpr b,rfl,rfl⟩
      · rintro ⟨V,hV,p',hp,rfl,rfl⟩
        exact ⟨(mem_filter.mp hV).2,(gm V p').mp hp⟩
    rw [ei,card_biUnion]
    · have ca (U : Two m) : (G U).card=(Good U).card :=
        card_image_of_injective (Good U) (f := fun p => (U,p)) (fun _ _ h => congrArg Prod.snd h)
      simp_rw [ca,gb]
      rw [sum_const,nsmul_eq_mul,mul_assoc]
      rfl
    · intro a _ b _ ne
      exact disjoint_left.mpr (fun x h₁ h₂ => by
        obtain ⟨p,_,e⟩ := mem_image.mp h₁
        obtain ⟨q,_,e'⟩ := mem_image.mp h₂
        exact ne (congrArg Prod.fst (e.trans e'.symm)))
  have B (A : Finset (Fin m)) : (XCross A).card ≤ (m/2)*((m+1)/2) := by
    rw [cross_card]
    have le : A.card ≤ m := by simpa using card_le_univ A
    have p : m/2+(m+1)/2 = m := by omega
    by_cases h : A.card ≤ m/2
    · have e : (m-A.card) = (m+1)/2+(m/2-A.card) := by omega
      have b : A.card ≤ (m+1)/2 := by omega
      have d : m/2 = A.card+(m/2-A.card) := by omega
      conv_rhs => rw [d,add_mul]
      rw [e,mul_add]
      exact Nat.add_le_add_left (by
        rw [mul_comm ((m/2)-A.card)]
        exact Nat.mul_le_mul_right _ b) _
    · have e : A.card = m/2 + (A.card-m/2) := by omega
      have b : m-A.card ≤ m/2 := by omega
      have d : (m+1)/2 = (m-A.card)+(A.card-m/2) := by omega
      conv_rhs => rw [d,mul_add]
      nth_rw 1 [e]
      rw [add_mul]
      exact Nat.add_le_add_left (by
        rw [mul_comm (A.card-m/2)]
        exact Nat.mul_le_mul_right _ b) _
  have J : (XCross R.1).card*(XCross R.2).card ≤ ((m/2)*((m+1)/2))^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (B _) (B _)
  change Cut.card * _ ≤ _
  have all : Fintype.card (Samples m) = (m.choose 2)^2*L := by
    rw [Fintype.card_prod,card_two,fibre_fill X₂ X₂,pow_two,mul_assoc]
  rw [eq,all]
  calc
    _ ≤ (((m/2)*((m+1)/2))^2*L)*(m.choose 2)^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right L J)
    _ = _ := by ring

theorem upper {m : ℕ} (hm : 2 ≤ m) (q : ℕ) (bank : Fin q → Rect m) :
    ∃ (π : Perm m) (a b : Fin m), a≠b ∧
      dist bank π ((Equiv.swap a b).trans π)*(m.choose 2)^2 ≤
        q*((m/2)*((m+1)/2))^2 := by
  classical
  let D (u : Samples m) := dist bank u.2 ((swapped u.1).trans u.2)
  let B := ((m/2)*((m+1)/2))^2
  have fact : 0 < Fintype.card (Samples m) := by
    rw [Fintype.card_prod,card_two,Fintype.card_perm,Fintype.card_fin]
    exact Nat.mul_pos (Nat.choose_pos hm) (Nat.factorial_pos _)
  have sums :
      (∑ u : Samples m, D u)*(m.choose 2)^2 ≤ q*B*Fintype.card (Samples m) := by
    have h : (∑ u : Samples m, D u) =
        ∑ j : Fin q, ((univ : Finset (Samples m)).filter
          (fun u => raw u.2 (bank j) ≠ raw ((swapped u.1).trans u.2) (bank j))).card := by
      let F (u : Samples m) (j : Fin q) : ℕ :=
        if raw u.2 (bank j) ≠ raw ((swapped u.1).trans u.2) (bank j) then 1 else 0
      have A (u : Samples m) : D u = ∑ j : Fin q, F u j := by
        simpa only [D,F,dist,Nat.cast_id] using
          (sum_boole (R := ℕ) (fun j : Fin q => raw u.2 (bank j) ≠
            raw ((swapped u.1).trans u.2) (bank j)) univ).symm
      simp_rw [A]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      simpa only [F,Nat.cast_id] using (sum_boole (R := ℕ) (fun u : Samples m =>
        raw u.2 (bank j) ≠ raw ((swapped u.1).trans u.2) (bank j)) univ)
    rw [h,sum_mul]
    calc
      _ ≤ ∑ _ : Fin q, Fintype.card (Samples m)*B := sum_le_sum (fun j _ => row_changes (bank j) hm)
      _ = _ := by simp [nsmul_eq_mul]; ring
  have E : ∃ u : Samples m, D u*(m.choose 2)^2 ≤ q*B := by
    by_contra! he
    have pos : (univ : Finset (Samples m)).Nonempty := card_pos.mp (by rwa [card_univ])
    have h := sum_lt_sum_of_nonempty pos (fun u _ => he u)
    simp only [sum_const,nsmul_eq_mul,card_univ,← sum_mul] at h
    change Fintype.card (Samples m) * (q*B) < _ at h
    rw [mul_comm (Fintype.card (Samples m))] at h
    exact (not_lt_of_ge sums) h
  obtain ⟨⟨U,p⟩,H⟩ := E
  obtain ⟨a,b,ab,_,hs⟩ := swapped_pair U
  exact ⟨p,a,b,ab,by simpa [D,hs,B] using H⟩

open MeasureTheory ProbabilityTheory

noncomputable def marker {m : ℕ} (p r : Perm m) (R : Rect m) : ℝ :=
  if raw p R≠raw r R then 1 else 0

theorem marker_sum {m q : ℕ} (bank : Fin q → Rect m) (p r : Perm m) :
    ∑ j : Fin q, marker p r (bank j) = (dist bank p r : ℝ) := by
  classical
  unfold marker dist
  exact sum_boole _ _

theorem prob_good {m : ℕ} (p r : Perm m) (hne : p≠r)
    [MeasurableSpace (Rect m)] [MeasurableSingletonClass (Rect m)] :
    1/4 ≤ ∫ R : Rect m, marker p r R ∂uniformOn Set.univ := by
  classical
  let T := (univ : Finset (Rect m)).filter (fun R => raw p R≠raw r R)
  have h : marker p r = (T : Set (Rect m)).indicator ((1 : Rect m → ℝ)) := by
    funext R
    by_cases hR : raw p R≠raw r R <;> simp [marker,T,hR]
  rw [h,integral_indicator_one T.measurableSet]
  have eq := uniformOn_apply_finset (s := (univ : Finset (Rect m))) (t := T)
  unfold Measure.real
  rw [← Finset.coe_univ,eq,univ_inter,ENNReal.toReal_div,ENNReal.toReal_natCast,card_univ,ENNReal.toReal_natCast]
  have pos : 0 < (Fintype.card (Rect m) : ℝ) := by positivity
  apply (le_div_iff₀ pos).2
  have h' : (Fintype.card (Rect m) : ℝ) ≤ 4*(T.card : ℝ) := by
    exact_mod_cast anti p r hne
  linarith

noncomputable def volumeOf {m : ℕ} (p r : Perm m) : ℕ :=
  ((univ : Finset (Fin m)).filter (fun i => p i ≠ r i)).card

def Weight {m : ℕ} (p r : Perm m) (T : Finset (Fin m)) (i : Fin m) : ℤ :=
  (if p i∈T then 1 else 0) - (if r i∈T then 1 else 0)

theorem rectangle_light {m : ℕ} (p r : Perm m) (T : Finset (Fin m)) (i j : Fin m)
    (ij : i≠j) (u : Weight p r T i≠0) (v : Weight p r T j≠0) :
    2 * ((univ : Finset (Finset (Fin m))).filter (fun S => raw p (S,T)=raw r (S,T))).card ≤ 2^m := by
  classical
  let F : Finset (Fin m) → Finset (Fin m) := fun X => (flip (X,T) i).1
  let U := (univ : Finset (Finset (Fin m))).filter (fun S => raw p (S,T)=raw r (S,T))
  have inv : Involutive F := fun X => congrArg Prod.fst (flip_inv (X,T) i)
  have fsum (S : Finset (Fin m)) : raw p (S,T)=raw r (S,T) ↔
      (∑ i' : Fin m, (if i'∈S then 1 else 0)* Weight p r T i')=0 := by
    unfold Weight
    rw [← signed_change p r (S,T),sub_eq_zero]
    have H := not_congr (differs p r (S,T))
    simpa only [not_not,Int.natCast_inj] using H
  have H (S : Finset (Fin m)) : S∈U → F S∉U := by
    intro a b
    have x := (fsum S).mp (mem_filter.mp a).2
    have y := (fsum (F S)).mp (mem_filter.mp b).2
    let f (W : Finset (Fin m)) (l : Fin m) := (if l∈W then 1 else 0) * Weight p r T l
    have eq : ∑ l ∈ univ.erase i, f S l = ∑ l ∈ univ.erase i, f (F S) l := by
      apply sum_congr rfl
      intro l hl
      have h := flip_same (S,T) i l (mem_erase.mp hl).1
      change l∈ F S ↔ l∈S at h
      unfold f
      exact congrArg (· * Weight p r T l) (if_congr h.symm rfl rfl)
    have x₁ := sum_erase_add (univ : Finset (Fin m)) (f S) (mem_univ i)
    have y₁ := sum_erase_add (univ : Finset (Fin m)) (f (F S)) (mem_univ i)
    change (∑ l, f S l)=0 at x
    change (∑ l, f (F S) l)=0 at y
    have ee : f S i = f (F S) i := by omega
    obtain h | h := em (i∈S)
    · have no : i∉ F S := fun h' => (flip_own (S,T) i).mp h' h
      simp [f,h,no,u] at ee
    · have yes : i∈F S := (flip_own (S,T) i).mpr h
      exact u (by simpa [f,h,yes] using ee.symm)
  simpa only [Fintype.card_finset,Fintype.card_fin] using separated_fibers F inv U H

noncomputable def activeN {m : ℕ} (p r : Perm m) (T : Finset (Fin m)) : ℕ :=
  ((univ : Finset (Fin m)).filter (fun i => Weight p r T i ≠ 0)).card

theorem antichain_light {m k : ℕ} (p r : Perm m) (T : Finset (Fin m))
    (h : k ≤ activeN p r T) :
    ((univ : Finset (Finset (Fin m))).filter (fun S => raw p (S,T)=raw r (S,T))).card ≤
      2^(m-k)*(k.choose (k/2)) := by
  classical
  let act := (univ : Finset (Fin m)).filter (fun i => Weight p r T i≠0)
  obtain ⟨J,hJ,cardJ⟩ := exists_subset_card_eq (s := act) (n := k) h
  let B := (univ : Finset (Fin m)) \ J
  let neg := (univ : Finset (↥J)).filter (fun i => Weight p r T i.val < 0)
  let E (S : Finset (Fin m)) : Finset (↥J) :=
    (univ : Finset (↥J)).filter (fun i => i.val∈S)
  let toggle (S : Finset (↥J)) := (S \ neg) ∪ (neg \ S)
  let pin (S : Finset (Fin m)) := S ∩ B
  let U := (univ : Finset (Finset (Fin m))).filter (fun S => raw p (S,T)=raw r (S,T))
  let V (F : Finset (Fin m)) := (U.filter (fun S => pin S=F)).image (fun S => toggle (E S))
  have types (i : ↥J) : Weight p r T i.val=1 ∨ Weight p r T i.val=-1 := by
    have ne := (mem_filter.mp (hJ i.property)).2
    unfold Weight at ne ⊢
    by_cases h₁ : p i.val∈T <;> by_cases h₂ : r i.val∈T <;> simp_all
  have eval (S : Finset (Fin m)) : raw p (S,T)=raw r (S,T) ↔
      (∑ i : Fin m, (if i∈S then 1 else 0)* Weight p r T i)=0 := by
    unfold Weight
    rw [← signed_change p r (S,T),sub_eq_zero]
    simpa only [not_not,Int.natCast_inj] using not_congr (differs p r (S,T))
  have shift (S : Finset (Fin m)) :
      (∑ i ∈ J, (if i∈S then 1 else 0)* Weight p r T i) =
        (toggle (E S)).card - (neg.card : ℤ) := by
    rw [← Finset.sum_coe_sort J (fun i => (if i∈S then 1 else 0)* Weight p r T i)]
    have card_eq (P : ↥J → Prop) [DecidablePred P] :
        ((univ.filter P).card : ℤ) = ∑ i : ↥J, if P i then 1 else 0 :=
      (sum_boole _ _).symm
    have n0 : toggle (E S) = univ.filter (fun i =>
        (i.val∈S ∧ ¬ Weight p r T i.val<0) ∨ (Weight p r T i.val<0 ∧ i.val∉S)) := by
      ext i
      simp [toggle,E,neg]
    rw [n0,card_eq,card_eq,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rcases types i with h|h <;> by_cases he : i.val∈S <;> norm_num [h,he]
  have fullsplit (S : Finset (Fin m)) :
      (∑ i : Fin m, (if i∈S then 1 else 0)* Weight p r T i) =
        ((toggle (E S)).card - (neg.card : ℤ)) + ∑ i ∈ pin S, Weight p r T i := by
    rw [← sum_add_sum_compl J,shift]
    congr 1
    have eq : pin S = Jᶜ.filter (fun i => i∈S) := by
      ext i
      simp [pin,B,and_comm]
    rw [eq,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : i∈S <;> simp [h]
  have same (F : Finset (Fin m)) (X Y : Finset (↥J)) (hx : X∈V F) (hy : Y∈V F) :
      X.card=Y.card := by
    obtain ⟨S,hs,hs'⟩ := mem_image.mp hx
    obtain ⟨W,hw,hw'⟩ := mem_image.mp hy
    have S0 := (eval S).mp (mem_filter.mp (mem_filter.mp hs).1).2
    have W0 := (eval W).mp (mem_filter.mp (mem_filter.mp hw).1).2
    rw [fullsplit,(mem_filter.mp hs).2,hs'] at S0
    rw [fullsplit,(mem_filter.mp hw).2,hw'] at W0
    omega
  have count (F : Finset (Fin m)) : (V F).card ≤ k.choose (k/2) := by
    have a : IsAntichain (· ⊆ ·) (V F : Set (Finset (↥J))) := by
      intro X hX Y hY hne hsub
      exact hne (eq_of_subset_of_card_le hsub (same F X Y hX hY).ge)
    have h := a.sperner
    rwa [Fintype.card_coe,cardJ] at h
  have mapinj (F : Finset (Fin m)) :
      Set.InjOn (fun S => toggle (E S)) ↑(U.filter (fun S => pin S=F)) := by
    intro S hs W hw eq
    have hp := (mem_filter.mp hs).2.trans (mem_filter.mp hw).2.symm
    ext i
    by_cases hi : i∈J
    · let j : ↥J := ⟨i,hi⟩
      have v := (Iff.of_eq (congrArg (fun X : Finset (↥J) => j∈X) eq))
      simp only [toggle,mem_union,mem_sdiff,E,mem_filter,mem_univ,true_and] at v
      change i∈S ↔ i∈W
      tauto
    · have v := Iff.of_eq (congrArg (fun X : Finset (Fin m) => i∈X) hp)
      simpa [pin,B,hi] using v
  have decomp : U = B.powerset.biUnion (fun F => U.filter (fun S => pin S=F)) := by
    ext S
    simp only [mem_biUnion,mem_filter,mem_powerset]
    exact ⟨fun hs => ⟨pin S,inter_subset_right,hs,rfl⟩,fun ⟨_,_,hs,_⟩ => hs⟩
  calc
    U.card ≤ ∑ F ∈ B.powerset, (U.filter (fun S => pin S=F)).card := by
      nth_rw 1 [decomp]
      exact card_biUnion_le
    _ ≤ ∑ _ ∈ B.powerset, k.choose (k/2) := by
      apply sum_le_sum
      intro F _
      rw [← card_image_of_injOn (mapinj F)]
      exact count F
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_powerset]
      have b : B.card=m-k := by
        rw [card_sdiff_of_subset (subset_univ J),card_univ,Fintype.card_fin,cardJ]
      rw [b]
      rfl

theorem far_pairs {m k : ℕ} (p r : Perm m) (h : 3*k ≤ volumeOf p r) :
    ∃ e : Fin k → Fin m, (∀ j, p (e j) ≠ r (e j)) ∧
      (∀ j k, j≠k → ∀ x, (x=p (e j) ∨ x=r (e j)) → x≠p (e k) ∧ x≠r (e k)) := by
  classical
  let S := (univ : Finset (Fin m)).filter (fun i => p i≠r i)
  have build (k : ℕ) (U : Finset (Fin m)) (sub : U ⊆ S) (hu : 3*k ≤ U.card) :
      ∃ e : Fin k → Fin m, (∀ j, e j∈U) ∧
        (∀ j l, j≠l → ∀ x, (x=p (e j) ∨ x=r (e j)) → x≠p (e l) ∧ x≠r (e l)) := by
    induction k generalizing U with
    | zero => exact ⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
    | succ k ih =>
      obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0<U.card)
      let bad := ({i,p.symm (r i),r.symm (p i)} : Finset (Fin m))
      let W := U \ bad
      have b : bad.card ≤ 3 := by
        unfold bad
        have a : ({p.symm (r i),r.symm (p i)} : Finset (Fin m)).card ≤ 2 :=
          (card_insert_le _ _).trans (by simp)
        exact (card_insert_le _ _).trans (Nat.add_le_add_right a 1)
      have c : 3*k ≤ W.card := by
        have decomp : U.card = (U∩bad).card + W.card := by
          rw [add_comm]
          exact (card_sdiff_add_card_inter U bad).symm
        have lt : (U∩bad).card ≤ bad.card := card_le_card inter_subset_right
        omega
      obtain ⟨e,hU,hsep⟩ := ih W (sdiff_subset.trans sub) c
      let f : Fin (k+1) → Fin m := Fin.cons (α := fun _ => Fin m) i e
      refine ⟨f,?_,?_⟩
      · intro j
        refine Fin.cases hi (fun j => (mem_sdiff.mp (hU j)).1) j
      · intro j l hne x hx
        have sep (j : Fin k) : p i ≠ p (e j) ∧ p i≠r (e j) ∧
            r i ≠ p (e j) ∧ r i≠r (e j) := by
          have he := (mem_sdiff.mp (hU j)).2
          refine ⟨fun h => he (by simp [bad,← p.injective h]),
            fun h => he (by have eq := (r.symm_apply_eq).mpr h; simp [bad,eq]),
            fun h => he (by have eq := (p.symm_apply_eq).mpr h; simp [bad,eq]),
            fun h => he (by simp [bad,← r.injective h])⟩
        cases j using Fin.cases with
        | zero =>
          cases l using Fin.cases with
          | zero => exact (hne rfl).elim
          | succ l =>
            change x=p i ∨ x=r i at hx
            change x≠p (e l) ∧ x≠r (e l)
            rcases hx with rfl|rfl
            · exact ⟨(sep l).1,(sep l).2.1⟩
            · exact ⟨(sep l).2.2.1,(sep l).2.2.2⟩
        | succ j =>
          cases l using Fin.cases with
          | zero =>
            change x=p (e j) ∨ x=r (e j) at hx
            change x≠p i ∧ x≠r i
            rcases hx with rfl|rfl
            · exact ⟨(sep j).1.symm,(sep j).2.2.1.symm⟩
            · exact ⟨(sep j).2.1.symm,(sep j).2.2.2.symm⟩
          | succ l =>
            exact hsep j l (fun h => hne (congrArg Fin.succ h)) x hx
  obtain ⟨e,he,hsep⟩ := build k S Subset.rfl h
  exact ⟨e,fun i => (mem_filter.mp (he i)).2,hsep⟩

theorem large_activity {m k : ℕ} (p r : Perm m) (h : 6*k ≤ volumeOf p r) :
    ((univ : Finset (Finset (Fin m))).filter (fun T => k ≤ activeN p r T)).card * 2 ≥ 2^m := by
  classical
  obtain ⟨e,hn,sep⟩ := far_pairs (k := 2*k) p r (by omega)
  let Toggle := univ.image (fun j : Fin (2*k) => p (e j))
  let τ (T : Finset (Fin m)) := (T \ Toggle) ∪ (Toggle \ T)
  have inv : Involutive τ := by intro T; ext i; simp [τ]; tauto
  have ep (i : Fin (2*k)) : p (e i)∈Toggle := mem_image_of_mem _ (mem_univ i)
  have er (i : Fin (2*k)) : r (e i)∉Toggle := by
    intro he
    obtain ⟨j,_,hj⟩ := mem_image.mp he
    by_cases h : j=i
    · exact hn i (h ▸ hj)
    · exact (sep i j (fun eq => h eq.symm) _ (.inr rfl)).1 hj.symm
  have pflip (T : Finset (Fin m)) (i : Fin (2*k)) : p (e i)∈τ T ↔ p (e i)∉T := by simp [τ,ep]
  have rflip (T : Finset (Fin m)) (i : Fin (2*k)) : r (e i)∈τ T ↔ r (e i)∈T := by simp [τ,er]
  have anti (T : Finset (Fin m)) (i : Fin (2*k)) :
      Weight p r (τ T) (e i) ≠ 0 ↔ Weight p r T (e i)=0 := by
    unfold Weight
    simp only [pflip,rflip]
    by_cases a : p (e i)∈T <;> by_cases b : r (e i)∈T <;> norm_num [a,b]
  have distinct : Injective e := by
    intro j k h
    by_contra ne
    exact (sep j k ne _ (.inl rfl)).1 (congrArg p h)
  have count (T : Finset (Fin m)) :
      ((univ : Finset (Fin (2*k))).filter (fun j => Weight p r T (e j)≠0)).card ≤ activeN p r T := by
    apply card_le_card_of_injOn e
    · intro j hj
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
    · exact distinct.injOn
  let Good := (univ : Finset (Finset (Fin m))).filter (fun T => k ≤ activeN p r T)
  let Bad := (univ : Finset (Finset (Fin m))).filter (fun T => ¬ k ≤ activeN p r T)
  have b (T : Finset (Fin m)) : T∈Bad → τ T∈Good := by
    intro h
    have A := (mem_filter.mp h).2
    have c := count T
    have c' := count (τ T)
    have eq := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2*k))))
      (p := fun j => Weight p r T (e j)≠0)
    simp only [card_univ,Fintype.card_fin] at eq
    have ss : ((univ : Finset (Fin (2*k))).filter (fun j => Weight p r (τ T) (e j)≠0)) =
        univ.filter (fun j => ¬ Weight p r T (e j)≠0) := by
      ext j
      simp [anti]
    rw [ss] at c'
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have le : Bad.card ≤ Good.card :=
    card_le_card_of_injOn τ b inv.injective.injOn
  have eq := card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin m))))
    (p := fun T => k ≤ activeN p r T)
  rw [card_univ,Fintype.card_finset,Fintype.card_fin] at eq
  change Good.card + Bad.card = _ at eq
  change 2^m ≤ Good.card*2
  omega

theorem choose_sqrt (k : ℕ) :
    ((k.choose (k/2) : ℝ)/2^k)^2 * ((k+1:ℕ):ℝ) ≤ 2 := by
  have P (j : ℕ) :
      (((Nat.centralBinom j : ℝ)/4^j)^2)*(2*(j:ℝ)+1) ≤ 1 := by
    induction j with
    | zero => norm_num [Nat.centralBinom]
    | succ j ih =>
      have S := Nat.succ_mul_centralBinom_succ j
      have e : ((Nat.centralBinom (j+1) : ℝ)/4^(j+1)) =
          ((Nat.centralBinom j : ℝ)/4^j)*((2*(j:ℝ)+1)/(2*((j:ℝ)+1))) := by
        have h : ((j:ℝ)+1)*(Nat.centralBinom (j+1):ℝ)=2*(2*(j:ℝ)+1)*(Nat.centralBinom j:ℝ) := by
          exact_mod_cast S
        rw [pow_succ]
        field_simp
        nlinarith [mul_le_mul_of_nonneg_right h.le (show 0≤(4:ℝ)^j by positivity),
          mul_le_mul_of_nonneg_right h.ge (show 0≤(4:ℝ)^j by positivity)]
      push_cast
      rw [e]
      have l : ((2*(j:ℝ)+1)/(2*((j:ℝ)+1)))^2*(2*((j:ℝ)+1)+1) ≤ 2*(j:ℝ)+1 := by
        rw [div_pow,div_mul_eq_mul_div]
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith only [show 0≤(j:ℝ) by positivity]
      calc
        _ = ((Nat.centralBinom j : ℝ)/4^j)^2 *
            (((2*(j:ℝ)+1)/(2*((j:ℝ)+1)))^2*(2*((j:ℝ)+1)+1)) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left l (by positivity)).trans ih
  let j := k/2
  have h : k=2*j ∨ k=2*j+1 := by omega
  rcases h with h|h
  · have n : k.choose (k/2) = Nat.centralBinom j := by rw [show k/2=j by rfl,h,Nat.centralBinom]
    rw [n,h,pow_mul]
    norm_num
    push_cast
    exact (P j).trans (by norm_num)
  · have n : k.choose (k/2) ≤ 2*Nat.centralBinom j := by
      change k.choose j ≤ _
      rw [h]
      cases j with
      | zero => decide
      | succ j =>
        rw [Nat.choose_succ_succ']
        simpa [Nat.centralBinom,two_mul] using Nat.add_le_add
          (Nat.choose_le_centralBinom j (j+1)) (le_refl (Nat.centralBinom (j+1)))
    change ((k.choose j:ℝ)/2^k)^2 * ((k+1:ℕ):ℝ) ≤ 2
    have A : ((k.choose j:ℝ)/2^k) ≤ (Nat.centralBinom j:ℝ)/4^j := by
      rw [show k=2*j+1 from h,pow_succ,pow_mul]
      norm_num
      have b : (k.choose j:ℝ) ≤ 2*(Nat.centralBinom j:ℝ) := by exact_mod_cast n
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have b' : ((2*j+1).choose j:ℝ) ≤ 2*(Nat.centralBinom j:ℝ) := by simpa [← h] using b
      nlinarith [mul_le_mul_of_nonneg_right b' (show 0 ≤ (4:ℝ)^j by positivity)]
    have B : (((k+1:ℕ):ℝ)) ≤ 2*(2*(j:ℝ)+1) := by rw [h]; push_cast; linarith
    calc
      _ ≤ ((Nat.centralBinom j:ℝ)/4^j)^2 * (2*(2*(j:ℝ)+1)) :=
        mul_le_mul (by gcongr) B (by positivity) (by positivity)
      _ = 2*(((Nat.centralBinom j:ℝ)/4^j)^2*(2*(j:ℝ)+1)) := by ring
      _ ≤ _ := by linarith [P j]

theorem active_cube {m k : ℕ} (p r : Perm m) (h : 12*k ≤ volumeOf p r) :
    let bad := ((univ : Finset (Finset (Fin m))).filter (fun T => activeN p r T < k)).card
    (bad:ℝ) ≤ (2:ℝ)^m * Real.exp (-(k:ℝ)/2) := by
  classical
  intro bad
  obtain ⟨e,hne,sep⟩ := far_pairs (k := 4*k) p r (by omega)
  letI : MeasurableSpace (Finset (Fin m)) := ⊤
  letI : MeasurableSingletonClass (Finset (Fin m)) := ⟨fun _ => trivial⟩
  let μ : Measure (Finset (Fin m)) := uniformOn Set.univ
  let I := Fin (4*k)
  let pull (i : I) (T : Finset (Fin m)) : Bool := decide (Weight p r T (e i)≠0)
  let F (i : I) (T : Finset (Fin m)) : ℝ := if pull i T then -1/2 else 1/2
  have hF (i : I) (T : Finset (Fin m)) :
      pull i T = true ↔ (p (e i)∈T ∧ r (e i)∉T) ∨
        (p (e i)∉T ∧ r (e i)∈T) := by
    simp only [pull,decide_eq_true_eq,Weight]
    by_cases a : p (e i)∈T <;> by_cases b : r (e i)∈T <;> norm_num [a,b]
  have distinct : Injective e := by
    intro j l h
    by_contra ne
    exact (sep j l ne _ (.inl rfl)).1 (congrArg p h)
  have project (T : Finset (Fin m)) :
      2*(∑ i : I, F i T) = 4*k - 2*(((univ : Finset I).filter (fun i => pull i T)).card : ℝ) := by
    have eq (i : I) : 2*F i T = 1 - 2*(if pull i T then (1:ℝ) else 0) := by
      unfold F
      split <;> norm_num
    rw [mul_sum]
    simp_rw [eq,sum_sub_distrib,← mul_sum]
    simp [sum_boole,I]
  have included :
      {T : Finset (Fin m) | activeN p r T<k} ⊆ {T : Finset (Fin m) | (k:ℝ) ≤ ∑ i : I,F i T} := by
    intro T hh
    have b : ((univ : Finset I).filter (fun i => pull i T)).card ≤ activeN p r T := by
      apply card_le_card_of_injOn e _ distinct.injOn
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,of_decide_eq_true ((mem_filter.mp hi).2)⟩
    have a : (((univ : Finset I).filter (fun i => pull i T)).card : ℝ) ≤ k := by
      exact_mod_cast b.trans (show activeN p r T ≤ k from Nat.le_of_lt hh)
    change (k:ℝ) ≤ ∑ i : I,F i T
    linarith [project T]
  have epair : Injective (fun s : I × Bool => if s.2 then p (e s.1) else r (e s.1)) := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    by_cases eq : i=j
    · subst j
      cases b <;> cases c <;> simp_all [hne i,(hne i).symm]
    · cases b <;> cases c <;> simp at h
      · exact ((sep i j eq _ (.inr rfl)).2 (congrArg r h)).elim
      · exact ((sep i j eq _ (.inr rfl)).1 h).elim
      · exact ((sep i j eq _ (.inl rfl)).2 h).elim
      · exact ((sep i j eq _ (.inl rfl)).1 (congrArg p h)).elim
  let enc : I×Bool ↪ Fin m := ⟨_,epair⟩
  let recode (T : Finset (Fin m)) : I → Bool × Bool :=
    fun i => (decide (enc (i,true)∈T),decide (enc (i,false)∈T))
  letI : MeasurableSpace (Bool × Bool) := ⊤
  letI : MeasurableSingletonClass (Bool × Bool) := ⟨fun _ => trivial⟩
  let α : Measure (Bool × Bool) := uniformOn Set.univ
  have law : μ.map recode = Measure.pi (fun _ : I => α) := by
    have injCard (Y : I → Bool×Bool) :
        (((univ : Finset (Finset (Fin m))).filter (fun T => recode T=Y))).card =
          2^(m-(2*(4*k))) := by
      let B := (univ : Finset (Fin m)) \ univ.image enc
      let Y1 : Finset (Fin m) := (univ : Finset (I×Bool)).filter (fun i =>
        (if i.2 then (Y i.1).1 else (Y i.1).2)=true) |>.image enc
      have goal (T : Finset (Fin m)) :
          recode T=Y ↔ ∀ i : I×Bool, enc i∈T ↔ enc i∈Y1 := by
        constructor
        · intro h i
          rcases i with ⟨i,b⟩
          have H := congrFun h i
          have HH : enc (i,b) ∈ Y1 ↔ (if b then (Y i).1 else (Y i).2)=true := by
            unfold Y1
            simp [mem_image,enc.injective.eq_iff]
          rw [HH]
          cases b
          · have e := congrArg Prod.snd H
            simpa [recode] using (congrArg (fun b : Bool => b=true) e)
          · have e := congrArg Prod.fst H
            simpa [recode] using (congrArg (fun b : Bool => b=true) e)
        · intro h
          funext i
          apply Prod.ext
          · have h := h (i,true)
            have hy : enc (i,true)∈Y1 ↔ (Y i).1=true := by simp [Y1,mem_image,enc.injective.eq_iff]
            rw [hy] at h
            change decide (enc (i,true)∈T)=(Y i).1
            cases a : (Y i).1 <;> simp_all
          · have h := h (i,false)
            have hy : enc (i,false)∈Y1 ↔ (Y i).2=true := by simp [Y1,mem_image,enc.injective.eq_iff]
            rw [hy] at h
            change decide (enc (i,false)∈T)=(Y i).2
            cases a : (Y i).2 <;> simp_all
      let C := (univ : Finset (Finset (Fin m))).filter (fun T => recode T=Y)
      have eq : C = B.powerset.image (fun T => T ∪ Y1) := by
        ext T
        simp only [C,mem_filter,mem_univ,true_and,goal,mem_image,mem_powerset]
        constructor
        · intro h
          refine ⟨T ∩ B,inter_subset_right,?_⟩
          ext i
          have hn : i∈B ↔ i∉univ.image enc := by simp [B]
          by_cases e' : i∈univ.image enc
          · obtain ⟨j,_,rfl⟩ := mem_image.mp e'
            simp only [mem_union,mem_inter,hn,mem_image_of_mem enc (mem_univ _),not_true_eq_false,and_false,false_or]
            exact (h j).symm
          · have no : i∉Y1 := fun he => image_subset_image (filter_subset _ _) he |> e'
            simp [hn,e',no]
        · rintro ⟨S,hs,rfl⟩ j
          have h : enc j ∉ S := fun hh => (mem_sdiff.mp (hs hh)).2 (mem_image_of_mem _ (mem_univ _))
          simp [h]
      have inj : Set.InjOn (fun T => T∪Y1) (B.powerset : Set (Finset (Fin m))) := by
        intro S hS T hT eq
        ext i
        have test := Iff.of_eq (congrArg (fun X : Finset (Fin m) => i∈X) eq)
        by_cases h : i∈Y1
        · have hZ : i∈univ.image enc := image_subset_image (filter_subset _ _) h
          have Bn : i∉B := fun h => (mem_sdiff.mp h).2 hZ
          have hx : i∉S := fun h => Bn (mem_powerset.mp hS h)
          have hy : i∉T := fun h => Bn (mem_powerset.mp hT h)
          simp [hx,hy]
        · simpa [h] using test
      change C.card=_
      rw [eq,card_image_of_injOn inj,card_powerset]
      congr 1
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
        card_image_of_injective _ enc.injective,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,mul_comm]
    apply Measure.ext_of_singleton
    intro Y
    rw [Measure.map_apply (measurable_of_finite recode) (measurableSet_singleton Y)]
    have A : recode ⁻¹' {Y} = ↑((univ : Finset (Finset (Fin m))).filter (fun T => recode T=Y)) := by ext T; simp
    rw [A]
    have e0 := uniformOn_apply_finset (s := (univ : Finset (Finset (Fin m))))
      (t := (univ : Finset (Finset (Fin m))).filter (fun T => recode T=Y))
    rw [Finset.coe_univ] at e0
    unfold μ
    rw [e0,univ_inter,injCard,card_univ,Fintype.card_finset,Fintype.card_fin]
    have B : ({Y} : Set (I → Bool×Bool)) = Set.univ.pi (fun i => {Y i}) := by
      ext f
      simp [funext_iff]
    rw [B,Measure.pi_pi]
    have one (b : Bool×Bool) : α {b} = 1/4 := by
      have e := uniformOn_apply_finset (s := (univ : Finset (Bool×Bool))) (t := {b})
      simpa [α,Fintype.card_prod,Fintype.card_bool] using e
    simp only [one,prod_const,card_univ,I,Fintype.card_fin]
    have size : 2*(4*k) ≤ m := by
      have h := Fintype.card_le_of_injective enc enc.injective
      simpa [I,Fintype.card_prod,Fintype.card_bool,mul_comm] using h
    push_cast
    rw [show (2:ENNReal)^m = 2^(m-2*(4*k))*2^(2*(4*k)) by rw [← pow_add,Nat.sub_add_cancel size]]
    have h0 : (2:ENNReal)^(m-2*(4*k)) ≠ 0 := by positivity
    have hT : (2:ENNReal)^(m-2*(4*k)) ≠ ⊤ := by finiteness
    nth_rw 1 [← mul_one ((2:ENNReal)^(m-2*(4*k)))]
    rw [ENNReal.mul_div_mul_left _ _ h0 hT]
    rw [pow_mul,show (2:ENNReal)^2=4 by norm_num,one_div,ENNReal.inv_pow]
    simp only [one_div]
  let v (b : Bool×Bool) : ℝ := if b.1 = b.2 then 1/2 else -1/2
  have fEq (i : I) (T : Finset (Fin m)) : F i T = v (recode T i) := by
    unfold v recode
    have hi := hF i T
    unfold F
    change (if pull i T then _ else _) =
      (if decide (p (e i)∈T)=decide (r (e i)∈T) then _ else _)
    by_cases a : p (e i)∈T <;> by_cases b : r (e i)∈T <;> simp_all
  have indP : iIndepFun (fun (i : I) (ω : I → Bool×Bool) => v (ω i))
      (Measure.pi fun _ => α) :=
    iIndepFun_pi (X := fun _ => v) (fun _ => (measurable_of_finite v).aemeasurable)
  have hind : iIndepFun F μ := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_of_finite (F i)).aemeasurable)]
    have hh := indP.map_fun_eq_pi_map (fun i =>
      ((measurable_of_finite v).comp (measurable_pi_apply i)).aemeasurable)
    have mf : Measurable recode := measurable_of_finite _
    have ee : (fun T i => F i T) = (fun Ω (i : I) => v (Ω i)) ∘ recode := by
      funext T i
      exact fEq i T
    have H (i : I) : μ.map (F i) = (Measure.pi fun _ : I => α).map (fun ω => v (ω i)) := by
      rw [← law,Measure.map_map (show Measurable (fun ω : I → Bool×Bool => v (ω i)) from
        (measurable_of_finite v).comp (measurable_pi_apply i)) mf]
      congr 1
      funext T
      exact fEq i T
    rw [ee,← Measure.map_map (show Measurable (fun Ω : I → Bool×Bool => fun i => v (Ω i)) from
      measurable_pi_lambda (fun i => (measurable_of_finite v).comp (measurable_pi_apply i))) mf,law]
    change Measure.map (fun Ω : I → Bool×Bool => fun i => (v ∘ fun z => z i) Ω)
      (Measure.pi fun _ => α) = _
    rw [hh]
    congr 1
    funext i
    exact (H i).symm
  have mean (i : I) : ∫ T, F i T ∂μ = 0 := by
    have h : (∫ T, F i T ∂μ) =
        ∫ ω : I → Bool×Bool, v (ω i) ∂Measure.pi (fun _ => α) := by
      rw [← law,integral_map (measurable_of_finite recode).aemeasurable
        (show AEStronglyMeasurable (fun ω : I → Bool×Bool => v (ω i)) _ from
          ((measurable_of_finite v).comp (measurable_pi_apply i)).aestronglyMeasurable)]
      exact integral_congr_ae (ae_of_all _ (fEq i))
    have h' : (∫ ω : I → Bool×Bool, v (ω i) ∂Measure.pi (fun _ => α)) = ∫ x, v x ∂α := by
      rw [← integral_map (measurable_pi_apply i).aemeasurable (measurable_of_finite v).aestronglyMeasurable,
        Measure.pi_map_eval]
      simp [α]
    rw [h,h']
    have pairAll : (univ : Finset (Bool×Bool)) = {(false,false),(false,true),(true,false),(true,true)} := by
      ext j
      rcases j with ⟨a,b⟩
      cases a <;> cases b <;> simp
    have w : α = (1/4 : ENNReal) • Measure.count := by
      unfold α
      ext s hs
      rw [uniformOn_univ,Measure.smul_apply,Fintype.card_prod,Fintype.card_bool]
      norm_num [div_eq_mul_inv,mul_comm]
    rw [w,integral_smul_measure,integral_count]
    norm_num [pairAll,v]
  have subG (i : I) : HasSubgaussianMGF (F i) (1/4 : NNReal) μ := by
    have hb : ∀ᵐ T ∂μ, F i T ∈ Set.Icc (-1/2 : ℝ) (1/2) := by
      apply ae_of_all
      intro T
      unfold F
      split <;> norm_num
    have H := hasSubgaussianMGF_of_mem_Icc (measurable_of_finite (F i)).aemeasurable hb
    rw [mean i] at H
    convert H using 1 <;> simp
    ext
    norm_num
  have bound := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind (s := univ)
    (c := fun _ => (1/4 : NNReal)) (fun i _ => subG i) (show (0:ℝ) ≤ k by positivity)
  have c : μ.real {T : Finset (Fin m) | activeN p r T<k} ≤ Real.exp (-(k:ℝ)/2) := by
    apply (measureReal_mono included (measure_ne_top μ _)).trans
    have tr : 2*(∑ i : I, (1/4 : NNReal) : NNReal).val = 2*(k:ℝ) := by
      simp [I,nsmul_eq_mul]
      ring
    change μ.real {ω | (k:ℝ) ≤ ∑ i : I, F i ω} ≤
      Real.exp (-(k:ℝ)^2/(2*(∑ i : I,(1/4:NNReal) : NNReal).val)) at bound
    rw [tr] at bound
    convert bound using 2
    by_cases hk : k=0
    · simp [hk]
    · have hz : (k:ℝ)≠0 := by exact_mod_cast hk
      field_simp
  let B := (univ : Finset (Finset (Fin m))).filter (fun T => activeN p r T<k)
  have eq : (↑B : Set (Finset (Fin m))) = {T | activeN p r T<k} := by ext T; simp [B]
  rw [← eq] at c
  have u := uniformOn_apply_finset (s := (univ : Finset (Finset (Fin m)))) (t := B)
  unfold Measure.real μ at c
  rw [← Finset.coe_univ,u,univ_inter,ENNReal.toReal_div,ENNReal.toReal_natCast,card_univ,
    Fintype.card_finset,Fintype.card_fin,ENNReal.toReal_natCast,Nat.cast_pow,Nat.cast_two] at c
  exact (div_le_iff₀ (by positivity)).mp c |>.trans_eq (mul_comm _ _)

theorem small_collision {m k : ℕ} (p r : Perm m) (h : 12*k ≤ volumeOf p r) :
    (((univ : Finset (Rect m)).filter (fun R => raw p R=raw r R)).card : ℝ) ≤
      ((Fintype.card (Rect m):ℕ):ℝ) *
        (Real.exp (-(k:ℝ)/2) + (k.choose (k/2):ℝ)/2^k) := by
  classical
  have km : k ≤ m := by
    have hh : volumeOf p r ≤ m := by
      unfold volumeOf
      exact (card_le_univ _).trans_eq (Fintype.card_fin _)
    omega
  let B := (univ : Finset (Finset (Fin m))).filter (fun T => activeN p r T<k)
  let Z (T : Finset (Fin m)) := (univ : Finset (Finset (Fin m))).filter (fun X => raw p (X,T)=raw r (X,T))
  let E := (univ : Finset (Rect m)).filter (fun R => raw p R=raw r R)
  have fibre : E.card = ∑ T : Finset (Fin m), (Z T).card := by
    let H (T : Finset (Fin m)) := (Z T).image (fun X => (X,T))
    have eq : E = univ.biUnion H := by ext a; rcases a with ⟨X,T⟩; simp [E,H,Z,mem_biUnion,mem_image]
    rw [eq,card_biUnion]
    · apply sum_congr rfl
      intro T _
      exact card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)
    · intro X _ Y _ hxy
      apply disjoint_left.mpr
      intro R h₁ h₂
      obtain ⟨U,_,e⟩ := mem_image.mp h₁
      obtain ⟨W,_,e'⟩ := mem_image.mp h₂
      exact hxy (congrArg Prod.snd (e.trans e'.symm))
  have bound (T : Finset (Fin m)) :
      (Z T).card ≤ (if T∈B then 2^m else 0)+2^(m-k)*(k.choose (k/2)) := by
    by_cases hT : T∈B
    · simp only [hT,if_true]
      exact (card_le_univ _ |>.trans_eq (by rw [Fintype.card_finset,Fintype.card_fin])).trans (Nat.le_add_right _ _)
    · simp only [hT,if_false,zero_add]
      have u : k ≤ activeN p r T := by simpa [B] using hT
      exact antichain_light p r T u
  have count := sum_le_sum (s := (univ : Finset (Finset (Fin m)))) (fun T _ => bound T)
  rw [← fibre,sum_add_distrib,sum_const,nsmul_eq_mul] at count
  have C : ∑ T : Finset (Fin m), (if T∈B then 2^m else 0) = B.card*2^m := by
    rw [← sum_filter]
    simp [nsmul_eq_mul]
  rw [C,card_univ,Fintype.card_finset,Fintype.card_fin] at count
  have hB : (B.card : ℝ) ≤ (2:ℝ)^m * Real.exp (-(k:ℝ)/2) := active_cube p r h
  have E0 : (E.card:ℝ) ≤ (B.card:ℝ)*(2:ℝ)^m + (2:ℝ)^m*((2:ℝ)^(m-k)*(k.choose (k/2):ℝ)) := by exact_mod_cast count
  have all : (Fintype.card (Rect m):ℝ)=(2:ℝ)^m*(2:ℝ)^m := by simp [Fintype.card_prod,Fintype.card_finset]
  have pw : (2:ℝ)^(m-k) = 2^m/2^k := by
    apply (eq_div_iff (by positivity)).mpr
    rw [← pow_add,Nat.sub_add_cancel km]
  rw [all]
  calc
    _ ≤ _ := E0
    _ ≤ ((2:ℝ)^m*Real.exp (-(k:ℝ)/2))*(2:ℝ)^m + (2:ℝ)^m*((2:ℝ)^(m-k)*(k.choose (k/2):ℝ)) := by
      exact add_le_add_left (mul_le_mul_of_nonneg_right hB (show 0 ≤ (2:ℝ)^m by positivity)) _
    _ = _ := by rw [pw]; ring

theorem small_collision_prob {m k : ℕ} (p r : Perm m) (h : 12*k ≤ volumeOf p r)
    [MeasurableSpace (Rect m)] [MeasurableSingletonClass (Rect m)] :
    (uniformOn (Set.univ : Set (Rect m))).real {R | raw p R=raw r R} ≤
      Real.exp (-(k:ℝ)/2) + (k.choose (k/2):ℝ)/2^k := by
  classical
  let T := (univ : Finset (Rect m)).filter (fun R => raw p R=raw r R)
  have t : {R | raw p R=raw r R} = (T : Set (Rect m)) := by ext R; simp [T]
  rw [t]
  have eq := uniformOn_apply_finset (s := (univ : Finset (Rect m))) (t := T)
  unfold Measure.real
  rw [← Finset.coe_univ,eq,univ_inter,ENNReal.toReal_div,ENNReal.toReal_natCast,card_univ,ENNReal.toReal_natCast]
  have hz : 0 < (Fintype.card (Rect m):ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty (Rect m) from ⟨(∅,∅)⟩)
  apply (div_le_iff₀ hz).mpr
  rw [mul_comm]
  exact small_collision p r h

noncomputable def signature {m : ℕ} (p r : Perm m) : Finset (Fin m × Fin m × Fin m) :=
  ((univ : Finset (Fin m)).filter (fun i => p i≠r i)).image (fun i => (i,p i,r i))

theorem signature_card {m : ℕ} (p r : Perm m) : (signature p r).card = volumeOf p r := by
  unfold signature volumeOf
  exact card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

theorem signature_test {m : ℕ} {p r u v : Perm m} (he : signature p r=signature u v) (R : Rect m) :
    (raw p R≠raw r R ↔ raw u R≠raw v R) := by
  have eq (p r : Perm m) :
      ((Hits p R).card : ℤ)-((Hits r R).card : ℤ) =
        ∑ a ∈ signature p r, (if a.1∈R.1 then 1 else 0) *
          ((if a.2.1∈R.2 then 1 else 0)-(if a.2.2∈R.2 then 1 else 0)) := by
    rw [signature,sum_image (fun _ _ _ _ e => congrArg Prod.fst e),signed_change,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases ei : p i=r i <;> simp [ei]
  have both (p r : Perm m) : raw p R≠raw r R ↔
      ((Hits p R).card : ℤ)-((Hits r R).card : ℤ) ≠ 0 := by
    rw [differs,sub_ne_zero]
    exact not_congr Int.natCast_inj.symm
  rw [both,both,eq,eq,he]

noncomputable def nearSignatures (m t : ℕ) :=
  (univ : Finset (Perm m × Perm m)).filter (fun x => x.1≠x.2 ∧ volumeOf x.1 x.2<t) |>.image
    (fun x => signature x.1 x.2)

theorem near_count (m t : ℕ) (hm : 2 ≤ m) :
    (nearSignatures m t).card ≤ m^(3*t) := by
  classical
  let A := Fin m × Fin m × Fin m
  let δ : A := (⟨0,by omega⟩,⟨0,by omega⟩,⟨0,by omega⟩)
  let enc (S : Finset A) : List.Vector A t :=
    ⟨(S.toList ++ List.replicate t δ).take t,by simp⟩
  have eval (S : Finset A) (hs : S.card<t) (no : δ∉ S) :
      (enc S).val.toFinset.erase δ = S := by
    have H : ((S.toList ++ List.replicate t δ).take t) =
        S.toList ++ (List.replicate t δ).take (t-S.card) := by
      rw [List.take_append]
      simp [List.take_of_length_le (by simpa using hs.le : S.toList.length ≤ t)]
    change (((S.toList ++ List.replicate t δ).take t).toFinset.erase δ)=S
    rw [H]
    ext i
    by_cases he : i=δ
    · subst i
      simp [no]
    · simp [he,List.mem_replicate,List.take_replicate]
  have H (S : Finset A) (hS : S∈nearSignatures m t) : S.card<t ∧ δ∉S := by
    obtain ⟨⟨p,r⟩,h,e⟩ := mem_image.mp hS
    rw [← e,signature_card]
    refine ⟨(mem_filter.mp h).2.2,?_⟩
    intro h'
    obtain ⟨i,hi,ei⟩ := mem_image.mp h'
    have E : p i = r i := (congrArg (fun x : A => x.2.1) ei).trans
      (congrArg (fun x : A => x.2.2) ei).symm
    exact (mem_filter.mp hi).2 E
  have inj : Set.InjOn enc (nearSignatures m t : Set (Finset A)) := by
    intro S hS T hT h
    rw [← eval S (H S hS).1 (H S hS).2,h,eval T (H T hT).1 (H T hT).2]
  have J := card_le_card_of_injOn enc (t := (univ : Finset (List.Vector A t))) (fun _ _ => mem_univ _) inj
  rw [card_univ,card_vector,Fintype.card_prod,Fintype.card_prod] at J
  simp only [Fintype.card_fin] at J
  exact J.trans_eq (by rw [pow_mul]; ring_nf)

noncomputable def weightMarker {m : ℕ} (p r : Perm m) (R : Rect m) : ℝ :=
  if raw p R=raw r R then 0 else 1

theorem log_bound (m : ℕ) (hm : 2 ≤ m) : Real.log (m:ℝ) ≤ Nat.clog 2 m := by
  have mp : 0 < (m:ℝ) := by positivity
  have m2 : (m:ℝ) ≤ (2:ℝ)^Nat.clog 2 m := by exact_mod_cast Nat.le_pow_clog (by decide : 1<2) m
  have t := Real.log_le_log mp m2
  rw [Real.log_pow] at t
  have lg : Real.log 2 ≤ 1 := by
    have t := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at t
    exact t
  exact t.trans (by simpa using mul_le_mul_of_nonneg_left lg (by positivity : (0:ℝ) ≤ Nat.clog 2 m))

theorem thresh (m : ℕ) (hm : 2 ≤ m) :
    (m : ℝ) * (1+(Nat.clog 2 m : ℝ)) <
      4*(Nat.sqrt (m*(1+Nat.clog 2 m)) : ℝ)^2 := by
  let a := m*(1+Nat.clog 2 m)
  have hb : 1≤a := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have c : 1 ≤ Nat.sqrt a := Nat.le_sqrt.mpr (by simpa using hb)
  have d := Nat.lt_succ_sqrt a
  have e : (a:ℝ) < ((Nat.sqrt a:ℝ)+1)^2 := by exact_mod_cast (show a < (Nat.sqrt a+1)^2 by simpa [pow_two] using d)
  have f : (1:ℝ) ≤ Nat.sqrt a := by exact_mod_cast c
  have H : (a:ℝ) < 4*(Nat.sqrt a:ℝ)^2 := by nlinarith
  simpa [a] using H

theorem common_tail {m N : ℕ} [MeasurableSpace (Rect m)] [MeasurableSingletonClass (Rect m)]
    (p r : Perm m) (e : ℝ) (he : 0≤e) :
    let ν : Measure (Rect m) := uniformOn Set.univ
    let μ : Measure (Fin N → Rect m) := Measure.pi (fun _ => ν)
    let V : ℝ := ∫ R : Rect m, marker p r R ∂ν
    μ.real {ω | e ≤ (N:ℝ)*V - dist ω p r} ≤ Real.exp (-e^2 / (2*((N:ℝ)/4))) := by
  classical
  intro ν μ V
  let X (j : Fin N) (ω : Fin N → Rect m) := V - marker p r (ω j)
  let c : NNReal := 1/4
  letI : IsProbabilityMeasure ν := by unfold ν; infer_instance
  letI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have bounded (j : Fin N) : HasSubgaussianMGF (X j) c μ := by
    let Y (ω : Fin N → Rect m) : ℝ := -marker p r (ω j)
    have em : Measurable (fun ω : Fin N → Rect m => ω j) := measurable_pi_apply _
    have meas : Measurable (fun R : Rect m => -marker p r R) := measurable_of_finite _
    have MY : Measurable Y := meas.comp em
    have hY : ∀ᵐ ω ∂μ, Y ω ∈ Set.Icc (-1 : ℝ) 0 := by
      apply ae_of_all
      intro ω
      unfold Y marker
      split <;> norm_num
    have res := hasSubgaussianMGF_of_mem_Icc MY.aemeasurable hY
    have I : ∫ ω, Y ω ∂μ = -V := by
      simp only [Y,V,← integral_neg]
      change (∫ ω, (fun R : Rect m => -marker p r R) (ω j) ∂μ) = _
      rw [← integral_map em.aemeasurable meas.aestronglyMeasurable]
      have pj : μ.map (fun ω => ω j) = ν := by
        unfold μ
        rw [Measure.pi_map_eval]
        simp [ν]
      rw [pj]
    rw [I] at res
    have ex : (fun ω => Y ω - -V) = X j := by funext ω; unfold X Y; ring
    rw [ex] at res
    convert res using 1
    ext
    norm_num [c]
  have ind : iIndepFun X μ := by
    exact iIndepFun_pi (X := fun _ R => V - marker p r R)
      (fun _ => (measurable_of_finite _ : Measurable (fun R : Rect m => V - marker p r R)).aemeasurable)
  have hh := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun ind (c := fun _ => c)
    (s := univ) (fun j _ => bounded j) he
  have eq (ω : Fin N → Rect m) : (∑ j : Fin N, X j ω) = (N:ℝ)*V - dist ω p r := by
    unfold X
    rw [sum_sub_distrib,marker_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simpa [eq,c,nsmul_eq_mul,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hh

theorem rare_tail {m N : ℕ} [MeasurableSpace (Rect m)] [MeasurableSingletonClass (Rect m)]
    (p r : Perm m) (s : ℝ)
    (hs : 1 ≤ s)
    (hr : (uniformOn (Set.univ : Set (Rect m))).real {R | raw p R=raw r R} ≤ 1/s) :
    let μ := Measure.pi (fun _ : Fin N => uniformOn (Set.univ : Set (Rect m)))
    μ.real {ω | 3*(N:ℝ)/4 ≤ (N:ℝ)-dist ω p r} ≤
      Real.exp (-(Real.log s)*(3*(N:ℝ)/4)) * (2:ℝ)^N := by
  classical
  intro μ
  let ν := uniformOn (Set.univ : Set (Rect m))
  have N0 : 0<s := zero_lt_one.trans_le hs
  letI : IsProbabilityMeasure ν := by unfold ν; infer_instance
  letI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let Z (i : Fin N) (ω : Fin N → Rect m) : ℝ := if raw p (ω i)=raw r (ω i) then 1 else 0
  let W (ω : Fin N → Rect m) := ∑ i : Fin N, Z i ω
  have hsum (ω : Fin N → Rect m) : W ω = (N:ℝ)-dist ω p r := by
    unfold W
    have h (i : Fin N) : Z i ω = 1-marker p r (ω i) := by
      unfold Z marker
      by_cases eq : raw p (ω i)=raw r (ω i) <;> simp [eq]
    simp_rw [h,sum_sub_distrib,marker_sum]
    simp
  have ind : iIndepFun Z μ := by
    exact iIndepFun_pi (X := fun _ R => if raw p R=raw r R then (1:ℝ) else 0)
      (fun _ => (measurable_of_finite _).aemeasurable)
  have fint {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      (P : Measure Ω) [IsFiniteMeasure P] (f : Ω → ℝ) : Integrable f P := by
    apply Integrable.of_bound (measurable_of_finite f).aestronglyMeasurable
      (∑ ω : Ω, ‖f ω‖)
    exact ae_of_all _ (fun ω => single_le_sum (fun i _ => norm_nonneg _) (mem_univ ω))
  have integ (i : Fin N) : Integrable (fun ω => Real.exp (Real.log s * Z i ω)) μ := fint _ _
  have eZ (i : Fin N) : mgf (Z i) μ (Real.log s) ≤ 2 := by
    let T : Set (Rect m) := {R | raw p R=raw r R}
    have em : Measurable (fun ω : Fin N → Rect m => ω i) := measurable_pi_apply i
    let g (R : Rect m) : ℝ := Real.exp (Real.log s * (if R∈T then 1 else 0))
    have gm : Measurable g := measurable_of_finite _
    have e : μ.map (fun ω => ω i)=ν := by unfold μ; rw [Measure.pi_map_eval]; simp [ν]
    have H : mgf (Z i) μ (Real.log s) = ∫ R, g R ∂ν :=
      (integral_map em.aemeasurable gm.aestronglyMeasurable).symm.trans (by rw [e])
    rw [H]
    have e' (R : Rect m) : g R = 1+(s-1)*T.indicator (1 : Rect m → ℝ) R := by
      unfold g
      by_cases h : R∈T <;> simp [h,Real.exp_log N0]
    simp_rw [e']
    rw [integral_add (integrable_const _) (fint _ _),integral_const,
      integral_const_mul,integral_indicator_one (Set.toFinite T).measurableSet]
    simp only [probReal_univ,smul_eq_mul,one_mul]
    have b : (s-1)*ν.real T ≤ (s-1)*(1/s) := mul_le_mul_of_nonneg_left hr (by linarith)
    have b' : (s-1)*(1/s) ≤ 1 := by
      rw [mul_one_div]
      exact (div_le_iff₀ N0).mpr (by linarith)
    linarith
  have hM : mgf W μ (Real.log s) ≤ (2:ℝ)^N := by
    have e : W = ∑ i ∈ (univ : Finset (Fin N)), Z i := by
      funext ω; simp [W,Finset.sum_apply]
    rw [e]
    rw [iIndepFun.mgf_sum ind (fun i => measurable_of_finite _)]
    · simpa using (prod_le_prod₀ (s := (univ : Finset (Fin N))) (fun i _ => mgf_nonneg)
        (fun i _ => eZ i))
  have b := measure_ge_le_exp_mul_mgf (X := W) (μ := μ) (t := Real.log s)
    (3*(N:ℝ)/4) (Real.log_nonneg hs) (fint _ _)
  simp_rw [hsum] at b
  exact b.trans (mul_le_mul_of_nonneg_left hM (Real.exp_nonneg _))

theorem collision_for_t {m k : ℕ} (p r : Perm m) (h : 12*k ≤ volumeOf p r)
    [MeasurableSpace (Rect m)] [MeasurableSingletonClass (Rect m)]
    (t : ℝ) (ht : 1 ≤ t) (hl : 8*t^2 ≤ (k:ℝ)) :
    (uniformOn (Set.univ : Set (Rect m))).real {R | raw p R=raw r R} ≤ 1/t := by
  have pos : 0 < t := zero_lt_one.trans_le ht
  have a : Real.exp (-(k:ℝ)/2) ≤ 1/(2*t) := by
    rw [neg_div,Real.exp_neg,one_div]
    apply (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
    have l := Real.add_one_le_exp ((k:ℝ)/2)
    nlinarith [mul_nonneg (show 0 ≤ t-1 by linarith) (show 0 ≤ t by positivity)]
  have b : (k.choose (k/2):ℝ)/2^k ≤ 1/(2*t) := by
    let z := (k.choose (k/2):ℝ)/2^k
    have hZ : 0 ≤ z := by positivity
    have c := choose_sqrt k
    change z^2 * ((k+1:ℕ):ℝ) ≤ 2 at c
    have kc : 8*t^2 ≤ ((k+1:ℕ):ℝ) := by push_cast; linarith
    have e := mul_le_mul_of_nonneg_left kc (sq_nonneg z)
    apply (le_div_iff₀ (by positivity)).mpr
    by_contra! no
    have x := mul_lt_mul_of_pos_left no (show 0 < z*(2*t) by linarith)
    nlinarith
  have eq : 1/(2*t)+1/(2*t) = 1/t := by field_simp; ring
  exact (small_collision_prob p r h).trans ((add_le_add a b).trans_eq eq)

theorem pow_exp {s : ℝ} (pos : 0 < s) (a : ℕ) :
    Real.exp (-(Real.log s)*(a:ℝ)) = (s^a)⁻¹ := by
  rw [show -(Real.log s)*(a:ℝ) = -((a:ℝ)*Real.log s) by ring,
    ← Real.log_pow,Real.exp_neg,Real.exp_log (pow_pos pos _)]

theorem log_under_sqrt (m : ℕ) (hm : 2^160 < m) :
    Nat.clog 2 m ≤ Nat.sqrt m := by
  let k := Nat.sqrt m
  have kk : 6 ≤ k := Nat.le_sqrt.mpr (by norm_num at hm ⊢; omega)
  have pw : ∀ j : ℕ, 6 ≤ j → (j+1)^2 ≤ 2^j := by
    apply Nat.le_induction
    · decide
    · intro j hj ih
      rw [pow_succ]
      have l : (j+1+1)^2 ≤ 2*(j+1)^2 := by nlinarith
      exact l.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ ih)
  exact (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
    ((Nat.lt_succ_sqrt' m).le.trans (pw k kk))

theorem card_pair_le (m : ℕ) :
    Fintype.card (Perm m × Perm m) ≤ m^(2*m) := by
  rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,show 2*m=m*2 by omega,pow_mul,pow_two]
  exact Nat.mul_le_mul (Nat.factorial_le_pow _) (Nat.factorial_le_pow _)

theorem finite_exponent_budget (m : ℕ) (hm : 2^160 < m) :
    (3*(12*(Nat.sqrt m):ℕ):ℝ)*Real.log m ≤ 72*(m:ℝ) := by
  have L := log_bound m (by omega)
  have H := log_under_sqrt m hm
  have H' : Real.log (m:ℝ) ≤ Nat.sqrt m := L.trans (by exact_mod_cast H)
  have K : ((Nat.sqrt m:ℕ):ℝ)^2 ≤ m := by exact_mod_cast Nat.sqrt_le' m
  push_cast
  have hh := mul_le_mul_of_nonneg_left H' (show 0 ≤ (Nat.sqrt m:ℝ) by positivity)
  nlinarith

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem bank_robust_prob {m : ℕ} (hm : 2 ≤ m) :
    ∃ bank : Fin (64*m) → Rect m, ∀ p r : Perm m, p≠r →
      64*m ≤ 4*dist bank p r + (2^100)*Nat.sqrt (m*(1+Nat.clog 2 m)) := by
  classical
  let N := 64*m
  let d := Nat.sqrt (m*(1+Nat.clog 2 m))
  let e : ℝ := (2^98)*d
  let C : ℕ := 2^100
  let L := Nat.clog 2 m
  let k : ℕ := Nat.sqrt m
  let cutoff : ℕ := 12*k
  by_cases hsmall : m ≤ 2^160
  · refine ⟨fun _ => (∅,∅),fun p r h => ?_⟩
    have d1 : 1≤d := Nat.le_sqrt.mpr (by
      change 1 ≤ m*(1+Nat.clog 2 m)
      exact (show 1 ≤ m by omega).trans (Nat.le_mul_of_pos_right _ (by omega)))
    have dr : (1:ℝ) ≤ d := by exact_mod_cast d1
    have hN : (m:ℝ) ≤ (2:ℝ)^160 := by exact_mod_cast hsmall
    have d2 := thresh m hm
    have d3 : (m:ℝ) < 4*(d:ℝ)^2 := by
      change (m:ℝ)*(1+(L:ℝ)) < 4*(d:ℝ)^2 at d2
      nlinarith [mul_nonneg (show 0≤(m:ℝ) by positivity) (show 0≤(L:ℝ) by positivity)]
    have H : (64:ℝ)*(m:ℝ) ≤ (C:ℝ)*(d:ℝ) := by
      have h : (m:ℝ) ≤ (2:ℝ)^81*d := by
        by_contra! h
        have e₁ := mul_lt_mul_of_pos_left h (show 0 < (m:ℝ) by positivity)
        have e₂ := mul_lt_mul_of_pos_right h (show 0 < (2:ℝ)^81*(d:ℝ) by positivity)
        have e₃ := mul_le_mul_of_nonneg_left hN (show 0 ≤ (m:ℝ) by positivity)
        norm_num at *
        nlinarith [mul_lt_mul_of_pos_left d3 (show (0:ℝ)<2^160 by positivity)]
      have h' := mul_le_mul_of_nonneg_left h (show (0:ℝ)≤64 by norm_num)
      exact h'.trans (by dsimp [C]; norm_num; nlinarith)
    have H' : 64*m ≤ C*d := by exact_mod_cast H
    exact H'.trans (Nat.le_add_left _ _)
  have hmBig : 2^160 < m := by omega
  letI : MeasurableSpace (Rect m) := ⊤
  letI : MeasurableSingletonClass (Rect m) := ⟨fun _ => trivial⟩
  let ν : Measure (Rect m) := uniformOn Set.univ
  let μ : Measure (Fin N → Rect m) := Measure.pi (fun _ => ν)
  letI : IsProbabilityMeasure ν := by unfold ν; infer_instance
  letI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let V (p r : Perm m) : ℝ := ∫ R : Rect m, marker p r R ∂ν
  let err (p r : Perm m) : Set (Fin N → Rect m) :=
    {ω | ¬ N ≤ 4*dist ω p r + C*d}
  let eps := e^2 / (32*(m:ℝ))
  have mp : 0 < (m:ℝ) := by positivity
  let smallK : ℕ := 12*(2^20)
  have hE : (3*(smallK:ℝ)+2)*(1+(L:ℝ)) < eps := by
    apply (lt_div_iff₀ (by positivity)).mpr
    have w := thresh m hm
    change (m:ℝ)*(1+(L:ℝ)) < 4*(d:ℝ)^2 at w
    dsimp only [e,smallK]
    norm_num
    nlinarith only [w,show 0 ≤ (d:ℝ)^2 by positivity]
  have tailBound (p r : Perm m) (a : ℝ) (ha : 0 ≤ a)
      (incl : err p r ⊆ {ω | a ≤ (N:ℝ)*V p r - dist ω p r}) :
      μ.real (err p r) ≤ Real.exp (-a^2/(32*(m:ℝ))) := by
    have ht := common_tail (N := N) p r a ha
    have en : (2*((N:ℝ)/4)) = 32*(m:ℝ) := by simp [N]; ring
    exact (measureReal_mono incl (measure_ne_top μ _)).trans (by simpa only [en] using ht)
  have tol (p r : Perm m) (hpr : p≠r) :
      μ.real (err p r) ≤ Real.exp (-eps) := by
    have hV : 1/4 ≤ V p r := prob_good p r hpr
    have sb : err p r ⊆ {ω | e ≤ (N:ℝ)*V p r - dist ω p r} := by
      intro ω h
      have h : (4:ℝ)*dist ω p r + (C:ℝ)*d < N := by exact_mod_cast (Nat.lt_of_not_ge h)
      have mV := mul_le_mul_of_nonneg_left hV (show 0≤(N:ℝ) by positivity)
      change e ≤ (N:ℝ)*V p r - dist ω p r
      dsimp [e,C] at *
      norm_num at *
      linarith
    simpa only [eps,neg_div] using tailBound p r e (by positivity) sb
  have keep_out (p r : Perm m) (h : 12*(2^20) ≤ volumeOf p r) :
      μ.real (err p r) ≤ Real.exp (-69*(m:ℝ)) := by
    have non : ν.real {R | raw p R=raw r R} ≤ 1/(256:ℝ) :=
      collision_for_t p r h 256 (by norm_num) (by norm_num)
    have v : 1 - 1/(256:ℝ) ≤ V p r := by
      let T : Set (Rect m) := {R | raw p R=raw r R}
      have h : marker p r = (fun R => 1-T.indicator (1 : Rect m → ℝ) R) := by
        funext R
        unfold marker T
        by_cases he : raw p R=raw r R <;> simp [he]
      unfold V
      rw [h,integral_sub (integrable_const _)
        (show Integrable (fun R : Rect m => T.indicator (1 : Rect m → ℝ) R) ν from
          (integrable_const (1:ℝ)).indicator (Set.toFinite T).measurableSet),
        integral_const,integral_indicator_one (Set.toFinite T).measurableSet]
      simp only [probReal_univ,smul_eq_mul,one_mul]
      linarith
    have incl : err p r ⊆ {ω | 47*(m:ℝ) ≤ (N:ℝ)*V p r - dist ω p r} := by
      intro ω h
      have H : (4:ℝ)*dist ω p r + (C:ℝ)*d < N := by exact_mod_cast (Nat.lt_of_not_ge h)
      have hv := mul_le_mul_of_nonneg_left v (show 0 ≤ (N:ℝ) by positivity)
      change 47*(m:ℝ) ≤ (N:ℝ)*V p r - dist ω p r
      have dpos : 0 ≤ (C:ℝ)*d := by positivity
      have eq : (N:ℝ)=64*(m:ℝ) := by simp [N]
      rw [eq] at H hv ⊢
      linarith
    have B := tailBound p r (47*(m:ℝ)) (by positivity) incl
    apply B.trans (Real.exp_le_exp.mpr _)
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have owner (S : ↥(nearSignatures m cutoff)) :
      ∃ p r : Perm m, (p≠r ∧ signature p r = S.val) ∧ volumeOf p r < cutoff := by
    obtain ⟨x,hx,h⟩ := mem_image.mp S.property
    exact ⟨x.1,x.2,⟨(mem_filter.mp hx).2.1,h⟩,(mem_filter.mp hx).2.2⟩
  let P (S : ↥(nearSignatures m cutoff)) := Classical.choose (owner S)
  let R (S : ↥(nearSignatures m cutoff)) := Classical.choose (Classical.choose_spec (owner S))
  have own (S : ↥(nearSignatures m cutoff)) : (P S≠R S ∧ signature (P S) (R S)=S.val) ∧ volumeOf (P S) (R S) < cutoff :=
    Classical.choose_spec (Classical.choose_spec (owner S))
  let tiny := {S : ↥(nearSignatures m cutoff) // volumeOf (P S) (R S) < smallK}
  let med := {S : ↥(nearSignatures m cutoff) // smallK ≤ volumeOf (P S) (R S)}
  have tiny_bound : μ.real (⋃ S : tiny, err (P S.val) (R S.val)) < 1/4 := by
    have Nsmall : Fintype.card tiny ≤ m^(3*smallK) := by
      let e : tiny → ↥(nearSignatures m smallK) := fun S =>
        ⟨S.val.val,mem_image.mpr ⟨(P S.val,R S.val),
          mem_filter.mpr ⟨mem_univ _,(own S.val).1.1,S.property⟩,(own S.val).1.2⟩⟩
      have inj : Injective e := by
        intro x y h
        have h₀ (z : tiny) : (e z).val = z.val.val := rfl
        have H : x.val.val=y.val.val := (h₀ x).symm.trans
          ((congrArg (fun w : ↥(nearSignatures m smallK) => w.val) h).trans (h₀ y))
        exact Subtype.ext (Subtype.ext H)
      exact (Fintype.card_le_of_injective e inj).trans ((Fintype.card_coe _).trans_le (near_count m smallK hm))
    calc
      _ ≤ ∑ S : tiny, μ.real (err (P S.val) (R S.val)) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : tiny, Real.exp (-eps) := sum_le_sum (fun S _ => tol _ _ (own S.val).1.1)
      _ ≤ (m:ℝ)^(3*smallK)*Real.exp (-eps) := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        exact_mod_cast Nsmall
      _ < 1/4 := by
        rw [← Real.exp_log (pow_pos mp _),Real.log_pow,← Real.exp_add]
        have log := log_bound m hm
        have h₁ : ((3*smallK : ℕ):ℝ)*Real.log m + -eps < -3 := by
          push_cast
          have kp : (1:ℝ) ≤ smallK := by norm_num [smallK]
          have bound := mul_le_mul_of_nonneg_left log (show 0≤3*(smallK:ℝ) by positivity)
          nlinarith [show 0≤(L:ℝ) by positivity]
        exact (Real.exp_lt_exp.mpr h₁).trans_le (by
          rw [Real.exp_neg]
          have h := Real.add_one_le_exp (3:ℝ)
          norm_num at h
          simpa only [one_div] using (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).2 h)
  have middle_bound : μ.real (⋃ S : med, err (P S.val) (R S.val)) < 1/4 := by
    have kcard : Fintype.card med ≤ m^(3*cutoff) := by
      exact ((Fintype.card_le_of_injective (fun S : med => S.val) Subtype.val_injective).trans_eq
        (Fintype.card_coe _)).trans (near_count m cutoff hm)
    calc
      _ ≤ ∑ S : med, μ.real (err (P S.val) (R S.val)) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : med, Real.exp (-69*(m:ℝ)) := sum_le_sum (fun S _ => keep_out _ _ S.property)
      _ ≤ (m:ℝ)^(3*cutoff)*Real.exp (-69*(m:ℝ)) := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast kcard) (by positivity)
      _ < 1/4 := by
        rw [← Real.exp_log (pow_pos mp _),Real.log_pow,← Real.exp_add]
        have log := log_bound m hm
        have l : (L:ℝ) ≤ k := by exact_mod_cast log_under_sqrt m hmBig
        have kl : (k:ℝ)^2 ≤ m := by exact_mod_cast Nat.sqrt_le' m
        have small : ((3*cutoff : ℕ):ℝ)*Real.log m ≤ 36*(m:ℝ) := by
          have hj := mul_le_mul_of_nonneg_left (log.trans l) (show 0 ≤ (k:ℝ) by positivity)
          push_cast
          unfold cutoff
          push_cast
          change 3*(12*(k:ℝ))*Real.log m ≤ _
          nlinarith
        have h₁ : ((3*cutoff : ℕ):ℝ)*Real.log m + -69*(m:ℝ) < -3 := by
          linarith [show (2:ℝ) ≤ m by exact_mod_cast hm]
        exact (Real.exp_lt_exp.mpr h₁).trans_le (by
          rw [Real.exp_neg]
          rw [one_div]
          apply (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).2
          convert Real.add_one_le_exp (3:ℝ) using 1 <;> norm_num)
  let far := {x : Perm m × Perm m // cutoff ≤ volumeOf x.1 x.2}
  have far_bound : μ.real (⋃ x : far, err x.val.1 x.val.2) < 1/2 := by
    let s := Real.sqrt (Real.sqrt (m:ℝ))/8
    have m0 : (2:ℝ)^160 < m := by exact_mod_cast hmBig
    have sqrt2 : Real.sqrt (m:ℝ) ^ 2 = m := Real.sq_sqrt (by positivity)
    have sqrt4 : Real.sqrt (Real.sqrt (m:ℝ)) ^ 2 = Real.sqrt (m:ℝ) := Real.sq_sqrt (by positivity)
    have k0 : (1:ℝ) ≤ k := by exact_mod_cast (Nat.sqrt_pos.mpr (show 0 < m by omega))
    have half : Real.sqrt (m:ℝ) ≤ 2*(k:ℝ) := by
      have hk := Nat.lt_succ_sqrt' m
      have hk' : (m:ℝ) < ((k:ℝ)+1)^2 := by exact_mod_cast hk
      by_contra! he
      have d := mul_lt_mul_of_pos_right he (show 0<Real.sqrt (m:ℝ) by positivity)
      have e := mul_lt_mul_of_pos_left he (show 0<2*(k:ℝ) by positivity)
      nlinarith
    have s1 : 1 ≤ s := by
      by_contra! h
      have w : Real.sqrt (Real.sqrt (m:ℝ)) < 8 := by unfold s at h; linarith
      nlinarith [sq_nonneg (Real.sqrt (m:ℝ)),Real.sqrt_nonneg (m:ℝ),
        Real.sqrt_nonneg (Real.sqrt (m:ℝ)),mul_nonneg
          (sub_nonneg.mpr w.le) (by positivity : 0≤Real.sqrt (Real.sqrt (m:ℝ))+8)]
    have fit : 8*s^2 ≤ k := by
      unfold s
      rw [div_pow,sqrt4]
      linarith
    have small (p r : Perm m) (h : cutoff ≤ volumeOf p r) :
        ν.real {R | raw p R=raw r R} ≤ 1/s := by
      exact collision_for_t p r h s s1 fit
    have each (x : far) : μ.real (err x.val.1 x.val.2) ≤
        Real.exp (-(Real.log s)*(3*(N:ℝ)/4)) * (2:ℝ)^N := by
      apply (measureReal_mono (s₂ := {ω | 3*(N:ℝ)/4 ≤ (N:ℝ)-dist ω x.val.1 x.val.2}) _
        (measure_ne_top μ _)).trans
      · exact rare_tail (N := N) x.val.1 x.val.2 s s1 (small _ _ x.property)
      · intro ω h
        have E : (4:ℝ)*dist ω x.val.1 x.val.2 + (C:ℝ)*d < N := by exact_mod_cast (Nat.lt_of_not_ge h)
        change 3*(N:ℝ)/4 ≤ (N:ℝ)-dist ω x.val.1 x.val.2
        have H : 0≤(C:ℝ)*(d:ℝ) := by positivity
        linarith
    have bound :
        (Fintype.card (Perm m × Perm m) : ℝ) *
          (Real.exp (-(Real.log s)*(3*(N:ℝ)/4)) * (2:ℝ)^N) < 1/2 := by
      have mp : 0 < (m:ℝ) := by positivity
      have spos : 0<s := zero_lt_one.trans_le s1
      have log4 : Real.log s = (Real.log (m:ℝ))/4 - Real.log 8 := by
        unfold s
        rw [Real.log_div (by positivity) (by norm_num),Real.log_sqrt (by positivity),
          Real.log_sqrt (by positivity)]
        ring
      have log2 : Real.log 2 ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
        norm_num at h
        exact h
      have log8 : Real.log 8 ≤ 3 := by
        rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]
        norm_num
        linarith
      have logbig : 80 < Real.log (m:ℝ) := by
        have h := Real.log_lt_log (show (0:ℝ)<2^160 by positivity) m0
        rw [Real.log_pow] at h
        have loglo : 1/2 ≤ Real.log 2 := by
          have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
          norm_num at h
          exact h
        norm_num at h
        linarith
      have en : (N:ℝ)=64*(m:ℝ) := by simp [N]
      have hc : (Fintype.card (Perm m × Perm m) : ℝ) ≤ (m:ℝ)^(2*m) := by exact_mod_cast card_pair_le m
      calc
        _ ≤ (m:ℝ)^(2*m) * (Real.exp (-(Real.log s)*(3*(N:ℝ)/4)) * (2:ℝ)^N) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        _ = Real.exp ((2*m:ℕ)*(Real.log (m:ℝ))-(Real.log s)*(3*(N:ℝ)/4) + (N:ℝ)*Real.log 2) := by
          rw [Real.exp_add,Real.exp_sub,← Real.log_pow,← Real.log_pow,Real.exp_log (pow_pos mp _),
            Real.exp_log (by positivity : 0 < (2:ℝ)^N)]
          simp only [div_eq_mul_inv]
          rw [← Real.exp_neg]
          simp only [neg_mul]
          ring
        _ < 1/2 := by
          have h : ((2*m:ℕ):ℝ)*Real.log (m:ℝ)-(Real.log s)*(3*(N:ℝ)/4)+(N:ℝ)*Real.log 2 < -1 := by
            rw [en,log4]
            push_cast
            nlinarith [mul_lt_mul_of_pos_left logbig mp,
              mul_le_mul_of_nonneg_right log8 mp.le,mul_le_mul_of_nonneg_right log2 mp.le]
          exact (Real.exp_lt_exp.mpr h).trans_le (by
            rw [Real.exp_neg,one_div]
            apply (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).2
            convert Real.add_one_le_exp (1:ℝ) using 1 <;> norm_num)
    calc
      _ ≤ ∑ x : far, μ.real (err x.val.1 x.val.2) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : far, Real.exp (-(Real.log s)*(3*(N:ℝ)/4)) * (2:ℝ)^N := sum_le_sum (fun x _ => each x)
      _ ≤ (Fintype.card (Perm m × Perm m) : ℝ) *
          (Real.exp (-(Real.log s)*(3*(N:ℝ)/4)) * (2:ℝ)^N) := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        have h : Fintype.card far ≤ Fintype.card (Perm m × Perm m) :=
          Fintype.card_le_of_injective (fun x : far => x.val) Subtype.val_injective
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
      _ < _ := bound
  let E := ((⋃ S : tiny, err (P S.val) (R S.val)) ∪ (⋃ S : med, err (P S.val) (R S.val))) ∪
    (⋃ x : far, err x.val.1 x.val.2)
  have hE' : μ.real E < 1 := by
    exact (measureReal_union_le _ _).trans_lt (by
      have h := measureReal_union_le (μ := μ) (⋃ S : tiny, err (P S.val) (R S.val))
        (⋃ S : med, err (P S.val) (R S.val))
      linarith)
  have ex : ∃ ω : Fin N → Rect m, ω ∉ E := by
    by_contra! h
    have eq : E = Set.univ := Set.eq_univ_of_forall h
    have en : μ.real Set.univ = 1 := by simp [Measure.real]
    rw [eq,en] at hE'
    exact (lt_irrefl _ hE')
  obtain ⟨ω,hω⟩ := ex
  refine ⟨ω,fun p r neq => ?_⟩
  by_contra H
  apply hω
  by_cases h : cutoff ≤ volumeOf p r
  · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨(p,r),h⟩,H⟩)
  · let S : ↥(nearSignatures m cutoff) :=
      ⟨signature p r,mem_image.mpr ⟨(p,r),mem_filter.mpr ⟨mem_univ _,neq,Nat.lt_of_not_ge h⟩,rfl⟩⟩
    have eq : dist ω (P S) (R S) = dist ω p r := by
      unfold dist
      apply congrArg Finset.card
      ext j
      simpa only [mem_filter,mem_univ,true_and] using signature_test (own S).1.2 (ω j)
    have H' : ω∈err (P S) (R S) := by change ¬ N ≤ _+C*d; rwa [eq]
    by_cases hs : volumeOf (P S) (R S) < smallK
    · exact Or.inl (.inl (Set.mem_iUnion.mpr ⟨⟨S,hs⟩,H'⟩))
    · exact Or.inl (.inr (Set.mem_iUnion.mpr ⟨⟨S,by omega⟩,H'⟩))

end RectBank

open Finset Function

abbrev Word (m : ℕ) := Finset (Fin m)
abbrev Perm (m : ℕ) := RectBank.Perm m
abbrev Rect (m : ℕ) := RectBank.Rect m

noncomputable def mass {A : Type} [Fintype A] (S : Finset A) : ℝ :=
  (S.card : ℝ)/Fintype.card A

theorem mass_nonneg {A : Type} [Fintype A] (S : Finset A) : 0 ≤ mass S := by unfold mass; positivity

theorem mass_le_one {A : Type} [Fintype A] [Nonempty A] (S : Finset A) : mass S ≤ 1 := by
  unfold mass
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast card_le_univ S

noncomputable def hits {A : Type} (S : Finset A) {n : ℕ} (w : Fin n → A) : Finset (Fin n) := by
  classical
  exact univ.filter (fun j => w j ∈ S)

noncomputable def bad {A : Type} [Fintype A] (S : Finset A) (n u : ℕ) : Finset (Fin n → A) := by
  classical
  exact univ.filter (fun w => (hits S w).card ≤ u)

theorem rare {A : Type} [Fintype A] [Nonempty A] (S : Finset A) (n u : ℕ) :
    mass (bad S n u) ≤ Real.exp ((u : ℝ)-(n : ℝ)*mass S/2) := by
  classical
  let w (x : A) : ℝ := if x∈S then 1/2 else 1
  have wn (x : A) : 0 ≤ w x := by unfold w; split <;> norm_num
  have prodW (f : Fin n → A) : (∏ i, w (f i)) = (1/2 : ℝ)^(hits S f).card := by
    unfold w
    rw [← prod_filter,prod_const]
    rfl
  have hsum : ((bad S n u).card : ℝ) ≤
      (2 : ℝ)^u * (∑ x : A, w x)^n := by
    rw [Fintype.sum_pow,Finset.mul_sum]
    have h : ((bad S n u).card : ℝ) = ∑ f : Fin n → A, if f∈bad S n u then 1 else 0 := by
      rw [← sum_filter]
      simp
    rw [h]
    apply sum_le_sum
    intro f _
    by_cases hf : f∈bad S n u
    · have hu := (mem_filter.mp hf).2
      rw [ite_eq_left hf,prodW,one_div_pow,← div_eq_mul_one_div]
      apply (one_le_div (by positivity)).mpr
      exact pow_le_pow_right₀ (by norm_num) hu
    · rw [ite_eq_right hf]
      exact mul_nonneg (by positivity) (prod_nonneg (fun i _ => wn (f i)))
  have normW : (∑ x : A, w x)/(Fintype.card A : ℝ) = 1-mass S/2 := by
    have hw (x : A) : w x=1-(if x∈S then (1:ℝ)/2 else 0) := by
      by_cases h : x∈S <;> simp [w,h] <;> norm_num
    simp only [hw,sum_sub_distrib]
    rw [← sum_filter]
    have hn : (univ.filter (· ∈ S) : Finset A)=S := by ext x; simp
    rw [hn,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,mul_one]
    unfold mass
    field_simp
  have natmass : mass (bad S n u) ≤ (2 : ℝ)^u * (1-mass S/2)^n := by
    unfold mass at ⊢
    rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    have hc : 0 < (Fintype.card A : ℝ)^n := by positivity
    have h := (div_le_div_of_nonneg_right hsum hc.le)
    rw [mul_div_assoc,← div_pow,normW] at h
    simpa only [mass] using h
  have hnon : 0 ≤ 1-mass S/2 := by linarith only [mass_le_one S]
  calc
    mass (bad S n u) ≤ (2 : ℝ)^u * (1-mass S/2)^n := natmass
    _ ≤ (Real.exp 1)^u * (Real.exp (-mass S/2))^n := by
      apply mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)]) _)
        (pow_le_pow_left₀ hnon (by linarith [Real.add_one_le_exp (-mass S/2)]) _)
        (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
      congr 1
      ring

abbrev Color (s : ℕ) := Fin (2*(s+1))
abbrev Pick (m s : ℕ) := Fin m → Color s

def zeroColor (s : ℕ) : Color s := ⟨0,by omega⟩

def picked {m s : ℕ} (p : Pick m s) : Word m :=
  univ.filter (fun i => p i=zeroColor s)

noncomputable def isolate {m s : ℕ} (i : Fin m) (T : Word m) : Finset (Pick m s) := by
  classical
  exact univ.filter (fun p => i∈picked p ∧ Disjoint (picked p) T)

theorem card_constraints {I A : Type} [Fintype I] [Fintype A] (C : I → Finset A)
    (S : Finset (I→A)) (he : ∀ p, p∈S ↔ ∀ i, p i∈C i) :
    S.card = ∏ i, (C i).card := by
  classical
  let e : ↥S ≃ ∀ i : I, ↥(C i) :=
    ⟨fun p i => ⟨p.val i,(he p.val).mp p.property i⟩,
      fun p => ⟨fun i => (p i).val,(he _).mpr (fun i => (p i).property)⟩,
      fun _ => rfl,fun _ => rfl⟩
  simpa only [Fintype.card_coe,Fintype.card_pi] using Fintype.card_congr e

theorem isolate_mass {m s : ℕ} (i : Fin m) (T : Word m) (hi : i∉T) (ht : T.card ≤ s) :
    (1:ℝ)/(4*((s:ℝ)+1)) ≤ mass (isolate (s:=s) i T) := by
  classical
  let Q := 2*(s+1)
  let C (j : Fin m) : Finset (Color s) :=
    if j=i then {zeroColor s} else if j∈T then univ.erase (zeroColor s) else univ
  have eqCard := card_constraints C (isolate (s:=s) i T) (fun f => by
    simp only [isolate,mem_filter,mem_univ,true_and,picked,disjoint_left]
    constructor
    · rintro ⟨hF,hD⟩ j
      by_cases h : j=i
      · subst j; simpa [C] using hF
      · by_cases h' : j∈T
        · have e : f j≠zeroColor s := fun hh => hD hh h'
          simp [C,h,h',e]
        · simp [C,h,h']
    · intro h
      refine ⟨by simpa [C] using h i,fun j hj ht' => ?_⟩
      have he : j≠i := fun hh => hi (hh ▸ ht')
      have hv := h j
      simp [C,he,ht',hj] at hv)
  have hQ : 0 < (Q:ℝ) := by dsimp [Q]; positivity
  have hQQ : 2 ≤ (Q:ℝ) := by exact_mod_cast (show 2≤Q by dsimp [Q]; omega)
  have aux : mass (isolate (s:=s) i T) = (1/(Q:ℝ))*(1-1/(Q:ℝ))^T.card := by
    unfold mass
    rw [eqCard,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    change ((↑(∏ j, (C j).card) : ℝ) / ↑(Q^m))=_
    push_cast
    have hP : (Q:ℝ)^m = ∏ _ : Fin m, (Q:ℝ) := by simp
    rw [hP,← prod_div_distrib,← mul_prod_erase _ _ (mem_univ i)]
    have hCi : (C i).card=1 := by simp [C]
    rw [hCi,Nat.cast_one]
    congr 1
    have each (j : Fin m) (hj : j∈(univ : Finset (Fin m)).erase i) :
        ((C j).card : ℝ)/(Q:ℝ) = if j∈T then 1-1/(Q:ℝ) else 1 := by
      have hn := (mem_erase.mp hj).1
      by_cases h : j∈T
      · have hc : (C j).card=Q-1 := by
          simp [C,hn,h,card_erase_of_mem (mem_univ (zeroColor s)),Q]
        rw [hc,ite_eq_left h,Nat.cast_sub (by dsimp [Q]; omega),Nat.cast_one,sub_div,div_self hQ.ne']
      · have hc : (C j).card=Q := by simp [C,hn,h,Q]
        rw [hc,ite_eq_right h,div_self hQ.ne']
    rw [prod_congr rfl each,← prod_filter]
    have he : ((univ : Finset (Fin m)).erase i).filter (·∈T) = T := by
      ext j
      by_cases hj : j∈T
      · have hn : j≠i := fun hh => hi (hh ▸ hj)
        simp [hj,hn]
      · simp [hj]
    rw [he,prod_const]
  have hHalf : (1/2 : ℝ) ≤ (1-1/(Q:ℝ))^T.card := by
    have hl : 0 ≤ 1-1/(Q:ℝ) := by
      have h : (1:ℝ)/(Q:ℝ) ≤ 1 := (div_le_one hQ).mpr (by linarith)
      linarith
    have hh : (T.card:ℝ)/(Q:ℝ) ≤ 1/2 := by
      apply (div_le_iff₀ hQ).mpr
      have h : (T.card:ℝ) ≤ s := by exact_mod_cast ht
      dsimp [Q]
      push_cast
      linarith
    have h := one_add_mul_sub_le_pow (show (-1:ℝ) ≤ 1-1/(Q:ℝ) by linarith) T.card
    have he : (1:ℝ)+(T.card:ℝ)*((1-1/(Q:ℝ))-1)=1-(T.card:ℝ)/(Q:ℝ) := by ring
    rw [he] at h
    exact (by linarith : (1/2:ℝ) ≤ 1-(T.card:ℝ)/(Q:ℝ)).trans h
  rw [aux]
  have e : (1:ℝ)/(4*((s:ℝ)+1)) = (1/(Q:ℝ))*(1/2) := by
    have h : (Q:ℝ) = 2*((s:ℝ)+1) := by dsimp [Q]; push_cast; ring
    rw [h]
    field_simp [show (s:ℝ)+1 ≠ 0 by positivity]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left hHalf (by positivity)

abbrev Constraint (m s : ℕ) :=
  {p : Fin m × Word m // p.1∉p.2 ∧ p.2.card ≤ s}

theorem constraint_card (m s : ℕ) : Fintype.card (Constraint m s) ≤ (m+2)^(s+1) := by
  classical
  let put (p : Constraint m s) (j : Fin s) : Option (Fin m) :=
    if h : j.val < p.val.2.card then some ((p.val.2.equivFin.symm ⟨j.val,h⟩).val) else none
  have read (p : Constraint m s) (i : Fin m) : i ∈ p.val.2 ↔ ∃ j : Fin s, put p j = some i := by
    constructor
    · intro h
      let j := p.val.2.equivFin ⟨i,h⟩
      let j' := j.castLE p.property.2
      exact ⟨j',by simp [put,j',j.isLt,j]⟩
    · rintro ⟨j,hj⟩
      by_cases ht : j.val < p.val.2.card
      · have he : (p.val.2.equivFin.symm ⟨j.val,ht⟩).val=i := by simpa [put,ht] using hj
        exact he ▸ (p.val.2.equivFin.symm ⟨j.val,ht⟩).property
      · simp [put,ht] at hj
  let e (p : Constraint m s) : Fin m × (Fin s → Option (Fin m)) := (p.val.1,put p)
  have hinj : Injective e := by
    intro p q h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun a : Fin m × (Fin s → Option (Fin m)) => a.1) h
    · ext i
      rw [read p i,read q i]
      exact Iff.of_eq (congrArg (fun f : Fin s → Option (Fin m) => ∃ j, f j = some i) (congrArg Prod.snd h))
  have h := Fintype.card_le_of_injective e hinj
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_option,Fintype.card_fin] at h
  calc
    _ ≤ m*(m+1)^s := h
    _ ≤ (m+2)*(m+2)^s := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by rw [pow_succ,Nat.mul_comm]

theorem mass_union_le {A B : Type} [Fintype A] [Fintype B] (S : Finset B) (E : B → Finset A)
    [DecidableEq A] : mass (S.biUnion E) ≤ ∑ c∈S, mass (E c) := by
  unfold mass
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_biUnion_le (s := S) (t := E)

noncomputable def witnesses {m n : ℕ} (pool : Fin n → Word m) (i : Fin m) (T : Word m) :
    Finset (Fin n) := by
  classical
  exact univ.filter (fun j => i∈pool j ∧ Disjoint (pool j) T)

set_option maxHeartbeats 800000 in
theorem pool_bank (m s h : ℕ) :
    ∃ (n : ℕ) (pool : Fin n → Word m),
      n ≤ 32*((s+1)^2*Nat.clog 2 (m+2)+(s+1)*(h+1)) ∧
      ∀ i T, i∉T → T.card ≤ s → 2*h < (witnesses pool i T).card := by
  classical
  letI : Nonempty (Pick m s) := ⟨fun _ => zeroColor s⟩
  let L := Nat.clog 2 (m+2)
  let N := 32*((s+1)^2*L+(s+1)*(h+1))
  let E (c : Constraint m s) := isolate (s:=s) c.val.1 c.val.2
  let failure (c : Constraint m s) := bad (E c) N (2*h)
  let all := (univ : Finset (Constraint m s)).biUnion failure
  let q : ℝ := -((s:ℝ)+1)*(L:ℝ)-1
  have each (c : Constraint m s) : mass (failure c) ≤ Real.exp q := by
    refine (rare (E c) N (2*h)).trans (Real.exp_le_exp.mpr ?_)
    have e := isolate_mass (s:=s) c.val.1 c.val.2 c.property.1 c.property.2
    have hE := mul_le_mul_of_nonneg_left e (show (0:ℝ)≤N by positivity)
    have hDiv : (N:ℝ)*(1/(4*((s:ℝ)+1)))/2=4*(((s:ℝ)+1)*(L:ℝ)+(h:ℝ)+1) := by
      dsimp only [N]
      push_cast
      have nz : (s:ℝ)+1 ≠ 0 := by positivity
      field_simp [nz]
      ring
    have hh : 4*(((s:ℝ)+1)*(L:ℝ)+(h:ℝ)+1) ≤ (N:ℝ)*mass (E c)/2 := by
      rw [← hDiv]
      linarith only [hE]
    dsimp only [q]
    push_cast
    linarith only [hh,mul_nonneg (show (0:ℝ)≤(s:ℝ)+1 by positivity) (show (0:ℝ)≤L by positivity),
      show (0:ℝ)≤h by positivity]
  have hAll : mass all < 1 := by
    calc
      _ ≤ ∑ c : Constraint m s, mass (failure c) := mass_union_le _ _
      _ ≤ ∑ _c : Constraint m s, Real.exp q := sum_le_sum (fun c _ => each c)
      _ ≤ (((m+2:ℕ):ℝ)^(s+1))*Real.exp q := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        exact_mod_cast constraint_card m s
      _ ≤ Real.exp (-1) := by
        rw [← Real.exp_log (show (0:ℝ)<(m+2:ℕ) by positivity),← Real.exp_nat_mul,← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hLog := RectBank.log_bound (m+2) (by omega)
        change Real.log ((m+2:ℕ):ℝ) ≤ L at hLog
        have h := mul_le_mul_of_nonneg_left hLog (show (0:ℝ)≤((s+1:ℕ):ℝ) by positivity)
        dsimp only [q]
        push_cast at h ⊢
        linarith only [h]
      _ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have exists_bank : ∃ f : Fin N → Pick m s, f ∉ all := by
    by_contra! he
    have h : all=univ := eq_univ_of_forall he
    rw [h,mass,card_univ,div_self (by positivity)] at hAll
    exact (lt_irrefl _) hAll
  obtain ⟨f,hAvoid⟩ := exists_bank
  refine ⟨N,fun j => picked (f j),le_rfl,fun i T hi ht => ?_⟩
  let c : Constraint m s := ⟨(i,T),hi,ht⟩
  have hn : f ∉ failure c := fun he => hAvoid (mem_biUnion.mpr ⟨c,mem_univ _,he⟩)
  have e₀ : hits (E c) f = witnesses (fun j => picked (f j)) i T := by
    ext j
    simp [hits,E,c,isolate,witnesses]
  have hFail : ¬ (hits (E c) f).card ≤ 2*h := fun he => hn (mem_filter.mpr ⟨mem_univ _,he⟩)
  rwa [e₀,not_le] at hFail

def splitCut : ℕ := (2*(2^100)^2)^2+2^160

theorem absorb_core (Q m : ℕ) (hQ : 0 < Q) (hm : 2^160 < m) (hS : (2*Q^2)^2 ≤ m) :
    Q*Nat.sqrt (m*(1+Nat.clog 2 m)) ≤ m := by
  let d := Nat.sqrt m
  have dLarge : 2*Q^2 ≤ d := Nat.le_sqrt'.mpr hS
  have hd : 1 ≤ d := (Nat.succ_le_of_lt (show 0 < 2*Q^2 by positivity)).trans dLarge
  have hlog := RectBank.log_under_sqrt m hm
  change Nat.clog 2 m ≤ d at hlog
  have bound : Q^2*(1+Nat.clog 2 m) ≤ m := by
    have ht : 1+Nat.clog 2 m ≤ 2*d := by omega
    calc
      _ ≤ Q^2*(2*d) := Nat.mul_le_mul_left _ ht
      _ = (2*Q^2)*d := by ring
      _ ≤ d^2 := by simpa [pow_two] using Nat.mul_le_mul_right d dLarge
      _ ≤ m := Nat.sqrt_le' m
  let e := Nat.sqrt (m*(1+Nat.clog 2 m))
  have hs : (Q*e)^2 ≤ m^2 := by
    calc
      _ = Q^2*e^2 := by ring
      _ ≤ Q^2*(m*(1+Nat.clog 2 m)) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
      _ = m*(Q^2*(1+Nat.clog 2 m)) := by ring
      _ ≤ m^2 := by simpa [pow_two] using Nat.mul_le_mul_left m bound
  simpa only [Nat.sqrt_eq'] using Nat.le_sqrt'.mpr hs

theorem absorb {m : ℕ} (hm : splitCut < m) :
    (2^100)*Nat.sqrt (m*(1+Nat.clog 2 m)) ≤ m := by
  have h₁ : 2^160 ≤ splitCut := Nat.le_add_left _ _
  have h₂ : (2*((2:ℕ)^100)^2)^2 ≤ splitCut := Nat.le_add_right _ _
  exact absorb_core (2^100) m (by positivity) (h₁.trans_lt hm) (h₂.trans hm.le)

noncomputable def replicated {m q : ℕ} (bank : Fin q → Rect m) (r : ℕ) : Fin (q*r) → Rect m :=
  fun i => bank (finProdFinEquiv.symm i).1

theorem dist_replicated {m q : ℕ} (bank : Fin q → Rect m) (r : ℕ) (a b : Perm m) :
    RectBank.dist (replicated bank r) a b = RectBank.dist bank a b * r := by
  classical
  let p (i : Fin q) := RectBank.raw a (bank i)≠RectBank.raw b (bank i)
  let S := univ.filter p
  let T := (univ : Finset (Fin (q*r))).filter (fun j => p (finProdFinEquiv.symm j).1)
  change T.card = S.card*r
  have h : T.card = (S ×ˢ (univ : Finset (Fin r))).card := by
    apply card_bij (fun x _ => finProdFinEquiv.symm x)
    · intro x hx
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩,mem_univ _⟩
    · intro x _ y _ he
      exact finProdFinEquiv.symm.injective he
    · intro y hy
      refine ⟨finProdFinEquiv y,mem_filter.mpr ⟨mem_univ _,?_⟩,finProdFinEquiv.symm_apply_apply y⟩
      simpa only [Equiv.symm_apply_apply] using (mem_filter.mp (mem_product.mp hy).1).2
  rw [h,card_product,card_univ,Fintype.card_fin]

noncomputable def pointBank (m : ℕ) (j : Fin (m*m)) : Rect m :=
  ({(finProdFinEquiv.symm j : Fin m × Fin m).1},{(finProdFinEquiv.symm j : Fin m × Fin m).2})

theorem point_dist {m : ℕ} {a b : Perm m} (he : a≠b) : 1 ≤ RectBank.dist (pointBank m) a b := by
  classical
  have ex : ∃ i, a i≠b i := by
    by_contra! h
    exact he (Equiv.ext h)
  obtain ⟨i,hi⟩ := ex
  let j : Fin (m*m) := finProdFinEquiv (i,a i)
  have h : pointBank m j=({i},{a i}) := by simp [pointBank,j]
  apply card_pos.mpr
  refine ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  rw [RectBank.differs,h]
  have hL : RectBank.Hits a ({i},{a i}) = {i} := by
    ext k
    by_cases h : k=i <;> simp_all [mem_filter]
  have hR : RectBank.Hits b ({i},{a i}) = ∅ := by
    have hi' := Ne.symm hi
    ext k
    by_cases h : k=i <;> simp_all [mem_filter]
  simp [hL,hR]

theorem rectangle_bank (m t : ℕ) :
    ∃ q, ∃ bank : Fin q → Rect m, q ≤ (2*splitCut^2+64)*(m+t+1) ∧
      ∀ a b : Perm m, a≠b → 2*t < RectBank.dist bank a b := by
  classical
  by_cases hm : m ≤ splitCut
  · let r := 2*t+1
    refine ⟨m*m*r,replicated (pointBank m) r,?_,fun a b he => ?_⟩
    · have hM := Nat.mul_le_mul hm hm
      have hR : r ≤ 2*(m+t+1) := by dsimp [r]; omega
      calc
        _ ≤ splitCut*splitCut*(2*(m+t+1)) := Nat.mul_le_mul hM hR
        _ = (2*splitCut^2)*(m+t+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    · rw [dist_replicated]
      have e := Nat.mul_le_mul_right r (point_dist he)
      rw [Nat.one_mul] at e
      exact (Nat.lt_succ_self _).trans_le e
  · have hM : splitCut < m := Nat.lt_of_not_ge hm
    have m2 : 2 ≤ m := (show 2 ≤ splitCut by unfold splitCut; norm_num).trans hM.le
    have mp : 0 < m := by omega
    obtain ⟨B,hB⟩ := RectBank.bank_robust_prob m2
    let r := t/m+1
    have hmR : m*r ≤ m+t ∧ t < m*r := by
      have ha := Nat.div_add_mod t m
      have hb := Nat.mod_lt t mp
      change m*(t/m+1) ≤ m+t ∧ t < m*(t/m+1)
      rw [Nat.mul_add,Nat.mul_one]
      omega
    refine ⟨64*m*r,replicated B r,?_,fun a b he => ?_⟩
    · rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ hmR.1).trans (Nat.mul_le_mul (by omega) (by omega))
    · rw [dist_replicated]
      have ha := hB a b he
      have hh := absorb hM
      have h2 : 2*m ≤ RectBank.dist B a b := by omega
      have h3 := Nat.mul_le_mul_right r h2
      rw [Nat.mul_assoc] at h3
      omega

abbrev Bits (m : ℕ) := Fin m → Bool
abbrev Hidden (m : ℕ) := Perm m × Bits m
abbrev Probe (m : ℕ) := (Fin m → Fin 4) × (Fin m → Fin 4)

def fitSymbol (a : Fin 4) (v : Bool) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  a=3 ∨ a=(if v then 1 else 2)

noncomputable def twist (s v : Bool) : Bool :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if s then !v else v

def Accept {m : ℕ} (x : Hidden m) (p : Probe m) (z : Bits m) : Prop :=
  ∀ i, fitSymbol (p.1 i) (z i) ∧ fitSymbol (p.2 (x.1 i)) (twist (x.2 i) (z i))

noncomputable def responses {m : ℕ} (x : Hidden m) (p : Probe m) : Finset (Bits m) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter (Accept x p)

noncomputable def response {m : ℕ} (x : Hidden m) (p : Probe m) : ℕ := (responses x p).card

theorem mem_responses {m : ℕ} (x : Hidden m) (p : Probe m) (z : Bits m) :
    z ∈ responses x p ↔ Accept x p z := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  simp only [responses,mem_filter,mem_univ,true_and]

noncomputable def pointPins {m : ℕ} (i : Fin m) (j : Fin m) : Fin 4 :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if j=i then 1 else 3

noncomputable def first {m : ℕ} (x : Hidden m) (i : Fin m) : ℕ :=
  response x (pointPins i,fun _ => 1)

noncomputable def signedPins {m : ℕ} (g : Bits m) (T : Word m) (i : Fin m) : Fin 4 :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if i∈T then (if g i then 2 else 1) else 3

noncomputable def pooled {m : ℕ} (x : Hidden m) (g : Bits m) (T : Word m) : ℕ :=
  response x (signedPins g T,fun _ => 1)

noncomputable def finalProbe {m : ℕ} (f : Bits m) (T : Rect m) : Probe m :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ((fun i => if i∈T.1 then (if f i then 2 else 1) else 3),fun k => if k∈T.2 then 1 else 3)

noncomputable def guess {m : ℕ} (a : Fin m → Option ℕ) (i : Fin m) : Bool :=
  @decide (a i = some 0) (Classical.propDecidable _)

theorem fit_one (v : Bool) : fitSymbol 1 v ↔ v=true := by cases v <;> simp [fitSymbol]
theorem fit_three (v : Bool) : fitSymbol 3 v := by simp [fitSymbol]
theorem twist_true (s v : Bool) : twist s v=true ↔ v= !s := by cases s <;> cases v <;> simp [twist]
theorem twist_twice (s v : Bool) : twist s (twist s v)=v := by cases s <;> cases v <;> simp [twist]

theorem full_response {m : ℕ} (x : Hidden m) (p : Fin m → Fin 4) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    response x (p,fun _ => 1) = if ∀ i, fitSymbol (p i) (!(x.2 i)) then 1 else 0 := by
  classical
  let z₀ : Bits m := fun i => !(x.2 i)
  have acc (z : Bits m) : Accept x (p,fun _ => 1) z ↔ z=z₀ ∧ ∀ i, fitSymbol (p i) (z₀ i) := by
    constructor
    · intro ha
      have hz : z=z₀ := funext (fun i => (twist_true _ _).mp ((fit_one _).mp (ha i).2))
      exact ⟨hz,fun i => hz ▸ (ha i).1⟩
    · rintro ⟨rfl,ha⟩ i
      exact ⟨ha i,(fit_one _).mpr ((twist_true _ _).mpr rfl)⟩
  let S := responses x (p,fun _ => 1)
  change S.card = _
  by_cases h : ∀ i, fitSymbol (p i) (z₀ i)
  · have e : S={z₀} := by
      ext z
      simp [S,mem_responses,acc,h]
    exact (congrArg Finset.card e).trans (by simp [z₀,h])
  · have e : S=∅ := by
      ext z
      simp [S,mem_responses,acc,h]
    exact (congrArg Finset.card e).trans (by simp [z₀,h])

theorem first_correct {m : ℕ} (x : Hidden m) (i : Fin m) (a : Fin m → Option ℕ)
    (h : a i=some (first x i)) : guess a i=x.2 i := by
  unfold guess
  rw [h]
  have he : first x i = if x.2 i then 0 else 1 := by
    unfold first
    rw [full_response]
    have hf : (∀ j, fitSymbol (pointPins i j) (!(x.2 j))) ↔ x.2 i=false := by
      constructor
      · intro h
        have e := h i
        simp only [pointPins,ite_true] at e
        have e' := (fit_one _).mp e
        cases hx : x.2 i <;> simp_all
      · intro h j
        by_cases he : j=i
        · subst j; simp [pointPins,h,fit_one]
        · simp [pointPins,he,fit_three]
    cases h : x.2 i
    · rw [ite_eq_left (hf.mpr h)]
      simp
    · rw [ite_eq_right (fun he => by have e := hf.mp he; simp [h] at e)]
      simp
  cases hx : x.2 i <;> simp [he,hx]

noncomputable def defects {m : ℕ} (g f : Bits m) : Word m := by
  classical
  exact univ.filter (fun i => g i≠f i)

noncomputable def poolCode {m : ℕ} (T Q : Word m) : ℕ := by
  classical
  exact if Disjoint Q T then 1 else 0

theorem pooled_correct {m : ℕ} (x : Hidden m) (g : Bits m) (Q : Word m) :
    pooled x g Q = poolCode (defects g x.2) Q := by
  unfold pooled
  rw [full_response]
  have he : (∀ i, fitSymbol (signedPins g Q i) (!(x.2 i))) ↔
      Disjoint Q (defects g x.2) := by
    have fit (i) (hi : i∈Q) :
        fitSymbol (signedPins g Q i) (!(x.2 i)) ↔ g i=x.2 i := by
      cases hf : x.2 i <;> cases hg : g i <;> simp [signedPins,hi,hg,hf,fitSymbol]
    constructor
    · intro h
      apply disjoint_left.mpr
      intro i hi hS
      exact (mem_filter.mp hS).2 ((fit i hi).mp (h i))
    · intro h i
      by_cases hi : i∈Q
      · apply (fit i hi).mpr
        by_contra hf
        exact disjoint_left.mp h hi (mem_filter.mpr ⟨mem_univ _,hf⟩)
      · simp [signedPins,hi,fit_three]
  by_cases h : Disjoint Q (defects g x.2)
  · rw [ite_eq_left (he.mpr h)]
    simp [poolCode,h]
  · rw [ite_eq_right (fun e => h (he.mp e))]
    simp [poolCode,h]

theorem final_correct {m : ℕ} (x : Hidden m) (Q : Rect m) :
    response x (finalProbe x.2 Q) = RectBank.raw x.1 Q := by
  classical
  let e (z : Bits m) (i : Fin m) := twist (x.2 i) (z i)
  have invol (z : Bits m) : e (e z)=z := funext (fun i => twist_twice _ _)
  have ha (z : Bits m) : Accept x (finalProbe x.2 Q) z ↔
      ∀ i, (i∈Q.1 ∨ x.1 i∈Q.2) → e z i=true := by
    have hL (i : Fin m) : fitSymbol ((finalProbe x.2 Q).1 i) (z i) ↔ (i∈Q.1 → e z i=true) := by
      by_cases hi : i∈Q.1
      · cases hS : x.2 i <;> cases hz : z i <;> simp [finalProbe,hi,hS,hz,fitSymbol,e,twist]
      · simp [finalProbe,hi,fit_three]
    have hR (i : Fin m) : fitSymbol ((finalProbe x.2 Q).2 (x.1 i)) (e z i) ↔
        (x.1 i∈Q.2 → e z i=true) := by
      by_cases hi : x.1 i∈Q.2 <;> simp [finalProbe,hi,fit_one,fit_three]
    simp only [Accept,hL,show ∀ i, twist (x.2 i) (z i)=e z i from fun _ => rfl,hR]
    exact ⟨fun h i hi => hi.elim (h i).1 (h i).2,
      fun h i => ⟨fun he => h i (Or.inl he),fun he => h i (Or.inr he)⟩⟩
  unfold response RectBank.raw
  apply card_bij (fun z _ => e z)
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _,(ha z).mp ((mem_responses _ _ _).mp hz)⟩
  · intro z _ w _ he
    exact (invol z).symm.trans ((congrArg e he).trans (invol w))
  · intro z hz
    refine ⟨e z,(mem_responses _ _ _).mpr ((ha (e z)).mpr ?_),invol z⟩
    simpa only [invol] using (mem_filter.mp hz).2

noncomputable def disagreements {A : Type} {n : ℕ} (a b : Fin n → A) : Finset (Fin n) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter (fun i => a i≠b i)

theorem mem_disagreements {A : Type} {n : ℕ} (a b : Fin n → A) (i : Fin n) :
    i ∈ disagreements a b ↔ a i ≠ b i := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  simp only [disagreements,mem_filter,mem_univ,true_and]

theorem disagree_symm {A : Type} {n : ℕ} (a b : Fin n → A) :
    disagreements a b=disagreements b a := by
  classical
  ext i
  simp [disagreements,ne_comm]

theorem disagree_triangle {A : Type} {n : ℕ} (a b c : Fin n → A) :
    (disagreements a c).card ≤ (disagreements a b).card+(disagreements b c).card := by
  classical
  have sub : disagreements a c ⊆ disagreements a b ∪ disagreements b c := by
    intro i hi
    simp only [disagreements,mem_filter,mem_univ,true_and,mem_union] at hi ⊢
    exact not_and_or.mp (fun ⟨h,h'⟩ => hi (h.trans h'))
  exact (card_le_card sub).trans (card_union_le _ _)

noncomputable def readNear {A B : Type} {n : ℕ} (fallback : A) (code : A → Fin n → B)
    (t : ℕ) (w : Fin n → B) : A := by
  classical
  exact if h : ∃ x, (disagreements w (code x)).card ≤ t then Classical.choose h else fallback

theorem read_near {A B : Type} {n : ℕ} (fallback : A) (code : A → Fin n → B)
    (t : ℕ) (w : Fin n → B) (x : A) (hx : (disagreements w (code x)).card≤t)
    (sep : ∀ x y, x≠y → 2*t < (disagreements (code x) (code y)).card) :
    readNear fallback code t w=x := by
  classical
  have he : ∃ x, (disagreements w (code x)).card ≤ t := ⟨x,hx⟩
  unfold readNear
  rw [dif_pos he]
  by_contra h
  have he' := Classical.choose_spec he
  have ht := disagree_triangle (code (Classical.choose he)) w (code x)
  rw [disagree_symm (code _) w] at ht
  have hh := sep _ _ h
  omega

abbrev Sparse (m s : ℕ) := {T : Word m // T.card ≤ s}

theorem pool_distance {m n s h : ℕ} (pool : Fin n → Word m)
    (hSep : ∀ i T, i∉T → T.card ≤ s → 2*h < (witnesses pool i T).card)
    (U V : Sparse m s) (hn : U≠V) :
    2*h < (disagreements (fun i => some (poolCode U.val (pool i)))
        (fun i => some (poolCode V.val (pool i)))).card := by
  classical
  have one (U V : Sparse m s) (i : Fin m) (hi : i∈U.val) (hn : i∉V.val) :
      2*h < (disagreements (fun i => some (poolCode U.val (pool i)))
        (fun i => some (poolCode V.val (pool i)))).card := by
    apply (hSep i V.val hn V.property).trans_le
    apply card_le_card
    intro j hj
    obtain ⟨hJ,hV⟩ := (mem_filter.mp hj).2
    have hU : ¬Disjoint (pool j) U.val := fun h => disjoint_left.mp h hJ hi
    simp [disagreements,poolCode,hU,hV]
  have hdiff : ¬ U.val ⊆ V.val ∨ ¬ V.val ⊆ U.val := by
    by_contra! h₀
    exact hn (Subtype.ext (h₀.1.antisymm h₀.2))
  rcases hdiff with h|h
  · obtain ⟨i,hi,hv⟩ := not_subset.mp h
    exact one U V i hi hv
  · obtain ⟨i,hi,hv⟩ := not_subset.mp h
    rw [disagree_symm]
    exact one V U i hi hv

noncomputable def repairWord {m n : ℕ} (s h : ℕ) (P : Fin n → Word m)
    (a : Fin m → Option ℕ) (b : Fin n → Option ℕ) (i : Fin m) : Bool := by
  classical
  let C (T : Sparse m s) (j : Fin n) := some (poolCode T.val (P j))
  let T : Sparse m s := readNear ⟨∅,by simp⟩ C h b
  exact if i∈T.val then !(guess a i) else guess a i

theorem repair_correct {m n s h : ℕ} (P : Fin n → Word m)
    (hSep : ∀ i T, i∉T → T.card ≤ s → 2*h < (witnesses P i T).card)
    (x : Hidden m) (a : Fin m → Option ℕ) (b : Fin n → Option ℕ)
    (ha : (disagreements a (fun i => some (first x i))).card ≤ s)
    (hb : (disagreements b (fun j => some (pooled x (guess a) (P j)))).card ≤ h) :
    repairWord s h P a b=x.2 := by
  classical
  let T := defects (guess a) x.2
  have hs : T.card ≤ s := (card_le_card (show T ⊆ disagreements a (fun i => some (first x i)) from by
    intro i hi
    apply (mem_disagreements _ _ _).mpr
    exact fun he => (mem_filter.mp hi).2 (first_correct x i a he))).trans ha
  let C (U : Sparse m s) (j : Fin n) := some (poolCode U.val (P j))
  let U : Sparse m s := ⟨T,hs⟩
  have eqC : C U = fun j => some (pooled x (guess a) (P j)) :=
    funext (fun j => congrArg some (pooled_correct x (guess a) (P j)).symm)
  have hB : (disagreements b (C U)).card≤h := by rw [eqC]; exact hb
  have e : readNear (⟨∅,by simp⟩ : Sparse m s) C h b=U :=
    read_near _ C h b U hB (pool_distance P hSep)
  funext i
  change (if i∈(readNear (⟨∅,by simp⟩ : Sparse m s) C h b).val then !(guess a i) else guess a i)=x.2 i
  rw [e]
  cases h₁ : guess a i <;> cases h₂ : x.2 i <;> simp [U,T,defects,h₁,h₂]

noncomputable def permResponse {m q : ℕ} (R : Fin q → Rect m)
    (t : ℕ) (c : Fin q → Option ℕ) : Perm m :=
  readNear (Equiv.refl (Fin m)) (fun p j => some (RectBank.raw p (R j))) t c

theorem perm_correct {m q t : ℕ} (R : Fin q → Rect m)
    (hSep : ∀ a b : Perm m, a≠b → 2*t < RectBank.dist R a b)
    (x : Hidden m) (c : Fin q → Option ℕ)
    (h : (disagreements c (fun j => some (response x (finalProbe x.2 (R j))))).card ≤ t) :
    permResponse R t c=x.1 := by
  apply read_near
  · simpa only [final_correct] using h
  · intro a b he
    have he' : disagreements (fun j => some (RectBank.raw a (R j))) (fun j => some (RectBank.raw b (R j))) =
        (univ : Finset (Fin q)).filter (fun j => RectBank.raw a (R j)≠RectBank.raw b (R j)) := by
      classical
      ext j
      simp [disagreements]
    rw [he']
    exact hSep _ _ he

def coefficient : ℕ := 32+(2*splitCut^2+64)

theorem solve (m s h t : ℕ) :
    ∃ (p q : ℕ) (pool : Fin p → Word m) (rect : Fin q → Rect m),
      p ≤ coefficient*((s+1)^2*Nat.clog 2 (m+2)+(s+1)*(h+1)) ∧ q ≤ coefficient*(m+t+1) ∧
      ∃ (repair : (Fin m → Option ℕ) → (Fin p → Option ℕ) → Bits m)
        (readPerm : (Fin q → Option ℕ) → Perm m),
        ∀ (x : Hidden m) (a : Fin m → Option ℕ) (b : Fin p → Option ℕ),
          (disagreements a (fun i => some (first x i))).card ≤ s →
          (disagreements b (fun j => some (pooled x (guess a) (pool j)))).card ≤ h →
          repair a b=x.2 ∧
            ∀ c : Fin q → Option ℕ,
              (disagreements c (fun j => some (response x (finalProbe (repair a b) (rect j))))).card ≤ t →
              readPerm c=x.1 := by
  obtain ⟨p,P,hP,hPool⟩ := pool_bank m s h
  obtain ⟨q,R,hR,hRect⟩ := rectangle_bank m t
  refine ⟨p,q,P,R,hP.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)),
    hR.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)),
    repairWord s h P,permResponse R t,fun x a b ha hb => ?_⟩
  have e := repair_correct P hPool x a b ha hb
  refine ⟨e,fun c hc => perm_correct R hRect x c ?_⟩
  rwa [e] at hc

end PEqualNP.Outside.L_lib_1906_aux

theorem PEqualNP.Outside.L_lib_1906 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ C : Nat, ∀ (m s h t : Nat),
  let I := Fin m
  let Hidden := (Equiv.Perm I) × (I → Bool)
  let Probe := (I → Fin 4) × (I → Fin 4)
  let fits := fun (a : Fin 4) (v : Bool) => a = 3 ∨ a = (if v then 1 else 2)
  let ans := fun (x : Hidden) (p : Probe) =>
    (Finset.univ.filter (fun z : I → Bool => ∀ i,
      fits (p.1 i) (z i) ∧ fits (p.2 (x.1 i)) (if x.2 i then !(z i) else z i))).card
  let first := fun (x : Hidden) (i : I) =>
    ans x ((fun k => if k = i then 1 else 3), (fun _ => 1))
  let guess := fun (a : I → Option Nat) (i : I) => decide (a i = some 0)
  ∃ (p q : Nat) (pool : Fin p → Finset I) (rect : Fin q → Finset I × Finset I),
    p ≤ C*((s+1)^2*Nat.clog 2 (m+2)+(s+1)*(h+1)) ∧ q ≤ C*(m+t+1) ∧
    ∃ (repair : (I → Option Nat) → (Fin p → Option Nat) → I → Bool)
      (readPerm : (Fin q → Option Nat) → Equiv.Perm I),
      ∀ (x : Hidden) (a : I → Option Nat) (b : Fin p → Option Nat),
        (Finset.univ.filter (fun i => a i ≠ some (first x i))).card ≤ s →
        let checkPool := fun j : Fin p =>
          ans x ((fun i => if i ∈ pool j then (if guess a i then 2 else 1) else 3),
                 (fun _ => 1))
        (Finset.univ.filter (fun j => b j ≠ some (checkPool j))).card ≤ h →
        let f := repair a b
        f = x.2 ∧
          ∀ c : Fin q → Option Nat,
            let finalCount := fun j : Fin q =>
              ans x ((fun i => if i ∈ (rect j).1 then (if f i then 2 else 1) else 3),
                     (fun k => if k ∈ (rect j).2 then 1 else 3))
            (Finset.univ.filter (fun j => c j ≠ some (finalCount j))).card ≤ t →
            readPerm c = x.1 := by
  refine ⟨L_lib_1906_aux.coefficient,?_⟩
  intro m s h t I Hidden Probe fits ans first guess
  exact L_lib_1906_aux.solve m s h t
