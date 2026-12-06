import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1926_aux

open Finset
open scoped Classical

noncomputable section

abbrev I (m : ℕ) := Fin m
abbrev Perm (m : ℕ) := Equiv.Perm (I m)
abbrev Probe (m : ℕ) := (I m → Fin 4) × (I m → Fin 4)
abbrev Hidden (m : ℕ) := Perm m × (I m→Bool)

def fits (a : Fin 4) (v : Bool) := a=3 ∨ a=(if v then 1 else 2)

def ans {m : ℕ} (x : Hidden m) (z : Probe m) :=
  ((univ : Finset (I m→Bool)).filter (fun s => ∀ i,
    fits (z.1 i) (s i) ∧ fits (z.2 (x.1 i)) (if x.2 i then !(s i) else s i))).card

def pins {m : ℕ} (s : I m→Fin 4) : Finset (I m) := univ.filter (fun i => s i≠3)
def width {m : ℕ} (z : Probe m) := (pins z.1).card+(pins z.2).card
def legal {m : ℕ} (z : Probe m) := (∀ i, z.1 i≠0) ∧ (∀ i, z.2 i≠0)
def pre {m : ℕ} (π : Perm m) (R : Finset (I m)) := R.map π.symm.toEmbedding
def img {m : ℕ} (π : Perm m) (R : Finset (I m)) := R.map π.toEmbedding

lemma mem_pre {m : ℕ} {π : Perm m} {R : Finset (I m)} {i : I m} :
    i∈pre π R ↔ π i∈R := by
  simp only [pre,mem_map,Equiv.toEmbedding_apply]
  exact ⟨fun ⟨j,hj,he⟩ => (by rw [←he,Equiv.apply_symm_apply]; exact hj),
    fun hi => ⟨π i,hi,π.symm_apply_apply i⟩⟩

lemma mem_img {m : ℕ} {π : Perm m} {R : Finset (I m)} {i : I m} :
    i∈img π R ↔ π.symm i∈R := mem_pre (π := π.symm)

lemma card_pre {m : ℕ} (π : Perm m) (R : Finset (I m)) : (pre π R).card=R.card := card_map _
lemma card_img {m : ℕ} (π : Perm m) (R : Finset (I m)) : (img π R).card=R.card := card_map _

def clean {m : ℕ} (π : Perm m) (L R : Finset (I m)) := Disjoint L (pre π R)

lemma clean_iff {m : ℕ} {π : Perm m} {L R : Finset (I m)} :
    clean π L R ↔ ∀ i∈L, π i∉R := by
  simp only [clean,Finset.disjoint_left,mem_pre]

lemma clean_img {m : ℕ} {π : Perm m} {L R : Finset (I m)} :
    clean π L R ↔ Disjoint R (img π L) := by
  rw [clean_iff,Finset.disjoint_left]
  constructor
  · intro h i hi he
    exact h (π.symm i) (mem_img.mp he) (by simpa)
  · intro h i hi he
    exact h he (mem_img.mpr (by simpa))

lemma card_pi_cond {α : Type} [Fintype α] [DecidableEq α] (P : Finset α) (b : α → Bool)
    (D : DecidablePred (fun s => ∀ i∈P, s i=b i)) :
    (@Finset.filter (α → Bool) _ D univ).card =
      2^(Fintype.card α-P.card) := by
  have hf : @Finset.filter (α → Bool) _ D univ =
      Fintype.piFinset (fun i => if i∈P then {b i} else univ) := by
    ext s
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i∈P <;> simp [hi,h]
    · intro h i hi
      simpa [hi] using h i
  rw [hf,Fintype.card_piFinset,
    ← prod_filter_mul_prod_filter_not univ (fun i => i∈P)]
  have first : (∏ i ∈ (univ : Finset α).filter (fun i => i∈P),
      (if i∈P then ({b i} : Finset Bool) else univ).card) = 1 := by
    apply prod_eq_one
    intro i hi
    simp [(mem_filter.mp hi).2]
  have second : (∏ i ∈ (univ : Finset α).filter (fun i => i∉P),
      (if i∈P then ({b i} : Finset Bool) else univ).card) = 2^(Fintype.card α-P.card) := by
    calc
      _ = ∏ i ∈ (univ : Finset α).filter (fun i => i∉P), (2 : ℕ) := by
        apply prod_congr rfl
        intro i hi
        simp [(mem_filter.mp hi).2]
      _ = _ := by
        have e : (univ : Finset α).filter (fun i => i∉P) = univ\P := by ext i; simp
        rw [e,prod_const,card_sdiff_of_subset (subset_univ P),card_univ]
  exact (congrArg₂ (· * ·) first second).trans (one_mul _)

def witnesses {m : ℕ} (x : Hidden m) (z : Probe m) : Finset (I m→Bool) :=
  univ.filter (fun s => ∀ i, fits (z.1 i) (s i) ∧
    fits (z.2 (x.1 i)) (if x.2 i then !(s i) else s i))

lemma pin_eq : ∀ a : Fin 4, ∀ s t : Bool, fits a s → (fits a t ↔ a=3 ∨ t=s) := by
  unfold fits
  decide

lemma empty_pin : ∀ a : Fin 4, (∃ v, fits a v) ↔ a≠0 := by unfold fits; decide

lemma ans_formula {m : ℕ} (x : Hidden m) (z : Probe m) (s : witnesses x z) :
    ans x z=2^(m-((pins z.1)∪pre x.1 (pins z.2)).card) := by
  have hs : ∀ i, fits (z.1 i) (s.val i) ∧
    fits (z.2 (x.1 i)) (if x.2 i then !(s.val i) else s.val i) := (mem_filter.mp s.prop).2
  have e : witnesses x z =
      univ.filter (fun u => ∀ i∈(pins z.1)∪pre x.1 (pins z.2), u i=s.val i) := by
    ext f
    simp only [witnesses,mem_filter,mem_univ,true_and,mem_union,mem_pre,pins,mem_filter]
    constructor
    · intro h i hi
      rcases hi with h1 | h2
      · exact ((pin_eq _ _ _ (hs i).1).mp (h i).1).resolve_left h1
      · have e := ((pin_eq _ _ _ (hs i).2).mp (h i).2).resolve_left h2
        cases hh : x.2 i <;> simpa [hh] using e
    · intro h i
      constructor
      · apply (pin_eq _ _ _ (hs i).1).mpr
        by_cases h' : z.1 i=3
        · exact Or.inl h'
        · exact Or.inr (h i (Or.inl h'))
      · apply (pin_eq _ _ _ (hs i).2).mpr
        by_cases h' : z.2 (x.1 i)=3
        · exact Or.inl h'
        · rw [h i (Or.inr h')]
          exact Or.inr rfl
  change (witnesses x z).card=_
  rw [e,card_pi_cond _ _ _,Fintype.card_fin]

lemma legal_of_witness {m : ℕ} {x : Hidden m} {z : Probe m} (s : witnesses x z) :
    legal z := by
  have hs := (mem_filter.mp s.prop).2
  constructor
  · exact fun i => (empty_pin _).mp ⟨s.val i,(hs i).1⟩
  · intro j
    have hh := (hs (x.1.symm j)).2
    rw [x.1.apply_symm_apply] at hh
    exact (empty_pin _).mp ⟨_,hh⟩

lemma legal_clean_witness {m : ℕ} {x : Hidden m} {z : Probe m}
    (h : legal z) (hc : clean x.1 (pins z.1) (pins z.2)) : (witnesses x z).Nonempty := by
  have each (i : I m) : ∃ t, fits (z.1 i) t ∧
      fits (z.2 (x.1 i)) (if x.2 i then !t else t) := by
    by_cases h₁ : z.1 i=3
    · obtain ⟨v,hv⟩ := (empty_pin _).mpr (h.2 (x.1 i))
      refine ⟨if x.2 i then !v else v, Or.inl h₁,?_⟩
      cases h' : x.2 i <;> simpa [h'] using hv
    · have he : z.2 (x.1 i)=3 := by
        by_contra h'
        exact (clean_iff.mp hc i (mem_filter.mpr ⟨mem_univ _,h₁⟩))
          (mem_filter.mpr ⟨mem_univ _,h'⟩)
      obtain ⟨v,hv⟩ := (empty_pin _).mpr (h.1 i)
      exact ⟨v,hv,Or.inl he⟩
  choose f hf using each
  exact ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩⟩

lemma truncation {m b p : ℕ} (hp : 0<p) (ht : b+p=m+1)
    (x : Hidden m) (z : Probe m) (hz : width z≤b) :
    ans x z % 2^p =
      if legal z ∧ width z=b ∧ clean x.1 (pins z.1) (pins z.2) then 2^(p-1) else 0 := by
  let A := pins z.1
  let B := pre x.1 (pins z.2)
  have hW : width z = A.card+B.card := by simp [A,B,width,card_pre]
  by_cases h : legal z ∧ width z=b ∧ clean x.1 A (pins z.2)
  · obtain ⟨s,hs⟩ := legal_clean_witness h.1 h.2.2
    rw [if_pos h,ans_formula x z ⟨s,hs⟩]
    change 2^(m-(A∪B).card)%2^p=2^(p-1)
    have hd : Disjoint A B := h.2.2
    rw [card_union_of_disjoint hd,←hW,h.2.1,show m-b=p-1 by omega]
    apply Nat.mod_eq_of_lt
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  · rw [if_neg h]
    by_cases e : (witnesses x z).Nonempty
    · obtain ⟨s,hs⟩ := e
      have e0 := legal_of_witness (x:=x) (z:=z) ⟨s,hs⟩
      have hu : (A∪B).card < b := by
        have hk := card_union_le A B
        by_cases h' : width z=b
        · have hh : (A∩B).Nonempty := by
            by_contra! hn
            exact h ⟨e0,h',Finset.disjoint_iff_inter_eq_empty.mpr hn⟩
          have hs := hh.card_pos
          have eq := card_union_add_card_inter A B
          omega
        · omega
      rw [ans_formula x z ⟨s,hs⟩]
      change 2^(m-(A∪B).card)%2^p=0
      exact Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega))
    · change (witnesses x z).card % 2^p=0
      rw [not_nonempty_iff_eq_empty.mp e]
      simp

def bankProbe {m : ℕ} (A B : Finset (I m)) : Probe m :=
  (fun i => if i∈A then 1 else 3,fun j => if j∈B then 1 else 3)

lemma bank_pins {m : ℕ} (A : Finset (I m)) : pins (fun i => if i∈A then 1 else 3) = A := by
  ext i
  by_cases h : i∈A <;> simp [pins,h]

lemma bank_legal {m : ℕ} (A B : Finset (I m)) : legal (bankProbe A B) := by
  dsimp [legal,bankProbe]
  constructor <;> intro i <;> split <;> decide

def rate (m b u : ℕ) : ℚ :=
  (2*u*(b-u)*Nat.choose (m-u) (b-u):ℕ) /
    ((Nat.choose m 2*Nat.choose m (b-u):ℕ):ℚ)

def dist {m q : ℕ} (p : ℕ) (B : Fin q→Probe m) (x y : Hidden m) :=
  (univ.filter (fun i => ans x (B i)%2^p ≠ ans y (B i)%2^p)).card

def subs (m v : ℕ) : Finset (Finset (I m)) := (univ : Finset (I m)).powersetCard v

lemma card_subs (m v : ℕ) : (subs m v).card=m.choose v := by
  rw [subs,card_powersetCard,card_univ,Fintype.card_fin]

lemma mem_subs {m v : ℕ} {S : Finset (I m)} :
    S∈subs m v ↔ S.card=v := by simp [subs,mem_powersetCard]

lemma subs_in {m n : ℕ} (B : Finset (I m)) :
    (subs m n).filter (fun A => A⊆B) = B.powersetCard n := by
  ext A
  simp [mem_subs,mem_powersetCard,and_comm]

lemma disj_subs {m n : ℕ} (A : Finset (I m)) :
    ((subs m n).filter (fun B => Disjoint B A)).card = (m-A.card).choose n := by
  have e : ((subs m n).filter (fun B => Disjoint B A)) =
      (subs m n).filter (fun B => B ⊆ univ\A) := by
    ext B
    simp [Finset.disjoint_left,subset_iff]
  rw [e,subs_in,card_powersetCard,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]

def preFiber {m : ℕ} (R S : Finset (I m)) : Finset (Perm m) :=
  univ.filter (fun π => pre π R=S)

lemma uniform_fiber {m : ℕ} (R S U : Finset (I m)) (h : S.card=U.card) :
    (preFiber R S).card=(preFiber R U).card := by
  obtain ⟨α,ha⟩ := Equiv.Perm.exists_map_finset_eq S U h
  have H (π : Perm m) : pre (α.symm.trans π) R=img α (pre π R) := by
    ext i
    simp [mem_pre,mem_img]
  have HC (π : Perm m) : pre (α.trans π) R=img α.symm (pre π R) := by
    ext i
    simp [mem_pre,mem_img]
  apply card_bij (fun π _ => α.symm.trans π)
  · intro π hπ
    exact mem_filter.mpr ⟨mem_univ _,by rw [H,(mem_filter.mp hπ).2]; exact ha⟩
  · intro π hπ σ hσ he
    apply Equiv.ext
    intro i
    simpa only [Equiv.trans_apply,Equiv.symm_apply_apply] using congrArg (fun r : Perm m => r (α i)) he
  · intro π hp
    have e : img α.symm U=S := by
      rw [←ha]
      change img α.symm (img α S)=S
      ext i
      simp [mem_img]
    refine ⟨α.trans π,mem_filter.mpr ⟨mem_univ _,by rw [HC,(mem_filter.mp hp).2,e]⟩,?_⟩
    ext i
    simp

lemma clean_total {m : ℕ} (A B : Finset (I m)) :
    ∃ k : ℕ, Fintype.card (Perm m)=(m.choose B.card) * k ∧
      ((univ : Finset (Perm m)).filter (fun π => clean π A B)).card =
        (m-A.card).choose B.card*k := by
  let u := A.card
  let v := B.card
  let k := (preFiber B B).card
  refine ⟨k,?_,?_⟩
  · calc
      _ = ∑ S∈subs m v, (((univ : Finset (Perm m)).filter (fun π => pre π B=S))).card := by
        rw [←card_univ]
        apply card_eq_sum_card_fiberwise
        intro π _
        exact mem_subs.mpr (card_pre _ _)
      _ = _ := by
        have h (S : Finset (I m)) (hs : S∈subs m v) :
            (preFiber B S).card=k := uniform_fiber B S B (mem_subs.mp hs)
        change (∑ S∈subs m v, (preFiber B S).card)=_
        rw [sum_congr rfl h,sum_const,nsmul_eq_mul,card_subs]
        rfl
  · let D := (subs m v).filter (fun S => Disjoint S A)
    let T := (univ : Finset (Perm m)).filter (fun π => clean π A B)
    change T.card=_
    calc
      _ = ∑ S∈D, ((T.filter (fun π => pre π B=S))).card := by
        apply card_eq_sum_card_fiberwise
        intro π hπ
        exact mem_filter.mpr ⟨mem_subs.mpr (card_pre _ _),((mem_filter.mp hπ).2 : Disjoint A (pre π B)).symm⟩
      _ = D.card*k := by
        have h (S : Finset (I m)) (hs : S∈D) : (T.filter (fun π => pre π B=S)).card=k := by
          have e : T.filter (fun π => pre π B=S) = preFiber B S := by
            ext π
            constructor
            · intro h
              exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
            · intro h
              have h' := (mem_filter.mp h).2
              have hc : clean π A B := by unfold clean; rw [h']; exact (mem_filter.mp hs).2.symm
              exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hc⟩,h'⟩
          rw [e]
          exact uniform_fiber B S B (mem_subs.mp (mem_filter.mp hs).1)
        rw [sum_congr rfl h,sum_const,nsmul_eq_mul]
        rfl
      _ = _ := by rw [show D.card=(m-u).choose v from disj_subs _]

lemma card_pred_pairs {α β : Type} [Fintype α] [Fintype β]
    (A : Finset α) (B : Finset β) (P : α→β→Prop) (D : DecidablePred (fun p => P p.1 p.2))
    (E : ∀ a, DecidablePred (P a)) :
    (@Finset.filter (α×β) _ D (A×ˢB)).card =
      ∑ a∈A, (@Finset.filter β (P a) (E a) B).card := by
  let F := @Finset.filter (α×β) _ D (A×ˢB)
  have memF (p : α×β) : p∈F ↔ p∈A×ˢB ∧ P p.1 p.2 := by
    unfold F
    simp only [mem_filter]
  have memB (a : α) (b : β) : b∈@Finset.filter β (P a) (E a) B ↔ b∈B ∧ P a b := by
    simp only [mem_filter]
  have map : (F : Set (α×β)).MapsTo Prod.fst A :=
    fun p hp => (mem_product.mp ((memF p).mp hp).1).1
  change F.card=_
  rw [card_eq_sum_card_fiberwise map]
  apply sum_congr rfl
  intro a ha
  apply card_bij (fun p _ => p.2)
  · rintro ⟨x,y⟩ h
    obtain ⟨hf,he⟩ := mem_filter.mp h
    change x=a at he
    subst x
    exact (memB _ _).mpr ⟨(mem_product.mp ((memF _).mp hf).1).2,((memF _).mp hf).2⟩
  · intro p hp q hq he
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
  · intro b hb
    obtain ⟨hB,hP⟩ := (memB a b).mp hb
    exact ⟨(a,b),mem_filter.mpr ⟨(memF _).mpr ⟨mem_product.mpr ⟨ha,hB⟩,hP⟩,rfl⟩,rfl⟩

abbrev Pair (m : ℕ) := {e : I m×I m // e.1≠e.2}

lemma card_pairs (m : ℕ) : Fintype.card (Pair m)=m*(m-1) := by
  let f : Pair m ≃ (Σ i : I m, {j : I m // i≠j}) :=
    ⟨fun e => ⟨e.val.1,⟨e.val.2,e.prop⟩⟩,fun ⟨i,j⟩ => ⟨(i,j.val),j.prop⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr f,Fintype.card_sigma]
  have c (i : I m) : Fintype.card {j : I m // i≠j}=m-1 := by
    calc
      _ = ((univ : Finset (I m)).erase i).card := Fintype.card_of_subtype _ (by simp [ne_comm])
      _ = _ := by simp [card_erase_of_mem (mem_univ i)]
  simp [c,nsmul_eq_mul]

lemma two_choose (m : ℕ) : 2*m.choose 2=m*(m-1) := by
  rw [Nat.choose_two_right]
  have hp : (m*(m-1))%2=0 := by
    by_cases h : m%2=0
    · rw [Nat.mul_mod,h,zero_mul,Nat.zero_mod]
    · have hh : (m-1)%2=0 := by omega
      rw [Nat.mul_mod,hh,mul_zero,Nat.zero_mod]
  omega

def turn {m : ℕ} (π : Perm m) (e : Pair m) : Perm m := (Equiv.swap e.val.1 e.val.2).trans π

lemma turn_twice {m : ℕ} (π : Perm m) (e : Pair m) : turn (turn π e) e=π := by
  ext i
  simp [turn,Equiv.swap_apply_self]

lemma crosses {m : ℕ} {π : Perm m} {S T : Finset (I m)} {e : Pair m}
    (h : clean π S T) :
    ¬clean (turn π e) S T ↔
      (e.val.1∈S ∧ e.val.2∈pre π T) ∨ (e.val.2∈S ∧ e.val.1∈pre π T) := by
  simp only [clean_iff,not_forall,not_imp,not_not,mem_pre] at h ⊢
  constructor
  · rintro ⟨i,hi,hs⟩
    change π (Equiv.swap e.val.1 e.val.2 i)∈T at hs
    by_cases h₁ : i=e.val.1
    · left
      subst i
      exact ⟨hi,by simpa using hs⟩
    · by_cases h₂ : i=e.val.2
      · right
        subst i
        exact ⟨hi,by simpa using hs⟩
      · exact (h i hi (by rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂] at hs; exact hs)).elim
  · rintro (⟨ha,hb⟩ | ⟨hb,ha⟩)
    · exact ⟨e.val.1,ha,by simpa [turn] using hb⟩
    · exact ⟨e.val.2,hb,by simpa [turn] using ha⟩

lemma directed_card {m : ℕ} (S T : Finset (I m)) (h : Disjoint S T) :
    ((univ : Finset (Pair m)).filter (fun e => e.val.1∈S ∧ e.val.2∈T)).card=S.card*T.card := by
  rw [←card_product]
  apply card_bij (fun e _ => e.val)
  · intro e he
    exact mem_product.mpr (mem_filter.mp he).2
  · exact fun _ _ _ _ e => Subtype.ext e
  · rintro ⟨a,b⟩ he
    obtain ⟨ha,hb⟩ := mem_product.mp he
    have ne : a≠b := fun e => Finset.disjoint_left.mp h ha (e.symm ▸ hb)
    exact ⟨⟨(a,b),ne⟩,mem_filter.mpr ⟨mem_univ _,ha,hb⟩,rfl⟩

lemma down_card {m : ℕ} (π : Perm m) (S T : Finset (I m))
    (D : DecidablePred (fun e => clean π S T ∧ ¬clean (turn π e) S T)) :
    (@Finset.filter (Pair m) _ D univ).card =
      if clean π S T then 2*S.card*T.card else 0 := by
  by_cases h : clean π S T
  · let A := (univ : Finset (Pair m)).filter (fun e => e.val.1∈S ∧ e.val.2∈pre π T)
    let B := (univ : Finset (Pair m)).filter (fun e => e.val.2∈S ∧ e.val.1∈pre π T)
    have eq : (@Finset.filter (Pair m) _ D univ)=A∪B := by
      ext e
      simp [h,A,B,crosses h]
    have hd : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      exact Finset.disjoint_left.mp h (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.2
    have bc : B.card = (pre π T).card*S.card := by
      have ee : B=univ.filter (fun e : Pair m => e.val.1∈pre π T ∧ e.val.2∈S) := by
        ext e
        simp [B,and_comm]
      rw [ee]
      exact directed_card _ _ h.symm
    rw [eq,if_pos h,card_union_of_disjoint hd]
    have ac := directed_card S (pre π T) h
    change A.card=S.card*(pre π T).card at ac
    rw [ac,bc,card_pre]
    ring
  · simp [h]

def changed {m : ℕ} (S T : Finset (I m)) (e : Perm m × Pair m) :=
  ¬ (clean e.1 S T ↔ clean (turn e.1 e.2) S T)

def down {m : ℕ} (S T : Finset (I m)) (e : Perm m × Pair m) :=
  clean e.1 S T ∧ ¬ clean (turn e.1 e.2) S T

def up {m : ℕ} (S T : Finset (I m)) (e : Perm m × Pair m) :=
  ¬ clean e.1 S T ∧ clean (turn e.1 e.2) S T

lemma sum_indicator {α M : Type} [Fintype α] [AddCommMonoid M]
    (P : α→Prop) (D : DecidablePred P) (r : M) :
    (∑ a : α, @ite M (P a) (D a) r 0) = ((univ.filter P).card) • r := by
  have eq : @Finset.filter α P D univ=univ.filter P := by ext a; simp
  calc
    _ = ∑ a∈@Finset.filter α P D univ,r := by
      letI : DecidablePred P := D
      exact (Finset.sum_filter (s:=univ) (p:=P) (f:=fun _=>r)).symm
    _ = _ := by rw [eq,sum_const]

lemma turn_count {m : ℕ} (S T : Finset (I m)) :
    ((univ : Finset (Perm m × Pair m)).filter (changed S T)).card =
      4*S.card*T.card*((univ : Finset (Perm m)).filter (fun π => clean π S T)).card := by
  let D : Finset (Perm m × Pair m) := univ.filter (down S T)
  let U : Finset (Perm m × Pair m) := univ.filter (up S T)
  have e : ((univ : Finset (Perm m × Pair m)).filter (changed S T))=D∪U := by
    ext x
    simp only [D,U,mem_filter,mem_univ,true_and,mem_union,changed,down,up]
    tauto
  have hd : Disjoint D U := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (mem_filter.mp hy).2.1 (mem_filter.mp hx).2.1
  have ee : D.card=U.card := by
    apply card_bij (fun x _ => (turn x.1 x.2,x.2))
    · intro x hx
      have h := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_univ _,h.2,by simpa only [turn_twice] using h.1⟩
    · intro x hx y hy hxy
      have h₁ := congrArg (fun p : Perm m × Pair m => p.1) hxy
      have h₂ := congrArg (fun p : Perm m × Pair m => p.2) hxy
      change x.2=y.2 at h₂
      refine Prod.ext ?_ h₂
      change turn x.1 x.2=turn y.1 y.2 at h₁
      rw [←h₂] at h₁
      simpa only [turn_twice] using congrArg (fun π => turn π x.2) h₁
    · intro y hy
      have h := (mem_filter.mp hy).2
      exact ⟨(turn y.1 y.2,y.2),mem_filter.mpr ⟨mem_univ _,h.2,by simpa only [turn_twice] using h.1⟩,
        Prod.ext (turn_twice _ _) rfl⟩
  have dC : D.card= ((univ : Finset (Perm m)).filter (fun π => clean π S T)).card*(2*S.card*T.card) := by
    unfold D
    rw [←univ_product_univ,card_pred_pairs _ _ (fun p e => down S T (p,e)) _
      (fun p e => Classical.propDecidable (down S T (p,e)))]
    calc
      _ = ∑ a : Perm m, (if clean a S T then 2*S.card*T.card else 0) := by
        apply sum_congr rfl
        intro a _
        exact down_card a S T _
      _ = _ := by rw [sum_indicator _ _,nsmul_eq_mul]; rfl
  rw [e,card_union_of_disjoint hd,←ee,dC]
  ring

lemma turn_rate {m b : ℕ} (hm : 2 ≤ m) (S T : Finset (I m))
    (hw : S.card+T.card=b) :
    (((univ : Finset (Perm m × Pair m)).filter (changed S T)).card:ℚ) =
      (Fintype.card (Perm m × Pair m):ℚ)*rate m b S.card := by
  obtain ⟨k,hk,hv⟩ := clean_total S T
  have e : b-S.card=T.card := by omega
  have ht : T.card ≤ m := by simpa using card_le_univ T
  have hC2 : (0:ℚ) < m.choose 2 := by exact_mod_cast Nat.choose_pos hm
  have hCv : (0:ℚ) < m.choose T.card := by exact_mod_cast Nat.choose_pos ht
  have hp : (Fintype.card (Pair m):ℚ) = 2*(m.choose 2:ℚ) := by
    exact_mod_cast ((card_pairs m).trans (two_choose m).symm)
  rw [turn_count,hv,Fintype.card_prod,hk]
  unfold rate
  rw [e]
  push_cast
  rw [hp]
  field_simp
  ring

def mark (P : Prop) : ℚ := if P then 1 else 0

lemma mark_card {α : Type} [Fintype α] (P : α→Prop) (D : DecidablePred P) :
    ((@Finset.filter α P D univ).card:ℚ) = ∑ x, mark (P x) := by
  have e : @Finset.filter α P D univ=@Finset.filter α P (fun _=>Classical.propDecidable _) univ := by
    ext x
    simp
  have h := sum_indicator P (fun _=>Classical.propDecidable _) (1:ℚ)
  refine (congrArg (fun s : Finset α => (s.card:ℚ)) e).trans ?_
  simpa only [mark,nsmul_eq_mul,mul_one] using h.symm

lemma probe_avg {m b p : ℕ} (hm : 2 ≤ m) (hp : 0 < p) (hb : b+p=m+1)
    (u : Fin (b+1)) (hmax : ∀ v : Fin (b+1), rate m b v≤rate m b u)
    (z : Probe m) (hz : width z≤b) :
    (∑ e : Perm m × Pair m,
      mark (ans (e.1,fun _ => false) z%2^p ≠ ans (turn e.1 e.2,fun _ => false) z%2^p))
       ≤ (Fintype.card (Perm m×Pair m):ℚ)*rate m b u := by
  have bpos : (0:ℚ)<2^(p-1) := by positivity
  have nz : (2:ℕ)^(p-1)≠0 := by positivity
  by_cases H : legal z ∧ width z=b
  · have h (e : Perm m × Pair m) :
      (ans (e.1,fun _ => false) z%2^p ≠ ans (turn e.1 e.2,fun _ => false) z%2^p)
        ↔ changed (pins z.1) (pins z.2) e := by
      rw [truncation hp hb _ _ hz,truncation hp hb _ _ hz]
      simp only [H.1,H.2,true_and,changed]
      by_cases h₁ : clean e.1 (pins z.1) (pins z.2) <;>
        by_cases h₂ : clean (turn e.1 e.2) (pins z.1) (pins z.2) <;>
        simp [h₁,h₂,nz,Ne.symm nz]
    simp only [h]
    rw [←mark_card (changed (pins z.1) (pins z.2)) (fun _ => Classical.propDecidable _),
      turn_rate hm _ _ H.2]
    have le : (pins z.1).card<b+1 := by unfold width at hz; omega
    exact mul_le_mul_of_nonneg_left (hmax ⟨_,le⟩) (by positivity)
  · have h₀ (x : Hidden m) : ans x z%2^p=0 := by
      rw [truncation hp hb _ _ hz]
      exact if_neg (fun h => H ⟨h.1,h.2.1⟩)
    simp only [h₀,ne_self_iff_false,mark,if_false,sum_const_zero]
    apply mul_nonneg (by positivity)
    unfold rate
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma bank_upper {m b p : ℕ} (hm : 2 ≤ m) (hp : 0 < p) (hb : b+p=m+1)
    (u : Fin (b+1)) (hmax : ∀ v : Fin (b+1), rate m b v≤rate m b u)
    (q : ℕ) (B : Fin q→Probe m) (hB : ∀ k,width (B k)≤b) :
    ∃ (π : Perm m) (i j : I m), i≠j ∧
      (dist p B (π,fun _=>false) ((Equiv.swap i j).trans π,fun _=>false):ℚ)≤q*rate m b u := by
  let F (e : Perm m×Pair m) := (dist p B (e.1,fun _=>false) (turn e.1 e.2,fun _=>false):ℚ)
  have havePair : Nonempty (Pair m) := by
    let i : I m := ⟨0,by omega⟩
    let j : I m := ⟨1,by omega⟩
    exact ⟨⟨(i,j),fun eq => (by decide : (0:ℕ)≠1) (congrArg Fin.val eq)⟩⟩
  have pos : (0:ℚ) < Fintype.card (Perm m×Pair m) := by exact_mod_cast Fintype.card_pos
  obtain ⟨e,_,he⟩ := (univ : Finset (Perm m×Pair m)).exists_min_image F univ_nonempty
  have Fsum : (∑ e' : Perm m×Pair m,F e') ≤ (Fintype.card (Perm m×Pair m):ℚ)*(q*rate m b u) := by
    have hf (e' : Perm m×Pair m) :
        F e' = ∑ k : Fin q, mark (ans (e'.1,fun _=>false) (B k)%2^p ≠
          ans (turn e'.1 e'.2,fun _=>false) (B k)%2^p) := mark_card _ _
    simp_rw [hf]
    rw [sum_comm]
    refine (sum_le_sum (fun k _ => probe_avg hm hp hb u hmax (B k) (hB k))).trans_eq ?_
    simp [nsmul_eq_mul]
    ring
  have minle : (Fintype.card (Perm m×Pair m):ℚ)*F e ≤ ∑ e' : Perm m×Pair m,F e' := by
    simpa [nsmul_eq_mul] using sum_le_sum (fun e' (he' : e'∈(univ : Finset (Perm m×Pair m))) => he e' he')
  exact ⟨e.1,e.2.val.1,e.2.val.2,e.2.prop,(mul_le_mul_iff_of_pos_left pos).mp (minle.trans Fsum)⟩

lemma choose_with {m w : ℕ} (F : Finset (I m)) (x : I m) (hx : x∈F) (hw : 0<w) :
    ((subs m w).filter (fun S => S⊆F ∧ x∈S)).card = (F.card-1).choose (w-1) := by
  rw [←card_erase_of_mem hx,←card_powersetCard]
  apply card_bij (fun S _ => S.erase x)
  · intro S hS
    obtain ⟨hc,he,hx⟩ := mem_filter.mp hS
    apply mem_powersetCard.mpr
    refine ⟨?_,by rw [card_erase_of_mem hx,mem_subs.mp hc]⟩
    intro y hy
    exact mem_erase.mpr ⟨(mem_erase.mp hy).1,he (mem_erase.mp hy).2⟩
  · intro S hS T hT e
    have hs := (mem_filter.mp hS).2.2
    have ht := (mem_filter.mp hT).2.2
    rw [←insert_erase hs,←insert_erase ht,e]
  · intro S hS
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hS
    have xn : x∉S := fun h => notMem_erase _ _ (hsub h)
    refine ⟨insert x S,mem_filter.mpr ⟨mem_subs.mpr ?_,insert_subset_iff.mpr ⟨hx,fun _ hy => mem_of_mem_erase (hsub hy)⟩,mem_insert_self _ _⟩,
      erase_insert xn⟩
    rw [card_insert_of_notMem xn,hc]
    omega

lemma hitting_one {m w : ℕ} (F : Finset (I m)) (x : I m) (hx : x∉F) (hw : 0<w) :
    ((subs m w).filter (fun S => Disjoint S F ∧ x∈S)).card = (m-F.card-1).choose (w-1) := by
  let B := (univ : Finset (I m))\F
  have hB : B.card=m-F.card := by simp [B,card_sdiff_of_subset (subset_univ _)]
  have he : (subs m w).filter (fun S => Disjoint S F ∧ x∈S) =
      (subs m w).filter (fun S => S⊆B ∧ x∈S) := by
    ext S
    simp [B,Finset.disjoint_left,subset_iff]
  rw [he,choose_with B x (by simp [B,hx]) hw,hB]

def separating {m u : ℕ} (a b : I m) : Finset (Finset (I m)) :=
  (subs m u).filter (fun S => (a∈S ∧ b∉S) ∨ (b∈S ∧ a∉S))

lemma sep_count {m u : ℕ} (a b : I m) (hn : a≠b) (hu : 0<u) :
    (separating (u:=u) a b).card = 2*(m-2).choose (u-1) := by
  let A := (subs m u).filter (fun S => Disjoint S {b} ∧ a∈S)
  let B := (subs m u).filter (fun S => Disjoint S {a} ∧ b∈S)
  have he : separating (u:=u) a b=A∪B := by
    ext S
    simp [separating,A,B,Finset.disjoint_singleton_right,and_comm] <;> tauto
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro S hS hT
    exact (Finset.disjoint_singleton_right.mp (mem_filter.mp hS).2.1) (mem_filter.mp hT).2.2
  have ha : A.card=(m-2).choose (u-1) := by
    have h := hitting_one (w:=u) ({b} : Finset (I m)) a (by simpa) hu
    simpa only [card_singleton,Nat.sub_sub] using h
  have hb : B.card=(m-2).choose (u-1) := by
    have h := hitting_one (w:=u) ({a} : Finset (I m)) b (by simpa [ne_comm]) hu
    simpa only [card_singleton,Nat.sub_sub] using h
  rw [he,card_union_of_disjoint hd,ha,hb,two_mul]

lemma sep_img {m u : ℕ} (π σ : Perm m) (hne : π≠σ) :
    ∃ a b : I m, a≠b ∧ ∀ S∈(separating (u:=u) a b), img π S≠img σ S := by
  obtain ⟨a,ha⟩ : ∃ a, π a≠σ a := by
    by_contra! h
    exact hne (Equiv.ext h)
  let b := π.symm (σ a)
  have eq : π b=σ a := π.apply_symm_apply _
  have hab : a≠b := fun h => ha (h ▸ eq)
  refine ⟨a,b,hab,fun S hS he => ?_⟩
  have C : b∈S ↔ a∈S := by
    have e : σ a∈img π S ↔ σ a∈img σ S := by rw [he]
    simpa only [mem_img,Equiv.symm_apply_apply,b] using e
  rcases (mem_filter.mp hS).2 with e | e <;> tauto

lemma column_lower {m v : ℕ} (P Q : Finset (I m)) (hh : P.card=Q.card) (hn : P≠Q) (hv : 0<v) :
    2*(m-P.card-1).choose (v-1) ≤
    ((subs m v).filter (fun S => ¬(Disjoint S P ↔ Disjoint S Q))).card := by
  have ns : ¬P⊆Q := fun e => hn (eq_of_subset_of_card_le e hh.ge)
  have nt : ¬Q⊆P := fun e => hn (eq_of_subset_of_card_le e hh.le).symm
  obtain ⟨a,ha,ha'⟩ := not_subset.mp ns
  obtain ⟨b,hb,hb'⟩ := not_subset.mp nt
  let A := (subs m v).filter (fun S => Disjoint S P ∧ b∈S)
  let B := (subs m v).filter (fun S => Disjoint S Q ∧ a∈S)
  have ca : A.card=(m-P.card-1).choose (v-1) := hitting_one P b hb' hv
  have cb : B.card=(m-P.card-1).choose (v-1) := by rw [hh]; exact hitting_one Q a ha' hv
  have disj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact Finset.disjoint_left.mp (mem_filter.mp hi).2.1 (mem_filter.mp hj).2.2 ha
  have sub : A∪B ⊆ (subs m v).filter (fun S => ¬(Disjoint S P ↔ Disjoint S Q)) := by
    intro S h
    rcases mem_union.mp h with h | h
    · obtain ⟨hs,hP,hS⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hs,fun e => Finset.disjoint_left.mp (e.mp hP) hS hb⟩
    · obtain ⟨hs,hQ,hS⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hs,fun e => Finset.disjoint_left.mp (e.mpr hQ) hS ha⟩
  have h := card_le_card sub
  rwa [card_union_of_disjoint disj,ca,cb,←two_mul] at h

lemma grid_lower {m u v : ℕ} (hu : 0<u) (hv : 0<v) {π σ : Perm m} (hn : π≠σ) :
    4*(m-2).choose (u-1)*(m-u-1).choose (v-1) ≤
      (((subs m u)×ˢ(subs m v)).filter (fun z => ¬(clean π z.1 z.2 ↔ clean σ z.1 z.2))).card := by
  obtain ⟨a,b,hab,sep⟩ := sep_img (u:=u) π σ hn
  let Z := (subs m u)×ˢ(subs m v)
  let F (S : Finset (I m)) := ((subs m v).filter (fun T => ¬(clean π S T ↔ clean σ S T))).card
  have h (S : Finset (I m)) (hs : S∈separating (u:=u) a b) :
      2*(m-u-1).choose (v-1) ≤ F S := by
    have cS : S.card=u := mem_subs.mp (mem_filter.mp hs).1
    have e := column_lower (img π S) (img σ S) (by simp [card_img]) (sep S hs) hv
    simpa only [F,card_img,cS,clean_img] using e
  have sub : separating (u:=u) a b ⊆ subs m u := filter_subset _ _
  let c : ∀ a, DecidablePred (fun T => ¬(clean π a T ↔ clean σ a T)) :=
    fun a T => Classical.propDecidable _
  rw [card_pred_pairs _ _ (fun S T => ¬(clean π S T ↔ clean σ S T)) _ c]
  have E : (∑ a∈subs m u, (@Finset.filter (Finset (I m)) _ (c a) (subs m v)).card) =
      ∑ a∈subs m u,F a := by
    apply sum_congr rfl
    intro a _
    apply congrArg Finset.card
    ext T
    simp [F]
  rw [E]
  have e := (sum_le_sum (fun S hs => h S hs)).trans
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
  rw [sum_const,nsmul_eq_mul,sep_count a b hab hu] at e
  have eq : 4*(m-2).choose (u-1)*(m-u-1).choose (v-1) =
      (2*(m-2).choose (u-1))*(2*(m-u-1).choose (v-1)) := by ring
  exact eq ▸ e

lemma major_formula {m u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hb : u+v ≤ m) :
    ((m.choose u * m.choose v:ℕ):ℚ)*rate m (u+v) u =
      (4*(m-2).choose (u-1)*(m-u-1).choose (v-1):ℕ) := by
  have m2 : 2 ≤ m := by omega
  have um : u ≤ m := by omega
  have vm : v ≤ m := by omega
  have up : (u-1)+1=u := by omega
  have vp : (v-1)+1=v := by omega
  have mp : (m-2)+1=m-1 := by omega
  have mp' : (m-1)+1=m := by omega
  have mx : (m-u-1)+1=m-u := by omega
  have a := Nat.add_one_mul_choose_eq (m-2) (u-1)
  have b := Nat.choose_mul_succ_eq (m-1) u
  have c := Nat.add_one_mul_choose_eq (m-u-1) (v-1)
  rw [mp,up] at a
  rw [mp'] at b
  rw [mx,vp] at c
  have e : 4*(m-2).choose (u-1)*(m-u-1).choose (v-1)*m.choose 2 =
       (m.choose u) * (2*u*v*(m-u).choose v) := by
    calc
      _ = 2*m*((m-1)*(m-2).choose (u-1))*(m-u-1).choose (v-1) := by
        rw [show 4*(m-2).choose (u-1)*(m-u-1).choose (v-1)*m.choose 2 =
            2*(2*m.choose 2)*(m-2).choose (u-1)*(m-u-1).choose (v-1) by ring, two_choose]
        ring
      _ = 2*(m.choose u)*u*((m-u)*(m-u-1).choose (v-1)) := by
        rw [a,show 2*m*((m-1).choose u*u)*(m-u-1).choose (v-1) =
          2*((m-1).choose u*m)*u*(m-u-1).choose (v-1) by ring,b]
        ring
      _ = _ := by rw [c]; ring
  have hc : (0:ℚ) < m.choose 2 := by exact_mod_cast Nat.choose_pos m2
  have hd : (0:ℚ) < m.choose v := by exact_mod_cast Nat.choose_pos vm
  unfold rate
  rw [Nat.add_sub_cancel_left]
  push_cast
  field_simp
  have E : ((4*(m-2).choose (u-1)*(m-u-1).choose (v-1)*m.choose 2:ℕ):ℚ) =
      ((m.choose u * (2*u*v*(m-u).choose v):ℕ):ℚ) := by exact_mod_cast e
  push_cast at E
  nlinarith only [E]

lemma bank_lower {m b p : ℕ} (hp : 0<p) (hb : b+p=m+1) (u : Fin (b+1))
    (hu : 0 < u.val) (hv : 0 < b-u.val) :
    ∃ (q : ℕ) (B : Fin q→Probe m), 0<q ∧ (∀ i,width (B i)=b) ∧
      ∀ x y : Hidden m, x.1≠y.1 → (q:ℚ)*rate m b u≤dist p B x y := by
  let v := b-u.val
  have uv : u.val+v=b := by have := u.isLt; omega
  have ub : u.val+v ≤ m := by omega
  let F := (subs m u)×ˢ(subs m v)
  let q := F.card
  let index : Fin q ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let B (i : Fin q) := bankProbe (index i).val.1 (index i).val.2
  have qb : q=m.choose u*m.choose v := by simp [q,F,card_subs]
  have pos : 0<q := by rw [qb]; exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have cardB (i : Fin q) :
      (index i).val.1.card=u.val ∧ (index i).val.2.card=v :=
    let h := mem_product.mp (index i).prop
    ⟨mem_subs.mp h.1,mem_subs.mp h.2⟩
  have wb (i : Fin q) : width (B i)=b := by
    unfold B width bankProbe
    rw [bank_pins,bank_pins,(cardB i).1,(cardB i).2]
    exact uv
  refine ⟨q,B,pos,wb,?_⟩
  intro x y h
  have cond (i : Fin q) :
      ans x (B i)%2^p ≠ ans y (B i)%2^p ↔
        ¬(clean x.1 (index i).val.1 (index i).val.2 ↔
          clean y.1 (index i).val.1 (index i).val.2) := by
    have reply (s : Hidden m) : ans s (B i)%2^p =
        if clean s.1 (index i).val.1 (index i).val.2 then 2^(p-1) else 0 := by
      have W : width (B i)≤b := (wb i).le
      have L : legal (B i) := bank_legal _ _
      have lp : pins (B i).1=(index i).val.1 := bank_pins _
      have rp : pins (B i).2=(index i).val.2 := bank_pins _
      rw [truncation hp hb s (B i) W]
      by_cases h : clean s.1 (index i).val.1 (index i).val.2
      · have yes : legal (B i) ∧ width (B i)=b ∧ clean s.1 (pins (B i).1) (pins (B i).2) :=
          ⟨L,wb i,by rwa [lp,rp]⟩
        exact (ite_eq_left yes).trans (ite_eq_left h).symm
      · have no : ¬(legal (B i) ∧ width (B i)=b ∧ clean s.1 (pins (B i).1) (pins (B i).2)) := by
          intro e
          apply h
          simpa only [lp,rp] using e.2.2
        exact (ite_eq_right no).trans (ite_eq_right h).symm
    rw [reply,reply]
    have nz : (2:ℕ)^(p-1)≠0 := by positivity
    by_cases h₁ : clean x.1 (index i).val.1 (index i).val.2 <;>
      by_cases h₂ : clean y.1 (index i).val.1 (index i).val.2 <;>
      simp [h₁,h₂,nz,Ne.symm nz]
  have c : dist p B x y =
      (F.filter (fun z => ¬(clean x.1 z.1 z.2 ↔ clean y.1 z.1 z.2))).card := by
    unfold dist
    refine card_bij (fun i _ => (index i).val) ?_ ?_ ?_
    · intro i hi
      exact mem_filter.mpr ⟨(index i).prop,(cond i).mp (mem_filter.mp hi).2⟩
    · exact fun _ _ _ _ e => index.injective (Subtype.ext e)
    · intro z hz
      let j := index.symm ⟨z,(mem_filter.mp hz).1⟩
      have he : (index j).val=z := congrArg Subtype.val (index.apply_symm_apply _)
      refine ⟨j,mem_filter.mpr ⟨mem_univ _,(cond j).mpr ?_⟩,he⟩
      rw [he]
      exact (mem_filter.mp hz).2
  have lo := grid_lower (u:=u.val) (v:=v) hu hv h
  have er : rate m b u = rate m (u.val+v) u := congrArg (fun s => rate m s u) uv.symm
  have hh : (q:ℚ)*rate m b u = (4*(m-2).choose (u.val-1)*(m-u.val-1).choose (v-1):ℕ) := by
    rw [qb,er,major_formula hu hv ub]
  rw [hh]
  rw [c]
  exact_mod_cast lo

lemma binom_mid {m u : ℕ} (hl : 2 ≤ u) (hr : u ≤ m-2) : m.choose 2 ≤ m.choose u := by
  have hmid (r : ℕ) (hlo : 2 ≤ r) (hhi : r ≤ m/2) : m.choose 2 ≤ m.choose r := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hlo
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have h : 2+k < m/2 := by omega
      exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left h)
  by_cases h : u ≤ m/2
  · exact hmid _ hl h
  · rw [←Nat.choose_symm (by omega : u ≤ m)]
    exact hmid _ (by omega) (by omega)

lemma border_end {m : ℕ} (hm : 2 ≤ m) : rate m m 1=4/(m:ℚ)^2 := by
  have h₁ := Nat.choose_symm (by omega : 1 ≤ m)
  rw [Nat.choose_one_right] at h₁
  have e : (2:ℚ)*(m.choose 2:ℚ) = (m:ℚ)*((m:ℚ)-1) := by
    have h : (2:ℚ)*(m.choose 2:ℚ) = (m:ℚ)*((m-1:ℕ):ℚ) := by exact_mod_cast two_choose m
    rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at h
    exact h
  unfold rate
  rw [Nat.choose_self,h₁]
  push_cast [Nat.cast_sub (by omega : 1 ≤ m)]
  have hc : (m.choose 2:ℚ)≠0 := by exact_mod_cast (Nat.choose_pos hm).ne'
  have hm' : (m:ℚ)≠0 := by exact_mod_cast (by omega : m≠0)
  apply (div_eq_div_iff (mul_ne_zero hc hm') (pow_ne_zero _ hm')).mpr
  linear_combination -(2*(m:ℚ)) * e

lemma border_max {m u : ℕ} (hm : 2 ≤ m) (hu : u ≤ m) :
    rate m m u≤4/(m:ℚ)^2 := by
  let v := m-u
  have uv : u+v=m := by omega
  by_cases hz : u=0 ∨ v=0
  · rcases hz with e | e
    · subst u
      simp [rate]; positivity
    · have e' : m-u=0 := e
      simp [rate,e']; positivity
  have u0 : 0<u := Nat.pos_of_ne_zero (fun e => hz (Or.inl e))
  have v0 : 0<v := Nat.pos_of_ne_zero (fun e => hz (Or.inr e))
  by_cases h : u=1
  · rw [h,border_end hm]
  by_cases h' : v=1
  · have e : m-u=1 := h'
    have e' : u=m-1 := by omega
    have ee : rate m m u=rate m m 1 := by
      unfold rate
      rw [e, e',Nat.choose_one_right,Nat.choose_self]
      have eqs : m.choose (m-1)=m := (Nat.choose_symm (by omega : 1 ≤ m)).trans (Nat.choose_one_right m)
      rw [eqs]
      simp [mul_comm]
    rw [ee,border_end hm]
  have m4 : 4 ≤ m := by omega
  have c : (m.choose 2:ℚ) ≤ m.choose v := by exact_mod_cast binom_mid (by omega : 2 ≤ v) (by omega : v ≤ m-2)
  have cm : (0:ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  have C : (0:ℚ) < m.choose 2 := by exact_mod_cast Nat.choose_pos hm
  have D : (0:ℚ) < m.choose v := C.trans_le c
  have E : (2:ℚ)*(m.choose 2:ℚ)=(m:ℚ)*((m:ℚ)-1) := by
    have H : (2:ℚ)*(m.choose 2:ℚ)=(m:ℚ)*((m-1:ℕ):ℚ) := by exact_mod_cast two_choose m
    rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at H
    exact H
  have rs : (u:ℚ)+(v:ℚ)=m := by exact_mod_cast uv
  have r1 : 4*(u:ℚ)*v≤(m:ℚ)^2 := by nlinarith [sq_nonneg ((u:ℚ)-(v:ℚ))]
  have r2 : (m:ℚ)^2≤2*((m:ℚ)-1)^2 := by
    have H : (4:ℚ) ≤ m := by exact_mod_cast m4
    nlinarith [sq_nonneg ((m:ℚ)-4)]
  have r3 : (2:ℚ)*(u:ℚ)*(v:ℚ)*(m:ℚ)^2 ≤ 4*(m.choose 2:ℚ)*(m.choose v:ℚ) := by
    calc
      _ ≤ (m:ℚ)^2*(m:ℚ)^2/2 := by nlinarith [mul_le_mul_of_nonneg_right r1 (sq_nonneg (m:ℚ))]
      _ ≤ (m:ℚ)^2*((m:ℚ)-1)^2 := by nlinarith [mul_le_mul_of_nonneg_right r2 (sq_nonneg (m:ℚ))]
      _ = (2*(m.choose 2:ℚ))^2 := by rw [E]; ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left c C.le]
  unfold rate
  change ((2*u*v*(m-u).choose v:ℕ):ℚ)/((m.choose 2*m.choose v:ℕ):ℚ)≤_
  rw [show m-u=v from rfl,Nat.choose_self,mul_one]
  push_cast
  apply (div_le_div_iff₀ (mul_pos C D) (pow_pos cm _)).mpr
  simpa only [mul_assoc] using r3

lemma all {m b p : ℕ} (hb : 2≤b) (hp : 0<p) (ht : b+p=m+1) :
    ∃ u : Fin (b+1), (∀ v : Fin (b+1), rate m b v≤rate m b u) ∧
      (b=m → rate m b u=4/(m:ℚ)^2) ∧
      (∀ (q : ℕ) (B : Fin q→Probe m), (∀ i,width (B i)≤b) →
        ∃ (π : Perm m) (i j : I m), i≠j ∧
          (dist p B (π,fun _=>false) ((Equiv.swap i j).trans π,fun _=>false):ℚ)≤q*rate m b u) ∧
      (∃ (q : ℕ) (B : Fin q→Probe m), 0<q ∧ (∀ i,width (B i)=b) ∧
        ∀ x y : Hidden m, x.1≠y.1 → (q:ℚ)*rate m b u≤dist p B x y) := by
  have hm : 2 ≤ m := by omega
  obtain ⟨u,_,hmax⟩ := (univ : Finset (Fin (b+1))).exists_max_image (fun v => rate m b v) univ_nonempty
  have max : ∀ v : Fin (b+1), rate m b v≤rate m b u := fun v => hmax v (mem_univ v)
  let one : Fin (b+1) := ⟨1,by omega⟩
  have R1 : 0 < rate m b one := by
    unfold rate
    change (0:ℚ) < (↑(2*1*(b-1)*(m-1).choose (b-1)):ℚ)/↑(m.choose 2*m.choose (b-1))
    apply div_pos
    · have H := Nat.choose_pos (by omega : b-1 ≤ m-1)
      have e : 0<2*1*(b-1)*(m-1).choose (b-1) := by
        have hh : 0 < b-1 := by omega
        positivity
      exact_mod_cast e
    · exact_mod_cast Nat.mul_pos (Nat.choose_pos hm) (Nat.choose_pos (by omega : b-1 ≤ m))
  have R : 0 < rate m b u := R1.trans_le (max one)
  have left : 0<u.val := by
    by_contra! hn
    have e : u.val=0 := by omega
    simp [rate,e] at R
  have right : 0 < b-u.val := by
    by_contra! hn
    have e : b-u.val=0 := by omega
    simp [rate,e] at R
  refine ⟨u,max,?_,bank_upper hm hp ht u max,bank_lower hp ht u left right⟩
  intro he
  subst b
  have e := max one
  have hh : rate m m one=4/(m:ℚ)^2 := border_end hm
  have um : u.val ≤ m := Nat.le_of_lt_succ u.isLt
  exact le_antisymm (border_max hm um) (hh ▸ e)

end

end PEqualNP.Outside.L_lib_1926_aux

set_option maxHeartbeats 1800000 in
theorem PEqualNP.Outside.L_lib_1926 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m b p : Nat), 2 ≤ b → 0 < p → b+p = m+1 →
  let I := Fin m
  let Hidden := (Equiv.Perm I) × (I → Bool)
  let Probe := (I → Fin 4) × (I → Fin 4)
  let fits := fun (a : Fin 4) (v : Bool) => a = 3 ∨ a = (if v then 1 else 2)
  let ans := fun (x : Hidden) (probe : Probe) =>
    (Finset.univ.filter (fun s : I → Bool => ∀ i,
      fits (probe.1 i) (s i) ∧ fits (probe.2 (x.1 i)) (if x.2 i then !(s i) else s i))).card
  let width := fun (z : Probe) =>
    (Finset.univ.filter (fun i => z.1 i ≠ 3)).card +
    (Finset.univ.filter (fun i => z.2 i ≠ 3)).card
  let dist := fun (q : Nat) (bank : Fin q → Probe) (x y : Hidden) =>
    (Finset.univ.filter (fun k =>
      ans x (bank k) % (2^p) ≠ ans y (bank k) % (2^p))).card
  let rate := fun (u : Nat) =>
    (2*u*(b-u)*Nat.choose (m-u) (b-u) : Nat) /
      ((Nat.choose m 2 * Nat.choose m (b-u) : Nat) : ℚ)
  ∃ u : Fin (b+1), (∀ v : Fin (b+1), rate v ≤ rate u) ∧
    (b = m → rate u = (4 : ℚ)/(m : ℚ)^2) ∧
    (∀ (q : Nat) (bank : Fin q → Probe), (∀ k, width (bank k) ≤ b) →
      ∃ (π : Equiv.Perm I) (i j : I), i ≠ j ∧
        (dist q bank (π, fun _ => false) ((Equiv.swap i j).trans π, fun _ => false) : ℚ)
          ≤ (q : ℚ)*rate u) ∧
    (∃ (q : Nat) (bank : Fin q → Probe), 0 < q ∧ (∀ k, width (bank k) = b) ∧
      ∀ x y : Hidden, x.1 ≠ y.1 → (q : ℚ)*rate u ≤ dist q bank x y) := by
  intro m b p hb hp ht I Hidden Probe fits ans width dist rate
  have ae (x : Hidden) (z : Probe) : ans x z=L_lib_1926_aux.ans x z := by
    unfold ans L_lib_1926_aux.ans
    apply congrArg Finset.card
    ext s
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    apply forall_congr'
    intro i
    have e (a : Fin 4) (b : Bool) : fits a b ↔ L_lib_1926_aux.fits a b := by
      cases b <;> simp [fits,L_lib_1926_aux.fits]
    cases h : x.2 i <;> simp [h,e]
  have de (q : ℕ) (B : Fin q→Probe) (x y : Hidden) :
      dist q B x y=L_lib_1926_aux.dist p B x y := by
    unfold dist L_lib_1926_aux.dist
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,ae]
  have we (z : Probe) : width z=L_lib_1926_aux.width z := by
    unfold width L_lib_1926_aux.width L_lib_1926_aux.pins
    congr 1 <;> apply congrArg Finset.card <;> ext i <;> simp
  have re (u : ℕ) : rate u=L_lib_1926_aux.rate m b u := rfl
  obtain ⟨u,hmax,hborder,hupper,hlower⟩ := L_lib_1926_aux.all hb hp ht
  refine ⟨u,hmax,hborder,?_,?_⟩
  · intro q B hB
    have W (i : Fin q) : L_lib_1926_aux.width (B i)≤b := (we (B i)) ▸ hB i
    obtain ⟨π,i,j,ne,hl⟩ := hupper q B W
    refine ⟨π,i,j,ne,?_⟩
    have he (D : DecidableEq I) :
        (L_lib_1926_aux.dist p B (π,fun _=>false)
          ((@Equiv.swap I D i j).trans π,fun _=>false) : ℚ) ≤
          (q:ℚ)*L_lib_1926_aux.rate m b u := by
      have e : D = instDecidableEqFin m := Subsingleton.elim _ _
      rw [e]
      exact hl
    simp only [de,re]
    exact he _
  · obtain ⟨q,B,hq,hB,h⟩ := hlower
    refine ⟨q,B,hq,fun i => (we (B i)).trans (hB i),?_⟩
    intro x y ne
    change (q:ℚ)*rate u≤(dist q B x y:ℚ)
    rw [de q B x y,re]
    exact h x y ne
