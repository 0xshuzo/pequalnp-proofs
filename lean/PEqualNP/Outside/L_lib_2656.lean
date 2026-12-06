import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2656_aux

private abbrev Cell (n : ℕ) := Fin n × Fin n
private abbrev Board (n : ℕ) := Finset (Cell n)

private def rook {n : ℕ} (D : Board n) : Prop :=
  ∀ a∈D, ∀ b∈D, a.1=b.1 ∨ a.2=b.2 → a=b

private def rem {n : ℕ} (D : Board n) (z : Cell n) : Board n :=
  D.filter (fun a => a.1≠z.1 ∧ a.2≠z.2)

private noncomputable def cofactor {n : ℕ} (D : Board n) (z : Cell n) : ℕ :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
    π z.1=z.2 ∧ ∀ a∈D, a.1≠z.1 → π a.1≠a.2)).card

private theorem rem_rook {n : ℕ} (D : Board n) (hD : rook D) (z : Cell n) :
    rook (insert z (rem D z)) := by
  intro a ha b hb he
  rcases Finset.mem_insert.mp ha with rfl|ha <;> rcases Finset.mem_insert.mp hb with rfl|hb
  · rfl
  · exact False.elim (he.elim (fun h => (Finset.mem_filter.mp hb).2.1 h.symm)
      (fun h => (Finset.mem_filter.mp hb).2.2 h.symm))
  · exact False.elim (he.elim (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp ha).2.2)
  · exact hD a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 he

private def zero {n : ℕ} (hn : 0 < n) : Fin n := ⟨0,hn⟩

private noncomputable def canon {n : ℕ} (hn : 0 < n) (k : ℕ) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter (fun σ => σ (zero hn)=zero hn ∧
    ∀ i : Fin n, 0 < i.val → i.val ≤ k → σ i≠i)

private def transport {α : Type} (u v : Equiv.Perm α) : Equiv.Perm (Equiv.Perm α) :=
  ⟨fun π => (u.symm.trans π).trans v,fun π => (u.trans π).trans v.symm,
    fun π => by ext a; simp,fun π => by ext a; simp⟩

private theorem transport_apply {α : Type} (u v π : Equiv.Perm α) (a : α) :
    transport u v π (u a)=v (π a) := by
  change v (π (u.symm (u a)))=_
  simp

private theorem normal {n : ℕ} (hn : 0 < n) (D : Board n) (hD : rook D) (z : Cell n) :
    (rem D z).card < n ∧ cofactor D z = (canon hn (rem D z).card).card := by
  classical
  let R := rem D z
  let W := insert z R
  let s : ↥W := ⟨z,Finset.mem_insert_self _ _⟩
  have hW : rook W := rem_rook D hD z
  have hr : Function.Injective (fun a : ↥W => a.val.1) := fun a b h =>
    Subtype.ext (hW a.val a.property b.val b.property (Or.inl h))
  have hc : Function.Injective (fun a : ↥W => a.val.2) := fun a b h =>
    Subtype.ext (hW a.val a.property b.val b.property (Or.inr h))
  have hWn : W.card ≤ n := by simpa using Fintype.card_le_of_injective _ hr
  have hz : z∉R := by simp [R,rem]
  have hw : W.card=R.card+1 := Finset.card_insert_of_notMem hz
  have hp : 0 < W.card := by omega
  let e : ↥W ≃ Fin W.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let l : ↥W ≃ Fin W.card := e.trans (Equiv.swap (e s) (zero hp))
  let lab (a : ↥W) : Fin n := Fin.castLE hWn (l a)
  have labs : lab s=zero hn := by
    apply Fin.ext
    change (Equiv.swap (e s) (zero hp) (e s)).val=0
    rw [Equiv.swap_apply_left]
    rfl
  have li : Function.Injective lab := fun _ _ h =>
    l.injective (Fin.ext (congrArg (fun i : Fin n => i.val) h))
  obtain ⟨u,hu⟩ := Equiv.Perm.exists_extending_pair (fun a : ↥W => a.val.1) lab hr li
  obtain ⟨v,hv⟩ := Equiv.Perm.exists_extending_pair (fun a : ↥W => a.val.2) lab hc li
  have uz : u z.1=zero hn := (hu s).trans labs
  have vz : v z.2=zero hn := (hv s).trans labs
  let T := transport u v
  have hfix (π : Equiv.Perm (Fin n)) : T π (zero hn)=zero hn ↔ π z.1=z.2 := by
    have h := transport_apply u v π z.1
    rw [uz] at h
    change T π (zero hn)=v (π z.1) at h
    rw [h,← vz,v.apply_eq_iff_eq]
  have lookup (i : Fin n) (hi : 0 < i.val) (h' : i.val ≤ R.card) :
      ∃ a∈R, u a.1=i ∧ v a.2=i := by
    let j : Fin W.card := ⟨i.val,by omega⟩
    let a := l.symm j
    have ha : lab a=i := by
      apply Fin.ext
      change (l (l.symm j)).val=i.val
      rw [l.apply_symm_apply]
    rcases Finset.mem_insert.mp a.property with hz'|haR
    · have he : a=s := Subtype.ext hz'
      rw [he,labs] at ha
      have h0 : 0=i.val := congrArg Fin.val ha
      omega
    · exact ⟨a.val,haR,(hu a).trans ha,(hv a).trans ha⟩
  have index (a : Cell n) (ha : a∈R) :
      ∃ i : Fin n, 0 < i.val ∧ i.val ≤ R.card ∧ u a.1=i ∧ v a.2=i := by
    let q : ↥W := ⟨a,Finset.mem_insert_of_mem ha⟩
    have hl : (lab q).val < W.card := (l q).isLt
    have hpos : 0<(lab q).val := by
      by_contra! h
      have he : lab q=zero hn := Fin.ext (by change (lab q).val=0; omega)
      have h' : q=s := li (he.trans labs.symm)
      exact hz (by rwa [show a=z from congrArg Subtype.val h'] at ha)
    exact ⟨lab q,hpos,by omega,hu q,hv q⟩
  have avoid (π : Equiv.Perm (Fin n)) (hp : π z.1=z.2) :
      (∀ a∈D, a.1≠z.1 → π a.1≠a.2) ↔ (∀ a∈R, π a.1≠a.2) := by
    constructor
    · exact fun h a ha => h a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2.1
    · intro h a ha h1 he
      by_cases h2 : a.2=z.2
      · exact h1 (π.injective (he.trans (h2.trans hp.symm)))
      · exact h a (Finset.mem_filter.mpr ⟨ha,h1,h2⟩) he
  have hcanon (π : Equiv.Perm (Fin n)) :
      (π z.1=z.2 ∧ ∀ a∈D, a.1≠z.1 → π a.1≠a.2) ↔
        T π∈canon hn R.card := by
    simp only [canon,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨hfix',ha⟩
      refine ⟨(hfix π).mpr hfix',fun i hi hi' hEq => ?_⟩
      obtain ⟨a,haR,hu',hv'⟩ := lookup i hi hi'
      have h := transport_apply u v π a.1
      rw [hu'] at h
      exact (avoid π hfix').mp ha a haR (v.injective (h.symm.trans (hEq.trans hv'.symm)))
    · rintro ⟨hfix',ha⟩
      have hh := (hfix π).mp hfix'
      refine ⟨hh,(avoid π hh).mpr (fun a haR => ?_)⟩
      obtain ⟨i,hpos,hl,hu',hv'⟩ := index a haR
      intro hEq
      have h := transport_apply u v π a.1
      rw [hu',hEq,hv'] at h
      exact ha i hpos hl h
  refine ⟨by change R.card < n; omega,?_⟩
  unfold cofactor
  apply Finset.card_bij (fun π _ => T π)
  · intro π hπ
    exact (hcanon π).mp (by simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hπ)
  · intro a _ b _ h
    exact T.injective h
  · intro a ha
    refine ⟨T.symm a,?_,T.apply_symm_apply a⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact (hcanon _).mpr (by simpa using ha)

private theorem derange_rest {n : ℕ} (hn : 4 ≤ n) {a b : Fin n} (hab : a≠b) :
    ∃ π : Equiv.Perm (Fin n), π a=a ∧ π b=b ∧
      ∀ i : Fin n, i≠a → i≠b → π i≠i := by
  classical
  let P (i : Fin n) : Prop := ¬(i=a ∨ i=b)
  have hp : Fintype.card {i // P i}=n-2 := by
    unfold P
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq_or_eq_of_ne hab,Fintype.card_fin]
  let e : {i // P i} ≃ Fin (n-2) := Fintype.equivFinOfCardEq hp
  letI : NeZero (n-2) := ⟨by omega⟩
  let r : Equiv.Perm (Fin (n-2)) := Equiv.addRight 1
  let v : Equiv.Perm {i // P i} := (e.trans r).trans e.symm
  let π : Equiv.Perm (Fin n) := Equiv.Perm.subtypeCongr v (Equiv.refl _)
  have hh : (1 : Fin (n-2))≠0 := by
    intro he
    have hh := congrArg Fin.val he
    simpa [Fin.val_one, Nat.mod_eq_of_lt (show 1 < n-2 by omega)] using hh
  have no (i : {x // P x}) : v i≠i := by
    intro h
    have he : e i+1=e i := by
      have he := congrArg e h
      simpa [v,r] using he
    exact hh (add_left_cancel (he.trans (add_zero (e i)).symm))
  have stay {i : Fin n} (h : ¬P i) : π i=i := by simp [π,Equiv.Perm.subtypeCongr,h]
  refine ⟨π,stay (by simp [P]),stay (by simp [P]),fun i h1 h2 => ?_⟩
  have h : P i := by simp [P,h1,h2]
  have he : π i=(v ⟨i,h⟩).val := by simp [π,Equiv.Perm.subtypeCongr,h]
  rw [he]
  exact fun h' => no ⟨i,h⟩ (Subtype.ext h')

private theorem canon_strict {n : ℕ} (hn : 4 ≤ n) (h0 : 0 < n) {k l : ℕ} (h : k < l) (hl : l < n) :
    (canon h0 l).card < (canon h0 k).card := by
  classical
  have hs : canon h0 l ⊆ canon h0 k := by
    intro π hπ
    have hp := (Finset.mem_filter.mp hπ).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp.1,fun i hi hi' => hp.2 i hi (hi'.trans h.le)⟩
  let a : Fin n := ⟨k+1,by omega⟩
  have ha : zero h0≠a := fun hh => by
    have h' : 0=k+1 := congrArg Fin.val hh
    omega
  obtain ⟨π,h0',hA,hrest⟩ := derange_rest hn ha
  have hp : π∈canon h0 k := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0',fun i hi h' => ?_⟩
    exact hrest i (fun he => by have h : i.val=0 := congrArg Fin.val he; omega)
      (fun he => by have h : i.val=k+1 := congrArg Fin.val he; omega)
  have hp' : π∉canon h0 l := by
    intro h
    exact (Finset.mem_filter.mp h).2.2 a (by change 0 < k+1; omega) (by change k+1 ≤ l; omega) hA
  exact Finset.card_lt_card (lt_of_le_of_ne hs (fun he => hp' (he.symm ▸ hp)))

private theorem cofactor_eq {n : ℕ} (hn : 4 ≤ n) (D E : Board n) (hD : rook D) (hE : rook E) (z : Cell n) :
    cofactor D z=cofactor E z ↔ (rem D z).card=(rem E z).card := by
  have hp : 0 < n := by omega
  obtain ⟨hd,h1⟩ := normal hp D hD z
  obtain ⟨he,h2⟩ := normal hp E hE z
  rw [h1,h2]
  constructor
  · intro h
    rcases lt_trichotomy (rem D z).card (rem E z).card with hl|hl|hl
    · exact False.elim ((canon_strict hn hp hl he).ne h.symm)
    · exact hl
    · exact False.elim ((canon_strict hn hp hl hd).ne h)
  · intro h
    rw [h]

private abbrev Mat (n : ℕ) := Fin n → Fin n → ℤ

private def mat {n : ℕ} (D : Board n) : Mat n := fun i j => if (i,j)∈D then 1 else 0
private def rs {n : ℕ} (A : Mat n) (i : Fin n) := ∑ j, A i j
private def cs {n : ℕ} (A : Mat n) (j : Fin n) := ∑ i, A i j
private def ts {n : ℕ} (A : Mat n) := ∑ i, rs A i
private def score {n : ℕ} (A : Mat n) (i j : Fin n) := ts A - rs A i - cs A j + A i j
private def swapM {n : ℕ} (A : Mat n) : Mat n := fun i j => A j i

private def fitsM {n : ℕ} (A : Mat n) : Prop :=
  (∀ i j, A i j=0 ∨ A i j=1) ∧ (∀ i, rs A i≤1) ∧ (∀ j, cs A j≤1)

private theorem mat_eq {n : ℕ} {D E : Board n} (h : mat D=mat E) : D=E := by
  ext ⟨i,j⟩
  have hh := congrFun (congrFun h i) j
  by_cases hD : (i,j)∈D <;> by_cases hE : (i,j)∈E <;> simp_all [mat]

private theorem row_card {n : ℕ} (D : Board n) (i : Fin n) :
    rs (mat D) i = ((Finset.univ.filter fun j : Fin n => (i,j)∈D).card : ℤ) := by
  unfold rs mat
  rw [← Finset.sum_filter]
  simp [Finset.sum_const,nsmul_eq_mul]

private theorem col_card {n : ℕ} (D : Board n) (j : Fin n) :
    cs (mat D) j = ((Finset.univ.filter fun i : Fin n => (i,j)∈D).card : ℤ) := by
  unfold cs mat
  rw [← Finset.sum_filter]
  simp [Finset.sum_const,nsmul_eq_mul]

private theorem mat_fits {n : ℕ} (D : Board n) (hD : rook D) : fitsM (mat D) := by
  refine ⟨fun i j => by unfold mat; split <;> simp,?_,?_⟩
  · intro i
    rw [row_card]
    have hh : (Finset.univ.filter (fun j : Fin n => (i,j)∈D)).card≤1 :=
      Finset.card_le_one_iff.mpr (fun {j k} hj hk => congrArg Prod.snd
        (hD (i,j) (Finset.mem_filter.mp hj).2 (i,k) (Finset.mem_filter.mp hk).2 (Or.inl rfl)))
    exact_mod_cast hh
  · intro j
    rw [col_card]
    have hh : (Finset.univ.filter (fun i : Fin n => (i,j)∈D)).card≤1 :=
      Finset.card_le_one_iff.mpr (fun {i k} hi hk => congrArg Prod.fst
        (hD (i,j) (Finset.mem_filter.mp hi).2 (k,j) (Finset.mem_filter.mp hk).2 (Or.inr rfl)))
    exact_mod_cast hh

private theorem restricted_sum {n : ℕ} (D : Board n) (P : Cell n → Prop) [DecidablePred P] :
    (∑ i : Fin n, ∑ j : Fin n, if P (i,j) then mat D i j else 0) = ((D.filter P).card : ℤ) := by
  let V : Finset (Cell n) := Finset.univ
  have hV : (Finset.univ : Finset (Fin n)) ×ˢ Finset.univ=V := by ext p; simp [V]
  have hs : V.filter (fun z => P z ∧ z∈D)=D.filter P := by ext z; simp [V,and_comm]
  calc
    _ = ∑ z ∈ V, if P z then mat D z.1 z.2 else 0 := by rw [← hV,Finset.sum_product]
    _ = ∑ z ∈ V, if P z ∧ z∈D then (1:ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hp : P z <;> by_cases hd : z∈D <;> simp [mat,hp,hd]
    _ = _ := by rw [← Finset.sum_filter,hs]; simp [Finset.sum_const,nsmul_eq_mul]

private theorem score_rem {n : ℕ} (D : Board n) (i j : Fin n) :
    score (mat D) i j = ((rem D (i,j)).card : ℤ) := by
  unfold rem
  rw [← restricted_sum D (fun z => z.1≠i ∧ z.2≠j)]
  have hp (a b : Fin n) : (if a≠i ∧ b≠j then mat D a b else 0) =
      mat D a b-(if a=i then mat D a b else 0)-(if b=j then mat D a b else 0)+
        (if a=i ∧ b=j then mat D a b else 0) := by
    by_cases ha : a=i <;> by_cases hb : b=j <;> simp [ha,hb]
  simp only [hp,score,ts,rs,cs,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp [ite_and]

private theorem score_sub {n : ℕ} (A B : Mat n) (i j : Fin n) :
    score A i j-score B i j=score (fun i j => A i j-B i j) i j := by
  simp only [score,ts,rs,cs,Finset.sum_sub_distrib]
  ring

private theorem swap_score {n : ℕ} (A : Mat n) (i j : Fin n) : score (swapM A) j i=score A i j := by
  unfold score ts rs cs swapM
  rw [Finset.sum_comm]
  ring

private theorem swap_fits {n : ℕ} {A : Mat n} (h : fitsM A) : fitsM (swapM A) :=
  ⟨fun i j => h.1 j i,h.2.2,h.2.1⟩

private theorem single_row {n : ℕ} {A : Mat n} (hA : fitsM A)
    (i j k : Fin n) (hj : j≠k) (h1 : A i j=1) (h2 : A i k=1) : False := by
  have hh : (∑ v ∈ ({j,k} : Finset (Fin n)), A i v) ≤ rs A i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ =>
      (hA.1 i a).elim (fun h => by simp [h]) (fun h => by simp [h]))
  rw [Finset.sum_insert (show j∉({k} : Finset (Fin n)) by simpa using hj),
    Finset.sum_singleton,h1,h2] at hh
  exact (by decide : ¬(2:ℤ)≤1) (hh.trans (hA.2.1 i))

private theorem rpt_row {n : ℕ} {A B : Mat n} (hA : fitsM A) (hB : fitsM B) (i j k : Fin n)
    (hj : j≠k) (he : A i j-B i j=A i k-B i k) : A i j-B i j=0 := by
  by_contra hn
  by_cases hp : 0 < A i j-B i j
  · have e1 : A i j=1 := by rcases hA.1 i j with h|h <;> rcases hB.1 i j with h'|h' <;> omega
    have e2 : A i k=1 := by rcases hA.1 i k with h|h <;> rcases hB.1 i k with h'|h' <;> omega
    exact single_row hA i j k hj e1 e2
  · have e1 : B i j=1 := by rcases hA.1 i j with h|h <;> rcases hB.1 i j with h'|h' <;> omega
    have e2 : B i k=1 := by rcases hA.1 i k with h|h <;> rcases hB.1 i k with h'|h' <;> omega
    exact single_row hB i j k hj e1 e2

private theorem rpt_col {n : ℕ} {A B : Mat n} (hA : fitsM A) (hB : fitsM B) (j i k : Fin n)
    (hi : i≠k) (he : A i j-B i j=A k j-B k j) : A i j-B i j=0 :=
  rpt_row (swap_fits hA) (swap_fits hB) j i k hi he

private theorem row_score {n : ℕ} (hn : 4 ≤ n) (M : Mat n) (i b : Fin n)
    (h : ∀ j, j≠b → score M i j=0) :
    ((n:ℤ)-2)*rs M i + M i b =
      ((n:ℤ)-1)*ts M - ∑ j ∈ Finset.univ.erase b, cs M j := by
  have hsum : (∑ j ∈ Finset.univ.erase b, score M i j)=0 :=
    Finset.sum_eq_zero (fun j hj => h j (Finset.mem_erase.mp hj).1)
  have ha := Finset.sum_erase_add (s:=Finset.univ) (fun j => M i j) (Finset.mem_univ b)
  change (∑ j ∈ Finset.univ.erase b, M i j)+M i b=rs M i at ha
  simp only [score,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ b),Finset.card_univ,Fintype.card_fin] at hsum
  have hc : ((n-1:ℕ):ℤ)=(n:ℤ)-1 := by omega
  rw [hc] at hsum
  linarith

private theorem equal_row_sum {n : ℕ} (hn : 4 ≤ n) {A B : Mat n} (hA : fitsM A) (hB : fitsM B)
    (i k b : Fin n)
    (h1 : ∀ j, j≠b → score (fun x y => A x y-B x y) i j=0)
    (h2 : ∀ j, j≠b → score (fun x y => A x y-B x y) k j=0) :
    rs (fun x y => A x y-B x y) i=rs (fun x y => A x y-B x y) k := by
  let M : Mat n := fun x y => A x y-B x y
  have hrow (X : Mat n) (hX : fitsM X) (i : Fin n) : 0≤rs X i :=
    Finset.sum_nonneg (fun j _ => (hX.1 i j).elim (fun h => by simp [h]) (fun h => by simp [h]))
  have hr (i : Fin n) : rs M i=rs A i-rs B i := by simp [rs,M,Finset.sum_sub_distrib]
  have bits (i : Fin n) : -1≤M i b ∧ M i b≤1 := by
    change -1≤A i b-B i b ∧ A i b-B i b≤1
    rcases hA.1 i b with h|h <;> rcases hB.1 i b with h'|h' <;> omega
  have nonneg (i : Fin n) (h : rs M i=1) : 0≤M i b := by
    have hB0 : rs B i=0 := by rw [hr] at h; have := hrow B hB i; have := hA.2.1 i; omega
    have hall : B i b≤rs B i := Finset.single_le_sum
      (fun j _ => (hB.1 i j).elim (fun h => by simp [h]) (fun h => by simp [h])) (Finset.mem_univ _)
    change 0≤A i b-B i b
    rcases hA.1 i b with h|h <;> omega
  have nonpos (i : Fin n) (h : rs M i = -1) : M i b≤0 := by
    have hA0 : rs A i=0 := by rw [hr] at h; have := hrow A hA i; have := hB.2.1 i; omega
    have hall : A i b≤rs A i := Finset.single_le_sum
      (fun j _ => (hA.1 i j).elim (fun h => by simp [h]) (fun h => by simp [h])) (Finset.mem_univ _)
    change A i b-B i b≤0
    rcases hB.1 i b with h|h <;> omega
  have hel (i k : Fin n)
      (h1 : ∀ j, j≠b → score M i j=0) (h2 : ∀ j, j≠b → score M k j=0) :
      rs M i≤rs M k := by
    by_contra! ht
    have h := row_score hn M i b h1
    have h' := row_score hn M k b h2
    have hp : ((n:ℤ)-2)*(rs M i-rs M k)=M k b-M i b := by linarith
    have hLarge : 2≤((n:ℤ)-2)*(rs M i-rs M k) := by
      have h : (1:ℤ)≤rs M i-rs M k := by omega
      exact (show (2:ℤ)≤(n:ℤ)-2 by omega).trans
        (by simpa using mul_le_mul_of_nonneg_left h (show (0:ℤ)≤(n:ℤ)-2 by omega))
    have e1 : M i b = -1 := by have := bits i; have := bits k; omega
    have e2 : M k b = 1 := by have := bits i; have := bits k; omega
    have hiB : rs M i≤1 := by rw [hr]; have := hA.2.1 i; have := hrow B hB i; omega
    have hkB : -1≤rs M k := by rw [hr]; have := hB.2.1 k; have := hrow A hA k; omega
    by_cases hc : rs M i=1
    · have := nonneg i hc
      omega
    · have hc' : rs M k = -1 := by omega
      have := nonpos k hc'
      omega
  exact le_antisymm (hel i k h1 h2) (hel k i h2 h1)

private theorem two_outside {n : ℕ} (hn : 4 ≤ n) {a b : Fin n} (h : a≠b) :
    ∃ i j : Fin n, i≠j ∧ i≠a ∧ i≠b ∧ j≠a ∧ j≠b := by
  let U : Finset (Fin n) := (Finset.univ.erase a).erase b
  have hcard : U.card=n-2 := by
    simp [U,Finset.card_erase_of_mem (show b∈(Finset.univ.erase a : Finset (Fin n)) by simp [h.symm]),
      Finset.card_erase_of_mem (Finset.mem_univ a)] <;> omega
  have hpos : 1 < U.card := by omega
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hpos
  exact ⟨i,j,hij,(Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1,(Finset.mem_erase.mp hi).1,
    (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1,(Finset.mem_erase.mp hj).1⟩

private theorem alone {n : ℕ} (f : Fin n → ℤ) (a : Fin n) (h : ∀ i, i≠a → f i=0) :
    (∑ i, f i)=f a := Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun i _ hi => h i hi)

private theorem two_vals {n : ℕ} (f : Fin n → ℤ) {a b : Fin n} (hab : a≠b) (h : ∀ i, i≠a → i≠b → f i=0) :
    (∑ i, f i)=f a+f b := by
  have hs := Finset.sum_erase_add (s:=Finset.univ) f (Finset.mem_univ a)
  rw [Finset.sum_eq_single_of_mem b (by simp [hab.symm]) (fun i hi hne =>
    h i (Finset.mem_erase.mp hi).1 hne)] at hs
  rw [← hs,add_comm]

private theorem block_decode {n : ℕ} (hn : 4 ≤ n) {A B : Mat n} (hA : fitsM A) (hB : fitsM B)
    {a b r c : Fin n} (hra : r≠a) (hcb : c≠b)
    (h : ∀ i j, i≠a → j≠b → (i≠r ∨ j≠c) → score (fun i j => A i j-B i j) i j=0) :
    score (fun i j => A i j-B i j) a b=score (fun i j => A i j-B i j) r c ∧
    (score (fun i j => A i j-B i j) r c=0 → A=B) := by
  let M : Mat n := fun i j => A i j-B i j
  obtain ⟨i,k,hik,hia,hir,hka,hkr⟩ := two_outside hn (Ne.symm hra)
  obtain ⟨j,l,hjl,hjb,hjc,hlb,hlc⟩ := two_outside hn (Ne.symm hcb)
  let R := rs M i
  let C := cs M j
  have regR (x : Fin n) (hx : x≠a) (hxr : x≠r) : rs M x=R :=
    equal_row_sum hn hA hB x i b (fun v hv => h x v hx hv (Or.inl hxr))
      (fun v hv => h i v hia hv (Or.inl hir))
  have regC (y : Fin n) (hy : y≠b) (hyc : y≠c) : cs M y=C := by
    have hh := equal_row_sum hn (swap_fits hA) (swap_fits hB) y j a
      (fun x hx => (swap_score M x y).trans (h x y hx hy (Or.inr hyc)))
      (fun x hx => (swap_score M x j).trans (h x j hx hjb (Or.inr hjc)))
    exact hh
  have ar {x y : Fin n} (hx : x≠a) (hy : y≠b) (hxy : x≠r ∨ y≠c) :
      M x y=rs M x+cs M y-ts M := by
    have hh := h x y hx hy hxy
    change score M x y=0 at hh
    unfold score at hh
    linarith
  have hTot : ts M=R+C := by
    have ha := ar hia hjb (Or.inl hir)
    have hb := ar hia hlb (Or.inl hir)
    rw [regR i hia hir,regC j hjb hjc] at ha
    rw [regR i hia hir,regC l hlb hlc] at hb
    have hz : M i j=0 := rpt_row hA hB i j l hjl (ha.trans hb.symm)
    omega
  have fullR (x : Fin n) (hx : x≠a) : rs M x=R := by
    by_cases he : x=r
    · subst x
      have hh := ar hra hjb (Or.inr hjc)
      have hl := ar hra hlb (Or.inr hlc)
      rw [regC j hjb hjc] at hh
      rw [regC l hlb hlc] at hl
      have hz : M r j=0 := rpt_row hA hB r j l hjl (hh.trans hl.symm)
      omega
    · exact regR x hx he
  have fullC (y : Fin n) (hy : y≠b) : cs M y=C := by
    by_cases he : y=c
    · subst y
      have hh := ar hia hcb (Or.inl hir)
      have hk := ar hka hcb (Or.inl hkr)
      rw [regR i hia hir] at hh
      rw [regR k hka hkr] at hk
      have hz : M i c=0 := rpt_col hA hB c i k hik (hh.trans hk.symm)
      omega
    · exact regC y hy he
  have zInner (x y : Fin n) (hx : x≠a) (hy : y≠b) (he : x≠r ∨ y≠c) :
      M x y=0 := by rw [ar hx hy he,fullR x hx,fullC y hy,hTot]; omega
  have tailR (x : Fin n) (hx : x≠a) (hx' : x≠r) : M x b=R :=
    (alone (M x) b (fun y hy => zInner x y hx hy (Or.inl hx'))).symm.trans (fullR x hx)
  have tailC (y : Fin n) (hy : y≠b) (hy' : y≠c) : M a y=C :=
    (alone (fun x => M x y) a (fun x hx => zInner x y hx hy (Or.inr hy'))).symm.trans (fullC y hy)
  have rzero : R=0 := by
    have h1 := tailR i hia hir
    have h2 := tailR k hka hkr
    exact h1.symm.trans (rpt_col hA hB b i k hik (h1.trans h2.symm))
  have czero : C=0 := by
    have h1 := tailC j hjb hjc
    have h2 := tailC l hlb hlc
    exact h1.symm.trans (rpt_row hA hB a j l hjl (h1.trans h2.symm))
  have tzero : ts M=0 := by omega
  have hcol : (∑ y, cs M y)=ts M := by unfold cs ts rs; rw [Finset.sum_comm]
  have fr (x : Fin n) : rs M x=0 := by
    by_cases hx : x=a
    · subst x
      have he := alone (rs M) a (fun y hy => (fullR y hy).trans rzero)
      exact he.symm.trans tzero
    · exact (fullR x hx).trans rzero
  have fc (y : Fin n) : cs M y=0 := by
    by_cases hy : y=b
    · subst y
      have he := alone (cs M) b (fun z hz => (fullC z hz).trans czero)
      exact he.symm.trans (hcol.trans tzero)
    · exact (fullC y hy).trans czero
  have sr (x y : Fin n) (hx : x≠a) (hx' : x≠r) : M x y=0 := by
    by_cases hy : y=b
    · subst y; exact (tailR x hx hx').trans rzero
    · exact zInner x y hx hy (Or.inl hx')
  have sc (x y : Fin n) (hy : y≠b) (hy' : y≠c) : M x y=0 := by
    by_cases hx : x=a
    · subst x; exact (tailC y hy hy').trans czero
    · exact zInner x y hx hy (Or.inr hy')
  have hf1 : M a b+M a c=0 :=
    (two_vals (M a) (Ne.symm hcb) (fun y hy hy' => sc a y hy hy')).symm.trans (fr a)
  have hf2 : M a c+M r c=0 :=
    (two_vals (fun x => M x c) (Ne.symm hra) (fun x hx hx' => sr x c hx hx')).symm.trans (fc c)
  have hf3 : M r b+M r c=0 :=
    (two_vals (M r) (Ne.symm hcb) (fun y hy hy' => sc r y hy hy')).symm.trans (fr r)
  have simplify (x y : Fin n) : score M x y=M x y := by simp [score,tzero,fr,fc]
  change score M a b=score M r c ∧ _
  refine ⟨by rw [simplify a b,simplify r c]; omega,?_⟩
  intro hz
  have hz' : M r c=0 := (simplify r c).symm.trans hz
  funext x y
  apply sub_eq_zero.mp
  change M x y=0
  by_cases hx : x=a
  · subst x
    by_cases hy : y=b
    · subst y; omega
    · by_cases hy' : y=c
      · subst y; omega
      · exact sc _ _ hy hy'
  · by_cases hx' : x=r
    · subst x
      by_cases hy : y=b
      · subst y; omega
      · by_cases hy' : y=c
        · subst y; exact hz'
        · exact sc _ _ hy hy'
    · exact sr _ _ hx hx'

private noncomputable def apart {n : ℕ} (Q D E : Board n) : Board n := by
  classical
  exact Q.filter (fun z => cofactor D z≠cofactor E z)

private theorem apart_mem {n : ℕ} {Q D E : Board n} {z : Cell n} :
    z∈apart Q D E ↔ z∈Q ∧ cofactor D z≠cofactor E z := by simp [apart]

private theorem apart_mono {n : ℕ} {Q Q' : Board n} (h : Q⊆Q') (D E : Board n) :
    apart Q D E ⊆ apart Q' D E := by
  intro z hz
  obtain ⟨hq,hne⟩ := apart_mem.mp hz
  exact apart_mem.mpr ⟨h hq,hne⟩

private noncomputable def errs {n : ℕ} (Q L D : Board n) (y : Cell n → ℕ) : Board n :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  (Q \ L).filter (fun z => cofactor D z≠y z)

private theorem errs_mem {n : ℕ} {Q L D : Board n} {y : Cell n → ℕ} {z : Cell n} :
    z∈errs Q L D y ↔ (z∈Q ∧ z∉L) ∧ cofactor D z≠y z := by simp only [errs,Finset.mem_filter,Finset.mem_sdiff]

private def works {n : ℕ} (Q : Board n) (e r : ℕ) :=
  ∀ D E : Board n, rook D → rook E → ∀ L : Board n, L⊆Q → L.card≤r →
    ∀ y : Cell n → ℕ, (errs Q L D y).card≤e → (errs Q L E y).card≤e → D=E

private theorem dist_iff {n : ℕ} (Q : Board n) (e r : ℕ) :
    works Q e r ↔ ∀ D E : Board n, rook D → rook E → D≠E → 2*e+r < (apart Q D E).card := by
  classical
  constructor
  · intro h D E hD hE hne
    by_contra! hd
    let W := apart Q D E
    obtain ⟨L,hLW,hL⟩ := Finset.exists_subset_card_eq (s:=W) (min_le_right r W.card)
    have hL' : L.card≤r := hL.trans_le (min_le_left _ _)
    have hLQ : L⊆Q := hLW.trans (Finset.filter_subset _ _)
    let R := W \ L
    have hR : R.card≤2*e := by
      have hh : R.card=W.card-L.card := Finset.card_sdiff_of_subset hLW
      rw [hL] at hh
      rcases le_total r W.card with h'|h'
      · rw [min_eq_left h'] at hh
        change W.card≤2*e+r at hd
        omega
      · rw [min_eq_right h'] at hh
        omega
    obtain ⟨A,hAR,hA⟩ := Finset.exists_subset_card_eq (s:=R) (min_le_right e R.card)
    let y (z : Cell n) := if z∈A then cofactor E z else cofactor D z
    have hDerr : errs Q L D y ⊆ A := by
      intro z hz
      by_contra hz'
      exact (errs_mem.mp hz).2 (by simp [y,hz'])
    have hEerr : errs Q L E y ⊆ R \ A := by
      intro z hz
      have hn : z∉A := fun ha => (errs_mem.mp hz).2 (by simp [y,ha])
      obtain ⟨⟨hq,hnL⟩,he⟩ := errs_mem.mp hz
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨apart_mem.mpr ⟨hq,by simpa [y,hn,ne_comm] using he⟩,hnL⟩,hn⟩
    have h1 : (errs Q L D y).card≤e := (Finset.card_le_card hDerr).trans (hA.trans_le (min_le_left _ _))
    have hAp : (R \ A).card≤e := by
      rw [Finset.card_sdiff_of_subset hAR,hA]
      rcases le_total e R.card with hh|hh
      · rw [min_eq_left hh]; omega
      · rw [min_eq_right hh]; simp
    exact hne (h D E hD hE L hLQ hL' y h1 ((Finset.card_le_card hEerr).trans hAp))
  · intro h D E hD hE L _ hL y h1 h2
    by_contra hne
    have hs : apart Q D E ⊆ L∪(errs Q L D y ∪ errs Q L E y) := by
      intro z hz
      obtain ⟨hq,hd⟩ := apart_mem.mp hz
      by_cases hL : z∈L
      · exact Finset.mem_union_left _ hL
      · apply Finset.mem_union_right
        by_cases hD : cofactor D z=y z
        · exact Finset.mem_union_right _ (errs_mem.mpr ⟨⟨hq,hL⟩,fun hE => hd (hD.trans hE.symm)⟩)
        · exact Finset.mem_union_left _ (errs_mem.mpr ⟨⟨hq,hL⟩,hD⟩)
    have hsum := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    have hsum' := Finset.card_union_le (errs Q L D y) (errs Q L E y)
    have hb := h D E hD hE hne
    omega

private def subblock {n : ℕ} (a b : Fin n) : Board n :=
  Finset.univ.filter (fun z => z.1≠a ∧ z.2≠b)

private def plus {n : ℕ} (a b : Fin n) : Board n := insert (a,b) (subblock a b)

private noncomputable def cross {n : ℕ} (a b : Fin n) : Board n :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  Finset.univ.filter (fun z => (z.1=a ∧ z.2≠b) ∨ (z.1≠a ∧ z.2=b))

private theorem mem_cross {n : ℕ} {a b : Fin n} {z : Cell n} :
    z∈cross a b ↔ (z.1=a ∧ z.2≠b) ∨ (z.1≠a ∧ z.2=b) := by simp [cross]

private theorem plus_compl {n : ℕ} (a b : Fin n) : Finset.univ \ cross a b=plus a b := by
  ext ⟨i,j⟩
  by_cases h1 : i=a <;> by_cases h2 : j=b <;> simp [plus,subblock,Finset.mem_insert,mem_cross,h1,h2]

private theorem block_card {n : ℕ} (a b : Fin n) : (subblock a b).card=(n-1)^2 := by
  have he : subblock a b = (Finset.univ.erase a) ×ˢ (Finset.univ.erase b) := by
    ext z; simp [subblock]
  rw [he,Finset.card_product,Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_erase_of_mem (Finset.mem_univ b),Finset.card_univ,Fintype.card_fin,pow_two]

private theorem plus_card {n : ℕ} (a b : Fin n) : (plus a b).card=(n-1)^2+1 := by
  unfold plus
  rw [Finset.card_insert_of_notMem (by simp [subblock]),block_card]

private theorem diff_score {n : ℕ} (hn : 4 ≤ n) {D E : Board n} (hD : rook D) (hE : rook E) (i j : Fin n) :
    cofactor D (i,j)=cofactor E (i,j) ↔ score (fun i j => mat D i j-mat E i j) i j=0 := by
  rw [cofactor_eq hn D E hD hE,← score_sub,sub_eq_zero,score_rem,score_rem]
  exact_mod_cast (Iff.rfl : (rem D (i,j)).card=(rem E (i,j)).card ↔ (rem D (i,j)).card=(rem E (i,j)).card)

private theorem recover_block {n : ℕ} (hn : 4 ≤ n) {D E : Board n} (hD : rook D) (hE : rook E)
    {a b r c : Fin n} (hra : r≠a) (hcb : c≠b)
    (h : ∀ i j, i≠a → j≠b → (i≠r ∨ j≠c) → cofactor D (i,j)=cofactor E (i,j)) :
    (cofactor D (a,b)=cofactor E (a,b) → D=E) ∧
    (cofactor D (r,c)=cofactor E (r,c) → D=E) := by
  have he := block_decode hn (mat_fits D hD) (mat_fits E hE) hra hcb
    (fun i j hi hj he => (diff_score hn hD hE i j).mp (h i j hi hj he))
  exact ⟨fun h => mat_eq (he.2 (he.1.symm.trans ((diff_score hn hD hE a b).mp h))),
    fun h => mat_eq (he.2 ((diff_score hn hD hE r c).mp h))⟩

private theorem block_dist {n : ℕ} (hn : 4 ≤ n) {D E : Board n} (hD : rook D) (hE : rook E) (hne : D≠E)
    (a b : Fin n) : 1≤(apart (subblock a b) D E).card := by
  by_contra! hh
  have hEmpty : apart (subblock a b) D E=∅ := Finset.card_eq_zero.mp (by omega)
  have hEq (i j : Fin n) (hi : i≠a) (hj : j≠b) : cofactor D (i,j)=cofactor E (i,j) := by
    by_contra hn
    have hh : (i,j)∈apart (subblock a b) D E := apart_mem.mpr ⟨by simp [subblock,hi,hj],hn⟩
    simp [hEmpty] at hh
  have hN : 1 < (Finset.univ : Finset (Fin n)).card := by simp; omega
  obtain ⟨i,_,k,_,hik⟩ := Finset.one_lt_card.mp hN
  have ex (x : Fin n) : ∃ y : Fin n, y≠x := by
    by_cases h : i=x
    · exact ⟨k,fun he => hik (h.trans he.symm)⟩
    · exact ⟨i,h⟩
  obtain ⟨r,hr⟩ := ex a
  obtain ⟨c,hc⟩ := ex b
  exact hne ((recover_block hn hD hE hr hc (fun i j hi hj _ => hEq i j hi hj)).2 (hEq r c hr hc))

private theorem plus_dist {n : ℕ} (hn : 4 ≤ n) {D E : Board n} (hD : rook D) (hE : rook E) (hne : D≠E)
    (a b : Fin n) : 2≤(apart (plus a b) D E).card := by
  by_contra! hh
  have hNon : (apart (subblock a b) D E).Nonempty := Finset.card_pos.mp (block_dist hn hD hE hne a b)
  obtain ⟨⟨r,c⟩,hrc⟩ := hNon
  have hrc' : (r,c)∈apart (plus a b) D E := (apart_mono (Finset.subset_insert (a,b) (subblock a b)) D E) hrc
  have hsub : r≠a ∧ c≠b := by simpa [subblock] using (apart_mem.mp hrc).1
  have uniq {z : Cell n} (hz : z∈apart (plus a b) D E) : z=(r,c) :=
    Finset.card_le_one_iff.mp (by omega : (apart (plus a b) D E).card≤1) hz hrc'
  have hc : cofactor D (a,b)=cofactor E (a,b) := by
    by_contra hb
    have hz := uniq (apart_mem.mpr ⟨Finset.mem_insert_self _ _,hb⟩)
    exact hsub.1 (congrArg Prod.fst hz).symm
  have hEq (i j : Fin n) (hi : i≠a) (hj : j≠b) (hij : i≠r ∨ j≠c) :
      cofactor D (i,j)=cofactor E (i,j) := by
    by_contra hne
    have hmem : (i,j)∈plus a b := Finset.mem_insert_of_mem (by simp [subblock,hi,hj])
    have he := uniq (apart_mem.mpr ⟨hmem,hne⟩)
    exact hij.elim (fun h => h (congrArg Prod.fst he)) (fun h => h (congrArg Prod.snd he))
  exact hne ((recover_block hn hD hE hsub.1 hsub.2 hEq).1 hc)

private theorem cross_two {n : ℕ} (hn : 4 ≤ n) {z w : Cell n} (hne : z≠w) :
    ∃ a b : Fin n, z∈cross a b ∧ w∈cross a b := by
  by_cases hr : z.1=w.1
  · have hc : z.2≠w.2 := fun he => hne (Prod.ext hr he)
    obtain ⟨b,_,_,hb1,hb2,_,_⟩ := two_outside hn hc
    exact ⟨z.1,b,mem_cross.mpr (Or.inl ⟨rfl,Ne.symm hb1⟩),
      mem_cross.mpr (Or.inl ⟨hr.symm,Ne.symm hb2⟩)⟩
  · by_cases hc : z.2=w.2
    · obtain ⟨a,_,_,ha1,ha2,_,_⟩ := two_outside hn hr
      exact ⟨a,z.2,mem_cross.mpr (Or.inr ⟨Ne.symm ha1,rfl⟩),
        mem_cross.mpr (Or.inr ⟨Ne.symm ha2,hc.symm⟩)⟩
    · exact ⟨z.1,w.2,mem_cross.mpr (Or.inl ⟨rfl,hc⟩),mem_cross.mpr (Or.inr ⟨Ne.symm hr,rfl⟩)⟩

private theorem full_dist {n : ℕ} (hn : 4 ≤ n) {D E : Board n} (hD : rook D) (hE : rook E) (hne : D≠E) :
    4≤(apart Finset.univ D E).card := by
  let W := apart Finset.univ D E
  let a0 : Fin n := ⟨0,by omega⟩
  have hpos : 1 < W.card :=
    (plus_dist hn hD hE hne a0 a0).trans (Finset.card_le_card (apart_mono (Finset.subset_univ _) _ _))
  obtain ⟨z,hz,w,hw,hzw⟩ := Finset.one_lt_card.mp hpos
  obtain ⟨a,b,ha,hb⟩ := cross_two hn hzw
  let S := apart (plus a b) D E
  let L : Board n := {z,w}
  have hS : S⊆W := apart_mono (Finset.subset_univ _) _ _
  have hL : L⊆W := Finset.insert_subset hz (Finset.singleton_subset_iff.mpr hw)
  have hd : Disjoint S L := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    have hp := (apart_mem.mp hv).1
    rw [← plus_compl] at hp
    have hp' := (Finset.mem_sdiff.mp hp).2
    have hq : v=z ∨ v=w := by simpa [L] using hv'
    rcases hq with rfl|rfl
    · exact hp' ha
    · exact hp' hb
  have hcard : L.card=2 := by
    exact Finset.card_insert_of_notMem (show z∉({w} : Board n) by simpa using hzw)
  have hsum := Finset.card_le_card (Finset.union_subset hS hL)
  rw [Finset.card_union_of_disjoint hd,hcard] at hsum
  have h2 : 2≤S.card := plus_dist hn hD hE hne a b
  change 4≤W.card
  omega

private theorem erased_dist {n : ℕ} (hn : 4 ≤ n) {D E : Board n} (hD : rook D) (hE : rook E) (hne : D≠E)
    (z : Cell n) : 3≤(apart (Finset.univ.erase z) D E).card := by
  have hs : apart Finset.univ D E ⊆ insert z (apart (Finset.univ.erase z) D E) := by
    intro a ha
    by_cases he : a=z
    · subst a; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (apart_mem.mpr ⟨Finset.mem_erase.mpr ⟨he,Finset.mem_univ _⟩,(apart_mem.mp ha).2⟩)
  have h := (full_dist hn hD hE hne).trans ((Finset.card_le_card hs).trans (Finset.card_insert_le _ _))
  omega

private def twoRooks {n : ℕ} (a b c d : Fin n) : Board n := {(a,b),(c,d)}

private theorem two_rook {n : ℕ} {a b c d : Fin n} (hac : a≠c) (hbd : b≠d) :
    rook (twoRooks a b c d) := by
  intro x hx y hy h
  simp only [twoRooks,Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · rfl
  · exact False.elim (h.elim hac hbd)
  · exact False.elim (h.elim (Ne.symm hac) (Ne.symm hbd))
  · rfl

private theorem two_row {n : ℕ} {a c : Fin n} (b d i : Fin n) (h : a≠c) :
    rs (mat (twoRooks a b c d)) i = if i=a ∨ i=c then 1 else 0 := by
  rw [row_card]
  have he : (Finset.univ.filter (fun j => (i,j)∈twoRooks a b c d)) =
      if i=a then {b} else if i=c then {d} else ∅ := by
    ext j
    by_cases ha : i=a <;> by_cases hc : i=c <;> simp [twoRooks,ha,hc,h,Ne.symm h,Prod.mk.injEq]
  rw [he]
  split_ifs <;> simp_all

private theorem swap_two {n : ℕ} (a b c d : Fin n) :
    swapM (mat (twoRooks a b c d)) = mat (twoRooks b a d c) := by
  funext i j
  simp [swapM,mat,twoRooks,Prod.mk.injEq,and_comm]

private def rect {n : ℕ} (a c b d : Fin n) : Board n :=
  ({a,c} : Finset (Fin n)) ×ˢ {b,d}

private theorem rect_mem {n : ℕ} {a c b d : Fin n} {z : Cell n} :
    z∈rect a c b d ↔ (z.1=a ∨ z.1=c) ∧ (z.2=b ∨ z.2=d) := by simp [rect]

private theorem rectangle_trade {n : ℕ} (hn : 4 ≤ n) (Q : Board n) {a c b d : Fin n} (hc : a≠c) (hd : b≠d) :
    ∃ D E : Board n, rook D ∧ rook E ∧ D≠E ∧ apart Q D E=Q∩rect a c b d := by
  let D := twoRooks a b c d
  let E := twoRooks a d c b
  have hD : rook D := two_rook hc hd
  have hE : rook E := two_rook hc (Ne.symm hd)
  refine ⟨D,E,hD,hE,?_,?_⟩
  · intro he
    have h : (a,b)∈E := he ▸ (show (a,b)∈D by simp [D,twoRooks])
    simp [E,twoRooks,Prod.mk.injEq,hc,hd] at h
  · have hs (i : Fin n) : rs (mat D) i = rs (mat E) i := (two_row b d i hc).trans (two_row d b i hc).symm
    have hcs (j : Fin n) : cs (mat D) j = cs (mat E) j := by
      change rs (swapM (mat D)) j = rs (swapM (mat E)) j
      change rs (swapM (mat (twoRooks a b c d))) j = rs (swapM (mat (twoRooks a d c b))) j
      rw [swap_two,swap_two,two_row a c j hd,two_row a c j (Ne.symm hd)]
      by_cases h : j=b <;> by_cases h' : j=d <;> simp [h,h']
    have ht : ts (mat D)=ts (mat E) := Finset.sum_congr rfl (fun i _ => hs i)
    ext ⟨i,j⟩
    have hiff : cofactor D (i,j)=cofactor E (i,j) ↔ mat D i j=mat E i j := by
      rw [diff_score hn hD hE,← score_sub,sub_eq_zero]
      simp [score,ht,hs i,hcs j]
    simp only [apart_mem,Finset.mem_inter,rect_mem,ne_eq,hiff]
    by_cases h1 : i=a <;> by_cases h2 : i=c <;> by_cases h3 : j=b <;> by_cases h4 : j=d <;>
      simp_all [D,E,twoRooks,mat,Prod.mk.injEq]

private def fatR {n : ℕ} (U : Board n) (a : Fin n) : Prop :=
  ∃ b c, b≠c ∧ (a,b)∈U ∧ (a,c)∈U

private def fatC {n : ℕ} (U : Board n) (b : Fin n) : Prop :=
  ∃ a c, a≠c ∧ (a,b)∈U ∧ (c,b)∈U

private def stars {n : ℕ} (U : Board n) : Prop :=
  ∀ z∈U, ¬(fatR U z.1 ∧ fatC U z.2)

private theorem one_erasure_stars {n : ℕ} (hn : 4 ≤ n) {Q : Board n} (h : works Q 0 1) :
    stars (Finset.univ \ Q) := by
  classical
  let U := Finset.univ \ Q
  rintro ⟨a,b⟩ hz ⟨⟨b1,b2,hbb,hb1,hb2⟩,⟨a1,a2,haa,ha1,ha2⟩⟩
  have hex : ∃ d : Fin n, d≠b ∧ (a,d)∈U := by
    by_cases he : b1=b
    · exact ⟨b2,fun h => hbb (he.trans h.symm),hb2⟩
    · exact ⟨b1,he,hb1⟩
  have hey : ∃ c : Fin n, c≠a ∧ (c,b)∈U := by
    by_cases he : a1=a
    · exact ⟨a2,fun h => haa (he.trans h.symm),ha2⟩
    · exact ⟨a1,he,ha1⟩
  obtain ⟨c,hca,hcb⟩ := hey
  obtain ⟨d,hdb,had⟩ := hex
  obtain ⟨D,E,hD,hE,hne,he⟩ := rectangle_trade hn Q (Ne.symm hca) (Ne.symm hdb)
  have help : Q∩rect a c b d ⊆ {(c,d)} := by
    rintro ⟨i,j⟩ hij
    obtain ⟨hQ,hR⟩ := Finset.mem_inter.mp hij
    obtain ⟨hr,hc⟩ := rect_mem.mp hR
    rcases hr with rfl|rfl <;> rcases hc with rfl|rfl
    · exact False.elim ((Finset.mem_sdiff.mp hz).2 hQ)
    · exact False.elim ((Finset.mem_sdiff.mp had).2 hQ)
    · exact False.elim ((Finset.mem_sdiff.mp hcb).2 hQ)
    · exact Finset.mem_singleton_self _
  have hc : (apart Q D E).card≤1 := by rw [he]; exact (Finset.card_le_card help).trans_eq (Finset.card_singleton _)
  have hc' := (dist_iff Q 0 1).mp h D E hD hE hne
  omega

private theorem star_bounds {n : ℕ} (hn : 4 ≤ n) (U : Board n) (hU : stars U) :
    U.card≤2*n-2 ∧ (U.card=2*n-2 → ∃ a b, U=cross a b) := by
  classical
  have rInj {a b c : Fin n} (hr : ¬fatR U a) (hb : (a,b)∈U) (hc : (a,c)∈U) : b=c := by
    by_contra h
    exact hr ⟨b,c,h,hb,hc⟩
  have cInj {a b c : Fin n} (hcol : ¬fatC U b) (ha : (a,b)∈U) (hc : (c,b)∈U) : a=c := by
    by_contra h
    exact hcol ⟨a,c,h,ha,hc⟩
  by_cases hr : ∃ a, fatR U a
  · by_cases hc : ∃ b, fatC U b
    · obtain ⟨a,ha⟩ := hr
      obtain ⟨b,hb⟩ := hc
      let X := {i : Fin n // i≠a}
      let Y := {j : Fin n // j≠b}
      let encode (z : ↥U) : X ⊕ Y :=
        if h : fatR U z.val.1 then
          .inr ⟨z.val.2,fun hz => hU z.val z.property ⟨h,hz.symm ▸ hb⟩⟩
        else .inl ⟨z.val.1,fun hz => h (hz.symm ▸ ha)⟩
      have toR (z : ↥U) (h : fatR U z.val.1) :
          ∃ j : Y, encode z=.inr j ∧ j.val=z.val.2 := by
        simp [encode,h]
      have toL (z : ↥U) (h : ¬fatR U z.val.1) :
          ∃ i : X, encode z=.inl i ∧ i.val=z.val.1 := by
        simp [encode,h]
      have hi : Function.Injective encode := by
        intro z w he
        by_cases h : fatR U z.val.1 <;> by_cases h' : fatR U w.val.1
        · obtain ⟨j,hj,hz⟩ := toR z h
          obtain ⟨k,hk,hw⟩ := toR w h'
          have hcol : z.val.2=w.val.2 :=
            hz.symm.trans ((congrArg Subtype.val (Sum.inr.inj (hj.symm.trans (he.trans hk)))).trans hw)
          have hfat : ¬fatC U z.val.2 := fun hh => hU z.val z.property ⟨h,hh⟩
          have row := cInj hfat z.property (by change (w.val.1,z.val.2)∈U; rw [hcol]; exact w.property)
          exact Subtype.ext (Prod.ext row hcol)
        · obtain ⟨j,hj,_⟩ := toR z h
          obtain ⟨k,hk,_⟩ := toL w h'
          cases hj.symm.trans (he.trans hk)
        · obtain ⟨j,hj,_⟩ := toL z h
          obtain ⟨k,hk,_⟩ := toR w h'
          cases hj.symm.trans (he.trans hk)
        · obtain ⟨j,hj,hz⟩ := toL z h
          obtain ⟨k,hk,hw⟩ := toL w h'
          have hrow : z.val.1=w.val.1 :=
            hz.symm.trans ((congrArg Subtype.val (Sum.inl.inj (hj.symm.trans (he.trans hk)))).trans hw)
          have col := rInj h z.property (by change (z.val.1,w.val.2)∈U; rw [hrow]; exact w.property)
          exact Subtype.ext (Prod.ext hrow col)
      have xN : Fintype.card X=n-1 := by unfold X; rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_fin]
      have yN : Fintype.card Y=n-1 := by unfold Y; rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_fin]
      have targetN : Fintype.card (X⊕Y)=2*n-2 := by rw [Fintype.card_sum,xN,yN]; omega
      refine ⟨by simpa only [Fintype.card_coe,targetN] using Fintype.card_le_of_injective encode hi,?_⟩
      intro hh
      have surj : Function.Surjective encode :=
        ((Fintype.bijective_iff_injective_and_card encode).mpr ⟨hi,by rw [Fintype.card_coe,hh,targetN]⟩).2
      have left_hit (r : Fin n) (hr : r≠a) : ∃ z : ↥U, z.val.1=r ∧ ¬fatR U z.val.1 := by
        obtain ⟨z,hz⟩ := surj (.inl ⟨r,hr⟩)
        by_cases h : fatR U z.val.1
        · obtain ⟨j,hj,_⟩ := toR z h
          cases hz.symm.trans hj
        · obtain ⟨i,hi,h'⟩ := toL z h
          have hh := congrArg Subtype.val (Sum.inl.inj (hi.symm.trans hz))
          exact ⟨z,h'.symm.trans hh,h⟩
      have onlyR (r : Fin n) (h : fatR U r) : r=a := by
        by_contra hn
        obtain ⟨z,hz,hz'⟩ := left_hit r hn
        exact hz' (hz.symm ▸ h)
      have row (c : Fin n) (hc : c≠b) : (a,c)∈U := by
        obtain ⟨z,hz⟩ := surj (.inr ⟨c,hc⟩)
        by_cases h : fatR U z.val.1
        · obtain ⟨j,hj,hj'⟩ := toR z h
          have he := (onlyR _ h)
          have hf : j.val=c := congrArg (fun k : Y => k.val) (Sum.inr.inj (hj.symm.trans hz))
          have hcell : z.val=(a,c) := Prod.ext he (hj'.symm.trans hf)
          exact hcell ▸ z.property
        · obtain ⟨i,hi,_⟩ := toL z h
          cases hz.symm.trans hi
      have colEq (z : Cell n) (hz : z∈U) (ha' : z.1≠a) : z.2=b := by
        by_contra hb'
        have hc' : fatC U z.2 := ⟨z.1,a,ha',hz,row _ hb'⟩
        exact hU (a,z.2) (row _ hb') ⟨ha,hc'⟩
      refine ⟨a,b,?_⟩
      ext ⟨r,c⟩
      rw [mem_cross]
      constructor
      · intro hz
        by_cases he : r=a
        · subst r
          refine Or.inl ⟨rfl,fun h' => ?_⟩
          change c=b at h'
          subst c
          exact hU _ hz ⟨ha,hb⟩
        · exact Or.inr ⟨he,colEq _ hz he⟩
      · rintro (⟨rfl,hc⟩|⟨hr,rfl⟩)
        · exact row _ hc
        · obtain ⟨z,hz,_⟩ := left_hit r hr
          have h' := colEq z.val z.property (by rwa [hz])
          exact (Prod.ext hz h') ▸ z.property
    · have hi : Function.Injective (fun z : ↥U => z.val.2) := by
        intro z w h
        change z.val.2=w.val.2 at h
        exact Subtype.ext (Prod.ext (cInj (fun h' => hc ⟨z.val.2,h'⟩) z.property
          (by change (w.val.1,z.val.2)∈U; rw [h]; exact w.property)) h)
      have h : U.card≤n := by simpa using Fintype.card_le_of_injective _ hi
      omega
  · have hi : Function.Injective (fun z : ↥U => z.val.1) := by
      intro z w h
      change z.val.1=w.val.1 at h
      exact Subtype.ext (Prod.ext h (rInj (fun h' => hr ⟨z.val.1,h'⟩) z.property
        (by change (z.val.1,w.val.2)∈U; rw [h]; exact w.property)))
    have h : U.card≤n := by simpa using Fintype.card_le_of_injective _ hi
    omega

private abbrev Site (n : ℕ) := Fin n ⊕ Fin n

private def adj {n : ℕ} (U : Board n) : Site n → Site n → Prop
  | .inl a,.inr b => (a,b)∈U
  | .inr b,.inl a => (a,b)∈U
  | _,_ => False

private def graph {n : ℕ} (U : Board n) : SimpleGraph (Site n) where
  Adj := adj U
  symm := ⟨by intro x y h; cases x <;> cases y <;> exact h⟩
  loopless := ⟨by intro x; cases x <;> simp [adj]⟩

private theorem graph_edges {n : ℕ} (U : Board n) : (graph U).edgeSet.ncard=U.card := by
  classical
  change Nat.card (graph U).edgeSet=U.card
  rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card]
  symm
  apply Finset.card_bij (fun z _ => s((Sum.inl z.1 : Site n),Sum.inr z.2))
  · intro z hz
    exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet (graph U)).mpr hz)
  · intro z _ w _ he
    rcases Sym2.eq_iff.mp he with h|h
    · exact Prod.ext (Sum.inl.inj h.1) (Sum.inr.inj h.2)
    · cases h.1
  · intro e he
    revert he
    refine Sym2.inductionOn e (fun v w he => ?_)
    have hh := (SimpleGraph.mem_edgeSet (graph U)).mp (SimpleGraph.mem_edgeFinset.mp he)
    rcases v with a|b <;> rcases w with a'|b'
    · exact False.elim hh
    · refine ⟨(a,b'),?_,rfl⟩
      exact hh
    · refine ⟨(a',b),?_,Sym2.eq_swap⟩
      exact hh
    · exact False.elim hh

private theorem rotate2 {l : ℕ} [NeZero l] (hl : 3 ≤ l) (i : Fin l) : i+1+1≠i := by
  intro h
  have he : i+((1:Fin l)+1)=i+0 := by rw [← add_assoc,add_zero,h]
  have hf : (1:Fin l)+1=0 := add_left_cancel he
  have hh := congrArg Fin.val hf
  change (1%l+1%l)%l=0 at hh
  rw [Nat.mod_eq_of_lt (show 1 < l by omega)] at hh
  rw [Nat.mod_eq_of_lt (show 1+1 < l by omega)] at hh
  omega

private theorem cycle_trade {n l : ℕ} [NeZero l] (hl : 3 ≤ l) (U : Board n)
    (v : Fin l → Site n) (iv : Function.Injective v)
    (h : ∀ i, adj U (v i) (v (i+1))) :
    ∃ D E : Board n, D⊆U ∧ E⊆U ∧ rook D ∧ rook E ∧ D≠E ∧
      (∀ a, (∃ b, (a,b)∈D) ↔ ∃ b, (a,b)∈E) ∧
      ∀ b, (∃ a, (a,b)∈D) ↔ ∃ a, (a,b)∈E := by
  classical
  let D := U.filter (fun z => ∃ i, v i=.inl z.1 ∧ v (i+1)=.inr z.2)
  let E := U.filter (fun z => ∃ i, v i=.inr z.2 ∧ v (i+1)=.inl z.1)
  have md (a b : Fin n) : (a,b)∈D ↔ ∃ i, v i=.inl a ∧ v (i+1)=.inr b := by
    constructor
    · exact fun hb => (Finset.mem_filter.mp hb).2
    · rintro ⟨i,h1,h2⟩
      have hh := h i
      rw [h1,h2] at hh
      exact Finset.mem_filter.mpr ⟨hh,i,h1,h2⟩
  have me (a b : Fin n) : (a,b)∈E ↔ ∃ i, v i=.inr b ∧ v (i+1)=.inl a := by
    constructor
    · exact fun hb => (Finset.mem_filter.mp hb).2
    · rintro ⟨i,h1,h2⟩
      have hh := h i
      rw [h1,h2] at hh
      exact Finset.mem_filter.mpr ⟨hh,i,h1,h2⟩
  have hD : rook D := by
    rintro ⟨a,b⟩ h1 ⟨c,d⟩ h2 he
    obtain ⟨i,hi,hu⟩ := (md a b).mp h1
    obtain ⟨j,hj,hv⟩ := (md c d).mp h2
    have hEq : i=j := by
      rcases he with he|he
      · exact iv (hi.trans ((congrArg Sum.inl he).trans hj.symm))
      · exact add_right_cancel (iv (hu.trans ((congrArg Sum.inr he).trans hv.symm)))
    subst j
    exact Prod.ext (Sum.inl.inj (hi.symm.trans hj)) (Sum.inr.inj (hu.symm.trans hv))
  have hE : rook E := by
    rintro ⟨a,b⟩ h1 ⟨c,d⟩ h2 he
    obtain ⟨i,hi,hu⟩ := (me a b).mp h1
    obtain ⟨j,hj,hv⟩ := (me c d).mp h2
    have hEq : i=j := by
      rcases he with he|he
      · exact add_right_cancel (iv (hu.trans ((congrArg Sum.inl he).trans hv.symm)))
      · exact iv (hi.trans ((congrArg Sum.inr he).trans hj.symm))
    subst j
    exact Prod.ext (Sum.inl.inj (hu.symm.trans hv)) (Sum.inr.inj (hi.symm.trans hj))
  have aftL {i : Fin l} {a : Fin n} (ha : v i=.inl a) : ∃ b, v (i+1)=.inr b := by
    have hh := h i
    rw [ha] at hh
    cases he : v (i+1) with
    | inl b => rw [he] at hh; exact False.elim hh
    | inr b => exact ⟨b,rfl⟩
  have aftR {i : Fin l} {b : Fin n} (ha : v i=.inr b) : ∃ a, v (i+1)=.inl a := by
    have hh := h i
    rw [ha] at hh
    cases he : v (i+1) with
    | inl a => exact ⟨a,rfl⟩
    | inr a => rw [he] at hh; exact False.elim hh
  have befL {i : Fin l} {a : Fin n} (ha : v i=.inl a) : ∃ b, v (i-1)=.inr b := by
    have hh := h (i-1)
    rw [sub_add_cancel,ha] at hh
    cases he : v (i-1) with
    | inl b => rw [he] at hh; exact False.elim hh
    | inr b => exact ⟨b,rfl⟩
  have befR {i : Fin l} {b : Fin n} (ha : v i=.inr b) : ∃ a, v (i-1)=.inl a := by
    have hh := h (i-1)
    rw [sub_add_cancel,ha] at hh
    cases he : v (i-1) with
    | inl a => exact ⟨a,rfl⟩
    | inr a => rw [he] at hh; exact False.elim hh
  refine ⟨D,E,Finset.filter_subset _ _,Finset.filter_subset _ _,hD,hE,?_,?_,?_⟩
  · intro he
    let i : Fin l := 0
    cases hi : v i with
    | inl a =>
      obtain ⟨b,hb⟩ := aftL hi
      have hm : (a,b)∈E := he ▸ (md a b).mpr ⟨i,hi,hb⟩
      obtain ⟨j,hj,hk⟩ := (me a b).mp hm
      have e1 := iv (hb.trans hj.symm)
      have e2 := iv (hk.trans hi.symm)
      exact rotate2 hl i (by rw [e1]; exact e2)
    | inr b =>
      obtain ⟨a,ha⟩ := aftR hi
      have hm : (a,b)∈D := he.symm ▸ (me a b).mpr ⟨i,hi,ha⟩
      obtain ⟨j,hj,hk⟩ := (md a b).mp hm
      have e1 := iv (ha.trans hj.symm)
      have e2 := iv (hk.trans hi.symm)
      exact rotate2 hl i (by rw [e1]; exact e2)
  · intro a
    constructor
    · rintro ⟨b,hb⟩
      obtain ⟨i,hi,_⟩ := (md a b).mp hb
      obtain ⟨b',hb'⟩ := befL hi
      exact ⟨b',(me a b').mpr ⟨i-1,hb',by rwa [sub_add_cancel]⟩⟩
    · rintro ⟨b,hb⟩
      obtain ⟨i,_,hi⟩ := (me a b).mp hb
      obtain ⟨b',hb'⟩ := aftL hi
      exact ⟨b',(md a b').mpr ⟨i+1,hi,hb'⟩⟩
  · intro b
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨i,_,hi⟩ := (md a b).mp ha
      obtain ⟨a',ha'⟩ := aftR hi
      exact ⟨a',(me a' b).mpr ⟨i+1,hi,ha'⟩⟩
    · rintro ⟨a,ha⟩
      obtain ⟨i,hi,_⟩ := (me a b).mp ha
      obtain ⟨a',ha'⟩ := befR hi
      exact ⟨a',(md a' b).mpr ⟨i-1,ha',by rwa [sub_add_cancel]⟩⟩

private theorem same_one {α : Type} (A B : Finset α) (ha : A.card≤1) (hb : B.card≤1)
    (he : A.Nonempty ↔ B.Nonempty) : A.card=B.card := by
  by_cases h : A.Nonempty
  · have h1 := Finset.card_pos.mpr h
    have h2 := Finset.card_pos.mpr (he.mp h)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.not_nonempty_iff_eq_empty.mp (fun h' => h (he.mpr h'))]

private theorem cycle_impossible {n : ℕ} (hn : 4 ≤ n) {Q : Board n} (h : works Q 0 0) :
    (Finset.univ \ Q).card≤2*n-1 := by
  classical
  let U := Finset.univ \ Q
  by_contra! ho
  have hlarge : Nat.card (Site n) ≤ (graph U).edgeSet.ncard := by
    simp only [graph_edges,Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_fin]
    change 2*n-1 < U.card at ho
    omega
  letI : Nonempty (Site n) := ⟨.inl ⟨0,by omega⟩⟩
  obtain ⟨u,p,hp⟩ := (graph U).exists_isCycle_of_card_le hlarge
  have hLen := hp.three_le_length
  letI : NeZero p.length := ⟨by omega⟩
  obtain ⟨v⟩ := (SimpleGraph.cycleGraph_isContained_iff (show 2 < p.length by omega)).mpr ⟨u,p,hp,rfl⟩
  have hnext (i : Fin p.length) : adj U (v i) (v (i+1)) := by
    apply v.toHom.map_rel
    apply SimpleGraph.cycleGraph_adj'.mpr
    right
    rw [add_sub_cancel_left]
    simpa [Fin.val_one,Nat.mod_eq_of_lt (show 1 < p.length by omega)]
  obtain ⟨D,E,hDU,hEU,hD,hE,hne,hrow,hcol⟩ := cycle_trade hLen U v v.injective hnext
  have hR (i : Fin n) : rs (mat D) i=rs (mat E) i := by
    let A := Finset.univ.filter (fun j : Fin n => (i,j)∈D)
    let B := Finset.univ.filter (fun j : Fin n => (i,j)∈E)
    have hA : A.card≤1 := by have h := (mat_fits D hD).2.1 i; rw [row_card] at h; exact_mod_cast h
    have hB : B.card≤1 := by have h := (mat_fits E hE).2.1 i; rw [row_card] at h; exact_mod_cast h
    have he : A.Nonempty ↔ B.Nonempty := by simpa [A,B,Finset.Nonempty] using hrow i
    rw [row_card,row_card]
    exact_mod_cast same_one A B hA hB he
  have hC (j : Fin n) : cs (mat D) j=cs (mat E) j := by
    let A := Finset.univ.filter (fun i : Fin n => (i,j)∈D)
    let B := Finset.univ.filter (fun i : Fin n => (i,j)∈E)
    have hA : A.card≤1 := by have h := (mat_fits D hD).2.2 j; rw [col_card] at h; exact_mod_cast h
    have hB : B.card≤1 := by have h := (mat_fits E hE).2.2 j; rw [col_card] at h; exact_mod_cast h
    have he : A.Nonempty ↔ B.Nonempty := by simpa [A,B,Finset.Nonempty] using hcol j
    rw [col_card,col_card]
    exact_mod_cast same_one A B hA hB he
  have hT : ts (mat D)=ts (mat E) := Finset.sum_congr rfl (fun i _ => hR i)
  have hz : apart Q D E=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨i,j⟩ hm
    obtain ⟨hq,hne'⟩ := apart_mem.mp hm
    have hN : (i,j)∉U := fun h => (Finset.mem_sdiff.mp h).2 hq
    have he := (diff_score hn hD hE i j)
    rw [← score_sub,sub_eq_zero] at he
    have noD : (i,j)∉D := fun h => hN (hDU h)
    have noE : (i,j)∉E := fun h => hN (hEU h)
    exact hne' (he.mpr (by simp [score,hT,hR i,hC j,mat,noD,noE]))
  have hbound := (dist_iff Q 0 0).mp h D E hD hE hne
  simp [hz] at hbound

private theorem rect_card {n : ℕ} {a c b d : Fin n} (ha : a≠c) (hb : b≠d) :
    (rect a c b d).card=4 := by
  simp [rect,Finset.card_product,Finset.card_insert_of_notMem (show a∉({c}:Finset (Fin n)) by simpa using ha),
    Finset.card_insert_of_notMem (show b∉({d}:Finset (Fin n)) by simpa using hb)]

private theorem nontriv_coord {n : ℕ} (hn : 4 ≤ n) (a : Fin n) : ∃ b : Fin n, a≠b := by
  have h : 1 < (Finset.univ : Finset (Fin n)).card := by simp; omega
  obtain ⟨x,_,y,_,hxy⟩ := Finset.one_lt_card.mp h
  by_cases ha : a=x
  · exact ⟨y,fun h => hxy (ha.symm.trans h)⟩
  · exact ⟨x,ha⟩

private theorem force_budget {n : ℕ} (hn : 4 ≤ n) {Q : Board n} {e r : ℕ} (h : works Q e r) :
    let h' := 2*e+r
    h'≤3 ∧
    (if h'=0 then (n-1)^2 else if h'=1 then (n-1)^2+1 else if h'=2 then n^2-1 else n^2) ≤ Q.card := by
  classical
  let s := 2*e+r
  have hD := (dist_iff Q e r).mp h
  have hrect (a c b d : Fin n) (ha : a≠c) (hb : b≠d) : s < (Q∩rect a c b d).card := by
    obtain ⟨D,E,hD',hE',hne,he⟩ := rectangle_trade hn Q ha hb
    rw [← he]
    exact hD D E hD' hE' hne
  let a : Fin n := ⟨0,by omega⟩
  obtain ⟨b,hab⟩ := nontriv_coord hn a
  have h3 : s≤3 := by
    have h1 := hrect a b a b hab hab
    have h2 : (Q∩rect a b a b).card≤4 := (Finset.card_le_card Finset.inter_subset_right).trans_eq (rect_card hab hab)
    omega
  let U := Finset.univ \ Q
  have sizes : U.card+Q.card=n^2 := by
    have he := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Q)
    simpa [U,pow_two] using he
  have univ : Q.card≤n^2 := by simpa [pow_two] using Finset.card_le_univ Q
  have sq : n^2=(n-1)^2+2*n-1 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    change (k+1)^2=k^2+2*(k+1)-1
    have he : (k+1)^2+1=k^2+2*(k+1) := by ring
    omega
  dsimp only
  change s≤3 ∧ (if s=0 then (n-1)^2 else if s=1 then (n-1)^2+1 else if s=2 then n^2-1 else n^2) ≤ Q.card
  refine ⟨h3,?_⟩
  by_cases h0 : s=0
  · rw [ite_eq_left h0]
    have hW : works Q 0 0 := (dist_iff _ _ _).mpr (fun D E hD' hE' he =>
      by simpa [s,h0] using hD D E hD' hE' he)
    have hu := cycle_impossible hn hW
    change U.card≤2*n-1 at hu
    omega
  · by_cases h1 : s=1
    · rw [ite_eq_right h0,ite_eq_left h1]
      have hW : works Q 0 1 := (dist_iff _ _ _).mpr (fun D E hD' hE' he =>
        by simpa [s,h1] using hD D E hD' hE' he)
      have hu := (star_bounds hn U (one_erasure_stars hn hW)).1
      omega
    · by_cases h2 : s=2
      · rw [ite_eq_right h0,ite_eq_right h1,ite_eq_left h2]
        have hu : U.card≤1 := by
          apply Finset.card_le_one_iff.mpr
          intro z w hz hw
          by_contra he
          have sets : ∃ a b c d : Fin n, a≠c ∧ b≠d ∧ z∈rect a c b d ∧ w∈rect a c b d := by
            have hh (a b : Fin n) : ∃ c : Fin n, a≠c ∧ (b=a ∨ b=c) := by
              by_cases e : b=a
              · obtain ⟨c,hc⟩ := nontriv_coord hn a
                exact ⟨c,hc,Or.inl e⟩
              · exact ⟨b,Ne.symm e,Or.inr rfl⟩
            obtain ⟨c,hc,hc'⟩ := hh z.1 w.1
            obtain ⟨d,hd,hd'⟩ := hh z.2 w.2
            exact ⟨z.1,z.2,c,d,hc,hd,rect_mem.mpr ⟨Or.inl rfl,Or.inl rfl⟩,rect_mem.mpr ⟨hc',hd'⟩⟩
          obtain ⟨a,b,c,d,ha,hb,hz',hw'⟩ := sets
          have hh := hrect a c b d ha hb
          let L : Board n := {z,w}
          have hL : L⊆rect a c b d := Finset.insert_subset hz' (Finset.singleton_subset_iff.mpr hw')
          have hsep : Disjoint (Q∩rect a c b d) L := by
            apply Finset.disjoint_left.mpr
            intro x hx hx'
            have ht := (Finset.mem_inter.mp hx).1
            simp only [L,Finset.mem_insert,Finset.mem_singleton] at hx'
            rcases hx' with rfl|rfl
            · exact (Finset.mem_sdiff.mp hz).2 ht
            · exact (Finset.mem_sdiff.mp hw).2 ht
          have hc' : (Q∩rect a c b d ∪ L).card≤(rect a c b d).card :=
            Finset.card_le_card (Finset.union_subset Finset.inter_subset_right hL)
          rw [Finset.card_union_of_disjoint hsep,rect_card ha hb] at hc'
          have hLc : L.card=2 :=
            Finset.card_insert_of_notMem (show z∉({w} : Board n) by simpa using he)
          omega
        omega
      · rw [ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
        have hn' : U=∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro z hz
          obtain ⟨c,hc⟩ := nontriv_coord hn z.1
          obtain ⟨d,hd⟩ := nontriv_coord hn z.2
          have h1 := hrect z.1 c z.2 d hc hd
          have h2 : (Q∩rect z.1 c z.2 d).card≤4 :=
            (Finset.card_le_card Finset.inter_subset_right).trans_eq (rect_card hc hd)
          have he : Q∩rect z.1 c z.2 d = rect z.1 c z.2 d := by
            apply Finset.eq_of_subset_of_card_le Finset.inter_subset_right
            rw [rect_card hc hd]
            omega
          have hmem : z∈Q∩rect z.1 c z.2 d := he.symm ▸ rect_mem.mpr ⟨Or.inl rfl,Or.inl rfl⟩
          exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_inter.mp hmem).1
        rw [hn',Finset.card_empty,zero_add] at sizes
        exact sizes.ge

private noncomputable def price (n h : ℕ) : ℕ :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  if h=0 then (n-1)^2 else if h=1 then (n-1)^2+1 else if h=2 then n^2-1 else n^2

private theorem opt {n : ℕ} (hn : 4 ≤ n) (e r s : ℕ) :
    (∃ Q : Board n, Q.card ≤ s ∧ works Q e r) ↔ 2*e+r ≤ 3 ∧ price n (2*e+r) ≤ s := by
  classical
  constructor
  · rintro ⟨Q,hQ,hW⟩
    have h := force_budget hn hW
    exact ⟨h.1,by
      have h' : price n (2*e+r)≤Q.card := by
        unfold price
        convert h.2 using 1 <;> congr! 12
      exact h'.trans hQ⟩
  · rintro ⟨h3,hbudget⟩
    let a : Fin n := ⟨0,by omega⟩
    let h := 2*e+r
    change h ≤ 3 at h3
    change price n h ≤ s at hbudget
    have H (Q : Board n) (hQ : Q.card=price n h)
        (hW : ∀ D E, rook D → rook E → D≠E → h < (apart Q D E).card) :
        ∃ Q : Board n, Q.card ≤ s ∧ works Q e r :=
      ⟨Q,hQ.trans_le hbudget,(dist_iff _ _ _).mpr hW⟩
    interval_cases h
    · apply H (subblock a a)
      · rw [block_card,price,ite_eq_left rfl]
      · intro D E hD hE hne
        exact block_dist hn hD hE hne _ _
    · apply H (plus a a)
      · rw [plus_card,price,ite_eq_right (by decide : (1:ℕ)≠0),ite_eq_left rfl]
      · intro D E hD hE hne
        exact plus_dist hn hD hE hne _ _
    · apply H (Finset.univ.erase (a,a))
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
        simp [price,pow_two]
      · intro D E hD hE hne
        exact erased_dist hn hD hE hne _
    · apply H Finset.univ
      · simp [price,pow_two]
      · intro D E hD hE hne
        exact full_dist hn hD hE hne

private theorem rigid {n : ℕ} (hn : 4 ≤ n) (Q : Board n) :
    (Q.card=(n-1)^2+1 ∧ works Q 0 1) ↔ ∃ a b, Finset.univ \ Q=cross a b := by
  constructor
  · rintro ⟨hQ,h⟩
    have hs : (Finset.univ \ Q).card+Q.card=n^2 := by
      simpa [pow_two] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Q)
    have hsq : n^2=(n-1)^2+2*n-1 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
      change (k+1)^2=k^2+2*(k+1)-1
      have hh : (k+1)^2+1=k^2+2*(k+1) := by ring
      omega
    exact (star_bounds hn _ (one_erasure_stars hn h)).2 (by omega)
  · rintro ⟨a,b,he⟩
    have hh : Q=plus a b := by
      rw [← plus_compl,← he]
      ext z
      simp
    subst Q
    refine ⟨plus_card _ _,(dist_iff _ _ _).mpr ?_⟩
    intro D E hD hE hne
    exact plus_dist hn hD hE hne _ _

end PEqualNP.Outside.L_lib_2656_aux

theorem PEqualNP.Outside.L_lib_2656 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 4 ≤ n →
  let I := Fin n
  let Cell := I × I
  let Board := Finset Cell
  let rook := fun (D : Board) => ∀ a ∈ D, ∀ b ∈ D,
    a.1 = b.1 ∨ a.2 = b.2 → a = b
  let cofactor := fun (D : Board) (z : Cell) => (Finset.univ.filter
    (fun π : Equiv.Perm I => π z.1 = z.2 ∧
      ∀ a ∈ D, a.1 ≠ z.1 → π a.1 ≠ a.2)).card
  let works := fun (Q : Board) (e r : Nat) =>
    ∀ D E : Board, rook D → rook E → ∀ L : Board, L ⊆ Q → L.card ≤ r →
      ∀ y : Cell → Nat,
        ((Q \ L).filter (fun z => cofactor D z ≠ y z)).card ≤ e →
        ((Q \ L).filter (fun z => cofactor E z ≠ y z)).card ≤ e → D = E
  let price := fun h : Nat => if h = 0 then (n - 1)^2 else
    if h = 1 then (n - 1)^2 + 1 else if h = 2 then n^2 - 1 else n^2
  let cross := fun (a : I) (b : I) => Finset.univ.filter
    (fun z : Cell => (z.1 = a ∧ z.2 ≠ b) ∨ (z.1 ≠ a ∧ z.2 = b))
  (∀ e r s : Nat, (∃ Q : Board, Q.card ≤ s ∧ works Q e r) ↔
    2*e+r ≤ 3 ∧ price (2*e+r) ≤ s) ∧
  (∀ Q : Board, (Q.card = (n-1)^2+1 ∧ works Q 0 1) ↔
    ∃ a b : I, Finset.univ \ Q = cross a b) := by
  dsimp only
  intro n hn
  have h := And.intro (L_lib_2656_aux.opt hn) (L_lib_2656_aux.rigid hn)
  simp only [L_lib_2656_aux.works,L_lib_2656_aux.rook,L_lib_2656_aux.cofactor,L_lib_2656_aux.errs,
    L_lib_2656_aux.price,L_lib_2656_aux.cross] at h
  convert h using 0 <;> congr! 20
