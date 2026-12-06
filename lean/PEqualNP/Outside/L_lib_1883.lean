import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1883_aux

open Finset
open scoped Classical

abbrev I (m : ℕ) := Fin m
abbrev Word (m : ℕ) := I m → Bool
abbrev Hidden (m : ℕ) := Equiv.Perm (I m) × Word m
abbrev Rect (m : ℕ) := Finset (I m) × Finset (I m)
abbrev Probe (m : ℕ) := (I m → Fin 4) × (I m → Fin 4)

def fits (a : Fin 4) (v : Bool) := a=3 ∨ a=(if v then 1 else 2)

noncomputable def answer {m : ℕ} (x : Hidden m) (p : Probe m) : ℕ :=
  (univ.filter (fun s : Word m => ∀ i,
    fits (p.1 i) (s i) ∧ fits (p.2 (x.1 i)) (if x.2 i then !(s i) else s i))).card

noncomputable def calibrate {m : ℕ} (x : Hidden m) (i : I m) : ℕ :=
  answer x ((fun k => if k=i then 1 else 3),(fun _ => 1))

lemma pin {v : Bool} : fits 1 v ↔ v=true := by unfold fits; cases v <;> decide
lemma pin_inv {v : Bool} : fits 2 v ↔ v=false := by unfold fits; cases v <;> decide
lemma pin_all {v : Bool} : fits 3 v := Or.inl rfl
lemma twist (s v : Bool) : (if s then !v else v)=true ↔ v = !s := by cases s <;> cases v <;> decide

lemma calibration {m : ℕ} (x : Hidden m) (i : I m) :
    calibrate x i = if x.2 i then 0 else 1 := by
  unfold calibrate answer
  have read (s : Word m) :
      (∀ j, fits (if j=i then 1 else 3) (s j) ∧
        fits 1 (if x.2 j then !(s j) else s j)) ↔
      (s = (fun j => !(x.2 j))) ∧ x.2 i=false := by
    constructor
    · intro h
      have e : s = (fun j => !(x.2 j)) := funext fun j => twist _ _ |>.mp (pin.mp (h j).2)
      have hi : s i = true := pin.mp (by simpa using (h i).1)
      rw [e] at hi
      exact ⟨e,by simpa using hi⟩
    · rintro ⟨rfl,hi⟩ j
      constructor
      · by_cases h : j=i
        · subst j; simp [hi,fits,pin]
        · simp [h,fits]
      · exact pin.mpr ((twist _ _).mpr rfl)
  by_cases h : x.2 i = true
  · have e : (univ.filter (fun s : Word m => ∀ j, fits (if j=i then 1 else 3) (s j) ∧
        fits 1 (if x.2 j then !(s j) else s j))) = ∅ := by
      ext s
      simp [read,h]
    rw [e]
    simp [h]
  · have hf : x.2 i=false := Bool.eq_false_of_not_eq_true h
    have e : (univ.filter (fun s : Word m => ∀ j, fits (if j=i then 1 else 3) (s j) ∧
        fits 1 (if x.2 j then !(s j) else s j))) = {fun j => !(x.2 j)} := by
      ext s
      simp [read,hf]
    rw [e]
    simp [hf]

noncomputable def hit {m : ℕ} (π : Equiv.Perm (I m)) (r : Rect m) :=
  (r.1.filter (fun i => π i ∈ r.2)).card

noncomputable def second {m : ℕ} (x : Hidden m) (r : Rect m) : ℕ :=
  answer x ((fun i => if i∈r.1 then (if calibrate x i=0 then 2 else 1) else 3),
      (fun j => if j∈r.2 then 1 else 3))

lemma card_pi_cond {α : Type} [Fintype α] [DecidableEq α] (P : Finset α) (b : α → Bool) :
    ((univ : Finset (α → Bool)).filter (fun s => ∀ i∈P, s i=b i)).card =
      2^(Fintype.card α-P.card) := by
  have hf : (univ.filter (fun s : α → Bool => ∀ i∈P, s i=b i)) =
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

lemma second_value {m : ℕ} (x : Hidden m) (r : Rect m) :
    second x r = 2^(m-(r.1.card+r.2.card-hit x.1 r)) := by
  let K := r.2.map x.1.symm.toEmbedding
  have k_eq (i : I m) : i∈K ↔ x.1 i∈r.2 := by
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_map.mp h
      simpa using hj
    · intro h
      exact mem_map.mpr ⟨x.1 i,h,x.1.symm_apply_apply i⟩
  have hk : K.card=r.2.card := card_map _
  have inter : (r.1∩K).card=hit x.1 r := by
    unfold hit
    congr 1
    ext i
    simp [k_eq]
  have good (i : I m) (v : Bool) :
      (fits (if i∈r.1 then (if calibrate x i=0 then 2 else 1) else 3) v ∧
        fits (if x.1 i∈r.2 then 1 else 3) (if x.2 i then !v else v)) ↔
      (i∈r.1∪K → v = !(x.2 i)) := by
    rw [calibration]
    by_cases h : i∈r.1 <;> by_cases e : x.1 i∈r.2 <;> cases v <;>
      cases s : x.2 i <;> simp [fits,h,e,k_eq,s]
  have sets : (univ.filter (fun s : Word m => ∀ i,
      fits (if i∈r.1 then (if calibrate x i=0 then 2 else 1) else 3) (s i) ∧
      fits (if x.1 i∈r.2 then 1 else 3) (if x.2 i then !(s i) else s i))) =
    (univ.filter (fun s : Word m => ∀ i∈r.1∪K, s i = !(x.2 i))) := by
    ext s
    simp only [mem_filter,mem_univ,true_and,good]
  have union : (r.1∪K).card=r.1.card+r.2.card-hit x.1 r := by
    have h := card_union_add_card_inter r.1 K
    rw [hk,inter] at h
    omega
  unfold second answer
  rw [sets]
  have h := card_pi_cond (r.1∪K) (fun i => !(x.2 i))
  rw [union,Fintype.card_fin] at h
  convert! h

lemma hits_of_replies {m : ℕ} {x y : Hidden m} (r : Rect m)
    (h : second x r=second y r) : hit x.1 r=hit y.1 r := by
  have bound (p : Equiv.Perm (I m)) :
      r.1.card+r.2.card-hit p r ≤ m ∧ hit p r≤r.1.card+r.2.card := by
    let K := r.2.map p.symm.toEmbedding
    have hK (i : I m) : i∈K ↔ p i∈r.2 := by
      constructor
      · intro hh
        obtain ⟨j,hj,rfl⟩ := mem_map.mp hh
        simpa using hj
      · intro hh
        exact mem_map.mpr ⟨p i,hh,p.symm_apply_apply i⟩
    have i : (r.1∩K).card=hit p r := by
      unfold hit
      congr 1
      ext i
      simp [hK]
    have a := card_union_add_card_inter r.1 K
    have c : (r.1∪K).card ≤ m := by simpa using card_le_card (subset_univ (r.1∪K))
    rw [i,show K.card=r.2.card from card_map _] at a
    omega
  rw [second_value,second_value] at h
  have e := (pow_right_injective₀ (by decide : 0 < (2:ℕ)) (by decide : (2:ℕ)≠1)) h
  have ex := bound x.1
  have ey := bound y.1
  omega

lemma recover_from_rects (m : ℕ) (rect : Fin (64*m) → Rect m)
    (h : ∀ p q : Equiv.Perm (I m), (∀ j, hit p (rect j)=hit q (rect j)) → p=q) :
    ∃ decode : (I m → ℕ) → (Fin (64*m) → ℕ) → Hidden m,
      ∀ x : Hidden m, decode (calibrate x) (fun j => second x (rect j)) = x := by
  let enc (x : Hidden m) : (I m → ℕ) × (Fin (64*m) → ℕ) :=
    (calibrate x,fun j => second x (rect j))
  have inj : Function.Injective enc := by
    intro x y eq
    apply Prod.ext
    · apply h
      exact fun j => hits_of_replies (rect j) (congrFun (congrArg Prod.snd eq) j)
    · funext i
      have e := congrFun (congrArg Prod.fst eq) i
      change calibrate x i=calibrate y i at e
      rw [calibration,calibration] at e
      cases a : x.2 i <;> cases b : y.2 i <;> simp_all
  let z : Hidden m := (Equiv.refl _,fun _ => false)
  let inv := Function.invFun enc
  let inh : Nonempty (Hidden m) := ⟨z⟩
  exact ⟨fun a b => inv (a,b),fun x => Function.leftInverse_invFun inj x⟩

def Signature {m : ℕ} (β : Word m) (π : Equiv.Perm (I m)) : Word m := β ∘ π

lemma hits_ne_of_sig {m : ℕ} {b : Finset (I m)} {π σ : Equiv.Perm (I m)}
    (a : Finset (I m)) (h : (a.filter (fun i => π i∈b)).card ≠
      (a.filter (fun i => σ i∈b)).card) : hit π (a,b) ≠ hit σ (a,b) := h

noncomputable def pairsWithDisagreement {α : Type} [Fintype α] (x y : α → Bool) : Finset α :=
  univ.filter (fun i => x i ≠ y i)

lemma binomial_collision {α : Type} [Fintype α] [DecidableEq α]
    (f g : α → Bool) (sameSize : ((univ : Finset α).filter (fun i => f i)).card =
      (univ.filter (fun i => g i)).card) :
    let P := univ.filter (fun i => f i=true ∧ g i=false)
    let N := univ.filter (fun i => f i=false ∧ g i=true)
    P.card=N.card ∧
    ∀ (u : Finset α),
      (u.filter (fun i => f i)).card = (u.filter (fun i => g i)).card ↔
        (u∩P).card=(u∩N).card := by
  intro P N
  let C := univ.filter (fun i => f i=true ∧ g i=true)
  have range (u : Finset α) :
      (u.filter (fun i => f i)).card = (u∩P).card+(u∩C).card ∧
      (u.filter (fun i => g i)).card = (u∩N).card+(u∩C).card := by
    have a : u.filter (fun i => f i) = (u∩P)∪(u∩C) := by
      ext i
      cases hf : f i <;> cases hg : g i <;> simp [P,C,hf,hg]
    have b : u.filter (fun i => g i) = (u∩N)∪(u∩C) := by
      ext i
      cases hf : f i <;> cases hg : g i <;> simp [N,C,hf,hg]
    have d₁ : Disjoint (u∩P) (u∩C) := disjoint_left.mpr (fun i hi hj => by
      have e := (mem_filter.mp (mem_inter.mp hi).2).2.2
      have h := (mem_filter.mp (mem_inter.mp hj).2).2.2
      rw [e] at h
      contradiction)
    have d₂ : Disjoint (u∩N) (u∩C) := disjoint_left.mpr (fun i hi hj => by
      have e := (mem_filter.mp (mem_inter.mp hi).2).2.1
      have h := (mem_filter.mp (mem_inter.mp hj).2).2.1
      rw [e] at h
      contradiction)
    rw [a,b,card_union_of_disjoint d₁,card_union_of_disjoint d₂]
    exact ⟨rfl,rfl⟩
  have z := range univ
  simp only [univ_inter] at z
  refine ⟨by omega, fun u => ?_⟩
  obtain ⟨a,b⟩ := range u
  rw [a,b]
  omega

noncomputable def mean {α : Type} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a : α,f a) / Fintype.card α

noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

lemma mean_ind {α : Type} [Fintype α] (p : α → Prop) :
    mean (fun a : α => ind (p a)) =
      (((univ : Finset α).filter p).card : ℝ) / Fintype.card α := by
  unfold mean ind
  rw [← sum_filter]
  simp

lemma mean_nonneg {α : Type} [Fintype α] {f : α → ℝ} (hf : ∀ a, 0≤f a) : 0 ≤ mean f :=
  div_nonneg (sum_nonneg fun a _ => hf a) (by positivity)

lemma mean_mono {α : Type} [Fintype α] {f g : α → ℝ} (h : ∀ a, f a≤g a) :
    mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (by positivity)

lemma mean_mul {α : Type} [Fintype α] (a : ℝ) (f : α → ℝ) :
    mean (fun u => a*f u) = a*mean f := by
  simp only [mean,← mul_sum,mul_div_assoc]

lemma mean_const {α : Type} [Fintype α] [Nonempty α] (c : ℝ) : mean (fun _ : α => c)=c := by
  simp [mean,show (Fintype.card α : ℝ) ≠ 0 by positivity]

lemma mean_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    mean (fun a => f (e a)) = mean f := by
  unfold mean
  rw [Fintype.card_congr e,Equiv.sum_comp e f]

lemma mean_prod {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    mean (fun r : α × β => f r.1 r.2) = mean (fun a => mean (f a)) := by
  simp only [mean,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,sum_div,div_div]
  rw [mul_comm]

lemma mean_all {α : Type} [Fintype α] [Nonempty α] (k : ℕ) (P : α → Prop) :
    mean (fun f : Fin k → α => ind (∀ i, P (f i))) =
      mean (fun a : α => ind (P a))^k := by
  rw [mean_ind,mean_ind]
  have eq : (univ.filter (fun f : Fin k → α => ∀ i, P (f i))) =
      Fintype.piFinset (fun _ : Fin k => univ.filter P) := by
    ext f
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
  have card : (univ.filter (fun f : Fin k → α => ∀ i, P (f i))).card =
      ((univ : Finset α).filter P).card^k := eq ▸ Fintype.card_piFinset_const _ _
  have card' : (((univ : Finset (Fin k → α)).filter (fun f => ∀ i, P (f i))).card : ℝ) =
      ((((univ : Finset α).filter P).card : ℝ)^k) := by exact_mod_cast card
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,div_pow]
  apply congrArg (fun v : ℝ => v / (Fintype.card α : ℝ)^k)
  convert! card'

lemma exists_mean_lt {α : Type} [Fintype α] [Nonempty α] (P : α → Prop)
    (h : mean (fun a : α => ind (P a)) < 1) : ∃ a : α, ¬ P a := by
  by_contra! none
  have eq : (fun a : α => ind (P a)) = fun _ => 1 := by
    funext a
    simp [ind,none a]
  rw [eq,mean_const] at h
  exact (lt_irrefl _) h

def mask {α : Type} [Fintype α] [DecidableEq α] (a : α → Bool) : Finset α :=
  univ.filter (fun i => a i)

noncomputable def restrictWord {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) :
    (α → Bool) ≃ (S → Bool) × ({i : α // i ∉ S} → Bool) where
  toFun f := (fun i => f i,fun i => f i)
  invFun f i := if h : i ∈ S then f.1 ⟨i,h⟩ else f.2 ⟨i,h⟩
  left_inv f := by funext i; by_cases h : i∈S <;> simp [h]
  right_inv f := by
    apply Prod.ext <;> funext i
    · simp [i.2]
    · simp [i.2]

lemma mask_restrict {α : Type} [Fintype α] [DecidableEq α] {S : Finset α} (x : α → Bool) :
    (mask x ∩ S).card = (mask (fun i : S => x i)).card := by
  let j : S ↪ α := ⟨Subtype.val,Subtype.val_injective⟩
  have eq : mask x ∩ S = (mask (fun i : S => x i)).map j := by
    ext i
    constructor
    · intro h
      obtain ⟨a,b⟩ := mem_inter.mp h
      exact mem_map.mpr ⟨⟨i,b⟩,by simpa [mask] using (mem_filter.mp a).2,rfl⟩
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_map.mp h
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩,j.2⟩
  rw [eq,card_map]

lemma mean_restrict {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) (f : (S → Bool) → ℝ) :
    mean (fun x : α → Bool => f (fun i : S => x i)) = mean f := by
  have eq := mean_equiv (restrictWord S) (fun w : (S → Bool) × ({i : α // i∉S} → Bool) => f w.1)
  refine eq.trans ?_
  have e := mean_prod (fun (a : S → Bool) (_ : {i : α // i∉S} → Bool) => f a)
  simpa only [mean_const] using e

noncomputable def masksEquiv {α : Type} [Fintype α] [DecidableEq α] : (α → Bool) ≃ Finset α where
  toFun := mask
  invFun S i := decide (i∈S)
  left_inv f := by
    funext i
    cases h : f i <;> simp [mask,h]
  right_inv S := by ext i; simp [mask]

lemma dot_symm_bound (k : ℕ) :
    (mean (fun w : Fin (2*k) → Bool => ind ((mask w).card=k)))^2 ≤ 1/((k : ℝ)+1) := by
  have rate : mean (fun w : Fin (2*k) → Bool => ind ((mask w).card=k)) =
      (Nat.centralBinom k : ℝ)/4^k := by
    have e := mean_equiv (masksEquiv (α := Fin (2*k))) (fun s => ind (s.card=k))
    change mean (fun w : Fin (2*k) → Bool => ind ((mask w).card=k)) = _ at e
    rw [e,mean_ind]
    have eq : (univ.filter (fun s : Finset (Fin (2*k)) => s.card=k)) =
        (univ : Finset (Fin (2*k))).powersetCard k := by
      ext s
      simp [mem_powersetCard]
    have hcard : (univ.filter (fun s : Finset (Fin (2*k)) => s.card=k)).card =
        Nat.centralBinom k := by
      rw [eq,card_powersetCard,card_univ,Fintype.card_fin,Nat.centralBinom_eq_two_mul_choose]
    have hu : (Fintype.card (Finset (Fin (2*k))) : ℝ) = 4^k := by
      rw [Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,pow_mul]
      norm_num
    rw [hu]
    convert! congrArg (fun n : ℕ => (n : ℝ)/4^k) hcard
  rw [rate]
  clear rate
  induction k with
  | zero => norm_num [Nat.centralBinom]
  | succ k ih =>
    have kp : 0 < (k : ℝ)+1 := by positivity
    have kpp : 0 < (k : ℝ)+2 := by positivity
    have hc : (Nat.centralBinom (k+1) : ℝ) =
        (2*(2*(k : ℝ)+1)/(k+1))*Nat.centralBinom k := by
      have e := Nat.succ_mul_centralBinom_succ k
      have e' : ((k : ℝ)+1)*(Nat.centralBinom (k+1) : ℝ) =
          2*(2*(k : ℝ)+1)*(Nat.centralBinom k : ℝ) := by exact_mod_cast e
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff kp.ne').mpr
      exact (mul_comm _ _).trans e'
    have ratio : (Nat.centralBinom (k+1) : ℝ)/ (4 : ℝ)^(k+1) =
        ((2*(k : ℝ)+1)/(2*(k+1)))*((Nat.centralBinom k : ℝ)/4^k) := by
      rw [hc,pow_succ]
      field_simp [kp.ne']
      ring
    rw [ratio,mul_pow,Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ ((2*(k : ℝ)+1)/(2*(k+1)))^2 * (1/((k : ℝ)+1)) := by gcongr
      _ ≤ _ := by
        field_simp
        nlinarith [sq_nonneg (k:ℝ)]

lemma count_pull {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : α ≃ β) (w : β → Bool) : (mask (fun i => w (f i))).card = (mask w).card := by
  have eq : (mask (fun i => w (f i))).map f.toEmbedding = mask w := by
    ext a
    simp only [mem_map,mask,mem_filter,mem_univ,true_and]
    exact ⟨fun ⟨i,hi,e⟩ => e ▸ hi,fun h => ⟨f.symm a,by simpa using h,f.apply_symm_apply a⟩⟩
  exact (card_map _).symm.trans (congrArg card eq)

lemma count_sum {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (w : α → Bool) (z : β → Bool) :
    (mask (Sum.elim w z)).card=(mask w).card+(mask z).card := by
  let A := (mask w).map (⟨Sum.inl,Sum.inl_injective⟩ : α ↪ α ⊕ β)
  let B := (mask z).map (⟨Sum.inr,Sum.inr_injective⟩ : β ↪ α ⊕ β)
  have eq : mask (Sum.elim w z)=A∪B := by
    ext i
    cases i <;> simp [A,B,mem_map,mask]
  have dis : Disjoint A B := disjoint_left.mpr (fun i ha hb => by
    obtain ⟨a,_,rfl⟩ := mem_map.mp ha
    obtain ⟨b,_,he⟩ := mem_map.mp hb
    cases he)
  rw [eq,card_union_of_disjoint dis]
  simp [A,B]

lemma count_not {α : Type} [Fintype α] [DecidableEq α] (w : α → Bool) :
    (mask (fun i => !(w i))).card = Fintype.card α-(mask w).card := by
  have a := card_filter_add_card_filter_not (s := (univ : Finset α)) (fun i => w i=true)
  have bb : mask (fun i => !(w i)) = univ.filter (fun i => ¬ w i=true) := by
    ext i
    cases h : w i <;> simp [mask,h]
  rw [bb]
  rw [card_univ] at a
  change (mask w).card + _ = _ at a
  omega

lemma equal_selected {α : Type} [Fintype α] [DecidableEq α] (P N : Finset α)
    (pd : Disjoint P N) (same : P.card=N.card) :
    mean (fun x : α → Bool => ind ((mask x∩P).card=(mask x∩N).card)) =
      mean (fun w : Fin (2*P.card) → Bool => ind ((mask w).card=P.card)) := by
  let S := P∪N
  let e : P ⊕ N ≃ S :=
    Equiv.ofBijective (fun a => Sum.elim (fun x : P => ⟨x.val,mem_union_left _ x.2⟩)
      (fun x : N => ⟨x.val,mem_union_right _ x.2⟩) a) (by
        constructor
        · intro a b h
          cases a with
          | inl a =>
            cases b with
            | inl b => exact congrArg Sum.inl (Subtype.ext (congrArg (fun a : S => a.val) h))
            | inr b => exact False.elim (disjoint_left.mp pd a.2 ((congrArg (fun a : S => a.val) h).symm ▸ b.2))
          | inr a =>
            cases b with
            | inl b => exact False.elim (disjoint_left.mp pd b.2 ((congrArg (fun a : S => a.val) h) ▸ a.2))
            | inr b => exact congrArg Sum.inr (Subtype.ext (congrArg (fun a : S => a.val) h))
        · intro a
          rcases mem_union.mp a.2 with h | h
          · exact ⟨Sum.inl ⟨a.val,h⟩,Subtype.ext rfl⟩
          · exact ⟨Sum.inr ⟨a.val,h⟩,Subtype.ext rfl⟩)
  let d : (S → Bool) ≃ (P ⊕ N → Bool) := Equiv.arrowCongr e.symm (Equiv.refl _)
  let swap (f : P ⊕ N → Bool) (i : P ⊕ N) : Bool := Sum.elim (fun p => f (.inl p)) (fun n => !(f (.inr n))) i
  have twice (f : P ⊕ N → Bool) : swap (swap f)=f := by
    funext i
    cases i <;> simp [swap]
  let sw : (P ⊕ N → Bool) ≃ (P ⊕ N → Bool) := ⟨swap,swap,twice,twice⟩
  have cS : Fintype.card (P ⊕ N)=2*P.card := by
    rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe,← same]
    omega
  let F := (Fintype.equivFinOfCardEq cS).symm
  let j : (P ⊕ N → Bool) ≃ (Fin (2*P.card) → Bool) := Equiv.arrowCongr F.symm (Equiv.refl _)
  let code := d.trans (sw.trans j)
  have code_count (f : S → Bool) :
      (mask (code f)).card =
        (mask (fun p : P => f ⟨p.val,mem_union_left _ p.2⟩)).card +
        (N.card-(mask (fun n : N => f ⟨n.val,mem_union_right _ n.2⟩)).card) := by
    change (mask (fun a => swap (d f) (F a))).card = _
    rw [count_pull F]
    change (mask (Sum.elim (fun p : P => f ⟨p.val,mem_union_left _ p.2⟩)
      (fun n : N => !(f ⟨n.val,mem_union_right _ n.2⟩)))).card = _
    rw [count_sum,count_not,Fintype.card_coe]
  have eq (x : α → Bool) : (mask x∩P).card=(mask x∩N).card ↔
      (mask (code (fun i : S => x i))).card=P.card := by
    rw [code_count,← mask_restrict (S := P),← mask_restrict (S := N)]
    have h := card_le_card (inter_subset_right (s₁ := mask x) (s₂ := N))
    omega
  simp_rw [eq]
  rw [mean_restrict S (fun f => ind ((mask (code f)).card=P.card))]
  exact mean_equiv code (fun f => ind ((mask f).card=P.card))

lemma one_pair_rate {m : ℕ} (f g : Word m) (r : ℕ)
    (hn : r≤((univ : Finset (I m)).filter (fun i => f i≠g i)).card)
    (hs : (mask f).card=(mask g).card) :
    mean (fun x : Word m => ind (((mask x).filter (fun i => f i)).card =
      ((mask x).filter (fun i => g i)).card)) ≤ 1/Real.sqrt ((r : ℝ)/2+1) := by
  let P := univ.filter (fun i : I m => f i=true ∧ g i=false)
  let N := univ.filter (fun i : I m => f i=false ∧ g i=true)
  have hh := binomial_collision f g hs
  change P.card=N.card ∧ _ at hh
  have pd : Disjoint P N := disjoint_left.mpr (fun i a b => by
    have e := (mem_filter.mp a).2.1
    have g := (mem_filter.mp b).2.1
    rw [e] at g
    contradiction)
  have eq : (univ.filter (fun i : I m => f i≠g i))=P∪N := by
    ext i
    cases a : f i <;> cases b : g i <;> simp [P,N,a,b]
  rw [eq,card_union_of_disjoint pd,← hh.1] at hn
  have eg (x : Word m) : ((mask x).filter (fun i => f i)).card =
      ((mask x).filter (fun i => g i)).card ↔ (mask x∩P).card=(mask x∩N).card := hh.2 _
  simp_rw [eg]
  rw [equal_selected P N pd hh.1]
  have h := dot_symm_bound P.card
  let S := mean (fun w : Fin (2*P.card) → Bool => ind ((mask w).card=P.card))
  have hS : 0≤S := mean_nonneg (fun _ => by unfold ind; split <;> norm_num)
  have hn' : (r : ℝ)≤2*P.card := by exact_mod_cast (show r≤2*P.card by omega)
  have rpos : 0<(r : ℝ)/2+1 := by positivity
  have ppos : 0<(P.card : ℝ)+1 := by positivity
  have one : S^2≤1/((r : ℝ)/2+1) := h.trans (by
    apply div_le_div_of_nonneg_left (by norm_num : 0≤(1:ℝ)) rpos
    linarith)
  have spos : 0<Real.sqrt ((r : ℝ)/2+1) := Real.sqrt_pos.mpr rpos
  have two : (1/Real.sqrt ((r : ℝ)/2+1))^2 = 1/((r : ℝ)/2+1) := by
    rw [div_pow,one_pow,Real.sq_sqrt rpos.le]
  change S≤_
  apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
  rw [← pow_two,← pow_two,two]
  exact one

def dist {m : ℕ} (x y : Word m) : ℕ := (univ.filter (fun i => x i≠y i)).card

lemma matchCode {m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm (I m)) (β : I m → α) :
    ∀ k, (((univ : Finset (I m)).filter (fun i => β (π i)=k))).card =
      ((univ : Finset (I m)).filter (fun i => β i=k)).card := by
  intro k
  have h : ((univ.filter (fun i => β (π i)=k)).image π) = univ.filter (fun i => β i=k) := by
    ext i
    simp only [mem_filter,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact hj
    · exact fun ht => ⟨π.symm i,by simpa using ht,π.apply_symm_apply i⟩
  rw [← h,card_image_of_injective _ π.injective]

lemma mean_union {α β : Type} [Fintype α] [Fintype β]
    (S : Finset β) (p : β → α → Prop) :
    mean (fun a : α => ind (∃ i∈S,p i a)) ≤ ∑ i ∈ S,mean (fun a : α => ind (p i a)) := by
  have h (a : α) : ind (∃ i∈S,p i a) ≤ ∑ i ∈ S,ind (p i a) := by
    by_cases h : ∃ i∈S,p i a
    · obtain ⟨i,hi,hp⟩ := h
      have hh := single_le_sum (f := fun i => ind (p i a)) (fun j _ => by unfold ind; split <;> norm_num) hi
      have val : ind (p i a)=1 := by simp [ind,hp]
      rw [val] at hh
      simpa [ind,show ∃ i∈S,p i a from ⟨i,hi,hp⟩] using hh
    · simp only [ind,ite_eq_right h]
      exact sum_nonneg (fun _ _ => by split <;> norm_num)
  refine (mean_mono h).trans_eq ?_
  unfold mean
  rw [← sum_div,sum_comm,sum_div]

lemma failed_bit_rate {m : ℕ} (i j : I m) (hn : i≠j) :
    mean (fun z : Word m => ind (z i=z j)) = (1/2 : ℝ) := by
  let S : Finset (I m) := {i,j}
  let f (v : S → Bool) := ind (v ⟨i,by simp [S]⟩ = v ⟨j,by simp [S]⟩)
  change mean (fun z : Word m => f (fun x : S => z x)) = _
  rw [mean_restrict]
  let e : S ≃ Bool :=
    Equiv.ofBijective (fun v : S => decide (v.val=i)) (by
      constructor
      · intro a b he
        have ha := a.2
        have hb := b.2
        simp only [S,mem_insert,mem_singleton] at ha hb
        apply Subtype.ext
        rcases ha with h | h <;> rcases hb with k | k
        all_goals first | exact h.trans k.symm | (simp [h,k,hn,Ne.symm hn] at he)
      · intro b
        cases b
        · exact ⟨⟨j,by simp [S]⟩,by simp [Ne.symm hn]⟩
        · exact ⟨⟨i,by simp [S]⟩,by simp⟩)
  let eq : (Bool → Bool) ≃ (S → Bool) := Equiv.arrowCongr e.symm (Equiv.refl _)
  have ee : mean (fun z => f (eq z))=mean f := mean_equiv eq f
  rw [← ee]
  have ve (z : Bool → Bool) : f (eq z) = ind (z true=z false) := by
    have ea : e ⟨i,by simp [S]⟩=true := by change decide (i=i)=true; simp
    have eb : e ⟨j,by simp [S]⟩=false := by change decide (j=i)=false; simp [Ne.symm hn]
    simp [f,eq,Equiv.arrowCongr_apply,ea,eb]
  simp_rw [ve]
  rw [mean_ind]
  have hc (D : DecidablePred (fun z : Bool → Bool => z true = z false)) :
      ((@Finset.filter (Bool → Bool) _ D univ).card : ℝ) = 2 := by
    have he : @Finset.filter (Bool → Bool) (fun z => z true = z false) D univ =
        (univ : Finset Bool).image (fun b => fun _ => b) := by
      ext z
      simp only [mem_filter,mem_univ,true_and,mem_image]
      exact ⟨fun h => ⟨z true,funext fun b => by cases b <;> simp [h]⟩,
        fun ⟨b,h⟩ => by rw [← h]⟩
    rw [he,card_image_of_injective _ (fun _ _ h => congrFun h true),card_univ,Fintype.card_bool]
    norm_num
  rw [hc]
  rw [Fintype.card_fun,Fintype.card_bool]
  norm_num

def L (m : ℕ) := Nat.log2 m + 1

lemma L_upper (m : ℕ) : m<2^L m := by
  simpa [L,Nat.log2_eq_log_two] using (Nat.lt_pow_succ_log_self (b := 2) (by decide) m)

lemma L_lower (m : ℕ) (hm : 0 < m) : 2^(L m-1) ≤ m := by
  simpa [L,Nat.log2_eq_log_two] using Nat.pow_log_le_self 2 (by omega : m ≠ 0)

lemma logsize_lower (m : ℕ) (hm : 64 < m) : 2^(L m-1) ≤ m ∧ 7≤L m := by
  refine ⟨L_lower m (by omega),?_⟩
  by_contra! hh
  have h := (L_upper m).trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show L m≤6 by omega))
  norm_num at h
  omega

lemma log_square (l : ℕ) (hl : 7≤l) : l*l≤2^(l-1) := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases hh : 7≤l
    · have h₁ := ih hh
      have e : l+1-1=(l-1)+1 := by omega
      rw [e,pow_succ]
      nlinarith
    · have e : l=6 := by omega
      subst l
      decide

lemma band_arithmetic (l j : ℕ) (hl : 7≤l) (hj : 1≤j) (hs : 2*j≤l) :
    l*((l+1)*2^j+l)+4*j*(l-1) ≤ 4*j*2^(l-1) := by
  have const (j : ℕ) (hj : 1≤j) :
      ∀ a : ℕ, 7≤a → 2*j≤a →
        a*((a+1)*2^j+a)+4*j*(a-1) ≤ 4*j*2^(a-1) := by
    intro a
    induction a with
    | zero => omega
    | succ a ih =>
      intro h₁ h₂
      by_cases hp : 7≤a ∧ 2*j≤a
      · have h := ih hp.1 hp.2
        have ea : a+1-1=(a-1)+1 := by omega
        rw [ea,pow_succ]
        have b₁ : (a+1)*(a+2) ≤ 2*a*(a+1) := by nlinarith
        have b₂ : (a+1)*(a+1) ≤ 2*a*a := by nlinarith
        have b₃ : 4*j*(a+1-1) ≤ 2*(4*j*(a-1)) := by
          have hh : a+1-1 ≤ 2*(a-1) := by omega
          nlinarith [Nat.mul_le_mul_left (4*j) hh]
        have z := Nat.mul_le_mul_right (2^j) b₁
        nlinarith
      · by_cases ha : a=6
        · subst a
          have hh : j≤3 := by omega
          interval_cases j <;> decide
        · have hh : 7≤a := by omega
          have ea : a+1=2*j := by omega
          have j0 : 4≤j := by omega
          have ex : ∀ j : ℕ, 4≤j →
              (2*j)*((2*j+1)*2^j+(2*j)) + 4*j*(2*j-1) ≤ 4*j*2^(2*j-1) := by
            intro j
            induction j with
            | zero => omega
            | succ j ih =>
              intro hj
              by_cases jh : 4≤j
              · have hp := ih jh
                have et : 2*(j+1)-1=(2*j-1)+2 := by omega
                rw [et,show 2^(2*j-1+2)=2^(2*j-1)*2^2 from pow_add _ _ _,pow_succ]
                norm_num
                have es : 2*(j+1)=2*j+2 := by omega
                rw [es]
                have a₁ : (2*j+2)*(2*j+3)*2 ≤ 4*((2*j)*(2*j+1)) := by nlinarith
                have a₂ : (2*j+2)*(2*j+2) ≤ 4*((2*j)*(2*j)) := by nlinarith
                have a₃ : 4*(j+1)*((2*j-1)+2) ≤ 4*(4*j*(2*j-1)) := by
                  have e := Nat.sub_add_cancel (show 1≤2*j by omega)
                  nlinarith [Nat.mul_le_mul_left j (show 1 ≤ 2*j-1 by omega)]
                have a₄ := Nat.mul_le_mul_right (2^j) a₁
                have a₅ := Nat.mul_le_mul_right (2^(2*j-1)) (show 16*j≤16*(j+1) by omega)
                nlinarith
              · have eq : j=3 := by omega
                subst j
                decide
          have zz := ex j j0
          simpa [ea] using zz
  exact const j hj l hl hs

lemma odd_band_arithmetic (j : ℕ) (h : 5≤j) :
    (2*j-1)*((2*j)*2^j+(2*j-1)) + 4*j*((2*j-1)-1) ≤ 4*j*2^(2*j-2) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj : 5≤j
    · have h₀ := ih hj
      let a := 2*j-1
      have a₁ : a+1=2*j := by dsimp [a]; omega
      have e₀ : 2*(j+1)-1=a+2 := by dsimp [a]; omega
      have e₁ : 2*(j+1)-2=(2*j-2)+2 := by omega
      have e₂ : (a+2)-1=a+1 := by omega
      have e₃ : 2*j-1-1=a-1 := rfl
      change a*((2*j)*2^j+a)+4*j*(a-1) ≤ 4*j*2^(2*j-2) at h₀
      rw [e₀,e₁,e₂,show 2^(2*j-2+2)=2^(2*j-2)*2^2 from pow_add _ _ _,pow_succ]
      norm_num
      have e₄ : 2*(j+1)=2*j+2 := by omega
      rw [e₄]
      have h₁ : (a+2)*(2*j+2)*2 ≤ 4*(a*(2*j)) := by nlinarith
      have h₂ : (a+2)*(a+2) ≤ 4*a*a := by nlinarith
      have h₃ : 4*(j+1)*(a+1) ≤ 4*(4*j*(a-1)) := by
        have az : a-1+1=a := Nat.sub_add_cancel (by omega)
        nlinarith [Nat.mul_le_mul_left j (show 1 ≤ a-1 by omega)]
      have h₄ := Nat.mul_le_mul_right (2^j) h₁
      have h₅ := Nat.mul_le_mul_right (2^(2*j-2)) (show 16*j≤16*(j+1) by omega)
      nlinarith
    · have e : j=4 := by omega
      subst j
      decide

lemma rate_power (l s r : ℕ) (hl : 7≤l) (hs : 4*l ≤ s) (hlo : 1≤r)
    (e : ℕ) (he : r<2^(e+1)) (hr : 2^e≤r) :
    (1/Real.sqrt ((r:ℝ)/2+1))^s ≤ (2:ℝ)^(-((e+1)*(s/4) : ℤ)) := by
  have ss : 0 < Real.sqrt ((r:ℝ)/2+1) := Real.sqrt_pos.mpr (by positivity)
  have ss1 : 1 ≤ Real.sqrt ((r:ℝ)/2+1) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    have hh : 0 ≤ (r:ℝ) := by positivity
    nlinarith
  have z : 1 ≤ (r:ℝ) := by exact_mod_cast hlo
  have sq : (1/Real.sqrt ((r:ℝ)/2+1))^4 ≤ (2:ℝ)^(-((e+1 : ℕ) : ℤ)) := by
    have denom : 0 < ((r:ℝ)/2+1)^2 := by positivity
    rw [show (4:ℕ)=2*2 by decide,pow_mul,div_pow,one_pow,Real.sq_sqrt (by positivity),
      div_pow,one_pow,zpow_neg,zpow_natCast,← one_div]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    by_cases hz : e=0
    · subst e
      norm_num
      nlinarith [sq_nonneg ((r:ℝ)-1)]
    by_cases h1 : e=1
    · subst e
      have rz : 2≤(r:ℝ) := by exact_mod_cast hr
      norm_num
      nlinarith [sq_nonneg ((r:ℝ)-2)]
    by_cases h2 : e=2
    · subst e
      have rz : 4≤(r:ℝ) := by exact_mod_cast hr
      norm_num
      nlinarith [sq_nonneg ((r:ℝ)-4)]
    · have er : 3≤e := by omega
      have h8 : (8:ℝ)≤(2:ℝ)^e := ((by norm_num : (8:ℝ)=(2:ℝ)^3).le).trans
        (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) er)
      have hh : (2:ℝ)^e≤(r:ℝ) := by exact_mod_cast hr
      rw [pow_succ]
      nlinarith [sq_nonneg ((r:ℝ)-8)]
  have rate : 0≤1/Real.sqrt ((r:ℝ)/2+1) := by positivity
  have le : 1/Real.sqrt ((r:ℝ)/2+1) ≤ 1 := (div_le_one ss).mpr ss1
  calc
    _ ≤ (1/Real.sqrt ((r:ℝ)/2+1))^(4*(s/4)) := by
      apply pow_le_pow_of_le_one rate le
      omega
    _ ≤ ((2:ℝ)^(-((e+1 : ℕ):ℤ)))^(s/4) := by
      rw [pow_mul]
      gcongr
    _ = _ := by
      rw [← zpow_natCast,← zpow_mul]
      push_cast <;> ring

lemma pattern_count (m e : ℕ) :
    ((univ : Finset (Word m × Word m)).filter (fun p =>
      Disjoint (mask p.1) (mask p.2) ∧ (mask p.1 ∪ mask p.2).card < 2^(e+1))).card ≤
        (2*(m+1))^(2^(e+1)) := by
  let S := ((univ : Finset (Word m × Word m)).filter (fun p =>
    Disjoint (mask p.1) (mask p.2) ∧ (mask p.1∪mask p.2).card < 2^(e+1)))
  let width := 2^(e+1)
  let f (p : S) : Fin width → Option (I m × Bool) := fun j =>
    let U := mask p.val.1 ∪ mask p.val.2
    if h : j.val<U.card then
      let a := (U.orderIsoOfFin rfl ⟨j.val,h⟩).val
      some (a,p.val.1 a)
    else none
  have sets (p : S) (a : I m) :
      a∈mask p.val.1 ∪ mask p.val.2 ↔ ∃ j : Fin width, ∃ b, f p j=some (a,b) := by
    constructor
    · intro h
      let U := mask p.val.1∪mask p.val.2
      let k := (U.orderIsoOfFin rfl).symm ⟨a,h⟩
      have hc := (mem_filter.mp p.2).2.2
      refine ⟨⟨k.val,k.isLt.trans hc⟩,p.val.1 a,?_⟩
      dsimp only [f]
      rw [dite_eq_left k.isLt]
      have ek := (U.orderIsoOfFin rfl).apply_symm_apply ⟨a,h⟩
      exact congrArg (fun x : U => some (x.val,p.val.1 x)) ek
    · rintro ⟨j,b,h⟩
      dsimp only [f] at h
      split at h
      · rename_i hj
        have h' : ((mask p.val.1∪mask p.val.2).orderIsoOfFin rfl ⟨j.val,hj⟩).val = a :=
          congrArg Prod.fst (Option.some.inj h)
        exact h' ▸ ((mask p.val.1∪mask p.val.2).orderIsoOfFin rfl ⟨j.val,hj⟩).2
      · contradiction
  have signs (p : S) (a : I m) (j : Fin width) (b : Bool) (h : f p j=some (a,b)) : p.val.1 a=b := by
    dsimp only [f] at h
    split at h
    · have h' := Option.some.inj h
      have ha := congrArg Prod.fst h'
      exact (congrArg p.val.1 ha).symm.trans (congrArg Prod.snd h')
    · contradiction
  have inj : Function.Injective f := by
    intro p q he
    apply Subtype.ext
    have U (a : I m) : a∈mask p.val.1∪mask p.val.2 ↔ a∈mask q.val.1∪mask q.val.2 := by
      rw [sets,sets,he]
    have left (a : I m) : p.val.1 a=q.val.1 a := by
      by_cases h : a∈ mask p.val.1∪mask p.val.2
      · obtain ⟨j,b,hb⟩ := (sets p a).mp h
        exact (signs p a j b hb).trans (signs q a j b ((congrFun he j).symm.trans hb)).symm
      · have ep : p.val.1 a=false := by
          cases e : p.val.1 a <;> simp [mask,e] at h ⊢
        have eq : q.val.1 a=false := by
          have hh := fun z => h ((U a).mpr z)
          cases e : q.val.1 a <;> simp [mask,e] at hh ⊢
        exact ep.trans eq.symm
    apply Prod.ext (funext left)
    funext a
    have ep : Disjoint (mask p.val.1) (mask p.val.2) := (mem_filter.mp p.2).2.1
    have eq : Disjoint (mask q.val.1) (mask q.val.2) := (mem_filter.mp q.2).2.1
    by_cases h : p.val.1 a=true
    · have hq : q.val.1 a=true := (left a).symm.trans h
      have np : p.val.2 a=false := by
        apply Bool.eq_false_of_not_eq_true
        exact fun h' => disjoint_left.mp ep
          (show a∈mask p.val.1 by simp [mask,h]) (show a∈mask p.val.2 by simp [mask,h'])
      have nq : q.val.2 a=false := by
        apply Bool.eq_false_of_not_eq_true
        exact fun h' => disjoint_left.mp eq
          (show a∈mask q.val.1 by simp [mask,hq]) (show a∈mask q.val.2 by simp [mask,h'])
      exact np.trans nq.symm
    · have hq : q.val.1 a≠true := fun hh => h ((left a).trans hh)
      apply Bool.eq_iff_iff.mpr
      simpa [mask,h,hq] using U a
  have cap := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_option,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool] at cap
  exact cap.trans (Nat.pow_le_pow_left (by omega) _)

def aBit {m : ℕ} (p : Word m × Word m) : Word m := fun i => p.1 i && !(p.2 i)
def bBit {m : ℕ} (p : Word m × Word m) : Word m := fun i => p.2 i && !(p.1 i)

lemma cancel_counts {m : ℕ} (p : Word m × Word m) :
    (mask p.1).card=(mask p.2).card →
    (mask (aBit p)).card=(mask (bBit p)).card ∧
    ∀ u : Finset (I m), (u.filter (fun i => p.1 i)).card=(u.filter (fun i => p.2 i)).card ↔
      (u.filter (fun i => aBit p i)).card=(u.filter (fun i => bBit p i)).card := by
  intro h
  have e := binomial_collision p.1 p.2 h
  have ha : (mask (aBit p)) = univ.filter (fun i => p.1 i=true ∧ p.2 i=false) := by
    ext i
    cases a : p.1 i <;> cases b : p.2 i <;> simp [mask,aBit,a,b]
  have hb : (mask (bBit p)) = univ.filter (fun i => p.1 i=false ∧ p.2 i=true) := by
    ext i
    cases a : p.1 i <;> cases b : p.2 i <;> simp [mask,bBit,a,b]
  refine ⟨by rw [ha,hb]; exact e.1,fun u => ?_⟩
  have q (f : Word m) : u ∩ mask f = u.filter (fun i => f i) := by ext i; simp [mask]
  simpa only [← ha,← hb,q] using e.2 u

set_option maxHeartbeats 2000000 in
lemma witness_rows (m : ℕ) (hm : 64 < m) :
    let s := 16*(m/L m)
    ∃ w : Fin s → Word m, ∀ f g : Word m, f≠g → (mask f).card=(mask g).card →
      ∃ j : Fin s, ((mask (w j)).filter (fun i => f i)).card ≠
        ((mask (w j)).filter (fun i => g i)).card := by
  let s := 16*(m/L m)
  change ∃ w : Fin s → Word m, _
  have dlog : L m ≤ m/L m :=
    (Nat.le_div_iff_mul_le (by simp [L])).mpr ((log_square (L m) (logsize_lower m hm).2).trans (L_lower m (by omega)))
  have hs : 4*L m ≤ s := by dsimp [s]; omega
  let X := (univ : Finset (Word m × Word m)).filter (fun p =>
    p.1≠p.2 ∧ Disjoint (mask p.1) (mask p.2) ∧ (mask p.1).card=(mask p.2).card)
  let event (p : Word m × Word m) (w : Fin s → Word m) : Prop :=
    ∀ j : Fin s, ((mask (w j)).filter (fun i => p.1 i)).card =
      ((mask (w j)).filter (fun i => p.2 i)).card
  have estimate (p : Word m × Word m) (hp : p∈X) :
      mean (fun w : Fin s → Word m => ind (event p w)) ≤
        (1/Real.sqrt ((dist p.1 p.2:ℝ)/2+1))^s := by
    let P (w : Word m) := ((mask w).filter (fun i => p.1 i)).card =
      ((mask w).filter (fun i => p.2 i)).card
    have e : mean (fun w : Fin s → Word m => ind (event p w)) =
        (mean (fun w : Word m => ind (P w)))^s := mean_all s P
    rw [e]
    have h := one_pair_rate p.1 p.2 _ le_rfl (mem_filter.mp hp).2.2.2
    apply pow_le_pow_left₀ (mean_nonneg (fun _ => by unfold ind; split <;> norm_num))
    exact h
  have dist_union (p : Word m × Word m) (hp : p∈X) :
      dist p.1 p.2 = (mask p.1 ∪ mask p.2).card := by
    unfold dist
    congr 1
    ext i
    have dis := (mem_filter.mp hp).2.2.1
    by_cases impossible : p.1 i=true ∧ p.2 i=true
    · exact False.elim (disjoint_left.mp dis
        (show i∈mask p.1 by simp [mask,impossible.1])
        (show i∈mask p.2 by simp [mask,impossible.2]))
    · cases h : p.1 i <;> cases h' : p.2 i <;> simp [mask,h,h'] at impossible ⊢
  have dist_pos (p : Word m × Word m) (hp : p∈X) : 1≤dist p.1 p.2 := by
    obtain ⟨i,hi⟩ : ∃ i : I m, p.1 i≠p.2 i := by
      by_contra! h
      exact (mem_filter.mp hp).2.1 (funext h)
    exact card_pos.mpr ⟨i,by simp [hi]⟩
  let g (p : Word m × Word m) := Nat.log2 (dist p.1 p.2)
  let E := X.image g
  have subsetLevels : E ⊆ range (L m) := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    apply mem_range.mpr
    have d : dist p.1 p.2 ≤ m := by
      unfold dist
      exact (card_le_card (filter_subset _ _)).trans_eq (by simp)
    unfold g L
    simpa only [Nat.log2_eq_log_two] using Nat.lt_succ_of_le (Nat.log_mono_right d (b := 2))
  have lev (e : ℕ) (he : e∈E) : (∑ p ∈ X.filter (fun p => g p=e),
      mean (fun w : Fin s → Word m => ind (event p w))) ≤ (1:ℝ)/(4*(L m)) := by
    let Q := X.filter (fun p => g p=e)
    let u : ℝ := (2:ℝ)^(-((e+1)*(s/4) : ℤ))
    have eb : e < L m := mem_range.mp (subsetLevels he)
    have cQ : Q.card ≤ (2:ℕ)^(2*m) := by
      have h := card_le_card (subset_univ Q)
      simpa [Fintype.card_prod,Fintype.card_fun,← pow_add,two_mul] using h
    have cQ' : Q.card ≤ (2*(m+1))^(2^(e+1)) := by
      apply (card_le_card (t := (univ : Finset (Word m × Word m)).filter (fun p =>
        Disjoint (mask p.1) (mask p.2) ∧ (mask p.1∪mask p.2).card < 2^(e+1))) ?_).trans (pattern_count m e)
      intro p hp
      obtain ⟨hx,hg⟩ := mem_filter.mp hp
      have h := L_upper (dist p.1 p.2)
      change g p=e at hg
      have h' : dist p.1 p.2 < 2^(g p+1) := h
      rw [hg,dist_union p hx] at h'
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.2.1,h'⟩
    have qrate (p : Word m × Word m) (hp : p∈Q) :
        mean (fun w : Fin s → Word m => ind (event p w)) ≤ u := by
      have hh := (mem_filter.mp hp).1
      have ee : g p=e := (mem_filter.mp hp).2
      have a : dist p.1 p.2 < 2^(e+1) := ee ▸ L_upper (dist p.1 p.2)
      have b : 2^e ≤ dist p.1 p.2 := by
        have h := L_lower (dist p.1 p.2) (dist_pos p hh)
        simpa [L,g] using ee ▸ h
      exact (estimate p hh).trans (rate_power _ _ _ (logsize_lower m hm).2 hs (dist_pos p hh) _ a b)
    have ismall : (Q.card : ℝ)*u ≤ 1/(4*(L m)) := by
      let l := L m
      let q := s/4
      have hl : 7≤l := (logsize_lower m hm).2
      have qp : 12≤q := by
        dsimp [q,s]
        omega
      have smallR : (Q.card:ℝ) ≤ (2:ℝ)^(min (2*m) ((l+1)*2^(e+1))) := by
        have a₁ : Q.card ≤ 2^(2*m) := cQ
        have a₂ : Q.card ≤ 2^((l+1)*2^(e+1)) := by
          apply cQ'.trans
          rw [pow_mul]
          apply Nat.pow_le_pow_left
          rw [pow_succ]
          have z : m+1≤2^l := L_upper m
          omega
        have h : Q.card ≤ 2^(min (2*m) ((l+1)*2^(e+1))) := by
          by_cases z : 2*m≤(l+1)*2^(e+1)
          · simpa [min_eq_left z] using a₁
          · simpa [min_eq_right (le_of_not_ge z)] using a₂
        exact_mod_cast h
      have sufficient : min (2*m) ((l+1)*2^(e+1)) + l ≤ (e+1)*q := by
        have qeq : q=4*(m/l) := by dsimp [q,s,l]; omega
        have ld : 0<l := by omega
        have eq : (m/l)*l+m%l=m := by simpa [Nat.mul_comm] using Nat.div_add_mod m l
        have mod := Nat.mod_lt m ld
        have db : l ≤ m/l := dlog
        let j := e+1
        have jp : 1≤j := by dsimp [j]; omega
        by_cases large : l+2≤2*j
        · have p : 2*(l+2)*(m/l) ≤ (e+1)*(4*(m/l)) := by
            have zz : 2*(l+2)≤4*(e+1) := by dsimp [j] at large; omega
            simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_right (m/l) zz
          have cap : min (2*m) ((l+1)*2^(e+1))≤2*m := Nat.min_le_left _ _
          rw [qeq]
          nlinarith
        · have small : 2*j≤l+1 := by omega
          have cap : min (2*m) ((l+1)*2^(e+1)) ≤ (l+1)*2^(e+1) := Nat.min_le_right _ _
          by_cases near : l=7 ∧ j=4
          · have hcap : (l+1)*2^j+l ≤ j*(4*(m/l)) := by
              rw [near.1,near.2]
              norm_num
              have cc : 9 ≤ m/7 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
              omega
            rw [qeq]
            exact (Nat.add_le_add_right cap _).trans hcap
          have h : l*((l+1)*2^j+l)+4*j*(l-1) ≤ 4*j*2^(l-1) := by
            by_cases e : 2*j≤l
            · exact band_arithmetic l j hl jp e
            · have lEq : l=2*j-1 := by omega
              have isj : 5≤j := by omega
              have zz := odd_band_arithmetic j isj
              have z : 2*j-1+1=2*j := Nat.sub_add_cancel (by omega)
              have z' : (2*j-1)-1=2*j-2 := by omega
              rw [lEq,z,z']
              rw [z'] at zz
              exact zz
          have hmono := Nat.mul_le_mul_left (4*j) (L_lower m (by omega))
          change 4*j*2^(l-1) ≤ 4*j*m at hmono
          have ml : m%l≤l-1 := by omega
          have rr : 4*j*(m%l) ≤ 4*j*(l-1) := Nat.mul_le_mul_left _ ml
          rw [qeq]
          have need : l*((l+1)*2^j+l) ≤ l*(j*(4*(m/l))) := by
            calc
              _ ≤ l*((l+1)*2^j+l)+(4*j*(l-1)-4*j*(m%l)) := Nat.le_add_right _ _
              _ ≤ _ := by
                have h' := h.trans hmono
                have e' : 4*j*m = (4*j)*((m/l)*l)+(4*j)*(m%l) := by rw [← mul_add,eq]
                rw [e'] at h'
                have e'' : (4*j)*((m/l)*l) = l*(j*(4*(m/l))) := by ring
                rw [e''] at h'
                omega
          have hneed : (l+1)*2^j+l ≤ j*(4*(m/l)) := Nat.le_of_mul_le_mul_left need ld
          exact (Nat.add_le_add_right cap _).trans hneed
      have p : (2:ℝ)^l ≥ (4:ℝ)*l := by
        have hnn : 4*l ≤ 2^l := by
          have ll : l*l≤2^(l-1) := log_square l hl
          have hh : 4*l≤l*l := by nlinarith
          exact hh.trans (ll.trans (Nat.pow_le_pow_right (by decide) (by omega)))
        exact_mod_cast hnn
      let c := min (2*m) ((l+1)*2^(e+1))
      have d : (2:ℝ)^(c+l) ≤ (2:ℝ)^((e+1)*q) :=
        pow_le_pow_right₀ (by norm_num) sufficient
      have u_eq : u=1/(2:ℝ)^((e+1)*q) := by
        change (2:ℝ)^(-((e+1)*q : ℤ))=_
        rw [← Nat.cast_add_one,← Nat.cast_mul,zpow_neg,zpow_natCast,one_div]
      rw [u_eq,mul_one_div]
      have lpos : 0 < (4:ℝ)*l := by positivity
      apply (div_le_div_iff₀ (by positivity) lpos).mpr
      calc
        (Q.card:ℝ)*(4*l) ≤ (2:ℝ)^c*(2:ℝ)^l := by gcongr
        _ = _ := by rw [← pow_add]
        _ ≤ (2:ℝ)^((e+1)*q) := d
        _ = _ := by rw [one_mul]
    calc
      _ ≤ ∑ p ∈ Q,u := sum_le_sum qrate
      _ = (Q.card : ℝ)*u := by simp [nsmul_eq_mul]
      _ ≤ _ := ismall
  have badMass : mean (fun w : Fin s → Word m => ind (∃ p∈X,event p w)) < 1 := by
    apply (mean_union X event).trans_lt
    have fold := sum_fiberwise_of_maps_to (g := g) (s := X) (t := E)
      (fun i hi => mem_image_of_mem _ hi) (fun p => mean (fun w : Fin s → Word m => ind (event p w)))
    rw [← fold]
    calc
      _ ≤ ∑ e ∈ E, (1/(4*(L m)) : ℝ) := sum_le_sum lev
      _ ≤ (1/4 : ℝ) := by
        have hc : E.card≤L m := (card_le_card subsetLevels).trans_eq (card_range _)
        have l : 0 < (L m:ℝ) := by exact_mod_cast (show 0<L m by simp [L])
        simp only [sum_const,nsmul_eq_mul,mul_one_div]
        apply (div_le_iff₀ (by positivity)).mpr
        have h : (E.card:ℝ)≤L m := by exact_mod_cast hc
        linarith
      _ < _ := by norm_num
  obtain ⟨w,h⟩ := exists_mean_lt _ badMass
  refine ⟨w,fun f g ne same => ?_⟩
  have hh := cancel_counts (f,g) same
  let a := aBit (f,g)
  let b := bBit (f,g)
  have ab : a≠b := by
    intro e
    apply ne
    funext i
    have eq := congrFun e i
    cases h₁ : f i <;> cases h₂ : g i <;> simp [a,b,aBit,bBit,h₁,h₂] at eq ⊢
  have dis : Disjoint (mask a) (mask b) := disjoint_left.mpr (fun i h h' => by
    cases aa : f i <;> cases bb : g i <;> simp [mask,a,b,aBit,bBit,aa,bb] at h h')
  have mem : (a,b)∈X := mem_filter.mpr ⟨mem_univ _,ab,dis,hh.1⟩
  by_contra! no
  exact h ⟨(a,b),mem,fun j => (hh.2 (mask (w j))).mp (no j)⟩

set_option maxHeartbeats 1500000 in
lemma bank (m : ℕ) :
    ∃ rect : Fin (64*m) → Rect m,
      ∀ p q : Equiv.Perm (I m), (∀ j, hit p (rect j)=hit q (rect j)) → p=q := by
  by_cases hsmall : m≤64
  · let found (i j : I m) : Fin (64*m) := ⟨i.val*m+j.val,by
      have hi := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.isLt)
      have hm := Nat.mul_le_mul_right m hsmall
      rw [Nat.succ_mul] at hi
      omega⟩
    have inj (i j a b : I m) (h : found i j=found a b) : i=a ∧ j=b := by
      have e : i.val*m+j.val=a.val*m+b.val := congrArg Fin.val h
      have ep := congrArg (fun n : ℕ => n%m) e
      simp only [Nat.mul_comm _ m,Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt b.isLt] at ep
      have ee : j=b := Fin.ext ep
      subst b
      have eq : i.val*m=a.val*m := Nat.add_right_cancel e
      have hn : 0 < m := by have := i.isLt; omega
      exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_right hn eq),rfl⟩
    let rect (k : Fin (64*m)) : Rect m :=
      if h : ∃ p : I m × I m, found p.1 p.2 = k then ({h.choose.1},{h.choose.2}) else (∅,∅)
    refine ⟨rect,fun p q h => ?_⟩
    apply Equiv.ext
    intro i
    let j := p i
    have hx : ∃ p : I m × I m, found p.1 p.2=found i j := ⟨(i,j),rfl⟩
    have eq := inj _ _ _ _ hx.choose_spec
    have rectE : rect (found i j)=({i},{j}) := by
      simp [rect,hx,eq.1,eq.2]
    have eqH := h (found i j)
    rw [rectE] at eqH
    by_contra no
    have e : q i ≠ p i := fun e => no e.symm
    have hp : hit p ({i},{j}) = 1 := by
      have e : ({i} : Finset (I m)).filter (fun a => p a∈({j}:Finset (I m))) = {i} := by
        ext a
        simp only [mem_filter,mem_singleton]
        exact ⟨And.left,fun h => ⟨h,by rw [h]⟩⟩
      unfold hit
      have h := congrArg card e
      simpa using h
    have hq : hit q ({i},{j}) = 0 := by
      have k : ({i} : Finset (I m)).filter (fun a => q a ∈ ({j} : Finset (I m))) = ∅ := by
        ext a
        simp only [mem_filter,mem_singleton,notMem_empty,iff_false]
        rintro ⟨rfl,he⟩
        exact e he
      unfold hit
      convert! congrArg card k
    rw [hp,hq] at eqH
    omega
  · have hm : 64 < m := by omega
    let a := 4*L m
    let s := 16*(m/L m)
    have lpos : 0<L m := by simp [L]
    have rough (l : ℕ) (hl : 6≤l) : 4*l≤2^(l-1) := by
      induction l with
      | zero => omega
      | succ l ih =>
        by_cases h : 6≤l
        · have h₁ := ih h
          have e : l+1-1=(l-1)+1 := by omega
          rw [e,pow_succ]
          omega
        · have e : l=5 := by omega
          subst l
          decide
    have lmin : 6≤L m := by
      by_contra! h
      have p := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show L m ≤ 5 by omega)
      have h' := L_upper m
      norm_num at p
      omega
    have lm : 4*L m ≤ m := (rough _ lmin).trans (L_lower m (by omega))
    have bankSize : a*s ≤ 64*m := by
      have h := Nat.div_mul_le_self m (L m)
      dsimp [a,s]
      calc
        _ = 64*((m/L m)*L m) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h
    have codeExists : ∃ β : Fin a → Word m,
        ∀ i j : I m, i≠j → ∃ k, β k i≠β k j := by
      let B : Finset (I m × I m) := univ.filter (fun p => p.1≠p.2)
      have h (p : I m × I m) (hp : p∈B) :
          mean (fun β : Fin a → Word m => ind (∀ k, β k p.1=β k p.2)) = (1/2 : ℝ)^a := by
        have q := mean_all a (fun f : Word m => f p.1=f p.2)
        rw [failed_bit_rate p.1 p.2 (mem_filter.mp hp).2] at q
        exact q
      have bound := mean_union B (fun (p : I m × I m) (β : Fin a → Word m) => ∀ k, β k p.1=β k p.2)
      have hsum : (∑ i ∈ B,mean (fun β : Fin a → Word m => ind (∀ k, β k i.1=β k i.2))) =
          (B.card : ℝ)*(1/2 : ℝ)^a := by
        calc
          _ = ∑ i ∈ B,(1/2 : ℝ)^a := sum_congr rfl (fun i hi => h i hi)
          _ = _ := by simp [nsmul_eq_mul]
      rw [hsum] at bound
      have bc : (B.card:ℝ) ≤ (m:ℝ)^2 := by
        exact_mod_cast (show B.card ≤ m^2 from (card_le_card (subset_univ B)).trans_eq (by simp [pow_two]))
      have p1 : (m : ℝ)^2 < (2 : ℝ)^(2*L m) := by
        rw [mul_comm,pow_mul]
        have e : (m:ℝ)<(2:ℝ)^L m := by exact_mod_cast L_upper m
        nlinarith [mul_pos (show 0<(2 : ℝ)^L m-(m:ℝ) by linarith)
          (show 0<(2 : ℝ)^L m+(m:ℝ) by positivity)]
      have p2 : (2 : ℝ)^(2*L m)≤(2:ℝ)^a := by
        exact pow_le_pow_right₀ (by norm_num) (by dsimp [a]; omega)
      have small : (B.card : ℝ)*(1/2 : ℝ)^a < 1 := by
        rw [div_pow,one_pow,mul_one_div,div_lt_one (by positivity)]
        exact bc.trans_lt (p1.trans_le p2)
      obtain ⟨β,hβ⟩ := exists_mean_lt _ (bound.trans_lt small)
      refine ⟨β,fun i j hij => ?_⟩
      by_contra! none
      exact hβ ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hij⟩,none⟩
    obtain ⟨β,hβ⟩ := codeExists
    have arg (p q : Equiv.Perm (I m)) (hp : p≠q) :
        ∃ k : Fin a, (fun i => β k (p i)) ≠ (fun i => β k (q i)) := by
      by_contra! none
      apply hp
      apply Equiv.ext
      intro i
      by_contra h
      obtain ⟨k,hk⟩ := hβ (p i) (q i) h
      exact hk (congrFun (none k) i)
    let B (k : Fin a) := mask (β k)
    obtain ⟨w,hw⟩ := witness_rows m hm
    let e : Fin a × Fin s ↪ Fin (64*m) :=
      finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb bankSize)
    let rect (j : Fin (64*m)) : Rect m :=
      if h : ∃ p : Fin a × Fin s,e p=j then (mask (w h.choose.2),B h.choose.1) else (∅,∅)
    refine ⟨rect,fun p q eq => ?_⟩
    by_contra ne
    obtain ⟨k,hk⟩ := arg p q ne
    let f : Word m := fun i => β k (p i)
    let g : Word m := fun i => β k (q i)
    have hsame : (mask f).card=(mask g).card := by
      simpa [mask,f,g] using (matchCode p (β k) true).trans (matchCode q (β k) true).symm
    obtain ⟨j,hj⟩ := hw f g hk hsame
    have h : ∃ u : Fin a × Fin s,e u=e (k,j) := ⟨(k,j),rfl⟩
    have ee : h.choose = (k,j) := e.injective h.choose_spec
    have he : rect (e (k,j))=(mask (w j),B k) := by
      dsimp only [rect]
      rw [dite_eq_left h,ee]
    have rr := eq (e (k,j))
    rw [he] at rr
    exact hj (by simpa [hit,B,mask,f,g] using rr)

end PEqualNP.Outside.L_lib_1883_aux

theorem PEqualNP.Outside.L_lib_1883 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m : Nat),
  let I := Fin m
  let Hidden := (Equiv.Perm I) × (I → Bool)
  let Probe := (I → Fin 4) × (I → Fin 4)
  let fits := fun (a : Fin 4) (v : Bool) => a = 3 ∨ a = (if v then 1 else 2)
  let ans := fun (x : Hidden) (p : Probe) =>
    (Finset.univ.filter (fun s : I → Bool => ∀ i,
      fits (p.1 i) (s i) ∧ fits (p.2 (x.1 i)) (if x.2 i then !(s i) else s i))).card
  let calibration := fun (x : Hidden) (i : I) =>
    ans x ((fun k => if k = i then 1 else 3), (fun _ => 1))
  ∃ rect : Fin (64*m) → Finset I × Finset I,
    ∃ decode : (I → Nat) → (Fin (64*m) → Nat) → Hidden,
      ∀ x : Hidden,
        let a := calibration x
        let second := fun j : Fin (64*m) =>
          ans x ((fun i => if i ∈ (rect j).1 then (if a i = 0 then 2 else 1) else 3),
                 (fun k => if k ∈ (rect j).2 then 1 else 3))
        decode a second = x := by
  intro m I Hidden Probe fits ans calibration
  obtain ⟨rect, hr⟩ := PEqualNP.Outside.L_lib_1883_aux.bank m
  obtain ⟨decoder,hd⟩ := PEqualNP.Outside.L_lib_1883_aux.recover_from_rects m rect hr
  have ea (x : Hidden) (p : Probe) : ans x p = PEqualNP.Outside.L_lib_1883_aux.answer x p := by
    unfold ans PEqualNP.Outside.L_lib_1883_aux.answer
    apply congrArg Finset.card
    ext f
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    have he (a : Fin 4) (v : Bool) : fits a v ↔ PEqualNP.Outside.L_lib_1883_aux.fits a v := by
      cases v <;> simp [fits,PEqualNP.Outside.L_lib_1883_aux.fits]
    constructor <;> intro h i
    · have hi := h i
      cases hz : x.2 i <;> simpa only [hz,Bool.false_eq_true,ite_false,ite_true,he] using hi
    · have hi := h i
      cases hz : x.2 i <;> simpa only [hz,Bool.false_eq_true,ite_false,ite_true,he] using hi
  have ec (x : Hidden) : calibration x = PEqualNP.Outside.L_lib_1883_aux.calibrate x := by
    funext i
    unfold calibration PEqualNP.Outside.L_lib_1883_aux.calibrate
    rw [ea]
    apply congrArg (PEqualNP.Outside.L_lib_1883_aux.answer x)
    apply Prod.ext
    · funext k
      by_cases e : k=i <;> simp [e]
    · rfl
  refine ⟨rect,decoder,?_⟩
  intro x a second
  have er : second = fun j => PEqualNP.Outside.L_lib_1883_aux.second x (rect j) := by
    funext j
    unfold second PEqualNP.Outside.L_lib_1883_aux.second
    rw [ea]
    apply congrArg (PEqualNP.Outside.L_lib_1883_aux.answer x)
    apply Prod.ext
    · funext i
      have q : a i = PEqualNP.Outside.L_lib_1883_aux.calibrate x i := congrFun (ec x) i
      by_cases h : i ∈ (rect j).1
      · by_cases h' : PEqualNP.Outside.L_lib_1883_aux.calibrate x i=0
        · have he : a i=0 := q.trans h'
          simp [h,h',he]
        · have he : a i≠0 := fun h => h' (q.symm.trans h)
          simp [h,h',he]
      · simp [h]
    · funext i
      by_cases h : i∈(rect j).2 <;> simp [h]
  rw [er,show a=PEqualNP.Outside.L_lib_1883_aux.calibrate x from ec x]
  exact hd x
