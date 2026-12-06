import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3249_aux

open Finset BigOperators
open Classical
noncomputable section

abbrev Arr (I G R : Type*) := (I → G) → R

variable {I G R : Type*} [Fintype I] [Fintype G] [CommRing R]

def tensorMap (K : I → G → G → R) (f : Arr I G R) (x : I → G) : R :=
  ∑ y : I → G, (∏ i, K i (x i) (y i)) * f y

lemma tensor_comp (K L : I → G → G → R) (f : Arr I G R) :
    tensorMap K (tensorMap L f) = tensorMap
      (fun i a b => ∑ c : G, K i a c * L i c b) f := by
  funext x
  unfold tensorMap
  simp only [Finset.mul_sum,←mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [←Finset.sum_mul]
  congr 1
  simp only [←Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i c => K i (x i) c * L i c (z i)).symm

def delta (a b : G) : R := if a=b then 1 else 0
def avoid (a b : G) : R := 1 - delta a b
def companion (a b : G) : R := 1 - ((Fintype.card G : R)-1) * delta a b

lemma sum_delta_left (a : G) (K : G → R) : (∑ b, delta a b * K b) = K a := by
  unfold delta
  rw [Finset.sum_eq_single_of_mem a (mem_univ _)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]

lemma sum_delta_right (a : G) (K : G → R) : (∑ b, K b * delta b a) = K a := by
  simp only [mul_comm (K _) (delta _ _)]
  have h (b : G) : (delta b a : R) = delta a b := by
    simp [delta,eq_comm]
  simp only [h]
  exact sum_delta_left a K

lemma delta_full (x y : I → G) : (∏ i, delta (x i) (y i) : R) = delta x y := by
  by_cases e : x=y
  · subst y
    simp [delta]
  · obtain ⟨i,h⟩ : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact e (funext hn)
    rw [show delta x y = (0:R) by simp [delta,e]]
    exact Finset.prod_eq_zero (mem_univ i) (by simp [delta,h])

lemma tensor_delta (f : Arr I G R) :
    tensorMap (fun _ => delta) f = f := by
  funext x
  unfold tensorMap
  simp only [delta_full]
  exact sum_delta_left x f

lemma sum_companion_avoid (a b : G) :
    (∑ c : G, (companion a c : R) * avoid c b) = ((Fintype.card G : R)-1)*delta a b := by
  let q : R := Fintype.card G
  have h (c : G) :
      (companion a c : R) * avoid c b =
      (1 - delta c b) - (q-1) * (delta a c * ((1:R)-delta c b)) := by
    unfold companion avoid
    dsimp [q]
    ring
  simp only [h,Finset.sum_sub_distrib,←Finset.mul_sum]
  rw [sum_delta_left]
  have h₁ : (∑ c : G, (1:R)) = q := by simp [q]
  have h₂ : (∑ c : G, (delta c b : R)) = 1 := by
    simpa only [one_mul] using (sum_delta_right b (fun _ : G => (1:R)))
  rw [h₁,h₂]
  ring

def allAvoid (f : Arr I G R) := tensorMap (fun _ => avoid) f
def allCompanion (f : Arr I G R) := tensorMap (fun _ => companion) f

theorem companion_product (f : Arr I G R) :
    allCompanion (allAvoid f) = (((Fintype.card G : R)-1) ^ Fintype.card I) • f := by
  unfold allCompanion allAvoid
  rw [tensor_comp]
  funext x
  unfold tensorMap
  simp only [sum_companion_avoid,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    delta_full,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
  simp only [mul_assoc]
  rw [←Finset.mul_sum,sum_delta_left]

theorem annihilated (f : Arr I G R) (h : allAvoid f = 0) :
    ∀ x, (((Fintype.card G : R)-1) ^ Fintype.card I)*f x = 0 := by
  have e := companion_product (I:=I) f
  rw [h] at e
  have z : allCompanion (0 : Arr I G R) = 0 := by
    funext v
    simp [allCompanion,tensorMap]
  rw [z] at e
  intro x
  exact (congrFun e x).symm

def away (S : Finset I) (f : Arr I G R) :=
  tensorMap (fun i => if i∈S then avoid else delta) f

def accum (i : I) (f : Arr I G R) (x : I → G) : R :=
  ∑ g : G, f (Function.update x i g)

def transfer (i : I) (f : Arr I G R) : Arr I G R := accum i f - f

lemma away_empty (f : Arr I G R) : away ∅ f = f := by
  simpa [away] using tensor_delta f

lemma away_univ (f : Arr I G R) : away univ f = allAvoid f := by
  simp [away,allAvoid]

lemma away_single (i : I) (f : Arr I G R) : away {i} f = transfer i f := by
  funext x
  unfold away tensorMap
  let row := fun y : I → G => (∏ j, (if j ∈ ({i} : Finset I) then avoid else delta) (x j) (y j)) * f y
  let U : Finset (I → G) := univ.image (Function.update x i)
  have hn (y : I → G) (hy : y ∉ U) : row y = 0 := by
    obtain ⟨j,hj,neq⟩ : ∃ j, j≠i ∧ x j ≠ y j := by
      by_contra! s
      apply hy
      refine mem_image.mpr ⟨y i,mem_univ _,?_⟩
      funext j
      by_cases hj : j=i
      · subst j; simp
      · simpa [Function.update_of_ne hj] using s j hj
    have hz : (if j ∈ ({i} : Finset I) then avoid else delta) (x j) (y j) = (0:R) := by
      simp [hj,delta,neq]
    change (∏ j, (if j ∈ ({i} : Finset I) then avoid else delta) (x j) (y j)) * f y = 0
    rw [Finset.prod_eq_zero (mem_univ j) hz,zero_mul]
  change (∑ y, row y) = _
  rw [← Finset.sum_subset (subset_univ U) (fun y _ hy => hn y hy)]
  have upd : Function.Injective (Function.update x i) := by
    intro a b h
    simpa only [Function.update_self] using congrFun h i
  unfold U
  rw [Finset.sum_image (fun _ _ _ _ h => upd h)]
  have hrow (g : G) : row (Function.update x i g) = ((1:R)-delta (x i) g) * f (Function.update x i g) := by
    unfold row
    rw [Finset.prod_eq_single_of_mem i (mem_univ _)]
    · simp [avoid]
    · intro j _ ne
      simp [Function.update_of_ne ne,ne,delta]
  simp only [hrow,sub_mul,one_mul,Finset.sum_sub_distrib,transfer,Pi.sub_apply,accum]
  rw [sum_delta_left,Function.update_eq_self]

lemma away_insert {i : I} {S : Finset I} (hi : i∉S) (f : Arr I G R) :
    away (insert i S) f = transfer i (away S f) := by
  rw [←away_single]
  unfold away
  rw [tensor_comp]
  congr 1
  funext j a b
  by_cases eq : j=i
  · subst j
    simp only [mem_singleton,mem_insert,hi,eq_self_iff_true,true_or,ite_true,ite_false]
    exact (sum_delta_right b (avoid a)).symm
  · by_cases h : j∈S
    · simp only [mem_singleton,mem_insert,eq,h,Or.inr,or_true,ite_false,ite_true]
      exact (sum_delta_left a fun c => avoid c b).symm
    · simp only [mem_singleton,mem_insert,eq,h,or_false,ite_false]
      exact (sum_delta_left a fun c => delta c b).symm

end
end PEqualNP.Outside.L_lib_3249_aux

namespace PEqualNP.Outside.L_lib_3249_aux

open Finset BigOperators
open Classical
noncomputable section

variable {G R I : Type*} [Group G] [Fintype G] [CommRing R]

def translate (g : G) (x : I → G) : I → G := fun i => g * x i

def translateEquiv (g : G) : Equiv.Perm (I → G) where
  toFun := translate g
  invFun := translate g⁻¹
  left_inv x := by funext i; simp [translate]
  right_inv x := by funext i; simp [translate]

@[simp] lemma translateEquiv_apply (g : G) (x : I → G) :
    translateEquiv g x = translate g x := rfl

def Invariant (f : Arr I G R) : Prop := ∀ g x, f (translate g x) = f x

def canon {n : ℕ} (x : Fin n → G) : Fin (n+1) → G := Fin.cons 1 x

def normalize {n : ℕ} (x : Fin (n+1) → G) : Fin n → G :=
  fun i => (x 0)⁻¹ * x i.succ

@[simp] lemma normalize_canon {n : ℕ} (x : Fin n → G) : normalize (canon x) = x := by
  funext i
  simp [normalize,canon]

@[simp] lemma normalize_translate {n : ℕ} (x : Fin (n+1) → G) (g : G) :
    normalize (translate g x) = normalize x := by
  funext i
  simp [normalize,translate,mul_assoc]

lemma translate_canon_normalize {n : ℕ} (x : Fin (n+1) → G) :
    translate (x 0) (canon (normalize x)) = x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [canon,translate]
  · simp [canon,translate,normalize]

def normalizeLift {n : ℕ} (f : Arr (Fin n) G R) : Arr (Fin (n+1)) G R := f ∘ normalize

def normalizeEquiv (n : ℕ) : Arr (Fin n) G R ≃ {f : Arr (Fin (n+1)) G R // Invariant f} where
  toFun f := ⟨normalizeLift f,by intro g x; change f (normalize (translate g x)) = _; simp [normalizeLift]⟩
  invFun f := f.val ∘ canon
  left_inv f := by funext x; simp [normalizeLift]
  right_inv f := by
    apply Subtype.ext
    funext x
    change f.val (canon (normalize x)) = f.val x
    rw [← f.property (x 0) (canon (normalize x)),translate_canon_normalize]

def inflateEquiv (n : ℕ) : G × (Fin n → G) ≃ (Fin (n+1) → G) where
  toFun z := translate z.1⁻¹ (canon z.2)
  invFun x := ((x 0)⁻¹,normalize x)
  left_inv z := by
    apply Prod.ext
    · simp [translate,canon]
    · simp
  right_inv x := by simpa only [inv_inv] using translate_canon_normalize x

@[simp] lemma normalize_inflate {n : ℕ} (z : G × (Fin n → G)) :
    normalize (inflateEquiv n z) = z.2 := by
  change normalize (translate z.1⁻¹ (canon z.2)) = _
  simp

def entry {n : ℕ} (x y : Fin n → G) : ℕ :=
  (univ.filter fun g : G => g≠1 ∧ ∀ i, g*x i ≠ y i).card

lemma differ_inflate {n : ℕ} (x y : Fin n → G) (g : G) :
    (∀ i, canon x i ≠ inflateEquiv n (g,y) i) ↔ g≠1 ∧ ∀ i, g*x i ≠ y i := by
  have hs (i : Fin n) : (x i ≠ g⁻¹*y i) ↔ g*x i ≠ y i := by
    have hyp : x i = g⁻¹*y i ↔ g*x i = y i := by
      constructor
      · rintro h; rw [h]; simp [mul_assoc]
      · intro h; rw [←h]; simp
    exact not_congr hyp
  rw [Fin.forall_fin_succ]
  change (1 ≠ g⁻¹*1 ∧ ∀ i, x i ≠ g⁻¹*y i) ↔ _
  rw [mul_one]
  exact and_congr (ne_comm.trans (not_congr inv_eq_one)) (forall_congr' hs)

lemma avoid_full [Fintype I] (x y : I → G) :
    (∏ i, (avoid (x i) (y i) : R)) = if ∀ i, x i ≠ y i then 1 else 0 := by
  by_cases h : ∀ i, x i ≠ y i
  · simp [h,avoid,delta]
  · push Not at h
    obtain ⟨i,hit⟩ := h
    rw [if_neg (fun e => e i hit)]
    exact Finset.prod_eq_zero (mem_univ i) (by simp [avoid,delta,hit])

theorem alignment_eq {n : ℕ} (f : Arr (Fin n) G R) (x : Fin n → G) :
    allAvoid (normalizeLift f) (canon x) =
      ∑ y : Fin n → G, (entry x y : R)*f y := by
  letI : DecidableEq (Fin (n+1)) := Classical.decEq _
  unfold allAvoid tensorMap
  let row := fun y : Fin (n+1) → G => (∏ i, avoid (canon x i) (y i))*normalizeLift f y
  change ∑ y, row y = _
  rw [←Equiv.sum_comp (inflateEquiv n) row, Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro y _
  have he (g : G) : row (inflateEquiv n (g,y)) =
      (if g ≠ 1 ∧ ∀ i, g*x i ≠ y i then 1 else 0) * f y := by
    simp only [row,normalizeLift,Function.comp_apply,normalize_inflate,avoid_full,differ_inflate]
  simp only [he]
  rw [←Finset.sum_mul]
  apply congrArg (fun a : R => a*f y)
  rw [←Finset.sum_filter]
  simp [entry]

lemma avoid_translate (g a b : G) : (avoid (g*a) (g*b) : R) = avoid a b := by
  simp [avoid,delta,mul_left_cancel_iff]

theorem invariant_allAvoid [Fintype I] {f : Arr I G R} (h : Invariant f) : Invariant (allAvoid f) := by
  intro g x
  unfold allAvoid tensorMap
  rw [← Equiv.sum_comp (translateEquiv g)]
  apply sum_congr rfl
  intro y _
  simp only [translateEquiv_apply]
  rw [h g y]
  change ((∏ i, avoid (g * x i) (g * y i)) * f y) = _
  simp only [avoid_translate]

end
end PEqualNP.Outside.L_lib_3249_aux

namespace PEqualNP.Outside.L_lib_3249_aux

open Finset BigOperators
open Classical
noncomputable section

variable {I G R : Type*} [Fintype I] [Group G] [Fintype G] [CommRing R]

def accumLinear (i : I) : Arr I G R →ₗ[R] Arr I G R where
  toFun := accum i
  map_add' f g := by
    funext x
    simp only [accum,Pi.add_apply,Finset.sum_add_distrib]
  map_smul' a f := by
    funext x
    simp only [accum,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]

def tensorLinear (K : I → G → G → R) : Arr I G R →ₗ[R] Arr I G R where
  toFun := tensorMap K
  map_add' f g := by
    funext x
    simp only [tensorMap,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a f := by
    funext x
    simp only [tensorMap,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply sum_congr rfl
    intro y _
    rw [mul_left_comm]

def awayLinear (S : Finset I) : Arr I G R →ₗ[R] Arr I G R :=
  tensorLinear (fun i => if i∈S then avoid else delta)

@[simp] lemma accum_zero (i : I) : accum i (0 : Arr I G R) = 0 :=
  (accumLinear i).map_zero

lemma accum_add (i : I) (f g : Arr I G R) : accum i (f+g) = accum i f+accum i g :=
  (accumLinear i).map_add _ _

lemma accum_sub (i : I) (f g : Arr I G R) : accum i (f-g) = accum i f-accum i g := by
  funext x
  simp only [accum,Pi.sub_apply,Finset.sum_sub_distrib]

lemma accum_smul (i : I) (c : R) (f : Arr I G R) : accum i (c • f) = c • accum i f :=
  (accumLinear i).map_smul _ _

lemma away_smul (S : Finset I) (c : R) (f : Arr I G R) : away S (c • f) = c • away S f :=
  (awayLinear S).map_smul _ _

lemma accum_comm (i j : I) (f : Arr I G R) : accum i (accum j f) = accum j (accum i f) := by
  by_cases h : i=j
  · subst j; rfl
  funext x
  simp only [accum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro u _
  rw [Function.update_comm h]

lemma accum_transfer (i j : I) (f : Arr I G R) :
    accum i (transfer j f) = transfer j (accum i f) := by
  simp only [transfer,accum_sub,accum_comm i j]

lemma transfer_smul (i : I) (c : R) (f : Arr I G R) : transfer i (c • f) = c • transfer i f := by
  simp only [transfer,accum_smul,smul_sub]

theorem accum_away (i : I) (S : Finset I) (f : Arr I G R) :
    accum i (away S f) = away S (accum i f) := by
  induction S using Finset.induction_on with
  | empty => simp only [away_empty]
  | @insert j S hj ih =>
    rw [away_insert hj,away_insert hj,accum_transfer,ih]

def ConstantAt (i : I) (f : Arr I G R) : Prop :=
  ∀ x g, f (Function.update x i g) = f x

theorem constant_accum (i : I) (f : Arr I G R) : ConstantAt i (accum i f) := by
  intro x g
  simp only [accum,Function.update_idem]

lemma constant_of_accum (i : I) {f : Arr I G R} (h : ConstantAt i f) :
    accum i f = (Fintype.card G : R) • f := by
  funext x
  unfold accum
  simp_rw [h x]
  simp [Pi.smul_apply,smul_eq_mul,nsmul_eq_mul]

lemma accum_preserves_const (i j : I) {f : Arr I G R} (h : ConstantAt j f) :
    ConstantAt j (accum i f) := by
  by_cases e : j=i
  · subst j; exact constant_accum i f
  · intro x g
    simp only [accum]
    apply sum_congr rfl
    intro a _
    rw [Function.update_comm e]
    exact h _ _

lemma update_translate (i : I) (g : G) (x : I → G) (a : G) :
    Function.update (translate g x) i (g*a) = translate g (Function.update x i a) := by
  funext j
  by_cases h : j=i
  · subst j; simp [translate]
  · simp [Function.update_of_ne h,translate]

lemma accum_invariant (i : I) {f : Arr I G R} (h : Invariant f) : Invariant (accum i f) := by
  intro g x
  unfold accum
  rw [←Equiv.sum_comp (Equiv.mulLeft g)]
  apply sum_congr rfl
  intro a _
  change f (Function.update (translate g x) i (g*a)) = _
  rw [update_translate,h g]

def mixed (H : Submodule R (Arr I G R)) (P Z : Finset I) : Submodule R (Arr I G R) := by
  let proper (f : Arr I G R) :=
    f ∈ H ∧ Invariant f ∧ (∀ i ∈ P, ConstantAt i f) ∧ (∀ i ∈ Z, accum i f=0)
  refine { carrier := {f | proper f}, add_mem' := ?addClosed, zero_mem' := ?zeroClosed, smul_mem' := ?scalarClosed }
  case zeroClosed =>
    exact ⟨H.zero_mem,by intro g x; rfl,by intro i hi x g; rfl,fun i _ => accum_zero i⟩
  case addClosed =>
    intro f g hf hg
    refine ⟨H.add_mem hf.1 hg.1,?_,?_,?_⟩
    · intro a x
      simp only [Pi.add_apply,hf.2.1 a x,hg.2.1 a x]
    · intro i hi x a
      simp only [Pi.add_apply,hf.2.2.1 i hi x a,hg.2.2.1 i hi x a]
    · intro i hi
      rw [accum_add,hf.2.2.2 i hi,hg.2.2.2 i hi,zero_add]
  case scalarClosed =>
    intro c f hf
    refine ⟨H.smul_mem c hf.1,?_,?_,?_⟩
    · intro a x
      simp only [Pi.smul_apply,hf.2.1 a x]
    · intro i hi x a
      simp only [Pi.smul_apply,hf.2.2.1 i hi x a]
    · intro i hi
      rw [accum_smul,hf.2.2.2 i hi,smul_zero]

lemma mixed_accum (H : Submodule R (Arr I G R))
    (closed : ∀ i f, f ∈ H → accum i f ∈ H)
    (P Z : Finset I) (i : I) {f : Arr I G R} (h : f∈mixed H P Z) :
    accum i f ∈ mixed H P Z := by
  exact ⟨closed i f h.1,accum_invariant i h.2.1,
    fun j hj => accum_preserves_const i j (h.2.2.1 j hj),
    fun j hj => by rw [accum_comm j i,h.2.2.2 j hj,accum_zero]⟩

lemma mixed_left {H : Submodule R (Arr I G R)} {P Z : Finset I} {i : I} {f : Arr I G R}
    (h : f ∈ mixed H (insert i P) Z) : f ∈ mixed H P Z :=
  ⟨h.1,h.2.1,fun j hj => h.2.2.1 j (mem_insert_of_mem hj),h.2.2.2⟩

lemma mixed_right {H : Submodule R (Arr I G R)} {P Z : Finset I} {i : I} {f : Arr I G R}
    (h : f ∈ mixed H P (insert i Z)) : f ∈ mixed H P Z :=
  ⟨h.1,h.2.1,h.2.2.1,fun j hj => h.2.2.2 j (mem_insert_of_mem hj)⟩

def project (c : R) (i : I) (f : Arr I G R) : Arr I G R := c • accum i f

lemma project_add (c : R) (i : I) (f g : Arr I G R) :
    project c i (f+g) = project c i f+project c i g := by simp only [project,accum_add,smul_add]

lemma project_fixed (c : R) (unit : c*(Fintype.card G : R)=1) (i : I)
    {f : Arr I G R} (h : ConstantAt i f) : project c i f = f := by
  rw [project,constant_of_accum i h,smul_smul,unit,one_smul]

lemma project_zero (c : R) (i : I) {f : Arr I G R} (h : accum i f=0) :
    project c i f = 0 := by rw [project,h,smul_zero]

lemma project_constant (c : R) (i : I) (f : Arr I G R) :
    ConstantAt i (project c i f) := by
  intro x a
  simp only [project,Pi.smul_apply,constant_accum i f x a]

lemma accum_project (c : R) (unit : c*(Fintype.card G : R)=1) (i : I) (f : Arr I G R) :
    accum i (project c i f) = accum i f := by
  rw [project,accum_smul,constant_of_accum i (constant_accum i f),smul_smul,unit,one_smul]

def splitMixed (H : Submodule R (Arr I G R))
    (closed : ∀ i f, f ∈ H → accum i f ∈ H)
    (P Z : Finset I) (i : I) (c : R) (unit : c*(Fintype.card G : R)=1) :
    mixed H P Z ≃ (mixed H (insert i P) Z) × (mixed H P (insert i Z)) := by
  have main (f : mixed H P Z) : project c i f.val ∈ mixed H P Z :=
    (mixed H P Z).smul_mem c (mixed_accum H closed P Z i f.property)
  let left (f : mixed H P Z) : mixed H (insert i P) Z := ⟨project c i f.val, by
    have h := main f
    refine ⟨h.1,h.2.1,?_,h.2.2.2⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hm
    · exact project_constant c j f.val
    · exact h.2.2.1 j hm⟩
  let right (f : mixed H P Z) : mixed H P (insert i Z) := ⟨f.val-project c i f.val,by
    have h := (mixed H P Z).sub_mem f.property (main f)
    refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hm
    · rw [accum_sub,accum_project c unit,sub_self]
    · exact h.2.2.2 j hm⟩
  refine ⟨fun f => (left f,right f),fun fg =>
    ⟨fg.1.val+fg.2.val,(mixed H P Z).add_mem (mixed_left fg.1.property) (mixed_right fg.2.property)⟩,?_,?_⟩
  · intro f
    apply Subtype.ext
    change project c i f.val + (f.val-project c i f.val) = f.val
    abel
  · rintro ⟨f,g⟩
    have e₁ := project_fixed c unit i (f.property.2.2.1 _ (mem_insert_self _ _))
    have e₂ := project_zero c i (g.property.2.2.2 _ (mem_insert_self _ _))
    have e : project c i (f.val+g.val) = f.val := by
      rw [project_add,e₁,e₂,add_zero]
    apply Prod.ext
    · exact Subtype.ext e
    · apply Subtype.ext
      change f.val+g.val-project c i (f.val+g.val) = g.val
      rw [e]
      abel

end
end PEqualNP.Outside.L_lib_3249_aux

namespace PEqualNP.Outside.L_lib_3249_aux

open Finset BigOperators
open Classical
noncomputable section

def multiplicity (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => (q-1)^j - multiplicity q j

lemma multiplicity_le (q : ℕ) (hq : 2 ≤ q) (j : ℕ) : multiplicity q j ≤ (q-1)^j := by
  cases j with
  | zero => simp [multiplicity]
  | succ j =>
    rw [multiplicity,pow_succ]
    exact (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_right _ (by omega))

lemma multiplicity_succ (q : ℕ) (hq : 2 ≤ q) (j : ℕ) :
    multiplicity q j + multiplicity q (j+1) = (q-1)^j := by
  have h := multiplicity_le q hq j
  rw [multiplicity]
  exact Nat.add_sub_of_le h

lemma mult_numerator (q : ℕ) (hq : 2 ≤ q) (j : ℕ) :
    q * multiplicity q j = if j % 2 = 0 then (q-1)^j+(q-1) else (q-1)^j-(q-1) := by
  induction j with
  | zero => simp [multiplicity]; omega
  | succ j ih =>
    have h := congrArg (q * ·) (multiplicity_succ q hq j)
    rw [Nat.mul_add] at h
    have prod : q*(q-1)^j = (q-1)^(j+1) + (q-1)^j := by
      rw [pow_succ,←Nat.mul_succ]
      have eq : q-1+1=q := by omega
      change q * (q-1)^j = (q-1)^j * (q-1+1)
      rw [eq,Nat.mul_comm]
    rw [prod] at h
    by_cases p : j % 2 = 0
    · have opp : (j+1) % 2 ≠ 0 := by omega
      rw [if_pos p] at ih
      rw [if_neg opp]
      omega
    · have opp : (j+1) % 2 = 0 := by omega
      rw [if_neg p] at ih
      rw [if_pos opp]
      have hj : 1 ≤ j := by omega
      have b : q-1 ≤ (q-1)^j := by
        conv_lhs => rw [← pow_one (q-1)]
        exact Nat.pow_le_pow_right (by omega) hj
      omega

lemma multiplicity_formula (q : ℕ) (hq : 2 ≤ q) (j : ℕ) :
    multiplicity q j =
      (if j % 2 = 0 then (q-1)^j + (q-1) else (q-1)^j - (q-1)) / q := by
  rw [←mult_numerator q hq j,Nat.mul_comm,Nat.mul_div_cancel _ (by omega)]

def orbitCount (q n : ℕ) : ℕ := if n=0 then 1 else q^(n-1)

lemma sum_size_powers {I : Type*} (S : Finset I) (b : ℕ) :
    ∑ T ∈ S.powerset, b^T.card = (b+1)^S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_powerset_insert hi,card_insert_of_notMem hi,pow_succ]
    have second : (∑ T ∈ S.powerset, b^(insert i T).card) = (∑ T ∈ S.powerset, b^T.card)*b := by
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro T hT
      have ne : i ∉ T := fun ht => hi (mem_powerset.mp hT ht)
      rw [card_insert_of_notMem ne,pow_succ]
    rw [second,ih,Nat.mul_add,Nat.mul_one,Nat.add_comm]

theorem sum_multiplicities {I : Type*} (S : Finset I) (q : ℕ) (hq : 2 ≤ q) :
    ∑ T ∈ S.powerset, multiplicity q T.card = orbitCount q S.card := by
  induction S using Finset.induction_on with
  | empty => simp [multiplicity,orbitCount]
  | @insert i S hi ih =>
    rw [sum_powerset_insert hi,←sum_add_distrib,card_insert_of_notMem hi]
    have step : (∑ T ∈ S.powerset, (multiplicity q T.card + multiplicity q (insert i T).card)) =
       ∑ T ∈ S.powerset, (q-1)^T.card := by
      apply sum_congr rfl
      intro T hT
      have ne : i ∉ T := fun ht => hi (mem_powerset.mp hT ht)
      rw [card_insert_of_notMem ne,multiplicity_succ q hq]
    rw [step,sum_size_powers,orbitCount]
    have h : q-1+1=q := by omega
    simp [h]

lemma grouped_pow_product {I : Type*} (S : Finset I) (b f : ℕ → ℕ) :
    ∏ T ∈ S.powerset, (b T.card)^(f T.card) =
      ∏ j ∈ Finset.range (S.card+1), (b j)^(S.card.choose j * f j) := by
  rw [Finset.prod_powerset]
  apply prod_congr rfl
  intro j _
  rw [show (∏ T ∈ Finset.powersetCard j S, b T.card ^ f T.card) =
      (b j ^ f j) ^ S.card.choose j from Finset.prod_powersetCard j S (fun n => b n ^ f n),←pow_mul,mul_comm]

end
end PEqualNP.Outside.L_lib_3249_aux

namespace PEqualNP.Outside.L_lib_3249_aux

open Finset BigOperators
open Classical
noncomputable section

variable {I G R : Type*} [Fintype I] [Group G] [Fintype G] [CommRing R]

def spaceCard (H : Submodule R (Arr I G R)) (P Z : Finset I) : ℕ :=
  Nat.card (mixed H P Z)

theorem split_card (H : Submodule R (Arr I G R)) (closed : ∀ i f, f ∈ H → accum i f ∈ H)
    (c : R) (unit : c * (Fintype.card G : R) = 1) (T P Z : Finset I) :
    spaceCard H P Z = ∏ U ∈ T.powerset, spaceCard H (P ∪ (T \ U)) (Z ∪ U) := by
  induction T using Finset.induction_on generalizing P Z with
  | empty => simp
  | @insert i T hi ih =>
    have e : spaceCard H P Z = spaceCard H (insert i P) Z * spaceCard H P (insert i Z) :=
      (Nat.card_congr (splitMixed H closed P Z i c unit)).trans (Nat.card_prod _ _)
    rw [e,ih (insert i P) Z,ih P (insert i Z),prod_powerset_insert hi]
    congr 1
    · apply prod_congr rfl
      intro U hU
      have ni : i ∉ U := fun h => hi (mem_powerset.mp hU h)
      have same : ((insert i P) ∪ (T \ U)) = P ∪ ((insert i T) \ U) := by
        ext j
        by_cases h : j=i
        · subst j; simp [ni]
        · simp [h]
      rw [same]
    · apply prod_congr rfl
      intro U _
      have sd : T \ U = (insert i T) \ (insert i U) := by
        ext j
        by_cases h : j=i
        · subst j; simp [hi]
        · simp [h]
      have sz : (insert i Z) ∪ U = Z ∪ (insert i U) := by
        ext j
        by_cases h : j=i <;> simp [h]
      rw [sd,sz]

def readAxes (S : Finset I) (x : I → G) : S → G := fun i => x i.val

def fillAxes (S : Finset I) (x : S → G) : I → G :=
  fun i => if h : i∈S then x ⟨i,h⟩ else 1

@[simp] lemma read_fill (S : Finset I) (x : S → G) :
    readAxes S (fillAxes S x) = x := by
  funext i
  simp [readAxes,fillAxes,i.property]

lemma const_agree (S : Finset I) (f : Arr I G R)
    (constant : ∀ i ∈ univ \ S, ConstantAt i f)
    (x y : I → G) (h : readAxes S x = readAxes S y) : f x = f y := by
  let patched (T : Finset I) : I → G := fun i => if i∈T then y i else x i
  have stable (T : Finset I) (sub : T ⊆ univ\S) : f (patched T) = f x := by
    induction T using Finset.induction_on with
    | empty =>
      have e : patched ∅ = x := by funext i; simp [patched]
      rw [e]
    | @insert i T hi ih =>
      have eq : patched (insert i T) = Function.update (patched T) i (y i) := by
        funext j
        by_cases e : j=i
        · subst j; simp [patched]
        · simp [patched,Function.update_of_ne e,e]
      rw [eq,constant i (sub (mem_insert_self _ _)),ih (insert_subset_iff.mp sub).2]
  have same : patched (univ\S) = y := by
    funext i
    by_cases hi : i∈S
    · have e : x i = y i := congrFun h ⟨i,hi⟩
      simp [patched,hi,e]
    · simp [patched,hi]
  rw [← same]
  exact (stable _ Subset.rfl).symm

def constantEquiv (S : Finset I) :
    mixed (⊤ : Submodule R (Arr I G R)) (univ\S) ∅ ≃
      {f : Arr S G R // Invariant f} := by
  let small (f : mixed (⊤ : Submodule R (Arr I G R)) (univ\S) ∅) : Arr S G R :=
    f.val ∘ fillAxes S
  have agree (f : mixed (⊤ : Submodule R (Arr I G R)) (univ\S) ∅) (x y : I → G) :
      readAxes S x = readAxes S y → f.val x = f.val y :=
    const_agree S f.val f.property.2.2.1 x y
  let big (f : {f : Arr S G R // Invariant f}) : Arr I G R := f.val ∘ readAxes S
  refine ⟨fun f => ⟨small f,?_⟩,fun f => ⟨big f,?_⟩,?_,?_⟩
  · intro g x
    change f.val (fillAxes S (translate g x)) = f.val (fillAxes S x)
    rw [←f.property.2.1 g (fillAxes S x)]
    apply agree
    rw [read_fill]
    funext i
    have e := congrFun (read_fill S x) i
    change g * x i = g * fillAxes S x i.val
    rw [show fillAxes S x i.val = x i from e]
  · refine ⟨Submodule.mem_top,?_,?_,?_⟩
    · intro g x
      exact f.property g (readAxes S x)
    · intro i hi x a
      have e : readAxes S (Function.update x i a) = readAxes S x := by
        funext j
        have hn : j.val ≠ i := by
          intro he
          exact (mem_sdiff.mp hi).2 (he ▸ j.property)
        simp [readAxes,Function.update_of_ne hn]
      simp only [big,Function.comp_apply,e]
    · intro i hi
      exact (notMem_empty _ hi).elim
  · intro f
    apply Subtype.ext
    funext x
    change f.val (fillAxes S (readAxes S x)) = f.val x
    exact agree f _ _ (read_fill S (readAxes S x))
  · intro f
    apply Subtype.ext
    funext x
    change f.val (readAxes S (fillAxes S x)) = f.val x
    rw [read_fill]

def axisEquiv {J : Type*} (e : I ≃ J) :
    {f : Arr I G R // Invariant f} ≃ {f : Arr J G R // Invariant f} := by
  refine ⟨fun f => ⟨fun y => f.val (y ∘ e),fun g y => f.property g (y ∘ e)⟩,
    fun f => ⟨fun x => f.val (x ∘ e.symm),fun g x => f.property g (x ∘ e.symm)⟩,?_,?_⟩
  · intro f
    apply Subtype.ext
    funext x
    apply congrArg f.val
    funext i
    simp
  · intro f
    apply Subtype.ext
    funext x
    apply congrArg f.val
    funext i
    simp

def emptyAxisEquiv : {f : Arr (Fin 0) G R // Invariant f} ≃ R := by
  refine ⟨fun f => f.val (fun _ => 1),fun s => ⟨fun _ => s,fun _ _ => rfl⟩,?_,?_⟩
  · intro f
    apply Subtype.ext
    funext x
    exact congrArg f.val (Subsingleton.elim _ _)
  · intro r
    rfl

lemma invariant_card :
    Nat.card ({f : Arr I G R // Invariant f}) =
      (Nat.card R) ^ orbitCount (Fintype.card G) (Fintype.card I) := by
  rw [Nat.card_congr (axisEquiv (Fintype.equivFin I))]
  generalize Fintype.card I = n
  cases n with
  | zero => rw [Nat.card_congr (emptyAxisEquiv (G:=G) (R:=R))]; simp [orbitCount]
  | succ n =>
    rw [←Nat.card_congr (normalizeEquiv (G:=G) (R:=R) n),Nat.card_fun,Nat.card_fun]
    simp [orbitCount,Nat.card_eq_fintype_card]

theorem constant_card (S : Finset I) :
    spaceCard (⊤ : Submodule R (Arr I G R)) (univ \ S) ∅ =
      (Nat.card R) ^ orbitCount (Fintype.card G) S.card := by
  rw [spaceCard,Nat.card_congr (constantEquiv S),invariant_card]
  simp

end
end PEqualNP.Outside.L_lib_3249_aux

namespace PEqualNP.Outside.L_lib_3249_aux

open Finset BigOperators
open Classical
noncomputable section

variable {I G R : Type*} [Fintype I] [Group G] [Fintype G] [CommRing R]

theorem multiplicity_card [Finite R] (c : R) (unit : c*(Fintype.card G : R)=1)
    (hq : 2 ≤ Fintype.card G) (S : Finset I) :
    spaceCard (⊤ : Submodule R (Arr I G R)) (univ\S) S =
      Nat.card R ^ multiplicity (Fintype.card G) S.card := by
  let H : Submodule R (Arr I G R) := ⊤
  let C := fun T : Finset I => spaceCard H (univ\T) T
  let d := Nat.card R
  let q := Fintype.card G
  have dp : 0 < d := Nat.card_pos
  change C S = d ^ multiplicity q S.card
  induction S using Finset.strongInductionOn
  rename_i T ih
  have total : d ^ orbitCount q T.card = ∏ V ∈ T.powerset, C V := by
    rw [←constant_card (G:=G) T]
    have e := split_card H (fun _ _ _ => Submodule.mem_top) c unit T (univ\T) ∅
    rw [e]
    apply prod_congr rfl
    intro V hv
    have sub := mem_powerset.mp hv
    have trim : (univ\T) ∪ (T\V) = univ\V := by
      ext i
      simp only [mem_union,mem_sdiff,mem_univ,true_and]
      have f := @sub i
      tauto
    simp [C,trim]
  have erase : (∏ V ∈ T.powerset.erase T, C V) = d ^ (∑ V ∈ T.powerset.erase T, multiplicity q V.card) := by
    rw [←Finset.prod_pow_eq_pow_sum]
    apply prod_congr rfl
    intro V hv
    have m := mem_erase.mp hv
    exact ih V (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp m.2,m.1⟩)
  have ht : T ∈ T.powerset := mem_powerset.mpr Subset.rfl
  rw [←prod_erase_mul _ _ ht,erase] at total
  have ex : (∑ V ∈ T.powerset.erase T, multiplicity q V.card) + multiplicity q T.card =
      orbitCount q T.card :=
    (sum_erase_add _ _ ht).trans (sum_multiplicities T q hq)
  rw [←ex,pow_add] at total
  exact Nat.eq_of_mul_eq_mul_left (pow_pos dp _) total.symm

def eigenWeight (Z : Finset I) (i : I) : R :=
  if i∈Z then -1 else (Fintype.card G : R)-1

lemma transfer_eigen (Z : Finset I) (i : I) (f : Arr I G R)
    (hc : i∉Z → ConstantAt i f) (hz : i∈Z → accum i f=0) :
    transfer i f = eigenWeight (G:=G) (R:=R) Z i • f := by
  by_cases h : i∈Z
  · simp only [transfer,hz h,zero_sub,eigenWeight,h,if_true,neg_one_smul]
  · simp only [transfer,constant_of_accum i (hc h),eigenWeight,h,if_false,sub_smul,one_smul]

theorem away_eigen (T Z : Finset I) (f : Arr I G R)
    (hc : ∀ i ∈ T, i∉Z → ConstantAt i f)
    (hz : ∀ i ∈ T, i∈Z → accum i f=0) :
    away T f = (∏ i ∈ T, eigenWeight (G:=G) (R:=R) Z i) • f := by
  induction T using Finset.induction_on with
  | empty => simp [away_empty]
  | @insert i T hi ih =>
    rw [away_insert hi,ih (fun j hj => hc j (mem_insert_of_mem hj))
      (fun j hj => hz j (mem_insert_of_mem hj)),transfer_smul,prod_insert hi]
    rw [transfer_eigen Z i f (hc i (mem_insert_self ..)) (hz i (mem_insert_self ..)),
      smul_smul,mul_comm]

def kernelSpace : Submodule R (Arr I G R) := LinearMap.ker (awayLinear univ)

lemma mem_kernelSpace (f : Arr I G R) :
    f ∈ kernelSpace ↔ allAvoid f=0 := by
  change away univ f=0 ↔ _
  rw [away_univ]

lemma kernel_closed (i : I) (f : Arr I G R) (hf : f ∈ kernelSpace) :
    accum i f ∈ kernelSpace := by
  change away univ f=0 at hf
  change away univ (accum i f)=0
  rw [←accum_away,hf,accum_zero]

def annihilator (R : Type*) [CommRing R] (I G : Type*) (s : ℕ) : Submodule R (Arr I G R) := by
  refine { carrier := {f | (s : R) • f=0}, add_mem' := ?addClosed, zero_mem' := ?zeroClosed, smul_mem' := ?scalarClosed }
  case zeroClosed =>
    exact smul_zero _
  case addClosed =>
    intro f g hf hg
    rw [Set.mem_setOf_eq,smul_add,hf,hg,zero_add]
  case scalarClosed =>
    intro a f hf
    rw [Set.mem_setOf_eq,smul_comm,hf,smul_zero]

lemma mem_annihilator (s : ℕ) (f : Arr I G R) :
    f ∈ annihilator R I G s ↔ ∀ x, (s:R)*f x=0 := by
  change (s : R) • f=0 ↔ _
  constructor
  · intro h x
    exact congrFun h x
  · intro h
    funext x
    exact h x

theorem pattern_kernel_iff (hq : 2 ≤ Fintype.card G) (Z : Finset I) (f : Arr I G R)
    (hc : ∀ i ∈ univ\Z, ConstantAt i f)
    (hz : ∀ i ∈ Z, accum i f=0) :
    f ∈ kernelSpace ↔ f ∈ annihilator R I G ((Fintype.card G-1)^(Fintype.card I-Z.card)) := by
  let q := Fintype.card G
  let s := (q-1)^(Fintype.card I-Z.card)
  have h := away_eigen univ Z f (fun i _ hn => hc i (mem_sdiff.mpr ⟨mem_univ _,hn⟩))
    (fun i _ hi => hz i hi)
  have weight : (∏ i : I, eigenWeight (G:=G) (R:=R) Z i : R) = (-1:R)^Z.card * (s : R) := by
    unfold eigenWeight
    rw [prod_ite,filter_mem_eq_inter,univ_inter,←sdiff_eq_filter,prod_const,prod_const]
    rw [card_sdiff_of_subset (subset_univ Z),card_univ]
    have hq' : (q : R)-1 = (q-1 : ℕ) := by
      rw [Nat.cast_sub (by dsimp [q]; omega),Nat.cast_one]
    dsimp only [q] at hq'
    rw [hq']
    dsimp [s,q]
    norm_cast
  rw [weight] at h
  change away univ f=0 ↔ (s : R) • f=0
  rw [h,←smul_smul]
  have signs : (-1:R)^Z.card * (-1:R)^Z.card = 1 := by
    rw [←mul_pow,neg_mul_neg,one_mul,one_pow]
  constructor
  · intro hz'
    have hh := congrArg ((-1:R)^Z.card • ·) hz'
    rw [smul_smul,signs,one_smul,smul_zero] at hh
    exact hh
  · intro hh
    rw [hh,smul_zero]

end
end PEqualNP.Outside.L_lib_3249_aux

namespace PEqualNP.Outside.L_lib_3249_aux

open Classical
noncomputable section

lemma val_annihilator_iff {m : ℕ} [NeZero m] (s : ℕ) (v : ZMod m) :
    (s : ZMod m) * v = 0 ↔ m / (m.gcd s) ∣ v.val := by
  let d := m.gcd s
  have dp : 0 < d := Nat.gcd_pos_of_pos_left s (NeZero.pos _)
  have hm : m / d * d = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m s)
  have hs : s / d * d = s := Nat.div_mul_cancel (Nat.gcd_dvd_right m s)
  have cop : (m/d).Coprime (s/d) := Nat.coprime_div_gcd_div_gcd dp
  have old := ZMod.natCast_zmod_val v
  have zero : (s : ZMod m) * v = 0 ↔ m ∣ s*v.val := by
    conv_lhs => rw [← old,←Nat.cast_mul]
    exact ZMod.natCast_eq_zero_iff _ _
  rw [zero]
  constructor
  · intro h
    have h₁ : d*(m/d) ∣ d*((s/d)*v.val) := by
      rw [Nat.mul_comm d (m / d),hm,←Nat.mul_assoc,Nat.mul_comm d (s / d),hs]
      exact h
    have h₂ : m/d ∣ (s/d)*v.val := Nat.dvd_of_mul_dvd_mul_left dp h₁
    exact cop.dvd_of_dvd_mul_left h₂
  · intro h
    have h₁ : (m/d) * d ∣ ((s/d)*v.val)*d :=
      Nat.mul_dvd_mul_right (dvd_mul_of_dvd_right h _) _
    rwa [hm,Nat.mul_right_comm,hs] at h₁

def scalarInt (m w : ℕ) : ℤ →+ ZMod m where
  toFun z := (z : ZMod m)*(w : ZMod m)
  map_zero' := by simp
  map_add' := by intro a b; simp [add_mul]

def scalarEmbed {d m : ℕ} (h : d ∣ m) : ZMod d →+ ZMod m :=
  ZMod.lift d ⟨scalarInt m (m/d),by
    change ((d:ℤ) : ZMod m)*(m/d : ℕ) = 0
    rw [Int.cast_natCast,←Nat.cast_mul,Nat.mul_div_cancel' h,ZMod.natCast_self]⟩

lemma scalarEmbed_cast {d m : ℕ} (h : d ∣ m) (x : ℕ) :
    scalarEmbed h (x : ZMod d) = ((x*(m/d) : ℕ) : ZMod m) := by
  have e : ((x : ℤ) : ZMod d) = (x : ZMod d) := Int.cast_natCast x
  unfold scalarEmbed
  rw [←e,ZMod.lift_coe]
  simp [scalarInt,Nat.cast_mul]

lemma scalarEmbed_val {d m : ℕ} [NeZero d] [NeZero m] (h : d ∣ m) (x : ZMod d) :
    (scalarEmbed h x).val = x.val*(m/d) := by
  have hm : d*(m/d)=m := Nat.mul_div_cancel' h
  have hp : 0 < m/d := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,mul_zero] at hm
    exact NeZero.ne _ hm.symm
  have e := scalarEmbed_cast h x.val
  rw [ZMod.natCast_zmod_val] at e
  rw [e]
  have hlt := Nat.mul_lt_mul_of_pos_right x.val_lt hp
  rw [hm] at hlt
  exact ZMod.val_natCast_of_lt hlt

theorem scalarEmbed_injective {d m : ℕ} [NeZero d] [NeZero m] (h : d ∣ m) :
    Function.Injective (scalarEmbed h) := by
  intro a b eq
  have hm : d*(m/d)=m := Nat.mul_div_cancel' h
  have hp : 0 < m/d := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,mul_zero] at hm
    exact NeZero.ne _ hm.symm
  apply ZMod.val_injective d
  have e := congrArg ZMod.val eq
  rw [scalarEmbed_val,scalarEmbed_val] at e
  exact Nat.eq_of_mul_eq_mul_right hp e

theorem scalarEmbed_range {d m : ℕ} [NeZero d] [NeZero m] (h : d ∣ m) (v : ZMod m) :
    (∃ x : ZMod d, scalarEmbed h x = v) ↔ m/d ∣ v.val := by
  constructor
  · rintro ⟨x,rfl⟩
    rw [scalarEmbed_val]
    exact dvd_mul_left _ _
  · rintro ⟨a,ha⟩
    have hm : (m/d)*d=m := Nat.div_mul_cancel h
    have hp : 0 < m/d := by
      by_contra! h0
      rw [Nat.eq_zero_of_le_zero h0,zero_mul] at hm
      exact NeZero.ne _ hm.symm
    have al : a < d := by
      have hv : (m/d)*a < (m/d)*d := by rw [hm,←ha]; exact v.val_lt
      exact Nat.lt_of_mul_lt_mul_left hv
    refine ⟨(a : ZMod d),?_⟩
    apply ZMod.val_injective m
    rw [scalarEmbed_val,ZMod.val_natCast_of_lt al,ha,Nat.mul_comm]

end
end PEqualNP.Outside.L_lib_3249_aux

namespace PEqualNP.Outside.L_lib_3249_aux

open Finset BigOperators
open Classical
noncomputable section

variable {I G R U : Type*} [Fintype I] [Group G] [Fintype G] [CommRing R] [CommRing U]

lemma accum_hom (φ : R →+ U) (i : I) (f : Arr I G R) :
    accum i (φ ∘ f) = φ ∘ accum i f := by
  funext x
  simp only [accum,Function.comp_apply,map_sum]

lemma avoid_hom (φ : R →+ U) (f : Arr I G R) :
    allAvoid (φ ∘ f) = φ ∘ allAvoid f := by
  funext x
  simp only [allAvoid,tensorMap,avoid_full,Function.comp_apply,map_sum]
  apply sum_congr rfl
  intro y _
  by_cases h : ∀ i, x i ≠ y i <;> simp [h]

lemma map_zero_iff (φ : R →+ U) (inj : Function.Injective φ) (f : Arr I G R) :
    φ ∘ f = 0 ↔ f=0 := by
  constructor
  · intro h
    funext x
    apply inj
    simpa only [Function.comp_apply,Pi.zero_apply,map_zero] using congrFun h x
  · rintro rfl
    funext x
    simp

lemma map_mixed_iff (φ : R →+ U) (inj : Function.Injective φ)
    (small : Submodule R (Arr I G R)) (big : Submodule U (Arr I G U))
    (mem : ∀ f, f∈small ↔ φ ∘ f ∈ big) (P Z : Finset I) (f : Arr I G R) :
    f ∈ mixed small P Z ↔ φ ∘ f ∈ mixed big P Z := by
  constructor
  · intro h
    refine ⟨(mem f).mp h.1,?_,?_,?_⟩
    · intro g x
      exact congrArg φ (h.2.1 g x)
    · intro i hi x g
      exact congrArg φ (h.2.2.1 i hi x g)
    · intro i hi
      rw [accum_hom,(map_zero_iff φ inj)]
      exact h.2.2.2 i hi
  · intro h
    refine ⟨(mem f).mpr h.1,?_,?_,?_⟩
    · intro g x
      exact inj (h.2.1 g x)
    · intro i hi x g
      exact inj (h.2.2.1 i hi x g)
    · intro i hi
      have e := h.2.2.2 i hi
      rwa [accum_hom,map_zero_iff φ inj] at e

def mapMixedEquiv (φ : R →+ U) (inj : Function.Injective φ)
    (small : Submodule R (Arr I G R)) (big : Submodule U (Arr I G U))
    (mem : ∀ f, f∈small ↔ φ ∘ f ∈ big) (range : ∀ f ∈ big, ∀ x, ∃ v, φ v=f x)
    (P Z : Finset I) :
    mixed small P Z ≃ mixed big P Z := by
  let lift (f : mixed small P Z) : mixed big P Z :=
    ⟨φ ∘ f.val,(map_mixed_iff φ inj small big mem P Z f.val).mp f.property⟩
  apply Equiv.ofBijective lift
  constructor
  · intro f g e
    apply Subtype.ext
    funext x
    exact inj (congrFun (congrArg Subtype.val e) x)
  · intro f
    let g (x : I → G) := (range f.val f.property.1 x).choose
    have e : φ ∘ g = f.val := funext fun x => (range f.val f.property.1 x).choose_spec
    have m : g ∈ mixed small P Z :=
      (map_mixed_iff φ inj small big mem P Z g).mpr (e.symm ▸ f.property)
    exact ⟨⟨g,m⟩,Subtype.ext e⟩

lemma zmod_card (m : ℕ) [NeZero m] : Nat.card (ZMod m) = m := by
  rw [Nat.card_eq_fintype_card,ZMod.card]

theorem eigen_count (d : ℕ) [NeZero d] (hq : 2 ≤ Fintype.card G)
    (cop : (Fintype.card G).Coprime d) (Z : Finset I) :
    spaceCard (kernelSpace (R:=ZMod d) (G:=G)) (univ\Z) Z =
      (Nat.gcd d ((Fintype.card G-1)^(Fintype.card I-Z.card))) ^ multiplicity (Fintype.card G) Z.card := by
  let q := Fintype.card G
  let s := (q-1)^(Fintype.card I-Z.card)
  let e := d.gcd s
  have ep : 0 < e := Nat.gcd_pos_of_pos_left s (NeZero.pos _)
  letI : NeZero e := ⟨ep.ne'⟩
  let ed : e ∣ d := Nat.gcd_dvd_left _ _
  let φ := scalarEmbed ed
  let sm : Submodule (ZMod e) (Arr I G (ZMod e)) := ⊤
  let big : Submodule (ZMod d) (Arr I G (ZMod d)) := annihilator (ZMod d) I G s
  have fmem (f : Arr I G (ZMod e)) : f∈sm ↔ φ ∘ f ∈ big := by
    constructor
    · intro _
      apply (mem_annihilator s (φ ∘ f)).mpr
      intro x
      exact (val_annihilator_iff s _).mpr ((scalarEmbed_range ed _).mp ⟨f x,rfl⟩)
    · intro _
      exact Submodule.mem_top
  have frange (f : Arr I G (ZMod d)) (fm : f∈big) (x : I→G) : ∃ v, φ v=f x :=
    (scalarEmbed_range ed _).mpr ((val_annihilator_iff s _).mp
      ((mem_annihilator s f).mp fm x))
  have lift : spaceCard sm (univ\Z) Z = spaceCard big (univ\Z) Z :=
    Nat.card_congr (mapMixedEquiv φ (scalarEmbed_injective ed) sm big fmem frange _ _)
  have identify : spaceCard (kernelSpace (R:=ZMod d) (G:=G)) (univ\Z) Z =
      spaceCard big (univ\Z) Z := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro f
    constructor
    · intro h
      exact ⟨(pattern_kernel_iff hq Z f h.2.2.1 h.2.2.2).mp h.1,h.2⟩
    · intro h
      exact ⟨(pattern_kernel_iff hq Z f h.2.2.1 h.2.2.2).mpr h.1,h.2⟩
  rw [identify,←lift]
  have ce : q.Coprime e := cop.of_dvd_right ed
  have inv : ((q : ZMod e)⁻¹) * (q : ZMod e) = 1 := by
    rw [mul_comm,ZMod.coe_mul_inv_eq_one _ ce]
  have answer := multiplicity_card (I:=I) (G:=G) _ inv hq Z
  rw [zmod_card] at answer
  exact answer

theorem remove_common_factors (m : ℕ) [NeZero m] (hq : 2 ≤ Fintype.card G) :
    let L := (Fintype.card G-1)^Fintype.card I
    let d := m.gcd L
    spaceCard (kernelSpace (R:=ZMod d) (I:=I) (G:=G)) ∅ ∅ =
      spaceCard (kernelSpace (R:=ZMod m) (I:=I) (G:=G)) ∅ ∅ := by
  intro L d
  have dp : 0 < d := Nat.gcd_pos_of_pos_left L (NeZero.pos _)
  letI : NeZero d := ⟨dp.ne'⟩
  let div : d ∣ m := Nat.gcd_dvd_left _ _
  let φ := scalarEmbed div
  let S := kernelSpace (R:=ZMod d) (I:=I) (G:=G)
  let T := kernelSpace (R:=ZMod m) (I:=I) (G:=G)
  have mem (f : Arr I G (ZMod d)) : f∈S ↔ φ ∘ f ∈ T := by
    dsimp only [S,T]
    rw [mem_kernelSpace,mem_kernelSpace,avoid_hom,map_zero_iff φ (scalarEmbed_injective div)]
  have range (f : Arr I G (ZMod m)) (h : f ∈ T) (x : I→G) : ∃ v, φ v = f x := by
    have hx := annihilated f ((mem_kernelSpace f).mp h) x
    apply (scalarEmbed_range div (f x)).mpr
    apply (val_annihilator_iff L (f x)).mp
    have e : (L : ZMod m) = ((Fintype.card G : ZMod m)-1)^Fintype.card I := by
      dsimp [L]
      rw [Nat.cast_pow,Nat.cast_sub (by omega : 1 ≤ Fintype.card G),Nat.cast_one]
    rwa [e]
  exact Nat.card_congr (mapMixedEquiv φ (scalarEmbed_injective div) S T mem range ∅ ∅)

end
end PEqualNP.Outside.L_lib_3249_aux

namespace PEqualNP.Outside.L_lib_3249_aux

open Finset BigOperators
open Classical
noncomputable section

theorem kernel_card {I G : Type*} [Fintype I] [Group G] [Fintype G]
    (m : ℕ) [NeZero m] (hq : 2 ≤ Fintype.card G) :
    spaceCard (kernelSpace (R:=ZMod m) (I:=I) (G:=G)) ∅ ∅ =
      ∏ j ∈ Finset.range (Fintype.card I+1),
        (m.gcd ((Fintype.card G-1)^(Fintype.card I-j))) ^
          (Nat.choose (Fintype.card I) j * multiplicity (Fintype.card G) j) := by
  let q := Fintype.card G
  let k := Fintype.card I
  let L := (q-1)^k
  let d := m.gcd L
  have dp : 0 < d := Nat.gcd_pos_of_pos_left L (NeZero.pos _)
  letI : NeZero d := ⟨dp.ne'⟩
  let H := kernelSpace (R:=ZMod d) (I:=I) (G:=G)
  have cpBase : q.Coprime (q-1) := by
    have eq : 1+(q-1)=q := by dsimp [q]; omega
    simpa only [eq] using
      (Nat.coprime_add_self_left (m:=1) (n:=q-1)).mpr (Nat.coprime_one_left _)
  have cp : q.Coprime d := (cpBase.pow_right k).of_dvd_right (Nat.gcd_dvd_right m L)
  have unit : ((q : ZMod d)⁻¹) * (q : ZMod d) = 1 := by
    rw [mul_comm,ZMod.coe_mul_inv_eq_one _ cp]
  have count := split_card H (fun i f h => kernel_closed i f h) _ unit univ ∅ ∅
  simp only [empty_union] at count
  have eq (t : ℕ) : d.gcd ((q-1)^(k-t)) = m.gcd ((q-1)^(k-t)) := by
    dsimp only [d,L]
    rw [Nat.gcd_assoc,Nat.gcd_eq_right (Nat.pow_dvd_pow (q-1) (Nat.sub_le k t))]
  have step (Z : Finset I) :
      spaceCard H (univ\Z) Z = m.gcd ((q-1)^(k-Z.card)) ^ multiplicity q Z.card := by
    exact (eigen_count d hq cp Z).trans (congrArg (fun r : ℕ => r ^ multiplicity q Z.card) (eq Z.card))
  rw [←remove_common_factors (I:=I) (G:=G) m hq]
  change spaceCard H ∅ ∅ = _
  rw [count]
  simp only [step]
  simpa only [card_univ,k,q] using grouped_pow_product (univ : Finset I)
    (fun j => m.gcd ((q-1)^(k-j))) (multiplicity q)

variable {G : Type*} [Group G] [Fintype G]

def normSolution (n m : ℕ) :=
  {f : Arr (Fin n) G (ZMod m) // ∀ x, (∑ y, (entry x y : ZMod m)*f y)=0}

lemma normalize_kernel_iff {n m : ℕ} (f : Arr (Fin n) G (ZMod m)) :
    (∀ x, (∑ y, (entry x y : ZMod m)*f y)=0) ↔ normalizeLift f ∈ kernelSpace := by
  rw [mem_kernelSpace]
  constructor
  · intro hh
    funext z
    have an : Invariant (normalizeLift f) := ((normalizeEquiv n) f).property
    have h := invariant_allAvoid an (z 0) (canon (normalize z))
    rw [translate_canon_normalize] at h
    rw [h,alignment_eq]
    exact hh (normalize z)
  · intro hh x
    rw [←alignment_eq,hh]
    rfl

def solutionEquiv (n m : ℕ) :
    normSolution (G:=G) n m ≃ mixed (kernelSpace (R:=ZMod m) (I:=Fin (n+1)) (G:=G)) ∅ ∅ := by
  let fwd (f : normSolution (G:=G) n m) :
      mixed (kernelSpace (R:=ZMod m) (I:=Fin (n+1)) (G:=G)) ∅ ∅ :=
    ⟨normalizeLift f.val,(normalize_kernel_iff f.val).mp f.property,
      ((normalizeEquiv n) f.val).property,
      fun i hi => (notMem_empty i hi).elim,fun i hi => (notMem_empty i hi).elim⟩
  apply Equiv.ofBijective fwd
  constructor
  · intro x y e
    have h : normalizeLift x.val = normalizeLift y.val := congrArg Subtype.val e
    apply Subtype.ext
    apply (normalizeEquiv n).injective
    exact Subtype.ext h
  · intro h
    have inv : Invariant h.val := h.property.2.1
    let a : Arr (Fin n) G (ZMod m) := (normalizeEquiv n).symm ⟨h.val,inv⟩
    have eq : normalizeLift a = h.val :=
      congrArg Subtype.val ((normalizeEquiv n).apply_symm_apply ⟨h.val,inv⟩)
    refine ⟨⟨a,(normalize_kernel_iff a).mpr (eq.symm ▸ h.property.1)⟩,?_⟩
    exact Subtype.ext eq

def writeResidue (m : ℕ) [NeZero m] : Fin m ≃ ZMod m where
  toFun a := a.val
  invFun a := ⟨a.val,a.val_lt⟩
  left_inv a := Fin.ext (ZMod.val_natCast_of_lt a.isLt)
  right_inv a := ZMod.natCast_zmod_val a

def weightSolutions (n m : ℕ) :=
  {f : (Fin n → G) → Fin m // ∀ x, (∑ y, entry x y * (f y).val) % m = 0}

def weightEquiv (n m : ℕ) [NeZero m] : weightSolutions (G:=G) n m ≃ normSolution (G:=G) n m := by
  apply Equiv.subtypeEquiv (Equiv.piCongrRight (fun _ : (Fin n → G) => writeResidue m))
  intro f
  change (∀ x, (∑ y, entry x y * (f y).val) % m=0) ↔
    ∀ x, (∑ y, (entry x y : ZMod m) * ((f y).val : ZMod m))=0
  simp only [←Nat.cast_mul,←Nat.cast_sum,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]

theorem weight_count (n m : ℕ) [NeZero m] (hq : 2 ≤ Fintype.card G) :
    Nat.card (weightSolutions (G:=G) n m) =
      ∏ j ∈ range (n+1+1),
        (m.gcd ((Fintype.card G-1)^(n+1-j))) ^
          (Nat.choose (n+1) j * multiplicity (Fintype.card G) j) := by
  rw [Nat.card_congr (weightEquiv n m),Nat.card_congr (solutionEquiv n m)]
  exact (kernel_card (I:=Fin (n+1)) m hq).trans (by simp [Fintype.card_fin])

lemma filter_card_as_subtype {A : Type*} (F : Fintype A) (p : A → Prop) (d : DecidablePred p) :
    (@Finset.filter A p d (@Finset.univ A F)).card = Nat.card {a : A // p a} := by
  let S := @Finset.filter A p d (@Finset.univ A F)
  have e : ↥S ≃ {a : A // p a} := Equiv.subtypeEquivRight (fun x => by
    exact (@Finset.mem_filter A p d _ x).trans ⟨fun h => h.2,fun h => ⟨@mem_univ _ F x,h⟩⟩)
  calc
    #S = Nat.card ↥S := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    _ = _ := Nat.card_congr e

lemma filter_membership {A : Type*} {p : A → Prop} {d : DecidablePred p}
    {s : Finset A} {x : A} : x ∈ @Finset.filter A p d s ↔ x ∈ s ∧ p x :=
  @Finset.mem_filter A p d s x

lemma universe_membership {A : Type*} {F : Fintype A} {x : A} :
    x ∈ @Finset.univ A F := @Finset.mem_univ A F x

end
end PEqualNP.Outside.L_lib_3249_aux

open PEqualNP.Outside.L_lib_3249_aux in
set_option maxHeartbeats 900000 in
theorem PEqualNP.Outside.L_lib_3249 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (G : Type) [Group G] [Fintype G] (n M : Nat),
  let q := Fintype.card G
  let k := n+1
  let word := Fin n → G
  let entry := fun (x y : word) =>
    ((Finset.univ : Finset G).filter (fun g => g ≠ 1 ∧ ∀ i, g * x i ≠ y i)).card
  let mult := fun (j : Nat) =>
    (if j % 2 = 0 then (q-1)^j + (q-1) else (q-1)^j - (q-1)) / q
  2 ≤ q → 0 < M →
    ((Finset.univ : Finset (word → Fin M)).filter (fun f =>
      ∀ x : word, ((Finset.univ : Finset word).sum (fun y => entry x y * (f y).val)) % M = 0)).card =
    (Finset.range (k+1)).prod (fun j =>
      (Nat.gcd M ((q-1)^(k-j))) ^ (Nat.choose k j * mult j))) := by
  intro G _ _ n M q k word postedEntry mult hq hm
  classical
  letI : NeZero M := ⟨hm.ne'⟩
  have ee (x y : word) : postedEntry x y = entry x y := by
    unfold postedEntry entry
    congr 1
    ext g
    simp only [filter_membership]
  let wordsC : Finset word := by
    letI : DecidableEq (Fin n) := fun x y => Classical.propDecidable (x=y)
    exact Finset.univ
  have wC : wordsC = (Finset.univ : Finset word) := by
    ext y
    exact ⟨fun _ => universe_membership,fun _ => universe_membership⟩
  rw [filter_card_as_subtype]
  trans Nat.card (weightSolutions (G:=G) n M)
  · apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro f
    have fix (x : word) :
        (∑ y ∈ wordsC, postedEntry x y*(f y).val) = ∑ y : word, entry x y*(f y).val := by
      apply Finset.sum_congr wC
      intro y _
      rw [ee]
    change (∀ x : word, (∑ y ∈ wordsC, postedEntry x y*(f y).val) % M=0) ↔
      (∀ x : word, (∑ y : word, entry x y*(f y).val) % M=0)
    simp only [fix]
  · rw [weight_count n M hq]
    apply Finset.prod_congr rfl
    intro j _
    rw [multiplicity_formula _ hq j]
    dsimp only [q,k,mult]
    by_cases even : j % 2 = 0
    · simp only [if_pos even]
    · simp only [if_neg even]
