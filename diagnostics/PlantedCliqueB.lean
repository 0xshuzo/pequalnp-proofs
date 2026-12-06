import PEqualNP.Defs
namespace CliquePlantBound
open scoped BigOperators
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

def bias (p : ℝ) (b : Bool) := if b then p else 1-p
noncomputable def avg (p : ℝ) (F : (V → Bool) → ℝ) := ∑ x, (∏ v,bias p (x v))*F x
def hit (S : Finset V) (x : V → Bool) : Prop := ∀ i∈S,x i=true
open scoped Classical in
noncomputable def ind (P : Prop) : ℝ := if P then 1 else 0

theorem point (p : ℝ) (S : Finset V) : avg p (fun x => ind (hit S x))=p^S.card := by
  classical
  let f := fun (i : V) (b : Bool) => if i∈S then (if b then p else 0) else bias p b
  have valid (x : V → Bool) : (∏ v,bias p (x v))*ind (hit S x) = ∏ i,f i (x i) := by
    by_cases h : hit S x
    · simp only [ind,if_pos h,mul_one]
      apply Finset.prod_congr rfl; intro i _
      by_cases e : i∈S
      · simp [f,e,h i e,bias]
      · simp [f,e]
    · have ex : ∃ i∈S,x i=false := by
        by_contra! no
        apply h
        intro i e
        cases hb : x i <;> simp_all
      obtain ⟨i,hi,xi⟩ := ex
      simp only [ind,if_neg h,mul_zero]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f,hi,xi])).symm
  unfold avg
  simp_rw [valid]
  rw [←Fintype.prod_sum]
  have entry (i : V) : (∑ b : Bool,f i b) = if i∈S then p else 1 := by
    rw [Fintype.sum_bool]; by_cases h : i∈S <;> simp [f,h,bias]
  simp_rw [entry]
  calc
    _ = ∏ i ∈ S, (if i∈S then p else 1) := (Finset.prod_subset (Finset.subset_univ S)
      (fun i _ hn => if_neg hn)).symm
    _ = ∏ _i ∈ S,p := Finset.prod_congr rfl (fun i hi => if_pos hi)
    _ = _ := by simp

theorem normalized (p : ℝ) : avg (V:=V) p (fun _ => 1)=1 := by
  classical
  simpa [hit,ind] using point p (∅ : Finset V)

theorem avg_mono (p : ℝ) (lo : 0≤p) (hi : p≤1) (F G : (V→Bool)→ℝ) (h : ∀ x,F x≤G x) :
    avg p F≤avg p G := by
  apply Finset.sum_le_sum; intro x _
  apply mul_le_mul_of_nonneg_left (h x)
  apply Finset.prod_nonneg
  intro i _
  cases b : x i <;> simp [bias,b,lo,hi,sub_nonneg]

theorem union_bound {J : Type} (D : Finset J) (e : J → (V → Bool) → Prop)
    (p : ℝ) (lo : 0≤p) (hi : p≤1) :
    avg p (fun x => ind (∃j∈D,e j x)) ≤ ∑ j ∈ D,avg p (fun x => ind (e j x)) := by
  classical
  have le (x : V → Bool) : ind (∃ j∈D,e j x) ≤ ∑ j∈D,ind (e j x) := by
    by_cases h : ∃ j∈D,e j x
    · obtain ⟨j,hj,ej⟩ := h
      have a := Finset.single_le_sum (s:=D) (f:=fun i => ind (e i x))
        (fun i _ => by unfold ind; split <;> norm_num) hj
      have ex : ∃ j∈D,e j x := ⟨j,hj,ej⟩
      simpa [ind,ej,ex] using a
    · simp only [ind,if_neg h]
      exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
  apply (avg_mono p lo hi _ _ le).trans_eq
  simp only [avg,Finset.mul_sum]
  rw [Finset.sum_comm]

def clean (A : I → Finset V) (i : I) (x : V → Bool) : Prop :=
  (∀ v∈A i,x v=false) ∧ ∀ j,j≠i → ¬hit (A j \ A i) x

theorem plant (A : I → Finset V) (i : I) (p : ℝ) (lo : 0≤p) (hi : p≤1) :
    avg p (fun x => ind (¬clean A i x)) ≤ ((A i).card:ℝ)*p +
      ∑ j ∈ Finset.univ.erase i,p^(A j \ A i).card := by
  classical
  let U := fun x : V → Bool => ∃ a∈A i,hit {a} x
  let F := fun x : V → Bool => ∃ j∈Finset.univ.erase i,hit (A j \ A i) x
  have mem (x : V → Bool) : ¬clean A i x ↔ U x ∨ F x := by
    constructor
    · intro h
      by_cases tr : U x
      · exact Or.inl tr
      · right
        by_contra no
        apply h
        refine ⟨?_,?_⟩
        · intro a ha
          cases eq : x a with
          | false => rfl
          | true =>
            exact False.elim (tr ⟨a,ha,fun j hj => by rwa [Finset.mem_singleton.mp hj]⟩)
        · intro j ne hhit
          exact no ⟨j,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩,hhit⟩
    · rintro (⟨a,ha,hitA⟩|⟨j,hj,yes⟩) c
      · exact Bool.noConfusion ((c.1 a ha).symm.trans (hitA a (Finset.mem_singleton_self _)))
      · exact c.2 j (Finset.mem_erase.mp hj).1 yes
  have le (x : V → Bool) : ind (¬clean A i x) ≤ ind (U x)+ind (F x) := by
    rw [mem]; by_cases a : U x <;> by_cases b : F x <;> simp [ind,a,b]
  have u := union_bound (A i) (fun a => hit {a}) p lo hi
  have f := union_bound (Finset.univ.erase i) (fun j => hit (A j \ A i)) p lo hi
  have u' : avg p (fun x => ind (U x))≤((A i).card:ℝ)*p := by
    simpa [U,point] using u
  have f' : avg p (fun x => ind (F x))≤∑ j∈Finset.univ.erase i,p^(A j \ A i).card := by
    simpa [F,point] using f
  apply (avg_mono p lo hi _ _ le).trans
  simpa only [avg,mul_add,Finset.sum_add_distrib] using add_le_add u' f'

theorem exact_cube (A : I → Finset V) (i : I) (x : V → Bool) (c : clean A i x)
    (H : Finset V) (sub : H⊆A i) : (∃ j, ∀ v∈A j,x v=true ∨ v∈H) ↔ H=A i := by
  classical
  constructor
  · rintro ⟨j,hj⟩
    have eq : j=i := by
      by_contra z
      apply c.2 j z
      intro v hv
      obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hv
      exact (hj v a).resolve_right (fun hh => b (sub hh))
    subst j
    exact Finset.Subset.antisymm sub (fun v hv => (hj v hv).resolve_left (by simp [c.1 v hv]))
  · rintro rfl; exact ⟨i,fun v hv => Or.inr hv⟩

end CliquePlantBound

namespace CliquePlant

def agrees (x y : Fin k → Fin m) : Finset (Fin k) := Finset.univ.filter fun i => x i=y i

/-- For a fixed planted transversal, count competitors with prescribed coincidence colors. -/
theorem agreeingCount (x : Fin k → Fin m) (S : Finset (Fin k)) :
    (Finset.univ.filter (fun y : Fin k → Fin m => agrees x y=S)).card ≤ m^(k-S.card) := by
  classical
  let drop := fun y : Fin k → Fin m => (fun i : ↥(Finset.univ\S) => y i)
  have inj : Set.InjOn drop ((Finset.univ.filter (fun y : Fin k → Fin m => agrees x y=S)) : Set _) := by
    intro y hy z hz eq
    have a := (Finset.mem_filter.mp hy).2
    have b := (Finset.mem_filter.mp hz).2
    funext i
    by_cases h : i∈S
    · have yy : x i=y i := (Finset.mem_filter.mp (show i∈agrees x y by rw [a]; exact h)).2
      have zz : x i=z i := (Finset.mem_filter.mp (show i∈agrees x z by rw [b]; exact h)).2
      exact yy.symm.trans zz
    · exact congrFun eq ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩⟩
  have cnt : (Finset.univ\S).card=k-S.card := by simp [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
  calc _ ≤ (Finset.univ : Finset (↥(Finset.univ\S) → Fin m)).card :=
          Finset.card_le_card_of_injOn drop (fun _ _ => Finset.mem_univ _) inj
       _ = _ := by simp [cnt]

/-- Exponent of m for the expected competitor count with t common vertices. -/
theorem gap (k t K e : ℤ) (allEdges : 2*K=k*(k-1)) (commonEdges : 2*e=t*(t-1)) :
    (k-1)*(k-t)-2*(K-e)= -t*(k-t) := by linarith [show k*(k-1)-t*(t-1)=(k-1)*(k-t)+t*(k-t) by ring]

theorem decay (k t : ℤ) (ht : 1≤t) (hk : t<k) : k-1≤t*(k-t) := by
  nlinarith [mul_nonneg (show 0≤t-1 by omega) (show 0≤k-t-1 by omega)]

end CliquePlant
namespace CliquePlantBound.Colors
open CliquePlant
abbrev V (k m : Nat) := Finset (Fin k) × (Fin k → Option (Fin m))
def edge (x : Fin k → Fin m) (S : Finset (Fin k)) : V k m :=
  (S,fun i => if i∈S then some (x i) else none)
noncomputable def plantEdges (x : Fin k → Fin m) : Finset (V k m) :=
  ((Finset.univ : Finset (Fin k)).powersetCard 2).image (edge x)

theorem edge_inj (x : Fin k → Fin m) : Function.Injective (edge x) :=
  fun _ _ eq => congrArg Prod.fst eq

theorem edge_eq {x y : Fin k → Fin m} {S : Finset (Fin k)} :
    edge x S=edge y S ↔ S⊆agrees x y := by
  classical
  constructor
  · intro e i hi
    have h := congrFun (congrArg Prod.snd e) i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [edge,hi] using h⟩
  · intro sub
    unfold edge
    apply congrArg (fun v : Fin k → Option (Fin m) => (S,v))
    funext i
    by_cases hi : i∈S
    · have h := (Finset.mem_filter.mp (sub hi)).2
      simp [edge,hi,h]
    · simp [edge,hi]

theorem count (x : Fin k → Fin m) : (plantEdges x).card=k.choose 2 := by
  rw [plantEdges,Finset.card_image_of_injective _ (edge_inj x),Finset.card_powersetCard]
  simp

theorem overlap (x y : Fin k → Fin m) :
    plantEdges x ∩ plantEdges y = ((agrees x y).powersetCard 2).image (edge x) := by
  classical
  ext e
  constructor
  · intro h
    obtain ⟨hx,hy⟩ := Finset.mem_inter.mp h
    obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨T,ht,eq⟩ := Finset.mem_image.mp hy
    have ts : T=S := congrArg Prod.fst eq
    subst T
    exact Finset.mem_image.mpr ⟨S,Finset.mem_powersetCard.mpr
      ⟨edge_eq.mp eq.symm,(Finset.mem_powersetCard.mp hs).2⟩,rfl⟩
  · intro h
    obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp hs
    have u : S∈(Finset.univ : Finset (Fin k)).powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,sz⟩
    exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨_,u,rfl⟩,Finset.mem_image.mpr ⟨_,u,(edge_eq.mpr sub).symm⟩⟩

theorem missing (x y : Fin k → Fin m) :
    (plantEdges y \ plantEdges x).card=k.choose 2-(agrees x y).card.choose 2 := by
  have h := Finset.card_sdiff_add_card_inter (plantEdges y) (plantEdges x)
  rw [Finset.inter_comm (plantEdges y) (plantEdges x),overlap,Finset.card_image_of_injective _ (edge_inj x),
    Finset.card_powersetCard,count] at h
  omega

theorem same_of_full (x y : Fin k → Fin m) (h : (agrees x y).card=k) : x=y := by
  have full : agrees x y=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [h])
  funext i
  exact (Finset.mem_filter.mp (show i∈agrees x y by rw [full]; simp)).2

open scoped Classical in
theorem unique_cost (x : Fin k → Fin m) (p : ℝ) (lo : 0≤p) (hi : p≤1) :
    avg p (fun g => ind (¬clean (@plantEdges k m) x g)) ≤ (k.choose 2:ℝ)*p +
      ∑ S : Finset (Fin k), if S.card<k then (m:ℝ)^(k-S.card)*p^(k.choose 2-S.card.choose 2) else 0 := by
  classical
  have pre := plant (@plantEdges k m) x p lo hi
  rw [count] at pre
  refine pre.trans (add_le_add (le_refl _) ?_)
  let D := (Finset.univ : Finset (Fin k → Fin m)).erase x
  let F := fun (S : Finset (Fin k)) => p^(k.choose 2-S.card.choose 2)
  calc
    _ = ∑ y∈D, ∑ S : Finset (Fin k), if agrees x y=S then F S else 0 := by
      apply Finset.sum_congr rfl; intro y _
      simp [F,missing]
    _ = ∑ S : Finset (Fin k), ((D.filter (fun y => agrees x y=S)).card:ℝ)*F S := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro S _
      rw [←Finset.sum_filter]
      simp
    _ ≤ _ := by
      apply Finset.sum_le_sum; intro S _
      by_cases sz : S.card<k
      · rw [if_pos sz]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg lo _)
        have sub : D.filter (fun y => agrees x y=S) ⊆ Finset.univ.filter (fun y => agrees x y=S) :=
          fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hy).2⟩
        exact_mod_cast (Finset.card_le_card sub).trans (agreeingCount x S)
      · have empty : D.filter (fun y => agrees x y=S)=∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro y hy
          obtain ⟨yd,eq⟩ := Finset.mem_filter.mp hy
          have bound : S.card≤k := by simpa using Finset.card_le_univ S
          have same := same_of_full x y (by rw [eq]; omega)
          exact (Finset.mem_erase.mp yd).1 same.symm
        simp [sz,empty]

end CliquePlantBound.Colors
