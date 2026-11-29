import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18397
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def Hit (E : Finset (α × β)) (X : Finset α) (Y : Finset β) : Prop :=
  ∃ x ∈ X, ∃ y ∈ Y, (x,y) ∈ E

def linear (U : Finset α) (V : Finset β) (X : Finset α) (Y : Finset β) : Prop :=
  (∃ x ∈ X, x ∈ U) ∨ (∃ y ∈ Y, y ∈ V)

structure PoleCover (E : Finset (α × β)) (p : α) (l : β) (U : Finset α) (V : Finset β) : Prop where
  hole : (p,l) ∉ E
  cover : ∀ x y, (x,y)∈E → x∈U ∨ y∈V
  left : ∀ x∈U, (x,l)∈E
  right : ∀ y∈V, (p,y)∈E

theorem guardedHole (E : Finset (α × β)) (U : Finset α) (V : Finset β)
    (H : Finset α → Finset β → Prop)
    (mono : ∀ X Y X' Y', X ⊆ X' → Y ⊆ Y' → H X Y → H X' Y')
    (correct : ∀ X Y, Hit E X Y ↔ H X Y ∧ linear U V X Y)
    (p : α) (l : β) (bad : H {p} {l}) (hole : (p,l)∉E) : PoleCover E p l U V := by
  classical
  refine ⟨hole,?_,?_,?_⟩
  · intro x y xy
    have out := ((correct {x} {y}).mp ⟨x,by simp,y,by simp,xy⟩).2
    simpa [linear] using out
  · intro x hx
    have out := (correct {p,x} {l}).mpr ⟨mono {p} {l} _ _ (by simp) (by simp) bad, Or.inl ⟨x,by simp,hx⟩⟩
    simpa [Hit,hole] using out
  · intro y hy
    have out := (correct {p} {l,y}).mpr ⟨mono {p} {l} _ _ (by simp) (by simp) bad, Or.inr ⟨y,by simp,hy⟩⟩
    simpa [Hit,hole] using out

def nearby (E : Finset (α × β)) (e : α × β) : α ⊕ β → Prop :=
  Sum.elim (fun a => (a,e.2)∈E) (fun b => (e.1,b)∈E)

theorem guardPacking {E D : Finset (α × β)} {U : Finset α} {V : Finset β}
    (H : Finset α → Finset β → Prop)
    (mono : ∀ X Y X' Y', X ⊆ X' → Y ⊆ Y' → H X Y → H X' Y')
    (correct : ∀ X Y, Hit E X Y ↔ H X Y ∧ linear U V X Y)
    (sub : D ⊆ E) (sep : ∀ e∈D, ∀ f∈D, ∀ z, nearby E e z → nearby E f z → e=f)
    (X : Finset α) (Y : Finset β) (positive : H X Y) (wrong : ¬Hit E X Y) :
    D.card ≤ X.card + Y.card := by
  classical
  have cov (a : α) (b : β) (h : (a,b)∈E) : a∈U ∨ b∈V := by
    have h' := ((correct {a} {b}).mp ⟨a,by simp,b,by simp,h⟩).2
    simpa [linear] using h'
  have left (a : α) (u : a∈U) : ∃ y∈Y, (a,y)∈E := by
    have h := (correct (insert a X) Y).mpr
      ⟨mono X Y _ _ (Finset.subset_insert _ _) (Finset.Subset.rfl) positive,
       Or.inl ⟨a,Finset.mem_insert_self _ _,u⟩⟩
    obtain ⟨x,hx,y,hy,edge⟩ := h
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ⟨y,hy,edge⟩
    · exact (wrong ⟨x,hx,y,hy,edge⟩).elim
  have right (b : β) (v : b∈V) : ∃ x∈X, (x,b)∈E := by
    have h := (correct X (insert b Y)).mpr
      ⟨mono X Y _ _ (Finset.Subset.rfl) (Finset.subset_insert _ _) positive,
       Or.inr ⟨b,Finset.mem_insert_self _ _,v⟩⟩
    obtain ⟨x,hx,y,hy,edge⟩ := h
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact ⟨x,hx,edge⟩
    · exact (wrong ⟨x,hx,y,hy,edge⟩).elim
  let raw : (↥X ⊕ ↥Y) → (α ⊕ β) := Sum.elim (fun x => Sum.inl x.val) (fun y => Sum.inr y.val)
  have chooseTag (e : ↥D) : ∃ z : ↥X ⊕ ↥Y, nearby E e.val (raw z) := by
    rcases cov e.val.1 e.val.2 (sub e.property) with h|h
    · obtain ⟨y,hy,edge⟩ := left _ h
      exact ⟨Sum.inr ⟨y,hy⟩,edge⟩
    · obtain ⟨x,hx,edge⟩ := right _ h
      exact ⟨Sum.inl ⟨x,hx⟩,edge⟩
  choose tag hit using chooseTag
  have inject : Function.Injective tag := by
    intro e f eq
    exact Subtype.ext (sep e.val e.property f.val f.property (raw (tag e)) (hit e) (eq.symm ▸ hit f))
  simpa using Fintype.card_le_of_injective tag inject

theorem guardRedundant {E D : Finset (α × β)} {U : Finset α} {V : Finset β}
    (H : Finset α → Finset β → Prop)
    (mono : ∀ X Y X' Y', X ⊆ X' → Y ⊆ Y' → H X Y → H X' Y')
    (correct : ∀ X Y, Hit E X Y ↔ H X Y ∧ linear U V X Y)
    (sub : D⊆E) (sep : ∀ e∈D, ∀ f∈D, ∀ z, nearby E e z → nearby E f z → e=f)
    (degree : ∀ X Y, H X Y → ∃ X'⊆X, ∃ Y'⊆Y, H X' Y' ∧ X'.card+Y'.card<D.card) :
    ∀ X Y, H X Y ↔ Hit E X Y := by
  intro X Y
  constructor
  · intro accepted
    obtain ⟨X',sx,Y',sy,yes,small⟩ := degree X Y accepted
    by_contra wrong
    have bad : ¬Hit E X' Y' := by
      rintro ⟨x,hx,y,hy,edge⟩
      exact wrong ⟨x,sx hx,y,sy hy,edge⟩
    have bound := guardPacking H mono correct sub sep X' Y' yes bad
    omega
  · exact fun h => ((correct X Y).mp h).1

theorem possibleGuard (E : Finset (α × β)) (X : Finset α) (Y : Finset β)
    (ind : ¬Hit E X Y) (U : Finset α) (V : Finset β) :
    (∃ H : Finset α → Finset β → Prop,
      (∀ A B A' B', A⊆A' → B⊆B' → H A B → H A' B') ∧
      (∀ A B, Hit E A B ↔ H A B ∧ linear U V A B) ∧ H X Y) ↔
    (∀ a b, (a,b)∈E → a∈U ∨ b∈V) ∧
    (∀ a∈U, ∃ b∈Y, (a,b)∈E) ∧ (∀ b∈V, ∃ a∈X, (a,b)∈E) := by
  constructor
  · rintro ⟨H,mono,correct,yes⟩
    refine ⟨?_,?_,?_⟩
    · intro a b ab
      have h := ((correct {a} {b}).mp ⟨a,by simp,b,by simp,ab⟩).2
      simpa [linear] using h
    · intro a au
      have h := (correct (insert a X) Y).mpr
        ⟨mono _ _ _ _ (Finset.subset_insert _ _) (Finset.Subset.rfl) yes, Or.inl ⟨a,by simp,au⟩⟩
      obtain ⟨x,hx,b,hy,edge⟩ := h
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact ⟨b,hy,edge⟩
      · exact (ind ⟨x,hx,b,hy,edge⟩).elim
    · intro b bv
      have h := (correct X (insert b Y)).mpr
        ⟨mono _ _ _ _ (Finset.Subset.rfl) (Finset.subset_insert _ _) yes, Or.inr ⟨b,by simp,bv⟩⟩
      obtain ⟨a,hx,y,hy,edge⟩ := h
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact ⟨a,hx,edge⟩
      · exact (ind ⟨a,hx,y,hy,edge⟩).elim
  · rintro ⟨cov,ls,rs⟩
    let H (A : Finset α) (B : Finset β) : Prop := Hit E A B ∨ X⊆A ∧ Y⊆B
    refine ⟨H,?_,?_,Or.inr ⟨Finset.Subset.rfl,Finset.Subset.rfl⟩⟩
    · rintro A B A' B' aa bb (⟨x,hx,y,hy,edge⟩|⟨hx,hy⟩)
      · exact Or.inl ⟨x,aa hx,y,bb hy,edge⟩
      · exact Or.inr ⟨hx.trans aa,hy.trans bb⟩
    · intro A B
      constructor
      · intro hit
        refine ⟨Or.inl hit,?_⟩
        obtain ⟨x,hx,y,hy,edge⟩ := hit
        rcases cov x y edge with hu|hv
        · exact Or.inl ⟨x,hx,hu⟩
        · exact Or.inr ⟨y,hy,hv⟩
      · rintro ⟨out,guard⟩
        rcases out with hit|⟨xa,yb⟩
        · exact hit
        · rcases guard with ⟨a,ha,au⟩|⟨b,hb,bv⟩
          · obtain ⟨b,hy,edge⟩ := ls a au
            exact ⟨a,ha,b,yb hy,edge⟩
          · obtain ⟨a,hx,edge⟩ := rs b bv
            exact ⟨a,xa hx,b,hb,edge⟩
theorem matchingSize (E M : Finset (α × β)) (A : Finset (α)) (B : Finset (β))
    (sub : M ⊆ E) (row : Set.InjOn Prod.fst (M : Set (α × β))) (col : Set.InjOn Prod.snd (M : Set (α × β))) (cov : ∀ e ∈ E, e.1 ∈ A ∨ e.2 ∈ B) :
    M.card ≤ A.card + B.card := by
  classical
  let L := M.filter fun e => e.1 ∈ A
  let R := M \ L
  have ls : L ⊆ M := Finset.filter_subset _ _
  have rs : R ⊆ M := Finset.sdiff_subset
  have hl : L.image Prod.fst ⊆ A := by
    rintro _ hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp he).2
  have hr : R.image Prod.snd ⊆ B := by
    rintro _ hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨em,el⟩ := Finset.mem_sdiff.mp he
    exact (cov e (sub em)).resolve_left fun ea => el (Finset.mem_filter.mpr ⟨em,ea⟩)
  have hlc := Finset.card_le_card hl
  have hrc := Finset.card_le_card hr
  rw [Finset.card_image_of_injOn (fun x hx y hy eq => row (ls hx) (ls hy) eq)] at hlc
  rw [Finset.card_image_of_injOn (fun x hx y hy eq => col (rs hx) (rs hy) eq)] at hrc
  have total : R.card + L.card = M.card := Finset.card_sdiff_add_card_eq_card ls
  omega

variable [Fintype α] [Fintype β]
def rowN (E : Finset (α × β)) (p : α) : Finset β := Finset.univ.filter fun y => (p,y)∈E
def colN (E : Finset (α × β)) (l : β) : Finset α := Finset.univ.filter fun x => (x,l)∈E

theorem matchingDomination (E T : Finset (α × β)) (sub : T⊆E)
    (row : Set.InjOn Prod.fst (T : Set (α × β))) (col : Set.InjOn Prod.snd (T : Set (α × β)))
    {U : Finset α} {V : Finset β} {X : Finset α} {Y : Finset β} (wrong : ¬Hit E X Y)
    (realizable : ∃ H : Finset α → Finset β → Prop,
      (∀ A B A' B', A⊆A' → B⊆B' → H A B → H A' B') ∧
      (∀ A B, Hit E A B ↔ H A B ∧ linear U V A B) ∧ H X Y) :
    T.card ≤ (∑ a∈X, (rowN E a).card) + ∑ b∈Y, (colN E b).card := by
  classical
  obtain ⟨cov,hU,hV⟩ := (possibleGuard E X Y wrong U V).mp realizable
  have us : U ⊆ Y.biUnion (colN E) := by
    intro a ha
    obtain ⟨b,hy,ab⟩ := hU a ha
    exact Finset.mem_biUnion.mpr ⟨b,hy,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ab⟩⟩
  have vs : V ⊆ X.biUnion (rowN E) := by
    intro b hb
    obtain ⟨a,hx,ab⟩ := hV b hb
    exact Finset.mem_biUnion.mpr ⟨a,hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ab⟩⟩
  have l : U.card ≤ ∑ b∈Y,(colN E b).card := (Finset.card_le_card us).trans Finset.card_biUnion_le
  have r : V.card ≤ ∑ a∈X,(rowN E a).card := (Finset.card_le_card vs).trans Finset.card_biUnion_le
  have t := matchingSize E T U V sub row col (fun e he => cov _ _ he)
  omega

theorem regularDomination (d : ℕ) (E T : Finset (α × β)) (sub : T⊆E)
    (row : Set.InjOn Prod.fst (T : Set (α × β))) (col : Set.InjOn Prod.snd (T : Set (α × β)))
    (dr : ∀ a, (rowN E a).card≤d) (dc : ∀ b,(colN E b).card≤d)
    {U : Finset α} {V : Finset β} {X : Finset α} {Y : Finset β} (wrong : ¬Hit E X Y)
    (realizable : ∃ H : Finset α → Finset β → Prop,
      (∀ A B A' B', A⊆A' → B⊆B' → H A B → H A' B') ∧
      (∀ A B, Hit E A B ↔ H A B ∧ linear U V A B) ∧ H X Y) :
    T.card ≤ (X.card+Y.card)*d := by
  have floor := matchingDomination E T sub row col wrong realizable
  have left : (∑ a∈X,(rowN E a).card) ≤ X.card*d := by
    simpa using (Finset.sum_le_sum (s:=X) (fun a _ => dr a))
  have right : (∑ b∈Y,(colN E b).card) ≤ Y.card*d := by
    simpa using (Finset.sum_le_sum (s:=Y) (fun b _ => dc b))
  rw [Nat.add_mul]
  omega
def contamination {n : Nat} (E : Finset (Fin n × Fin n)) (X Y : Finset (Fin n)) : Prop :=
  ¬Hit E X Y ∧ ∃ U V : Finset (Fin n), ∃ H : Finset (Fin n) → Finset (Fin n) → Prop,
      (∀ A B A' B', A⊆A' → B⊆B' → H A B → H A' B') ∧
      (∀ A B, Hit E A B ↔ H A B ∧ linear U V A B) ∧ H X Y

theorem finiteGeometry {n d : Nat} (E : Finset (Fin n × Fin n)) (T : Finset (Fin n))
    (diag : ∀ x, (x,x)∈E) (row : ∀ x,(rowN E x).card≤d)
    (col : ∀ y,(colN E y).card≤d) (block : ∀ y,∃ x∈T,(x,y)∈E)
    (size : T.card=d) (cap : (d-1)*d<n) :
    (∀ X Y, contamination E X Y → d≤X.card+Y.card) ∧
    (∃ X Y, contamination E X Y ∧ X.card+Y.card=d) := by
  classical
  constructor
  · rintro X Y ⟨wrong,U,V,H,mono,correct,yes⟩
    let pair (i : Fin n) := (i,i)
    let M := Finset.univ.image pair
    have sub : M⊆E := by
      intro e he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      exact diag i
    have mat : Set.InjOn Prod.fst (M : Set (Fin n × Fin n)) ∧ Set.InjOn Prod.snd (M : Set (Fin n × Fin n)) := by
      constructor <;> rintro e he f hf eq <;> obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he <;>
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf <;> exact congrArg pair eq
    have bound := regularDomination d E M sub mat.1 mat.2 row col wrong (U:=U) (V:=V) ⟨H,mono,correct,yes⟩
    have count : M.card=n := by
      simp [M,Finset.card_image_of_injective _ (show Function.Injective pair from fun i j h => congrArg Prod.fst h)]
    rw [count] at bound
    by_contra! too
    have small : X.card+Y.card≤d-1 := by omega
    have := Nat.mul_le_mul_right d small
    omega
  · have wrong : ¬ Hit E T ∅ := by simp [Hit]
    refine ⟨T,∅,⟨wrong,∅,Finset.univ,?_⟩,by simpa using size⟩
    apply (possibleGuard E T ∅ wrong ∅ Finset.univ).mpr
    exact ⟨fun a b _ => Or.inr (Finset.mem_univ b),by simp,fun b _ => block b⟩

namespace Fano
def E : Finset (Fin 7 × Fin 7) := Finset.univ.filter fun e => e.2.val=(e.1.val+0)%7 ∨ e.2.val=(e.1.val+1)%7 ∨ e.2.val=(e.1.val+3)%7
def T : Finset (Fin 7) := colN E 0
theorem threshold : (∀ X Y, contamination E X Y → 3≤X.card+Y.card) ∧
    (∃ X Y, contamination E X Y ∧ X.card+Y.card=3) := by
  apply finiteGeometry E T
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide
end Fano
namespace OrderThree
def E : Finset (Fin 13 × Fin 13) := Finset.univ.filter fun e => e.2.val=(e.1.val+0)%13 ∨ e.2.val=(e.1.val+1)%13 ∨ e.2.val=(e.1.val+3)%13 ∨ e.2.val=(e.1.val+9)%13
def T : Finset (Fin 13) := colN E 0
theorem threshold : (∀ X Y, contamination E X Y → 4≤X.card+Y.card) ∧
    (∃ X Y, contamination E X Y ∧ X.card+Y.card=4) := by
  apply finiteGeometry E T
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide
end OrderThree
end PEqualNP.Outside.L_meta_18397
