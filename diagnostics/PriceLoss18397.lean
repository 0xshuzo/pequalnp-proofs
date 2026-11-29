import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18397.Sharp
abbrev I := Fin 10
def hit (E : Finset (I × I)) (X Y : Finset I) := ∃ p∈X, ∃ l∈Y, (p,l)∈E

def E : Finset (I × I) := ([(0,4),(0,5),(0,6),(1,4),(1,7),(1,8),(2,5),(2,7),(2,9),(3,6),(3,8),(3,9),(4,2),(4,3),(5,1),(5,3),(6,1),(6,2),(7,0),(7,3),(8,0),(8,2),(9,0),(9,1)] : List (I × I)).toFinset
def A : Finset (I × I) := ([(0,0),(1,1),(2,2),(3,3)] : List (I × I)).toFinset
def B : Finset (I × I) := ([(4,4),(5,5),(6,6),(7,7),(8,8),(9,9)] : List (I × I)).toFinset

set_option maxHeartbeats 0 in
theorem noSquare : ∀ p q l k : I, p≠q → l≠k → ¬((p,l)∈E ∧ (p,k)∈E ∧ (q,l)∈E ∧ (q,k)∈E) := by decide +kernel
theorem cross : ∀ e ∈ A, ∀ f ∈ B, (e.1,f.2)∈E ∨ (f.1,e.2)∈E := by decide +kernel

theorem exactly (X Y : Finset I) : hit E X Y ↔ (hit E X Y ∨ hit A X Y) ∧ (hit E X Y ∨ hit B X Y) := by
  constructor
  · exact fun h => ⟨Or.inl h,Or.inl h⟩
  · rintro ⟨e|⟨p,hp,l,hl,a⟩,e'|⟨q,hq,k,hk,b⟩⟩
    · exact e
    · exact e
    · exact e'
    · rcases cross (p,l) a (q,k) b with yes|yes
      · exact ⟨p,hp,k,hk,yes⟩
      · exact ⟨q,hq,l,hl,yes⟩

theorem dirty (x y : I) : ((hit E {x} {y} ∨ hit A {x} {y}) ∧ (x,y)∉E ↔ (x,y)∈A) ∧
    ((hit E {x} {y} ∨ hit B {x} {y}) ∧ (x,y)∉E ↔ (x,y)∈B) := by
  have da : Disjoint A E := by decide
  have db : Disjoint B E := by decide
  simp only [hit,Finset.mem_singleton,exists_eq_left]
  exact ⟨by grind [Finset.disjoint_left.mp da],by grind [Finset.disjoint_left.mp db]⟩

theorem diagonalCover (T : Finset (I × I)) (U V : Finset I) (diag : ∀ e∈T,e.1=e.2)
    (cov : ∀ e∈T,e.1∈U ∨ e.2∈V) : T.card≤U.card+V.card := by
  classical
  have sub : T.image Prod.fst ⊆ U∪V := by
    intro z h
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
    rcases cov e he with h|h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ ((diag e he).symm ▸ h)
  have pay := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn] at pay
  · exact pay.trans (Finset.card_union_le U V)
  · intro x hx y hy h
    exact Prod.ext h ((diag x hx).symm.trans (h.trans (diag y hy)))

theorem sizes (U V : Finset I) :
    ((∀ e∈A,e.1∈U ∨ e.2∈V) → 4≤U.card+V.card) ∧
    ((∀ e∈B,e.1∈U ∨ e.2∈V) → 6≤U.card+V.card) := by
  have a : A.card=4 := by decide
  have b : B.card=6 := by decide
  constructor
  · intro h
    rw [←a]
    exact diagonalCover A U V (by decide) h
  · intro h
    rw [←b]
    exact diagonalCover B U V (by decide) h

end PEqualNP.Outside.L_meta_18397.Sharp

namespace PEqualNP.Outside.L_meta_18397.Sharp
abbrev Vtx (d : Nat) := I ⊕ (I × Fin d)
def adj {d : Nat} : Vtx d → Vtx d → Prop
  | .inl p,.inl l => (p,l) ∈ E
  | .inl p,.inr b => p=b.1
  | .inr a,.inl l => a.1=l
  | .inr _,.inr _ => False

theorem leafRow {d} (a : I × Fin d) (l : Vtx d) (h : adj (.inr a) l) : l=.inl a.1 := by
  cases l with
  | inl b => exact congrArg Sum.inl h.symm
  | inr b => exact False.elim h

theorem leafCol {d} (p : Vtx d) (a : I × Fin d) (h : adj p (.inr a)) : p=.inl a.1 := by
  cases p with
  | inl b => exact congrArg Sum.inl h
  | inr b => exact False.elim h

theorem extendedNoSquare {d} (p q l k : Vtx d) (pq : p≠q) (lk : l≠k)
    (pl : adj p l) (pk : adj p k) (ql : adj q l) (qk : adj q k) : False := by
  cases p with
  | inr p => exact lk ((leafRow p l pl).trans (leafRow p k pk).symm)
  | inl p =>
    cases q with
    | inr q => exact lk ((leafRow q l ql).trans (leafRow q k qk).symm)
    | inl q =>
      cases l with
      | inr l => exact pq ((leafCol _ l pl).trans (leafCol _ l ql).symm)
      | inl l =>
        cases k with
        | inr k => exact pq ((leafCol _ k pk).trans (leafCol _ k qk).symm)
        | inl k => exact noSquare p q l k (fun e => pq (congrArg Sum.inl e))
            (fun e => lk (congrArg Sum.inl e)) ⟨pl,pk,ql,qk⟩

def label (i : Fin 4) : I := ⟨i.val,by omega⟩
theorem injLabel : Function.Injective label := fun _ _ h =>
  Fin.ext (congrArg (fun z : I => z.val) h)

theorem arbitraryLoss {d : Nat} (U V : Finset (Vtx d))
    (cov : ∀ i : Fin 4, Sum.inl (label i) ∈ U ∨ Sum.inl (label i) ∈ V) :
    ∃ (f : Fin 4 × Fin d → Vtx d × Vtx d), Function.Injective f ∧
      ∀ z, adj (f z).1 (f z).2 ∧ ((f z).1 ∈ U ∨ (f z).2 ∈ V) := by
  classical
  let f (z : Fin 4 × Fin d) : Vtx d × Vtx d :=
    if Sum.inl (label z.1) ∈ U then (.inl (label z.1),.inr (label z.1,z.2))
    else (.inr (label z.1,z.2),.inl (label z.1))
  refine ⟨f,?_,?_⟩
  · rintro ⟨i,j⟩ ⟨u,v⟩ h
    by_cases a : Sum.inl (label i) ∈ U <;> by_cases b : Sum.inl (label u) ∈ U <;>
      simp [f,a,b] at h <;> apply Prod.ext <;> first | apply injLabel; tauto | tauto
  · rintro ⟨i,j⟩
    by_cases a : Sum.inl (label i) ∈ U
    · simp [f,a,adj]
    · have b := (cov i).resolve_left a
      simp [f,a,b,adj]

end PEqualNP.Outside.L_meta_18397.Sharp
