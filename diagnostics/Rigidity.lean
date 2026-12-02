import PEqualNP.Defs

namespace AffineInterface18894
open PEqualNP.HeptadCover
abbrev I := Fin 13
def affine : Finset I := (singerLines3 0)ᶜ
def row (p : I) : Finset I := Finset.univ.filter (fun l => l ≠ 0 ∧ p ∈ singerLines3 l)
def col (l : I) : Finset I := affine.filter (fun p => l ∈ row p)
def flags : Finset (I × I) := (affine ×ˢ Finset.univ).filter (fun t => t.2 ∈ row t.1)
theorem geo : flags.card=36 ∧ (∀p∈affine,(row p).card=4) ∧ (∀ l,(col l).card≤3) ∧
    (∀p q : I,p≠q → ((row p) ∩ (row q)).card≤1) := by decide +kernel

variable {J : Type} [DecidableEq J]
abbrev Fn := Finset I → Bool
def bright (f : Fn) := Finset.univ.filter (fun l : I => f {l}=true)
def dark (f : Fn) := affine.filter (fun p => f (row p)ᶜ=false)
def box (f : Fn) := dark f ×ˢ bright f

theorem below {f : Fn} (hm : Monotone f) {p : I} (hp : p∈dark f) : bright f⊆row p := by
  intro l hl
  obtain ⟨_,z⟩ := Finset.mem_filter.mp hp
  obtain ⟨_,b⟩ := Finset.mem_filter.mp hl
  by_contra no
  have sub : ({l} : Finset I) ⊆ (row p)ᶜ := (Finset.singleton_subset_iff).mpr (Finset.mem_compl.mpr no)
  have k := hm sub
  rw [b,z] at k
  contradiction

theorem shape {f : Fn} (hm : Monotone f) :
    (box f).card ≤ 4 ∧ (4 ≤ (box f).card → ∃p ∈ affine, dark f={p} ∧ bright f=row p ∧
      ∀ s, f s=true ↔ ∃ l∈s,l∈row p) := by
  classical
  have bsmall : (bright f).card ≤ 1 → (box f).card ≤ 3 := by
    intro hb
    by_cases nz : (bright f).Nonempty
    · obtain ⟨l,hl⟩ := nz
      have ds : dark f ⊆ col l := by
        intro p hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,below hm hp hl⟩
      have c := (Finset.card_le_card ds).trans (geo.2.2.1 l)
      rw [box,Finset.card_product]
      nlinarith [Nat.mul_le_mul c hb]
    · have e := Finset.not_nonempty_iff_eq_empty.mp nz
      simp [box,e]
  by_cases hb : (bright f).card ≤ 1
  · have h:=bsmall hb
    exact ⟨by omega,by omega⟩
  have unique : ∀p∈dark f,∀q∈dark f,p=q := by
    intro p hp q hq
    by_contra ne
    have sub : bright f ⊆ row p ∩ row q := Finset.subset_inter (below hm hp) (below hm hq)
    exact hb ((Finset.card_le_card sub).trans (geo.2.2.2 p q ne))
  by_cases nz : (dark f).Nonempty
  · obtain ⟨p,hp⟩ := nz
    have hd : dark f={p} := by
      ext q
      constructor
      · exact fun h => Finset.mem_singleton.mpr (unique q h p hp)
      · intro h
        simpa [Finset.mem_singleton.mp h] using hp
    have pa : p∈affine := (Finset.mem_filter.mp hp).1
    have hrow := geo.2.1 p pa
    have sub := below hm hp
    have eqcard : (box f).card=(bright f).card := by simp [box,hd]
    refine ⟨by rw [eqcard,←hrow]; exact Finset.card_le_card sub,?_⟩
    intro big
    have eq : bright f=row p := Finset.eq_of_subset_of_card_le sub (by omega)
    refine ⟨p,pa,hd,eq,?_⟩
    intro s
    constructor
    · intro yes
      by_contra! bad
      have low : s ⊆ (row p)ᶜ := fun l hl => Finset.mem_compl.mpr (bad l hl)
      have k := hm low
      rw [yes,(Finset.mem_filter.mp hp).2] at k
      contradiction
    · rintro ⟨l,hl,hr⟩
      have mem : l∈bright f := eq ▸ hr
      have b := (Finset.mem_filter.mp mem).2
      have k := hm (Finset.singleton_subset_iff.mpr hl)
      rw [b] at k
      cases h : f s with
      | true => rfl
      | false => exact ((by decide : ¬true ≤ false) (by simpa only [h] using k)).elim
  · have e := Finset.not_nonempty_iff_eq_empty.mp nz
    simp [box,e]

theorem width (J0 : Finset J) (f : J→Fn) (mono : ∀j∈J0,Monotone (f j))
    (covers : flags ⊆ J0.biUnion (fun j=>box (f j))) :
    9 ≤ J0.card ∧ (J0.card≤9 → ∀j∈J0, ∃p∈affine,dark (f j)={p} ∧ bright (f j)=row p ∧
      ∀ s, f j s=true ↔ ∃l∈s,l∈row p) := by
  classical
  have cover := (Finset.card_le_card covers).trans (Finset.card_biUnion_le)
  rw [geo.1] at cover
  have bound : ∑ j∈J0,(box (f j)).card ≤ J0.card*4 := by
    calc
      _ ≤ ∑ _j∈J0,4 := Finset.sum_le_sum fun j hj => (shape (mono j hj)).1
      _ = _ := by simp
  refine ⟨by omega,?_⟩
  intro cap j hj
  apply (shape (mono j hj)).2
  have rest : ∑ i∈J0.erase j,(box (f i)).card ≤ (J0.erase j).card*4 := by
    calc
      _ ≤ ∑ _i∈J0.erase j,4 := Finset.sum_le_sum fun i hi =>
        (shape (mono i (Finset.mem_of_mem_erase hi))).1
      _ = _ := by simp
  have sum := Finset.sum_erase_add J0 (fun i=>(box (f i)).card) hj
  have card := Finset.card_erase_add_one hj
  omega
end AffineInterface18894

namespace AffineInterface18894
variable {J K : Type} [Fintype J] [DecidableEq J]
theorem separates (f : J→Fn) (g : K→I→Fn) (D : I → ((J⊕K)→Bool) → Bool)
    (mono : ∀p,Monotone (D p))
    (openGate : ∀k p, p∈affine → g k p ((row p)ᶜ)=true)
    (correct : ∀p∈affine,∀s,D p (Sum.elim (fun j=>f j s) (fun k=>g k p s)) =
      decide (∃l∈s,l∈row p)) :
    flags ⊆ (Finset.univ : Finset J).biUnion (fun j=>box (f j)) := by
  classical
  intro t ht
  let p:=t.1
  let l:=t.2
  have hp : p∈affine := (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  have hl : l∈row p := (Finset.mem_filter.mp ht).2
  by_contra absent
  have h : Sum.elim (fun j=>f j {l}) (fun k=>g k p {l}) ≤
      Sum.elim (fun j=>f j (row p)ᶜ) (fun k=>g k p (row p)ᶜ) := by
    intro x
    cases x with
    | inl i =>
      change f i {l} ≤ f i (row p)ᶜ
      cases a : f i {l} <;> cases b : f i (row p)ᶜ <;> try decide
      exfalso
      apply absent
      apply Finset.mem_biUnion.mpr
      refine ⟨i,Finset.mem_univ i,Finset.mem_product.mpr ⟨?_,?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨hp,b⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ l,a⟩
    | inr k =>
      change g k p {l} ≤ g k p (row p)ᶜ
      rw [openGate k p hp]
      cases g k p {l} <;> decide
  have inconsistent := mono p h
  rw [correct p hp,correct p hp] at inconsistent
  have yes : ∃u∈({l} : Finset I),u∈row p := ⟨l,by simp,hl⟩
  have no : ¬∃u∈(row p)ᶜ,u∈row p := by
    rintro ⟨u,h,n⟩
    exact Finset.mem_compl.mp h n
  have a : decide (∃u∈({l} : Finset I),u∈row p)=true := by simp [hl]
  have b : decide (∃u∈(row p)ᶜ,u∈row p)=false := by simp
  rw [a,b] at inconsistent
  exact (by decide : ¬true≤false) inconsistent
end AffineInterface18894

namespace AffineInterface18894
abbrev Directions : Fin 4 → I := ![0,1,3,9]
theorem blockedFull : ∀p∈affine,∀d : Fin 4,2 ≤ ((row (Directions d))∩(row p)ᶜ).card := by decide +kernel
theorem physicalRigidity {J : Type} [Fintype J] [DecidableEq J]
    (f : J→Fn) (fm : ∀j,Monotone (f j)) (g : Fin 8→I→Fn)
    (D : I → ((J⊕Fin 8)→Bool) → Bool) (mono : ∀p,Monotone (D p))
    (mate : ∀k p s,2 ≤ ((row (Directions ⟨k.val/2,by omega⟩))∩s).card → g k p s=true)
    (correct : ∀p∈affine,∀s,D p (Sum.elim (fun j=>f j s) (fun k=>g k p s)) =
      decide (∃l∈s,l∈row p)) :
    9≤Fintype.card J ∧ (Fintype.card J≤9 → ∀j,∃p∈affine,∀s,f j s=true ↔ ∃l∈s,l∈row p) := by
  classical
  have covers := separates f g D mono (fun k p hp=>mate k p _ (blockedFull p hp _)) correct
  obtain ⟨atleast,eq⟩ := width (Finset.univ : Finset J) f (fun j _=>fm j) covers
  refine ⟨by simpa using atleast,?_⟩
  intro bound j
  obtain ⟨p,hp,_,_,fn⟩ := eq (by simpa using bound) j (Finset.mem_univ _)
  exact ⟨p,hp,fn⟩
end AffineInterface18894
