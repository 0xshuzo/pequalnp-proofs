import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_167.TwoTags
open PEqualNP.ProofComplexity Finset
variable {W : Type} [DecidableEq W]
def join (P Q : Clause W) (w : W) := P.erase (w,true) ∪ Q.erase (w,false)
inductive History (F : Set (Clause W)) : List (Clause W) → List (W × Clause W) → Prop
  | nil : History F [] []
  | ax {t s C} : History F t s → C∈F → History F (C::t) s
  | res {t s P Q w} : History F t s → P∈t → Q∈t → (w,true)∈P → (w,false)∈Q →
    History F (join P Q w::t) ((w,join P Q w)::s)

theorem annotate {F : Set (Clause W)} {t} (d : IsDerivation F t) : ∃ s, History F t s := by
  induction d with
  | nil => exact ⟨_,.nil⟩
  | ax d h ih => obtain ⟨s,w⟩ := ih; exact ⟨s,.ax w h⟩
  | res d p q r ih =>
    obtain ⟨s,h⟩ := ih
    obtain ⟨v,a,b,rfl⟩ := r
    exact ⟨_,.res h p q a b⟩

private theorem fromParent (a : W → Bool) {C R : Clause W} {v : W} {b : Bool}
    (inc : C.erase (v,b) ⊆ R) (miss : a v ≠ b) (sc : ClauseSat a C) : ClauseSat a R := by
  obtain ⟨q,m,h⟩ := sc
  exact ⟨q,inc (mem_erase.mpr ⟨by rintro rfl; exact miss h,m⟩),h⟩

theorem sound {F : Set (Clause W)} {t s} (d : History F t s) (a : W → Bool)
    (sat : ∀ C∈F,ClauseSat a C) : ∀ C∈t, ClauseSat a C := by
  induction d with
  | nil => simp
  | ax d m ih => intro c h; rcases List.mem_cons.mp h with rfl|h; exact sat _ m; exact ih _ h
  | @res t s P Q w d p q _ _ ih =>
    intro c h
    rcases List.mem_cons.mp h with rfl|h
    · cases hw : a w with
      | false => exact fromParent (C:=P) a (fun _ z => mem_union_left _ z) (by simp [hw]) (ih _ p)
      | true => exact fromParent (C:=Q) a (fun _ z => mem_union_right _ z) (by simp [hw]) (ih _ q)
    · exact ih _ h

theorem shared {F : Set (Clause W)} {t s} (d : History F t s) (K : Clause W → Prop)
    (a b : W → Bool) (axok : ∀ C∈F, ClauseSat a C ∨ ClauseSat b C)
    (skip : ∀ C∈t, ¬K C → ClauseSat a C ∨ ClauseSat b C)
    (agree : ∀ z∈s,K z.2 → a z.1=b z.1) : ∀ C∈t, ClauseSat a C ∨ ClauseSat b C := by
  induction d with
  | nil => simp
  | ax d m ih =>
    intro c h
    rcases List.mem_cons.mp h with rfl|h
    · exact axok _ m
    · exact ih (fun Z hz => skip Z (List.mem_cons_of_mem _ hz)) agree c h
  | @res t s P Q w d p q _ _ ih =>
    have prev := ih (fun Z hz => skip Z (List.mem_cons_of_mem _ hz))
      (fun z hz => agree z (List.mem_cons_of_mem _ hz))
    intro c m
    rcases List.mem_cons.mp m with rfl|m
    · by_cases use : K (join P Q w)
      · have eq := agree (w,join P Q w) (by simp) use
        change a w=b w at eq
        cases va : a w with
        | false =>
          rcases prev P p with h|h
          · exact Or.inl (fromParent (C:=P) a (fun _ z => mem_union_left _ z) (by simp [va]) h)
          · exact Or.inr (fromParent (C:=P) b (fun _ z => mem_union_left _ z) (by simp [←eq,va]) h)
        | true =>
          rcases prev Q q with h|h
          · exact Or.inl (fromParent (C:=Q) a (fun _ z => mem_union_right _ z) (by simp [va]) h)
          · exact Or.inr (fromParent (C:=Q) b (fun _ z => mem_union_right _ z) (by simp [←eq,va]) h)
      · exact skip _ (by simp) use
    · exact prev c m

end PEqualNP.Outside.L_pcx_167.TwoTags
namespace PEqualNP.Outside.L_pcx_167.TwoTags
open PEqualNP.ProofComplexity Finset
abbrev Cell := Fin 5 × Fin 4
abbrev Sheet := Clause Cell
def row (i : Fin 5) : Sheet := univ.image fun j => ((i,j),true)
def coll (i k : Fin 5) (j : Fin 4) : Sheet := {((i,j),false),((k,j),false)}
def bank : Finset Sheet :=
  ((univ.filter fun i : Fin 5 => i.val < 3).image row) ∪
  ((univ.filter fun z : Fin 5 × Fin 5 × Fin 4 => z.1 ≠ z.2.1).image fun z => coll z.1 z.2.1 z.2.2)
def first : Cell := (3,0)
def second : Cell := (4,1)
def G : Sheet := {(first,false),(second,false)}
def world (n : Nat) (i : Cell) := n.testBit (4*i.1.val+i.2.val)
def lefts : Finset Nat := {137282,136322,137252,135812,136232,135752}
def rights : Finset Nat := {137281,136321,137236,135556,136216,135496}
def mixed (C : Sheet) : Prop := (first,false)∈C ∧ (second,false)∈C ∧
  ∀ z : Cell,(z,false)∈C → 3≤z.1.val → z=first ∨ z=second

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem leftModel : ∀ n∈lefts, ∀ C∈bank, ∃ q∈C,
    Function.update (world n) second false q.1=q.2 := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem rightModel : ∀ n∈rights, ∀ C∈bank, ∃ q∈C,
    Function.update (world n) first false q.1=q.2 := by decide
private theorem leftBits : ∀ n∈lefts, world n first=true ∧ world n second=true ∧
    ∀ z∈(univ : Finset Cell), 3≤z.1.val → z≠first → z≠second → world n z=false := by decide
private theorem rightBits : ∀ n∈rights, world n first=true ∧ world n second=true := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem overlap : ∀ x∈(univ : Finset Cell), ∀ y∈(univ : Finset Cell),
    ∃ n∈lefts, ∃ m∈rights, world n x=world m x ∧ world n y=world m y := by decide

private theorem transfer (a : Cell → Bool) (x : Cell) (C : Sheet)
    (miss : (x,false)∉C) (h : ClauseSat (Function.update a x false) C) : ClauseSat a C := by
  obtain ⟨⟨z,b⟩,mem,e⟩ := h
  by_cases same : z=x
  · subst z
    have eq : false=b := by simpa using e
    subst b
    exact False.elim (miss mem)
  · exact ⟨_,mem,by simpa [Function.update_of_ne same] using e⟩

private theorem bankNot (C : Sheet) (h : C∈bank) : ¬mixed C := by
  intro mix
  rcases mem_union.mp h with l|r
  · obtain ⟨i,_,rfl⟩ := mem_image.mp l
    have m : (first,false) ∈ (univ : Finset (Fin 4)).image (fun j => ((i,j),true)) := mix.1
    obtain ⟨j,_,e⟩ := mem_image.mp m
    cases e
  · obtain ⟨⟨i,k,j⟩,_,rfl⟩ := mem_image.mp r
    have col : ∀ z∈coll i k j, z.1.2 = j := by
      intro z m
      change z ∈ {((i,j),false),((k,j),false)} at m
      rcases mem_insert.mp m with e|e
      · subst z; rfl
      · have ez := mem_singleton.mp e
        subst z; rfl
    have left := col (first,false) mix.1
    have right := col (second,false) mix.2.1
    exact (by decide : (0:Fin 4) ≠ 1) (left.trans right.symm)

private theorem off (C : Sheet) {n m : Nat} (hn : n∈lefts) (hm : m∈rights)
    (le : ClauseSat (Function.update (world n) second false) C)
    (ri : ClauseSat (Function.update (world m) first false) C) (skip : ¬mixed C) :
    ClauseSat (world n) C ∨ ClauseSat (world m) C := by
  by_cases a : (first,false)∈C
  · by_cases b : (second,false)∈C
    · by_contra fail
      apply skip
      refine ⟨a,b,?_⟩
      intro z mz large
      by_cases z1 : z=first
      · exact Or.inl z1
      by_cases z2 : z=second
      · exact Or.inr z2
      exact False.elim (fail (Or.inl ⟨_,mz,(leftBits n hn).2.2 z (mem_univ _) large z1 z2⟩))
    · exact Or.inl (transfer _ _ _ b le)
  · exact Or.inr (transfer _ _ _ a ri)

theorem privatePivots {t : List Sheet} (d : IsDerivation (↑bank) t) (endIn : G∈t) :
    ∃ s, History (↑bank) t s ∧ ∀ x y : Cell, ∃ z∈s,
      mixed z.2 ∧ z.1≠x ∧ z.1≠y := by
  obtain ⟨s,h⟩ := annotate d
  refine ⟨s,h,?_⟩
  intro x y
  obtain ⟨n,ln,m,rm,ex,ey⟩ := overlap x (mem_univ _) y (mem_univ _)
  have lh := sound h _ (leftModel n ln)
  have rh := sound h _ (rightModel m rm)
  by_contra absent
  have agree : ∀ z∈s, mixed z.2 → world n z.1=world m z.1 := by
    intro z mz mix
    by_cases px : z.1=x
    · simpa only [px] using ex
    by_cases py : z.1=y
    · simpa only [py] using ey
    exact False.elim (absent ⟨z,mz,mix,px,py⟩)
  have found := shared h mixed (world n) (world m)
    (fun C raw => off C ln rm (leftModel n ln C raw) (rightModel m rm C raw) (bankNot C raw))
    (fun C mt => off C ln rm (lh C mt) (rh C mt)) agree G endIn
  have noG (a : Cell → Bool) (f : a first=true) (k : a second=true) : ¬ClauseSat a G := by
    simp [ClauseSat,G,f,k]
  exact found.elim (noG _ (leftBits n ln).1 (leftBits n ln).2.1)
    (noG _ (rightBits m rm).1 (rightBits m rm).2)
end PEqualNP.Outside.L_pcx_167.TwoTags
