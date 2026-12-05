import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_151_aux.PivotAncestry
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
abbrev Entry (V : Type) := Clause V × Option V

inductive Tagged (F : Set (Clause V)) : List (Entry V) → Prop where
  | nil : Tagged F []
  | ax {t C} : Tagged F t → C ∈ F → Tagged F ((C,none)::t)
  | res {t P N} (v : V) : Tagged F t → P ∈ t.map Prod.fst → N ∈ t.map Prod.fst →
      (v,true) ∈ P → (v,false) ∈ N →
      Tagged F ((P.erase (v,true) ∪ N.erase (v,false),some v)::t)

theorem tags_exist {F : Set (Clause V)} {π : List (Clause V)} (h : IsDerivation F π) :
    ∃ t, Tagged F t ∧ t.map Prod.fst=π := by
  induction h with
  | nil => exact ⟨[], .nil, rfl⟩
  | @ax π C d raw ih =>
    obtain ⟨t,ht,rfl⟩ := ih
    exact ⟨_,.ax ht raw,rfl⟩
  | @res π C D R d hc hd rule ih =>
    obtain ⟨t,ht,rfl⟩ := ih
    obtain ⟨v,hv,hw,rfl⟩ := rule
    exact ⟨_,.res v ht hc hd hv hw,rfl⟩

def Avoid (u : V) (C : Clause V) := ∀ l∈C, l.1 ≠ u

private theorem inherit_parent {u v : V} {s : Bool} {C R : Clause V}
    (free : Avoid u R) (off : v ≠ u) (sub : C.erase (v,s) ⊆ R) : Avoid u C := by
  intro l mem
  by_cases eq : l=(v,s)
  · subst l; exact off
  · exact free _ (sub (Finset.mem_erase.mpr ⟨eq,mem⟩))

private theorem pass {w : V→Bool} {C R : Clause V} {v : V} {s : Bool}
    (off : w v≠s) (sub : C.erase (v,s) ⊆ R) (h : ClauseSat w C) : ClauseSat w R := by
  obtain ⟨l,mem,val⟩ := h
  exact ⟨l, sub (Finset.mem_erase.mpr ⟨fun e => by subst l; exact off val,mem⟩),val⟩

theorem erased_sound {F : Set (Clause V)} {t : List (Entry V)} (hist : Tagged F t)
    (u : V) (w : V→Bool) (good : ∀ C∈F, Avoid u C → ClauseSat w C)
    (unread : ∀ C, (C,some u)∉t) :
    ∀ C∈t.map Prod.fst, Avoid u C → ClauseSat w C := by
  induction hist with
  | nil => simp
  | ax ht raw ih =>
    intro x hx free
    rcases List.mem_cons.mp hx with rfl|old
    · exact good _ raw free
    · exact ih (fun A h => unread A (List.Mem.tail _ h)) _ old free
  | @res t P N v ht hp hn vp vn ih =>
    intro x hx free
    have tail := ih (fun A h => unread A (List.Mem.tail _ h))
    rcases List.mem_cons.mp hx with rfl|old
    · have off : v ≠ u := by
        intro e; subst v; exact unread _ (List.Mem.head _)
      cases hv : w v with
      | false =>
        exact pass (by simp [hv]) Finset.subset_union_left
          (tail _ hp (inherit_parent free off Finset.subset_union_left))
      | true =>
        exact pass (by simp [hv]) Finset.subset_union_right
          (tail _ hn (inherit_parent free off Finset.subset_union_right))
    · exact tail _ old free

theorem sensitive {F : Set (Clause V)} {t : List (Entry V)} (hist : Tagged F t)
    (v : V) (a b : V→Bool) (same : ∀ i, i≠v → a i=b i)
    (raw : ∀ C∈F, ClauseSat a C ∨ ClauseSat b C)
    (marked : ∀ C, (C,some v)∈t → ClauseSat a C ∨ ClauseSat b C) :
    ∀ C∈t.map Prod.fst, ClauseSat a C ∨ ClauseSat b C := by
  induction hist with
  | nil => simp
  | ax ht hr ih =>
    intro C hc
    rcases List.mem_cons.mp hc with rfl|old
    · exact raw _ hr
    · exact ih (fun X m => marked X (List.Mem.tail _ m)) _ old
  | @res t P N i ht hp hn vp vn ih =>
    intro C hc
    have tail := ih (fun X m => marked X (List.Mem.tail _ m))
    rcases List.mem_cons.mp hc with rfl|old
    · by_cases e : i=v
      · subst i; exact marked _ (List.Mem.head _)
      · have ab := same i e
        cases ha : a i with
        | false =>
          have hb : b i=false := ab.symm.trans ha
          exact (tail _ hp).imp (pass (by simp [ha]) Finset.subset_union_left)
            (pass (by simp [hb]) Finset.subset_union_left)
        | true =>
          have hb : b i=true := ab.symm.trans ha
          exact (tail _ hn).imp (pass (by simp [ha]) Finset.subset_union_right)
            (pass (by simp [hb]) Finset.subset_union_right)
    · exact tail _ old

theorem common_false {F : Set (Clause V)} {t : List (Entry V)} (hist : Tagged F t)
    (empty : (∅ : Clause V)∈t.map Prod.fst) (v : V) (R : Clause V)
    (sameLabel : ∀ C, (C,some v)∈t → C=R)
    (a b : V→Bool) (same : ∀ i, i≠v → a i=b i)
    (raw : ∀ C∈F, ClauseSat a C ∨ ClauseSat b C) :
    ¬ClauseSat a R ∧ ¬ClauseSat b R := by
  have ne : ¬(ClauseSat a R ∨ ClauseSat b R) := by
    intro yes
    have h:=sensitive hist v a b same raw (fun C m => (sameLabel C m) ▸ yes) _ empty
    simpa [ClauseSat] using h
  exact ⟨fun h=>ne (.inl h),fun h=>ne (.inr h)⟩
end PEqualNP.Outside.L_pcx_151_aux.PivotAncestry
namespace PEqualNP.Outside.L_pcx_151_aux.PivotBoard
open PEqualNP.ProofComplexity Finset
abbrev V := Fin 4 × Fin 3
def pigeon (m n : Nat) (i : Fin m) : Clause (Fin m × Fin n) := univ.image (fun j => ((i,j),true))
def collision (m n : Nat) (i k : Fin m) (j : Fin n) : Clause (Fin m × Fin n) :=
  {((i,j),false),((k,j),false)}
def raw (m n : Nat) : Finset (Clause (Fin m × Fin n)) :=
  (univ.image (pigeon m n)) ∪
    ((univ.filter (fun v : Fin m × Fin m × Fin n => v.1≠v.2.1)).image
       (fun v => collision m n v.1 v.2.1 v.2.2))
theorem raw_spec {m n : Nat} {C : Clause (Fin m×Fin n)} : C∈raw m n ↔ C∈PHP m n := by
  simp only [raw,mem_union,mem_image,mem_univ,mem_filter,true_and]
  constructor
  · rintro (⟨i,rfl⟩|⟨⟨i,k,j⟩,ne,rfl⟩)
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨i,k,j,ne,rfl⟩
  · rintro (⟨i,rfl⟩|⟨i,k,j,ne,rfl⟩)
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨⟨i,k,j⟩,ne,rfl⟩

def missing : Array Nat := #[2184,1288,2128,784,1120,672,2184,1288,2128,784,1120,672,2184,1288,2128,784,1120,672,2177,1281,2114,770,1092,644,2177,1281,2114,770,1092,644,2177,1281,2114,770,1092,644,2065,1057,2058,546,1036,532,2065,1057,2058,546,1036,532,2065,1057,2058,546,1036,532,273,161,266,98,140,84,273,161,266,98,140,84,273,161,266,98,140,84]
def matchWords : Array Nat := #[0,0,0,2177,2177,2177,2065,2065,2065,273,273,273,0,0,0,2114,2114,2114,2058,2058,2058,266,266,266,0,0,0,1092,1092,1092,1036,1036,1036,140,140,140,2184,2184,2184,0,0,0,2058,2058,2058,266,266,266,2128,2128,2128,0,0,0,2065,2065,2065,273,273,273,1120,1120,1120,0,0,0,1057,1057,1057,161,161,161,2128,2128,2128,2114,2114,2114,0,0,0,98,98,98,2184,2184,2184,2177,2177,2177,0,0,0,161,161,161,1288,1288,1288,1281,1281,1281,0,0,0,273,273,273,784,784,784,770,770,770,546,546,546,0,0,0,1288,1288,1288,1281,1281,1281,1057,1057,1057,0,0,0,2184,2184,2184,2177,2177,2177,2065,2065,2065,0,0,0]

def idx (v:V) := 3*v.1.val+v.2.val
def read (w:Nat) (v:V) := w.testBit (idx v)
def left (v:V) (j:Fin 6) := read (missing[6*idx v+j.val]!)
def right (v:V) (j:Fin 6) (i:V) := if i=v then true else left v j i
def matchBoard (v u:V) := read (matchWords[12*idx v+idx u]!)
def escape (u:V) (C:Clause V) := ∀ l∈C,l.1≠u
def rest (v:V) (l:V×Bool) := l.1.1=v.1 ∧ l.1≠v ∧ l.2=true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge_raw : ∀ v:V,∀ j:Fin 6,∀ C∈raw 4 3, ClauseSat (left v j) C ∨ ClauseSat (right v j) C := by
  simp only [ClauseSat]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem common_bits : ∀ v:V, ∀ l:V×Bool,
    (∀ j:Fin 6,left v j l.1≠l.2 ∧ right v j l.1≠l.2) → rest v l := by
  unfold rest
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem match_raw : ∀ v u:V,v.1≠u.1 → ∀ C∈raw 4 3, escape u C → ClauseSat (matchBoard v u) C := by
  simp only [escape,ClauseSat]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem match_rest : ∀ v u:V,v.1≠u.1 → ∀ l:V×Bool, rest v l → matchBoard v u l.1≠l.2 := by
  unfold rest
  decide +kernel

end PEqualNP.Outside.L_pcx_151_aux.PivotBoard
namespace PEqualNP.Outside.L_pcx_151_aux.SinglePivot
open PEqualNP.ProofComplexity PivotAncestry PivotBoard
open Finset

theorem shape {t:List (Entry V)} (hist:Tagged (PHP 4 3) t)
    (endp:(∅:Clause V)∈t.map Prod.fst) (v:V) (R:Clause V)
    (only:∀ C, (C,some v)∈t → C=R) : ∀ l∈R, rest v l := by
  intro l hl
  apply common_bits v l
  intro j
  have h:=common_false hist endp v R only (left v j) (right v j)
    (fun i ne => by simp [right,ne]) (fun C m => edge_raw v j C (raw_spec.mpr m))
  exact ⟨fun e=>h.1 ⟨l,hl,e⟩,fun e=>h.2 ⟨l,hl,e⟩⟩

theorem predecessor {R:Clause V} {t:List (Entry V)} (v u:V) (off:v.1≠u.1)
    (hist:Tagged (PHP 4 3) ((R,some v)::t)) (tight:∀ l∈R, rest v l) :
    ∃ C, (C,some u)∈t := by
  by_contra! no
  have free : Avoid u R := by
    intro l hl eq
    exact off ((tight l hl).1.symm.trans (congrArg Prod.fst eq))
  have banned : ∀ C,(C,some u)∉(R,some v)::t := by
    intro C h
    rcases List.mem_cons.mp h with e|m
    · have uv : u=v := Option.some.inj (congrArg Prod.snd e)
      exact off (congrArg Prod.fst uv.symm)
    · exact no C m
  obtain ⟨l,hl,val⟩:= erased_sound hist u (matchBoard v u)
    (fun C m cl => match_raw v u off C (raw_spec.mpr m) cl) banned R (List.Mem.head _) free
  exact (match_rest v u off l (tight l hl)) val

theorem traces {W:Type} [DecidableEq W] {F:Set (Clause W)} {t:List (Entry W)}
    (hist:Tagged F t) (a b:W×Bool) (raw:∀ C∈F, a∈C → b∈C)
    (no:∀ C,(C,some b.1)∉t) : ∀ C∈t.map Prod.fst, a∈C → b∈C := by
  induction hist with
  | nil => simp
  | ax h hr ih =>
    intro C hc ha
    rcases List.mem_cons.mp hc with rfl|old
    · exact raw _ hr ha
    · exact ih (fun A m => no A (List.Mem.tail _ m)) _ old ha
  | @res t P N k h hp hn vp vn ih =>
    intro C hc ha
    have tail := ih (fun A m => no A (List.Mem.tail _ m))
    rcases List.mem_cons.mp hc with rfl|old
    · have off : b.1≠k := by
        intro e; subst k; exact no _ (List.Mem.head _)
      rcases mem_union.mp ha with ap|an
      · exact mem_union_left _ (mem_erase.mpr ⟨fun e=>off (congrArg Prod.fst e),
          tail _ hp (mem_erase.mp ap).2⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨fun e=>off (congrArg Prod.fst e),
          tail _ hn (mem_erase.mp an).2⟩)
    · exact tail _ old ha

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem positive_source : ∀ v w:V,w.1=v.1 → ∀ C∈raw 4 3,
    (w,true)∈C → (v,true)∈C := by decide +kernel

theorem negative_is_unit {P N:Clause V} {t:List (Entry V)} (hist:Tagged (PHP 4 3) t)
    (hn:N∈t.map Prod.fst) (v:V) (vn:(v,false)∈N)
    (no:∀ C,(C,some v)∉t)
    (tight:∀ l∈P.erase (v,true) ∪ N.erase (v,false), rest v l) :
    N={(v,false)} := by
  apply Finset.Subset.antisymm
  · intro l hl
    by_cases eq:l=(v,false)
    · exact mem_singleton.mpr eq
    have hr:=tight l (mem_union_right _ (mem_erase.mpr ⟨eq,hl⟩))
    have hx:(l.1,true)∈N := by simpa only [← hr.2.2,Prod.mk.eta] using hl
    have hv:=traces hist (l.1,true) (v,true)
      (fun C m => positive_source v l.1 hr.1 C (raw_spec.mpr m)) no N hn hx
    have hv' := tight (v,true) (mem_union_right _ (mem_erase.mpr ⟨by simp,hv⟩))
    exact False.elim (hv'.2.1 rfl)
  · exact singleton_subset_iff.mpr vn

theorem no_two_shapes {t:List (Entry V)} (hist:Tagged (PHP 4 3) t) (v u:V)
    (off:v.1≠u.1)
    (vs:∀ C,(C,some v)∈t → ∀ l∈C,rest v l)
    (us:∀ C,(C,some u)∈t → ∀ l∈C,rest u l) :
    ∀ C, (C,some v)∉t ∧ (C,some u)∉t := by
  induction hist with
  | nil => simp
  | ax ht raw ih =>
    have before:=ih (fun C m=>vs C (List.Mem.tail _ m)) (fun C m=>us C (List.Mem.tail _ m))
    intro C
    constructor
    · intro m
      rcases List.mem_cons.mp m with e|h
      · cases e
      · exact (before C).1 h
    · intro m
      rcases List.mem_cons.mp m with e|h
      · cases e
      · exact (before C).2 h
  | @res t P N k ht hp hn vp vn ih =>
    have before:=ih (fun C m=>vs C (List.Mem.tail _ m)) (fun C m=>us C (List.Mem.tail _ m))
    let C:=P.erase (k,true) ∪ N.erase (k,false)
    have hnew : Tagged (PHP 4 3) ((C,some k)::t) := .res k ht hp hn vp vn
    have nv : k≠v := by
      rintro rfl
      obtain ⟨A,hit⟩:=predecessor k u off hnew (vs _ (List.Mem.head _))
      exact (before A).2 hit
    have nu : k≠u := by
      rintro rfl
      obtain ⟨A,hit⟩:=predecessor k v off.symm hnew (us _ (List.Mem.head _))
      exact (before A).1 hit
    intro A
    constructor
    · intro m
      rcases List.mem_cons.mp m with eq|h
      · exact nv (Option.some.inj (congrArg Prod.snd eq)).symm
      · exact (before A).1 h
    · intro m
      rcases List.mem_cons.mp m with eq|h
      · exact nu (Option.some.inj (congrArg Prod.snd eq)).symm
      · exact (before A).2 h

theorem two_unique {t:List (Entry V)} (hist:Tagged (PHP 4 3) t)
    (endp:(∅:Clause V)∈t.map Prod.fst) (v u:V) (R S:Clause V)
    (onlyv:∀ C,(C,some v)∈t → C=R) (onlyu:∀ C,(C,some u)∈t → C=S) : v.1=u.1 := by
  by_contra off
  have sv:=shape hist endp v R onlyv
  have su:=shape hist endp u S onlyu
  have absent:=no_two_shapes hist v u off
    (fun C m => (onlyv C m) ▸ sv) (fun C m => (onlyu C m) ▸ su)
  have h:=sensitive hist v (left v 0) (right v 0) (fun i ne=>by simp [right,ne])
    (fun C m=>edge_raw v 0 C (raw_spec.mpr m))
    (fun C m=>False.elim ((absent C).1 m)) _ endp
  simpa [ClauseSat] using h

end PEqualNP.Outside.L_pcx_151_aux.SinglePivot
