import PEqualNP.Defs

namespace PEqualNP.Outside.BasisAccount
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
abbrev LC (V : Type) := LinClause V
def holds (x : V → Bool) (S : Finset (LC V)) := ∀ c∈S,LinClauseSat x c
def avail (B : Finset (LC V)) (π : List (LC V)) (c : LC V) := c∈B ∨ c∈π

inductive Tail (B : Finset (LC V)) : Nat → List (LC V) → Prop where
| nil : Tail B 0 []
| step {k π c} (d : Tail B k π) (P : Finset (LC V))
    (earlier : ∀t∈P,avail B π t) (valid : ∀x, holds x P → LinClauseSat x c) :
    Tail B (k+(P.card-1)) (c::π)

theorem shrink {B : Finset (LC V)} {π k} (d : Tail B k π) :
    ∀ S : Finset (LC V), (∀c∈S,avail B π c) →
      ∃ T : Finset (LC V), T⊆B ∧ T.card≤S.card+k ∧ ∀x,holds x T → holds x S := by
  classical
  induction d with
  | nil =>
    intro S ok
    exact ⟨S,fun c hc=>(ok c hc).resolve_right (by simp),by simp,fun _ a=>a⟩
  | @step k π c d P earlier valid ih =>
    intro S ok
    have old {t} (h : t∈S) (ne : t≠c) : avail B π t := by
      rcases ok t h with hb|hl
      · exact Or.inl hb
      · exact Or.inr ((List.mem_cons.mp hl).resolve_left ne)
    by_cases hc : c∈S
    · let S' := S.erase c ∪ P
      have fit : ∀t∈S',avail B π t := by
        intro t ht
        rcases Finset.mem_union.mp ht with h|h
        · exact old (Finset.mem_of_mem_erase h) (Finset.mem_erase.mp h).1
        · exact earlier t h
      obtain ⟨T,sub,price,good⟩ := ih S' fit
      have un : S'.card ≤ (S.erase c).card + P.card := Finset.card_union_le _ _
      have erase := Finset.card_erase_of_mem hc
      have pos := Finset.card_pos.mpr ⟨c,hc⟩
      refine ⟨T,sub,by omega,?_⟩
      intro x ht z hz
      have works := good x ht
      by_cases eq : z=c
      · subst z
        exact valid x (fun t hm=>works t (Finset.mem_union_right _ hm))
      · exact works z (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,hz⟩))
    · obtain ⟨T,sub,price,good⟩:=ih S (fun t ht=>old ht (fun e=>hc (e ▸ ht)))
      exact ⟨T,sub,by omega,good⟩

theorem soundRes {x : V → Bool} {C D R : LC V} (p : IsLinResolvent C D R)
    (c : LinClauseSat x C) (d : LinClauseSat x D) : LinClauseSat x R := by
  obtain ⟨f,_,_,rfl⟩ := p
  obtain ⟨u,hu,su⟩ := c
  obtain ⟨v,hv,sv⟩ := d
  by_cases e : u = (f,false)
  · by_cases e' : v = (f,true)
    · subst u
      subst v
      have impossible : false = true := su.mp (sv.mpr rfl)
      contradiction
    · exact ⟨v,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨e',hv⟩),sv⟩
  · exact ⟨u,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e,hu⟩),su⟩

theorem fromMarked {F : Set (LC V)} {B : Finset (LC V)} {base : List (LC V)}
    (eqn : LinEq V) (free : ∀ c∈B, eqn ∉ c)
    (raw : ∀c∈F,c∈B) (pre : ∀c∈base,c∈B) (suffix : List (LC V))
    (proof : IsLinDerivation F (suffix++base)) :
    ∃ k≤suffix.length, Tail B k suffix ∧ (k < suffix.length ∨ ∀ c∈suffix, eqn∉c) := by
  classical
  induction suffix with
  | nil => exact ⟨0,by simp,.nil,Or.inr (by simp)⟩
  | cons c tail ih =>
    change IsLinDerivation F (c::(tail++base)) at proof
    have ready {q : LC V} (h : q∈tail++base) : avail B tail q := by
      rcases List.mem_append.mp h with a|b
      · exact Or.inr a
      · exact Or.inl (pre q b)
    cases proof with
    | ax d ax =>
      obtain ⟨k,h,tag,rest⟩:=ih d
      have r := Tail.step (c:=c) tag {c}
        (by intro t ht; obtain rfl:=Finset.mem_singleton.mp ht; exact Or.inl (raw _ ax))
        (by intro x hs; exact hs _ (Finset.mem_singleton_self _))
      exact ⟨_,by simp only [Finset.card_singleton,Nat.sub_self,Nat.add_zero,List.length_cons];omega, r, Or.inl (by simp only [Finset.card_singleton,Nat.sub_self,Nat.add_zero,List.length_cons];omega)⟩
    | weak d h w =>
      obtain ⟨k,hk,tag,rest⟩:=ih d
      have r := Tail.step tag {_}
        (by intro t ht; obtain rfl:=Finset.mem_singleton.mp ht; exact ready h)
        (by intro x hs; exact w x (hs _ (Finset.mem_singleton_self _)))
      exact ⟨_,by simp only [Finset.card_singleton,Nat.sub_self,Nat.add_zero,List.length_cons];omega, r, Or.inl (by simp only [Finset.card_singleton,Nat.sub_self,Nat.add_zero,List.length_cons];omega)⟩
    | @res _ lft rgt _ d h1 h2 step =>
      obtain ⟨k,hk,tag,rest⟩:=ih d
      let P : Finset (LC V) := {lft,rgt}
      have pp : P.card ≤ 2 := by
        calc
          P.card ≤ ({rgt} : Finset (LC V)).card+1 := Finset.card_insert_le _ _
          _ = 2 := by simp
      have r := Tail.step tag P
        (by intro t ht; rcases Finset.mem_insert.mp ht with rfl|ht
            · exact ready h1
            · obtain rfl:=Finset.mem_singleton.mp ht; exact ready h2)
        (by intro x hs; exact soundRes step (hs _ (by simp [P])) (hs _ (by simp [P])))
      refine ⟨_,by simp only [List.length_cons];omega,r,?_⟩
      rcases rest with small|absent
      · exact Or.inl (by simp only [List.length_cons];omega)
      · apply Or.inr
        intro A hm
        rcases List.mem_cons.mp hm with rfl | old
        · have neither {S : LC V} (mem : S∈tail++base) : eqn∉S := by
            rcases List.mem_append.mp mem with e|e
            · exact absent _ e
            · exact free _ (pre _ e)
          obtain ⟨f,_,_,eq⟩ := step
          rw [eq]
          intro bad
          rcases Finset.mem_union.mp bad with e|e
          · exact neither h1 (Finset.mem_of_mem_erase e)
          · exact neither h2 (Finset.mem_of_mem_erase e)
        · exact absent _ old

theorem needed {T : Type} [Fintype T] (pt : T → (V → Bool))
    (B : Finset (LC V)) (apart : ∀ i j : T, i≠j → ∀ D∈B,
        ¬LinClauseSat (pt i) D → ¬LinClauseSat (pt j) D → False)
    (hit : ∀ i, ∃ D∈B, ¬LinClauseSat (pt i) D) : Fintype.card T ≤ B.card := by
  classical
  choose d mem neg using hit
  let f : T → ↥B := fun i => ⟨d i,mem i⟩
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    have eq' : d i = d j := congrArg Subtype.val eq
    exact apart i j ne (d i) (mem i) (neg i) (eq'.symm ▸ neg j)
  simpa using Fintype.card_le_of_injective f inj


theorem novelBill {T : Type} [Fintype T] (pt : T → V → Bool)
    {F : Set (LC V)} {B : Finset (LC V)} {base suffix : List (LC V)}
    (eqn : LinEq V) (free : ∀ c∈B, eqn∉c)
    (raw : ∀ c∈F,c∈B) (pre : ∀ c∈base,c∈B) (d : IsLinDerivation F (suffix++base))
    {R : LC V} (marked : eqn∈R) (found : R∈suffix++base)
    (blocks : ∀ i, ¬LinClauseSat (pt i) R)
    (apart : ∀ i j : T, i≠j → ∀ D∈B,
        ¬LinClauseSat (pt i) D → ¬LinClauseSat (pt j) D → False) :
    Fintype.card T ≤ suffix.length := by
  classical
  obtain ⟨k,hk,tail,extra⟩ := fromMarked eqn free raw pre suffix d
  have fr : R∈suffix := (List.mem_append.mp found).resolve_right (fun h => free _ (pre _ h) marked)
  have less : k<suffix.length := extra.resolve_right (fun none => none _ fr marked)
  have ok : ∀ C∈({R} : Finset (LC V)), avail B suffix C := by
    intro C h
    obtain rfl := Finset.mem_singleton.mp h
    exact Or.inr fr
  obtain ⟨S,sub,count,sem⟩ := shrink tail {R} ok
  have fee := needed pt S (fun i j ne D m => apart i j ne D (sub m)) (by
    intro i
    by_contra! good
    exact blocks i (sem (pt i) good _ (Finset.mem_singleton_self _)))
  simp only [Finset.card_singleton] at count
  omega
end PEqualNP.Outside.BasisAccount


namespace VacancyFour
open PEqualNP.ProofComplexity

def ext {V : Type} [DecidableEq V] (a : V → Bool) (v : V) (b : Bool) : V → Bool :=
  fun w => if w = v then b else a w

def allA {V : Type} [DecidableEq V] : List V → List (V → Bool)
  | [] => [fun _ => false]
  | v :: vs => (allA vs).flatMap (fun a => [ext a v false, ext a v true])

theorem allA_cover {V : Type} [DecidableEq V] :
    ∀ (vs : List V) (a : V → Bool), ∃ b ∈ allA vs, ∀ v ∈ vs, b v = a v
  | [], a => ⟨fun _ => false, by simp [allA], by simp⟩
  | v :: vs, a => by
    obtain ⟨b, hb, hba⟩ := allA_cover vs a
    refine ⟨ext b v (a v), ?_, ?_⟩
    · simp only [allA, List.mem_flatMap]
      exact ⟨b, hb, by cases a v <;> simp⟩
    · intro w hw
      simp only [ext]
      split_ifs with hwv
      · rw [hwv]
      · exact hba w (by simpa [hwv] using hw)

def satB {V : Type} (a : V → Bool) (C : LinClause V) : Bool :=
  decide (∃ q ∈ C, decide (Odd (q.1.filter (fun v => a v = true)).card) = q.2)

theorem satB_iff {V : Type} (a : V → Bool) (C : LinClause V) :
    satB a C = true ↔ LinClauseSat a C := by
  unfold satB LinClauseSat LinEqSat
  simp only [decide_eq_true_eq]
  refine exists_congr fun q => and_congr_right fun _ => ?_
  rcases q with ⟨f, b⟩
  cases b <;> simp

theorem sat_congr {V : Type} (a b : V → Bool) (C : LinClause V) (vs : List V)
    (hv : ∀ q ∈ C, ∀ v ∈ q.1, v ∈ vs) (hab : ∀ v ∈ vs, b v = a v) :
    LinClauseSat b C ↔ LinClauseSat a C := by
  unfold LinClauseSat LinEqSat
  refine exists_congr fun q => and_congr_right fun hq => ?_
  rw [Finset.filter_congr (fun v hv' => by rw [hab v (hv q hq v hv')])]

def wkB {V : Type} [DecidableEq V] (vs : List V) (C D : LinClause V) : Bool :=
  decide (∀ q ∈ C, ∀ v ∈ q.1, v ∈ vs) && decide (∀ q ∈ D, ∀ v ∈ q.1, v ∈ vs) &&
    (allA vs).all (fun a => !satB a C || satB a D)

theorem wkB_sound {V : Type} [DecidableEq V] (vs : List V) (C D : LinClause V)
    (h : wkB vs C D = true) : ∀ a : V → Bool, LinClauseSat a C → LinClauseSat a D := by
  simp only [wkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hC, hD⟩, hall⟩ := h
  intro a ha
  obtain ⟨b, hb, hba⟩ := allA_cover vs a
  have hh := hall b hb
  rw [← sat_congr a b D vs hD hba]
  rw [← sat_congr a b C vs hC hba, ← satB_iff] at ha
  rw [← satB_iff]
  simpa [ha] using hh


abbrev V := Fin 4 × Fin 3
abbrev C := LinClause V
def Q (i : Fin 4) (b : Bool) : LinEq V := ({(i,0)},b)
def total : Finset V := {(0,0),(1,0),(2,0),(3,0)}
def R (i j : Fin 4) : C := {Q i false,Q j false}
def K : C := {Q 0 false,(total,true)}
def M : C := insert (Q 3 true) K
def W : C := insert (Q 2 true) M
theorem lift (a : V → Bool) : LinClauseSat a (R 0 1) → LinClauseSat a W :=
  wkB_sound [(0,0),(1,0),(2,0),(3,0)] _ _ (by decide) a
theorem first : IsLinResolvent (R 0 2) W M :=
  ⟨{(2,0)},by decide,by decide,by decide⟩
theorem second : IsLinResolvent (R 0 3) M K :=
  ⟨{(3,0)},by decide,by decide,by decide⟩
theorem buyThree {F : Set C} {t : List C} (d : IsLinDerivation F t)
    (h1 : R 0 1 ∈ t) (h2 : R 0 2 ∈ t) (h3 : R 0 3 ∈ t) :
    IsLinDerivation F (K :: M :: W :: t) := by
  have d1 := IsLinDerivation.weak d h1 lift
  have d2 := IsLinDerivation.res d1 (List.mem_cons_of_mem _ h2) List.mem_cons_self first
  exact IsLinDerivation.res d2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h3))
    List.mem_cons_self second
end VacancyFour

namespace VacancyFour
open PEqualNP.ProofComplexity
def original : Finset C :=
  (Finset.univ.image (fun i : Fin 4 =>
    linOfClause (Finset.univ.image (fun j : Fin 3 => ((i,j),true))))) ∪
  ((Finset.univ.filter (fun z : (Fin 4 × Fin 4) × Fin 3 => z.1.1 ≠ z.1.2)).image
    (fun z => linOfClause {((z.1.1,z.2),false),((z.1.2,z.2),false)}))
theorem original_mem (A : C) (mem : A∈linOfClause '' PHP 4 3) : A∈original := by
  obtain ⟨B,raw,rfl⟩ := mem
  rcases raw with ⟨i,rfl⟩|⟨i,j,h,ne,rfl⟩
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨((i,j),h),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩,rfl⟩)
def pt (i : Fin 3) (q : V) : Bool :=
  ([2185,2129,785] : List Nat)[i.val]!.testBit (3*q.1.val+q.2.val)
set_option maxRecDepth 4096 in
theorem finiteData :
    (∀ D∈original, (total,true)∉D) ∧
    (∀ i : Fin 3, satB (pt i) K = false) ∧
    (∀ D∈original, ∀ i j : Fin 3, i≠j → satB (pt i) D = true ∨ satB (pt j) D = true) := by
  decide +kernel
theorem costThree {base suffix : List C}
    (pre : ∀ C∈base,C∈linOfClause '' PHP 4 3)
    (d : IsLinDerivation (linOfClause '' PHP 4 3) (suffix++base)) (hit : K∈suffix++base) :
    3 ≤ suffix.length := by
  apply PEqualNP.Outside.BasisAccount.novelBill pt (B:=original) (total,true)
    finiteData.1 original_mem (fun c hc => original_mem c (pre c hc)) d (R:=K)
    (by decide) hit
  · intro i z
    have t := (satB_iff (pt i) K).2 z
    have f := finiteData.2.1 i
    simp [f] at t
  · intro i j dif D mem a b
    rcases finiteData.2.2 D mem i j dif with s|s
    · exact a ((satB_iff _ _).1 s)
    · exact b ((satB_iff _ _).1 s)
end VacancyFour
