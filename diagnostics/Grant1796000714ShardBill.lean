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

theorem fromPhysical {F : Set (LC V)} {B : Finset (LC V)} {base : List (LC V)}
    (raw : ∀c∈F,c∈B) (pre : ∀c∈base,c∈B) (suffix : List (LC V))
    (proof : IsLinDerivation F (suffix++base)) :
    ∃ k≤suffix.length, Tail B k suffix := by
  classical
  induction suffix with
  | nil => exact ⟨0,by simp,.nil⟩
  | cons c tail ih =>
    change IsLinDerivation F (c::(tail++base)) at proof
    have ready {q : LC V} (h : q∈tail++base) : avail B tail q := by
      rcases List.mem_append.mp h with a|b
      · exact Or.inr a
      · exact Or.inl (pre q b)
    cases proof with
    | ax d ax =>
      obtain ⟨k,h,tag⟩:=ih d
      have r := Tail.step (c:=c) tag {c}
        (by intro t ht; obtain rfl:=Finset.mem_singleton.mp ht; exact Or.inl (raw _ ax))
        (by intro x hs; exact hs _ (Finset.mem_singleton_self _))
      exact ⟨_,by simp only [Finset.card_singleton,Nat.sub_self,Nat.add_zero,List.length_cons];omega, r⟩
    | weak d h w =>
      obtain ⟨k,hk,tag⟩:=ih d
      have r := Tail.step tag {_}
        (by intro t ht; obtain rfl:=Finset.mem_singleton.mp ht; exact ready h)
        (by intro x hs; exact w x (hs _ (Finset.mem_singleton_self _)))
      exact ⟨_,by simp only [Finset.card_singleton,Nat.sub_self,Nat.add_zero,List.length_cons];omega, r⟩
    | @res _ lft rgt _ d h1 h2 step =>
      obtain ⟨k,hk,tag⟩:=ih d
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
      exact ⟨_,by simp only [List.length_cons];omega,r⟩

/-- Lift a hitting-set price on any class of physical assignments to the number of
paid entries needed to build a blocker from the specified raw bank. -/
theorem fiberPrice {F : Set (LC V)} {B : Finset (LC V)} {base suffix : List (LC V)}
    (raw : ∀ c∈F,c∈B) (pre : ∀ c∈base,c∈B) (d : IsLinDerivation F (suffix++base))
    {R : LC V} (mem : R∈suffix++base) (fiber : (V → Bool) → Prop)
    (blocks : ∀ x, fiber x → ¬LinClauseSat x R)
    {m : Nat} (necessary : ∀ T : Finset (LC V), T ⊆ B →
      (∀ x, fiber x → ∃ c∈T, ¬LinClauseSat x c) → m ≤ T.card) :
    m ≤ suffix.length+1 := by
  classical
  obtain ⟨k,fee,tag⟩ := fromPhysical raw pre suffix d
  have ready : avail B suffix R := by
    rcases List.mem_append.mp mem with s|b
    · exact Or.inr s
    · exact Or.inl (pre _ b)
  obtain ⟨T,sub,cnt,good⟩ := shrink tag {R} (by
    intro c h
    obtain rfl := Finset.mem_singleton.mp h
    exact ready)
  have bill := necessary T sub (by
    intro x inFiber
    by_contra! allHold
    exact blocks x inFiber (good x allHold R (Finset.mem_singleton_self _)))
  simp only [Finset.card_singleton] at cnt
  omega

/-- A cube fixing coordinate literals cannot separate its false points in the
same way as an admissible parity line.  The probe preserves all dictionary
truth values except one, where the two private boards disagree. -/
theorem separated (B : Set (Finset V)) (g : Finset V) (x y z : V → Bool)
    (opposite : ∀ b, LinEqSat x (g,b) ↔ ¬LinEqSat y (g,b))
    (stable : ∀ f∈B, f≠g → ∀ b, LinEqSat z (f,b) → LinEqSat x (f,b))
    (A D : LC V) (rawProbe : LinClauseSat z A)
    (admissible : ∀ q∈D, q.1 ∈ B) (weaker : ∀ a, LinClauseSat a A → LinClauseSat a D)
    (dx : ¬LinClauseSat x D) (dy : ¬LinClauseSat y D) : False := by
  obtain ⟨⟨f,b⟩,mem,sat⟩ := weaker z rawProbe
  by_cases eq : f=g
  · subst f
    have nx : ¬LinEqSat x (g,b) := fun h => dx ⟨_,mem,h⟩
    have ny : ¬LinEqSat y (g,b) := fun h => dy ⟨_,mem,h⟩
    exact nx ((opposite b).mpr ny)
  · exact dx ⟨_,mem,stable f (admissible _ mem) eq b sat⟩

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

/-- All purchased shards and all original raw lines are charged. The suffix
may derive new arbitrary parity equations, with either physical rule. -/
theorem compilerBill {T : Type} [Fintype T] (pt : T → (V → Bool))
    {B : Finset (LC V)} {base suffix : List (LC V)} {F : Set (LC V)}
    (raw : ∀ c∈F,c∈B) (pre : ∀ c∈base,c∈B)
    (proof : IsLinDerivation F (suffix++base)) (empty : (∅ : LC V) ∈ suffix++base)
    (apart : ∀ i j : T, i≠j → ∀ D∈B, ¬LinClauseSat (pt i) D → ¬LinClauseSat (pt j) D → False)
    (hits : ∀ i, ∃ D∈B, ¬LinClauseSat (pt i) D)
    (rawLines untouched purchased : ℕ) (newLines : B.card ≤ purchased + untouched) :
    rawLines + 2*Fintype.card T ≤ rawLines + purchased + suffix.length + untouched + 1 := by
  classical
  have n := needed pt B apart hits
  have tail := fiberPrice raw pre proof empty (fun _ => True)
    (by intro x _ h; obtain ⟨_,m,_⟩ := h; simpa using m)
    (m:=Fintype.card T) (by
      intro D sub h
      apply needed pt D (fun i j ne C mem => apart i j ne C (sub mem))
      exact fun i => h (pt i) trivial)
  omega
end PEqualNP.Outside.BasisAccount
