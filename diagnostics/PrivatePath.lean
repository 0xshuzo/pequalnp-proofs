import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_119.PrivatePath
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
abbrev Form (V : Type) := Finset V
def bit (a : V → Bool) (f : Form V) : Bool := decide (Odd (f.filter (fun v => a v=true)).card)
theorem equation (a : V → Bool) (f : Form V) (v : Bool) : LinEqSat a (f,v) ↔ bit a f = v := by
  cases v <;> simp [LinEqSat,bit]

inductive Trail (F : Set (LinClause V)) (a : V → Bool) :
    List (LinClause V) → LinClause V → LinClause V → List (Form V) → Prop where
  | source {π C} (raw : C∈F) : Trail F a (C::π) C C []
  | skip {π C D Z Q} (h : Trail F a π C Z Q) : Trail F a (D::π) C Z Q
  | weak {π C D Z Q} (cp : C∈π) (w : ∀ b, LinClauseSat b C → LinClauseSat b D)
      (h : Trail F a π C Z Q) : Trail F a (D::π) D Z Q
  | first {π C D Z Q f} (cp : C∈π) (dp : D∈π) (hf : (f,false)∈C) (ht : (f,true)∈D)
      (pick : bit a f = true) (h : Trail F a π C Z Q) :
      Trail F a ((C.erase (f,false) ∪ D.erase (f,true))::π) (C.erase (f,false) ∪ D.erase (f,true)) Z (f::Q)
  | second {π C D Z Q f} (cp : C∈π) (dp : D∈π) (hf : (f,false)∈C) (ht : (f,true)∈D)
      (pick : bit a f = false) (h : Trail F a π D Z Q) :
      Trail F a ((C.erase (f,false) ∪ D.erase (f,true))::π) (C.erase (f,false) ∪ D.erase (f,true)) Z (f::Q)

theorem choose_trail {F : Set (LinClause V)} {π : List (LinClause V)} (a : V → Bool)
    (der : IsLinDerivation F π) : ∀ C∈π, ∃ Z∈F, ∃ Q, Trail F a π C Z Q := by
  induction der with
  | nil => simp
  | ax old hc ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl|prior
    · exact ⟨_,hc,[],.source hc⟩
    · obtain ⟨z,hz,q,h⟩ := ih _ prior
      exact ⟨z,hz,q,.skip h⟩
  | weak old parent w ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl|prior
    · obtain ⟨z,hz,q,h⟩ := ih _ parent
      exact ⟨z,hz,q,.weak parent w h⟩
    · obtain ⟨z,hz,q,h⟩ := ih _ prior
      exact ⟨z,hz,q,.skip h⟩
  | res old left right step ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl|prior
    · obtain ⟨f,hf,ht,rfl⟩ := step
      cases pick : bit a f with
      | false =>
        obtain ⟨z,hz,q,h⟩ := ih _ right
        exact ⟨z,hz,f::q,.second left right hf ht pick h⟩
      | true =>
        obtain ⟨z,hz,q,h⟩ := ih _ left
        exact ⟨z,hz,f::q,.first left right hf ht pick h⟩
    · obtain ⟨z,hz,q,h⟩ := ih _ prior
      exact ⟨z,hz,q,.skip h⟩

theorem stable {F : Set (LinClause V)} {π : List (LinClause V)} {C Z Q} {a b : V → Bool}
    (path : Trail F a π C Z Q) (same : ∀ f∈Q, bit b f = bit a f)
    (off : ¬LinClauseSat b C) : ¬LinClauseSat b Z := by
  induction path with
  | source raw => exact off
  | skip h ih => exact ih same off
  | weak cp w h ih => exact ih same (fun pos => off (w b pos))
  | @first π C D Z Q f cp dp hf ht pick h ih =>
    apply ih (fun q hq => same q (List.mem_cons_of_mem _ hq))
    rintro ⟨l,hl,sat⟩
    have ne : l ≠ (f,false) := by
      intro eq
      subst l
      have yes := (equation b f false).mp sat
      rw [same _ (List.mem_cons_self ..),pick] at yes
      contradiction
    exact off ⟨l,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,hl⟩),sat⟩
  | @second π C D Z Q f cp dp hf ht pick h ih =>
    apply ih (fun q hq => same q (List.mem_cons_of_mem _ hq))
    rintro ⟨l,hl,sat⟩
    have ne : l ≠ (f,true) := by
      intro eq
      subst l
      have yes := (equation b f true).mp sat
      rw [same _ (List.mem_cons_self ..),pick] at yes
      contradiction
    exact off ⟨l,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,hl⟩),sat⟩

theorem singleton_sat (a : V → Bool) (v : V) (s : Bool) :
    LinEqSat a ({v}, s) ↔ a v = s := by
  cases hv : a v <;> cases s <;> simp [LinEqSat, Finset.filter_singleton, hv]
theorem linear_iff (a : V → Bool) (C : Clause V) :
    LinClauseSat a (linOfClause C) ↔ ClauseSat a C := by
  simp only [LinClauseSat, linOfClause, Finset.mem_image, ClauseSat]
  constructor
  · rintro ⟨q, ⟨⟨v,s⟩, hs, rfl⟩, hq⟩
    exact ⟨(v,s), hs, (singleton_sat _ _ _).1 hq⟩
  · rintro ⟨⟨v,s⟩, hs, hv⟩
    exact ⟨({v},s), ⟨(v,s), hs, rfl⟩, (singleton_sat _ _ _).2 hv⟩

theorem private_path {F : Set (Clause V)} {π : List (LinClause V)} (refute : IsLinRefutation F π)
    (a : V → Bool) (A : Clause V) (only : ∀ C∈F, ¬ClauseSat a C → C=A) :
    ∃ Q, Trail (linOfClause '' F) a π ∅ (linOfClause A) Q ∧
      ∀ b : V→Bool, (∀ f∈Q, bit b f = bit a f) → ¬ClauseSat b A := by
  obtain ⟨Z,hZ,Q,path⟩ := choose_trail a refute.1 ∅ refute.2
  obtain ⟨C,hC,rfl⟩ := hZ
  have empty (b : V→Bool) : ¬LinClauseSat b (∅ : LinClause V) := by simp [LinClauseSat]
  have no := stable path (fun f _ => rfl) (empty a)
  have eq := only C hC (fun hc => no ((linear_iff _ _).mpr hc))
  subst C
  exact ⟨Q,path,fun b hb yes => stable path hb (empty b) ((linear_iff _ _).mpr yes)⟩

theorem distinguish {F : Set (Clause V)} {π : List (LinClause V)} (refute : IsLinRefutation F π)
    (a : V → Bool) (A : Clause V) (only : ∀ C∈F, ¬ClauseSat a C → C=A) :
    ∃ Q, Trail (linOfClause '' F) a π ∅ (linOfClause A) Q ∧
      ∀ b : V→Bool, ClauseSat b A → ∃ f∈Q, bit b f ≠ bit a f := by
  obtain ⟨Q,h,imp⟩ := private_path refute a A only
  refine ⟨Q,h,?_⟩
  intro b yes
  by_contra! same
  exact imp b same yes
end PEqualNP.Outside.L_pcx_119.PrivatePath
