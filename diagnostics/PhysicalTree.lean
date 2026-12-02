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
namespace PEqualNP.Outside.L_pcx_119.PrivatePath
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
def toggle (a b : V → Bool) : V→Bool := fun i => a i ^^ b i
theorem insert_bit {i : V} {s : Finset V} (hi : i ∉ s) (a : V→Bool) :
    bit a (insert i s) = (a i ^^ bit a s) := by
  unfold bit
  rw [Finset.filter_insert]
  cases h : a i with
  | false => simp [h]
  | true =>
    have hn : i ∉ s.filter (fun v => a v=true) := fun hm => hi (Finset.mem_filter.mp hm).1
    rw [if_pos rfl,Finset.card_insert_of_notMem hn]
    simp only [Nat.odd_add_one,decide_not,Bool.true_xor]
theorem toggle_bit (a b : V→Bool) (s : Finset V) :
    bit (toggle a b) s = (bit a s ^^ bit b s) := by
  induction s using Finset.induction_on with
  | empty => simp [bit]
  | @insert i s hi ih =>
    rw [insert_bit hi,insert_bit hi,insert_bit hi,ih]
    simp only [toggle]
    cases a i <;> cases b i <;> cases bit a s <;> cases bit b s <;> rfl
theorem xor_changes {a b : Bool} (h : (a ^^ b) ≠ a) : b=true := by
  cases a <;> cases b <;> simp_all
theorem two_signatures {I : Type} (Q : List I) (u v : I → Bool)
    (hu : ∃ f∈Q, u f=true) (hv : ∃ f∈Q, v f=true) (hm : ∃ f∈Q, u f ≠ v f) :
    ∃ f∈Q, ∃ g∈Q, (u f,v f) ≠ (false,false) ∧ (u g,v g) ≠ (false,false) ∧
      (u f,v f) ≠ (u g,v g) := by
  obtain ⟨f,hf,uf⟩ := hu
  obtain ⟨g,hg,vg⟩ := hv
  obtain ⟨t,ht,ut⟩ := hm
  by_cases eq : (u f,v f)=(u g,v g)
  · have vf : v f=true := (congrArg Prod.snd eq).trans vg
    refine ⟨f,hf,t,ht,by simp [uf],?_,?_⟩
    · intro same
      exact ut ((congrArg Prod.fst same).trans (congrArg Prod.snd same).symm)
    · intro same
      exact ut ((congrArg Prod.fst same).symm.trans (uf.trans (vf.symm.trans (congrArg Prod.snd same))))
  · exact ⟨f,hf,g,hg,by simp [uf],by simp [vg],eq⟩

theorem plane_path {F : Set (Clause V)} {π : List (LinClause V)} (refute : IsLinRefutation F π)
    (a u v : V → Bool) (A : Clause V) (only : ∀ C∈F, ¬ClauseSat a C → C=A)
    (h1 : ClauseSat (toggle a u) A) (h2 : ClauseSat (toggle a v) A)
    (h3 : ClauseSat (toggle a (toggle u v)) A) :
    ∃ Q, Trail (linOfClause '' F) a π ∅ (linOfClause A) Q ∧
      ∃ f∈Q, ∃ g∈Q, (bit u f,bit v f) ≠ (false,false) ∧
        (bit u g,bit v g) ≠ (false,false) ∧ (bit u f,bit v f) ≠ (bit u g,bit v g) := by
  obtain ⟨Q,path,esc⟩ := distinguish refute a A only
  refine ⟨Q,path,two_signatures Q (bit u) (bit v) ?_ ?_ ?_⟩
  · obtain ⟨f,hf,ne⟩ := esc _ h1
    rw [toggle_bit] at ne
    exact ⟨f,hf,xor_changes ne⟩
  · obtain ⟨f,hf,ne⟩ := esc _ h2
    rw [toggle_bit] at ne
    exact ⟨f,hf,xor_changes ne⟩
  · obtain ⟨f,hf,ne⟩ := esc _ h3
    rw [toggle_bit,toggle_bit] at ne
    refine ⟨f,hf,?_⟩
    intro same
    rw [same] at ne
    cases bit a f <;> cases bit v f <;> simp_all

abbrev Cell := Fin 4 × Fin 3
abbrev Label := Fin 22
def raws : Array (Clause Cell) := #[{((0,0),true),((0,1),true),((0,2),true)},
{((1,0),true),((1,1),true),((1,2),true)},
{((2,0),true),((2,1),true),((2,2),true)},
{((3,0),true),((3,1),true),((3,2),true)},
{((0,0),false),((1,0),false)},
{((0,0),false),((2,0),false)},
{((1,0),false),((2,0),false)},
{((0,0),false),((3,0),false)},
{((1,0),false),((3,0),false)},
{((2,0),false),((3,0),false)},
{((0,1),false),((1,1),false)},
{((0,1),false),((2,1),false)},
{((1,1),false),((2,1),false)},
{((0,1),false),((3,1),false)},
{((1,1),false),((3,1),false)},
{((2,1),false),((3,1),false)},
{((0,2),false),((1,2),false)},
{((0,2),false),((2,2),false)},
{((1,2),false),((2,2),false)},
{((0,2),false),((3,2),false)},
{((1,2),false),((3,2),false)},
{((2,2),false),((3,2),false)}]
def sample : Array Nat := #[672, 644, 532, 84, 1289, 1121, 1100, 673, 652, 596, 786, 674, 660, 1122, 1108, 1164, 676, 788, 802, 2132, 2146, 2314]
def one : Array Nat := #[2565, 2600, 2880, 2565, 2565, 2565, 2600, 2565, 2565, 2565, 3078, 3078, 3120, 3078, 3078, 3078, 2565, 2565, 2600, 2565, 2565, 2565]
def two : Array Nat := #[3078, 3120, 3456, 3078, 2600, 2880, 2880, 2600, 2600, 2880, 3120, 3456, 3456, 3120, 3120, 3456, 2600, 2880, 2880, 2600, 2600, 2880]
def cutForms : Array (Finset Cell) := #[∅,
{(0,0),(0,1),(0,2)},
{(1,0),(1,1),(1,2)},
{(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)},
{(2,0),(2,1),(2,2)},
{(0,0),(0,1),(0,2),(2,0),(2,1),(2,2)},
{(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)},
{(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)},
{(0,0),(1,0),(2,0),(3,0)},
{(0,1),(0,2),(1,0),(2,0),(3,0)},
{(0,0),(1,1),(1,2),(2,0),(3,0)},
{(0,1),(0,2),(1,1),(1,2),(2,0),(3,0)},
{(0,0),(1,0),(2,1),(2,2),(3,0)},
{(0,1),(0,2),(1,0),(2,1),(2,2),(3,0)},
{(0,0),(1,1),(1,2),(2,1),(2,2),(3,0)},
{(0,1),(0,2),(1,1),(1,2),(2,1),(2,2),(3,0)},
{(0,1),(1,1),(2,1),(3,1)},
{(0,0),(0,2),(1,1),(2,1),(3,1)},
{(0,1),(1,0),(1,2),(2,1),(3,1)},
{(0,0),(0,2),(1,0),(1,2),(2,1),(3,1)},
{(0,1),(1,1),(2,0),(2,2),(3,1)},
{(0,0),(0,2),(1,1),(2,0),(2,2),(3,1)},
{(0,1),(1,0),(1,2),(2,0),(2,2),(3,1)},
{(0,0),(0,2),(1,0),(1,2),(2,0),(2,2),(3,1)},
{(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1)},
{(0,2),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1)},
{(0,0),(0,1),(1,2),(2,0),(2,1),(3,0),(3,1)},
{(0,2),(1,2),(2,0),(2,1),(3,0),(3,1)},
{(0,0),(0,1),(1,0),(1,1),(2,2),(3,0),(3,1)},
{(0,2),(1,0),(1,1),(2,2),(3,0),(3,1)},
{(0,0),(0,1),(1,2),(2,2),(3,0),(3,1)},
{(0,2),(1,2),(2,2),(3,0),(3,1)},
{(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,2)},
{(0,2),(1,0),(1,1),(2,0),(2,1),(3,2)},
{(0,0),(0,1),(1,2),(2,0),(2,1),(3,2)},
{(0,2),(1,2),(2,0),(2,1),(3,2)},
{(0,0),(0,1),(1,0),(1,1),(2,2),(3,2)},
{(0,2),(1,0),(1,1),(2,2),(3,2)},
{(0,0),(0,1),(1,2),(2,2),(3,2)},
{(0,2),(1,2),(2,2),(3,2)},
{(0,1),(1,1),(2,1),(3,0),(3,2)},
{(0,0),(0,2),(1,1),(2,1),(3,0),(3,2)},
{(0,1),(1,0),(1,2),(2,1),(3,0),(3,2)},
{(0,0),(0,2),(1,0),(1,2),(2,1),(3,0),(3,2)},
{(0,1),(1,1),(2,0),(2,2),(3,0),(3,2)},
{(0,0),(0,2),(1,1),(2,0),(2,2),(3,0),(3,2)},
{(0,1),(1,0),(1,2),(2,0),(2,2),(3,0),(3,2)},
{(0,0),(0,2),(1,0),(1,2),(2,0),(2,2),(3,0),(3,2)},
{(0,0),(1,0),(2,0),(3,1),(3,2)},
{(0,1),(0,2),(1,0),(2,0),(3,1),(3,2)},
{(0,0),(1,1),(1,2),(2,0),(3,1),(3,2)},
{(0,1),(0,2),(1,1),(1,2),(2,0),(3,1),(3,2)},
{(0,0),(1,0),(2,1),(2,2),(3,1),(3,2)},
{(0,1),(0,2),(1,0),(2,1),(2,2),(3,1),(3,2)},
{(0,0),(1,1),(1,2),(2,1),(2,2),(3,1),(3,2)},
{(0,1),(0,2),(1,1),(1,2),(2,1),(2,2),(3,1),(3,2)},
{(3,0),(3,1),(3,2)},
{(0,0),(0,1),(0,2),(3,0),(3,1),(3,2)},
{(1,0),(1,1),(1,2),(3,0),(3,1),(3,2)},
{(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(3,0),(3,1),(3,2)},
{(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)},
{(0,0),(0,1),(0,2),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)},
{(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)},
{(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)}]

def assignment (m : ℕ) (x : Cell) : Bool := m.testBit (3*x.1.val+x.2.val)
def raw (i:Label) := raws[i.val]!
def aa (i:Label) := assignment (sample[i.val]!)
def uu (i:Label) := assignment (one[i.val]!)
def vv (i:Label) := assignment (two[i.val]!)
def cut (i:Fin 64) := cutForms[i.val]!
def yes (a:Cell→Bool) (g:Clause Cell) := decide (∃ l∈g,a l.1=l.2)
theorem holds (a:Cell→Bool) (g:Clause Cell) : yes a g = true ↔ ClauseSat a g := by
  simp [yes,ClauseSat]
theorem rows : ∀ r:Fin 4, ∃ j:Label, raw j = (Finset.univ : Finset (Fin 3)).image (fun h => ((r,h),true)) := by decide +kernel
theorem cols : ∀ r s:Fin 4, ∀ h:Fin 3, r ≠ s → ∃ j:Label, raw j = {((r,h),false),((s,h),false)} := by decide +kernel
theorem covers {g : Clause Cell} (mem : g ∈ PHP 4 3) : ∃ j:Label, raw j=g := by
  rcases mem with ⟨r,rfl⟩|⟨r,s,h,ne,rfl⟩
  · exact rows r
  · exact cols r s h ne
theorem unique : ∀ i j:Label, yes (aa i) (raw j)=false → i=j := by decide +kernel
theorem four : ∀ i:Label, yes (toggle (aa i) (uu i)) (raw i)=true ∧
    yes (toggle (aa i) (vv i)) (raw i)=true ∧
    yes (toggle (aa i) (toggle (uu i) (vv i))) (raw i)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem all_cut_forms_vanish : ∀ i:Label, ∀ k:Fin 64, (bit (uu i) (cut k),bit (vv i) (cut k))=(false,false) := by decide +kernel
theorem physical_plane (π:List (LinClause Cell)) (r : IsLinRefutation (PHP 4 3) π) (i:Label) :
    ∃ Q, Trail (linOfClause '' PHP 4 3) (aa i) π ∅ (linOfClause (raw i)) Q ∧
    ∃ f∈Q, ∃ g∈Q, (∀ k:Fin 64, f ≠ cut k) ∧ (∀ k:Fin 64, g ≠ cut k) ∧
      (bit (uu i) f,bit (vv i) f) ≠ (bit (uu i) g,bit (vv i) g) := by
  have special : ∀ g∈PHP 4 3, ¬ClauseSat (aa i) g → g=raw i := by
    intro g hg bad
    obtain ⟨j,rfl⟩ := covers hg
    have no : yes (aa i) (raw j)=false := Bool.eq_false_iff.mpr (fun h => bad ((holds _ _).mp h))
    rw [unique i j no]
  obtain ⟨h1,h2,h3⟩ := four i
  obtain ⟨Q,route,f,hf,g,hg,nf,ng,ne⟩ := plane_path r (aa i) (uu i) (vv i) (raw i) special
    ((holds _ _).mp h1) ((holds _ _).mp h2) ((holds _ _).mp h3)
  refine ⟨Q,route,f,hf,g,hg,?_,?_,ne⟩
  · intro k eq
    apply nf
    simpa [eq] using all_cut_forms_vanish i k
  · intro k eq
    apply ng
    simpa [eq] using all_cut_forms_vanish i k
inductive Tree where
  | leaf (j:Label)
  | split (q:Form Cell) (no yes : Tree)
  deriving DecidableEq

def answer (t:Tree) (a:Cell→Bool) : Label :=
  match t with
  | .leaf j => j
  | .split q n y => if bit a q then answer y a else answer n a
def leaves : Tree → Finset Label
  | .leaf j => {j}
  | .split _ n y => leaves n ∪ leaves y
theorem answer_mem (t:Tree) (a:Cell→Bool) : answer t a ∈ leaves t := by
  induction t with
  | leaf j => simp [leaves,answer]
  | split q n y ih1 ih2 =>
    cases h:bit a q <;> simp [answer,leaves,h,ih1,ih2]

theorem left_sat {a : V→Bool} {f : Form V} {C D : LinClause V} (active:bit a f=true)
    (sat : LinClauseSat a C) : LinClauseSat a (C.erase (f,false) ∪ D.erase (f,true)) := by
  obtain ⟨l,hl,v⟩ := sat
  have ne : l ≠ (f,false) := by
    intro h; subst l
    have u := (equation a f false).mp v
    rw [active] at u; contradiction
  exact ⟨l,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,hl⟩),v⟩
theorem right_sat {a : V→Bool} {f : Form V} {C D : LinClause V} (active:bit a f=false)
    (sat : LinClauseSat a D) : LinClauseSat a (C.erase (f,false) ∪ D.erase (f,true)) := by
  obtain ⟨l,hl,v⟩ := sat
  have ne : l ≠ (f,true) := by
    intro h; subst l
    have u := (equation a f true).mp v
    rw [active] at u; contradiction
  exact ⟨l,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,hl⟩),v⟩
def nodes : Tree → Finset Tree
  | .leaf _ => ∅
  | .split q n y => insert (.split q n y) (nodes n ∪ nodes y)
def represents (c:LinClause Cell) (t:Tree) :=
  ∀ a:Cell→Bool, ¬LinClauseSat a c → yes a (raw (answer t a))=false
def pool (R:Finset Label) (B:Finset Tree) (π:List (LinClause Cell)) :=
  ∀ C∈π, ∃ t:Tree, leaves t⊆R ∧ nodes t⊆B ∧ represents C t
theorem grow {R R' B B' π} (h:pool R B π) (sr:R⊆R') (sb:B⊆B') : pool R' B' π := by
  intro c hc
  obtain ⟨t,kr,kb,repr⟩ := h c hc
  exact ⟨t,kr.trans sr,kb.trans sb,repr⟩
theorem model {π : List (LinClause Cell)} (pr : IsLinDerivation (linOfClause '' PHP 4 3) π) :
    ∃ (R:Finset Label) (B:Finset Tree) (w:Nat), R.card+B.card+w ≤ π.length ∧ pool R B π := by
  classical
  induction pr with
  | nil => exact ⟨∅,∅,0,by simp,by simp [pool]⟩
  | ax old hc ih =>
    obtain ⟨R,B,w,cost,h⟩ := ih
    obtain ⟨C,hC,rfl⟩ := hc
    obtain ⟨j,rfl⟩ := covers hC
    refine ⟨insert j R,B,w,?_,?_⟩
    · have step := Finset.card_insert_le j R
      simp only [List.length_cons]; omega
    · intro c hc
      rcases List.mem_cons.mp hc with rfl|prior
      · refine ⟨.leaf j,by simp [leaves],by simp [nodes],?_⟩
        intro a fail
        apply Bool.eq_false_iff.mpr
        exact fun good => fail ((linear_iff _ _).mpr ((holds _ _).mp good))
      · exact grow h (Finset.subset_insert ..) (fun _ x => x) c prior
  | weak old parent wkn ih =>
    obtain ⟨R,B,w,cost,h⟩ := ih
    refine ⟨R,B,w+1,by simp only [List.length_cons]; omega,?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl|prior
    · obtain ⟨t,kr,kb,showing⟩ := h _ parent
      exact ⟨t,kr,kb,fun a fail => showing a (fun pos => fail (wkn a pos))⟩
    · exact h c prior
  | res old left right step ih =>
    obtain ⟨R,B,w,cost,h⟩ := ih
    obtain ⟨q,hf,ht,rfl⟩ := step
    obtain ⟨y,yr,yb,yp⟩ := h _ left
    obtain ⟨n,nr,nb,np⟩ := h _ right
    let t := Tree.split q n y
    refine ⟨R,insert t B,w,?_,?_⟩
    · have add := Finset.card_insert_le t B
      simp only [List.length_cons]; omega
    · intro c hc
      rcases List.mem_cons.mp hc with rfl|prior
      · refine ⟨t,Finset.union_subset nr yr,?_,?_⟩
        · exact Finset.insert_subset_insert _ (Finset.union_subset nb yb)
        · intro a fail
          cases b:bit a q with
          | false => simpa [t,answer,b] using np a (fun pos => fail (right_sat b pos))
          | true => simpa [t,answer,b] using yp a (fun pos => fail (left_sat b pos))
      · exact grow h (fun _ x => x) (Finset.subset_insert ..) c prior

theorem physical_tree {π : List (LinClause Cell)} (pf:IsLinRefutation (PHP 4 3) π) :
    ∃ (t:Tree) (w:Nat), 22+(nodes t).card+w ≤ π.length ∧
        leaves t=Finset.univ ∧ ∀ a:Cell→Bool,yes a (raw (answer t a))=false := by
  classical
  obtain ⟨R,B,w,cost,h⟩ := model pf.1
  obtain ⟨t,lr,nb,repr⟩ := h ∅ pf.2
  have good (a:Cell→Bool) : yes a (raw (answer t a))=false := repr a (by simp [LinClauseSat])
  have allLeaves : leaves t=Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    have hj := unique j (answer t (aa j)) (good (aa j))
    exact hj.symm ▸ answer_mem t (aa j)
  have size : 22 ≤ R.card := by
    have ac := Finset.card_le_card lr
    simpa [allLeaves] using ac
  exact ⟨t,w,by have bound := Finset.card_le_card nb; omega,allLeaves,good⟩
end PEqualNP.Outside.L_pcx_119.PrivatePath
