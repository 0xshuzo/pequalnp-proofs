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
inductive Limited (F : Set (LinClause V)) (S : Finset (Form V)) : List (LinClause V) → Prop where
  | nil : Limited F S []
  | ax {π C} (d : Limited F S π) (hc:C∈F) : Limited F S (C::π)
  | weak {π C D} (d : Limited F S π) (hc:C∈π) (w : ∀ a,LinClauseSat a C → LinClauseSat a D) : Limited F S (D::π)
  | res {π C D f} (d : Limited F S π) (cp:C∈π) (dp:D∈π) (hf:f∈S)
      (zero:(f,false)∈C) (one:(f,true)∈D) : Limited F S ((C.erase (f,false) ∪ D.erase (f,true))::π)
theorem enlarge {F : Set (LinClause V)} {S T π} (d : Limited F S π) (sub:S⊆T) : Limited F T π := by
  induction d with
  | nil => exact .nil
  | ax old hc ih => exact .ax ih hc
  | weak old hc w ih => exact .weak ih hc w
  | res old cp dp hf z o ih => exact .res ih cp dp (sub hf) z o
theorem annotate {F : Set (LinClause V)} {π} (d : IsLinDerivation F π) :
    ∃ S : Finset (Form V), Limited F S π := by
  classical
  induction d with
  | nil => exact ⟨∅,.nil⟩
  | ax old hc ih => obtain ⟨S,hs⟩ := ih; exact ⟨S,.ax hs hc⟩
  | weak old hc w ih => obtain ⟨S,hs⟩ := ih; exact ⟨S,.weak hs hc w⟩
  | res old cp dp step ih =>
    obtain ⟨S,hs⟩ := ih
    obtain ⟨f,hf,ht,rfl⟩ := step
    exact ⟨insert f S,.res (enlarge hs (Finset.subset_insert ..)) cp dp (Finset.mem_insert_self ..) hf ht⟩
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
theorem two_sound {F : Set (LinClause V)} {S π} (d : Limited F S π) (a b : V→Bool)
    (eq : ∀ f∈S, bit a f=bit b f) (sources : ∀ c∈F, LinClauseSat a c ∨ LinClauseSat b c) :
    ∀ c∈π, LinClauseSat a c ∨ LinClauseSat b c := by
  induction d with
  | nil => simp
  | ax old hc ih =>
    intro c h; rcases List.mem_cons.mp h with rfl|prior
    · exact sources _ hc
    · exact ih _ prior
  | weak old hc w ih =>
    intro c h; rcases List.mem_cons.mp h with rfl|prior
    · exact Or.imp (w a) (w b) (ih _ hc)
    · exact ih _ prior
  | @res π C D f old cp dp hf z o ih =>
    intro c h; rcases List.mem_cons.mp h with rfl|prior
    · cases p : bit a f with
      | false => exact Or.imp (right_sat p) (right_sat ((eq f hf).symm.trans p)) (ih _ dp)
      | true => exact Or.imp (left_sat p) (left_sat ((eq f hf).symm.trans p)) (ih _ cp)
    · exact ih _ prior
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
def cycleMasks : Array Nat := #[0, 2565, 3078, 1539, 2600, 45, 1582, 3115, 3120, 1589, 54, 2611, 1560, 3101, 2590, 27, 2880, 325, 1862, 3395, 360, 2925, 3438, 1899, 1904, 3445, 2934, 371, 3416, 1885, 350, 2907, 3456, 1925, 390, 2947, 1960, 3501, 2990, 427, 432, 2997, 3510, 1971, 2968, 413, 1950, 3483, 1728, 3269, 2758, 195, 3304, 1773, 238, 2795, 2800, 245, 1782, 3315, 216, 2781, 3294, 1755]
theorem sensitive : ∀ x:Cell, ∃ i:Label, (x,true)∈raw i ∧ aa i x=false := by decide +kernel
theorem nonzero_read {π : List (LinClause Cell)} {S : Finset (Form Cell)} (d : Limited (linOfClause '' PHP 4 3) S π)
    (root : (∅ : LinClause Cell)∈π) (z : Cell→Bool) (nonzero : ∃ x,z x=true) :
    ∃ f∈S, bit z f=true := by
  obtain ⟨x,hx⟩ := nonzero
  obtain ⟨i,hi,val0⟩ := sensitive x
  let a := aa i
  let b := toggle a z
  have valid : ∀ c ∈ linOfClause '' PHP 4 3, LinClauseSat a c ∨ LinClauseSat b c := by
    rintro c ⟨G,hG,rfl⟩
    obtain ⟨j,rfl⟩ := covers hG
    by_cases good : ClauseSat a (raw j)
    · exact Or.inl ((linear_iff _ _).mpr good)
    · have off : yes (aa i) (raw j) = false := Bool.eq_false_iff.mpr (fun h => good ((holds _ _).mp h))
      have eq := unique i j off
      subst j
      exact Or.inr ((linear_iff _ _).mpr ⟨(x,true),hi,by simp [b,a,toggle,val0,hx]⟩)
  by_contra! no
  have same : ∀ f∈S,bit a f=bit b f := by
    intro f hf
    have neg : bit z f=false := by simpa using no f hf
    simp [b,toggle_bit,neg]
  have impossible := two_sound d a b same valid ∅ root
  simpa [LinClauseSat] using impossible

theorem board_injection {π : List (LinClause Cell)} {S : Finset (Form Cell)} (d : Limited (linOfClause '' PHP 4 3) S π)
    (root : (∅ : LinClause Cell)∈π) : Function.Injective (fun a : Cell→Bool => fun f : ↥S => bit a f.val) := by
  intro a b eq
  funext x
  by_contra neq
  have diff : toggle a b x=true := by cases ha:a x <;> cases hb:b x <;> simp_all [toggle]
  obtain ⟨f,hf,yes⟩ := nonzero_read d root (toggle a b) ⟨x,diff⟩
  have matchEq : bit a f=bit b f := congrFun eq ⟨f,hf⟩
  rw [toggle_bit,matchEq] at yes
  cases bit b f <;> contradiction

theorem twelve {π : List (LinClause Cell)} {S : Finset (Form Cell)} (d : Limited (linOfClause '' PHP 4 3) S π)
    (root : (∅ : LinClause Cell)∈π) : 12 ≤ S.card := by
  have bound := Fintype.card_le_of_injective _ (board_injection d root)
  have size : 2^12 ≤ 2^S.card := by simpa using bound
  by_contra! h
  have lim : 2^S.card ≤ 2^11 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

def cycleBoard (i : Fin 64) : Cell→Bool := assignment (cycleMasks[i.val]!)
def profile (f:Form Cell) := fun i : Fin 64 => bit (cycleBoard i) f
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem independent_cycles : ∀ i j:Fin 64, (∀ x:Cell, cycleBoard i x=cycleBoard j x) → i=j := by decide +kernel
noncomputable def directions (S : Finset (Form Cell)) : Finset (Fin 64→Bool) := by
  classical
  exact (S.image profile).erase (fun _ => false)
theorem six_outside {π : List (LinClause Cell)} {S : Finset (Form Cell)} (d : Limited (linOfClause '' PHP 4 3) S π)
    (root : (∅ : LinClause Cell)∈π) : 6 ≤ (directions S).card := by
  classical
  have inj : Function.Injective (fun i : Fin 64 => fun f : ↥(directions S) => f.val i) := by
    intro i j eq
    apply independent_cycles i j
    intro x
    have boards : cycleBoard i = cycleBoard j := by
      apply board_injection d root
      funext f
      by_cases null : profile f.val = (fun _ => false)
      · exact (congrFun null i).trans (congrFun null j).symm
      · have member : profile f.val ∈ directions S := Finset.mem_erase.mpr ⟨null,Finset.mem_image.mpr ⟨f.val,f.property,rfl⟩⟩
        exact congrFun eq ⟨profile f.val,member⟩
    exact congrFun boards x
  have bound := Fintype.card_le_of_injective _ inj
  have size : 64 ≤ 2^(directions S).card := by simpa using bound
  by_contra! h
  have lim : 2^(directions S).card ≤ 2^5 := Nat.pow_le_pow_right (by decide) (by omega)
  omega
end PEqualNP.Outside.L_pcx_119.PrivatePath
