import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_134.ChartBudget
open Finset
variable {A J : Type} [DecidableEq A]

/-- Every distinct binary site with disjoint child label sets supplies its own
index and a fixed anchor from each child. Reuse of that physical site is free. -/
inductive Gather (pair : J → A × A) : Finset A → Prop where
  | source (a : A) : Gather pair {a}
  | overlap {S T} (hs : Gather pair S) (ht : Gather pair T)
      (x : A) (sx : x ∈ S) (tx : x ∈ T) : Gather pair (S ∪ T)
  | link {S T} (hs : Gather pair S) (ht : Gather pair T)
      (j : J) (left : (pair j).1 ∈ S) (right : (pair j).2 ∈ T) : Gather pair (S ∪ T)

theorem join_constant {S T : Finset A} {c : A→Bool} (x y : A)
    (sx : x∈S) (ty : y∈T) (xy : c x=c y)
    (hs : ∀ a∈S,∀ b∈S,c a=c b) (ht : ∀ a∈T,∀ b∈T,c a=c b) :
    ∀ a∈S∪T, ∀ b∈S∪T, c a=c b := by
  have one : ∀ a∈S∪T,c a=c x := by
    intro a ha
    rcases mem_union.mp ha with h|h
    · exact hs a h x sx
    · exact (ht a h y ty).trans xy.symm
  exact fun a ha b hb => (one a ha).trans (one b hb).symm

theorem constant {pair : J → A × A} {S : Finset A} (g : Gather pair S)
    (c : A→Bool) (eq : ∀ j,c (pair j).1=c (pair j).2) : ∀ a∈S,∀ b∈S,c a=c b := by
  induction g with
  | source a => simp
  | overlap _ _ x sx tx h1 h2 => exact join_constant x x sx tx rfl h1 h2
  | link _ _ j sx ty h1 h2 => exact join_constant _ _ sx ty (eq j) h1 h2

def code (pair : J → A × A) (o:A) (c:A→Bool) : Bool × (J→Bool) :=
  (c o,fun j => c (pair j).1 ^^ c (pair j).2)
theorem exchange (a b c d : Bool) (h : (a ^^ b)=(c ^^ d)) : (a ^^ c)=(b ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all
theorem retrieve (a b : Bool) (h : (a ^^ b)=false) : a=b := by
  cases a <;> cases b <;> simp_all
theorem encodes [Fintype A] {pair : J → A × A} (o:A) (g : Gather pair univ) :
    Function.Injective (code pair o) := by
  intro c d h
  have zero : c o=d o := congrArg Prod.fst h
  have e : ∀ j,(c (pair j).1 ^^ c (pair j).2)=(d (pair j).1 ^^ d (pair j).2) :=
    fun j => congrFun (congrArg Prod.snd h) j
  have shared := constant g (fun a => c a ^^ d a) (fun j => exchange _ _ _ _ (e j))
  funext a
  apply retrieve
  have same := shared a (mem_univ _) o (mem_univ _)
  simpa [zero] using same

theorem php_budget [Fintype J] {pair : J → Fin 8 × Fin 8} (g : Gather pair univ) :
    7 ≤ Fintype.card J := by
  classical
  have bound := Fintype.card_le_of_injective _ (encodes (0:Fin 8) g)
  have size : 2^8 ≤ 2 * 2^Fintype.card J := by simpa using bound
  by_contra! h
  have lim : 2^Fintype.card J ≤ 2^6 := Nat.pow_le_pow_right (by decide) (by omega)
  omega
end PEqualNP.Outside.L_pcx_134.ChartBudget

namespace PEqualNP.Outside.L_pcx_134.Chart16
open PEqualNP.ProofComplexity
variable {V:Type} [DecidableEq V]
abbrev Form (V : Type) := Finset V
def bit (a : V → Bool) (f : Form V) : Bool := decide (Odd (f.filter (fun v => a v=true)).card)
theorem equation (a : V → Bool) (f : Form V) (v : Bool) : LinEqSat a (f,v) ↔ bit a f = v := by
  cases v <;> simp [LinEqSat,bit]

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


abbrev Cell := Fin 5
abbrev Label := Fin 8
def raws : Array (Clause Cell) := #[{(0,true),(1,true)}, {(0,true),(2,true)}, {(0,false),(3,true)}, {(0,false),(4,true)}, {(1,true),(2,true)}, {(1,false),(3,false)}, {(2,false),(4,false)}, {(3,true),(4,true)}]
def privates : Array Nat := #[12, 18, 19, 13, 25, 14, 22, 6]

def assignment (n:Nat) (i:Cell) := n.testBit i.val
def raw (i:Label) := raws[i.val]!
def aa (i:Label) := assignment (privates[i.val]!)
def formula := Set.range raw
theorem covers {g:Clause Cell} (mem:g∈formula) : ∃i:Label,raw i=g := mem
def yes (a:Cell→Bool) (g:Clause Cell) := decide (∃ l∈g,a l.1=l.2)
theorem holds (a:Cell→Bool) (g:Clause Cell) : yes a g=true ↔ ClauseSat a g := by simp [yes,ClauseSat]
theorem unique : ∀ i j:Label, yes (aa i) (raw j)=false → i=j := by decide +kernel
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
theorem model {π : List (LinClause Cell)} (pr : IsLinDerivation (linOfClause '' formula) π) :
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

theorem physical_tree {π : List (LinClause Cell)} (pf:IsLinRefutation (formula) π) :
    ∃ (t:Tree) (w:Nat), 8+(nodes t).card+w ≤ π.length ∧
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
  have size : 8 ≤ R.card := by
    have ac := Finset.card_le_card lr
    simpa [allLeaves] using ac
  exact ⟨t,w,by have bound := Finset.card_le_card nb; omega,allLeaves,good⟩
open PEqualNP.Outside.L_pcx_134.ChartBudget
def separate : Tree→Prop
  | .leaf _ => False
  | .split _ n y => ∀ k∈leaves n,k∉leaves y
noncomputable def links (B:Finset Tree) : Finset Tree := by classical exact B.filter separate
def anchor : Tree → Label × Label
  | .leaf j => (j,j)
  | .split _ n y => (answer n (fun _=>false),answer y (fun _=>false))
theorem gather_nodes (B:Finset Tree) (t:Tree) (cover : nodes t ⊆ B) :
    Gather (fun j:↥(links B) => anchor j.val) (leaves t) := by
  classical
  induction t with
  | leaf j => exact .source j
  | split q n y hn hy =>
    have l := hn (fun z hz => cover (Finset.mem_insert_of_mem (Finset.mem_union_left _ hz)))
    have r := hy (fun z hz => cover (Finset.mem_insert_of_mem (Finset.mem_union_right _ hz)))
    by_cases mix : ∃ k∈leaves n,k∈leaves y
    · obtain ⟨k,kn,ky⟩ := mix
      exact .overlap l r k kn ky
    · have off : separate (.split q n y) := fun k kn ky => mix ⟨k,kn,ky⟩
      have idx : Tree.split q n y∈links B :=
        Finset.mem_filter.mpr ⟨cover (Finset.mem_insert_self ..),off⟩
      exact .link l r ⟨_,idx⟩ (answer_mem n _) (answer_mem y _)

theorem physical_overlap_budget {π : List (LinClause Cell)} (pf:IsLinRefutation (formula) π) :
    ∃ (t:Tree) (w:Nat), 15+((nodes t) \ links (nodes t)).card+w ≤ π.length ∧
        leaves t=Finset.univ ∧ ∀ a:Cell→Bool,yes a (raw (answer t a))=false := by
  classical
  obtain ⟨t,w,count,cover,good⟩ := physical_tree pf
  have g := gather_nodes (nodes t) t (fun _ h => h)
  rw [cover] at g
  have first := php_budget g
  have bound : 7 ≤ (links (nodes t)).card := by simpa using first
  have sub : links (nodes t) ⊆ nodes t := Finset.filter_subset _ _
  have subcount := Finset.card_sdiff_add_card_eq_card sub
  exact ⟨t,w,by omega,cover,good⟩
def halves : Array (Finset Cell) := #[{0}, {1}, {0,1}, {2}, {0,2}, {1,2}, {0,1,2}, {3}, {0,3}, {1,3}, {0,1,3}, {2,3}, {0,2,3}, {1,2,3}, {0,1,2,3}, {4}, {0,4}, {1,4}, {0,1,4}, {2,4}, {0,2,4}, {1,2,4}, {0,1,2,4}, {3,4}, {0,3,4}, {1,3,4}, {0,1,3,4}, {2,3,4}, {0,2,3,4}, {1,2,3,4}, {0,1,2,3,4}]
def selections : Array (Array Nat) := #[#[6, 12, 14, 18, 22, 13, 19, 25, 27],
#[4, 13, 17, 29, 6, 11, 18, 19, 22],
#[0, 11, 19, 6, 13, 14, 17, 18, 22],
#[2, 9, 19, 27, 6, 12, 13, 14, 21],
#[0, 13, 21, 6, 9, 12, 14, 19, 22],
#[6, 8, 14, 22, 2, 12, 13, 19, 27],
#[6, 8, 13, 14, 19, 22, 2, 12, 15],
#[4, 17, 18, 22, 10, 12, 13, 25, 29],
#[4, 13, 18, 22, 25, 27, 1, 10, 12],
#[0, 11, 21, 6, 12, 13, 18, 19, 22],
#[4, 10, 13, 19, 25, 29, 6, 11, 12],
#[2, 12, 13, 14, 17, 29, 4, 9, 10],
#[2, 9, 12, 14, 21, 4, 10, 13, 17],
#[6, 10, 12, 13, 17, 22, 2, 9, 14],
#[6, 9, 10, 12, 19, 22, 4, 13, 14],
#[2, 9, 12, 14, 18, 19, 20, 25, 27],
#[2, 12, 14, 19, 25, 29, 1, 18, 20],
#[4, 9, 18, 19, 22, 27, 2, 11, 17],
#[3, 12, 18, 22, 25, 2, 9, 14, 19],
#[0, 11, 21, 6, 12, 13, 14, 18, 19],
#[2, 13, 19, 20, 25, 27, 6, 9, 12],
#[6, 9, 14, 18, 19, 20, 2, 11, 12],
#[6, 13, 14, 17, 18, 20, 2, 9, 12],
#[2, 25, 27, 28, 9, 12, 14, 18, 19],
#[6, 9, 19, 26, 28, 3, 12, 14, 18],
#[4, 11, 18, 19, 22, 25, 2, 9, 12],
#[4, 13, 14, 17, 18, 22, 2, 11, 12],
#[2, 12, 13, 14, 21, 25, 4, 9, 10],
#[2, 9, 12, 14, 19, 22, 4, 13, 18],
#[6, 12, 13, 18, 19, 25, 30, 2, 9],
#[6, 9, 12, 18, 23, 27, 2, 13, 14]]

def halfForm (p:Fin 31) : Finset Cell := halves[p.val]!
def witness (p:Fin 31) (j:Fin 9) := assignment ((selections[p.val]!)[j.val]!)
theorem half_cover : ∀ q:Finset Cell, q=∅ ∨ ∃ p:Fin 31,halfForm p=q := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem pack : ∀ p:Fin 31, ∀ i j:Fin 9, ∀ k:Label,
  yes (witness p i) (raw k)=false → yes (witness p j) (raw k)=false →
  bit (witness p i) (halfForm p)=bit (witness p j) (halfForm p) → i=j := by decide +kernel
theorem live_label : ∀ k:Label,∃ i:Label,yes (aa i) (raw k)=true := by decide +kernel

theorem hit_root (p:Fin 31) (n y:Tree)
    (good : ∀ a:Cell→Bool,yes a (raw (answer (.split (halfForm p) n y) a))=false) :
    ¬separate (.split (halfForm p) n y) := by
  intro disjoint
  let pick (i:Fin 9) := answer (.split (halfForm p) n y) (witness p i)
  have inj : Function.Injective pick := by
    intro i j eq
    have vi : yes (witness p i) (raw (pick i))=false := good _
    have vj : yes (witness p j) (raw (pick i))=false := by rw [eq]; exact good _
    apply pack p i j (pick i) vi vj
    cases a:bit (witness p i) (halfForm p) <;> cases b:bit (witness p j) (halfForm p)
    · rfl
    · exfalso
      have v1 : pick i∈leaves n := by simpa [pick,answer,a] using answer_mem n (witness p i)
      have v2 : pick j∈leaves y := by simpa [pick,answer,b] using answer_mem y (witness p j)
      exact disjoint _ v1 (eq.symm ▸ v2)
    · exfalso
      have v1 : pick i∈leaves y := by simpa [pick,answer,a] using answer_mem y (witness p i)
      have v2 : pick j∈leaves n := by simpa [pick,answer,b] using answer_mem n (witness p j)
      exact disjoint _ v2 (eq ▸ v1)
    · rfl
  have contra := Fintype.card_le_of_injective pick inj
  simpa using contra

theorem must_share (t:Tree) (good : ∀ a:Cell→Bool,yes a (raw (answer t a))=false) :
    ∃ z∈nodes t,¬separate z := by
  induction t with
  | leaf k =>
    obtain ⟨i,hi⟩ := live_label k
    have h := good (aa i)
    simp only [answer] at h
    rw [hi] at h; contradiction
  | split q n y hn hy =>
    rcases half_cover q with rfl|⟨p,rfl⟩
    · have h : ∀ a:Cell→Bool,yes a (raw (answer n a))=false := by
        intro a
        simpa [answer,bit] using good a
      obtain ⟨z,hz,sep⟩ := hn h
      exact ⟨z,Finset.mem_insert_of_mem (Finset.mem_union_left _ hz),sep⟩
    · exact ⟨_,Finset.mem_insert_self ..,hit_root p n y good⟩
theorem lower (π : List (LinClause Cell)) (r : IsLinRefutation formula π) : 16 ≤ π.length := by
  classical
  obtain ⟨t,w,count,_,good⟩ := physical_overlap_budget r
  obtain ⟨z,hz,sep⟩ := must_share t good
  have mem : z∈(nodes t) \ links (nodes t) :=
    Finset.mem_sdiff.mpr ⟨hz,fun v => sep ((Finset.mem_filter.mp v).2)⟩
  have one := Finset.card_pos.mpr (show ((nodes t) \ links (nodes t)).Nonempty from ⟨z,mem⟩)
  omega
abbrev Full := Fin 5 × Fin 2
def original (i j:Fin 5) (h:Fin 2→Bool) : Clause Full :=
  Finset.univ.image (fun b:Fin 2 => ((i,b),!(h b))) ∪ Finset.univ.image (fun b:Fin 2 => ((j,b),!(h b)))
def word (i:Fin 5) (b:Bool) : Nat :=
  if b then #[1,2,3,2,3][i.val]! else #[0,0,0,1,1][i.val]!
def lift (a:Cell→Bool) (x:Full) := (word x.1 (a x.1)).testBit x.2.val
def yesFull (a:Full→Bool) (g:Clause Full) := decide (∃ l∈g,a l.1=l.2)
theorem holdsFull (a:Full→Bool) (g:Clause Full) : yesFull a g=true ↔ ClauseSat a g := by simp [yesFull,ClauseSat]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem map_sources : ∀ i j:Fin 5, ∀ h:Fin 2→Bool, i≠j → ∃ k:Label,∀ a:Cell→Bool,
    yesFull (lift a) (original i j h)=false → yes a (raw k)=false := by decide +kernel
theorem ax_on_chart {c:LinClause Full} (hc : c∈linOfClause '' BPHP 5 2) :
    ∃ k:Label, ∀ a:Cell→Bool, ¬LinClauseSat (lift a) c → yes a (raw k)=false := by
  obtain ⟨_,⟨i,j,h,ne,rfl⟩,rfl⟩ := hc
  obtain ⟨k,ok⟩ := map_sources i j h ne
  refine ⟨k,fun a bad => ok a (Bool.eq_false_iff.mpr (fun sat => ?_))⟩
  exact bad ((linear_iff _ _).mpr ((holdsFull _ _).mp sat))
def offset (q:Form Full) := bit (lift (fun _=>false)) q
def pull (q:Form Full) : Form Cell :=
  Finset.univ.filter (fun i:Cell => bit (lift (fun j => decide (i=j))) q ≠ offset q)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem map_queries : ∀ q:Form Full, ∀ a:Cell→Bool, bit (lift a) q=(bit a (pull q) ^^ offset q) := by decide +kernel

abbrev LF := LinClause Full
def fails (d:LF) (a:Cell→Bool) := ¬LinClauseSat (lift a) d
def leafable (d:LF) := ∃ k:Label,∀ a:Cell→Bool,fails d a → yes a (raw k)=false
def fixedBit (d:LF) (q:Form Full) (s:Bool) := ∀ a:Cell→Bool,fails d a → bit (lift a) q=s
noncomputable def fee (d:LF) (q:Form Full) : Nat := by
  classical
  exact if leafable d ∨ fixedBit d q false ∨ fixedBit d q true then 0 else 1

inductive Charged : List LF → Nat→Prop where
  | nil : Charged [] 0
  | ax {π n c} (old:Charged π n) (raw:c∈linOfClause '' BPHP 5 2) : Charged (c::π) n
  | weak {π n c d} (old:Charged π n) (parent:c∈π) (w:∀ a, LinClauseSat a c→LinClauseSat a d) : Charged (d::π) n
  | res {π n c d q} (old:Charged π n) (left:c∈π) (right:d∈π) (neg:(q,false)∈c) (pos:(q,true)∈d) :
      Charged ((c.erase (q,false) ∪ d.erase (q,true))::π) (n+fee (c.erase (q,false) ∪ d.erase (q,true)) q)
theorem log_exists {π : List LF} (d : IsLinDerivation (linOfClause '' BPHP 5 2) π) : ∃ n,Charged π n := by
  induction d with
  | nil => exact ⟨0,.nil⟩
  | ax _ h ih => obtain ⟨n,t⟩ := ih; exact ⟨n,.ax t h⟩
  | weak _ m w ih => obtain ⟨n,t⟩ := ih; exact ⟨n,.weak t m w⟩
  | res _ m k step ih =>
    obtain ⟨n,t⟩ := ih
    obtain ⟨q,hn,hp,rfl⟩ := step
    exact ⟨_,.res t m k hn hp⟩

def works (t:Tree) (c:LF) := ∀ a:Cell→Bool,fails c a → yes a (raw (answer t a))=false
def bank (B:Finset Tree) (π:List LF) := ∀ c∈π,∃ t:Tree,nodes t⊆B ∧ works t c
theorem add_bank {B H π c} (old:bank B π) (sub:B⊆H) {t} (nt:nodes t⊆H) (ok:works t c) :
    bank H (c::π) := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl|prior
  · exact ⟨t,nt,ok⟩
  · obtain ⟨s,ns,rep⟩ := old d prior
    exact ⟨s,ns.trans sub,rep⟩

theorem project_log {π:List LF} {n:Nat} (log:Charged π n) :
    ∃ B:Finset Tree,B.card≤n ∧ bank B π := by
  classical
  induction log with
  | nil => exact ⟨∅,by simp,by simp [bank]⟩
  | ax _ h ih =>
    obtain ⟨B,hb,old⟩ := ih
    obtain ⟨k,ok⟩ := ax_on_chart h
    exact ⟨B,hb,add_bank old (fun _ a=>a) (t:=.leaf k) (by simp [nodes]) ok⟩
  | weak _ m w ih =>
    obtain ⟨B,hb,old⟩ := ih
    obtain ⟨t,nt,ok⟩ := old _ m
    exact ⟨B,hb,add_bank old (fun _ a=>a) nt (fun a bad => ok a (fun pos=>bad (w _ pos)))⟩
  | @res π n c d q _ cl dr h0 h1 ih =>
    obtain ⟨B,hb,old⟩ := ih
    obtain ⟨y,ny,wy⟩ := old c cl
    obtain ⟨x,nx,wx⟩ := old d dr
    let r := c.erase (q,false) ∪ d.erase (q,true)
    have cap : B.card≤n+fee r q := by omega
    by_cases leaf : leafable r
    · obtain ⟨k,ok⟩ := leaf
      exact ⟨B,cap,add_bank old (fun _ a=>a) (t:=.leaf k) (by simp [nodes]) ok⟩
    by_cases f0 : fixedBit r q false
    · exact ⟨B,cap,add_bank old (fun _ a=>a) nx (fun a bad => wx a (fun sat=>bad (right_sat (f0 a bad) sat)))⟩
    by_cases f1 : fixedBit r q true
    · exact ⟨B,cap,add_bank old (fun _ a=>a) ny (fun a bad => wy a (fun sat=>bad (left_sat (f1 a bad) sat)))⟩
    have pay : fee r q=1 := by simp [fee,leaf,f0,f1]
    let t := if offset q then Tree.split (pull q) y x else Tree.split (pull q) x y
    have fit : nodes t ⊆ insert t B := by
      cases z:offset q <;> simp only [t,z,Bool.false_eq_true,if_false,if_true,nodes]
      · exact Finset.insert_subset_insert _ (Finset.union_subset nx ny)
      · exact Finset.insert_subset_insert _ (Finset.union_subset ny nx)
    have ok : works t r := by
      intro a bad
      have hy (h:bit (lift a) q=true) := wy a (fun sat=>bad (left_sat h sat))
      have hx (h:bit (lift a) q=false) := wx a (fun sat=>bad (right_sat h sat))
      have h := map_queries q a
      cases z:offset q <;> cases u:bit a (pull q) <;> simp_all [t,answer]
    refine ⟨insert t B,?_,add_bank old (Finset.subset_insert ..) fit ok⟩
    have inc := Finset.card_insert_le t B
    change (insert t B).card≤n+fee r q
    omega

theorem eight_surviving {π:List LF} {n:Nat} (log:Charged π n) (root:(∅:LF)∈π) : 8 ≤ n := by
  classical
  obtain ⟨B,cost,pool⟩ := project_log log
  obtain ⟨t,nt,works⟩ := pool ∅ root
  have good (a:Cell→Bool) := works a (by simp [fails,LinClauseSat])
  have allLeaves : leaves t=Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    have same := unique j (answer t (aa j)) (good (aa j))
    exact same.symm ▸ answer_mem t (aa j)
  have g := gather_nodes (nodes t) t (fun _ h=>h)
  rw [allLeaves] at g
  have minLinks := PEqualNP.Outside.L_pcx_134.ChartBudget.php_budget g
  have seven : 7 ≤ (links (nodes t)).card := by simpa using minLinks
  obtain ⟨z,hz,sep⟩ := must_share t good
  have mem : z∈(nodes t) \ links (nodes t) := Finset.mem_sdiff.mpr ⟨hz,fun v=>sep ((Finset.mem_filter.mp v).2)⟩
  have pos := Finset.card_pos.mpr (show ((nodes t) \ links (nodes t)).Nonempty from ⟨z,mem⟩)
  have sum := Finset.card_sdiff_add_card_eq_card (show links (nodes t)⊆nodes t from Finset.filter_subset _ _)
  have lim := Finset.card_le_card nt
  omega
end PEqualNP.Outside.L_pcx_134.Chart16
