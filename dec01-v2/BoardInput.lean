import Mathlib

namespace MatchingRectangleFloor.TripleSockets

def alice (x : Bool) : Fin 3 := if x then 2 else 0
def bob (y : Bool) : Fin 3 := if y then 2 else 1
def mate (x : Bool) : Equiv.Perm (Fin 3) := if x then Equiv.swap 0 1 else Equiv.swap 1 2

theorem atoms : (∀ x t, mate x (mate x t) = t) ∧
    (∀ x t, mate x t = t ↔ t = alice x) ∧
    (∀ x y, alice x = bob y ↔ x = true ∧ y = true) ∧
    (∀ x y t, mate x t ≠ t → ((bob y = t ∨ bob y = mate x t) ↔ ¬ (x = true ∧ y = true))) := by
  decide

variable {K : Type} [DecidableEq K]

def matching (x : K → Bool) : Equiv.Perm (K × Fin 3) :=
  { toFun := fun p => (p.1,mate (x p.1) p.2)
    invFun := fun p => (p.1,mate (x p.1) p.2)
    left_inv := by rintro ⟨i,t⟩; exact Prod.ext rfl (atoms.1 _ _)
    right_inv := by rintro ⟨i,t⟩; exact Prod.ext rfl (atoms.1 _ _) }

def pool (y : K → Bool) (r : K) (p : K × Fin 3) := p.1 = r ∨ p.2 ≠ bob (y p.1)

theorem exposed (x y : K → Bool) (r : K) (p : K × Fin 3)
    (edge : matching x p ≠ p) (u : pool y r p) (v : pool y r (matching x p)) :
    p.1 = r ∨ x p.1 = true ∧ y p.1 = true := by
  rcases p with ⟨j,t⟩
  have act : mate (x j) t ≠ t := fun e => edge (Prod.ext rfl e)
  by_cases jr : j = r
  · exact Or.inl jr
  · right
    change j = r ∨ t ≠ bob (y j) at u
    change j = r ∨ mate (x j) t ≠ bob (y j) at v
    by_contra miss
    rcases (atoms.2.2.2 (x j) (y j) t act).mpr miss with a|b
    · exact (u.resolve_left jr) a.symm
    · exact (v.resolve_left jr) b.symm

/-- The deletion is accepted on an exposed edge exactly when that edge's
triple is the deleted one and the deleted triple is not a shared bit. -/
theorem accepts (x y : K → Bool) (r : K) (p : K × Fin 3) (edge : matching x p ≠ p) :
    ((r,bob (y r)) = p ∨ (r,bob (y r)) = matching x p) ↔
      p.1 = r ∧ ¬ (x r = true ∧ y r = true) := by
  rcases p with ⟨j,t⟩
  have act : mate (x j) t ≠ t := fun e => edge (Prod.ext rfl e)
  change (((r,bob (y r)) = (j,t)) ∨ ((r,bob (y r)) = (j,mate (x j) t))) ↔ _
  by_cases jr : j = r
  · subst j
    simpa [Prod.mk.injEq] using atoms.2.2.2 (x r) (y r) t act
  · simp [Prod.mk.injEq,jr,Ne.symm jr]

theorem disjoint_forces_accept (x y : K → Bool) (r : K) (p : K × Fin 3)
    (disj : ∀ i, ¬ (x i = true ∧ y i = true))
    (edge : matching x p ≠ p) (u : pool y r p) (v : pool y r (matching x p)) :
    (r,bob (y r)) = p ∨ (r,bob (y r)) = matching x p := by
  apply (accepts x y r p edge).mpr
  exact ⟨(exposed x y r p edge u v).resolve_right (disj _), disj _⟩

end MatchingRectangleFloor.TripleSockets

namespace MatchingRectangleFloor.RawEdges
open TripleSockets
variable {K : Type} [DecidableEq K]

def record (y : K → Bool) (r : K) (z : K × Fin 3) : Bool :=
  decide (z.1 ≠ r ∧ z.2 = bob (y z.1))

theorem free (y : K → Bool) (r : K) (z : K × Fin 3) :
    record y r z = false ↔ pool y r z := by
  by_cases a : z.1=r <;> by_cases b : z.2=bob (y z.1) <;> simp [record,pool,a,b]

/-- Every nontrivial edge in a triple consists of z and its mate, whatever
endpoint z is chosen. -/
theorem classified : ∀ x (z t : Fin 3), mate x z ≠ z → mate x t ≠ t →
    t = z ∨ t = mate x z := by decide

/-- On a unique-intersection input and a deletion away from the intersection,
supply the raw four-edge-endpoint inputs of SeedFiber.half_of_raw_edges. -/
theorem exactly_two (x y : K → Bool) (r s : K) (rs : r ≠ s)
    (one : ∀ i, (x i = true ∧ y i = true) ↔ i=s) :
    let f := matching x; let q := record y r; let u := (r,bob (y r))
    ∃ B C D : K × Fin 3, u ≠ B ∧ u ≠ C ∧ u ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D ∧
      f u = B ∧ f C = D ∧ q u = false ∧ q B = false ∧ q C = false ∧ q D = false ∧
      ∀ p, f p ≠ p → q p = false → q (f p) = false → p=u ∨ p=B ∨ p=C ∨ p=D := by
  let f := matching x
  let q := record y r
  let u := (r,bob (y r))
  let C := (s,(1:Fin 3))
  change ∃ B C' D, u ≠ B ∧ u ≠ C' ∧ u ≠ D ∧ B ≠ C' ∧ B ≠ D ∧ C' ≠ D ∧
    f u = B ∧ f C' = D ∧ q u = false ∧ q B = false ∧ q C' = false ∧ q D = false ∧ _
  have bad : ¬ (x r = true ∧ y r = true) := fun h => rs ((one r).mp h)
  obtain ⟨xs,ys⟩ := (one s).mpr rfl
  have actR : mate (x r) (bob (y r)) ≠ bob (y r) := by
    intro eq
    exact bad ((atoms.2.2.1 _ _).mp ((atoms.2.1 _ _).mp eq).symm)
  have actS : mate (x s) 1 ≠ 1 := by rw [xs]; decide
  have same (p : K × Fin 3) : (f p).1=p.1 := rfl
  refine ⟨f u,C,f C,?_,?_,?_,?_,?_,?_,rfl,rfl,?_,?_,?_,?_,?_⟩
  · intro h; exact actR (congrArg Prod.snd h).symm
  · intro h; exact rs (congrArg Prod.fst h)
  · intro h; exact rs (congrArg Prod.fst h)
  · intro h; exact rs (congrArg Prod.fst h)
  · intro h; exact rs (congrArg Prod.fst h)
  · intro h; exact actS (congrArg Prod.snd h).symm
  · exact (free y r _).mpr (Or.inl rfl)
  · exact (free y r _).mpr (Or.inl rfl)
  · apply (free y r _).mpr
    right
    change (1:Fin 3) ≠ bob (y s)
    rw [ys]; decide
  · apply (free y r _).mpr
    right
    change mate (x s) 1 ≠ bob (y s)
    rw [xs,ys]; decide
  · intro p active qa qb
    have e := exposed x y r p active ((free y r p).mp qa) ((free y r (f p)).mp qb)
    rcases p with ⟨j,t⟩
    have act : mate (x j) t ≠ t := fun h => active (Prod.ext rfl h)
    rcases e with jr | common
    · change j=r at jr
      subst j
      rcases classified (x r) (bob (y r)) t actR act with h|h
      · exact Or.inl (Prod.ext rfl h)
      · exact Or.inr (Or.inl (Prod.ext rfl h))
    · have eq := (one j).mp common
      subst j
      rcases classified (x s) 1 t actS act with h|h
      · exact Or.inr (Or.inr (Or.inl (Prod.ext rfl h)))
      · exact Or.inr (Or.inr (Or.inr (Prod.ext rfl h)))

end MatchingRectangleFloor.RawEdges

namespace MatchingRectangleFloor.MatchBoard
open Finset TripleSockets
variable {K : Type} [DecidableEq K] [Fintype K]

def retained (y : K → Bool) (r : K) : Finset (K × Fin 3) :=
  (univ.erase r).image (fun j => (j,bob (y j)))

theorem retained_card (y : K → Bool) (r : K) :
    (retained y r).card + 1 = Fintype.card K := by
  have inj : Function.Injective (fun j => (j,bob (y j))) := fun _ _ h => congrArg Prod.fst h
  have pos : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨r⟩
  rw [retained,card_image_of_injective _ inj,card_erase_of_mem (mem_univ _),card_univ]
  omega

theorem pool_mem (y : K → Bool) (r : K) (z : K × Fin 3) :
    z∈(retained y r)ᶜ ↔ pool y r z := by
  rcases z with ⟨j,t⟩
  by_cases jr : j = r <;> by_cases jt : t = bob (y j) <;>
    simp_all [pool,retained,Prod.mk.injEq,eq_comm]

theorem pool_card (y : K → Bool) (r : K) :
    ((retained y r)ᶜ).card = 2*Fintype.card K+1 := by
  have hr := retained_card y r
  rw [card_compl,Fintype.card_prod,Fintype.card_fin]
  omega

def fixed_equiv (x : K → Bool) : {p // matching x p = p} ≃ K where
  toFun p := p.val.1
  invFun j := ⟨(j,alice (x j)),Prod.ext rfl ((atoms.2.1 _ _).mpr rfl)⟩
  left_inv := by
    rintro ⟨⟨j,t⟩,h⟩
    apply Subtype.ext
    change (j,alice (x j)) = (j,t)
    exact Prod.ext rfl (((atoms.2.1 _ _).mp (congrArg Prod.snd h)).symm)
  right_inv := by intro j; rfl

/-- A raw involution and the same involution after a public relabeling
have equally many fixed points. Completion can thus be chosen as a function
of the physical f alone, avoiding a seed-dependent splitting of the fiber. -/
def fixed_transport {R V : Type} (e : R ≃ V) (m : Equiv.Perm R) (f : Equiv.Perm V)
    (commute : ∀ r, e (m r) = f (e r)) : {r // m r = r} ≃ {v // f v = v} where
  toFun r := ⟨e r, (commute r).symm.trans (congrArg e r.property)⟩
  invFun v := ⟨e.symm v, e.injective (by rw [commute,e.apply_symm_apply]; exact v.property)⟩
  left_inv := by intro r; apply Subtype.ext; simp
  right_inv := by intro v; apply Subtype.ext; simp

/-- Transport the exact crossing hypothesis and answer along an arbitrary
public ground equivalence, in particular from the padded board into Fin m. -/
theorem relabel_game {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {L : Type} (e : U ≃ V)
    (leaf : Equiv.Perm V → Finset V × Finset V → L) (ans : L → V)
    (rect : ∀ a b (p q : Finset V × Finset V), p.1.card+p.2.card=Fintype.card V+1 →
      q.1.card+q.2.card=Fintype.card V+1 → leaf a p=leaf b q → leaf a q=leaf a p)
    (answer : ∀ a (p : Finset V × Finset V), p.1.card+p.2.card=Fintype.card V+1 →
        ans (leaf a p)∈p.1 ∧ a (ans (leaf a p))∈p.2) :
    ∃ (l : Equiv.Perm U → Finset U × Finset U → L) (s : L → U),
      (∀ a b (p q : Finset U × Finset U), p.1.card+p.2.card=Fintype.card U+1 →
        q.1.card+q.2.card=Fintype.card U+1 → l a p=l b q → l a q=l a p) ∧
      (∀ a (p : Finset U × Finset U), p.1.card+p.2.card=Fintype.card U+1 →
        s (l a p)∈p.1 ∧ a (s (l a p))∈p.2) := by
  let c (p : Finset U × Finset U) := (p.1.map e.toEmbedding,p.2.map e.toEmbedding)
  let t (a : Equiv.Perm U) := (e.symm.trans a).trans e
  have hc (p : Finset U × Finset U) (v : p.1.card+p.2.card=Fintype.card U+1) :
      (c p).1.card+(c p).2.card=Fintype.card V+1 := by
    simpa [c,← Fintype.card_congr e] using v
  refine ⟨fun a p => leaf (t a) (c p),fun i => e.symm (ans i),?_,?_⟩
  · intro a b p q hp hq eq
    exact rect _ _ _ _ (hc p hp) (hc q hq) eq
  · intro a p hp
    obtain ⟨x,y⟩ := answer (t a) (c p) (hc p hp)
    obtain ⟨z,hz,he⟩ := mem_map.mp x
    have link : e.symm (ans (leaf (t a) (c p))) = z := by rw [← he]; simp
    change e.symm (ans (leaf (t a) (c p))) ∈ p.1 ∧ a (e.symm (ans (leaf (t a) (c p)))) ∈ p.2
    rw [link]
    refine ⟨hz,?_⟩
    obtain ⟨z',hz',e'⟩ := mem_map.mp y
    have eq : z' = a z := e.injective (by simpa [t,link] using e')
    exact eq ▸ hz'

end MatchingRectangleFloor.MatchBoard

namespace MatchingRectangleFloor.PhysicalPairing
open Finset
variable {R D P : Type} [DecidableEq R]
abbrev V (R D P : Type) := R ⊕ (D ⊕ P)

/-- Pair the fixed points of the real involution to the dummies, and keep
all padding points fixed. The choice of g can depend on the real matching alone. -/
def hop (f : Equiv.Perm R) (g : {z // f z = z} ≃ D) : V R D P → V R D P
  | .inl r => if h : f r = r then .inr (.inl (g ⟨r,h⟩)) else .inl (f r)
  | .inr (.inl d) => .inl (g.symm d).val
  | .inr (.inr p) => .inr (.inr p)

theorem twice (f : Equiv.Perm R) (hinv : ∀ r, f (f r) = r)
    (g : {z // f z = z} ≃ D) (z : V R D P) : hop f g (hop f g z) = z := by
  rcases z with r | d
  · by_cases eq : f r = r
    · simp [hop,eq]
    · have h : f (f r) ≠ f r := fun t => eq (f.injective t)
      simp [hop,eq,Ne.symm eq,hinv]
  · rcases d with d|p
    · simp [hop,(g.symm d).property]
    · rfl

def permutation (f : Equiv.Perm R) (hinv : ∀ r, f (f r) = r)
    (g : {z // f z = z} ≃ D) : Equiv.Perm (V R D P) :=
  { toFun := hop f g, invFun := hop f g, left_inv := twice f hinv g, right_inv := twice f hinv g }

/-- The actual two sets queried on the two shores. U is the real pool left
after removing the retained markers. -/
def left [Fintype P] (U : Finset R) (w : R) : Finset (V R D P) :=
  (U.erase w).disjSum ((∅ : Finset D).disjSum (univ : Finset P))
def right (U : Finset R) : Finset (V R D P) := U.disjSum (∅ : Finset (D ⊕ P))

theorem exact_shores [Fintype P] (U : Finset R) (w : R) (hw : w∈U)
    (k : ℕ) (u : U.card = 2*k+1) :
    (left (D:=D) (P:=P) U w).card + (right (D:=D) (P:=P) U).card =
      4*k+Fintype.card P+1 := by
  simp [left,right,Finset.card_erase_of_mem hw,u]
  <;> omega

/-- Every valid returned index and its mate are real uncovered points of a
nontrivial real edge. Dummy edges and padding fixed points cannot be returned. -/
theorem valid_edge [Fintype P] (f : Equiv.Perm R) (g : {z // f z = z} ≃ D)
    (U : Finset R) (w : R) (z : V R D P)
    (hz : z∈left U w) (hy : hop f g z∈right U) :
    ∃ r : R, z = Sum.inl r ∧ f r ≠ r ∧ r∈U ∧ f r∈U := by
  rcases z with r|d
  · have l : r∈U.erase w := by simpa [left] using hz
    by_cases h : f r = r
    · simp [hop,h,right] at hy
    · have y : f r∈U := by simpa [hop,h,right] using hy
      exact ⟨r,rfl,h,(mem_erase.mp l).2,y⟩
  · rcases d with d|p
    · simp [left] at hz
    · simp [hop,right] at hy

end MatchingRectangleFloor.PhysicalPairing

namespace MatchingRectangleFloor.PhysicalSelector
open Finset PhysicalPairing
variable {R D P : Type} [Fintype R] [DecidableEq R] [Nonempty R] [Fintype D] [Fintype P]
variable {L : Type}

noncomputable def row (f : Equiv.Perm R) : Equiv.Perm (V R D P) := by
  classical
  exact if h : (∀ r, f (f r)=r) ∧ Fintype.card {r // f r = r} = Fintype.card D then
    permutation f h.1 (Fintype.equivOfCardEq h.2) else Equiv.refl _

def pool (q : R → Bool) : Finset R := univ.filter (fun r => q r = false)

noncomputable def w (q : R → Bool) : R := by
  classical
  exact if h : (pool q).Nonempty then h.choose else Classical.choice inferInstance

theorem mem_w (q : R → Bool) (h : (pool q).Nonempty) : w q∈pool q := by
  simpa [w,h] using h.choose_spec

noncomputable def col (q : R → Bool) : Finset (V R D P) × Finset (V R D P) :=
  (left (pool q) (w q),right (pool q))

/-- The selected real endpoint is computed just from the physical real
matching and marker record. The original leaf map and ans are fixed.
The same selector therefore works on every labeling in a conditional fiber. -/
noncomputable def pick
    (leaf : Equiv.Perm (V R D P) → Finset (V R D P) × Finset (V R D P) → L)
    (ans : L → V R D P) (f : Equiv.Perm R) (q : R → Bool) : R :=
  match ans (leaf (row f) (col q)) with
  | .inl r => r
  | .inr _ => Classical.choice inferInstance

theorem valid
    (leaf : Equiv.Perm (V R D P) → Finset (V R D P) × Finset (V R D P) → L)
    (ans : L → V R D P) (f : Equiv.Perm R) (q : R → Bool)
    (inv : ∀ r, f (f r)=r) (gcard : Fintype.card {r // f r=r} = Fintype.card D)
    (k : ℕ) (u : (pool q).card=2*k+1)
    (answer : ∀ π (b : Finset (V R D P) × Finset (V R D P)),
      b.1.card+b.2.card = 4*k+Fintype.card P+1 →
      ans (leaf π b)∈b.1 ∧ π (ans (leaf π b))∈b.2) :
    let j := pick leaf ans f q
    (ans (leaf (row f) (col q)) = Sum.inl j) ∧ f j ≠ j ∧ q j = false ∧ q (f j)=false := by
  classical
  have nonempty : (pool q).Nonempty := card_pos.mp (by omega)
  have both := answer (row f) (col q)
    (exact_shores (D:=D) (P:=P) (pool q) (w q) (mem_w q nonempty) k u)
  let z := ans (leaf (row f) (col q))
  have hz : z∈left (pool q) (w q) := both.1
  let g : {r // f r=r} ≃ D := Fintype.equivOfCardEq gcard
  have hy : hop f g z ∈ right (pool q) := by
    have h := both.2
    change row f z∈right (pool q) at h
    simpa [row,show (∀ r, f (f r)=r) ∧ Fintype.card {r // f r=r} = Fintype.card D from ⟨inv,gcard⟩,
      permutation,g] using h
  obtain ⟨r,er,act,qr,qf⟩ := valid_edge f g (pool q) (w q) z hz hy
  have sel : pick leaf ans f q = r := by
    have eq : ans (leaf (row f) (col q)) = Sum.inl r := er
    simp [pick,eq]
  dsimp only
  rw [sel]
  exact ⟨er,act,(mem_filter.mp qr).2,(mem_filter.mp qf).2⟩

end MatchingRectangleFloor.PhysicalSelector

namespace MatchingRectangleFloor.BoardInput
open Finset
variable {K V P L : Type} [Fintype K] [DecidableEq K] [Fintype V] [DecidableEq V] [Nonempty V] [Fintype P]
abbrev Board (K V P : Type) := PhysicalPairing.V V K P

/-- An arbitrary valid answer function on the padded board yields the fixed
physical selector, valid on all original bit inputs and all public seeds. -/
theorem valid (leaf : Equiv.Perm (Board K V P) → Finset (Board K V P) × Finset (Board K V P) → L)
    (ans : L → Board K V P)
    (answer : ∀ π (b : Finset (Board K V P) × Finset (Board K V P)),
      b.1.card+b.2.card = 4*Fintype.card K+Fintype.card P+1 →
      ans (leaf π b)∈b.1 ∧ π (ans (leaf π b))∈b.2)
    (x y : K → Bool) (r : K) (e : K×Fin 3 ≃ V) :
    let f := (e.symm.trans (TripleSockets.matching x)).trans e
    let q := fun i => RawEdges.record y r (e.symm i)
    let j := PhysicalSelector.pick leaf ans f q
    (ans (leaf (PhysicalSelector.row f) (PhysicalSelector.col q))=Sum.inl j) ∧
      f j ≠ j ∧ q j = false ∧ q (f j)=false := by
  classical
  let m := TripleSockets.matching x
  let f := (e.symm.trans m).trans e
  let q := fun i => RawEdges.record y r (e.symm i)
  have tr (z : K×Fin 3) : e (m z)=f (e z) := by simp [f]
  have invol (z : K×Fin 3) : m (m z)=z := by
    rcases z with ⟨i,t⟩
    exact Prod.ext rfl (TripleSockets.atoms.1 _ _)
  have inv (v : V) : f (f v)=v := by
    obtain ⟨z,rfl⟩ := e.surjective v
    rw [← tr, ← tr,invol]
  have gcard : Fintype.card {v // f v=v}=Fintype.card K := by
    have card := Fintype.card_congr (MatchBoard.fixed_transport e m f tr)
    exact card.symm.trans (Fintype.card_congr (MatchBoard.fixed_equiv x))
  have eq : PhysicalSelector.pool q = ((MatchBoard.retained y r)ᶜ).map e.toEmbedding := by
    ext v
    obtain ⟨z,rfl⟩ := e.surjective v
    simp [q,PhysicalSelector.pool,RawEdges.free,MatchBoard.pool_mem]
  have u : (PhysicalSelector.pool q).card=2*Fintype.card K+1 := by
    rw [eq,card_map,MatchBoard.pool_card]
  exact PhysicalSelector.valid leaf ans f q inv gcard _ u answer

end MatchingRectangleFloor.BoardInput

namespace MatchingRectangleFloor.Padding
open Finset

abbrev J (m : ℕ) := Fin (2*(m/16)-1)
abbrev K (m : ℕ) := Option (J m ⊕ J m)
abbrev R (m : ℕ) := K m × Fin 3
abbrev P (m : ℕ) := Fin (m-4*Fintype.card (K m))
abbrev Full (m : ℕ) := R m ⊕ (K m ⊕ P m)

theorem sizes (m : ℕ) (large : 16 ≤ m) :
    0 < m/16 ∧ Fintype.card (J m)+1=2*(m/16) ∧
    Fintype.card (K m)=4*(m/16)-1 ∧
    4*Fintype.card (K m)+Fintype.card (P m)=m ∧ Fintype.card (Full m)=m := by
  simp [J,K,R,P,Full,Fintype.card_sum,Fintype.card_prod]
  omega

noncomputable def board (m : ℕ) (large : 16 ≤ m) : Full m ≃ Fin m :=
  Fintype.equivOfCardEq ((sizes m large).2.2.2.2.trans (Fintype.card_fin m).symm)

theorem anchor (m : ℕ) (large : 16 ≤ m) : ∃ a : Finset (J m), a.card=m/16 := by
  have sz := (sizes m large).2.1
  obtain ⟨a,_,h⟩ := exists_subset_card_eq (s:=(univ : Finset (J m)))
    (by rw [card_univ]; omega : m/16 ≤ (univ : Finset (J m)).card)
  exact ⟨a,h⟩

end MatchingRectangleFloor.Padding
