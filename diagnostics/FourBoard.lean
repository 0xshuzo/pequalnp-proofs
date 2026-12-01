import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9743.OddMerge
variable {R S : Type}
abbrev Rel (R S : Type) := R → S → Prop
def hit (G : Rel R S) (X : R → Prop) (Y : S → Prop) := ∃ r s, X r ∧ Y s ∧ G r s
def blur (G : Rel R S) (e : R × R) (r : R) (s : S) :=
  G r s ∨ (r=e.1 ∧ G e.2 s) ∨ (r=e.2 ∧ G e.1 s)
def crossing (X D : R → Prop) (e : R × R) :=
  (X e.1 ∧ D e.2) ∨ (X e.2 ∧ D e.1)
def dark (G : Rel R S) (Y : S → Prop) (r : R) := ∃ s,Y s ∧ G r s
def uncolorable (E : Set (R × R)) :=
  ∀ c : R → Prop, ¬∀ e∈E, (c e.1 ∧ ¬c e.2) ∨ (c e.2 ∧ ¬c e.1)

theorem blurHit (G : Rel R S) (e : R × R) (X : R → Prop) (Y : S → Prop) :
    hit (blur G e) X Y ↔ hit G X Y ∨ crossing X (dark G Y) e := by
  constructor
  · rintro ⟨r,s,x,y,h | ⟨rfl,h⟩ | ⟨rfl,h⟩⟩
    · exact Or.inl ⟨r,s,x,y,h⟩
    · exact Or.inr (Or.inl ⟨x,s,y,h⟩)
    · exact Or.inr (Or.inr ⟨x,s,y,h⟩)
  · rintro (⟨r,s,x,y,g⟩|⟨x,s,y,g⟩|⟨x,s,y,g⟩)
    · exact ⟨r,s,x,y,Or.inl g⟩
    · exact ⟨e.1,s,x,y,Or.inr (Or.inl ⟨rfl,g⟩)⟩
    · exact ⟨e.2,s,x,y,Or.inr (Or.inr ⟨rfl,g⟩)⟩

theorem productExact (G : Rel R S) (E : Set (R × R)) (odd : uncolorable E)
    (X : R → Prop) (Y : S → Prop) :
    (∀ e∈E, hit (blur G e) X Y) ↔ hit G X Y := by
  classical
  constructor
  · intro all
    by_contra miss
    have forb {r} (d : dark G Y r) : ¬X r := by
      obtain ⟨s,y,g⟩ := d
      exact fun x => miss ⟨r,s,x,y,g⟩
    apply odd X
    intro e he
    rcases ((blurHit G e X Y).mp (all e he)).resolve_left miss with h|h
    · exact Or.inl ⟨h.1,forb h.2⟩
    · exact Or.inr ⟨h.1,forb h.2⟩
  · intro h e _
    exact (blurHit G e X Y).mpr (Or.inl h)

theorem triangle (a b c : R) :
    uncolorable ({(a,b),(b,c),(c,a)} : Set (R × R)) := by
  classical
  intro col h
  have ab := h (a,b) (by simp)
  have bc := h (b,c) (by simp)
  have ca := h (c,a) (by simp)
  simp only at ab bc ca
  tauto

def vertices (E : Set (R × R)) (r : R) := ∃ e∈E, e.1=r ∨ e.2=r
def privateColumns (G : Rel R S) (E : Set (R × R)) :=
  ∀ r, vertices E r → ∃ s, G r s ∧ ∀ u, vertices E u → G u s → u=r

theorem privateConverse (G : Rel R S) (E : Set (R × R)) (priv : privateColumns G E)
    (ok : ∀ X Y, (∀ e∈E, hit (blur G e) X Y) → hit G X Y) : uncolorable E := by
  classical
  intro c cut
  let X := fun r => vertices E r ∧ c r
  let Y := fun s => ∃ r, vertices E r ∧ ¬c r ∧ G r s ∧ ∀ u, vertices E u → G u s → u=r
  have darkSide (r) (vr : vertices E r) (nc : ¬c r) : dark G Y r := by
    obtain ⟨s,rs,one⟩ := priv r vr
    exact ⟨s,⟨r,vr,nc,rs,one⟩,rs⟩
  have reach : ∀ e∈E, hit (blur G e) X Y := by
    intro e he
    have va : vertices E e.1 := ⟨e,he,Or.inl rfl⟩
    have vb : vertices E e.2 := ⟨e,he,Or.inr rfl⟩
    apply (blurHit G e X Y).mpr
    rcases cut e he with h|h
    · exact Or.inr (Or.inl ⟨⟨va,h.1⟩,darkSide _ vb h.2⟩)
    · exact Or.inr (Or.inr ⟨⟨vb,h.1⟩,darkSide _ va h.2⟩)
  obtain ⟨u,s,⟨vu,cu⟩,⟨r,vr,nc,rs,one⟩,g⟩ := ok X Y reach
  exact nc ((one u vu g) ▸ cu)

end PEqualNP.Outside.L_meta_9743.OddMerge

namespace SplitCompletion.Board
open Finset
abbrev V := Fin 21
def nb (p : V) : Finset V := univ.filter fun q => (#[1179808,262467,524934,1049868,2585,5170,10340,20680,41360,82720,165440,330880,661760,1323520,549889,1099778,102405,204810,409620,819240,1638480][p.val]!).testBit q.val
def hood (b : Bool) (r : V) : Finset V := if b then univ.filter fun c => r ∈ nb c else nb r
def graph (b : Bool) (r c : V) := c∈hood b r
theorem nocycle : ∀ b r s, r≠s → ((hood b r) ∩ (hood b s)).card ≤ 1 := by decide +kernel
theorem degree : ∀ b r, 4≤(hood b r).card := by decide +kernel
def listed : List (Nat×Nat) := [(0, 26), (0, 28), (0, 38), (0, 41), (1, 21), (1, 22), (1, 27), (1, 29), (1, 39), (2, 22), (2, 23), (2, 28), (2, 30), (2, 40), (3, 23), (3, 24), (3, 29), (3, 31), (3, 41), (4, 21), (4, 24), (4, 25), (4, 30), (4, 32), (5, 22), (5, 25), (5, 26), (5, 31), (5, 33), (6, 23), (6, 26), (6, 27), (6, 32), (6, 34), (7, 24), (7, 27), (7, 28), (7, 33), (7, 35), (8, 25), (8, 28), (8, 29), (8, 34), (8, 36), (9, 26), (9, 29), (9, 30), (9, 35), (9, 37), (10, 27), (10, 30), (10, 31), (10, 36), (10, 38), (11, 28), (11, 31), (11, 32), (11, 37), (11, 39), (12, 29), (12, 32), (12, 33), (12, 38), (12, 40), (13, 30), (13, 33), (13, 34), (13, 39), (13, 41), (14, 21), (14, 31), (14, 34), (14, 35), (14, 40), (15, 22), (15, 32), (15, 35), (15, 36), (15, 41), (16, 21), (16, 23), (16, 33), (16, 36), (16, 37), (17, 22), (17, 24), (17, 34), (17, 37), (17, 38), (18, 23), (18, 25), (18, 35), (18, 38), (18, 39), (19, 24), (19, 26), (19, 36), (19, 39), (19, 40), (20, 25), (20, 27), (20, 37), (20, 40), (20, 41)]
instance (b : Bool) (i j : V) : Decidable (graph b i j) := by unfold graph; infer_instance
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem correct : ∀ b (r c : V), graph b r c ↔ (if b then (c.val,21+r.val) else (r.val,21+c.val))∈listed := by decide +kernel

theorem escape (b : Bool) (r t x y : V) (er : r≠t) (ex : x≠t) (ey : y≠t) :
    ∃ j, graph b t j ∧ ¬graph b r j ∧ ¬graph b x j ∧ ¬graph b y j := by
  classical
  by_contra neg
  let T := hood b t
  let P := T ∩ hood b r
  let X := T ∩ hood b x
  let Y := T ∩ hood b y
  have sub : T ⊆ (P ∪ X) ∪ Y := by
    intro j hj
    by_cases rj : j∈hood b r
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hj,rj⟩))
    by_cases xj : j∈hood b x
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hj,xj⟩))
    by_cases yj : j∈hood b y
    · exact mem_union_right _ (mem_inter.mpr ⟨hj,yj⟩)
    exact (neg ⟨j,hj,rj,xj,yj⟩).elim
  have a : P.card≤1 := nocycle b t r er.symm
  have d : X.card≤1 := nocycle b t x ex.symm
  have e : Y.card≤1 := nocycle b t y ey.symm
  have h : 4≤T.card := degree b t
  have i := card_le_card sub
  have k := card_union_le (P∪X) Y
  have l := card_union_le P X
  omega

end SplitCompletion.Board

namespace PEqualNP.Outside.L_meta_9743.OddMerge
open SplitCompletion.Board

theorem privateFour (b : Bool) (E : Set (V × V)) (i j k l : V)
    (ij : i≠j) (ik : i≠k) (il : i≠l) (jk : j≠k) (jl : j≠l) (kl : k≠l)
    (all : ∀ u,vertices E u → u=i ∨ u=j ∨ u=k ∨ u=l) : privateColumns (graph b) E := by
  intro r vr
  have aux (t p q s : V) (ne1 : p≠t) (ne2 : q≠t) (ne3 : s≠t)
      (cases : ∀ u,vertices E u → u=t ∨ u=p ∨ u=q ∨ u=s) :
      ∃ c,graph b t c ∧ ∀ u,vertices E u → graph b u c → u=t := by
    obtain ⟨c,tc,pc,qc,sc⟩ := escape b p t q s ne1 ne2 ne3
    refine ⟨c,tc,?_⟩
    intro u v gu
    rcases cases u v with h|h|h|h
    · exact h
    · exact (pc (h ▸ gu)).elim
    · exact (qc (h ▸ gu)).elim
    · exact (sc (h ▸ gu)).elim
  rcases all r vr with h|h|h|h
  · subst r; exact aux i j k l ij.symm ik.symm il.symm all
  · subst r; apply aux j i k l ij jk.symm jl.symm
    intro u v; specialize all u v; tauto
  · subst r; apply aux k i j l ik jk kl.symm
    intro u v; specialize all u v; tauto
  · subst r; apply aux l i j k il jl kl
    intro u v; specialize all u v; tauto

theorem boardCharacterization (b : Bool) (E : Set (V × V)) (i j k l : V)
    (ij : i≠j) (ik : i≠k) (il : i≠l) (jk : j≠k) (jl : j≠l) (kl : k≠l)
    (all : ∀ u,vertices E u → u=i ∨ u=j ∨ u=k ∨ u=l) :
    (∀ X Y, (∀ e∈E, hit (blur (graph b) e) X Y) ↔ hit (graph b) X Y) ↔ uncolorable E := by
  constructor
  · intro h
    exact privateConverse _ _ (privateFour b E i j k l ij ik il jk jl kl all) (fun X Y => (h X Y).mp)
  · intro h X Y
    exact productExact _ E h X Y

end PEqualNP.Outside.L_meta_9743.OddMerge
