import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9737.ThreeCorners

variable {R L : Type} (E : R → L → Prop)
abbrev Flag (R L : Type) := R × L
def SquareFree : Prop := ∀ r s l m, E r l → E r m → E s l → E s m → r=s ∨ l=m
def Compatible (a b : Flag R L) := E a.1 b.2 ∨ E b.1 a.2

theorem corners (sf : SquareFree E) {p : R} {q : L} (pq : E p q)
    {A B C : Set (Flag R L)}
    (ha : ∀a∈A, a.1≠p ∧ E a.1 q ∧ ¬E a.1 a.2)
    (hb : ∀b∈B, b.2≠q ∧ E p b.2 ∧ ¬E b.1 b.2)
    (hc : ∀c∈C, E c.1 q ∧ E p c.2 ∧ ¬E c.1 c.2)
    (ab : ∀a∈A,∀b∈B,Compatible E a b)
    (ac : ∀a∈A,∀c∈C,Compatible E a c)
    (bc : ∀b∈B,∀c∈C,Compatible E b c)
    {a b c : Flag R L} (ma : a∈A) (mb : b∈B) (mc : c∈C) :
    (∀ z∈A, z.2=a.2 ∧ E z.1 q ∧ z.1≠p ∧ z.1≠c.1) ∧
    (∀ z∈B, z.1=b.1 ∧ E p z.2 ∧ z.2≠q ∧ z.2≠c.2) ∧
    (∀ z∈C, z=c) ∧ E b.1 a.2 ∧ E c.1 a.2 ∧ E b.1 c.2 := by
  have hole (r : R) (l : L) (nr : r≠p) (nl : l≠q)
      (hq : E r q) (hp : E p l) : ¬E r l := by
    intro hit
    rcases sf r p l q hit hq hp pq with e|e
    · exact nr e
    · exact nl e
  have cr (z) (m : z∈C) : z.1≠p := by
    intro e
    exact (hc z m).2.2 (by simpa only [e] using (hc z m).2.1)
  have cl (z) (m : z∈C) : z.2≠q := by
    intro e
    exact (hc z m).2.2 (by simpa only [e] using (hc z m).1)
  have one (x) (mx : x∈A) (y) (my : y∈B) : E y.1 x.2 :=
    (ab x mx y my).resolve_left (hole _ _ (ha x mx).1 (hb y my).1 (ha x mx).2.1 (hb y my).2.1)
  have two (x) (mx : x∈A) (z) (mz : z∈C) : E z.1 x.2 :=
    (ac x mx z mz).resolve_left (hole _ _ (ha x mx).1 (cl z mz) (ha x mx).2.1 (hc z mz).2.1)
  have three (y) (my : y∈B) (z) (mz : z∈C) : E y.1 z.2 :=
    (bc y my z mz).resolve_right (hole _ _ (cr z mz) (hb y my).1 (hc z mz).1 (hb y my).2.1)
  have br : b.1≠c.1 := by
    intro e
    exact (hc c mc).2.2 (e ▸ three b mb c mc)
  have al : a.2≠c.2 := by
    intro e
    exact (hc c mc).2.2 (e ▸ two a ma c mc)
  have col : a.2≠q := by
    intro e
    exact (ha a ma).2.2 (by simpa only [e] using (ha a ma).2.1)
  have row : b.1≠p := by
    intro e
    exact (hb b mb).2.2 (by simpa only [e] using (hb b mb).2.1)
  refine ⟨?_,?_,?_,one a ma b mb,two a ma c mc,three b mb c mc⟩
  · intro z mz
    have eq := (sf b.1 c.1 z.2 a.2 (one z mz b mb) (one a ma b mb)
      (two z mz c mc) (two a ma c mc)).resolve_left br
    refine ⟨eq,(ha z mz).2.1,(ha z mz).1,?_⟩
    intro e
    exact (ha z mz).2.2 (by simpa only [e] using two z mz c mc)
  · intro z mz
    have eq := (sf z.1 b.1 a.2 c.2 (one a ma z mz) (three z mz c mc)
      (one a ma b mb) (three b mb c mc)).resolve_right al
    refine ⟨eq,(hb z mz).2.1,(hb z mz).1,?_⟩
    intro e
    exact (hb z mz).2.2 (by simpa only [e] using three z mz c mc)
  · intro z mz
    apply Prod.ext
    · exact (sf z.1 c.1 a.2 q (two a ma z mz) (hc z mz).1
        (two a ma c mc) (hc c mc).1).resolve_right col
    · exact (sf b.1 p z.2 c.2 (three b mb z mz) (three b mb c mc)
        (hc z mz).2.1 (hc c mc).2.1).resolve_left row

end PEqualNP.Outside.L_meta_9737.ThreeCorners

namespace PEqualNP.Outside.L_meta_9737.ThreeCorners
variable {R L : Type}
abbrev Board (R L : Type) := Set R × Set L
def graph (E : R → L → Prop) (x : Board R L) := ∃r∈x.1, ∃l∈x.2,E r l
def dy (a : Flag R L) : Board R L := ({a.1},{a.2})
def row (p : R) : Board R L := ({p},∅)
def col (q : L) : Board R L := (∅,{q})
def SafeTwo (E : R → L → Prop) (f g : Board R L → Prop) := ∀x,f x → g x → graph E x

theorem atoms {E : R → L → Prop} {f g : Board R L → Prop} (mf : Monotone f) (mg : Monotone g)
    (safe : SafeTwo E f g) {a b : Flag R L}
    (fa : f (dy a)) (gb : g (dy b)) (na : ¬E a.1 a.2) (nb : ¬E b.1 b.2) :
    Compatible E a b := by
  let x : Board R L := ({a.1,b.1},{a.2,b.2})
  have af : dy a ≤ x := by constructor <;> simp [dy,x]
  have bg : dy b ≤ x := by constructor <;> simp [dy,x]
  obtain ⟨r,rr,l,ll,ed⟩ := safe x (mf af fa) (mg bg gb)
  have re : r=a.1 ∨ r=b.1 := by simpa [x] using rr
  have le : l=a.2 ∨ l=b.2 := by simpa [x] using ll
  rcases re with rfl|rfl <;> rcases le with rfl|rfl
  · exact (na ed).elim
  · exact Or.inl ed
  · exact Or.inr ed
  · exact (nb ed).elim

theorem withCol {E : R → L → Prop} {f g : Board R L → Prop} (mf : Monotone f) (mg : Monotone g)
    (safe : SafeTwo E f g) {a : Flag R L} {q : L} (fa : f (dy a)) (gq : g (col q))
    (na : ¬E a.1 a.2) : E a.1 q := by
  let x : Board R L := ({a.1},{a.2,q})
  have af : dy a ≤ x := by constructor <;> simp [dy,x]
  have bg : col q ≤ x := by constructor <;> simp [col,x]
  obtain ⟨r,rr,l,ll,ed⟩ := safe x (mf af fa) (mg bg gq)
  have h : r=a.1 := by simpa [x] using rr
  have j : l=a.2 ∨ l=q := by simpa [x] using ll
  rw [h] at ed
  rcases j with rfl|rfl
  · exact (na ed).elim
  · exact ed

theorem withRow {E : R → L → Prop} {f g : Board R L → Prop} (mf : Monotone f) (mg : Monotone g)
    (safe : SafeTwo E f g) {b : Flag R L} {p : R} (fp : f (row p)) (gb : g (dy b))
    (nb : ¬E b.1 b.2) : E p b.2 := by
  let x : Board R L := ({p,b.1},{b.2})
  have af : row p ≤ x := by constructor <;> simp [row,x]
  have bg : dy b ≤ x := by constructor <;> simp [dy,x]
  obtain ⟨r,rr,l,ll,ed⟩ := safe x (mf af fp) (mg bg gb)
  have h : l=b.2 := by simpa [x] using ll
  have j : r=p ∨ r=b.1 := by simpa [x] using rr
  rw [h] at ed
  rcases j with rfl|rfl
  · exact ed
  · exact (nb ed).elim

def noise (E : R → L → Prop) (f : Board R L → Prop) : Set (Flag R L) :=
  {a | f (dy a) ∧ ¬E a.1 a.2}
def outsideRow (E : R → L → Prop) (f : Board R L → Prop) (p : R) : Set (Flag R L) :=
  {a | a∈noise E f ∧ a.1≠p}
def outsideCol (E : R → L → Prop) (f : Board R L → Prop) (q : L) : Set (Flag R L) :=
  {a | a∈noise E f ∧ a.2≠q}

theorem physicalCorners {E : R → L → Prop} (sf : SquareFree E)
    {p : R} {q : L} (pq : E p q) {f g k : Board R L → Prop}
    (mf : Monotone f) (mg : Monotone g) (mk : Monotone k)
    (med : ∀ x, (f x ∧ g x ∨ f x ∧ k x ∨ g x ∧ k x) → graph E x)
    (fp : f (row p)) (gq : g (col q))
    {a b c : Flag R L} (ma : a∈outsideRow E f p) (mb : b∈outsideCol E g q) (mc : c∈noise E k) :
    (∀ z∈outsideRow E f p, z.2=a.2 ∧ E z.1 q ∧ z.1≠p ∧ z.1≠c.1) ∧
    (∀ z∈outsideCol E g q, z.1=b.1 ∧ E p z.2 ∧ z.2≠q ∧ z.2≠c.2) ∧
    (∀ z∈noise E k, z=c) ∧ E b.1 a.2 ∧ E c.1 a.2 ∧ E b.1 c.2 := by
  have fg : SafeTwo E f g := fun x h j => med x (Or.inl ⟨h,j⟩)
  have fk : SafeTwo E f k := fun x h j => med x (Or.inr (Or.inl ⟨h,j⟩))
  have gk : SafeTwo E g k := fun x h j => med x (Or.inr (Or.inr ⟨h,j⟩))
  exact corners E sf pq
    (fun z (m : z∈outsideRow E f p) => ⟨m.2,withCol mf mg fg m.1.1 gq m.1.2,m.1.2⟩)
    (fun z (m : z∈outsideCol E g q) => ⟨m.2,withRow mf mg fg fp m.1.1 m.1.2,m.1.2⟩)
    (fun z (m : z∈noise E k) => ⟨withCol mk mg (fun x a' b' => gk x b' a') m.1 gq m.2,
        withRow mf mk fk fp m.1 m.2,m.2⟩)
    (fun a' ha b' hb => atoms mf mg fg ha.1.1 hb.1.1 ha.1.2 hb.1.2)
    (fun a' ha c' hc => atoms mf mk fk ha.1.1 hc.1 ha.1.2 hc.2)
    (fun b' hb c' hc => atoms mg mk gk hb.1.1 hc.1 hb.1.2 hc.2) ma mb mc

end PEqualNP.Outside.L_meta_9737.ThreeCorners
