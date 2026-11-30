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
