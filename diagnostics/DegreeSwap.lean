import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_465_aux.Block

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def row (n : ℕ) : ℕ := n * (n - 1) / 2

theorem row_mono : Monotone row := by
  intro a b h
  exact Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

theorem row_succ (n : ℕ) : row (n + 1) = row n + n := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold row
    rw [show n.succ + 1 - 1 = n.succ by omega, Nat.succ_sub_one]
    change ((n + 1 + 1) * (n + 1)) / 2 = ((n + 1) * n) / 2 + (n + 1)
    rw [show (n + 1 + 1) * (n + 1) = (n + 1) * n + 2 * (n + 1) by ring]
    omega

def edge {n : ℕ} (a b : Fin n) (hab : a < b) : Fin (row n) :=
  ⟨row b.val + a.val, by
    have h₁ : b.val + 1 ≤ n := b.isLt
    have h₂ := row_mono h₁
    rw [row_succ] at h₂
    exact lt_of_lt_of_le (Nat.add_lt_add_left hab _) h₂⟩

theorem edge_inj {n : ℕ} {a b c d : Fin n} {hab : a < b} {hcd : c < d}
    (h : edge a b hab = edge c d hcd) : a = c ∧ b = d := by
  have e : row b.val + a.val = row d.val + c.val := congrArg Fin.val h
  have sep : ∀ {i j k : Fin n}, i < j → j < k → row j.val + i.val < row k.val := by
    intro i j k hij hjk
    have h₁ : j.val + 1 ≤ k.val := hjk
    have h₂ := row_mono h₁
    rw [row_succ] at h₂
    exact lt_of_lt_of_le (Nat.add_lt_add_left hij _) h₂
  have hbd : b = d := by
    rcases lt_trichotomy b d with hb | hb | hb
    · have := sep hab hb
      omega
    · exact hb
    · have := sep hcd hb
      omega
  subst d
  exact ⟨Fin.ext (by omega), rfl⟩

abbrev Colorable {n : ℕ} (c : ℕ) (x : Fin (row n)→Bool) :=
  ∃ f : Fin n→Fin c,∀ (a b : Fin n) (hab : a<b),x (edge a b hab)=true → f a≠f b


def MixedDegrees (α β : Type) := Sum α (Sum α β)

def swapSides {α β : Type} : MixedDegrees α β → MixedDegrees α β
  | .inl x => .inr (.inl x)
  | .inr (.inl x) => .inl x
  | .inr (.inr x) => .inr (.inr x)

def degreeIso (α β : Type) : MixedDegrees α β ≃ MixedDegrees α β := by
  have inv : Function.Involutive (@swapSides α β) := by
    rintro (x|x|x) <;> rfl
  exact ⟨swapSides,swapSides,inv,inv⟩

theorem histogramStep {α β : Type} (d r : ℕ) (old : β→ℕ)
    (bip clique : MixedDegrees α β→ℕ)
    (bl : ∀x,bip (.inl x)=d+r) (br : ∀x,bip (.inr (.inl x))=d+2*r)
    (bc : ∀x,bip (.inr (.inr x))=old x)
    (cl : ∀x,clique (.inl x)=d+2*r) (cr : ∀x,clique (.inr (.inl x))=d+r)
    (cc : ∀x,clique (.inr (.inr x))=old x) :
    ∀x,clique x=bip (degreeIso α β x) := by
  rintro (x|x|x)
  · exact (cl x).trans (br x).symm
  · exact (cr x).trans (bl x).symm
  · exact (cc x).trans (bc x).symm

theorem schedule_length (q t n m L : ℕ) (hq : 5≤q) (ht : 2≤t) (hm : 2≤m)
    (hn : n=q*(2*t+1)) (lines : 2*m*L≤n*(n-1)/(q*(q-1))) : L≤2*t*t := by
  have ratio : (2*t+1)^2*q≤8*t^2*(q-1) := by
    obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le hq
    obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le ht
    rw [show 5+u-1=4+u by omega]
    ring_nf
    omega
  have lim : n*(n-1)≤(8*t*t)*(q*(q-1)) := by
    calc n*(n-1)≤n*n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
         _ = ((2*t+1)^2*q)*q := by rw [hn]; ring
         _ ≤ (8*t^2*(q-1))*q := Nat.mul_le_mul_right q ratio
         _ = _ := by ring
  have dpos : 0<q*(q-1) := Nat.mul_pos (by omega) (by omega)
  have old := ((Nat.mul_le_mul_right (q*(q-1)) lines).trans (Nat.div_mul_le_self _ _)).trans lim
  by_contra! h
  have greater : 8*t*t<2*m*L := lt_of_lt_of_le (by omega : 8*t*t<4*L)
    (Nat.mul_le_mul_right L (by omega))
  exact (Nat.not_lt_of_ge old) (Nat.mul_lt_mul_of_pos_right greater dpos)

theorem paintTwoShores {v q c : ℕ} (B : Fin q→Fin v) (strict : StrictMono B)
    (side : Fin v→Bool) (loc : ∀a,side (B a)=false) (cc : 0<c)
    (x : Fin (row v)→Bool) (y : Fin (row q)→Bool)
    (cover : ∀i j (ij : i<j),x (edge i j ij)=true →
      side i≠side j ∨ ∃a b (ab : a<b),B a=i ∧ B b=j ∧ y (edge a b ab)=true)
    (good : Colorable c y) : Colorable (c+1) x := by
  classical
  obtain ⟨col,valid⟩:=good
  let left (vtx : Fin v) : Fin c := if h : ∃a,B a=vtx then col h.choose else ⟨0,cc⟩
  have on (a : Fin q) : left (B a)=col a := by
    have ex : ∃j,B j=B a:=⟨a,rfl⟩
    simp only [left,dif_pos ex]
    exact congrArg col (strict.injective ex.choose_spec)
  let paint (vtx : Fin v) : Fin (c+1) :=
    if side vtx then ⟨c,by omega⟩ else Fin.castLE (Nat.le_succ c) (left vtx)
  refine ⟨paint,?_⟩
  intro i j ij hx
  rcases cover i j ij hx with crossing|⟨a,b,ab,ea,eb,hy⟩
  · intro eq
    have z:=congrArg Fin.val eq
    cases hi : side i <;> cases hj : side j <;>
      simp only [paint,hi,hj,Bool.false_eq_true,ite_false,ite_true,Fin.val_castLE] at z <;>
      first | exact crossing (hi.trans hj.symm) | have:= (left i).isLt; have:=(left j).isLt; omega
  · rw [←ea,←eb]
    intro eq
    have z:=congrArg Fin.val eq
    simp only [paint,loc,Bool.false_eq_true,ite_false,Fin.val_castLE,on] at z
    exact valid a b ab hy (Fin.ext z)

end PEqualNP.Outside.L_clb_465_aux.Block
