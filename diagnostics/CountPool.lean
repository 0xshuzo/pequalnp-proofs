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


def span {n : ℕ} (p : ℕ) (hp : p≤n) : Finset (Fin n) :=
  Finset.univ.map (Fin.castLEEmb hp)

theorem span_card {n p : ℕ} (hp : p≤n) : (span p hp).card=p := by simp [span]

theorem mem_span {n p : ℕ} (hp : p≤n) (i : Fin n) : i∈span p hp ↔ i.val<p := by
  constructor
  · intro hi
    obtain ⟨j,_,rfl⟩:=Finset.mem_map.mp hi
    exact j.isLt
  · intro h
    exact Finset.mem_map.mpr ⟨⟨i.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩

def poolEdge {v q a b : ℕ} (cap : q+a+b≤v) (z : Fin a × Fin b) : Fin (row v) :=
  let x : Fin v := ⟨q+z.1.val,by have:=z.1.isLt; omega⟩
  let y : Fin v := ⟨q+a+z.2.val,by have:=z.2.isLt; omega⟩
  edge x y (by change q+z.1.val<q+a+z.2.val; have:=z.1.isLt; omega)

theorem poolInj {v q a b : ℕ} (cap : q+a+b≤v) : Function.Injective (poolEdge cap) := by
  intro s t eq
  obtain ⟨ex,ey⟩:=edge_inj eq
  have x : q+s.1.val=q+t.1.val := congrArg Fin.val ex
  have y : q+a+s.2.val=q+a+t.2.val := congrArg Fin.val ey
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def orderPool {v q a b : ℕ} (cap : q+a+b≤v) : Fin (a*b) ↪ Fin (row v) :=
  finProdFinEquiv.symm.toEmbedding.trans ⟨poolEdge cap,poolInj cap⟩

theorem extent {q n R : ℕ} (hq : 5≤q) (hn : q*q≤n) (hR : 8*R*row q≤n*(n-1)) :
    ∃a b, q+a+b≤n ∧ R*row q≤a*b := by
  let b:=n/2
  have hq': 2*q+1≤b := by
    change 2*q+1≤n/2
    have hqq : 4*q+2≤q*q := by
      obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le hq
      nlinarith [Nat.zero_le (u^2)]
    omega
  let a:=b-q
  have eq : q+a=b := by dsimp [a]; omega
  have bn : 2*b≤n ∧ n≤2*b+1 := by dsimp [b]; omega
  have lim : n*(n-1)≤(2*b+1)*(2*b) := Nat.mul_le_mul bn.2 (by omega)
  refine ⟨a,b,by omega,?_⟩
  have h0 : b+1≤2*a := by omega
  have mul:=Nat.mul_le_mul_right (4*b) h0
  nlinarith


abbrev Bits (n : ℕ) := Fin n → Bool

def lit {n : ℕ} (a : Finset (Fin n)) : Bits n := fun i=>decide (i∈a)
def weight {n : ℕ} (x : Bits n) := (Finset.univ.filter (fun i=>x i=true)).card

theorem weight_lit {n : ℕ} (a : Finset (Fin n)) : weight (lit a)=a.card := by
  simp [weight,lit]

def tailSet {n M : ℕ} (pool : Fin M ↪ Fin n) (j : ℕ) : Finset (Fin n) :=
  (span (min j M) (Nat.min_le_right _ _)).map pool

theorem tail_card {n M : ℕ} (pool : Fin M ↪ Fin n) (j : ℕ) (h : j≤M) :
    (tailSet pool j).card=j := by simp [tailSet,span_card,Nat.min_eq_left h]

theorem tail_grows {n M : ℕ} (pool : Fin M ↪ Fin n) {i j : ℕ} (ij : i≤j) :
    tailSet pool i ⊆ tailSet pool j := by
  intro e he
  obtain ⟨u,hu,eq⟩:=Finset.mem_map.mp he
  exact Finset.mem_map.mpr ⟨u,mem_span.mpr
    (lt_of_lt_of_le (mem_span.mp hu) (Nat.min_le_min_right _ ij)),eq⟩

theorem tail_pair {n M : ℕ} (pool : Fin M ↪ Fin n) (K : Finset (Fin n))
    (out : ∀i,pool i∉K) (j : ℕ) (cap : (j+1)*K.card≤M) :
    weight (lit (K∪tailSet pool (j*K.card))) =
      weight (lit (tailSet pool ((j+1)*K.card))) := by
  have dis : Disjoint K (tailSet pool (j*K.card)) := by
    apply Finset.disjoint_left.mpr
    intro e he h2
    obtain ⟨u,_,rfl⟩:=Finset.mem_map.mp h2
    exact out u he
  have before : j*K.card≤M := (Nat.mul_le_mul_right _ (Nat.le_succ j)).trans cap
  rw [weight_lit,weight_lit,Finset.card_union_of_disjoint dis,tail_card _ _ before,tail_card _ _ cap]
  rw [Nat.add_mul,one_mul,Nat.add_comm]

theorem outside_of_pool {v q a b : ℕ} {cap : q+a+b≤v} (j : Fin (a*b))
    {i t : Fin v} (it : i<t) (eq : orderPool cap j = edge i t it) :
    q≤i.val ∧ i.val<q+a ∧ q+a≤t.val := by
  let z : Fin a × Fin b := finProdFinEquiv.symm j
  have e : poolEdge cap z=edge i t it := eq
  obtain ⟨hx,hy⟩:=edge_inj e
  have x : q+z.1.val=i.val := congrArg Fin.val hx
  have y : q+a+z.2.val=t.val := congrArg Fin.val hy
  have bound:=z.1.isLt
  omega

end PEqualNP.Outside.L_clb_465_aux.Block
