import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_613_aux


def initD (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) (u v : Fin n) : ℕ :=
  if u = v then 0 else if G.Adj u v then
    (if ((f u).val + 1) % 3 = (f v).val then 0 else 1) else n + 1

def fwStep {n : ℕ} (D : Fin n → Fin n → ℕ) (j : Fin n) : Fin n → Fin n → ℕ :=
  fun u v => min (D u v) (D u j + D j v)

def distD (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) : Fin n → Fin n → ℕ :=
  (List.finRange n).foldl fwStep (initD n G f)

def colF {n : ℕ} (f : Fin n → Fin 3) (v : Fin n) (a : ℤ) : Fin 3 :=
  Fin.ofNat 3 (((((f v).val : ℤ) + 2 * a) % 3).toNat)

lemma colF_zero {n : ℕ} (f : Fin n → Fin 3) (v : Fin n) : colF f v 0 = f v := by
  ext
  simp only [colF, Fin.val_ofNat]
  have hv := (f v).isLt
  omega

end PEqualNP.Outside.L_pcx_613_aux

namespace PEqualNP.Outside.L_pcx_613_aux
namespace Envelope

theorem make {V : Type*} (B : ℕ) (R : (V → ℤ) → Prop)
    (zero : R (fun _ => 0))
    (bound : ∀ z, R z → ∀ i j, z j - z i ≤ (B : ℤ)) :
    ∃ d : V → V → Fin (B+1),
      (∀ z, R z → ∀ i j, z j - z i ≤ ((d i j).val : ℤ)) ∧
      (∀ i j, ∃ z, R z ∧ z j - z i = ((d i j).val : ℤ)) ∧
      ∀ {k : ℕ} (p : Fin (k+1) → V) (h : Fin (k+1) → ℤ),
        (∀ i j,h j - h i ≤ ((d (p i) (p j)).val : ℤ)) →
        ∃ x : V → ℤ, (∀ i,x (p i)=h i) ∧ ∀ a b,x b - x a ≤ ((d a b).val : ℤ) := by
  classical
  let S (i j : V) : Finset ℕ := (Finset.range (B+1)).filter (fun t : ℕ => ∃ z,R z ∧ z j-z i=(t : ℤ))
  have nz (i j : V) : (S i j).Nonempty := by
    refine ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ B),?_⟩⟩
    exact ⟨_,zero,by simp⟩
  let M (i j : V) : ℕ := (S i j).max' (nz i j)
  have mem (i j : V) : M i j ∈ S i j := Finset.max'_mem _ _
  have small (i j : V) : M i j < B+1 := Finset.mem_range.mp (Finset.mem_filter.mp (mem i j)).1
  let d (i j : V) : Fin (B+1) := ⟨M i j,small i j⟩
  have att (i j : V) : ∃ z,R z ∧ z j-z i=((d i j).val : ℤ) := (Finset.mem_filter.mp (mem i j)).2
  have major (z : V → ℤ) (hz : R z) (i j : V) : z j-z i ≤ ((d i j).val : ℤ) := by
    by_cases hn : z j-z i < 0
    · have h0 : 0 ≤ ((d i j).val : ℤ) := by positivity
      omega
    · let q := (z j-z i).toNat
      have eq : (q : ℤ) = z j-z i := Int.toNat_of_nonneg (by omega)
      have hB := bound z hz i j
      have inS : q ∈ S i j := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),⟨z,hz,eq.symm⟩⟩
      have le : q ≤ M i j := Finset.le_max' _ _ inS
      change z j-z i ≤ (M i j : ℤ)
      omega
  have self (a : V) : ((d a a).val : ℤ)=0 := by
    obtain ⟨z,_,he⟩ := att a a
    omega
  have tri (a b c : V) : ((d a c).val : ℤ) ≤ (d a b).val+(d b c).val := by
    obtain ⟨z,hz,e⟩ := att a c
    have := major z hz a b
    have := major z hz b c
    omega
  refine ⟨d,major,att,?_⟩
  intro k p h fit
  let x (b : V) := Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset (Fin (k+1))).Nonempty)
    (fun i => h i + (d (p i) b).val)
  have upper (b : V) (i : Fin (k+1)) : x b ≤ h i+(d (p i) b).val := Finset.inf'_le _ (Finset.mem_univ _)
  have lower (b : V) (v : ℤ) (e : ∀ i,v ≤ h i+(d (p i) b).val) : v ≤ x b := Finset.le_inf' _ _ (fun i _ => e i)
  refine ⟨x,?_,?_⟩
  · intro i
    apply le_antisymm
    · have := upper (p i) i
      have := self (p i)
      omega
    · apply lower
      intro j
      have := fit j i
      omega
  · intro a b
    have le : x b - (d a b).val ≤ x a := by
      apply lower
      intro i
      have := tri (p i) a b
      have := upper b i
      omega
    omega

end Envelope
end PEqualNP.Outside.L_pcx_613_aux
namespace PEqualNP.Outside.L_pcx_613_aux

def Good {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) (base : Fin n → Fin 3 → Bool) (x : Option (Fin n) → ℤ) : Prop :=
  x none=0 ∧ (∀ i,|x i| ≤ ((2*k : ℕ) : ℤ)) ∧
  (∀ a b,G.Adj a b → x (some b)-x (some a) ≤ (initD n G f a b : ℤ)) ∧
  (∀ v,(∃ z,z ≠ v ∧ distD n G f v z=0 ∧ distD n G f z v=0) → x (some v)=0) ∧
  ∀ v j,min 0 (x (some v)) ≤ j → j ≤ max 0 (x (some v)) → base v (colF f v j)=true

theorem goodZero {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) (base : Fin n → Fin 3 → Bool) (hb : ∀ v,base v (f v)=true) :
    Good k G f base (fun _=>0) := by
  refine ⟨rfl,by simp,by simp,by simp,?_⟩
  intro v j lo hi
  simp only [min_self,max_self] at lo hi
  have e : j=0 := by omega
  rw [e,colF_zero]
  exact hb v

theorem goodBound {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} {base : Fin n → Fin 3 → Bool} {x} (hx : Good k G f base x)
    (i j : Option (Fin n)) : x j - x i ≤ ((4*k : ℕ) : ℤ) := by
  have hi := abs_le.mp (hx.2.1 i)
  have hj := abs_le.mp (hx.2.1 j)
  omega

theorem goodOfWitness {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} {base : Fin n → Fin 3 → Bool}
    (x : Option (Fin n) → ℤ) (x0 : x none=0)
    (fit : ∀ i j,∃ z,Good k G f base z ∧ x j-x i ≤ z j-z i) : Good k G f base x := by
  have bracket (i : Option (Fin n)) :
      (∃ z,Good k G f base z ∧ z i ≤ x i) ∧ (∃ z,Good k G f base z ∧ x i ≤ z i) := by
    obtain ⟨a,ha,lo⟩ := fit i none
    obtain ⟨b,hb,hi⟩ := fit none i
    rw [x0,ha.1] at lo
    rw [x0,hb.1] at hi
    exact ⟨⟨a,ha,by omega⟩,⟨b,hb,by omega⟩⟩
  refine ⟨x0,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨⟨a,ha,lo⟩,⟨b,hb,hi⟩⟩ := bracket i
    have := abs_le.mp (ha.2.1 i)
    have := abs_le.mp (hb.2.1 i)
    rw [abs_le]
    omega
  · intro a b ab
    obtain ⟨z,hz,h⟩ := fit (some a) (some b)
    exact h.trans (hz.2.2.1 a b ab)
  · intro v fr
    obtain ⟨⟨a,ha,lo⟩,⟨b,hb,hi⟩⟩ := bracket (some v)
    have := ha.2.2.2.1 v fr
    have := hb.2.2.2.1 v fr
    omega
  · intro v j lo hi
    obtain ⟨⟨a,ha,le⟩,⟨b,hb,ge⟩⟩ := bracket (some v)
    by_cases nonneg : 0 ≤ j
    · apply hb.2.2.2.2 v j
      · exact (min_le_left _ _).trans nonneg
      · omega
    · apply ha.2.2.2.2 v j
      · omega
      · omega

def ports {n k : ℕ} (p : Fin k → Fin n) : Fin (k+1) → Option (Fin n) :=
  Fin.cases none (fun i=>some (p i))

theorem terminalTable {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Fin k → Fin n) (f : Fin n → Fin 3) (base : Fin n → Fin 3 → Bool)
    (hb : ∀ v,base v (f v)=true) :
    ∃ d : Fin (k+1) → Fin (k+1) → Fin (4*k+1),
      ∀ h : Fin (k+1) → ℤ,h 0=0 →
      ((∀ i j,h j-h i ≤ ((d i j).val : ℤ)) ↔
       ∃ x,Good k G f base x ∧ ∀ i,x (ports p i)=h i) := by
  obtain ⟨D,major,att,extend⟩ := Envelope.make (4*k) (Good k G f base) (goodZero k G f base hb)
    (fun z hz i j=>goodBound hz i j)
  refine ⟨fun i j=>D (ports p i) (ports p j),?_⟩
  intro h h0
  constructor
  · intro bounds
    obtain ⟨x,values,fit⟩ := extend (ports p) h bounds
    have x0 : x none=0 := (values 0).trans h0
    refine ⟨x,goodOfWitness x x0 ?_,values⟩
    intro i j
    obtain ⟨z,hz,eq⟩ := att i j
    exact ⟨z,hz,by rw [eq]; exact fit i j⟩
  · rintro ⟨x,hx,val⟩ i j
    rw [←val i,←val j]
    exact major x hx _ _

end PEqualNP.Outside.L_pcx_613_aux
