import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25819_aux

def F : List (List ℕ) :=
  [[0,6],[2,7,9],[6,9,11],[0,5,8],[2,6,11],[0,3,5],[4,7,11]]

def len (c : ℕ) := (F.getD c []).length
def lit (c p : ℕ) := (F.getD c []).getD p 0
def V (a : ℕ→Bool) (c p : ℕ) := a (lit c p/2) != (lit c p % 2 == 1)
def nae (a : ℕ→Bool) (c : ℕ) : Prop :=
  ∃ p < len c, ∃ q < len c, V a c p≠V a c q

def read (n i : ℕ) : Bool := n.testBit i

def sat (f : ℕ→ℕ→Bool) (c : ℕ) : Bool :=
  (List.range (len c)).any (fun p=>(List.range (len c)).any (fun q=>f c p != f c q))

def normals (a : ℕ) : Bool := (List.range 7).all (sat (V (read a)))

lemma sat_eq {f : ℕ→ℕ→Bool} {c : ℕ} :
    sat f c=true ↔ ∃ p < len c, ∃ q < len c, f c p≠f c q := by
  simp [sat,List.any_eq_true,bne_iff_ne]

lemma bits (a : ℕ→Bool) :
    ∃ k : Fin 64, ∀ i < 6, read k.val i=a i := by
  let b (i : ℕ) := if a i then 1 else 0
  let k := b 0+2*b 1+4*b 2+8*b 3+16*b 4+32*b 5
  have hk : k < 64 := by unfold k b; split_ifs <;> decide
  refine ⟨⟨k,hk⟩,?_⟩
  intro i hi
  change read k i=a i
  unfold k b
  interval_cases i <;> cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    cases h3 : a 3 <;> cases h4 : a 4 <;> cases h5 : a 5 <;> simp [read,h0,h1,h2,h3,h4,h5] <;> decide

lemma shape : ∀ c : Fin 7, ((len c.val = 2 ∨ len c.val = 3) ∧
    (∀ p : Fin 3, p.val < len c.val → (lit c.val p.val / 2 < 6 ∧
      ∀ q : Fin 3, q.val < p.val → lit c.val q.val / 2 ≠ lit c.val p.val / 2))) := by
  decide +kernel

lemma occurs : ∀ v : Fin 6, ∃ c : Fin 7, ∃ p : Fin 3,
    p.val < len c.val ∧ lit c.val p.val / 2=v.val := by decide +kernel

lemma no_models : ∀ k : Fin 64, normals k.val=false := by decide +kernel

def owns (c x : ℕ) : Bool := (List.range (len c)).any (fun p=>lit c p/2 == x)
def properMark (x g : ℕ) : Bool :=
  ((List.range 7).any (fun c=>g.testBit c && owns c x)) &&
  ((List.range 7).any (fun c=>!g.testBit c && owns c x))
def flipped (x g k : ℕ) (c p : ℕ) : Bool :=
  V (read k) c p != (g.testBit c && (lit c p/2 == x))

def hasModel (x g : ℕ) : Bool :=
  (List.range 32).any (fun k=>(List.range 7).all (sat (flipped x g k)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma delete_models : ∀ c : Fin 7,
    ((List.range 32).any (fun k=>(List.range 7).all (fun d=>d==c.val || sat (V (read k)) d)))=true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 14000000 in
lemma cuts_models : ∀ (x : Fin 6) (g : Fin 128), properMark x.val g.val=true → hasModel x.val g.val=true := by
  intro x
  fin_cases x <;> decide +kernel

lemma marks_bits (a : ℕ→Bool) :
    ∃ k : Fin 128, ∀ i < 7, k.val.testBit i=a i := by
  obtain ⟨k,hk⟩ := bits a
  let z : ℕ := if a 6 then k.val+64 else k.val
  have hz : z < 128 := by unfold z; have := k.isLt; split <;> omega
  refine ⟨⟨z,hz⟩,?_⟩
  intro i hi
  change z.testBit i=a i
  have hl : k.val < 2^6 := k.isLt
  by_cases h : i=6
  · subst i
    have hzero := Nat.testBit_eq_false_of_lt hl
    by_cases e : a 6=true
    · have hbase : (k.val+64).testBit 6=true := by
        have hm : k.val+64=64+k.val := by omega
        rw [hm]
        change (2^6+k.val).testBit 6=true
        rw [Nat.testBit_two_pow_add_eq,hzero]
        rfl
      simp [z,e,hbase]
    · have ef : a 6=false := by cases t : a 6 <;> simp_all
      simp [z,ef,hzero]
  · have hi' : i < 6 := by omega
    have h' := hk i hi'
    by_cases e : a 6=true
    · have eq : (k.val+64).testBit i=k.val.testBit i := by
        rw [show k.val+64=64+k.val by omega]
        exact Nat.testBit_two_pow_add_gt hi' k.val
      simpa [z,e,eq,read] using h'
    · have ef : a 6=false := by cases t : a 6 <;> simp_all
      simpa [z,ef,read] using h'

end PEqualNP.Outside.L_lib_25819_aux

open PEqualNP.Outside.L_lib_25819_aux in
theorem PEqualNP.Outside.L_lib_25819 :
    ¬ (∀ (Cl : List (List ℕ)) (n : ℕ),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
    ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
  n ≤ 6 →
  (∀ c : ℕ, c < m → ((len c = 2 ∨ len c = 3) ∧
     (∀ p : ℕ, p < len c → (lit c p / 2 < n ∧ (∀ q : ℕ, q < p → lit c q / 2 ≠ lit c p / 2))))) →
  (∀ v : ℕ, v < n → ∃ c : ℕ, c < m ∧ ∃ p : ℕ, p < len c ∧ lit c p / 2 = v) →
  (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < m → nae A c) →
  (∀ c : ℕ, c < m → ∃ A : ℕ → Bool, ∀ d : ℕ, d < m → d ≠ c → nae A d) →
  m = n + 1 →
  ∃ (x : ℕ) (g : ℕ → Bool), x < n ∧
    (∃ c : ℕ, c < m ∧ g c = true ∧ ∃ p : ℕ, p < len c ∧ lit c p / 2 = x) ∧
    (∃ c : ℕ, c < m ∧ g c = false ∧ ∃ p : ℕ, p < len c ∧ lit c p / 2 = x) ∧
    (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < m → ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
       ((A (lit c p / 2) != (lit c p % 2 == 1)) != (g c && (lit c p / 2 == x))) ≠
       ((A (lit c q / 2) != (lit c q % 2 == 1)) != (g c && (lit c q / 2 == x))))) := by
  intro H
  have hshape (c : ℕ) (hc : c < 7) :
      (len c=2 ∨ len c=3) ∧ ∀ p, p < len c → lit c p/2 < 6 ∧ ∀ q, q < p → lit c q/2≠lit c p/2 := by
    have h := shape ⟨c,hc⟩
    refine ⟨h.1,?_⟩
    intro p hp
    have hlen : len c=2 ∨ len c=3 := h.1
    have hp' : p < 3 := by rcases hlen with h|h <;> omega
    have q₀ := h.2 ⟨p,hp'⟩ hp
    exact ⟨q₀.1,fun q hq=>q₀.2 ⟨q,by omega⟩ hq⟩
  have hm : F.length=6+1 := rfl
  have allvars : ∀ v : ℕ, v < 6 → ∃ c < F.length, ∃ p < len c, lit c p/2=v := by
    intro v hv
    obtain ⟨c,p,hp,h⟩ := occurs ⟨v,hv⟩
    exact ⟨c.val,c.isLt,p.val,hp,h⟩
  have eqvalue (a : ℕ→Bool) (k : ℕ) (h : ∀ i < 6, read k i=a i) {c p : ℕ} (hc : c < 7) (hp : p < len c) :
      V (read k) c p=V a c p := by
    unfold V
    rw [h _ ((hshape c hc).2 p hp).1]
  have unsat : ¬ ∃ a, ∀ c < F.length, nae a c := by
    rintro ⟨a,ha⟩
    obtain ⟨k,hk⟩ := bits a
    have h : normals k.val=true := by
      unfold normals
      rw [List.all_eq_true]
      intro c hc
      have hc' := List.mem_range.mp hc
      obtain ⟨p,hp,q,hq,hn⟩ := ha c hc'
      exact sat_eq.mpr ⟨p,hp,q,hq,by simpa only [eqvalue a k.val hk hc' hp,eqvalue a k.val hk hc' hq] using hn⟩
    rw [no_models k] at h
    contradiction
  have minimal : ∀ c < F.length, ∃ a, ∀ d < F.length, d≠c → nae a d := by
    intro c hc
    have h := delete_models ⟨c,hc⟩
    rw [List.any_eq_true] at h
    obtain ⟨k,_,hk⟩ := h
    refine ⟨read k,?_⟩
    intro d hd hn
    have he := List.all_eq_true.mp hk d (List.mem_range.mpr hd)
    exact sat_eq.mp (by simpa [hn] using he)
  obtain ⟨x,g,hx,ha,hb,hU⟩ := H F 6 (by decide) hshape allvars unsat minimal hm
  obtain ⟨k,hk⟩ := marks_bits g
  have hmark : properMark x k.val=true := by
    unfold properMark
    simp only [Bool.and_eq_true,List.any_eq_true,List.mem_range,owns,beq_iff_eq]
    obtain ⟨a,hA,hga,p,hp,hep⟩ := ha
    obtain ⟨b,hB,hgb,q,hq,heq⟩ := hb
    exact ⟨⟨a,hA,(hk a hA).trans hga,p,hp,hep⟩,⟨b,hB,by rw [hk b hB,hgb]; rfl,q,hq,heq⟩⟩
  have hc := cuts_models ⟨x,hx⟩ k hmark
  unfold hasModel at hc
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp hc
  apply hU
  refine ⟨read a,?_⟩
  intro c hc
  have hs := List.all_eq_true.mp ha c (List.mem_range.mpr hc)
  obtain ⟨p,hp,q,hq,he⟩ := sat_eq.mp hs
  refine ⟨p,hp,q,hq,?_⟩
  unfold flipped V at he
  rwa [hk c hc] at he
