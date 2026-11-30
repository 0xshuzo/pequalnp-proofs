import PEqualNP.Outside.L_meta_25875

namespace DotPortRows
open Finset PEqualNP.Outside.L_meta_25875.Fibers
open scoped Matrix

lemma enumeration (k : Nat) : Function.Bijective (fun j : Fin (2^k) => ψ k j.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => Fin.ext (ψ_inj k _ _ x.isLt y.isLt h), ?_⟩
  simp [ZMod.card]

lemma values (k : Nat) (v : Fin k → ZMod 2) (nz : v ≠ 0) (c : ZMod 2) :
    ((univ : Finset (Fin (2 ^ k))).filter (fun j => v ⬝ᵥ ψ k j.val = c)).card = 2^(k-1) := by
  classical
  have ij := enumeration k
  have ind : LinearIndependent (ZMod 2) (fun _ : Fin 1 => v) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    rcases z2_cases (g 0) with z | o
    · exact z
    · have bad : v=0 := by simpa [Fin.sum_univ_one,o] using hg
      exact False.elim (nz bad)
  rw [← fiber k 1 (fun _ : Fin 1 => v) ind (fun _ => c)]
  apply Finset.card_bij (fun j _ => ψ k j.val)
  · intro j hj
    simp only [mem_filter,mem_univ,true_and] at hj ⊢
    exact fun _ => hj
  · intro x _ y _ h
    exact ij.1 h
  · intro w hw
    obtain ⟨j,hj⟩ := ij.2 w
    refine ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,hj⟩
    change ψ k j.val = w at hj
    rw [hj]
    exact (mem_filter.mp hw).2 (0 : Fin 1)

theorem balancedRows (k : Nat) (hk : 1 ≤ k) (x : Fin (2^k)) (ne : x.val ≠ 0) (b : Bool) :
    ((univ : Finset (Fin (2^k))).filter (fun j => dot k x j = b)).card = 2^k/2 := by
  classical
  have nz : ψ k x.val ≠ 0 := fun h => ne ((ψ_zero_iff _ _ x.isLt).mp h)
  have ch (j : Fin (2^k)) : dot k x j = b ↔ ψ k x.val ⬝ᵥ ψ k j.val = β b := by
    rw [← dot_eq]
    cases dot k x j <;> cases b <;> decide
  have price := values k (ψ k x.val) nz (β b)
  simp only [← ch] at price
  rw [price]
  obtain ⟨l,eq⟩ : ∃ l,k=l+1 := ⟨k-1,by omega⟩
  subst k
  simp [pow_succ]

theorem distance (k : Nat) (hk : 1 ≤ k) (a b : Fin (2^k)) (ne : a ≠ b) :
    (univ.filter (fun j => dot k a j ≠ dot k b j)).card = 2^k/2 := by
  classical
  have nz := ψ_add_ne k _ _ a.isLt b.isLt (fun eq => ne (Fin.ext eq))
  have eq (j : Fin (2^k)) : dot k a j ≠ dot k b j ↔
      (ψ k a.val + ψ k b.val) ⬝ᵥ ψ k j.val = 1 := by
    rw [bool_ne,dot_eq,dot_eq,add_dotProduct]
  simp only [eq]
  rw [values k _ nz 1]
  obtain ⟨l,e⟩ : ∃ l,k=l+1 := ⟨k-1,by omega⟩
  subst k
  simp [pow_succ]

theorem maskPrice (k : Nat) (hk : 1 ≤ k) (a b : Fin (2^k)) (ne : a ≠ b)
    (A B : Finset (Fin (2^k))) (blank : Fin (2^k) → Bool)
    (ha : ∀ j ∉ A, dot k a j = blank j) (hb : ∀ j ∉ B, dot k b j = blank j) :
    2^k/2 ≤ A.card + B.card := by
  classical
  have sub : univ.filter (fun j => dot k a j ≠ dot k b j) ⊆ A ∪ B := by
    intro j hj
    by_contra hn
    have na : j ∉ A := fun h => hn (mem_union_left _ h)
    have nb : j ∉ B := fun h => hn (mem_union_right _ h)
    exact (mem_filter.mp hj).2 ((ha j na).trans (hb j nb).symm)
  rw [← distance k hk a b ne]
  exact (card_le_card sub).trans (card_union_le A B)

theorem paid (N L size w : Nat) (wide : 64 ≤ N) (even : 2 ∣ N)
    (used : 2*N ≤ L+2) (reads : L+w ≤ size+3) (mask : N/2 ≤ w) :
    9*N < 4*size := by omega
end DotPortRows

namespace TraceMask
open PEqualNP.CircuitLowerBounds

def read (w : List Bool) (g : Gate) :=
  g.op.eval (g.inputs.map fun i => w.getD i false)
def step (w : List Bool) (g : Gate) := w ++ [read w g]

/-- Examine only the specified raw operand, at the baseline values of all other wires. -/
def altered (w : List Bool) (g : Gate) (p : Nat) :=
  g.op.eval (g.inputs.map fun i => if i=p then true else w.getD i false)

def alert (p : Nat) (w : List Bool) : List Gate → Bool
  | [] => false
  | g :: gs => (altered w g p != read w g) || alert p (step w g) gs

structure Same (p : Nat) (v w : List Bool) : Prop where
  len : v.length = w.length
  after : p < v.length
  on : v.getD p false = true
  other : ∀ i, i≠p → v.getD i false = w.getD i false

lemma sampled {p v w} (h : Same p v w) (g : Gate) : read v g = altered w g p := by
  apply congrArg g.op.eval
  apply List.map_congr_left
  intro i _
  by_cases e : i=p
  · subst i; simpa using h.on
  · simpa [e] using h.other i e

lemma append {p v w} (h : Same p v w) (t : Bool) : Same p (v++[t]) (w++[t]) := by
  have L := h.len
  have lt := h.after
  constructor
  · simp [L]
  · simp; omega
  · simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_left lt] using h.on
  · intro i hi
    by_cases before : i<v.length
    · have b' : i<w.length := by omega
      simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_left before,
        List.getElem?_append_left b'] using h.other i hi
    · have hv : v.length ≤ i := by omega
      have hw : w.length ≤ i := by omega
      simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right hv,
        List.getElem?_append_right hw,L]

theorem noAlert (p : Nat) (L : List Gate) (v w : List Bool)
    (h : Same p v w) (quiet : alert p w L = false) :
    Same p (L.foldl step v) (L.foldl step w) := by
  induction L generalizing v w with
  | nil => exact h
  | cons g gs ih =>
    have split : altered w g p = read w g ∧ alert p (step w g) gs = false := by
      simpa [alert] using quiet
    apply ih _ _ _ split.2
    have q := (sampled h g).trans split.1
    simpa only [step,q] using append h (read w g)

theorem needed (C : Circuit) (p : Nat) (v w : List Bool) (h : Same p v w)
    (out : C.output≠p) (diff : C.eval v ≠ C.eval w) : alert p w C.gates = true := by
  cases e : alert p w C.gates with
  | false =>
    have H := (noAlert _ _ _ _ h e).other C.output out
    exact False.elim (diff H)
  | true => rfl
end TraceMask

namespace ActualMask
open Finset PEqualNP.CircuitLowerBounds PEqualNP.Represents
open PEqualNP.Outside.L_meta_25875.CircuitAnalysis
open PEqualNP.Outside.L_meta_25875.Fibers

def blank {n : Nat} (j : Fin n) := List.replicate n false ++ List.ofFn (fun q : Fin n => decide (q=j))

def exposed (C : Circuit) {n : Nat} (a j : Fin n) :=
  (C.output == a.val) || TraceMask.alert a.val (blank j) C.gates

theorem sameName {n : Nat} (a j : Fin n) :
    TraceMask.Same a.val (oneEach a j) (blank j) := by
  constructor
  · simp [oneEach,blank]
  · simpa [oneEach] using (show a.val<n+n by have := a.isLt; omega)
  · rw [BinarySupport.oneEach_getD]; simp
  · intro i hi
    exact Causal.oneHot_left_blank _ _ _ hi

theorem physicalMass (k : Nat) (hk : 1 ≤ k) (C : Circuit)
    (realizes : Represents (dot k) C) (j : Fin (2^k)) (nonzero : j.val ≠ 0) :
    2^k/2 ≤ (univ.filter (fun a => exposed C a j)).card := by
  classical
  let h := C.eval (blank j)
  have sub : univ.filter (fun a => dot k j a = !h) ⊆ univ.filter (fun a => exposed C a j) := by
    intro a ha
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_cases out : C.output = a.val
    · simp [exposed,out]
    · have cell := realizes a j
      have val := (mem_filter.mp ha).2
      have sym : dot k a j = dot k j a := by simp [dot,inter_comm]
      have diff : C.eval (oneEach a j) ≠ C.eval (blank j) := by
        rw [cell,sym,val]
        change (!h) ≠ h
        cases h <;> decide
      have hit := TraceMask.needed C a.val _ _ (sameName a j) out diff
      simp [exposed,hit]
  rw [← DotPortRows.balancedRows k hk j nonzero (!h)]
  exact card_le_card sub
end ActualMask
