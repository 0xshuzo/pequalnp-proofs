import Mathlib
namespace MatchingRectangleFloor.ExactThree
abbrev V := Fin 3
abbrev C := Finset V × Finset V
def images : Fin 6 → V → V := ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]
def boards : Fin 15 → C := ![({0},{0,1,2}), ({1},{0,1,2}), ({0,1},{0,1}), ({0,1},{0,2}), ({0,1},{1,2}), ({2},{0,1,2}), ({0,2},{0,1}), ({0,2},{0,2}), ({0,2},{1,2}), ({1,2},{0,1}), ({1,2},{0,2}), ({1,2},{1,2}), ({0,1,2},{0}), ({0,1,2},{1}), ({0,1,2},{2})]
def rMask : Fin 15 → ℕ := ![1, 2, 12, 48, 3, 4, 10, 16, 33, 1, 2, 4, 8, 16, 32]
def cMask : Fin 15 → ℕ := ![4169, 4229, 8533, 16793, 16, 5642, 19466, 5638, 10758, 17824, 9056, 18592, 4768, 10336, 5216]
def answer : Fin 15 → V := ![0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2]
def tab : Fin 6 → Fin 15 → Fin 15 := ![![0, 8, 8, 0, 4, 9, 0, 9, 9, 8, 9, 8, 0, 8, 9], ![1, 6, 1, 6, 4, 10, 10, 1, 10, 10, 6, 6, 1, 10, 6], ![2, 5, 2, 5, 2, 11, 2, 11, 2, 5, 5, 11, 5, 2, 11], ![2, 6, 2, 6, 2, 12, 2, 12, 2, 12, 6, 6, 12, 2, 6], ![3, 7, 7, 3, 3, 13, 13, 3, 3, 7, 7, 13, 7, 13, 3], ![3, 8, 8, 3, 3, 14, 14, 3, 3, 8, 14, 8, 14, 8, 3]]

theorem rows_ok : ∀ i j k : V, i≠j → i≠k → j≠k →
    ∃ r : Fin 6, images r 0=i ∧ images r 1=j ∧ images r 2=k := by decide

theorem row_exists (π : Equiv.Perm V) : ∃ r : Fin 6, ∀ i, images r i=π i := by
  obtain ⟨r,h0,h1,h2⟩ := rows_ok (π 0) (π 1) (π 2)
    (fun e => (by decide : (0:V)≠1) (π.injective e))
    (fun e => (by decide : (0:V)≠2) (π.injective e))
    (fun e => (by decide : (1:V)≠2) (π.injective e))
  exact ⟨r,by intro j; fin_cases j <;> assumption⟩

theorem cols_ok : ∀ P Q : Finset V, P.card+Q.card=4 → ∃ c : Fin 15,boards c=(P,Q) := by decide

def covers (r : Fin 6) (c l : Fin 15) : Bool :=
  (rMask l).testBit r.val && (cMask l).testBit c.val

theorem observed : ∀ r c, covers r c (tab r c)=true := by decide
theorem unique_label : ∀ r c l, covers r c l=true → tab r c=l := by decide
theorem valid_table : ∀ r c,answer (tab r c) ∈ (boards c).1 ∧
    images r (answer (tab r c))∈(boards c).2 := by decide

theorem upper :
    ∃ (leaf : Equiv.Perm V → C → Fin 15) (ans : Fin 15 → V),
    (∀ π σ p q,p.1.card+p.2.card=4 → q.1.card+q.2.card=4 →
      leaf π p=leaf σ q → leaf π q=leaf π p) ∧
    (∀ π p,p.1.card+p.2.card=4 → ans (leaf π p)∈p.1 ∧ π (ans (leaf π p))∈p.2) := by
  classical
  let row := fun π : Equiv.Perm V => (row_exists π).choose
  let col := fun p : C => if hex : ∃ c,boards c=p then hex.choose else 0
  have inside (p : C) (ok : p.1.card+p.2.card=4) : boards (col p)=p := by
    have hex : ∃ c,boards c=p := cols_ok p.1 p.2 ok
    simpa [col,hex] using hex.choose_spec
  refine ⟨fun π p => tab (row π) (col p),answer,?_,?_⟩
  · intro π σ p q _ _ eq
    have one := Bool.and_eq_true_iff.mp (observed (row π) (col p))
    have two := Bool.and_eq_true_iff.mp (observed (row σ) (col q))
    change tab (row π) (col p)=tab (row σ) (col q) at eq
    rw [←eq] at two
    exact unique_label _ _ _ (Bool.and_eq_true_iff.mpr ⟨one.1,two.2⟩)
  · intro π p ok
    have good := valid_table (row π) (col p)
    rw [inside p ok] at good
    have val := (row_exists π).choose_spec (answer (tab (row π) (col p)))
    change images (row π) _=_ at val
    rw [val] at good
    exact good

end MatchingRectangleFloor.ExactThree

namespace MatchingRectangleFloor.IntegralRectangles
open Finset
variable {R C A L : Type} [Fintype R] [Fintype C] [Fintype L] [DecidableEq L]

/-- Column-by-column upper bound on the integer weight of a rectangle having
a given row set and public answer. Negative column contributions may be discarded. -/
noncomputable def cap (w : R → C → ℤ) (allow : R → C → A → Bool)
    (U : Finset R) (j : A) (c : C) : ℤ := by
  classical
  exact if ∀ r ∈ U, allow r c j=true then max (∑ r ∈ U,w r c) 0 else 0

theorem transfer (w : R → C → ℤ) (allow : R → C → A → Bool)
    (ell : R → C → L) (ans : L → A)
    (rect : ∀ r s c d,ell r c=ell s d → ell r d=ell r c)
    (ok : ∀ r c,allow r c (ans (ell r c))=true)
    (den : ℤ) (localCap : ∀ U j, (∑ c,cap w allow U j c) ≤ den) :
    (∑ c,∑ r,w r c) ≤ (Fintype.card L : ℤ)*den := by
  classical
  let mass := fun l c => ∑ r : R, if ell r c=l then w r c else 0
  have one (l : L) : (∑ c : C,mass l c) ≤ den := by
    let U : Finset R := univ.filter (fun r => ∃ c,ell r c=l)
    apply le_trans _ (localCap U (ans l))
    apply sum_le_sum
    intro c _
    by_cases active : ∃ s,ell s c=l
    · obtain ⟨s,sc⟩ := active
      have atCol (r : R) (inside : r∈U) : ell r c=l := by
        obtain ⟨d,rd⟩ := (mem_filter.mp inside).2
        exact (rect r s d c (rd.trans sc.symm)).trans rd
      have safe : ∀ r∈U,allow r c (ans l)=true := by
        intro r hr
        simpa [atCol r hr] using ok r c
      have same : mass l c=∑ r ∈ U,w r c := by
        dsimp only [mass,U]
        rw [sum_filter]
        apply sum_congr rfl
        intro r _
        by_cases hit : ell r c=l
        · have some : ∃ z,ell r z=l := ⟨c,hit⟩
          simp [hit,some]
        · have nil : ¬∃ z,ell r z=l := fun h => hit (atCol r (mem_filter.mpr ⟨mem_univ _,h⟩))
          simp [hit,nil]
      rw [same]
      simpa only [cap,if_pos safe] using (le_max_left (∑ r ∈ U,w r c) 0)
    · have nil (r : R) : ell r c≠l := fun hit => active ⟨r,hit⟩
      have zero : mass l c=0 := by simp [mass,nil]
      rw [zero]
      unfold cap
      split <;> simp
  have all := sum_le_sum (s := (univ : Finset L)) (g := fun _ => den) (fun l _ => one l)
  have rearrange : (∑ l : L,∑ c : C,mass l c) = ∑ c,∑ r,w r c := by
    rw [sum_comm]
    apply sum_congr rfl
    intro c _
    unfold mass
    rw [sum_comm]
    simp
  rw [rearrange] at all
  simpa [nsmul_eq_mul] using all

end MatchingRectangleFloor.IntegralRectangles

namespace MatchingRectangleFloor.ExactThree
open Finset
def pq : Fin 9 → V × V := ![(0,0), (0,1), (0,2), (1,0), (1,1), (1,2), (2,0), (2,1), (2,2)]
def probe : Fin 5 → Fin 6 × Fin 9 := ![(0,0), (1,0), (2,1), (3,1), (4,2)]
def den : Fin 12 → ℤ := ![6, 10, 20, 21, 21, 8, 20, 42, 42, 4, 27, 6]
def price : Fin 12 → Fin 9 → Fin 6 → ℤ
  | 0 => ![![0, 0, 2, 0, 4, 5], ![4, 5, 1, -1, 0, 2], ![1, 2, 5, 4, -2, -1], ![2, 4, 0, 1, 0, 5], ![0, 5, 4, 2, 1, -1], ![0, 0, 6, -3, 2, 4], ![5, 1, 0, 0, 5, -5], ![5, -5, 0, 6, 0, 1], ![0, 1, -3, 5, 5, 1]]
  | 1 => ![![0, 0, 7, 8, 3, 2], ![3, 2, 0, -1, 8, 7], ![8, 7, 2, 3, -2, -3], ![7, 3, -1, 8, -1, 2], ![-2, 2, 3, 7, 8, -7], ![8, -4, 2, -1, 7, 3], ![2, 8, 8, -8, 2, -2], ![2, -1, 8, 2, 0, 8], ![-5, 8, 0, 2, 2, 8]]
  | 2 => ![![0, 7, 10, 17, 3, 3], ![3, 4, 0, 0, 13, 17], ![15, 10, 5, 10, -7, -3], ![17, 3, -7, 8, -3, 7], ![0, 4, 10, 10, 16, 0], ![18, -10, 2, 0, 17, 3], ![4, 16, 16, -1, 4, -4], ![2, -2, 15, 3, -13, 13], ![-8, 16, -2, 4, 7, 13]]
  | 3 => ![![0, 0, 15, 9, 6, 12], ![2, 11, 2, 2, 8, 15], ![10, 19, 10, 2, 1, -2], ![19, 2, -2, 9, 0, 10], ![-2, 4, 6, 15, 17, -11], ![11, -2, 10, -6, 15, 6], ![11, 10, 11, -1, 4, -10], ![10, 0, 8, 12, -8, 11], ![-9, 9, -12, 12, 12, 9]]
  | 4 => ![![4, 1, 12, 2, 8, 15], ![8, 15, 0, 0, 6, 12], ![2, 11, 19, 9, 1, -2], ![13, 8, 0, 10, -8, 11], ![-1, 11, 9, 12, 4, -10], ![12, -12, 9, -9, 12, 9], ![13, 6, 4, -2, 17, -11], ![9, -2, 2, 19, 0, 10], ![-6, 10, -2, 11, 15, 6]]
  | 5 => ![![0, 0, 5, 8, 3, 0], ![4, 0, 0, 0, 8, 4], ![8, 3, 0, 5, 0, -4], ![4, 4, -1, 1, -4, 4], ![-2, 2, 3, 3, 4, -4], ![4, -2, 4, -2, 4, 4], ![0, 8, 4, 0, 4, 0], ![4, 0, 8, 0, 0, 4], ![-4, 6, 0, 2, 0, 8]]
  | 6 => ![![0, 0, 3, 13, 17, 7], ![19, 7, 0, -1, 13, 1], ![13, 1, 7, 17, -3, -6], ![1, 19, 0, 12, -1, 7], ![-1, 4, 17, 3, 16, -3], ![13, -1, 7, -8, 3, 17], ![7, 13, 13, -12, 2, -1], ![7, -7, 13, 7, -13, 13], ![-7, 12, -4, 8, 7, 13]]
  | 7 => ![![7, 0, 31, 16, 4, 26], ![4, 16, 0, 0, 26, 38], ![8, 31, 21, 11, 0, 0], ![31, 11, -31, 31, -3, 11], ![-11, 22, 11, 31, 20, -7], ![23, -4, 11, 0, 38, 4], ![34, 8, 31, 0, 11, -8], ![19, -19, 21, 21, -5, 23], ![-8, 20, -11, 11, 16, 16]]
  | 8 => ![![0, 0, 16, 4, 26, 38], ![0, 31, 16, 7, 4, 26], ![11, 21, 31, 8, 0, 0], ![21, 21, -19, 19, -5, 23], ![0, 31, 8, 34, 11, -8], ![11, -11, 20, -8, 16, 16], ![31, 11, 22, -11, 20, -7], ![31, -31, 11, 31, -3, 11], ![0, 11, -4, 23, 38, 4]]
  | 9 => ![![0, 0, 3, 1, 1, 3], ![1, 3, 0, 0, 1, 3], ![1, 3, 3, 1, -2, 0], ![3, 1, -3, 3, 0, 1], ![-1, 1, 1, 3, 3, -3], ![3, -1, 1, -1, 3, 1], ![3, 1, 3, 0, 1, -1], ![1, -1, 1, 3, 0, 3], ![-1, 3, -1, 1, 3, 1]]
  | 10 => ![![0, 2, 2, 8, 22, 19], ![24, 19, 0, -1, 8, 3], ![8, 6, 19, 21, -6, -8], ![3, 19, -2, 8, -19, 19], ![-1, 19, 25, 2, 8, 0], ![2, -2, 25, -12, 5, 22], ![19, 8, 2, 0, 19, 0], ![19, -18, 8, 19, -8, 8], ![0, 8, -13, 19, 19, 8]]
  | 11 => ![![0, 0, 1, 4, 5, 2], ![5, 2, 0, -1, 4, 1], ![4, 1, 2, 5, -1, -2], ![1, 5, -1, 1, -5, 5], ![-5, 5, 5, 1, 1, 0], ![1, 0, 5, -3, 1, 5], ![2, 4, 1, 0, 5, -1], ![5, -1, 4, 2, 0, 1], ![-1, 1, -2, 5, 2, 4]]
def guardAt : Fin 12 → Fin 5 → Option V
  | 0 => ![some 1, some 1, some 1, none, none]
  | 1 => ![some 1, some 1, some 2, none, none]
  | 2 => ![some 1, some 2, some 1, some 1, none]
  | 3 => ![some 1, some 2, some 1, some 2, some 1]
  | 4 => ![some 1, some 2, some 1, some 2, some 2]
  | 5 => ![some 1, some 2, some 2, none, none]
  | 6 => ![some 2, some 1, some 1, none, none]
  | 7 => ![some 2, some 1, some 2, some 1, some 1]
  | 8 => ![some 2, some 1, some 2, some 1, some 2]
  | 9 => ![some 2, some 1, some 2, some 2, none]
  | 10 => ![some 2, some 2, some 1, none, none]
  | 11 => ![some 2, some 2, some 2, none, none]
def validMasks : Fin 12 → Fin 9 → Fin 6 → ℕ
  | 0 => ![![2, 2, 4, 2, 4, 2], ![4, 2, 2, 6, 2, 4], ![2, 4, 2, 4, 6, 6], ![4, 4, 5, 1, 5, 1], ![5, 1, 4, 4, 1, 5], ![1, 5, 1, 5, 4, 4], ![2, 2, 1, 3, 1, 3], ![1, 3, 2, 2, 3, 1], ![3, 1, 3, 1, 2, 2]]
  | 1 => ![![2, 2, 4, 2, 4, 2], ![4, 2, 4, 6, 2, 4], ![2, 4, 2, 4, 6, 6], ![4, 4, 5, 1, 5, 1], ![5, 1, 4, 4, 1, 5], ![1, 5, 1, 5, 4, 4], ![2, 2, 1, 3, 1, 3], ![1, 3, 2, 2, 3, 1], ![3, 1, 3, 1, 2, 2]]
  | 2 => ![![2, 4, 4, 2, 4, 2], ![4, 2, 2, 2, 2, 4], ![2, 4, 2, 4, 6, 6], ![4, 4, 5, 1, 5, 1], ![5, 1, 4, 4, 1, 5], ![1, 5, 1, 5, 4, 4], ![2, 2, 1, 3, 1, 3], ![1, 3, 2, 2, 3, 1], ![3, 1, 3, 1, 2, 2]]
  | 3 => ![![2, 4, 4, 2, 4, 2], ![4, 2, 2, 4, 2, 4], ![2, 4, 2, 4, 2, 6], ![4, 4, 5, 1, 5, 1], ![5, 1, 4, 4, 1, 5], ![1, 5, 1, 5, 4, 4], ![2, 2, 1, 3, 1, 3], ![1, 3, 2, 2, 3, 1], ![3, 1, 3, 1, 2, 2]]
  | 4 => ![![2, 4, 4, 2, 4, 2], ![4, 2, 2, 4, 2, 4], ![2, 4, 2, 4, 4, 6], ![4, 4, 5, 1, 5, 1], ![5, 1, 4, 4, 1, 5], ![1, 5, 1, 5, 4, 4], ![2, 2, 1, 3, 1, 3], ![1, 3, 2, 2, 3, 1], ![3, 1, 3, 1, 2, 2]]
  | 5 => ![![2, 4, 4, 2, 4, 2], ![4, 2, 4, 6, 2, 4], ![2, 4, 2, 4, 6, 6], ![4, 4, 5, 1, 5, 1], ![5, 1, 4, 4, 1, 5], ![1, 5, 1, 5, 4, 4], ![2, 2, 1, 3, 1, 3], ![1, 3, 2, 2, 3, 1], ![3, 1, 3, 1, 2, 2]]
  | 6 => ![![4, 2, 4, 2, 4, 2], ![4, 2, 2, 6, 2, 4], ![2, 4, 2, 4, 6, 6], ![4, 4, 5, 1, 5, 1], ![5, 1, 4, 4, 1, 5], ![1, 5, 1, 5, 4, 4], ![2, 2, 1, 3, 1, 3], ![1, 3, 2, 2, 3, 1], ![3, 1, 3, 1, 2, 2]]
  | 7 => ![![4, 2, 4, 2, 4, 2], ![4, 2, 4, 2, 2, 4], ![2, 4, 2, 4, 2, 6], ![4, 4, 5, 1, 5, 1], ![5, 1, 4, 4, 1, 5], ![1, 5, 1, 5, 4, 4], ![2, 2, 1, 3, 1, 3], ![1, 3, 2, 2, 3, 1], ![3, 1, 3, 1, 2, 2]]
  | 8 => ![![4, 2, 4, 2, 4, 2], ![4, 2, 4, 2, 2, 4], ![2, 4, 2, 4, 4, 6], ![4, 4, 5, 1, 5, 1], ![5, 1, 4, 4, 1, 5], ![1, 5, 1, 5, 4, 4], ![2, 2, 1, 3, 1, 3], ![1, 3, 2, 2, 3, 1], ![3, 1, 3, 1, 2, 2]]
  | 9 => ![![4, 2, 4, 2, 4, 2], ![4, 2, 4, 4, 2, 4], ![2, 4, 2, 4, 6, 6], ![4, 4, 5, 1, 5, 1], ![5, 1, 4, 4, 1, 5], ![1, 5, 1, 5, 4, 4], ![2, 2, 1, 3, 1, 3], ![1, 3, 2, 2, 3, 1], ![3, 1, 3, 1, 2, 2]]
  | 10 => ![![4, 4, 4, 2, 4, 2], ![4, 2, 2, 6, 2, 4], ![2, 4, 2, 4, 6, 6], ![4, 4, 5, 1, 5, 1], ![5, 1, 4, 4, 1, 5], ![1, 5, 1, 5, 4, 4], ![2, 2, 1, 3, 1, 3], ![1, 3, 2, 2, 3, 1], ![3, 1, 3, 1, 2, 2]]
  | 11 => ![![4, 4, 4, 2, 4, 2], ![4, 2, 4, 6, 2, 4], ![2, 4, 2, 4, 6, 6], ![4, 4, 5, 1, 5, 1], ![5, 1, 4, 4, 1, 5], ![1, 5, 1, 5, 4, 4], ![2, 2, 1, 3, 1, 3], ![1, 3, 2, 2, 3, 1], ![3, 1, 3, 1, 2, 2]]

def allow (t : Fin 12) (r : Fin 6) (c : Fin 9) (j : V) : Bool := (validMasks t c r).testBit j.val
def legalBit (r : Fin 6) (c : Fin 9) (j : V) : Bool := decide (j≠(pq c).1 ∧ images r j≠(pq c).2)
def fitsChoice (t : Fin 12) (k : Fin 5) (j : V) : Bool := (guardAt t k).elim true (fun i => decide (i=j))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem choose_table : ∀ s : Fin 5 → V, (∀ k,legalBit (probe k).1 (probe k).2 (s k)=true) →
    ∃ t, ∀ k,fitsChoice t k (s k)=true := by
  intro s good
  have table : ∀ a b c d e : V, legalBit (probe 0).1 (probe 0).2 a=true → legalBit (probe 1).1 (probe 1).2 b=true → legalBit (probe 2).1 (probe 2).2 c=true → legalBit (probe 3).1 (probe 3).2 d=true → legalBit (probe 4).1 (probe 4).2 e=true → ∃ t, fitsChoice t 0 a=true ∧ fitsChoice t 1 b=true ∧ fitsChoice t 2 c=true ∧ fitsChoice t 3 d=true ∧ fitsChoice t 4 e=true := by decide
  obtain ⟨t,h0,h1,h2,h3,h4⟩ := table (s 0) (s 1) (s 2) (s 3) (s 4) (good 0) (good 1) (good 2) (good 3) (good 4)
  exact ⟨t,by intro k;fin_cases k <;> assumption⟩
theorem allow_of : ∀ t r c j, legalBit r c j=true →
    (∀ k,probe k=(r,c) → fitsChoice t k j=true) → allow t r c j=true := by decide
theorem value : ∀ t,14*den t < ∑ c,∑ r,price t c r := by decide
theorem denom_pos : ∀ t,0 < den t := by decide

def score (t : Fin 12) (U : Finset (Fin 6)) (j : V) (c : Fin 9) : ℤ :=
  if ∀ r ∈ U, allow t r c j=true then max (∑ r ∈ U,price t c r) 0 else 0
private theorem budget0 : ∀ U j, (∑ c,score 0 U j c) ≤ den 0 := by decide
private theorem budget1 : ∀ U j, (∑ c,score 1 U j c) ≤ den 1 := by decide
private theorem budget2 : ∀ U j, (∑ c,score 2 U j c) ≤ den 2 := by decide
private theorem budget3 : ∀ U j, (∑ c,score 3 U j c) ≤ den 3 := by decide
private theorem budget4 : ∀ U j, (∑ c,score 4 U j c) ≤ den 4 := by decide
private theorem budget5 : ∀ U j, (∑ c,score 5 U j c) ≤ den 5 := by decide
private theorem budget6 : ∀ U j, (∑ c,score 6 U j c) ≤ den 6 := by decide
private theorem budget7 : ∀ U j, (∑ c,score 7 U j c) ≤ den 7 := by decide
private theorem budget8 : ∀ U j, (∑ c,score 8 U j c) ≤ den 8 := by decide
private theorem budget9 : ∀ U j, (∑ c,score 9 U j c) ≤ den 9 := by decide
private theorem budget10 : ∀ U j, (∑ c,score 10 U j c) ≤ den 10 := by decide
private theorem budget11 : ∀ U j, (∑ c,score 11 U j c) ≤ den 11 := by decide

theorem budget (t : Fin 12) (U : Finset (Fin 6)) (j : V) :
    (∑ c,score t U j c) ≤ den t := by
  fin_cases t
  · exact budget0 U j
  · exact budget1 U j
  · exact budget2 U j
  · exact budget3 U j
  · exact budget4 U j
  · exact budget5 U j
  · exact budget6 U j
  · exact budget7 U j
  · exact budget8 U j
  · exact budget9 U j
  · exact budget10 U j
  · exact budget11 U j

end MatchingRectangleFloor.ExactThree

namespace MatchingRectangleFloor.ExactThree
open Finset
variable {L : Type} [Fintype L] [DecidableEq L]

theorem finite_floor (ell : Fin 6 → Fin 9 → L) (ans : L → V)
    (rect : ∀ r s c d, ell r c=ell s d → ell r d=ell r c)
    (nice : ∀ r c,legalBit r c (ans (ell r c))=true) : 15 ≤ Fintype.card L := by
  let sig := fun k : Fin 5 => ans (ell (probe k).1 (probe k).2)
  obtain ⟨t,agrees⟩ := choose_table sig (fun k => nice _ _)
  have ok (r c) : allow t r c (ans (ell r c))=true := by
    apply allow_of _ _ _ _ (nice _ _)
    intro k hit
    simpa [sig,hit] using agrees k
  have limits (U : Finset (Fin 6)) (j : V) :
      (∑ c,IntegralRectangles.cap (fun r c => price t c r) (allow t) U j c) ≤ den t := by
    have eq (c) : IntegralRectangles.cap (fun r c => price t c r) (allow t) U j c=score t U j c := by
      unfold IntegralRectangles.cap score
      split_ifs <;> rfl
    simpa only [eq] using (show (∑ c,score t U j c) ≤ den t from budget t U j)
  have bound := IntegralRectangles.transfer (fun r c => price t c r) (allow t) ell ans rect ok (den t) limits
  have lb := value t
  by_contra neg
  have small : (Fintype.card L : ℤ) ≤ 14 := by exact_mod_cast (show Fintype.card L ≤ 14 by omega)
  have lose := mul_le_mul_of_nonneg_right small (denom_pos t).le
  omega

private theorem bij : ∀ r : Fin 6, Function.Bijective (images r) := by
  intro r
  apply Finite.injective_iff_bijective.mp
  exact (by decide : ∀ r : Fin 6, ∀ i j : V, images r i=images r j → i=j) r

noncomputable def perm (r : Fin 6) : Equiv.Perm V := Equiv.ofBijective (images r) (bij r)
def mid (c : Fin 9) : Finset V × Finset V := (univ.erase (pq c).1,univ.erase (pq c).2)
theorem mid_size : ∀ c,(mid c).1.card+(mid c).2.card=4 := by decide

/-- All legal matching inputs on three vertices require fifteen distinct labels,
even when only columns with two vertices on each shore are tested. -/
theorem lower (leaf : Equiv.Perm V → Finset V × Finset V → L) (ans : L → V)
    (rect : ∀ π σ p q,p.1.card+p.2.card=4 → q.1.card+q.2.card=4 →
      leaf π p=leaf σ q → leaf π q=leaf π p)
    (valid : ∀ π p,p.1.card+p.2.card=4 → ans (leaf π p) ∈ p.1 ∧ π (ans (leaf π p))∈p.2) :
    15 ≤ Fintype.card L := by
  apply finite_floor (fun r c => leaf (perm r) (mid c)) ans
  · intro r s c d eq
    exact rect _ _ _ _ (mid_size c) (mid_size d) eq
  · intro r c
    have ok := valid (perm r) (mid c) (mid_size c)
    exact decide_eq_true ⟨(mem_erase.mp ok.1).1,(mem_erase.mp ok.2).1⟩

end MatchingRectangleFloor.ExactThree


namespace MatchingRectangleFloor.PairProfiles

/-- Two profiles suffice for an injection if equalities on opposite sides cannot
emanate from the same vertex towards two different neighbors. Use the first
member of each left fiber on the left and send its remaining members right. -/
theorem count {V A B : Type} [LinearOrder V] [Fintype V] [Fintype A] [Fintype B]
    (left : V → A) (right : V → B)
    (fork : ∀ v w z, v≠w → v≠z → left v=left w → right v=right z → w=z) :
    Fintype.card V ≤ Fintype.card A + Fintype.card B := by
  classical
  let later := fun v : V => ∃ u, u<v ∧ left u=left v
  let key := fun v : V => if later v then Sum.inr (right v) else Sum.inl (left v)
  have uniq : Function.Injective key := by
    intro v w same
    by_cases sv : later v
    · by_cases sw : later w
      · have rb : right v=right w := by simpa [key,sv,sw] using same
        by_contra vne
        obtain ⟨u,uv,ua⟩ := sv
        obtain ⟨z,zw,za⟩ := sw
        have uw := fork v u w (ne_of_gt uv) vne ua.symm rb
        have zv := fork w z v (ne_of_gt zw) (Ne.symm vne) za.symm rb.symm
        exact (lt_asymm (uw ▸ uv)) (zv ▸ zw)
      · simp [key,sv,sw] at same
    · by_cases sw : later w
      · simp [key,sv,sw] at same
      · have la : left v=left w := by simpa [key,sv,sw] using same
        rcases lt_trichotomy v w with vw | eq | wv
        · exact False.elim (sw ⟨v,vw,la⟩)
        · exact eq
        · exact False.elim (sv ⟨w,wv,la.symm⟩)
  simpa only [Fintype.card_sum] using Fintype.card_le_of_injective key uniq

/-- Each pair of prescribed distinct vertices may be sent to arbitrary distinct images. -/
theorem perm_two {V : Type} [DecidableEq V] {a b x y : V} (hab : a≠b) (hxy : x≠y) :
    ∃ π : Equiv.Perm V, π a=x ∧ π b=y := by
  let σ := Equiv.swap a x
  have sax : σ a=x := Equiv.swap_apply_left a x
  have bs : x≠σ b := fun eq => hab (σ.injective (sax.trans eq))
  refine ⟨σ.trans (Equiv.swap (σ b) y),?_,?_⟩
  · change Equiv.swap (σ b) y (σ a)=x
    rw [sax,Equiv.swap_apply_of_ne_of_ne bs hxy]
  · exact Equiv.swap_apply_left _ _

end MatchingRectangleFloor.PairProfiles

namespace MatchingRectangleFloor.PairProfiles
open Finset
abbrev V (m : ℕ) := Fin m
abbrev Col (m : ℕ) := Finset (V m) × Finset (V m)
abbrev Legal {m : ℕ} (p : Col m) := p.1.card+p.2.card = m+1

structure Game (m : ℕ) (L : Type) where
  leaf : Equiv.Perm (V m) → Col m → L
  ans : L → V m
  rect : ∀ π σ p q, Legal p → Legal q → leaf π p=leaf σ q → leaf π q=leaf π p
  correct : ∀ π p, Legal p → ans (leaf π p) ∈ p.1 ∧ π (ans (leaf π p))∈p.2

namespace Game
variable {m : ℕ} {L : Type} [Fintype L] [DecidableEq L] (G : Game m L)

def single (w : V m) : Col m := (univ,{w})
def pairCol (a b v : V m) : Col m := ({a,b},univ.erase v)

theorem legal_single (w : V m) : Legal (single w) := by simp [Legal,single]
theorem legal_omit {a b : V m} (ab : a≠b) (v : V m) : Legal (pairCol a b v) := by
  have pos := v.isLt
  simp [Legal,pairCol,ab] <;> omega

def main (j w : V m) := G.leaf (Equiv.swap j w) (single w)
def fiber (j : V m) : Finset L := univ.filter (fun l => G.ans l=j)
def extra (j : V m) : Finset L := G.fiber j \ univ.image (G.main j)

theorem image_single (π : Equiv.Perm (V m)) (v : V m) :
    π (G.ans (G.leaf π (single v)))=v :=
  mem_singleton.mp (G.correct π (single v) (legal_single v)).2

theorem ans_main (j w : V m) : G.ans (G.main j w)=j := by
  apply (Equiv.swap j w).injective
  change Equiv.swap j w (G.ans (G.leaf (Equiv.swap j w) (single w)))=_
  rw [G.image_single,Equiv.swap_apply_left]

theorem image_main {j w : V m} {p : Col m} (legal : Legal p) (π : Equiv.Perm (V m))
    (eq : G.leaf π p = G.main j w) : π j = w := by
  have crossed := G.rect π (Equiv.swap j w) p (single w) legal (legal_single w) eq
  have img := G.image_single π w
  rw [crossed,eq,G.ans_main] at img
  exact img

theorem main_inj (j : V m) : Function.Injective (G.main j) := by
  intro u v eq
  have img := G.image_main (legal_single u) (Equiv.swap j u) eq
  simpa using img

theorem fiber_card (j : V m) : (G.fiber j).card=m+(G.extra j).card := by
  have sub : univ.image (G.main j) ⊆ G.fiber j := by
    intro l mem; obtain ⟨w,_,rfl⟩ := mem_image.mp mem
    simp [fiber,G.ans_main]
  have span : (univ.image (G.main j)).card=m := by
    rw [card_image_of_injective _ (G.main_inj j)];simp
  have d := card_sdiff_of_subset sub
  have lower := card_le_card sub
  change _ = _ + (G.fiber j \ univ.image (G.main j)).card
  omega

theorem normal {j : V m} {π : Equiv.Perm (V m)} {p : Col m} (lg : Legal p)
    (out : G.ans (G.leaf π p)=j) (ordinary : G.leaf π p ∉ G.extra j) :
    G.leaf π p=G.main j (π j) := by
  have member : G.leaf π p∈G.fiber j := by simpa [fiber] using out
  have inside : G.leaf π p∈univ.image (G.main j) := by
    by_contra absent
    exact ordinary (mem_sdiff.mpr ⟨member,absent⟩)
  obtain ⟨w,_,eq⟩ := mem_image.mp inside
  rw [G.image_main lg π eq.symm]
  exact eq.symm

noncomputable def origin (a : V m) (l : L) : V m := by
  classical
  exact if h : ∃ w, ∃ π, G.leaf π (single w)=l then h.choose else a

theorem origin_spec (a w : V m) (π : Equiv.Perm (V m)) :
    G.origin a (G.leaf π (single w))=w := by
  classical
  let l := G.leaf π (single w)
  have ex : ∃ z, ∃ σ, G.leaf σ (single z)=l := ⟨w,π,rfl⟩
  change G.origin a l=w
  simp only [origin,dif_pos ex]
  obtain ⟨σ,eq⟩ := ex.choose_spec
  have cross := G.rect π σ (single w) (single ex.choose) (legal_single w) (legal_single _) eq.symm
  have first := G.image_single π ex.choose
  rw [cross,G.image_single] at first
  exact first.symm

noncomputable def bad (a b : V m) : Finset (V m) :=
  ((G.extra a) ∪ (G.extra b)).image (G.origin a)

theorem rigid {a b j w : V m} (key : j=a ∨ j=b) (ok : w∉G.bad a b)
    (π : Equiv.Perm (V m)) (val : π j=w) :
    G.leaf π (single w)=G.main j w := by
  have out := π.injective ((G.image_single π w).trans val.symm)
  have ordinary : G.leaf π (single w) ∉ G.extra j := by
    intro hit
    have mem : G.leaf π (single w) ∈ G.extra a ∪ G.extra b := by
      rcases key with rfl | rfl
      · exact mem_union_left _ hit
      · exact mem_union_right _ hit
    exact ok (mem_image.mpr ⟨_,mem,G.origin_spec a w π⟩)
  simpa [val] using G.normal (legal_single w) out ordinary

noncomputable def profile (a b j v : V m) : Finset {l // l ∈ G.extra j} := by
  classical
  exact univ.filter (fun l => ∃ π, G.leaf π (pairCol a b v)=l.val)

theorem forced {a b v w j : V m} (ab : a≠b) (π : Equiv.Perm (V m))
    (same : G.profile a b j v=G.profile a b j w)
    (atv : G.ans (G.leaf π (pairCol a b v))=j) (atw : G.ans (G.leaf π (pairCol a b w))≠j) :
    G.leaf π (pairCol a b v)=G.main j (π j) := by
  classical
  apply G.normal (legal_omit ab v) atv
  intro extra
  let l : {l // l∈G.extra j} := ⟨_,extra⟩
  have yes : l∈G.profile a b j v := by
    simpa [profile] using (show ∃ σ, G.leaf σ (pairCol a b v)=l.val from ⟨π,rfl⟩)
  rw [same] at yes
  obtain ⟨σ,eq⟩ : ∃ σ, G.leaf σ (pairCol a b w)=l.val := by simpa [profile] using yes
  have crossed := G.rect π σ (pairCol a b v) (pairCol a b w) (legal_omit ab _) (legal_omit ab _) eq.symm
  exact atw ((congrArg G.ans crossed).trans atv)

theorem exits {a b : V m} (ab : a≠b) (π : Equiv.Perm (V m)) :
    G.ans (G.leaf π (pairCol a b (π a)))=b ∧ G.ans (G.leaf π (pairCol a b (π b)))=a := by
  constructor
  · have c := G.correct π (pairCol a b (π a)) (legal_omit ab _)
    have ans : G.ans (G.leaf π (pairCol a b (π a)))=a ∨ G.ans (G.leaf π (pairCol a b (π a)))=b := by simpa [pairCol] using c.1
    apply ans.resolve_left
    intro e
    have no := (mem_erase.mp c.2).1
    exact no (congrArg π e)
  · have c := G.correct π (pairCol a b (π b)) (legal_omit ab _)
    have ans : G.ans (G.leaf π (pairCol a b (π b)))=a ∨ G.ans (G.leaf π (pairCol a b (π b)))=b := by simpa [pairCol] using c.1
    apply ans.resolve_right
    intro e
    exact (mem_erase.mp c.2).1 (congrArg π e)

theorem no_fork {a b v w z : V m} (ab : a≠b) (vw : v≠w) (vz : v≠z)
    (ow : w∉G.bad a b) (oz : z∉G.bad a b)
    (la : G.profile a b a v=G.profile a b a w)
    (rb : G.profile a b b v=G.profile a b b z) : w=z := by
  by_contra wz
  obtain ⟨π,pw,pv⟩ := perm_two ab (Ne.symm vw)
  obtain ⟨σ,sv,sz⟩ := perm_two ab vz
  obtain ⟨τ,tw,tz⟩ := perm_two ab wz
  have ep := G.exits ab π
  have es := G.exits ab σ
  rw [pw,pv] at ep
  rw [sv,sz] at es
  have aa := G.forced ab π la ep.2 (fun eq => ab (eq.symm.trans ep.1))
  have bb := G.forced ab σ rb es.1 (fun eq => ab (es.2.symm.trans eq))
  rw [pw] at aa
  rw [sz] at bb
  have ta := G.rigid (Or.inl rfl) ow τ tw
  have tb := G.rigid (Or.inr rfl) oz τ tz
  have ca := G.rect τ π (single w) (pairCol a b v) (legal_single w) (legal_omit ab v) (ta.trans aa.symm)
  have cb := G.rect τ σ (single z) (pairCol a b v) (legal_single z) (legal_omit ab v) (tb.trans bb.symm)
  exact ab ((G.ans_main a w).symm.trans ((congrArg G.ans ((ca.trans ta).symm.trans (cb.trans tb))).trans (G.ans_main b z)))

/-- Each pair of outputs forces a logarithmic number of labels beyond
the singleton-image labels. The two profiles are priced separately. -/
theorem individual_profiles {a b : V m} (ab : a≠b) :
    m ≤ (G.extra a).card+(G.extra b).card+2^(G.extra a).card+2^(G.extra b).card := by
  classical
  let S := (G.bad a b)ᶜ
  let left := fun v : S => G.profile a b a v
  let right := fun v : S => G.profile a b b v
  have bound := count left right (by
    intro v w z vw vz la rb
    apply Subtype.ext
    apply G.no_fork ab (fun eq => vw (Subtype.ext eq)) (fun eq => vz (Subtype.ext eq)) _ _ la rb
    · exact mem_compl.mp w.property
    · exact mem_compl.mp z.property)
  have size : S.card ≤ 2^(G.extra a).card+2^(G.extra b).card := by simpa using bound
  have limit : (G.bad a b).card ≤ (G.extra a).card+(G.extra b).card :=
    card_image_le.trans (card_union_le _ _)
  have rem : S.card=m-(G.bad a b).card := by simp [S,card_compl]
  omega

end Game
end MatchingRectangleFloor.PairProfiles

namespace MatchingRectangleFloor.PairProfiles.Game
open Finset
variable {m : ℕ} {L : Type} [Fintype L] [DecidableEq L] (G : Game m L)

/-- At most one output can have h or fewer surplus labels when the image set
exceeds the two profile capacities. -/
theorem rare_small (h : ℕ) (large : 2 * h + 2 ^ (h + 1) < m)
    (a b : V m) (sa : (G.extra a).card≤h) (sb : (G.extra b).card≤h) : a=b := by
  by_contra ab
  have bound := G.individual_profiles ab
  have pa := Nat.pow_le_pow_right (by decide : 0<2) sa
  have pb := Nat.pow_le_pow_right (by decide : 0<2) sb
  rw [pow_succ] at large
  omega

/-- At every finite scale, all but one output contribute logarithmically many
labels beyond their m mandatory singleton-image labels. -/
theorem total_labels (G : Game m L) (h : ℕ) (large : 2 * h + 2 ^ (h + 1) < m) :
    m*m + (m-1)*(h+1) ≤ Fintype.card L := by
  classical
  have pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) large
  have chosen : ∃ a : V m, ∀ b : V m, b≠a → h+1≤(G.extra b).card := by
    by_cases small : ∃ a : V m, (G.extra a).card≤h
    · obtain ⟨a,sa⟩ := small
      refine ⟨a,fun b ba => ?_⟩
      by_contra low
      exact ba (G.rare_small h large b a (by omega) sa)
    · refine ⟨⟨0,pos⟩,fun b _ => ?_⟩
      by_contra low
      exact small ⟨b,by omega⟩
  obtain ⟨a,other⟩ := chosen
  have part := Finset.card_eq_sum_card_fiberwise (f := G.ans) (s := (univ : Finset L)) (t := (univ : Finset (V m)))
    (fun l _ => Finset.mem_univ (G.ans l))
  have count : Fintype.card L=m*m+∑ j : V m,(G.extra j).card := by
    change (univ : Finset L).card=_ 
    rw [part]
    change (∑ j : V m,(G.fiber j).card)=_
    simp only [G.fiber_card,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  have estimate : (∑ _j ∈ univ.erase a,(h+1)) ≤ ∑ j ∈ univ.erase a,(G.extra j).card := by
    apply sum_le_sum
    intro b hb
    exact other b (mem_erase.mp hb).1
  have num : (univ.erase a).card=m-1 := by simp
  simp only [sum_const,num,nsmul_eq_mul,Nat.cast_id] at estimate
  have tot := Finset.sum_erase_add univ (fun j => (G.extra j).card) (mem_univ a)
  omega

end MatchingRectangleFloor.PairProfiles.Game

namespace MatchingRectangleFloor.PairProfiles.Game
open Finset
namespace ThreeRestriction
open MatchingRectangleFloor.ExactThree (images perm pq legalBit finite_floor)
variable {m : ℕ} {L : Type} [Fintype L] [DecidableEq L] (G : Game m L)

noncomputable def seen (l : L) : Finset (V m) := by
  classical
  exact univ.filter (fun w => ∃ (π : Equiv.Perm (V m)) (q : Col m),
    Legal q ∧ G.leaf π q=l ∧ π (G.ans l)=w)

theorem support_sub {l : L} {σ : Equiv.Perm (V m)} {q : Col m}
    (lg : Legal q) (event : G.leaf σ q=l) : seen G l ⊆ q.2 := by
  classical
  intro w hw
  obtain ⟨π,p,hp,hπ,hv⟩ := (mem_filter.mp hw).2
  have crossed := G.rect π σ p q hp lg (hπ.trans event.symm)
  have valid := (G.correct π q lg).2
  rw [crossed,hπ,hv] at valid
  exact valid

noncomputable def eligible (e t : Fin 3 ↪ Fin m) (i : Fin 3) : Finset L := by
  classical
  exact (G.extra (e i)).filter (fun l => (∃ j,t j ∈ seen G l) ∧ ∃ j,t j ∉ seen G l)

/-- Every input triple and every independent image triple require six labels
whose sets of possible images intersect the image triple on both sides. -/
theorem six_split (e t : Fin 3 ↪ Fin m) :
    6 ≤ ∑ i, (eligible G e t i).card := by
  classical
  let E (f : Fin 3 ↪ Fin m) : (Fin 3 ⊕ {z : Fin m // z ∉ Set.range f}) ≃ Fin m :=
    (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl _)).trans
      (Equiv.sumCompl (fun z : Fin m => z ∈ Set.range f))
  let other : {z : Fin m // z ∉ Set.range e} ≃ {z : Fin m // z ∉ Set.range t} :=
    Fintype.equivOfCardEq (by
      have a := Fintype.card_congr (E e)
      have b := Fintype.card_congr (E t)
      simp only [Fintype.card_sum,Fintype.card_fin] at a b
      omega)
  let row := fun r : Fin 6 => ((E e).symm.trans (Equiv.sumCongr (perm r) other)).trans (E t)
  have axis (f : Fin 3 ↪ Fin m) (i : Fin 3) : E f (Sum.inl i)=f i := rfl
  have row_on (r : Fin 6) (i : Fin 3) : row r (e i)=t (images r i) := by
    calc row r (e i) = row r (E e (Sum.inl i)) := by rw [axis]
         _ = E t (Sum.inl ((perm r) i)) := by simp [row]
         _ = t (images r i) := rfl
  let col := fun c : Fin 9 =>
    (((univ : Finset (Fin 3)).erase (pq c).1).map e,
      (univ : Finset (Fin m)).erase (t (pq c).2))
  have pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (e 0).isLt
  have allowed (c : Fin 9) : Legal (col c) := by
    simp [Legal,col]
    omega
  let label := fun (r : Fin 6) (c : Fin 9) => G.leaf (row r) (col c)
  let bank := fun i : Fin 3 => eligible G e t i ∪
    (univ : Finset (Fin 3)).image (fun j => G.main (e i) (t j))
  let T := (univ : Finset (Fin 3)).biUnion bank
  have labels (r c) : label r c ∈ T := by
    have ok := (G.correct (row r) (col c) (allowed c)).1
    obtain ⟨i,_,hz⟩ := mem_map.mp ok
    apply mem_biUnion.mpr
    refine ⟨i,mem_univ _,?_⟩
    apply mem_union.mpr
    by_cases hi : label r c ∈ G.extra (e i)
    · left
      apply mem_filter.mpr
      refine ⟨hi, ?_, ?_⟩
      · refine ⟨images r i, mem_filter.mpr ⟨mem_univ _,row r,col c,allowed c,rfl,?_⟩⟩
        rw [←hz,row_on]
      · refine ⟨(pq c).2,?_⟩
        intro mem
        have avoid := support_sub G (allowed c) (show G.leaf (row r) (col c)=label r c from rfl) mem
        exact (mem_erase.mp avoid).1 rfl
    · right
      apply mem_image.mpr
      refine ⟨images r i,mem_univ _,?_⟩
      have h := G.normal (allowed c) hz.symm hi
      rw [row_on] at h
      exact h.symm
  let read := Function.invFun e
  have read_e (i : Fin 3) : read (e i)=i := Function.leftInverse_invFun e.injective i
  have bound : 15 ≤ Fintype.card T := by
    apply finite_floor (fun r c => (⟨label r c,labels r c⟩ : T))
      (fun l => read (G.ans l.val))
    · intro r s c d eq
      apply Subtype.ext
      exact G.rect (row r) (row s) (col c) (col d) (allowed c) (allowed d) (congrArg Subtype.val eq)
    · intro r c
      obtain ⟨hp,hq⟩ := G.correct (row r) (col c) (allowed c)
      obtain ⟨i,hi,hv⟩ := mem_map.mp hp
      change legalBit r c (read (G.ans (G.leaf (row r) (col c))))=true
      rw [←hv,read_e]
      apply decide_eq_true
      refine ⟨(mem_erase.mp hi).1,?_⟩
      have neq := (mem_erase.mp hq).1
      rw [←hv,row_on] at neq
      exact fun h => neq (congrArg t h)
  have upper : T.card ≤ ∑ i : Fin 3, ((eligible G e t i).card + 3) := by
    calc T.card ≤ ∑ i : Fin 3, (bank i).card := Finset.card_biUnion_le
         _ ≤ _ := by
           apply sum_le_sum
           intro i _
           exact (card_union_le _ _).trans (Nat.add_le_add_left
             (show ((univ : Finset (Fin 3)).image (fun j => G.main (e i) (t j))).card ≤ 3 by
               simpa using (card_image_le (s := (univ : Finset (Fin 3))) (f := fun j => G.main (e i) (t j)))) _)
  have lower : 15 ≤ T.card := by simpa using bound
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at upper
  omega


end ThreeRestriction
end MatchingRectangleFloor.PairProfiles.Game
namespace MatchingRectangleFloor.PairProfiles.Game
open Finset
open ThreeRestriction (seen support_sub)
variable {m : ℕ} {L : Type} [Fintype L] [DecidableEq L] (G : Game m L)
noncomputable def shapes (j : V m) := (G.extra j).image (seen G)
noncomputable def holes (w : V m) : Finset (V m) := by
  classical
  exact univ.filter (fun j => {w} ∉ shapes G j)
noncomputable def pairOwners (w z : V m) : Finset (V m) := by
  classical
  exact univ.filter (fun j => {w,z} ∈ shapes G j)

theorem seen_here {π : Equiv.Perm (V m)} {p : Col m} (hp : Legal p) :
    π (G.ans (G.leaf π p)) ∈ seen G (G.leaf π p) := by
  classical
  exact mem_filter.mpr ⟨mem_univ _,π,p,hp,rfl,rfl⟩

theorem rigid_single {j w : V m} (hole : j ∈ holes G w)
    (π : Equiv.Perm (V m)) (hw : π j=w) : G.leaf π (single w)=G.main j w := by
  classical
  have out := π.injective ((G.image_single π w).trans hw.symm)
  rw [←hw]
  apply G.normal (legal_single _) (by simpa only [hw] using out)
  rw [hw]
  intro extra
  have here := seen_here G (π:=π) (legal_single w)
  rw [out,hw] at here
  have same : seen G (G.leaf π (single w))={w} :=
    Subset.antisymm (support_sub G (legal_single w) rfl) (singleton_subset_iff.mpr here)
  exact (mem_filter.mp hole).2 (mem_image.mpr ⟨_,extra,same⟩)

theorem rigid_fiber {j w : V m} (hole : j ∈ holes G w) {p : Col m} (hp : Legal p)
    {σ : Equiv.Perm (V m)} (use : G.leaf σ p=G.main j w) (π : Equiv.Perm (V m))
    (hw : π j=w) : G.leaf π p=G.main j w := by
  have h := rigid_single G hole π hw
  exact (G.rect π σ (single w) p (legal_single w) hp (h.trans use.symm)).trans h

def doubleCol (d w z : V m) : Col m := (univ.erase d,{w,z})
theorem legal_double {d w z : V m} (wz : w≠z) : Legal (doubleCol d w z) := by
  have pos := d.isLt
  simp [Legal,doubleCol,wz]
  omega

theorem force_double {a d w z : V m} (ad : a≠d) (wz : w≠z)
    (hole : a∈holes G w) (noPair : a∉pairOwners G w z) :
    ∃ π, G.leaf π (doubleCol d w z)=G.main a w := by
  classical
  obtain ⟨π,ia,id⟩ := perm_two ad wz
  let p := doubleCol d w z
  have lg : Legal p := legal_double wz
  have valid := G.correct π p lg
  have dest : π (G.ans (G.leaf π p))=w ∨ π (G.ans (G.leaf π p))=z := by
    simpa only [p,doubleCol,mem_insert,mem_singleton] using valid.2
  have oa : G.ans (G.leaf π p)=a := by
    rcases dest with toW | toZ
    · exact π.injective (toW.trans ia.symm)
    · exact False.elim ((mem_erase.mp valid.1).1 (π.injective (toZ.trans id.symm)))
  refine ⟨π,?_⟩
  change G.leaf π p=G.main a w
  rw [←ia]
  apply G.normal lg oa
  intro extra
  have here := seen_here G (π:=π) lg
  rw [oa,ia] at here
  have sub : seen G (G.leaf π p) ⊆ {w,z} := support_sub G lg rfl
  by_cases inside : z ∈ seen G (G.leaf π p)
  · have eq : seen G (G.leaf π p)={w,z} :=
      Subset.antisymm sub (insert_subset here (singleton_subset_iff.mpr inside))
    apply noPair
    exact mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨_,extra,eq⟩⟩
  · have eq : seen G (G.leaf π p)={w} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr here)
      intro u hu
      rcases mem_insert.mp (sub hu) with eq | hz
      · exact mem_singleton.mpr eq
      · exact False.elim (inside ((mem_singleton.mp hz) ▸ hu))
    exact (mem_filter.mp hole).2 (mem_image.mpr ⟨_,extra,eq⟩)

theorem crossing_holes (hm : 3 ≤ m) {w z a b : V m} (wz : w≠z)
    (aw : a∈holes G w \ pairOwners G w z) (bz : b∈holes G z \ pairOwners G w z) :
    a=b := by
  classical
  by_contra ab
  have count : ({a,b} : Finset (V m)).card < (univ : Finset (V m)).card := by
    simp [ab,hm]; omega
  obtain ⟨d,_,out⟩ := exists_mem_notMem_of_card_lt_card count
  have ad : a≠d := fun h => out (h ▸ (mem_insert_self a {b}))
  have bd : b≠d := fun h => out (h ▸ (mem_insert_of_mem (mem_singleton_self b) : b∈({a,b}:Finset _)))
  obtain ⟨π,hπ⟩ := force_double G ad wz (mem_sdiff.mp aw).1 (mem_sdiff.mp aw).2
  have switch : pairOwners G z w=pairOwners G w z := by simp [pairOwners,pair_comm]
  obtain ⟨σ,hσ⟩ := force_double G bd (Ne.symm wz) (mem_sdiff.mp bz).1 (by rw [switch]; exact (mem_sdiff.mp bz).2)
  have col : doubleCol d z w=doubleCol d w z := by simp [doubleCol,pair_comm]
  rw [col] at hσ
  obtain ⟨ρ,ra,rb⟩ := perm_two ab wz
  have one := rigid_fiber G (mem_sdiff.mp aw).1 (legal_double wz) hπ ρ ra
  have two := rigid_fiber G (mem_sdiff.mp bz).1 (legal_double wz) hσ ρ rb
  exact ab ((G.ans_main a w).symm.trans ((congrArg G.ans (one.symm.trans two)).trans (G.ans_main b z)))

theorem min_holes (hm : 3 ≤ m) {w z : V m} (wz : w≠z) :
    min (holes G w).card (holes G z).card ≤ (pairOwners G w z).card+1 := by
  classical
  by_contra! h
  have left := (lt_min_iff.mp h).1
  have right := (lt_min_iff.mp h).2
  have rem (S : Finset (V m)) : S.card ≤ (S \ pairOwners G w z).card + (pairOwners G w z).card := by
    have split := card_sdiff_add_card_inter S (pairOwners G w z)
    have cap := card_le_card (inter_subset_right (s₁:=S) (s₂:=pairOwners G w z))
    omega
  have rw' := rem (holes G w)
  have rz' := rem (holes G z)
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < (holes G w \ pairOwners G w z).card by omega)
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (holes G z \ pairOwners G w z).card by omega)
  exact ne ((crossing_holes G hm wz ha hc).trans (crossing_holes G hm wz hb hc).symm)
end MatchingRectangleFloor.PairProfiles.Game
namespace MatchingRectangleFloor.PairProfiles.Game
open Finset
open ThreeRestriction (seen support_sub)
variable {m : ℕ} {L : Type} [Fintype L] [DecidableEq L] (G : Game m L)

theorem omitted_answer {j d w z : V m} (wz : w≠z) (π : Equiv.Perm (V m))
    (img : π j=z) (om : π d=w) : G.ans (G.leaf π (doubleCol d w z))=j := by
  have ok := G.correct π _ (legal_double (d:=d) wz)
  rcases mem_insert.mp ok.2 with dest | dest
  · exact False.elim ((mem_erase.mp ok.1).1 (π.injective (dest.trans om.symm)))
  · exact π.injective ((mem_singleton.mp dest).trans img.symm)

noncomputable def available (j w z : V m) :=
  (G.extra j).filter (fun l => seen G l={z} ∨ seen G l={w,z})

/-- Each eligible omitted input needs a different label at j for the same image z. -/
theorem omitted_injection (j : V m) {w z : V m} (wz : w≠z) :
    ((holes G w \ pairOwners G w z).erase j).card ≤ (available G j w z).card+1 := by
  classical
  let E := (holes G w \ pairOwners G w z).erase j
  let U := available G j w z
  let B := insert (G.main j z) U
  have away (d : E) : j≠d.val := Ne.symm (mem_erase.mp d.property).1
  have inc (d : E) : d.val∈holes G w \ pairOwners G w z := (mem_erase.mp d.property).2
  have pick (d : E) : ∃ π : Equiv.Perm (V m), π j=z ∧ π d.val=w := perm_two (away d) (Ne.symm wz)
  choose π atJ atD using pick
  let l (d : E) := G.leaf (π d) (doubleCol d.val w z)
  have out (d : E) : G.ans (l d)=j := omitted_answer G wz (π d) (atJ d) (atD d)
  have paid (d : E) : l d∈B := by
    by_cases extra : l d∈G.extra j
    · apply mem_insert_of_mem
      apply mem_filter.mpr
      refine ⟨extra,?_⟩
      have sub : seen G (l d)⊆{w,z} := support_sub G (legal_double (d:=d.val) wz) rfl
      have inside := seen_here G (π:=π d) (legal_double (d:=d.val) wz)
      change π d (G.ans (l d)) ∈ seen G (l d) at inside
      rw [out d,atJ d] at inside
      by_cases hw : w∈seen G (l d)
      · exact Or.inr (Subset.antisymm sub (insert_subset hw (singleton_subset_iff.mpr inside)))
      · apply Or.inl
        apply Subset.antisymm _ (singleton_subset_iff.mpr inside)
        intro t ht
        rcases mem_insert.mp (sub ht) with eq | hz
        · exact False.elim (hw (eq ▸ ht))
        · exact hz
    · apply mem_insert.mpr
      left
      have ordinary := G.normal (legal_double (d:=d.val) wz) (out d) extra
      rwa [atJ d] at ordinary
  have inj : Function.Injective l := by
    intro d e same
    by_contra de
    have ne : d.val≠e.val := fun eq => de (Subtype.ext eq)
    obtain ⟨σ,main⟩ := force_double G ne wz (mem_sdiff.mp (inc d)).1 (mem_sdiff.mp (inc d)).2
    have atOther := rigid_fiber G (mem_sdiff.mp (inc d)).1 (legal_double wz) main (π d) (atD d)
    have crossed := G.rect (π d) (π e) (doubleCol d.val w z) (doubleCol e.val w z)
      (legal_double wz) (legal_double wz) same
    have sameAns := congrArg G.ans (crossed.symm.trans atOther)
    change G.ans (l d) = G.ans (G.main d.val w) at sameAns
    rw [out d,G.ans_main] at sameAns
    exact away d sameAns
  have sizes := Fintype.card_le_of_injective (fun d : E => (⟨l d,paid d⟩ : B))
    (fun d e eq => inj (congrArg Subtype.val eq))
  have bound : E.card≤B.card := by simpa using sizes
  exact bound.trans (card_insert_le _ _)
end MatchingRectangleFloor.PairProfiles.Game
namespace MatchingRectangleFloor.PairProfiles.Game
open Finset
variable {m : ℕ} {L : Type} [Fintype L] [DecidableEq L] (G : Game m L)
noncomputable def shapeOwners (R : Finset (V m)) := (univ : Finset (V m)).filter (fun j => R∈shapes G j)

theorem avoid_empty (hm : 3 ≤ m) {w z : V m} (wz : w≠z)
    (many : 2 ≤ (holes G w).card) (some : 1 ≤ (holes G z).card) :
    1 ≤ (pairOwners G w z).card := by
  classical
  by_contra! empty
  have eq : pairOwners G w z=∅ := card_eq_zero.mp (by omega)
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp many
  obtain ⟨c,hc⟩ := card_pos.mp some
  have unique (j : V m) (hj : j∈holes G w) : j=c :=
    crossing_holes G hm wz (by simpa only [eq,sdiff_empty] using hj)
      (by simpa only [eq,sdiff_empty] using hc)
  exact ne ((unique a ha).trans (unique b hb).symm)

theorem paid_two_shapes (w v : V m) (wv : w ≠ v) :
    (∑ z, (shapeOwners G {z}).card) + (∑ z ∈ univ.erase w, (pairOwners G w z).card) +
       (∑ z ∈ (univ.erase w).erase v, (pairOwners G v z).card) ≤ ∑ j, (shapes G j).card := by
  classical
  let A := (univ : Finset (V m)).image (fun z => ({z} : Finset (V m)))
  let star := fun (a : V m) (S : Finset (V m)) => S.image (fun z => ({a,z} : Finset (V m)))
  let B := star w (univ.erase w)
  let C := star v ((univ.erase w).erase v)
  let cost (R : Finset (V m)) := (shapeOwners G R).card
  have one : (∑ z, cost {z})=∑ R ∈ A, cost R := by
    symm
    apply sum_image
    intro a _ b _ eq
    simpa only [singleton_inj] using eq
  have star_sum (a : V m) (S : Finset (V m)) (out : a∉S) :
      (∑ z∈S,(pairOwners G a z).card) = ∑ R∈star a S,cost R := by
    change (∑ z∈S,cost {a,z})=_
    symm
    apply sum_image
    intro x hx y _ eq
    change ({a,x} : Finset (V m)) = {a,y} at eq
    have mem : x∈({a,y}:Finset (V m)) := by
      rw [←eq]
      exact mem_insert_of_mem (mem_singleton_self x)
    rcases mem_insert.mp mem with h | h
    · exact False.elim (out (h ▸ hx))
    · exact mem_singleton.mp h
  have dis_one (a : V m) (S : Finset (V m)) (out : a∉S) : Disjoint A (star a S) := by
    apply disjoint_left.mpr
    intro R hr hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    obtain ⟨b,hb,eq⟩ := mem_image.mp hs
    have ne : a≠b := fun h => out (h.symm ▸ hb)
    have cap := congrArg Finset.card eq
    simpa [ne] using cap
  have dis_BC : Disjoint B C := disjoint_left.mpr (by
    intro R hr hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    obtain ⟨b,hb,eq⟩ := mem_image.mp hs
    change ({v,b} : Finset (V m)) = {w,i} at eq
    have inside : w∈({v,b}:Finset (V m)) := by
      rw [eq]
      exact mem_insert_self w {i}
    rcases mem_insert.mp inside with eq' | eq'
    · exact wv eq'
    · exact (mem_erase.mp (mem_erase.mp hb).2).1 (mem_singleton.mp eq').symm)
  have dB : Disjoint A B := dis_one _ _ (notMem_erase _ _)
  have dC : Disjoint A C := dis_one _ _ (notMem_erase _ _)
  have dBC : Disjoint (A ∪ B) C := disjoint_union_left.mpr ⟨dC,dis_BC⟩
  change (∑ z,cost {z}) + _ + _ ≤ _
  rw [one,star_sum w _ (notMem_erase _ _),star_sum v _ (notMem_erase _ _)]
  change (∑ R∈A,cost R)+(∑ R∈B,cost R)+(∑ R∈C,cost R)≤_
  rw [←sum_union dB,←sum_union dBC]
  calc (∑ R∈(A∪B)∪C,cost R) ≤ ∑ R : Finset (V m),cost R :=
         sum_le_univ_sum_of_nonneg (fun R => Nat.zero_le _)
       _ = ∑ j,(shapes G j).card := by
         simp only [cost,shapeOwners,card_filter]
         rw [sum_comm]
         apply sum_congr rfl
         intro j _
         simp

theorem distinct_sharp (G : Game m L) (hm : 3 ≤ m) : 2*(m*m) ≤ m*m + (∑ j, (shapes G j).card) + m + 1 := by
  classical
  let h (z : V m) := (holes G z).card
  let p (w z : V m) := (pairOwners G w z).card
  have pos : 0 < m := by omega
  obtain ⟨w,_,hw⟩ := exists_max_image (univ : Finset (V m)) h ⟨⟨0,pos⟩,mem_univ _⟩
  have nonempty : (univ.erase w).Nonempty := card_pos.mp (by simp; omega)
  obtain ⟨v,hv,top⟩ := exists_max_image (univ.erase w) h nonempty
  have wv : w ≠ v := Ne.symm (mem_erase.mp hv).1
  have bound := paid_two_shapes G w v wv
  change (∑ z, (shapeOwners G {z}).card)+(∑ z∈univ.erase w,p w z)+
    (∑ z∈(univ.erase w).erase v,p v z)≤_ at bound
  have gap (z : V m) : (shapeOwners G {z}).card+h z=m := by
    have dual : holes G z=(shapeOwners G {z})ᶜ := by ext j; simp [holes,shapeOwners]
    change _+(holes G z).card=_
    rw [dual,card_compl,Fintype.card_fin]
    have le := card_le_univ (shapeOwners G {z}); simp only [Fintype.card_fin] at le; omega
  have mass := sum_congr (s₁:=(univ:Finset (V m))) rfl (fun z _ => gap z)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at mass
  have part := card_eq_sum_card_fiberwise (f:=G.ans) (s:=(univ:Finset L))
    (t:=(univ:Finset (V m))) (fun l _ => mem_univ (G.ans l))
  have labels : Fintype.card L=m*m+∑ j : V m,(G.extra j).card := by
    change (univ:Finset L).card=_
    rw [part]
    change (∑ j : V m,(G.fiber j).card)=_
    simp only [G.fiber_card,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  by_cases small : h w ≤ 1
  · have total : (∑ z,h z)≤∑ _z : V m, 1 := sum_le_sum (fun z hz => (hw z hz).trans small)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one] at total
    omega
  · have lim (z : V m) (hz : z∈(univ.erase w).erase v) : h z ≤ p w z + p v z := by
      have zw := (mem_erase.mp (mem_erase.mp hz).2).1
      have zv := (mem_erase.mp hz).1
      have mx := min_holes G hm (Ne.symm zw)
      have second := min_holes G hm (Ne.symm zv)
      rw [min_eq_right (hw z (mem_univ _))] at mx
      rw [min_eq_right (top z (mem_erase.mp hz).2)] at second
      change h z ≤ p w z+1 at mx
      change h z ≤ p v z+1 at second
      by_cases one : h z=1
      · have enough : 2≤(holes G w).card := by change 2≤h w; omega
        have nonz : 1≤(holes G z).card := by change 1≤h z; omega
        have pay : 1≤p w z := avoid_empty G hm (Ne.symm zw) enough nonz
        omega
      · omega
    have rem := sum_le_sum lim
    simp only [sum_add_distrib] at rem
    have costs := sum_erase_add (univ.erase w) (p w) hv
    have step := sum_erase_add (univ.erase w) h hv
    have first := sum_erase_add univ h (mem_univ w)
    have maxsize : h w ≤ m := by simpa [h] using (card_le_univ (holes G w))
    have vbound := min_holes G hm wv
    rw [min_eq_right (hw v (mem_univ _))] at vbound
    change h v≤p w v+1 at vbound
    omega
end MatchingRectangleFloor.PairProfiles.Game
namespace MatchingRectangleFloor.PairProfiles.Game
open Finset
open ThreeRestriction (seen)
variable {m : ℕ} {L : Type} [Fintype L] [DecidableEq L] (G : Game m L)

theorem strict_min (hm : 3 ≤ m) {w z : V m} (wz : w≠z)
    (smaller : (holes G z).card < (holes G w).card) :
    (holes G z).card ≤ (pairOwners G w z).card := by
  classical
  by_contra! h
  have rem (S : Finset (V m)) : S.card ≤ (S \ pairOwners G w z).card + (pairOwners G w z).card := by
    have split := card_sdiff_add_card_inter S (pairOwners G w z)
    have cap := card_le_card (inter_subset_right (s₁:=S) (s₂:=pairOwners G w z))
    omega
  have lw := rem (holes G w)
  have lz := rem (holes G z)
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < (holes G w \ pairOwners G w z).card by omega)
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (holes G z \ pairOwners G w z).card by omega)
  exact ne ((crossing_holes G hm wz ha hc).trans (crossing_holes G hm wz hb hc).symm)

theorem full_star (hm : 4 ≤ m) {w z : V m} (wz : w≠z) (full : (holes G w).card=m)
    (unique : ∀ j, Set.InjOn (seen G) (G.extra j : Set L)) :
    1 ≤ (pairOwners G w z).card := by
  classical
  by_contra! low
  have he : holes G w=univ := Finset.eq_of_subset_of_card_le (subset_univ _)
    (by simp only [card_univ,Fintype.card_fin,full]; exact le_rfl)
  have pe : pairOwners G w z=∅ := card_eq_zero.mp (by omega)
  let j : V m := ⟨0,by omega⟩
  have force := omitted_injection G j wz
  rw [he,pe,sdiff_empty] at force
  have atmost : (available G j w z).card≤1 := by
    apply card_le_one.mpr
    intro a ha b hb
    have singleton (x : L) (hx : x∈available G j w z) : seen G x={z} := by
      obtain ⟨ex,hs | hp⟩ := mem_filter.mp hx
      · exact hs
      · have owner : j∈pairOwners G w z := mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨x,ex,hp⟩⟩
        simp [pe] at owner
    exact unique j (mem_filter.mp ha).1 (mem_filter.mp hb).1 ((singleton a ha).trans (singleton b hb).symm)
  have er : (univ.erase j).card=m-1 := by simp
  omega
end MatchingRectangleFloor.PairProfiles.Game
namespace MatchingRectangleFloor.PairProfiles.Game
open Finset
open ThreeRestriction (seen)
variable {m : ℕ} {L : Type} [Fintype L] [DecidableEq L]

theorem twice_square (G : Game m L) (hm : 4 ≤ m) : 2*(m*m) ≤ Fintype.card L+m := by
  classical
  let h (z : V m) := (holes G z).card
  let p (w z : V m) := (pairOwners G w z).card
  have budget0 : (∑ j, (shapes G j).card) ≤ ∑ j, (G.extra j).card :=
    sum_le_sum (fun _ _ => card_image_le)
  have part := card_eq_sum_card_fiberwise (f:=G.ans) (s:=(univ:Finset L))
    (t:=(univ:Finset (V m))) (fun l _ => mem_univ (G.ans l))
  have labels : Fintype.card L=m*m+∑ j : V m,(G.extra j).card := by
    change (univ:Finset L).card=_
    rw [part]
    change (∑ j : V m,(G.fiber j).card)=_
    simp only [G.fiber_card,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  have three : 3 ≤ m := by omega
  have weak := distinct_sharp G three
  by_cases unique : ∀ j, Set.InjOn (seen G) (G.extra j : Set L)
  case neg =>
    push_neg at unique
    obtain ⟨j,hj⟩ := unique
    have strict : (shapes G j).card<(G.extra j).card := lt_of_le_of_ne card_image_le (fun eq => hj (card_image_iff.mp eq))
    have dif : (∑ j, (shapes G j).card) < ∑ j, (G.extra j).card :=
      sum_lt_sum (fun _ _ => card_image_le) ⟨j,mem_univ _,strict⟩
    omega
  have pos : 0 < m := by omega
  obtain ⟨w,_,hw⟩ := exists_max_image (univ:Finset (V m)) h ⟨⟨0,pos⟩,mem_univ _⟩
  have nonempty : (univ.erase w).Nonempty := card_pos.mp (by simp; omega)
  obtain ⟨v,hv,top⟩ := exists_max_image (univ.erase w) h nonempty
  have wv : w≠v := Ne.symm (mem_erase.mp hv).1
  have bound := paid_two_shapes G w v wv
  change (∑ z,(shapeOwners G {z}).card)+(∑ z∈univ.erase w,p w z)+
    (∑ z∈(univ.erase w).erase v,p v z)≤_ at bound
  have gap (z : V m) : (shapeOwners G {z}).card+h z=m := by
    have dual : holes G z=(shapeOwners G {z})ᶜ := by ext j; simp [holes,shapeOwners]
    change _+(holes G z).card=_
    rw [dual,card_compl,Fintype.card_fin]
    have le := card_le_univ (shapeOwners G {z}); simp only [Fintype.card_fin] at le; omega
  have mass := sum_congr (s₁:=(univ:Finset (V m))) rfl (fun z _ => gap z)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at mass
  have cap : h w ≤ m := by simpa [h] using (card_le_univ (holes G w))
  by_cases small : h w ≤ 1
  · have total : (∑ z,h z)≤∑ _z : V m, 1 := sum_le_sum (fun z hz => (hw z hz).trans small)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one] at total
    omega
  have lim (z : V m) (hz : z∈(univ.erase w).erase v) : h z ≤ p w z + p v z := by
    have zw := (mem_erase.mp (mem_erase.mp hz).2).1
    have zv := (mem_erase.mp hz).1
    have mx := min_holes G three (Ne.symm zw)
    have second := min_holes G three (Ne.symm zv)
    rw [min_eq_right (hw z (mem_univ _))] at mx
    rw [min_eq_right (top z (mem_erase.mp hz).2)] at second
    change h z≤p w z+1 at mx
    change h z≤p v z+1 at second
    by_cases one : h z=1
    · have enough : 2≤(holes G w).card := by change 2≤h w; omega
      have nonz : 1≤(holes G z).card := by change 1≤h z; omega
      have pay : 1≤p w z := avoid_empty G three (Ne.symm zw) enough nonz
      omega
    · omega
  have rem := sum_le_sum lim
  simp only [sum_add_distrib] at rem
  have costs := sum_erase_add (univ.erase w) (p w) hv
  have step := sum_erase_add (univ.erase w) h hv
  have first := sum_erase_add univ h (mem_univ w)
  have vbound := min_holes G three wv
  rw [min_eq_right (hw v (mem_univ _))] at vbound
  change h v≤p w v+1 at vbound
  by_cases fullW : h w=m
  swap
  · omega
  by_cases lowV : h v<h w
  · have paidV : h v≤p w v := strict_min G three wv lowV
    omega
  have eqV : h v=m := by have := hw v (mem_univ _); omega
  have sizeT : ((univ.erase w).erase v).card = m-2 := by simp [Ne.symm wv]; omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0<((univ.erase w).erase v).card by omega)
  have zw := (mem_erase.mp (mem_erase.mp hz).2).1
  have zv := (mem_erase.mp hz).1
  have spare : h z < p w z + p v z := by
    by_cases lo : h z < m
    · have left : h z≤p w z := strict_min G three (Ne.symm zw) (by change h z<h w; omega)
      have right : h z≤p v z := strict_min G three (Ne.symm zv) (by change h z<h v; omega)
      have nonzero : 1≤p w z := full_star G hm (Ne.symm zw) fullW unique
      omega
    · have x := min_holes G three (Ne.symm zw)
      have y := min_holes G three (Ne.symm zv)
      rw [min_eq_right (hw z (mem_univ _))] at x
      rw [min_eq_right (top z (mem_erase.mp hz).2)] at y
      change h z≤p w z+1 at x
      change h z≤p v z+1 at y
      omega
  have strict := sum_lt_sum lim ⟨z,hz,spare⟩
  simp only [sum_add_distrib] at strict
  omega
end MatchingRectangleFloor.PairProfiles.Game
