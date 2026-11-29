import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_32577

private def candidates (n : Nat) := (List.finRange n).flatMap (fun i =>
    ((List.finRange n).filter (fun j => decide (i < j))).map (fun j => (i,j)))
private def ends {n : Nat} (e : Fin n × Fin n) : Finset (Fin n) := {e.1,e.2}
private def positiveRows {n : Nat} (pos : List (Finset (Fin n))) :
    List ((Finset (Fin n) × Finset (Fin n)) × Bool) :=
  pos.map (fun R => ((R,∅),true))
private abbrev lists {n : Nat} (S : Finset (Fin n × Fin n))
    (t : (Finset (Fin n) × Finset (Fin n)) × Bool) :=
  Disjoint t.1.1 t.1.2 ∧ ∀ e ∈ S, ends e ⊆ t.1.1 ∨ ends e ⊆ t.1.2
private theorem sortedEnds {n : Nat} {e : Fin n × Fin n} (he : e ∈ candidates n) :
    e.1 < e.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp he
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  exact of_decide_eq_true (List.mem_filter.mp hj).2
private theorem crowded {n : Nat} {S : Finset (Fin n × Fin n)} {R : Finset (Fin n)}
    (hs : ∀ e ∈ S, e ∈ candidates n) (hc : 2 ≤ S.card) (hr : R.card ≤ 3)
    (hd : ∀ e ∈ S, ∀ f ∈ S, e ≠ f → Disjoint (ends e) (ends f)) :
    ¬ lists S ((R,∅),true) := by
  intro h
  have sub (e) (he : e ∈ S) : ends e ⊆ R := by
    rcases h.2 e he with hR | hE
    · exact hR
    · have hmem : e.1 ∈ ends e := by simp [ends]
      exact False.elim (Finset.notMem_empty _ (hE hmem))
  have ch (e) (he : e ∈ S) : (ends e).card = 2 :=
    Finset.card_pair (ne_of_lt (sortedEnds (hs e he)))
  have hle : S.card ≤ 1 := Finset.card_le_one.mpr (by
    intro e he f hf
    by_contra hne
    have hu := Finset.card_le_card (Finset.union_subset (sub e he) (sub f hf))
    rw [Finset.card_union_of_disjoint (hd e he f hf hne), ch e he, ch f hf] at hu
    omega)
  omega

private theorem balance {n : Nat} (hard : List (Finset (Fin n) × Finset (Fin n)))
    (pos : List (Finset (Fin n))) (small : ∀ R ∈ pos, R.card ≤ 3)
    (S : Finset (Fin n × Fin n))
    (hS : S ⊆ (candidates n).toFinset.filter (fun e =>
      ∀ z ∈ hard, ¬(ends e ⊆ z.1) ∧ ¬(ends e ⊆ z.2)))
    (hc : 2 ≤ S.card) (hd : ∀ e ∈ S, ∀ f ∈ S, e ≠ f → Disjoint (ends e) (ends f)) :
    ((positiveRows pos).filter (fun t => t.2 && decide (lists S t))).length =
      ((positiveRows pos).filter (fun t => !t.2 && decide (lists S t))).length := by
  classical
  have hs (e) (he : e ∈ S) : e ∈ candidates n :=
    List.mem_toFinset.mp (Finset.mem_filter.mp (hS he)).1
  have zl : (positiveRows pos).filter (fun t => t.2 && decide (lists S t)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro t ht
    obtain ⟨R,hR,rfl⟩ := List.mem_map.mp ht
    simp [crowded hs hc (small R hR) hd]
  have zr : (positiveRows pos).filter (fun t => !t.2 && decide (lists S t)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro t ht
    obtain ⟨R,_,rfl⟩ := List.mem_map.mp ht
    simp
  rw [zl,zr]

private theorem uniformOptimizer (h : (let header := fun j : Nat => List.replicate j true ++ [false]
let fast := fun f : List Bool → List Bool =>
  ∃ M : Turing.TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f,
    ∀ i, Finite (M.tm.Γ i)
let bits := fun (w z : Nat) => (List.range w).map (fun h => z.testBit h)
let pairs := fun k : Nat => (List.finRange k).flatMap (fun i =>
    ((List.finRange k).filter (fun j => decide (i < j))).map (fun j => (i,j)))
∃ (search : List Bool → List Bool) (d : Nat), fast search ∧
∀ (n : Nat), 2 ≤ n →
  ∀ (hard : List (Finset (Fin n) × Finset (Fin n)))
    (soft : List ((Finset (Fin n) × Finset (Fin n)) × Bool)),
  let m := soft.length
  let ends := fun e : Fin n × Fin n => ({e.1,e.2} : Finset (Fin n))
  let E := (pairs n).toFinset.filter (fun e =>
    ∀ z ∈ hard, ¬(ends e ⊆ z.1) ∧ ¬(ends e ⊆ z.2))
  let lists := fun (S : Finset (Fin n × Fin n)) (t : (Finset (Fin n) × Finset (Fin n)) × Bool) =>
    Disjoint t.1.1 t.1.2 ∧ ∀ e ∈ S, ends e ⊆ t.1.1 ∨ ends e ⊆ t.1.2
  (∀ S ⊆ E, 2 ≤ S.card →
    (∀ e ∈ S, ∀ f ∈ S, e ≠ f → Disjoint (ends e) (ends f)) →
    (soft.filter (fun t => t.2 && decide (lists S t))).length =
      (soft.filter (fun t => !t.2 && decide (lists S t))).length) →
  let Fn := (Fin n → Bool) → (Fin n → Bool) → Bool
  let obs := fun (f : Fn) (R T : Finset (Fin n)) =>
    f (fun i => decide (i ∈ R)) (fun j => decide (j ∈ T))
  let valid := fun f : Fn => (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧ C.size+1 ≤ 2*n ∧
    PEqualNP.Represents.Represents (fun i j : Fin n => decide (i=j)) C ∧
    ∀ x y, f x y = C.eval (List.ofFn x ++ List.ofFn y)) ∧
    ∀ z ∈ hard, obs f z.1 z.2 = false
  let code := fun f : Fn => (pairs n).map (fun e => obs f (ends e) ∅)
  let size := fun f : Fn => ((code f).filter id).length
  let score := fun f : Fn => (soft.filter (fun t => decide (obs f t.1.1 t.1.2 = t.2))).length
  let bank := fun B : Finset (Fin n) => (List.finRange n).map (fun i => decide (i ∈ B))
  let input := header n ++ header hard.length ++ hard.flatMap (fun z => bank z.1 ++ bank z.2) ++
    header m ++ soft.flatMap (fun t => bank t.1.1 ++ bank t.1.2 ++ [t.2])
  ∀ a : Nat, 1 ≤ a →
    let prefixBits := header a ++ input
    let ell := (prefixBits.length+2)^d
    let slots := (List.finRange (n/2+1)).flatMap (fun s =>
      (List.finRange (m+1)).map (fun j => (s,j)))
    let enc := fun word : List Bool => if word.isEmpty then List.replicate ((pairs n).length+1) false
      else true::word
    let belongs := fun (f : Fn) (s : Fin (n/2+1)) (j : Fin (m+1)) =>
      valid f ∧ size f = s.val ∧ score f = j.val
    ∃ words : (Fin ell → Bool) → Fin (n/2+1) → Fin (m+1) → List Bool,
      (∀ tape, search (prefixBits ++ List.ofFn tape) =
        slots.flatMap (fun z => enc (words tape z.1 z.2))) ∧
      (∀ tape s j, words tape s j ≠ [] → ∃ f : Fn, belongs f s j ∧ words tape s j = code f) ∧
      2^a * Nat.card {tape : Fin ell → Bool // ∀ s j, (∃ f : Fn, belongs f s j) →
        words tape s j ≠ []} ≥ (2^a-1)*2^ell)) : (let header := fun j : Nat => List.replicate j true ++ [false]
let fast := fun f : List Bool → List Bool =>
  ∃ M : Turing.TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f,
    ∀ i, Finite (M.tm.Γ i)
let bits := fun (w z : Nat) => (List.range w).map (fun h => z.testBit h)
let pairs := fun k : Nat => (List.finRange k).flatMap (fun i =>
    ((List.finRange k).filter (fun j => decide (i < j))).map (fun j => (i,j)))
∃ (search : List Bool → List Bool) (d : Nat), fast search ∧
∀ (n : Nat), 2 ≤ n →
  ∀ (pos : List (Finset (Fin n))) (hard : List (Finset (Fin n) × Finset (Fin n))),
  (∀ R ∈ pos, R.card ≤ 3) →
  let soft := positiveRows pos
  let m := soft.length
  let ends := fun e : Fin n × Fin n => ({e.1,e.2} : Finset (Fin n))
  let Fn := (Fin n → Bool) → (Fin n → Bool) → Bool
  let obs := fun (f : Fn) (R T : Finset (Fin n)) =>
    f (fun i => decide (i ∈ R)) (fun j => decide (j ∈ T))
  let valid := fun f : Fn => (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧ C.size+1 ≤ 2*n ∧
    PEqualNP.Represents.Represents (fun i j : Fin n => decide (i=j)) C ∧
    ∀ x y, f x y = C.eval (List.ofFn x ++ List.ofFn y)) ∧
    ∀ z ∈ hard, obs f z.1 z.2 = false
  let code := fun f : Fn => (pairs n).map (fun e => obs f (ends e) ∅)
  let size := fun f : Fn => ((code f).filter id).length
  let score := fun f : Fn => (soft.filter (fun t => decide (obs f t.1.1 t.1.2 = t.2))).length
  let bank := fun B : Finset (Fin n) => (List.finRange n).map (fun i => decide (i ∈ B))
  let input := header n ++ header hard.length ++ hard.flatMap (fun z => bank z.1 ++ bank z.2) ++
    header m ++ soft.flatMap (fun t => bank t.1.1 ++ bank t.1.2 ++ [t.2])
  ∀ a : Nat, 1 ≤ a →
    let prefixBits := header a ++ input
    let ell := (prefixBits.length+2)^d
    let slots := (List.finRange (n/2+1)).flatMap (fun s =>
      (List.finRange (m+1)).map (fun j => (s,j)))
    let enc := fun word : List Bool => if word.isEmpty then List.replicate ((pairs n).length+1) false
      else true::word
    let belongs := fun (f : Fn) (s : Fin (n/2+1)) (j : Fin (m+1)) =>
      valid f ∧ size f = s.val ∧ score f = j.val
    ∃ words : (Fin ell → Bool) → Fin (n/2+1) → Fin (m+1) → List Bool,
      (∀ tape, search (prefixBits ++ List.ofFn tape) =
        slots.flatMap (fun z => enc (words tape z.1 z.2))) ∧
      (∀ tape s j, words tape s j ≠ [] → ∃ f : Fn, belongs f s j ∧ words tape s j = code f) ∧
      2^a * Nat.card {tape : Fin ell → Bool // ∀ s j, (∃ f : Fn, belongs f s j) →
        words tape s j ≠ []} ≥ (2^a-1)*2^ell) := by
  obtain ⟨search,d,hfast,hs⟩ := h
  refine ⟨search,d,hfast,?_⟩
  intro n hn pos hard hsmall
  exact hs n hn hard (positiveRows pos) (balance hard pos hsmall)

end PEqualNP.Outside.L_meta_32577
