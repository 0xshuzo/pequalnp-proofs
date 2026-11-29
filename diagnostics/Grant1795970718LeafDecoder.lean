import PEqualNP.Outside.L_meta_32581

namespace PEqualNP.Outside.L_meta_33669.LeafOracle

private theorem chooseFiber {T : Type} [Finite T] (p : T → Prop) (t : Nat)
    (h : Nat.card {x // p x} = t.factorial) : ∃ x, p x := by
  classical
  by_contra he
  haveI : IsEmpty {x // p x} := ⟨fun x => he ⟨x.val,x.property⟩⟩
  letI := Fintype.ofFinite {x // p x}
  have z : Nat.card {x // p x} = 0 := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_eq_zero
  exact Nat.factorial_ne_zero t (h.symm.trans z)

theorem forcedSizedDecoder :
let header := fun j : Nat => List.replicate j true ++ [false]
let fast := fun f : List Bool → List Bool =>
  ∃ M : Turing.TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f,
    ∀ i, Finite (M.tm.Γ i)

let bits := fun (w z : Nat) => (List.range w).map (fun h => z.testBit h)
let pairs := fun k : Nat => (List.finRange k).flatMap (fun i =>
    ((List.finRange k).filter (fun j => decide (i < j))).map (fun j => (i,j)))
let graph := fun (k : Nat) (G : Fin k → Fin k → Bool) =>
  header k ++ (pairs k).map (fun z => G z.1 z.2)
let perfect := fun (k : Nat) (G : Fin k → Fin k → Bool) (P : Equiv.Perm (Fin k)) =>
  Function.Involutive P ∧ ∀ i, P i ≠ i ∧ G (min i (P i)) (max i (P i)) = true

∃ write decode : List Bool → List Bool, fast write ∧ fast decode ∧
∀ (n : Nat), 2 ≤ n →
∀ (forced forbidden : List (Fin n × Fin n)) (hard : List (Finset (Fin n) × Finset (Fin n))),
  let ends := fun e : Fin n × Fin n => ({e.1,e.2} : Finset (Fin n))
  let pos := forced.map ends
  let neg := hard ++ forbidden.map (fun e => (ends e,∅))
  let Fn := (Fin n → Bool) → (Fin n → Bool) → Bool
  let obs := fun (f : Fn) (R S : Finset (Fin n)) =>
    f (fun i => decide (i ∈ R)) (fun j => decide (j ∈ S))
  let fits := fun f : Fn => (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧ C.size+1 ≤ 2*n ∧
    PEqualNP.Represents.Represents (fun i j : Fin n => decide (i=j)) C ∧
    ∀ x y, f x y = C.eval (List.ofFn x ++ List.ofFn y)) ∧
    (∀ R ∈ pos, obs f R ∅ = true) ∧ (∀ z ∈ neg, obs f z.1 z.2 = false)

  let cells := (List.finRange n).flatMap (fun i =>
    ((List.finRange n).filter (fun j => decide (i < j))).map (fun j => (i,j)))
  let code := fun f : Fn => cells.map (fun z => obs f {z.1,z.2} ∅)
  let bank := fun R : Finset (Fin n) => (List.finRange n).map (fun i => decide (i ∈ R))
  let input := header n ++ header pos.length ++ pos.flatMap bank ++
    header neg.length ++ neg.flatMap (fun z => bank z.1 ++ bank z.2)

  ∀ s : Nat,
    let x := header s ++ input
    let valid := fun f : Fn => fits f ∧ ((code f).filter id).length = s
    ∃ (k : Nat) (G : Fin k → Fin k → Bool), write x = graph k G ∧
      let out := fun P : Equiv.Perm (Fin k) => decode (x ++ (List.finRange k).flatMap
        (fun i => bits (k.log2+1) (P i).val))
      (∀ P, perfect k G P → ∃ f : Fn, valid f ∧ out P = code f) ∧
      (∀ f : Fn, valid f → ∃ P : Equiv.Perm (Fin k), perfect k G P ∧ out P = code f) := by
  intro header fast bits pairs graph perfect
  obtain ⟨w,c,d,r,hw,hc,hd,hr,forward,reverse⟩ := PEqualNP.Outside.L_meta_32581
  refine ⟨w,d,hw,hd,?_⟩
  intro n hn positives negatives hard ends pos neg Fn obs fits cells code bank input s x valid
  have h2 (R : Finset (Fin n)) (hr : R ∈ pos) : R.card ≤ 2 := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    change (insert e.1 {e.2} : Finset (Fin n)).card ≤ 2
    by_cases eq : e.1 = e.2
    · simp [eq]
    · simp [eq]
  have noThree (i : Fin n) :
      (pos.toFinset.filter (fun R => R.card = 3 ∧ i ∈ R)).card ≤ 2 := by
    have empty : pos.toFinset.filter (fun R => R.card = 3 ∧ i ∈ R) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro R hr
      have h := h2 R (List.mem_toFinset.mp hr)
      intro bad
      have := bad.1
      omega
    simp [empty]
  obtain ⟨k,t,G,ht,hgraph,hcopies,hdecode,hfib,hnum⟩ := forward n hn pos neg
    (fun R hr => Nat.le_trans (h2 R hr) (by decide)) noThree s
  refine ⟨k,G,hgraph,hdecode,?_⟩
  intro f hf
  exact chooseFiber _ t (hfib f hf)

end PEqualNP.Outside.L_meta_33669.LeafOracle
