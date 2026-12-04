import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9755_aux.ProbeColor
abbrev V := Fin 40
abbrev C := Fin 8
abbrev W := BitVec 40
def near (i : V) : W := #[1092950292526,583034796273,583168952305,573511825489,1085502322958,892279068935,1034227156750,827049376006,996413077748,995626842180,1098706075716,1082734355387,1099396752315,617400900507,586661431195,1099473224603,755913218697,738680961784,1097278225486,171299590129,169152344062,116920811257,104004005817,103901818879,1092949769902,1077774479278,250991603710,84844984307,68852119859,1082465956147,296606472005,296521299966,1034151769902,343853217575,1034568974143,69388991537,65496456273,22131220305,33873502193,22062563327][i.val]!
def anchor (i : Fin 7) : V := #[0,1,5,12,29,34,39][i.val]!
def proper (col : V → C) := ∀ a b, (near a).getLsbD b.val = true → col a ≠ col b
abbrev X := BitVec 10
abbrev P := Finset (Fin 10)
def cells (x : X) : P := Finset.univ.filter (fun v => x.getLsbD v.val = true)
def low (v : V) : P := cells (#[50,69,69,69,104,104,104,104,116,116,116,139,139,201,201,201,208,208,276,276,276,387,387,387,402,402,402,523,523,523,548,548,554,554,771,771,773,773,773,773] : Array X)[v.val]!
def tick (v : V) : Fin 10 := (#[0,3,5,7,0,1,2,7,3,7,8,8,9,1,4,9,1,3,0,5,6,3,4,6,0,2,6,5,7,8,4,6,2,4,2,7,1,4,5,6] : Array Fin 10)[v.val]!
def graph (s : P) := (decide (0 ∈ s) && decide (4 ∈ s)) || (decide (0 ∈ s) && decide (5 ∈ s)) || (decide (1 ∈ s) && decide (2 ∈ s)) || (decide (1 ∈ s) && decide (6 ∈ s)) || (decide (2 ∈ s) && decide (3 ∈ s)) || (decide (2 ∈ s) && decide (7 ∈ s)) || (decide (3 ∈ s) && decide (4 ∈ s)) || (decide (3 ∈ s) && decide (8 ∈ s)) || (decide (4 ∈ s) && decide (9 ∈ s)) || (decide (5 ∈ s) && decide (7 ∈ s)) || (decide (5 ∈ s) && decide (8 ∈ s)) || (decide (6 ∈ s) && decide (8 ∈ s)) || (decide (6 ∈ s) && decide (9 ∈ s)) || (decide (7 ∈ s) && decide (9 ∈ s))
def read1 (m s : P) : Bool := decide (∃ v ∈ m, v ∈ s)
def read {k : Nat} (m : Fin k → P) (s : P) (j : Fin k) := read1 (m j) s
def nine (j : Fin 9) : P := cells (#[1,48,68,138,200,400,552,770,772] : Array X)[j.val]!
def decode9 (w : Fin 9 → Bool) : Bool :=
  ([17,33,6,66,12,132,24,264,528,160,288,320,576,640] : List X).any fun e =>
    (List.finRange 9).all fun j => !(read1 (nine j) (cells e)) || w j

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem nine_table : ∀ x : Fin 1024, decode9 (read nine (cells (BitVec.ofNat 10 x.val))) =
    graph (cells (BitVec.ofNat 10 x.val)) := by decide +kernel

theorem flip_witness {m s : P} {v : Fin 10} (h : read1 m s ≠ read1 m (insert v s)) :
    v ∈ m ∧ ∀ u ∈ s, u ∉ m := by
  by_cases b : ∃ u ∈ m, u ∈ s
  · obtain ⟨u,um,us⟩ := b
    have old : ∃ i ∈ m, i ∈ s := ⟨u,um,us⟩
    have hi : ∃ i ∈ m, i ∈ insert v s := ⟨u,um,Finset.mem_insert_of_mem us⟩
    exact (h (by simp [read1,old,hi])).elim
  · have hi : ∃ u ∈ m, u ∈ insert v s := by
      by_contra n
      apply h
      simp [read1,b,n]
    obtain ⟨u,um,us⟩ := hi
    have un : u ∉ s := fun t => b ⟨u,um,t⟩
    have uv := (Finset.mem_insert.mp us).resolve_right un
    exact ⟨uv ▸ um, fun z zs zm => b ⟨z,zm,zs⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem changes : ∀ i : V, graph (low i) ≠ graph (insert (tick i) (low i)) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem incidence : ∀ i j : V, (near i).getLsbD j.val = true →
    tick i ∈ low j ∨ tick j ∈ low i := by decide +kernel
set_option maxHeartbeats 0 in
theorem anchors : ∀ i j : Fin 7, i ≠ j → (near (anchor i)).getLsbD (anchor j).val = true := by decide +kernel

theorem color_of_decoder (m : C → P) (d : (C → Bool) → Bool)
    (matches : ∀ s, d (read m s) = graph s) : ∃ col : V → C, proper col := by
  classical
  have someJ (i : V) : ∃ j, read m (low i) j ≠ read m (insert (tick i) (low i)) j := by
    by_contra! h
    apply changes i
    rw [← matches,← matches]
    exact congrArg d (funext h)
  choose col hcol using someJ
  refine ⟨col,?_⟩
  intro i j ij eq
  have hi := flip_witness (hcol i)
  have hj := flip_witness (hcol j)
  rcases incidence i j ij with t | t
  · exact hj.2 _ t (eq ▸ hi.1)
  · exact hi.2 _ t (eq.symm ▸ hj.1)

theorem order_anchors (col : V → C) (pr : proper col) :
    ∃ c : V → C, proper c ∧ ∀ j : Fin 7, c (anchor j) = j.succ := by
  classical
  let a : Fin 7 → C := fun j => col (anchor j)
  have ia : Function.Injective a := by
    intro i j h
    by_contra neq
    exact (pr _ _ (anchors i j neq)) h
  have missing : ∃ u : C, ∀ j, a j ≠ u := by
    by_contra! no
    have sur : Function.Surjective a := no
    have hc := Fintype.card_le_of_surjective a sur
    norm_num at hc
  obtain ⟨u,miss⟩ := missing
  let ord : C → C := Fin.cases u a
  have inj : Function.Injective ord := by
    intro i j h
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ t => exact (miss t (by simpa [ord] using h.symm)).elim
    | succ k =>
      cases j using Fin.cases with
      | zero => exact (miss k (by simpa [ord] using h)).elim
      | succ t => exact congrArg Fin.succ (ia (by simpa [ord] using h))
  let p := Equiv.ofBijective ord ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  refine ⟨fun i => p.symm (col i), ?_, ?_⟩
  · intro i j h eq
    exact pr i j h (p.symm.injective eq)
  · intro j
    apply p.injective
    simp [p,ord,a]

theorem decoder_obstruction
    (checked : ∀ col, proper col → (∀ j : Fin 7, col (anchor j) = j.succ) → False)
    (m : C → P) (d : (C → Bool) → Bool) : ¬ ∀ s, d (read m s) = graph s := by
  intro matches
  obtain ⟨col,pr⟩ := color_of_decoder m d matches
  obtain ⟨c,pc,norm⟩ := order_anchors col pr
  exact checked c pc norm
end PEqualNP.Outside.L_meta_9755_aux.ProbeColor
