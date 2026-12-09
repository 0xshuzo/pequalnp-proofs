import Mathlib

-- Adapted from lizthegrey’s accepted 9-by-26 ring separator proof in L_lib_28723.

namespace RingWeightedSeven

abbrev Cl := Finset (ℕ × Bool)
abbrev Rows := Finset (Fin 180)

def graph := (List.range (9*20)).map fun (v : ℕ) =>
  ((v / 20) * 20 + (v % 20 + 1) % 20) ::
    ((if (v % 20) % 2 = 0 ∧ v / 20 + 1 < 9 then [v + 20] else []) ++
     (if (v % 20) % 2 = 1 ∧ 1 ≤ v / 20 then [v - 20] else []))

def tail (i : Fin 180) : Finset ℕ := (graph.getD i []).toFinset
def supp (i : Fin 180) : Finset ℕ := insert (i:ℕ) (tail i)
def units (a : ℕ → Bool) := a 0 = true ∧ a 10 = false
def rowOK (a : ℕ → Bool) (i : Fin 180) := ∃ y ∈ tail i, a y = a i
def models (a : ℕ → Bool) (S : Rows) := units a ∧ ∀ i ∈ S, rowOK a i
def satCl (a : ℕ → Bool) (C : Cl) := ∃ p ∈ C, a p.1 = p.2
def entails (S : Rows) (C : Cl) := ∀ a, models a S → satCl a C
def cellWeight : ℕ → ℕ
  | 24 => 1
  | 34 => 1
  | 42 => 7
  | 46 => 7
  | 52 => 7
  | 56 => 7
  | 67 => 2
  | 77 => 2
  | 84 => 7
  | 87 => 5
  | 88 => 5
  | 94 => 7
  | 97 => 5
  | 98 => 5
  | 104 => 5
  | 114 => 5
  | 121 => 2
  | 122 => 5
  | 124 => 5
  | 131 => 2
  | 132 => 5
  | 134 => 5
  | 141 => 5
  | 144 => 3
  | 148 => 2
  | 151 => 5
  | 154 => 3
  | 158 => 2
  | _ => 0

def weight (i : Fin 180) := cellWeight i.val
def mass (S : Rows) := ∑ i ∈ S, weight i

theorem mass_sub {S T : Rows} (h : S ⊆ T) : mass S ≤ mass T :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Nat.zero_le _

theorem mass_union (S T : Rows) : mass (S ∪ T) ≤ mass S + mass T := by
  have hu := Finset.sum_union_inter (s₁:=S) (s₂:=T) (f:=weight)
  unfold mass
  omega

set_option maxRecDepth 30000 in
theorem weight_bound : ∀ i : Fin 180, weight i ≤ 7 := by decide

def small (C : Cl) := ∃ S : Rows, mass S ≤ 31 ∧ entails S C

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sourceModel (S : Rows) (hs : mass S ≤ 31) : ∃ a, models a S := by
  let holes : Rows := Finset.univ.filter (fun i : Fin 180 => i.val/20 < 5 ∧ i.val%2=0)
  have hsize : mass holes = 54 := by decide
  obtain ⟨d,hd,hds⟩ : ∃ d ∈ holes, d ∉ S := by
    by_contra! h
    have := mass_sub (S:=holes) (T:=S) (fun i hi => h i hi)
    omega
  let coloring (e : Fin 180) (x : ℕ) : Bool :=
    let spin := e.val%20 < 10
    let j := if spin then (x%20+10)%20 else x%20
    let limit := if spin then e.val%20+10 else e.val%20
    let z := decide (x/20 > e.val/20 ∨ j=0 ∨ j>limit)
    if spin then !z else z
  have check : ∀ e ∈ holes, units (coloring e) ∧ ∀ i : Fin 180, i ≠ e → rowOK (coloring e) i := by
    unfold units rowOK
    have htail (i : Fin 180) : tail i =
        (((i.val / 20 * 20 + (i.val % 20 + 1) % 20) ::
        ((if i.val % 20 % 2 = 0 ∧ i.val / 20 + 1 < 9 then [i.val + 20] else []) ++
         (if i.val % 20 % 2 = 1 ∧ 1 ≤ i.val / 20 then [i.val - 20] else [])))).toFinset := by
      simp [tail, graph, List.getD_eq_getElem?_getD, i.isLt]
    simp_rw [htail]
    decide +kernel
  let a := coloring d
  exact ⟨a, (check d hd).1, fun i hi => (check d hd).2 i (fun he => hds (he ▸ hi))⟩

theorem consequence (S T : Rows) (A B : Cl) (x : ℕ)
    (ha : entails S A) (hb : entails T B) :
    entails (S ∪ T) (A.erase (x,true) ∪ B.erase (x,false)) := by
  intro a h
  have l := ha a ⟨h.1, fun i hi => h.2 i (Finset.mem_union_left _ hi)⟩
  have r := hb a ⟨h.1, fun i hi => h.2 i (Finset.mem_union_right _ hi)⟩
  cases hx : a x with
  | false =>
    obtain ⟨p,hp,he⟩ := l
    exact ⟨p, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by rintro rfl; simp_all, hp⟩), he⟩
  | true =>
    obtain ⟨p,hp,he⟩ := r
    exact ⟨p, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨by rintro rfl; simp_all, hp⟩), he⟩

def HallBound := ∀ S : Rows, 32 ≤ mass S → mass S ≤ 62 →
  S.card + 7 ≤ (S.biUnion supp \ {0,10}).card

def Peel := ∀ (S : Rows) (P : Finset ℕ), S.Nonempty → S.card ≤ (S.biUnion supp \ P).card →
    ∃ T : Rows, T.Nonempty ∧ T ⊆ S ∧ ∃ m : T → ℕ, Function.Injective m ∧
      ∀ i : T, m i ∈ supp i ∧ m i ∉ P ∧ ∀ j ∈ S \ T, m i ∉ supp j

def Repair := ∀ (T : Rows) (m : T → ℕ), Function.Injective m → (∀ i : T, m i ∈ supp i) →
  ∀ a : ℕ → Bool, ∃ b : ℕ → Bool, (∀ x, x ∉ Set.range m → b x = a x) ∧ ∀ i ∈ T, rowOK b i

theorem compress (hall : HallBound) (peel : Peel) (repair : Repair)
    (S : Rows) (C : Cl) (hwidth : C.card ≤ 7) (hsize : mass S ≤ 62) (h : entails S C) :
    small C := by
  classical
  let pool := S.powerset.filter (fun T => entails T C)
  have hS : S ∈ pool := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _, h⟩
  obtain ⟨U,hU,hmin⟩ := Finset.exists_min_image pool Finset.card ⟨S,hS⟩
  have hu := (Finset.mem_filter.mp hU).2
  have sub : U ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
  by_cases sz : mass U ≤ 31
  · exact ⟨U, sz, hu⟩
  have ne : U.Nonempty := by
    by_contra! he
    simp [he,mass] at sz
  let V := C.image Prod.fst
  let P : Finset ℕ := {0,10} ∪ V
  have hb := hall U (by omega) ((mass_sub sub).trans hsize)
  have hv : V.card ≤ 7 := Finset.card_image_le.trans hwidth
  have bound : U.card ≤ (U.biUnion supp \ P).card := by
    have eqn : U.biUnion supp \ P = (U.biUnion supp \ {0,10}) \ V := by ext; simp [P]; tauto
    rw [eqn]
    have := Finset.le_card_sdiff V (U.biUnion supp \ {0,10})
    omega
  obtain ⟨T,ht,htU,m,hm,hmate⟩ := peel U P ne bound
  have keep : entails (U \ T) C := by
    intro a ha
    obtain ⟨b,hfix,hgood⟩ := repair T m hm (fun i => (hmate i).1) a
    have fixed (x : ℕ) (hx : x ∈ P) : b x = a x := hfix _ (by
      rintro ⟨i,rfl⟩
      exact (hmate i).2.1 hx)
    have keepRow (j : Fin 180) (hj : j ∈ U \ T) (y : ℕ) (hy : y ∈ supp j) : b y = a y := by
      apply hfix
      rintro ⟨i,rfl⟩
      exact (hmate i).2.2 j hj hy
    have modB : models b U := by
      refine ⟨⟨(fixed 0 (by simp [P])).trans ha.1.1, (fixed 10 (by simp [P])).trans ha.1.2⟩,?_⟩
      intro j hj
      by_cases jt : j ∈ T
      · exact hgood j jt
      · have hj' := Finset.mem_sdiff.mpr ⟨hj,jt⟩
        obtain ⟨y,hy,hey⟩ := ha.2 j hj'
        exact ⟨y,hy,(keepRow j hj' y (Finset.mem_insert_of_mem hy)).trans
          (hey.trans (keepRow j hj' j (Finset.mem_insert_self ..)).symm)⟩
    obtain ⟨p,hp,he⟩ := hu b modB
    exact ⟨p,hp,(fixed p.1 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))).symm.trans he⟩
  have hp : U \ T ∈ pool := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans sub), keep⟩
  have hle := hmin _ hp
  have hlt : (U \ T).card < U.card := by
    rw [Finset.card_sdiff_of_subset htU]
    have := Finset.card_pos.mpr ht
    have := Finset.card_le_card htU
    omega
  omega

def inputList : List Cl :=
  ([{(0,true)}, {(10,false)}] : List Cl) ++
    (List.range graph.length).map (fun w =>
      insert (w,false) ((graph.getD w []).toFinset.image (fun y => (y,true)))) ++
    (List.range graph.length).map (fun w =>
      insert (w,true) ((graph.getD w []).toFinset.image (fun y => (y,false))))

theorem small_inputs : ∀ D ∈ inputList, small D := by
  intro D hd
  simp only [inputList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at hd
  have gl : graph.length = 180 := by simp [graph]
  rcases hd with ((rfl | rfl) | ⟨w,hw,rfl⟩) | ⟨w,hw,rfl⟩
  · exact ⟨∅, by simp [mass], fun a h => ⟨(0,true), by simp, h.1.1⟩⟩
  · exact ⟨∅, by simp [mass], fun a h => ⟨(10,false), by simp, h.1.2⟩⟩
  · let i : Fin 180 := ⟨w, by omega⟩
    refine ⟨{i}, by simpa [mass] using (le_trans (weight_bound i) (by decide : 7 ≤ 31)), ?_⟩
    intro a h
    obtain ⟨y, hy, ey⟩ := h.2 i (by simp)
    cases hw' : a w with
    | false => exact ⟨(w,false), Finset.mem_insert_self .., hw'⟩
    | true => exact ⟨(y,true), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy), ey.trans hw'⟩
  · let i : Fin 180 := ⟨w, by omega⟩
    refine ⟨{i}, by simpa [mass] using (le_trans (weight_bound i) (by decide : 7 ≤ 31)), ?_⟩
    intro a h
    obtain ⟨y, hy, ey⟩ := h.2 i (by simp)
    cases hw' : a w with
    | true => exact ⟨(w,true), Finset.mem_insert_self .., hw'⟩
    | false => exact ⟨(y,false), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy), ey.trans hw'⟩

theorem finish (hall : HallBound) (peel : Peel) (repair : Repair) :
    ¬ (∀ R : Cl → Prop, (∀ D ∈ inputList, R D) →
      (∀ (C1 C2 : Cl) (x : ℕ), R C1 → R C2 → (x,true) ∈ C1 → (x,false) ∈ C2 →
        (¬ ∃ y : ℕ, (y,true) ∈ C1.erase (x,true) ∪ C2.erase (x,false) ∧
          (y,false) ∈ C1.erase (x,true) ∪ C2.erase (x,false)) →
        (C1.erase (x,true) ∪ C2.erase (x,false)).card ≤ 7 →
        R (C1.erase (x,true) ∪ C2.erase (x,false))) → R ∅) := by
  intro der
  have h := der small small_inputs (by
    rintro A B x ⟨S,hs,ha⟩ ⟨T,ht,hb⟩ _ _ _ hw
    apply compress hall peel repair (S ∪ T) _ hw _ (consequence S T A B x ha hb)
    exact (mass_union S T).trans (by omega))
  obtain ⟨S,hs,he⟩ := h
  obtain ⟨a,ha⟩ := sourceModel S hs
  obtain ⟨p,hp,_⟩ := he a ha
  exact Finset.notMem_empty p hp

theorem peelRows {ι V : Type*} [DecidableEq ι] [DecidableEq V]
    (S : Finset ι) (N : ι → Finset V) (P : Finset V)
    (hne : S.Nonempty) (hs : S.card ≤ (S.biUnion N \ P).card) :
    ∃ T : Finset ι, T.Nonempty ∧ T ⊆ S ∧ ∃ m : T → V,
      Function.Injective m ∧ ∀ i : T, m i ∈ N i ∧ m i ∉ P ∧
        ∀ j ∈ S \ T, m i ∉ N j := by
  classical
  let U (A : Finset ι) := A.biUnion N \ P
  let deficit (A : Finset ι) : ℤ := (A.card : ℤ) - ((U A).card : ℤ)
  let proper := S.powerset.filter (· ≠ S)
  have he : ∅ ∈ proper := by simp [proper, hne.ne_empty.symm]
  obtain ⟨A, ha, hmax⟩ := proper.exists_max_image deficit ⟨∅, he⟩
  obtain ⟨haS', hne'⟩ := Finset.mem_filter.mp ha
  have haS := Finset.mem_powerset.mp haS'
  have hmax' (B : Finset ι) (hB : B ⊆ S) : deficit B ≤ deficit A := by
    by_cases e : B = S
    · subst B
      have h0 := hmax ∅ he
      have : deficit ∅ = 0 := by simp [deficit, U]
      have : deficit S ≤ 0 := by dsimp [deficit, U]; omega
      omega
    · exact hmax B (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB, e⟩)
  let T := S \ A
  have ht : T.Nonempty := by
    apply Finset.sdiff_nonempty.mpr
    exact fun h => hne' (Finset.Subset.antisymm haS h)
  let Q (i : T) := (N i \ P) \ U A
  have hall (X : Finset T) : X.card ≤ (X.biUnion Q).card := by
    let B := X.image Subtype.val
    have hb : B ⊆ T := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact j.property
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun _ hi h => (Finset.mem_sdiff.mp (hb h)).2 hi
    have hsB : A ∪ B ⊆ S := Finset.union_subset haS (fun _ h => (Finset.mem_sdiff.mp (hb h)).1)
    have hr := hmax' (A ∪ B) hsB
    have hc := Finset.card_union_of_disjoint hdisj
    have hcb : B.card = X.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hu : U A ⊆ U (A ∪ B) := by
      intro v hv
      obtain ⟨hh,hp⟩ := Finset.mem_sdiff.mp hv
      obtain ⟨j,hj,hv⟩ := Finset.mem_biUnion.mp hh
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨j,Finset.mem_union_left _ hj,hv⟩,hp⟩
    have hdiff : U (A ∪ B) \ U A = X.biUnion Q := by
      ext v
      simp only [U, Q, B, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_union,
        Finset.mem_image]
      aesop
    have hadd := Finset.card_sdiff_add_card_eq_card hu
    rw [hdiff] at hadd
    dsimp only [deficit] at hr
    omega
  obtain ⟨m,hm,hq⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' Q).mp hall
  refine ⟨T, ht, Finset.sdiff_subset, m, hm, ?_⟩
  intro i
  obtain ⟨hp, ha⟩ := Finset.mem_sdiff.mp (hq i)
  obtain ⟨hn,hp⟩ := Finset.mem_sdiff.mp hp
  refine ⟨hn,hp,?_⟩
  intro j hj hv
  have hjA : j ∈ A := by
    obtain ⟨hjS,hjt⟩ := Finset.mem_sdiff.mp hj
    by_contra h
    exact hjt (Finset.mem_sdiff.mpr ⟨hjS,h⟩)
  exact ha (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨j,hjA,hv⟩,hp⟩)

theorem repair {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (head : ι → ℕ) (tail : ι → Finset ℕ)
    (nonempty : ∀ i ∈ T, (tail i).Nonempty)
    (f : T → ℕ) (inj : Function.Injective f)
    (incident : ∀ i : T, f i ∈ insert (head i) (tail i)) (a : ℕ → Bool) :
    ∃ b : ℕ → Bool, (∀ x, x ∉ Set.range f → b x = a x) ∧
      ∀ i ∈ T, ∃ y ∈ tail i, b y = b (head i) := by
  classical
  let neighbor (i : T) := (nonempty i i.property).choose
  let dest (i : T) := if f i = head i then neighbor i else head i
  let step (x : ℕ) := if h : x ∈ Set.range f then dest h.choose else x
  have atMate (i : T) : step (f i) = dest i := by
    have h : f i ∈ Set.range f := ⟨i, rfl⟩
    simp only [step, dite_eq_left h]
    rw [inj h.choose_spec]
  let good (x : ℕ) := ∃ n : ℕ, step^[n] x ∉ Set.range f ∧ a (step^[n] x) = true
  let b (x : ℕ) := decide (good x)
  refine ⟨b, ?_, ?_⟩
  · intro x hx
    have eqstep : step x = x := dite_eq_right hx
    have eqiter (n : ℕ) : step^[n] x = x := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply, eqstep, ih]
    have hgood : good x ↔ a x = true := by
      constructor
      · rintro ⟨n, _, h⟩
        simpa only [eqiter] using h
      · exact fun h => ⟨0, hx, h⟩
    simp [b, hgood]
  · have same (i : T) : b (f i) = b (dest i) := by
      rw [← atMate]
      suffices good (f i) ↔ good (step (f i)) by simp only [b, this]
      constructor
      · rintro ⟨n, hn, ha⟩
        cases n with
        | zero => exact False.elim (hn ⟨i, rfl⟩)
        | succ n => exact ⟨n, hn, ha⟩
      · rintro ⟨n, hn, ha⟩
        exact ⟨n+1, hn, ha⟩
    intro row hr
    let i : T := ⟨row, hr⟩
    rcases eq_or_ne (f i) (head i) with h | h
    · refine ⟨neighbor i, (nonempty i i.property).choose_spec, ?_⟩
      simpa only [dest, ite_eq_left h, h] using (same i).symm
    · refine ⟨f i, (Finset.mem_insert.mp (incident i)).resolve_left h, ?_⟩
      simpa only [dest, ite_eq_right h] using same i

theorem peeling : Peel := fun S P ne bound => peelRows S supp P ne bound

theorem repairing : Repair := by
  intro T m inj inc a
  apply repair T (fun i : Fin 180 => i.val) tail _ m inj inc a
  intro i _
  have hi : i.val < 9 * 20 := i.isLt
  simp [tail, graph, List.getD_eq_getElem?_getD]

end RingWeightedSeven

theorem weighted_width_seven_exclusion (h : RingWeightedSeven.HallBound) : (
  let Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := fun F w C =>
    ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
      (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
        (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
          (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
        (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
        R (C1.erase (x, true) ∪ C2.erase (x, false))) →
      R C
  let Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
    ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
    (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
    (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))
  let Ring : ℕ → ℕ → List (List ℕ) := fun k m =>
    (List.range (k * m)).map (fun v =>
      ((v / m) * m + (v % m + 1) % m) ::
        ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
         (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))
  ¬ Der (Cls (Ring 9 20) 0 10) 7 ∅
  ) := by
  exact RingWeightedSeven.finish
    h
    RingWeightedSeven.peeling RingWeightedSeven.repairing



namespace RingPacked

set_option maxRecDepth 100000
set_option maxHeartbeats 48000000

def cellWeight : ℕ → ℕ
  | 24 => 1
  | 34 => 1
  | 42 => 7
  | 46 => 7
  | 52 => 7
  | 56 => 7
  | 67 => 2
  | 77 => 2
  | 84 => 7
  | 87 => 5
  | 88 => 5
  | 94 => 7
  | 97 => 5
  | 98 => 5
  | 104 => 5
  | 114 => 5
  | 121 => 2
  | 122 => 5
  | 124 => 5
  | 131 => 2
  | 132 => 5
  | 134 => 5
  | 141 => 5
  | 144 => 3
  | 148 => 2
  | 151 => 5
  | 154 => 3
  | 158 => 2
  | _ => 0


def repeatBlock (span base : Nat) : Nat → Nat
  | 0 => base
  | k+1 => let v := repeatBlock span base k
           v ||| (v <<< (span*2^k))

def flag (r : Nat) (pos : Bool) : Nat :=
  let d := 2048 * 2^r
  let ones := 2^d - 1
  repeatBlock (2*d) (if pos then ones <<< d else ones) (8-r)

def valid := repeatBlock 2048 (2^1152-1) 9

def neighbor (j r : Nat) := if j%2=0 then r-1 else min 8 (r+1)

def extra (j r : Nat) (o a b : Bool) : Nat :=
  if b then 0 else if (j=0 ∨ j=10) ∧ r=0 then 1
  else if o then 1 else if (j%2=0 ∧ r=0) ∨ (j%2=1 ∧ r=8) then 0
  else if a then 1 else 0

def branch (p j r : Nat) (o a b : Bool) : Nat :=
  let d := 2048*2^r
  let selected := (p &&& flag r o) &&& flag (neighbor j r) a
  let base := if o then selected >>> d else selected
  let s := if b then base <<< d else base
  s <<< (128*extra j r o a b+(if b then cellWeight (20*r+j) else 0))

def choices (f : Bool → Nat) := f false ||| f true
def row (p j r : Nat) := (choices fun o => choices fun a => choices fun b => branch p j r o a b) &&& valid
def listPack (L : List Nat) (v : Nat) := L.foldr (fun s z => (v <<< (2048*s)) ||| z) 0
def badMask := (List.range 9).foldr (fun k z => ((2^31-1) <<< (32+128*k)) ||| z) 0
def flow (P : Nat) := (List.range 180).foldl (fun p z =>
    let j := z/9
    let r := if j%2=0 then z%9 else 8-z%9
    row p j r) P

def safe (L : List Nat) := (flow (listPack L 1) &&& listPack L badMask)=0
def hit (p i : Nat) := p.testBit i = true

private theorem hit_orl {p q i : Nat} (h : hit p i) : hit (p ||| q) i := by
  simp [hit, Nat.testBit_or, (show _ = true from h)]
private theorem hit_orr {p q i : Nat} (h : hit q i) : hit (p ||| q) i := by
  simp [hit, Nat.testBit_or, (show _ = true from h)]
private theorem hit_and {p q i : Nat} (h : hit p i) (g : hit q i) : hit (p &&& q) i := by
  simp [hit, Nat.testBit_and, (show _ = true from h), (show _ = true from g)]
private theorem hit_shl {p i : Nat} (h : hit p i) (d : Nat) : hit (p <<< d) (d+i) := by
  simp [hit, Nat.testBit_shiftLeft, (show _ = true from h)]
private theorem hit_shr {p i d : Nat} (h : hit p (d+i)) : hit (p >>> d) i := by
  simpa [hit,Nat.testBit_shiftRight,Nat.add_comm] using h

private theorem repeat_mem (span base n : Nat) {t i : Nat} (ht : t < 2^n) (hb : hit base i) :
    hit (repeatBlock span base n) (span*t+i) := by
  induction n generalizing t with
  | zero =>
    have : t = 0 := by simpa using ht
    simp_all [repeatBlock]
  | succ n ih =>
    by_cases lo : t < 2^n
    · exact hit_orl (ih lo)
    · have hleft : t-2^n < 2^n := by rw [pow_succ] at ht; omega
      have hsum : t = 2^n + (t-2^n) := by omega
      have step := hit_shl (ih hleft) (span*2^n)
      have eqn : span*t+i = span*2^n+(span*(t-2^n)+i) := by
        conv_lhs => rw [hsum]
        ring
      rw [eqn]
      exact hit_orr step

private theorem coord : ∀ r : Fin 9, ∀ s : Fin 512,
    let d := 2048*2^r.val
    let t := s.val/(2*2^r.val)
    let e := 2048*(s.val%2^r.val)
    t < 2^(8-r.val) ∧ e+2048 ≤ d ∧
      2048*s.val = (2*d)*t+(if s.val.testBit r.val then d else 0)+e := by decide +kernel

private theorem flag_hit (r : Fin 9) (s : Fin 512) {u : Nat} (hu : u<2048) :
    hit (flag r.val (s.val.testBit r.val)) (2048*s.val+u) := by
  let d := 2048*2^r.val
  let e := 2048*(s.val%2^r.val)
  let t := s.val/(2*2^r.val)
  obtain ⟨ht,he,eqn⟩ := coord r s
  have v : e+u < d := by change e+2048 ≤ d at he; omega
  have z : hit (2^d-1) (e+u) := by simp [hit,Nat.testBit_two_pow_sub_one,v]
  cases h : s.val.testBit r.val with
  | false =>
    simp only [h, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at eqn
    change hit (repeatBlock (2*d) (2^d-1) (8-r.val)) _
    have hq := repeat_mem (2*d) (2^d-1) (8-r.val) ht z
    change 2048*s.val = (2*d)*t+e at eqn
    change hit _ ((2*d)*t+(e+u)) at hq
    rwa [eqn,Nat.add_assoc]
  | true =>
    simp only [h, ↓reduceIte] at eqn
    change hit (repeatBlock (2*d) ((2^d-1) <<< d) (8-r.val)) _
    have hq := repeat_mem (2*d) ((2^d-1) <<< d) (8-r.val) ht (hit_shl z d)
    change 2048*s.val = (2*d)*t+d+e at eqn
    change hit _ ((2*d)*t+(d+(e+u))) at hq
    rw [eqn]; simpa only [Nat.add_assoc] using hq

private theorem valid_hit (s : Fin 512) {c w : Nat} (hc : c≤8) (hw : w<128) :
    hit valid (2048*s.val+(128*c+w)) := by
  apply repeat_mem 2048 (2^1152-1) 9 (by exact s.isLt)
  simp [hit,Nat.testBit_two_pow_sub_one,show 128*c+w<1152 by omega]

def clear (s : Fin 512) (r : Fin 9) := s.val - (if s.val.testBit r.val then 2^r.val else 0)
def updated (s : Fin 512) (r : Fin 9) (b : Bool) := clear s r + (if b then 2^r.val else 0)
private theorem shape : ∀ r : Fin 9, ∀ s : Fin 512,
 s.val = clear s r + (if s.val.testBit r.val then 2^r.val else 0) ∧
 updated s r true < 512 ∧ updated s r false < 512 := by decide +kernel

private theorem choose_mem (f : Bool → Nat) (b : Bool) {i : Nat} (h : hit (f b) i) :
    hit (choices f) i := by cases b <;> first | exact hit_orl h | exact hit_orr h

def charge (s : Fin 512) (r : Fin 9) (j : Nat) (b : Bool) :=
  extra j r.val (s.val.testBit r.val) (s.val.testBit (neighbor j r.val)) b

theorem bit_step (p : Nat) (s : Fin 512) (r : Fin 9) (j : Nat) (b : Bool)
    (c w : Nat) (prev : hit p (2048*s.val+(128*c+w)))
    (hc : c+charge s r j b ≤ 8) (hw : w+(if b then cellWeight (20*r.val+j) else 0)<128) :
    hit (row p j r.val) (2048*updated s r b+(128*(c+charge s r j b)+(w+(if b then cellWeight (20*r.val+j) else 0)))) := by
  let u := 128*c+w
  let d := 2048*2^r.val
  let o := s.val.testBit r.val
  let a := s.val.testBit (neighbor j r.val)
  let add := if b then cellWeight (20*r.val+j) else 0
  let selected := (p &&& flag r.val o) &&& flag (neighbor j r.val) a
  have vl : neighbor j r.val<9 := by dsimp [neighbor];split <;> omega
  have hu : u < 2048 := by dsimp [u];omega
  have sel : hit selected (2048*s.val+u) :=
    hit_and (hit_and prev (flag_hit r s hu)) (flag_hit ⟨_,vl⟩ s hu)
  obtain ⟨orig,lt1,lt0⟩ := shape r s
  have h1 : hit (if o then selected >>> d else selected) (2048*clear s r+u) := by
    cases ho:s.val.testBit r.val with
    | false =>
      have e : s.val = clear s r := by simpa [ho] using orig
      simp only [o,ho,Bool.false_eq_true,↓reduceIte]
      rwa [←e]
    | true =>
      have e : s.val = clear s r + 2^r.val := by simpa [ho] using orig
      simp only [o,ho,↓reduceIte]
      apply hit_shr
      have eqn : d+(2048*clear s r+u)=2048*s.val+u := by rw [e];dsimp [d];ring
      rwa [eqn]
  let base := if o then selected >>> d else selected
  have h2 : hit (if b then base <<< d else base) (2048*updated s r b+u) := by
    cases b with
    | false => simpa only [updated,Bool.false_eq_true,↓reduceIte,Nat.add_zero,base] using h1
    | true =>
      have h := hit_shl h1 d
      have e : d+(2048*clear s r+u)=2048*updated s r true+u := by simp [updated,d];ring
      rw [e] at h
      exact h
  have h3 := hit_shl h2 (128*charge s r j b+add)
  let addr := 2048*updated s r b+(128*(c+charge s r j b)+(w+add))
  have eqn : (128*charge s r j b+add)+(2048*updated s r b+u)=addr := by dsimp [addr,u];ring
  rw [eqn] at h3
  have h4 : hit (branch p j r.val o a b) addr := h3
  have small : updated s r b < 512 := by cases b <;> assumption
  exact hit_and (choose_mem _ o (choose_mem _ a (choose_mem _ b h4))) (valid_hit ⟨_,small⟩ hc hw)

private theorem packed_mem (L : List Nat) (v : Nat) {i t : Nat} (hi : i ∈ L) (ht : hit v t) :
    hit (listPack L v) (2048*i+t) := by
  induction L with
  | nil => simp at hi
  | cons a rest ih =>
    rcases List.mem_cons.mp hi with rfl|hr
    · exact hit_orl (hit_shl ht (2048*i))
    · exact hit_orr (ih hr)

private theorem bad_bit : ∀ c : Fin 9, ∀ w : Fin 63, 32≤w.val → hit badMask (128*c.val+w.val) := by
  unfold hit
  decide +kernel

def bits : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, f => Nat.bit (f 0) (bits n (fun k => f (k+1)))

private theorem bits_lt (n : Nat) (f : Nat→Bool) : bits n f < 2^n := by
  induction n generalizing f with
  | zero => decide
  | succ n ih =>
    have h := ih (fun k => f (k+1))
    rw [bits,pow_succ]
    cases eq : f 0 <;> simp [Nat.bit,eq] <;> omega

private theorem bits_read (n : Nat) (f : Nat→Bool) (i : Nat) (hi : i<n) :
    (bits n f).testBit i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [bits,Nat.testBit_bit_zero]
    | succ i => simpa only [bits,Nat.testBit_bit_succ] using ih (fun k => f (k+1)) i (by omega)

private theorem bits_congr (n : Nat) {f g : Nat→Bool} (h : ∀ i<n, f i=g i) :
 bits n f = bits n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [bits,bits,h 0 (by omega)]
    congr 1
    apply ih
    intro i hi
    exact h (i+1) (by omega)

def relabel (x : Fin 180→Bool) (z r : Nat) : Bool :=
  let j := (z/9)%20
  let n := if j%2=0 then r else 8-r
  x ⟨(20*r+(if n<z%9 then j else (j+19)%20))%180,by omega⟩
def rr (z : Nat) : Fin 9 := ⟨if (z/9)%2=0 then z%9 else 8-z%9,by split <;> omega⟩
def site (z : Nat) : Fin 180 := ⟨(20*(rr z).val+z/9)%180,by omega⟩
def node (z r : Nat) : Fin 180 :=
  let j := (z/9)%20
  let n := if j%2=0 then r else 8-r
  ⟨(20*r+(if n<z%9 then j else (j+19)%20))%180,by omega⟩
def word (x : Fin 180→Bool) (z : Nat) : Fin 512 :=
  ⟨bits 9 (fun i=>x (node z i)), bits_lt 9 _⟩
private theorem read_word (x : Fin 180→Bool) (z : Nat) (i : Fin 9) :
 (word x z).val.testBit i.val = x (node z i.val) := bits_read _ _ _ i.isLt

private theorem next_node : ∀ z : Fin 180, ∀ r : Fin 9,
 node (z.val+1) r.val = if r = rr z.val then site z.val else node z.val r.val := by decide +kernel
private theorem node_end : ∀ r : Fin 9, node 180 r.val=node 0 r.val := by decide +kernel
private theorem encoded : ∀ s : Fin 512, bits 9 (fun i => s.val.testBit i) = s.val := by decide +kernel
private theorem updated_read : ∀ s : Fin 512, ∀ r : Fin 9, ∀ b : Bool, ∀ i : Fin 9,
 (updated s r b).testBit i.val = if i=r then b else s.val.testBit i.val := by decide +kernel

private theorem word_step (x : Fin 180→Bool) (z : Fin 180) :
 (word x (z.val+1)).val = updated (word x z.val) (rr z.val) (x (site z.val)) := by
  let b := x (site z.val)
  let s := word x z.val
  have lt : updated s (rr z.val) b < 512 := by cases b <;> first | exact (shape _ _).2.1 | exact (shape _ _).2.2
  let t : Fin 512 := ⟨_,lt⟩
  change bits 9 _ = t.val
  rw [←encoded t]
  apply bits_congr
  intro i hi
  let j : Fin 9 := ⟨i,hi⟩
  change x (node (z.val+1) j.val) = (updated s (rr z.val) b).testBit j.val
  rw [next_node z j,updated_read]
  by_cases e : j=rr z.val
  · simp [e,b]
  · simp [e,s,read_word]

private theorem word_end (x : Fin 180→Bool) : word x 180 = word x 0 := by
  apply Fin.ext
  apply bits_congr
  intro i hi
  rw [node_end (⟨i,hi⟩:Fin 9)]

def fee (x : Fin 180→Bool) (z : Nat) := charge (word x z) (rr z) (z/9) (x (site z))
def value (x : Fin 180→Bool) (z : Nat) :=
  if x (site z) then cellWeight (20*(rr z).val+z/9) else 0
def acc (f : Nat→Nat) (k : Nat) := ∑ z ∈ Finset.range k, f z
private theorem acc_sub (f : Nat→Nat) {a b : Nat} (h:a≤b) : acc f a≤acc f b :=
 Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (by intros;omega)
private theorem acc_step (f : Nat→Nat) (z : Nat) : acc f (z+1)=acc f z+f z := by
 simp only [acc,Finset.sum_range_succ]
def path (p : Nat) (k : Nat) := (List.range k).foldl (fun v z=>row v (z/9) (rr z).val) p

theorem forbid_trace (x : Fin 180→Bool) (g : List Nat) (inside : (word x 0).val∈g)
    (safeG : safe g) (feasible : acc (fee x) 180 ≤ 8)
    (low : 32≤acc (value x) 180) (high : acc (value x) 180≤62) : False := by
  let e := fee x
  let v := value x
  let p := listPack g 1
  have trace : ∀ z≤180, hit (path p z) (2048*(word x z).val+(128*acc e z+acc v z)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have start := packed_mem g 1 (i:=(word x 0).val) (t:=0) inside (by decide)
      simpa [path,p,acc] using start
    | succ k ih =>
      intro hk
      let z : Fin 180 := ⟨k,by omega⟩
      have ce : acc e (k+1)≤8 := (acc_sub e hk).trans feasible
      have cv : acc v (k+1)≤62 := (acc_sub v hk).trans high
      rw [acc_step] at ce cv
      have one := bit_step (path p k) (word x k) (rr k) (k/9) (x (site k)) (acc e k) (acc v k)
        (ih (by omega)) ce (by change acc v k + v k < 128; omega)
      have next := word_step x z
      change (word x (k+1)).val = _ at next
      rw [←next] at one
      simpa only [path,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
        acc_step,e,v,fee,value] using one
  have endbit := trace 180 (le_refl _)
  change hit (flow p) _ at endbit
  rw [word_end x] at endbit
  have mask := packed_mem g badMask inside (bad_bit ⟨_,feasible⟩ ⟨_,by omega⟩ low)
  have imposs := hit_and endbit mask
  change flow p &&& listPack g badMask = 0 at safeG
  unfold hit at imposs
  rw [safeG] at imposs
  simp at imposs

open RingWeightedSeven in
theorem physical_hall (trace : ∀ (x : Fin 180→Bool),
    acc (fee x) 180 ≤ 8 → 32≤acc (value x) 180 → acc (value x) 180≤62 → False) :
    RingWeightedSeven.HallBound := by
  intro S low high
  classical
  let x := fun i : Fin 180 => decide (i∈S)
  let W := S.biUnion RingWeightedSeven.supp
  let I : Finset (Fin 180) := Finset.univ.filter (fun i=>i.val∈W)
  let pins : Finset (Fin 180) := {0,10}
  let bad := (I ∪ pins) \ S
  let f := fun i : Fin 180 => if i∈S then RingWeightedSeven.weight i else 0
  let g := fun i : Fin 180 => if i∈bad then 1 else 0
  let inv (i : Fin 180) : Fin 180 := ⟨(9*(i.val%20)+(if (i.val%20)%2=0 then i.val/20 else 8-i.val/20))%180,by omega⟩
  have li : ∀ z : Fin 180, inv (site z.val)=z := by decide +kernel
  have ri : ∀ i : Fin 180, site (inv i).val=i := by decide +kernel
  let perm : Fin 180 ≃ Fin 180 := ⟨fun z=>site z.val,inv,li,ri⟩
  have reindex (h : Fin 180→Nat) : (∑ z : Fin 180,h (site z.val))=∑ i,h i := perm.sum_comp h
  have fixture : ∀ z : Fin 180, let r := rr z.val
    let j := z.val/9
    let v := site z.val
    (v.val=20*r.val+j) ∧
    (((j=0 ∨ j=10) ∧ r.val=0) → v=0 ∨ v=10) ∧
    (v.val ∈ RingWeightedSeven.supp (node z.val r.val)) ∧
    (¬((j%2=0 ∧ r.val=0) ∨ (j%2=1 ∧ r.val=8)) →
      v.val ∈ RingWeightedSeven.supp (node z.val (neighbor j r.val))) := by decide +kernel
  have valEq (z : Fin 180) : value x z.val=f (site z.val) := by
    have eqn := (fixture z).1
    dsimp [value,f,x,RingWeightedSeven.weight]
    rw [←eqn]
    rfl
  have weightEq : acc (value x) 180=RingWeightedSeven.mass S := by
    change (∑ i ∈ Finset.range 180, value x i)=_
    rw [←Fin.sum_univ_eq_sum_range]
    simp_rw [valEq]
    rw [reindex]
    simp [f,RingWeightedSeven.mass,←Finset.sum_filter]
  have feeLe (z : Fin 180) : fee x z.val≤g (site z.val) := by
    let r := rr z.val
    let j := z.val/9
    let v := site z.val
    let n := neighbor j r.val
    have nl : n<9 := by dsimp [n,neighbor];split <;>omega
    have old := read_word x z.val r
    have adj := read_word x z.val (⟨n,nl⟩:Fin 9)
    change (word x z.val).val.testBit n = x (node z.val n) at adj
    obtain ⟨_,pin,west,vert⟩ := fixture z
    by_cases here : v∈S
    · have yes : x v=true := by simp [x,here]
      change extra j r.val _ _ (x v)≤g v
      simp [extra,yes]
    have no : x v=false := by simp [x,here]
    have atBad (h : v ∈ I ∪ pins) : g v=1 := by simp [g,bad,h,here]
    have from (u : Fin 180) (yes : x u=true) (hu : v.val ∈ RingWeightedSeven.supp u) : g v=1 := by
      apply atBad
      apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨u,by simpa [x] using yes,hu⟩⟩
    change extra j r.val _ _ (x v)≤g v
    rw [no]
    by_cases pinNow : (j=0 ∨ j=10) ∧ r.val=0
    · have gp := atBad (Finset.mem_union_right _ (by simpa [pins,v] using pin pinNow))
      simp [extra,pinNow,gp]
    by_cases yo : x (node z.val r.val)=true
    · have gp := from _ yo west
      simp [extra,pinNow,old,yo,gp]
    by_cases edge : (j%2=0 ∧ r.val=0) ∨ (j%2=1 ∧ r.val=8)
    · simp [extra,pinNow,old,yo,edge]
    by_cases yy : x (node z.val n)=true
    · have gp := from _ yy (vert edge)
      simp [extra,pinNow,old,yo,edge,show neighbor j r.val=n from rfl,adj,yy,gp]
    · simp [extra,pinNow,old,yo,edge,show neighbor j r.val=n from rfl,adj,yy]
  have inequality : acc (fee x) 180≤bad.card := by
    change (∑ i ∈ Finset.range 180, fee x i)≤_
    rw [←Fin.sum_univ_eq_sum_range]
    apply le_trans (Finset.sum_le_sum fun z _=>feeLe z)
    rw [reindex]
    simp [g,←Finset.sum_filter]
  have sub : S ⊆ I ∪ pins := by
    intro i hi
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_biUnion.mpr
      ⟨i,hi,Finset.mem_insert_self ..⟩⟩)
  have defects := Finset.card_sdiff_add_card_eq_card sub
  have bound : (I \ pins).card ≤ (W \ {0,10}).card := by
    rw [← Finset.card_image_of_injective (I \ pins) Fin.val_injective]
    apply Finset.card_le_card
    intro k hk
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hui,hup⟩ := Finset.mem_sdiff.mp hu
    apply Finset.mem_sdiff.mpr
    refine ⟨(Finset.mem_filter.mp hui).2,?_⟩
    simpa [pins,Fin.ext_iff] using hup
  have eqp : (I ∪ pins) \ pins = I \ pins := by ext; simp;tauto
  have hpc : pins.card=2 := by decide
  have mid := Finset.card_sdiff_add_card_eq_card (show pins ⊆ I ∪ pins from Finset.subset_union_right)
  rw [eqp,hpc] at mid
  by_contra! failure
  change (W \ {0,10}).card < S.card+7 at failure
  change bad.card+S.card=(I ∪ pins).card at defects
  exact trace x (by omega) (by simpa [weightEq] using low) (by simpa [weightEq] using high)

end RingPacked
