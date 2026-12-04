import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.Grant135919.Stock
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev Word := BitVec 64
def raw : List Word := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]
def base : List Word := [0, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744073709551615]
def target : Word := 262706171014380
inductive Build (S : Finset Word) : Nat → Word → Prop
  | start {w} : w ∈ base → Build S 0 w
  | weaken {d w} : Build S d w → Build S (d+1) w
  | flip {d w} : Build S d w → ~~~w ∈ S → Build S (d+1) (~~~w)
  | both {d u v} : Build S d u → Build S d v → u &&& v ∈ S → Build S (d+1) (u &&& v)
  | either {d u v} : Build S d u → Build S d v → u ||| v ∈ S → Build S (d+1) (u ||| v)

theorem enlarge {S T : Finset Word} (st : S ⊆ T) {d w} (h : Build S d w) : Build T d w := by
  induction h with
  | start hw => exact .start hw
  | weaken _ ih => exact .weaken ih
  | flip _ mem ih => exact .flip ih (st mem)
  | both _ _ mem ia ib => exact .both ia ib (st mem)
  | either _ _ mem ia ib => exact .either ia ib (st mem)

theorem ins {S : Finset Word} {d w} (z : Word) (h : Build S d w) : Build (insert z S) d w :=
  enlarge (Finset.subset_insert z S) h
def sample (j : Fin 64) (i : Fin 6) : Bool := (raw.getD i.val 0).getLsbD j.val
theorem calibration : ∀ j : Fin 64, (262706171014380 : Nat).testBit (tableIndex (sample j))=target.getLsbD j.val := by decide +kernel

theorem grow {S : Finset Word} {d e : Nat} {w : Word} (h : Build S d w) (hle : d ≤ e) : Build S e w := by
  induction hle with
  | refl => exact h
  | step h' ih => exact Build.weaken ih

def evalStep (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def depthOfGate (ds : List Nat) (g : Gate) := (g.inputs.map (fun i => ds.getD i 0)).foldr max 0 + 1
def depthStep (ds : List Nat) (g : Gate) := ds ++ [depthOfGate ds g]
def Holds (S : Finset Word) (ds : List Nat) (bs : Fin 64 → List Bool) : Prop :=
  ∀ i, ∃ z, Build S (ds.getD i 0) z ∧ ∀ j : Fin 64, z.getLsbD j.val = (bs j).getD i false

theorem ones : ∀j : Fin 64, (18446744073709551615:Word).getLsbD j.val = true := by decide +kernel
theorem gatePrice {S : Finset Word} (g : Gate) (ds : List Nat) (bs : Fin 64 → List Bool) (inv : Holds S ds bs)
    (ops : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (arity : g.inputs.length ≤ 2) :
    ∃ z, Build (insert z S) (depthOfGate ds g) z ∧ ∀ j : Fin 64, z.getLsbD j.val =
      g.op.eval (g.inputs.map fun i => (bs j).getD i false) := by
  rcases g with ⟨op,pins⟩
  change op = .and ∨ op = .or ∨ op = .not at ops
  change pins.length ≤ 2 at arity
  cases pins with
  | nil =>
    rcases ops with rfl | rfl | rfl
    · exact ⟨18446744073709551615, .weaken (.start (by decide)), ones⟩
    · exact ⟨0, .weaken (.start (by decide)), by intro j; simp [GateOp.eval]⟩
    · exact ⟨18446744073709551615, .weaken (.start (by decide)), ones⟩
  | cons a rest =>
    obtain ⟨u,hu,eu⟩ := inv a
    cases rest with
    | nil =>
      rcases ops with rfl | rfl | rfl
      · exact ⟨u, by simpa [depthOfGate] using Build.weaken (ins u hu), by intro j; simpa [GateOp.eval] using eu j⟩
      · exact ⟨u, by simpa [depthOfGate] using Build.weaken (ins u hu), by intro j; simpa [GateOp.eval] using eu j⟩
      · exact ⟨~~~u, by simpa [depthOfGate] using Build.flip (ins (~~~u) hu) (by simp),
          by intro j; simpa [GateOp.eval,j.isLt] using eu j⟩
    | cons b tail =>
      cases tail with
      | cons c tail => simp at arity
      | nil =>
        obtain ⟨v,hv,ev⟩ := inv b
        have ua := grow hu (Nat.le_max_left (ds.getD a 0) (ds.getD b 0))
        have vb := grow hv (Nat.le_max_right (ds.getD a 0) (ds.getD b 0))
        rcases ops with rfl | rfl | rfl
        · exact ⟨u &&& v, by simpa [depthOfGate] using Build.both (ins (u &&& v) ua) (ins (u &&& v) vb) (by simp),
            by
              intro j
              have U := eu j
              have V := ev j
              simp at U V
              simp [GateOp.eval,U,V]⟩
        · exact ⟨u ||| v, by simpa [depthOfGate] using Build.either (ins (u ||| v) ua) (ins (u ||| v) vb) (by simp),
            by
              intro j
              have U := eu j
              have V := ev j
              simp at U V
              simp [GateOp.eval,U,V]⟩
        · exact ⟨~~~u, by simpa [depthOfGate] using Build.flip (ins (~~~u) ua) (by simp),
            by intro j; simpa [GateOp.eval,j.isLt] using eu j⟩

theorem snocD {α : Type} (s : List α) (v d : α) (i : Nat) :
    (s++[v]).getD i d = if i=s.length then v else s.getD i d := by
  rcases lt_trichotomy i s.length with h|h|h
  · rw [if_neg (by omega),List.getD_append _ _ _ _ h]
  · subst i; simp [List.getD_eq_getElem?_getD]
  · rw [if_neg (by omega),List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by omega)]

theorem extend {S : Finset Word} (g : Gate) (ds : List Nat) (bs : Fin 64 → List Bool)
    (lens : ∀ j, (bs j).length = ds.length) (inv : Holds S ds bs)
    (good : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∃ T : Finset Word, T.card ≤ S.card+1 ∧ Holds T (depthStep ds g) (fun j => evalStep (bs j) g) := by
  obtain ⟨z,h,e⟩ := gatePrice g ds bs inv good.1 good.2
  refine ⟨insert z S, Finset.card_insert_le .., ?_⟩
  intro i
  by_cases eq : i = ds.length
  · subst i
    exact ⟨z,by simpa [depthStep,snocD] using h, by intro j; simpa [evalStep,snocD,lens] using e j⟩
  · obtain ⟨w,hw,ew⟩ := inv i
    exact ⟨w,by simpa only [depthStep,snocD,if_neg eq] using ins z hw,
      by intro j; simpa only [evalStep,snocD,lens,if_neg eq] using ew j⟩

theorem finish {S : Finset Word} (gs : List Gate) (ds : List Nat) (bs : Fin 64 → List Bool)
    (good : ∀ g∈gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (lens : ∀ j, (bs j).length = ds.length) (inv : Holds S ds bs) :
    ∃ T : Finset Word, T.card ≤ S.card + gs.length ∧ Holds T (gs.foldl depthStep ds) (fun j => gs.foldl evalStep (bs j)) := by
  induction gs generalizing S ds bs with
  | nil => exact ⟨S,by simp,inv⟩
  | cons g tail ih =>
    obtain ⟨T,ts,ht⟩ := extend g ds bs lens inv (good g (List.mem_cons_self ..))
    obtain ⟨U,us,hu⟩ := ih (depthStep ds g) (fun j => evalStep (bs j) g)
      (fun q hq => good q (List.mem_cons_of_mem _ hq)) (by intro j; simp [evalStep,depthStep,lens]) ht
    exact ⟨U,by simp only [List.length_cons]; omega,hu⟩
theorem init : Holds ∅ (List.replicate 6 0) (fun j=>List.ofFn (sample j)) := by
  intro i
  have dep : (List.replicate 6 0).getD i (0:Nat)=0 := by
    by_cases h : i<6
    · interval_cases i <;> rfl
    · rw [List.getD_eq_default _ _ (by simp;omega)]
  rw [dep]
  by_cases h : i<6
  · have hm : ∀ i : Fin 6, raw.getD i.val 0 ∈ base := by decide +kernel
    refine ⟨raw.getD i 0, .start (hm ⟨i,h⟩), ?_⟩
    intro j
    interval_cases i <;> rfl
  · exact ⟨0, .start (by decide), by intro j; rw [List.getD_eq_default _ _ (by simp;omega)]; simp⟩

theorem priced (C : Circuit) (fan : FanInTwo C)
    (rep : ∀x : Fin 6 → Bool, C.eval (List.ofFn x)=(262706171014380 : Nat).testBit (tableIndex x)) :
    ∃ S : Finset Word, S.card ≤ C.size ∧ Build S (C.depth 6) target := by
  obtain ⟨S,hs,h⟩ := finish C.gates (List.replicate 6 0) (fun j => List.ofFn (sample j)) fan (by simp) init
  obtain ⟨w,hw,he⟩ := h C.output
  have eq : w=target := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let j : Fin 64 := ⟨i,hi⟩
    exact (he j).trans ((rep (sample j)).trans (calibration j))
  exact ⟨S,by simpa [Circuit.size] using hs,eq ▸ hw⟩

end PEqualNP.Outside.Grant135919.Stock
