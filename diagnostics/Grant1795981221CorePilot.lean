import PEqualNP.Defs

namespace TwoWire9822

abbrev Code := Bool × Bool
def edges : List Nat := [6,24,17,33,66,132,264,528,160,640,576,320,288]
def value (x : Nat) := edges.any (fun e => (x &&& e)==e)
structure Core where
  fixed : Nat
  rows : List Nat
  columns : List Nat

def Factors (rowShore colShore : Nat → Prop) : Prop :=
  ∃ h : Nat → Code, ∃ g : Code → Nat → Bool,
    (∀ x v, colShore v → h (x ||| v) = h x) ∧
    (∀ p x v, rowShore v → g p (x ||| v) = g p x) ∧
    ∀ x, value x = g (h x) x

def valid (w : Core) : Bool :=
  w.rows.length == 5 && (List.range 5).all (fun i =>
    (List.range 5).all (fun j => i==j || w.columns.any (fun b =>
      value (w.fixed ||| w.rows.getD i 0 ||| b) != value (w.fixed ||| w.rows.getD j 0 ||| b))))

theorem noPair {rowShore colShore : Nat → Prop} {w : Core} (hw : valid w=true)
    (rows : ∀ a ∈ w.rows, rowShore a) (cols : ∀ b ∈ w.columns, colShore b) :
    ¬ Factors rowShore colShore := by
  rintro ⟨h,g,left,right,physical⟩
  simp only [valid,Bool.and_eq_true] at hw
  have count : w.rows.length=5 := beq_iff_eq.mp hw.1
  let atRow (i : Fin 5) : Nat := w.rows.getD i.val 0
  have listed (i : Fin 5) : atRow i ∈ w.rows := by
    have ok : i.val < w.rows.length := count.symm ▸ i.isLt
    change w.rows.getD i.val 0 ∈ w.rows
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ok] using List.getElem_mem ok
  have eval (i : Fin 5) {b} (hb : b∈w.columns) :
      value (w.fixed ||| atRow i ||| b) = g (h (w.fixed ||| atRow i)) (w.fixed ||| b) := by
    rw [physical, left _ _ (cols _ hb)]
    have eq : w.fixed ||| atRow i ||| b = w.fixed ||| b ||| atRow i := by ac_rfl
    rw [eq,right _ _ _ (rows _ (listed i))]
  have inj : Function.Injective (fun i : Fin 5 => h (w.fixed ||| atRow i)) := by
    intro i j same
    by_contra ne
    have s := List.all_eq_true.mp (List.all_eq_true.mp hw.2 _
      (List.mem_range.mpr i.isLt)) _ (List.mem_range.mpr j.isLt)
    have vals : i.val ≠ j.val := fun e => ne (Fin.ext e)
    simp only [Bool.or_eq_true,beq_iff_eq,vals,false_or] at s
    obtain ⟨b,hb,d⟩ := List.any_eq_true.mp s
    have e : value (w.fixed ||| atRow i ||| b) = value (w.fixed ||| atRow j ||| b) := by
      rw [eval i hb,eval j hb,same]
    exact (bne_iff_ne.mp d) e
  have bound := Fintype.card_le_of_injective _ inj
  norm_num [Code] at bound
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
def page0 : List Core := [
  ⟨0,[0,1,2,3,6],[0,16,64]⟩]
theorem verified0 : page0.all valid=true := by decide +kernel
def pages := [page0]
theorem classed {w : Core} {page : List Core} (hp : page∈pages) (hw : w∈page)
    {rowShore colShore : Nat → Prop} (a : ∀ v∈w.rows,rowShore v) (b : ∀ v∈w.columns,colShore v) :
    ¬ Factors rowShore colShore := by
  apply noPair (rows:=a) (cols:=b)
  apply List.all_eq_true.mp _ _ hw
  simp only [pages,List.mem_cons,List.not_mem_nil,or_false] at hp
  subst page
  exact verified0
end TwoWire9822
