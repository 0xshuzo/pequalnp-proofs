import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_8577_aux.Isolate
open Finset
def push {n : ℕ} (e : Fin n × Fin n) : Fin (n+1) × Fin (n+1) := (e.1.succ,e.2.succ)
def extE {n : ℕ} (E : Finset (Fin n × Fin n)) :=
  insert ((0,0) : Fin (n+1) × Fin (n+1)) (E.image push)
theorem push_inj {n : ℕ} : Function.Injective (@push n) := by
  intro a b h
  exact Prod.ext (Fin.succ_injective _ (congrArg Prod.fst h)) (Fin.succ_injective _ (congrArg Prod.snd h))
theorem corner {n} (E : Finset (Fin n × Fin n)) : ((0,0) : Fin (n+1) × Fin (n+1)) ∉ E.image push := by
  rintro h
  obtain ⟨⟨i,j⟩,_,e⟩ := Finset.mem_image.mp h
  exact Fin.succ_ne_zero i (congrArg Prod.fst e)
theorem count {n} (E : Finset (Fin n × Fin n)) : (extE E).card=E.card+1 := by
  rw [extE,Finset.card_insert_of_notMem (corner E),Finset.card_image_of_injective _ push_inj]
theorem edge00 {n} (E : Finset (Fin n × Fin n)) : ((0,0) : Fin (n+1) × Fin (n+1))∈extE E := Finset.mem_insert_self ..
theorem edgeS {n} (E : Finset (Fin n × Fin n)) (a b : Fin n) :
    (a.succ,b.succ)∈extE E ↔ (a,b)∈E := by
  change push (a,b) ∈ insert _ (E.image push) ↔ _
  constructor
  · intro h
    rcases Finset.mem_insert.mp h with h|h
    · exact (Fin.succ_ne_zero a (congrArg Prod.fst h)).elim
    · obtain ⟨q,hq,e⟩:=Finset.mem_image.mp h
      exact push_inj e ▸ hq
  · intro h
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(a,b),h,rfl⟩)
theorem edgeL {n} (E : Finset (Fin n × Fin n)) (a : Fin n) : ((0,a.succ) : Fin (n+1) × Fin (n+1)) ∉ extE E := by
  intro h
  rcases Finset.mem_insert.mp h with e|e
  · exact Fin.succ_ne_zero a (congrArg Prod.snd e)
  · obtain ⟨b,_,eq⟩ := Finset.mem_image.mp e
    exact Fin.succ_ne_zero b.1 (congrArg Prod.fst eq)
theorem edgeR {n} (E : Finset (Fin n × Fin n)) (a : Fin n) : ((a.succ,0) : Fin (n+1) × Fin (n+1)) ∉ extE E := by
  intro h
  rcases Finset.mem_insert.mp h with e|e
  · exact Fin.succ_ne_zero a (congrArg Prod.fst e)
  · obtain ⟨b,_,eq⟩ := Finset.mem_image.mp e
    exact Fin.succ_ne_zero b.2 (congrArg Prod.snd eq)
theorem square {n} (E : Finset (Fin n × Fin n))
    (sq : ∀ a b c d : Fin n, a≠b → c≠d → ¬((a,c)∈E ∧ (a,d)∈E ∧ (b,c)∈E ∧ (b,d)∈E)) :
    ∀ a b c d : Fin (n+1), a≠b → c≠d →
      ¬((a,c)∈extE E ∧ (a,d)∈extE E ∧ (b,c)∈extE E ∧ (b,d)∈extE E) := by
  intro a b c d
  cases a using Fin.cases <;> cases b using Fin.cases <;> cases c using Fin.cases <;> cases d using Fin.cases <;>
    simp [edge00,edgeL,edgeR,edgeS,sq]
  all_goals exact fun hab hcd h1 h2 h3 h4 => sq _ _ _ _ hab hcd ⟨h1,h2,h3,h4⟩

def extP {n} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  { toFun := Fin.cases 0 (fun i => (p i).succ)
    invFun := Fin.cases 0 (fun i => (p.symm i).succ)
    left_inv := fun i => by cases i using Fin.cases <;> simp
    right_inv := fun i => by cases i using Fin.cases <;> simp }
theorem match_edge {n} (E : Finset (Fin n × Fin n)) (p : Equiv.Perm (Fin n)) (m : ∀i,(i,p i)∈E) :
    ∀ i,(i,extP p i)∈extE E := by
  intro i
  cases i using Fin.cases with
  | zero => exact edge00 E
  | succ a => exact (edgeS E a (p a)).mpr (m a)
theorem leaf {n} (E : Finset (Fin n × Fin n)) (p : Equiv.Perm (Fin n)) :
    ∃ i,∀ j,(i,j)∈extE E → j=extP p i := by
  refine ⟨0,?_⟩
  intro j
  cases j using Fin.cases with
  | zero => exact fun _=>rfl
  | succ k => exact fun h=>(edgeL E k h).elim
end PEqualNP.Outside.L_meta_8577_aux.Isolate
