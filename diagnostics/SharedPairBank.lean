import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9737.SharedPairBank
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def step (w : List Bool) (g : Gate) := w++[g.op.eval (g.inputs.map fun i => w.getD i false)]
def run (gs : List Gate) (w : List Bool) := gs.foldl step w
theorem run_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    run (gs++[g]) w=step (run gs w) g := by simp [run,List.foldl_append]
theorem length_run (gs : List Gate) (w : List Bool) : (run gs w).length=w.length+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton gs g ih => rw [run_snoc]; simp [step,ih]; omega
theorem snoc_other (w : List Bool) (v : Bool) (q : Nat) (ne : q≠w.length) :
    (w++[v]).getD q false=w.getD q false := by
  by_cases h : q<w.length
  · exact List.getD_append _ _ _ _ h
  · rw [List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by omega)]
theorem snoc_last (w : List Bool) (v : Bool) : (w++[v]).getD w.length false=v := by simp

def separates {k : Nat} (X Y : Fin k→List Bool) (T : Finset Nat) :=
  ∀ i,∃ t∈T,(X i).getD t false≠(Y i).getD t false

def useful (g : Gate) : List Nat :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def charge : GateOp → Nat
  | .not => 0
  | _ => 1

def mass (gs : List Gate) := (gs.map fun g => charge g.op).sum
def inverters (gs : List Gate) := (gs.map fun g => 1-charge g.op).sum

theorem mass_split (gs : List Gate) : mass gs + inverters gs = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have cap : charge g.op≤1 := by cases g.op <;> simp [charge]
    change charge g.op+mass gs+(1-charge g.op+inverters gs)=gs.length+1
    omega

theorem mass_snoc (gs : List Gate) (g : Gate) : mass (gs++[g])=mass gs+charge g.op := by
  simp [mass,List.sum_append]

theorem use_sound (g : Gate) (v : Nat→Bool) :
    g.op.eval (g.inputs.map v)=g.op.eval ((useful g).map v) := by
  rcases g with ⟨op,args⟩
  cases op <;> cases args <;> rfl

theorem use_count (g : Gate) (h : g.inputs.length≤2) : (useful g).length ≤ charge g.op+1 := by
  rcases g with ⟨op,args⟩
  cases op <;> simp_all [useful,charge]

theorem trace (k m : Nat) (X Y : Fin k→List Bool)
    (lens : ∀ i,(X i).length=m ∧ (Y i).length=m)
    (gs : List Gate) (fan : ∀ g∈gs,g.inputs.length≤2)
    (S : Finset Nat) (sep : separates (fun i=>run gs (X i)) (fun i=>run gs (Y i)) S) :
    ∃ T : Finset Nat,separates X Y T ∧ T.card≤S.card+mass gs := by
  classical
  induction gs using List.reverseRecOn generalizing S with
  | nil => exact ⟨S,sep,by simp [mass]⟩
  | append_singleton gs g ih =>
    let last := m+gs.length
    let V := fun i => run gs (X i)
    let W := fun i => run gs (Y i)
    have vl (i) : (V i).length=last := by rw [show V i=run gs (X i) by rfl,length_run,(lens i).1]
    have wl (i) : (W i).length=last := by rw [show W i=run gs (Y i) by rfl,length_run,(lens i).2]
    have stay (i : Fin k) (w : Nat) (ne : w≠last) :
        (run (gs++[g]) (X i)).getD w false ≠ (run (gs++[g]) (Y i)).getD w false →
          (V i).getD w false ≠ (W i).getD w false := by
      rw [run_snoc,run_snoc]
      change (V i++[_]).getD w false≠(W i++[_]).getD w false → _
      rw [snoc_other _ _ w (by rwa [vl]),snoc_other _ _ w (by rwa [wl])]
      exact id
    have old : ∀ a∈gs,a.inputs.length≤2 := fun a ha => fan a (by simp [ha])
    by_cases mem : last∈S
    · let R := S.erase last ∪ (useful g).toFinset
      have rsep : separates V W R := by
        intro i
        obtain ⟨w,ws,diff⟩ := sep i
        by_cases eq : w=last
        · subst w
          by_contra! blocked
          have same : (useful g).map (fun t => (V i).getD t false)=(useful g).map (fun t => (W i).getD t false) := by
            apply List.map_congr_left
            intro t ht
            exact blocked t (Finset.mem_union_right _ (List.mem_toFinset.mpr ht))
          change (run (gs++[g]) (X i)).getD last false≠(run (gs++[g]) (Y i)).getD last false at diff
          rw [run_snoc,run_snoc] at diff
          change (V i++[g.op.eval _]).getD last false≠(W i++[g.op.eval _]).getD last false at diff
          rw [←vl i,snoc_last,vl i,←wl i,snoc_last] at diff
          exact diff ((use_sound g _).trans ((congrArg g.op.eval same).trans (use_sound g _).symm))
        · exact ⟨w,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,ws⟩),stay i w eq diff⟩
      obtain ⟨T,st,card⟩ := ih old R rsep
      have maxfan := fan g (by simp)
      have usable := use_count g maxfan
      have len := List.toFinset_card_le (useful g)
      have union : R.card≤(S.erase last).card+(useful g).toFinset.card := Finset.card_union_le _ _
      have erase := Finset.card_erase_add_one mem
      exact ⟨T,st,by rw [mass_snoc]; omega⟩
    · have oldSep : separates V W S := by
        intro i
        obtain ⟨w,ws,h⟩ := sep i
        exact ⟨w,ws,stay i w (fun eq => mem (eq ▸ ws)) h⟩
      obtain ⟨T,st,card⟩ := ih old S oldSep
      exact ⟨T,st,by rw [mass_snoc]; omega⟩

theorem price {k m : Nat} (X Y : Fin k→List Bool) (lens : ∀ i,(X i).length=m ∧ (Y i).length=m)
    (unique : ∀ (w : Nat) (i j : Fin k),(X i).getD w false≠(Y i).getD w false →
       (X j).getD w false≠(Y j).getD w false → i=j)
    (gs : List Gate) (fan : ∀ g∈gs,g.inputs.length≤2)
    (root : Nat) (correct : ∀ i,(run gs (X i)).getD root false≠(run gs (Y i)).getD root false) :
    k≤mass gs+1 := by
  classical
  obtain ⟨T,sep,bound⟩ := trace k m X Y lens gs fan {root}
    (fun i=>⟨root,Finset.mem_singleton_self _,correct i⟩)
  let f := fun i => Classical.choose (sep i)
  have ok (i) := Classical.choose_spec (sep i)
  have cap : (Finset.univ : Finset (Fin k)).card≤T.card :=
    Finset.card_le_card_of_injOn f (fun i _ => (ok i).1) (fun i _ j _ eq =>
      unique (f j) i j (eq ▸ (ok i).2) (ok j).2)
  simp only [Finset.card_univ,Fintype.card_fin] at cap
  simp only [Finset.card_singleton] at bound
  omega


abbrev Probe := Fin 9
abbrev Source := Fin 145
def changed : Probe → Nat := ![1,2,4,10,3,5,11,13,14]
def lo : Probe → Nat := ![15337,15337,15337,15337,22483,22483,22483,16386,8200]
def hi : Probe → Nat := ![15339,15341,15353,16361,22491,22515,24531,24578,24584]
def parts : Array Nat := #[1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,5,17,24,33,34,48,49,65,66,68,72,80,88,96,98,129,130,132,136,144,145,160,161,176,177,192,196,257,258,260,261,264,272,288,290,320,322,352,354,384,392,516,528,544,576,580,640,644,704,708,768,784,1025,1032,1056,1088,1089,1152,1160,1280,1288,1408,1416,1536,1568,2049,2050,2064,2112,2113,2176,2178,2304,2320,2560,2576,2816,2832,3072,3073,3136,3137,4097,4098,4100,4101,4104,4112,4120,4128,4160,4168,4176,4184,4224,4226,4352,4353,4356,4357,4608,4640,5120,5152,5632,5664,6144,6146,6272,6274,4184,177,354,708,1416,2832,5664,3137,6274,4357]
def selectors : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216]
def allEdges : Array Nat := #[65537,4194305,16777217,8194,131074,8388610,8196,16388,262148,16777220,16392,32776,524296,8208,32784,65552,1048592,16416,65568,131104,2097184,32832,131136,262208,4194368,65664,262272,524416,8388736,131328,524544,1048832,16777472,262656,1049088,2097664,9216,525312,2098176,4195328,18432,1050624,4196352,8390656,36864,2101248,8392704,16781312]
def outsideEdges : Array Nat := #[65537,4194305,16777217,131074,8388610,262148,16777220,32776,524296,32784,65552,1048592,65568,131104,2097184,32832,131136,262208,4194368,65664,262272,524416,8388736,131328,524544,1048832,16777472,262656,1049088,2097664,525312,2098176,4195328,1050624,4196352,8390656,36864,2101248,8392704,16781312]
def targ (m : Nat) := allEdges.any (fun e => m &&& e == e)
def rest (m : Nat) := outsideEdges.any (fun e => m &&& e == e)
def active (m : Nat) := m.testBit 13 || m.testBit 14
def visible (m : Nat) (w : Source) :=
  (m &&& (parts[w.val]?.getD 0) != 0) &&
    (m &&& (selectors[w.val]?.getD 0) == (selectors[w.val]?.getD 0))
def bank (m : Nat) := List.ofFn (visible m)
theorem source_certificate : ∀ (i : Probe) (w : Source),
    (visible (lo i) w ≠ visible (hi i) w ↔ w.val=changed i) := by decide +kernel
theorem label_unique : Function.Injective changed := by
  intro i j
  exact (by decide +kernel : ∀ i j : Probe, changed i=changed j → i=j) i j
theorem rows : ∀ i : Probe, targ (lo i)=false ∧ targ (hi i)=true ∧
    rest (lo i)=false ∧ rest (hi i)=false ∧ active (lo i)=true ∧ active (hi i)=true := by decide +kernel
theorem physical (gs : List Gate) (root : Nat) (fan : ∀ g∈gs,g.inputs.length≤2)
    (ok : ∀ m : Nat,(rest m || (active m && (run gs (bank m)).getD root false))=targ m) :
    8 + inverters gs ≤ gs.length := by
  have atWire (m w : Nat) (h : w<145) :
      (bank m).getD w false=visible m ⟨w,h⟩ := by
    simp only [bank,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
    simp [h]
  have same (m w : Nat) (h : 145≤w) : (bank m).getD w false=false := by
    apply List.getD_eq_default
    simpa [bank] using h
  have uniq (w : Nat) (i j : Probe)
      (a : (bank (lo i)).getD w false ≠ (bank (hi i)).getD w false)
      (b : (bank (lo j)).getD w false ≠ (bank (hi j)).getD w false) : i=j := by
    by_cases h : w<145
    · rw [atWire _ _ h,atWire _ _ h] at a b
      apply label_unique
      exact ((source_certificate i ⟨w,h⟩).mp a).symm.trans ((source_certificate j ⟨w,h⟩).mp b)
    · exact False.elim (a ((same _ _ (by omega)).trans (same _ _ (by omega)).symm))
  have hp := price (k:=9) (m:=145) (fun i=>bank (lo i)) (fun i=>bank (hi i))
    (fun i=>by simp [bank]) uniq gs fan root (fun i=>by
      obtain ⟨n,y,rl,rh,al,ah⟩ := rows i
      have l := ok (lo i)
      have h := ok (hi i)
      simp only [rl,al,n,Bool.true_and,Bool.false_or] at l
      simp only [rh,ah,y,Bool.true_and,Bool.false_or] at h
      rw [l,h]
      decide)
  have hm := mass_split gs
  omega
end PEqualNP.Outside.L_meta_9737.SharedPairBank
