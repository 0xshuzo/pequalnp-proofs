import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_10009.SharedMask
abbrev Pattern := Nat × Nat
def Fits (s : Nat) (p : Pattern) : Prop := (s &&& p.1) = p.2
def agree (p q : Pattern) : Bool := (p.2 &&& q.1) == (q.2 &&& p.1)
theorem fitPair {s : Nat} {p q : Pattern} (hp : Fits s p) (hq : Fits s q) :
    agree p q = true := by
  unfold agree
  apply beq_iff_eq.mpr
  unfold Fits at hp hq
  rw [← hp, ← hq]
  rw [Nat.and_assoc, Nat.and_assoc, Nat.and_comm p.1 q.1]
def explore (old : List Pattern) : List (List Pattern) → Bool
  | [] => true
  | menu :: rest => menu.any fun p =>
      old.all (agree p) && explore (p :: old) rest
theorem exploreOfFits (s : Nat) (menus : List (List Pattern)) (old : List Pattern)
    (ho : ∀ p ∈ old, Fits s p) (hm : ∀ a ∈ menus, ∃ p ∈ a, Fits s p) :
    explore old menus = true := by
  induction menus generalizing old with
  | nil => rfl
  | cons menu rest ih =>
    obtain ⟨p,mem,fit⟩ := hm _ (List.mem_cons_self ..)
    apply List.any_eq_true.mpr
    refine ⟨p,mem,?_⟩
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply List.all_eq_true.mpr
      intro q hq
      exact fitPair fit (ho _ hq)
    · apply ih
      · intro q hq
        rcases List.mem_cons.mp hq with eq | tail
        · simpa [eq] using fit
        · exact ho q tail
      · exact fun a ha => hm a (List.mem_cons_of_mem _ ha)
def rowMenus : List (List Pattern) := [
  [(34243968, 33024), (34243968, 131072), (34243968, 131456), (34243968, 132224), (34243968, 163968), (34243968, 165120), (34243968, 524288), (34243968, 557056), (34243968, 688128), (34243968, 33555712), (34243968, 33685632), (34243968, 33686528), (34243968, 34078720), (34243968, 34209792)],
  [(571868176, 1024), (571868176, 263168), (571868176, 394240), (571868176, 1048592), (571868176, 1180672), (571868176, 33555472), (571868176, 33685504), (571868176, 33686528), (571868176, 33817616), (571868176, 34865152), (571868176, 536871936), (571868176, 537003008), (571868176, 537133072), (571868176, 537920512), (571868176, 537920528)],
  [(93324305, 1), (93324305, 17), (93324305, 1040), (93324305, 1048576), (93324305, 1048593), (93324305, 9437200), (93324305, 9438208), (93324305, 16777217), (93324305, 17825793), (93324305, 26214400), (93324305, 68158480), (93324305, 76546048), (93324305, 83887104), (93324305, 84934656)],
  [(210075652, 294912), (210075652, 327680), (210075652, 8454144), (210075652, 67108864), (210075652, 67141632), (210075652, 67141636), (210075652, 67371012), (210075652, 67436544), (210075652, 75497476), (210075652, 75759616), (210075652, 134250496), (210075652, 142606336), (210075652, 201392132), (210075652, 201424896), (210075652, 209715204)],
  [(285933577, 1), (285933577, 589824), (285933577, 589833), (285933577, 655361), (285933577, 655369), (285933577, 16777216), (285933577, 16777225), (285933577, 16842761), (285933577, 17432577), (285933577, 268435457), (285933577, 268435465), (285933577, 268500992), (285933577, 268500993), (285933577, 268566528), (285933577, 268566529)],
  [(754983048, 8200), (754983048, 8320), (754983048, 16777216), (754983048, 16777224), (754983048, 16777344), (754983048, 16785536), (754983048, 67108872), (754983048, 83894272), (754983048, 150994952), (754983048, 150995072), (754983048, 218103808), (754983048, 536871040), (754983048, 553648136), (754983048, 620765184), (754983048, 687865856), (754983048, 738197504)]
]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
theorem rowReject : explore [] rowMenus = false := by decide +kernel
theorem rowImpossible (s : Nat) (h : ∀ a ∈ rowMenus, ∃ p ∈ a, Fits s p) : False := by
  have e := exploreOfFits s rowMenus [] (by simp) h
  rw [rowReject] at e
  contradiction
def colMenus : List (List Pattern) := [
  [(1150288080, 144), (1150288080, 1048704), (1150288080, 8388608), (1150288080, 8388688), (1150288080, 9437312), (1150288080, 67108928), (1150288080, 75497472), (1150288080, 75497600), (1150288080, 1073741840), (1150288080, 1082130432), (1150288080, 1082130496), (1150288080, 1083179024)],
  [(546309764, 128), (546309764, 640), (546309764, 1028), (546309764, 1048576), (546309764, 1049092), (546309764, 1049600), (546309764, 1049604), (546309764, 1050240), (546309764, 8388736), (546309764, 9437312), (546309764, 9437696), (546309764, 537919488), (546309764, 537919492), (546309764, 546308096)],
  [(1749291072, 64), (1749291072, 266240), (1749291072, 4194368), (1749291072, 4460608), (1749291072, 134217792), (1749291072, 536875072), (1749291072, 537133120), (1749291072, 671088640), (1749291072, 1073745920), (1749291072, 1077936128), (1749291072, 1077936192), (1749291072, 1207959616), (1749291072, 1212153920)],
  [(646201600, 262400), (646201600, 33570816), (646201600, 33816576), (646201600, 75497472), (646201600, 536870912), (646201600, 536871168), (646201600, 536887552), (646201600, 537133312), (646201600, 545259520), (646201600, 545521664), (646201600, 570441984), (646201600, 603996160), (646201600, 637534208)],
  [(33561109, 4), (33561109, 17), (33561109, 20), (33561109, 512), (33561109, 517), (33561109, 532), (33561109, 2049), (33561109, 2052), (33561109, 2564), (33561109, 4100), (33561109, 4101), (33561109, 4116), (33561109, 33554436), (33561109, 33554437), (33561109, 33556480), (33561109, 33558532)]
]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
theorem colReject : explore [] colMenus = false := by decide +kernel
theorem colImpossible (s : Nat) (h : ∀ a ∈ colMenus, ∃ p ∈ a, Fits s p) : False := by
  have e := exploreOfFits s colMenus [] (by simp) h
  rw [colReject] at e
  contradiction
end PEqualNP.Outside.L_meta_10009.SharedMask

namespace PEqualNP.Outside.L_meta_10009.SharedMask
abbrev V := Fin 31
abbrev T := Fin 19
abbrev Box := Finset V × Finset V
def members (a : Nat) : Finset V := Finset.univ.filter (fun i => a.testBit i.val)
def highBit {a k : Nat} (small : a < 2^31) (big : ¬ k < 31) : a.testBit k=false :=
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega)))
def atFlag (m : V → V → Bool) (p l : V) (a : Nat) : Prop :=
    a.testBit p.val=true ∧ ∀ i : V,m i l=true → a.testBit i.val=false
instance (m : V → V → Bool) (p l : V) (a : Nat) : Decidable (atFlag m p l a) := by unfold atFlag; infer_instance
theorem makePattern (m : V → V → Bool) {p l : V} {d u : Nat}
    (hd : ∀ i : V,d.testBit i.val = (decide (i=p) || m i l))
    (hu : ∀ i : V,u.testBit i.val = decide (i=p))
    (small : d < 2^31 ∧ u < 2^31) (s a : Nat) (hit : atFlag m p l (s ^^^ a)) :
    Fits s (d,(a &&& d) ^^^ u) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor,Nat.testBit_and]
  by_cases hi : i < 31
  · let z : V := ⟨i,hi⟩
    change (s.testBit z.val && d.testBit z.val) = _
    rw [hd z,hu z]
    by_cases eq : z=p
    · subst p
      obtain ⟨yes,_⟩ := hit
      rw [Nat.testBit_xor] at yes
      cases x : s.testBit z.val <;> cases y : a.testBit z.val <;> simp_all [z]
    · cases hinc : m z l
      · simp [eq,hinc]
      · have no := hit.2 z hinc
        rw [Nat.testBit_xor] at no
        cases x : s.testBit z.val <;> cases y : a.testBit z.val <;> simp_all [z]
  · simp [highBit small.1 hi,highBit small.2 hi]
theorem fromBoxes (m : V→V→Bool) (stock : T→Nat) (s : Nat) (family : List Box)
    (legal : ∀ b ∈ family,∀ i ∈ b.1,∀ j ∈ b.2,m i j=false)
    (cover : ∀ i j,m i j=false → ∃ b ∈ family,i∈b.1 ∧ j∈b.2)
    (sources : ∀ b ∈ family,∃ t : T,b.1=members (stock t) ∨ b.1=members (s ^^^ stock t))
    {p l : V} (blank : m p l=false) : ∃ t,atFlag m p l (stock t) ∨ atFlag m p l (s ^^^ stock t) := by
  obtain ⟨b,mem,hp,hl⟩ := cover _ _ blank
  obtain ⟨t,h⟩ := sources b mem
  have bound (a : Nat) (shape : b.1=members a) : atFlag m p l a := by
    constructor
    · simpa [shape,members] using hp
    · intro i hot
      cases v : a.testBit i.val
      · rfl
      · have inside : i ∈ b.1 := by simp [shape,members,v]
        have cold := legal b mem i inside l hl
        simp [hot] at cold
  exact ⟨t,h.imp (bound _) (bound _)⟩
def rowstock (h : T) : Nat := ([809517128, 1829405248, 16818375, 125109256, 1080048066, 310527750, 271745281, 940644373, 178274452, 27535880, 134857226, 34408529, 1074792080, 1078857732, 1417748480, 604304688, 34213928, 482347040, 1628438945] : List Nat).getD h.val 0
def rowrows (h : V) : Nat := ([1141899472, 136315297, 272630594, 545261188, 1090522376, 33561105, 67122210, 134244420, 268488840, 536977680, 1073955360, 427073, 854146, 1708292, 3416584, 6833168, 13666336, 27332672, 54665344, 109330688, 218661376, 437322752, 874645504, 1749291008, 1351098369, 554713091, 1109426182, 71368717, 142737434, 285474868, 570949736] : List Nat).getD h.val 0
def rowleft (h : Fin 6) : V := ([17, 10, 20, 26, 0, 24] : List V).getD h.val 0
def rowright (h : Fin 6) : V := ([14, 24, 30, 22, 23, 2] : List V).getD h.val 0
def rowdom (h : Fin 6) : Nat := ([34243968, 571868176, 93324305, 210075652, 285933577, 754983048] : List Nat).getD h.val 0
def rowsing (h : Fin 6) : Nat := ([131072, 1024, 1048576, 67108864, 1, 16777216] : List Nat).getD h.val 0
def rowboard (i j : V) := (rowrows i).testBit j.val
set_option maxRecDepth 8000 in
theorem rowdata : ∀ h : Fin 6,
    rowboard (rowleft h) (rowright h)=false ∧
    (∀ i : V,(rowdom h).testBit i.val = (decide (i=rowleft h) || rowboard i (rowright h))) ∧
    (∀ i : V,(rowsing h).testBit i.val = decide (i=rowleft h)) ∧
    (rowdom h < 2^31 ∧ rowsing h < 2^31) ∧
    ∀ t : T, ¬atFlag rowboard (rowleft h) (rowright h) (rowstock t) ∧
      (rowdom h,(rowstock t &&& rowdom h) ^^^ rowsing h) ∈ rowMenus.getD h.val [] := by
  decide +kernel
theorem rowAll (s : Nat) (family : List Box)
    (legal : ∀ b ∈ family,∀ i ∈ b.1,∀ j ∈ b.2,rowboard i j=false)
    (cover : ∀ i j,rowboard i j=false → ∃ b ∈ family,i∈b.1 ∧ j∈b.2)
    (sources : ∀ b ∈ family,∃ t : T,b.1=members (rowstock t) ∨ b.1=members (s ^^^ rowstock t)) : False := by
  apply rowImpossible s
  intro menu hm
  have deck : rowMenus = List.ofFn (fun h : Fin 6 => rowMenus.getD h.val []) := by decide +kernel
  rw [deck] at hm
  obtain ⟨h,rfl⟩ := List.mem_ofFn.mp hm
  obtain ⟨blank,hd,hu,small,slots⟩ := rowdata h
  obtain ⟨t,poss⟩ := fromBoxes rowboard rowstock s family legal cover sources blank
  exact ⟨_,(slots t).2,makePattern rowboard hd hu small s (rowstock t) (poss.resolve_left (slots t).1)⟩
def colstock (h : T) : Nat := ([1112129857, 135400064, 587563016, 266584, 1103102480, 101190660, 537143589, 572551168, 9076912, 69224490, 1359089730, 405340676, 284430467, 1209041941, 352413313, 746586176, 1480761384, 18375072, 6489346] : List Nat).getD h.val 0
def colrows (h : V) : Nat := ([184551458, 369102916, 738205832, 1476411664, 805339681, 1610679362, 1073875077, 266507, 533014, 1066028, 2132056, 4264112, 8528224, 17056448, 34112896, 68225792, 136451584, 272903168, 545806336, 1091612672, 35741697, 71483394, 142966788, 285933576, 571867152, 1143734304, 139984961, 279969922, 559939844, 1119879688, 92275729] : List Nat).getD h.val 0
def colleft (h : Fin 5) : V := ([23, 20, 6, 29, 2] : List V).getD h.val 0
def colright (h : Fin 5) : V := ([0, 3, 23, 19, 5] : List V).getD h.val 0
def coldom (h : Fin 5) : Nat := ([1150288080, 546309764, 1749291072, 646201600, 33561109] : List Nat).getD h.val 0
def colsing (h : Fin 5) : Nat := ([8388608, 1048576, 64, 536870912, 4] : List Nat).getD h.val 0
def colboard (i j : V) := (colrows i).testBit j.val
set_option maxRecDepth 8000 in
theorem coldata : ∀ h : Fin 5,
    colboard (colleft h) (colright h)=false ∧
    (∀ i : V,(coldom h).testBit i.val = (decide (i=colleft h) || colboard i (colright h))) ∧
    (∀ i : V,(colsing h).testBit i.val = decide (i=colleft h)) ∧
    (coldom h < 2^31 ∧ colsing h < 2^31) ∧
    ∀ t : T, ¬atFlag colboard (colleft h) (colright h) (colstock t) ∧
      (coldom h,(colstock t &&& coldom h) ^^^ colsing h) ∈ colMenus.getD h.val [] := by
  decide +kernel
theorem colAll (s : Nat) (family : List Box)
    (legal : ∀ b ∈ family,∀ i ∈ b.1,∀ j ∈ b.2,colboard i j=false)
    (cover : ∀ i j,colboard i j=false → ∃ b ∈ family,i∈b.1 ∧ j∈b.2)
    (sources : ∀ b ∈ family,∃ t : T,b.1=members (colstock t) ∨ b.1=members (s ^^^ colstock t)) : False := by
  apply colImpossible s
  intro menu hm
  have deck : colMenus = List.ofFn (fun h : Fin 5 => colMenus.getD h.val []) := by decide +kernel
  rw [deck] at hm
  obtain ⟨h,rfl⟩ := List.mem_ofFn.mp hm
  obtain ⟨blank,hd,hu,small,slots⟩ := coldata h
  obtain ⟨t,poss⟩ := fromBoxes colboard colstock s family legal cover sources blank
  exact ⟨_,(slots t).2,makePattern colboard hd hu small s (colstock t) (poss.resolve_left (slots t).1)⟩
end PEqualNP.Outside.L_meta_10009.SharedMask
