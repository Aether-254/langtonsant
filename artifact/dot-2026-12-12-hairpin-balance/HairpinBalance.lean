import HairpinPump

/-!
# A finite inventory for the fixed-endpoint pump

The two endpoint masks only require a constant pool of static ink off
the path. On the variable part, padding by marks not used on the tape
affects both endpoints equally.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Pump.Balance
open TimeReversal Onset Onset.Cost Plate Plane

variable {k l : Nat} {p : Point} {X : List Point} {w : Tape} {b : Bool}

def marks (b : Bool) (w : Tape) := ids (w.filter fun m => m.2 == b)

theorem mem_marks : p ∈ marks b w ↔ (p,b) ∈ w := by
  rw [marks,ids_mem]
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨he,ha⟩ := List.mem_filter.mp h
    have : a=b := eq_of_beq ha
    exact this ▸ he
  · exact fun h => ⟨b,List.mem_filter.mpr ⟨h,by simp⟩⟩

theorem clean_marks (h : (ids w).Nodup) : (marks b w).Nodup :=
  List.Nodup.sublist (List.Sublist.map Prod.fst List.filter_sublist) h

theorem marks_add (b : Bool) (w z : Tape) :
    marks b (w++z)=marks b w++marks b z := by
  simp only [marks,List.filter_append,ids_add]

theorem marks_up (b : Bool) (w : Tape) :
    (marks b (w.map up)).length=(marks b w).length := by
  simp only [marks,ids,List.length_map,List.filter_map] <;> rfl

theorem ribbon_ink (b : Bool) (k : Nat) :
    (marks b (ribbon k)).length=(if b then 5 else 4)+2*k := by
  induction k with
  | zero => cases b <;> rfl
  | succ k ih =>
    have ha : (marks b beginLeg).length=1 := by cases b <;> rfl
    have hb : (marks b endLeg).length=1 := by cases b <;> rfl
    rw [ribbon,marks_add,marks_add,List.length_append,List.length_append,marks_up,ih,ha,hb]
    omega

theorem all_ink (b : Bool) (k : Nat) :
    (marks b (all k)).length=(if b then 9 else 11)+2*k := by
  rw [all,marks_add,marks_add,List.length_append,List.length_append,ribbon_ink]
  have hb : (marks b leading).length+(marks b ending).length=(if b then 4 else 7) := by
    cases b <;> rfl
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hb ⊢ <;> omega

def bank := (first ++ last.map (addPoint tip)).eraseDups.filter
  (fun p => decide (p ∉ ids fixed))

theorem bank_mem : p ∈ bank ↔ reserve p=true ∧ p ∉ ids fixed := by
  simp only [bank,List.mem_filter,decide_eq_true_iff,List.mem_eraseDups,List.mem_append,
    List.mem_map,reserve]
  apply and_congr_left'
  apply or_congr_right
  constructor
  · rintro ⟨q,hq,rfl⟩
    rwa [subPoint_addPoint]
  · exact fun h => ⟨_,h,addPoint_subPoint _ _⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 300000 in
theorem bank_data : bank.Nodup ∧ bank.length=24 ∧ (5,3) ∈ bank ∧ (-6,-3) ∈ bank ∧
    ∀ p ∈ bank, -6≤p.1 ∧ p.1≤5 ∧ -3≤p.2 ∧ p.2≤4 := by decide +kernel

theorem outside (h : Zone p) : reserve p≠true := by
  intro he
  rw [reserve,decide_eq_true_iff] at he
  obtain ⟨a,b⟩ := corridor h
  exact he.elim (fun e => a (film_active (by decide) e))
    (fun e => b (film_active (by decide) e))

theorem untouched (h : p ∈ bank) (k : Nat) : p ∉ ids (all k) := by
  obtain ⟨hr,hf⟩ := bank_mem.mp h
  rw [fixed,ids_add,List.mem_append] at hf
  rw [all,ids_add,ids_add,List.mem_append,List.mem_append]
  rintro ((a|a)|a)
  · exact hf (Or.inl a)
  · exact outside ((sound k).2 p a) hr
  · exact hf (Or.inr a)

/-- Padding sites are legitimate on both outward masks and on the bridge. -/
structure Clear (k : Nat) (X : List Point) : Prop where
  clean : X.Nodup
  away : ∀ p ∈ X, Zone p ∧ p ∉ ids (all k)

def total (k : Nat) (X : List Point) (b : Bool) := marks b (all k) ++ bank ++ X

theorem total_unique (h : Clear k X) (b : Bool) : (total k X b).Nodup := by
  rw [total,List.nodup_append,List.nodup_append]
  refine ⟨⟨clean_marks (simple k),bank_data.1,?_⟩,h.clean,?_⟩
  · intro p hp q hq he
    subst p
    exact untouched hq k (ids_mem.mpr ⟨_,mem_marks.mp hp⟩)
  · intro p hp q hq he
    subst q
    obtain ⟨a,c⟩ := h.away _ hq
    rcases List.mem_append.mp hp with ht|ht
    · exact c (ids_mem.mpr ⟨_,mem_marks.mp ht⟩)
    · exact outside a (bank_mem.mp ht).1

theorem total_size (k : Nat) (X : List Point) (b : Bool) :
    (total k X b).length=bank.length+(if b then 9 else 11)+2*k+X.length := by
  rw [total,List.length_append,List.length_append,all_ink]
  omega

end LangtonsAnt.Bilateral.Hairpin.Pump.Balance

/-! ### Exact support lists at the two ordinary endpoints -/
namespace LangtonsAnt.Bilateral.Hairpin.Pump.Balance
open TimeReversal Onset Onset.Cost Plate Plane

variable {k l : Nat} {p : Point} {X : List Point} {w : Tape} {b : Bool}

def dye (k : Nat) (X : List Point) : Board := fun p =>
  if p ∈ X then true else input k p

def adorned (k : Nat) (X : List Point) :=
  reverseC (entered (dye k X) (0,0) .south)

theorem Clear.start (h : Clear k X) (ha : p ∈ ids (all k)) :
    dye k X p=input k p := by
  have hx : p ∉ X := fun hx => (h.away p hx).2 ha
  rw [dye,ite_eq_right hx]

theorem Clear.written (h : Clear k X) : Written (dye k X) (all k) := by
  intro m hm
  rw [h.start (List.mem_map.mpr ⟨m,hm,rfl⟩)]
  exact writes k _ hm

theorem Clear.completed (h : Clear k X) :
    Completed (dye k X) (0,1) .north (all k) tip .south :=
  (complete k).fire (simple k) h.written

theorem left_step (k : Nat) (X : List Point) :
    step (adorned k X)=entered (dye k X) (0,1) .north := by
  rw [adorned,step_reverseC]
  rfl

theorem arrive (k : Nat) (X : List Point) :
    run (adorned k X) (time k)=run (entered (dye k X) (0,1) .north) (all k).length := by
  rw [← duration,← step_run,left_step]

theorem origin_visit (k : Nat) : (0,0) ∈ ids (all k) := by
  apply in_fixed
  decide

theorem Clear.head (h : Clear k X) : dye k X (0,0)=true := by
  rw [h.start (origin_visit k),start_mask]

theorem Clear.total_mem (h : Clear k X) (b : Bool) (p : Point) :
    p ∈ total k X b ↔
      (p ∈ ids (all k) ∧ dye k X p=b) ∨ (p ∉ ids (all k) ∧ dye k X p=true) := by
  rw [total,List.mem_append,List.mem_append,mem_marks]
  by_cases hp : p ∈ ids (all k)
  · have hx : p ∉ X := fun e => (h.away _ e).2 hp
    have hu : p ∉ bank := fun e => untouched e k hp
    simp only [hp,not_true_eq_false,false_and,true_and,or_false,hx,hu]
    constructor
    · intro he
      exact h.written (p,b) he
    · intro he
      obtain ⟨a,ha⟩ := ids_mem.mp hp
      have ea : dye k X p=a := h.written _ ha
      exact (ea.symm.trans he) ▸ ha
  · have hm : (p,b) ∉ all k := fun he => hp (ids_mem.mpr ⟨_,he⟩)
    have hf : p ∉ ids fixed := fun he => hp (in_fixed he k)
    rw [bank_mem,dye,input,ite_eq_right hp]
    by_cases hx : p ∈ X <;> simp [hp,hm,hf,hx]

def Census (s : State) (n : Nat) :=
  ∃ xs : List Point, xs.Nodup ∧ xs.length=n ∧ ∀ p, s.board p=true ↔ p ∈ xs

theorem Census.finite {s : State} {n : Nat} (h : Census s n) : FiniteSupport s.board := by
  obtain ⟨xs,_,_,hs⟩ := h
  exact ⟨xs,fun p hp => (hs p).mp hp⟩

theorem Clear.in_list (h : Clear k X) : ∀ p,
    (adorned k X).board p=true ↔ p ∈ (total k X true).erase (0,0) := by
  have hu := total_unique h true
  intro p
  change flip (dye k X) (0,0) p=true ↔ _
  rw [hu.mem_erase_iff,h.total_mem]
  by_cases he : p=(0,0)
  · subst p
    simp [h.head]
  · rw [flip_other _ he]
    by_cases hp : p ∈ ids (all k) <;> simp [he,hp]

theorem Clear.out_list (h : Clear k X) : ∀ p,
    (run (adorned k X) (time k)).board p=true ↔ p ∈ total k X false := by
  intro p
  rw [arrive,h.completed.board,h.total_mem]
  by_cases hp : p ∈ ids (all k) <;> simp [hp]

theorem Clear.count_in (h : Clear k X) :
    Census (adorned k X) (bank.length+8+2*k+X.length) := by
  have hu := total_unique h true
  have ho : (0,0) ∈ total k X true := (h.total_mem _ _).mpr
    (Or.inl ⟨origin_visit k,h.head⟩)
  refine ⟨(total k X true).erase (0,0),hu.erase _,?_,?_⟩
  · rw [List.length_erase_of_mem ho,total_size,ite_eq_left (rfl : true=true)]
    omega
  exact h.in_list

theorem Clear.count_out (h : Clear k X) :
    Census (run (adorned k X) (time k)) (bank.length+11+2*k+X.length) := by
  refine ⟨total k X false,total_unique h false,?_,h.out_list⟩
  simpa only [Bool.false_eq_true,ite_false] using total_size k X false

end LangtonsAnt.Bilateral.Hairpin.Pump.Balance

/-! ### Retaining both exact clock minima under off-route padding -/
namespace LangtonsAnt.Bilateral.Hairpin.Pump.Balance
open TimeReversal Onset Onset.Cost Plate Plane

variable {k l : Nat} {p : Point} {X : List Point} {w : Tape} {b : Bool}

theorem Clear.initial (h : Clear k X) :
    (adorned k X).pos=(0,0) ∧ (adorned k X).dir=.west := by
  refine ⟨rfl,?_⟩
  change oppositeC (turn (dye k X (0,0)) .south)=.west
  rw [h.head]
  rfl

theorem Clear.terminal (h : Clear k X) :
    (run (adorned k X) (time k)).pos=tip ∧ (run (adorned k X) (time k)).dir=.south := by
  rw [arrive]
  exact ⟨h.completed.pos,h.completed.dir⟩

theorem Clear.still (h : Clear k X) (hp : p ∉ X) :
    (adorned k X).board p=(init k).board p ∧
    (run (adorned k X) (time k)).board p=(run (init k) (time k)).board p := by
  have he : dye k X p=input k p := by rw [dye,ite_eq_right hp]
  constructor
  · change flip (dye k X) (0,0) p=flip (input k) (0,0) p
    by_cases hx : p=(0,0)
    · subst p
      rw [flip_same,flip_same,he]
    · rw [flip_other _ hx,flip_other _ hx,he]
  · rw [arrive,arrival,postAt,h.completed.board,(event k).board,he]

theorem Clear.inward (h : Clear k X) : Cycle (reverseC (adorned k X)) 3 := by
  have he := rear k
  rw [adorned,reverseC_involutive]
  rw [init,reverseC_involutive] at he
  apply (centered (d:=.south) (by decide : 3<104) rfl rfl).mpr
  intro p hp
  have hx : p ∉ X := fun e => (corridor (h.away _ e).1).1 hp
  change dye k X p=true ↔ _
  rw [dye,ite_eq_right hx]
  exact (centered (d:=.south) (by decide : 3<104) rfl rfl).mp he p hp

theorem Clear.outward (h : Clear k X) : Cycle (run (adorned k X) (time k)) 81 := by
  have he := front k
  rw [centered_at (by decide : 81<104),(destination k).1,(destination k).2] at he
  rw [centered_at (by decide : 81<104),h.terminal.1,h.terminal.2]
  intro p hp
  have hx : p ∉ X := fun e => (corridor (h.away _ e).1).2 hp
  rw [(h.still hx).2]
  exact he p hp

theorem Clear.tails (h : Clear k X) : Joined (adorned k X) (time k) .west (-9) 0 := by
  have hb := Plane.frame (by decide : 3<104) h.inward
  have hf := Plane.frame (by decide : 81<104) h.outward
  constructor
  · rw [adorned,reverseC_involutive] at hb ⊢
    change Frame _ (orient 3 .south)
      (measure (orient 3 .south) (0,0)-rank 3) at hb
    rw [tags.1,tags.2.2.1] at hb
    exact hb
  · rw [h.terminal.1,h.terminal.2,tags.2.1,tags.2.2.2.1] at hf
    exact hf

theorem Clear.forward (h : Clear k X) : readColor (adorned k X) (time k-1)=true := by
  let a : Tape := [((-6,1),true),((-5,1),false),((-5,0),false)]
  let u : Tape := leading ++ ribbon k ++ a
  have hx : all k=u++[((-6,0),true)] := by
    simp only [u,all,List.append_assoc];rfl
  have hh : time k-1=1+u.length := by
    have hu := duration k
    rw [hx,List.length_append,show ([((-6,0),true)] : Tape).length=1 by rfl] at hu
    omega
  rw [hh,← read_after]
  change readColor (step (adorned k X)) u.length=true
  rw [left_step]
  exact h.completed.reads u ((-6,0),true) [] hx

theorem Clear.backward (h : Clear k X) :
    readColor (returning (adorned k X) (time k)) (time k-1)=true := by
  have he : readColor (adorned k X) 1=false := by
    have hh : dye k X (0,1)=false := h.written ((0,1),false) List.mem_cons_self
    rw [readColor,show run (adorned k X) 1=step (adorned k X) by rfl,left_step]
    exact hh
  have hx := read_reverseC_run (adorned k X) 1 (time k-1)
  rw [show 1+(time k-1)=time k by unfold time;omega,he] at hx
  exact hx

theorem Clear.exact (h : Clear k X) : Fixed (adorned k X) (time k) := by
  have ht : 0<time k := by unfold time;omega
  have hf := mismatch ht (by decide : 0<81) (by decide) h.outward
    h.tails.right.law (by rw [tags.2.2.2.2.2];exact h.forward)
  have hr : run (returning (adorned k X) (time k)) (time k)=reverseC (adorned k X) :=
    reverse_after _ _
  have hb := mismatch (s:=returning (adorned k X) (time k)) (v:=(2,-2))
    ht (by decide : 0<3) (by decide)
    (by rw [hr];exact h.inward) (by rw [hr];exact h.tails.left.law)
    (by rw [tags.2.2.2.2.1];exact h.backward)
  exact ⟨⟨h.count_in.finite,h.tails,hf.1,hb.1⟩,h.initial,h.terminal,
    h.inward,h.outward,hf.2,hb.2⟩

end LangtonsAnt.Bilateral.Hairpin.Pump.Balance

/-! ### Remote stock and a common extreme point -/
namespace LangtonsAnt.Bilateral.Hairpin.Pump.Balance
open TimeReversal Onset Onset.Cost Plate Plane

variable {k l : Nat} {p : Point} {X : List Point} {w : Tape} {b : Bool}

variable {H : Int} {M : Nat}

theorem ribbon_top (hp : p ∈ ids (ribbon k)) : p.2≤(k:Int)+3 := by
  induction k generalizing p with
  | zero =>
    have hz : ∀ q ∈ ids cap, q.2≤3 := by decide
    exact hz _ hp
  | succ k ih =>
    rw [ribbon,ids_add,ids_add,lifted_ids,List.mem_append,List.mem_append] at hp
    rcases hp with (ha|ha)|ha
    · have hz : ∀ q ∈ ids beginLeg, q.2≤1 := by decide
      have := hz _ ha
      omega
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
      have := ih hq
      unfold lift
      omega
    · have hz : ∀ q ∈ ids endLeg, q.2≤2 := by decide
      have := hz _ ha
      omega

theorem all_top (hp : p ∈ ids (all k)) : p.2≤(k:Int)+3 := by
  rw [all,ids_add,ids_add,List.mem_append,List.mem_append] at hp
  rcases hp with (a|a)|a
  · have hz : ∀ q ∈ ids leading, q.2≤1 := by decide
    have := hz _ a
    omega
  · exact ribbon_top a
  · have hz : ∀ q ∈ ids ending, q.2≤1 := by decide
    have := hz _ a
    omega

def dotAt (y : Nat) : Point := (-2-(y:Int),y)
def flag (M : Nat) := dotAt (M+8)
def price (k : Nat) := bank.length+9+2*k
def stock (k M : Nat) :=
  flag M :: (List.range (M-price k)).map (fun i => dotAt (k+4+i))

theorem stock_length (k M : Nat) : (stock k M).length=M-price k+1 := by
  simp only [stock,List.length_cons,List.length_map,List.length_range]

theorem stock_shape (hp : p ∈ stock k M) (ha : price k≤M) :
    Zone p ∧ (k:Int)+4≤p.2 ∧ (p=flag M ∨ p.2≤(M:Int)+3) := by
  have he : k+9≤price k := by unfold price;omega
  rcases List.mem_cons.mp hp with hf|hf
  · subst p
    refine ⟨Or.inr (Or.inl ?_),?_,Or.inl rfl⟩ <;>
      simp only [flag,dotAt,weight] <;> omega
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
    rw [List.mem_range] at hi
    refine ⟨Or.inr (Or.inl ?_),?_,Or.inr ?_⟩ <;>
      simp only [dotAt,weight] <;> omega

theorem stock_clear (ha : price k≤M) : Clear k (stock k M) := by
  constructor
  · apply List.nodup_cons.mpr
    constructor
    · intro hh
      obtain ⟨i,hi,e⟩ := List.mem_map.mp hh
      rw [List.mem_range] at hi
      have he : k+9≤price k := by unfold price;omega
      have hy := congrArg Prod.snd e
      simp only [flag,dotAt] at hy
      omega
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ List.nodup_range
      intro i j hij e
      have hy := congrArg Prod.snd e
      simp only [dotAt] at hy
      omega
  · intro p hp
    obtain ⟨hz,hy,_⟩ := stock_shape hp ha
    refine ⟨hz,fun he => ?_⟩
    have := all_top he
    omega

def startAt (k M : Nat) := adorned k (stock k M)
def endAt (k M : Nat) := run (startAt k M) (time k)

theorem stocked (ha : price k≤M) :
    Fixed (startAt k M) (time k) ∧ Census (startAt k M) M ∧ Census (endAt k M) (M+3) := by
  have h := stock_clear ha
  have hi := h.count_in
  have ho := h.count_out
  rw [stock_length,show bank.length+8+2*k+(M-price k+1)=M by unfold price at *;omega] at hi
  rw [stock_length,show bank.length+11+2*k+(M-price k+1)=M+3 by unfold price at *;omega] at ho
  exact ⟨h.exact,hi,ho⟩

end LangtonsAnt.Bilateral.Hairpin.Pump.Balance

/-! ### The same exact rectangle at all four endpoints -/
namespace LangtonsAnt.Bilateral.Hairpin.Pump.Balance
open TimeReversal Onset Onset.Cost Plate Plane

variable {k l : Nat} {p : Point} {X : List Point} {w : Tape} {b : Bool}

variable {M : Nat} {s r : State}

def Covers (s : State) (a b c d : Int) := ∀ p, s.board p=true →
  a≤p.1 ∧ p.1≤b ∧ c≤p.2 ∧ p.2≤d

/-- Every comparison, including start versus end, uses the same box. -/
def Box (s : State) (M : Nat) := ∀ a b c d, Covers s a b c d ↔
  a≤ -(M:Int)-10 ∧ 5≤b ∧ c≤ -3 ∧ (M:Int)+8≤d

def InBox (M : Nat) (p : Point) :=
  -(M:Int)-10≤p.1 ∧ p.1≤5 ∧ -3≤p.2 ∧ p.2≤(M:Int)+8

theorem price_eq (k : Nat) : price k=33+2*k := by
  rw [price,bank_data.2.1] <;> rfl

theorem bound (ha : price k≤M) (hp : p ∈ total k (stock k M) b) : InBox M p := by
  have he : k+33≤M := by rw [price_eq] at ha;omega
  unfold InBox
  rw [total,List.mem_append,List.mem_append] at hp
  rcases hp with (hm|hb)|hs
  · have hq : p ∈ ids (all k) := ids_mem.mpr ⟨_,mem_marks.mp hm⟩
    by_cases hf : p ∈ ids fixed
    · have h : ∀ q ∈ ids fixed, -6≤q.1 ∧ q.1≤1 ∧ -1≤q.2 ∧ q.2≤1 := by decide
      have := h p hf
      omega
    have hy := all_top hq
    have hr : p ∈ ids (ribbon k) := by
      rw [all,ids_add,ids_add,List.mem_append,List.mem_append] at hq
      rw [fixed,ids_add,List.mem_append] at hf
      rcases hq with (h|h)|h
      · exact (hf (Or.inl h)).elim
      · exact h
      · exact (hf (Or.inr h)).elim
    have hz := (sound k).2 _ hr
    unfold Zone weight at hz
    omega
  · have := bank_data.2.2.2.2 p hb
    omega
  · obtain ⟨hz,hy,hz'⟩ := stock_shape hs ha
    rcases hz' with h|h
    · subst p
      simp only [flag,dotAt]
      omega
    · unfold Zone weight at hz
      omega

theorem box_of_edges (ha : price k≤M)
    (hin : ∀ p, s.board p=true → p ∈ total k (stock k M) b)
    (hedge : ∀ p, p≠(0,0) → p ∈ bank ∨ p ∈ stock k M → s.board p=true) :
    Box s M := by
  intro a u c d
  constructor
  · intro h
    have hn : flag M≠(0,0) := by
      intro e
      have hy := congrArg Prod.snd e
      simp only [flag,dotAt] at hy
      omega
    have hf := h _ (hedge _ hn (Or.inr List.mem_cons_self))
    have hr := h (5,3) (hedge _ (by decide) (Or.inl bank_data.2.2.1))
    have hl := h (-6,-3) (hedge _ (by decide) (Or.inl bank_data.2.2.2.1))
    simp only [flag,dotAt] at hf
    omega
  · intro he p hp
    have := bound ha (hin p hp)
    unfold InBox at this
    omega

theorem edges_mem (h : p ∈ bank ∨ p ∈ stock k M) : p ∈ total k (stock k M) b := by
  rw [total,List.mem_append,List.mem_append]
  exact h.imp Or.inr id

theorem rectangles (ha : price k≤M) :
    Box (startAt k M) M ∧ Box (endAt k M) M := by
  have h := stock_clear ha
  constructor
  · apply box_of_edges (b:=true) ha
    · exact fun p hp => List.mem_of_mem_erase ((h.in_list p).mp hp)
    · intro p hn he
      apply (h.in_list p).mpr
      exact (total_unique h true).mem_erase_iff.mpr ⟨hn,edges_mem he⟩
  · apply box_of_edges (b:=false) ha
    · exact fun p hp => (h.out_list p).mp hp
    · exact fun p _ he => (h.out_list p).mpr (edges_mem he)

end LangtonsAnt.Bilateral.Hairpin.Pump.Balance

/-! ### A progression of distinct minimum times at one prescribed cost -/
namespace LangtonsAnt.Bilateral.Hairpin.Pump.Balance
open TimeReversal Onset Onset.Cost Plate Plane

variable {k l : Nat} {p : Point} {X : List Point} {w : Tape} {b : Bool}

variable {H : Int} {M : Nat}

/-- The hidden-stock modification leaves all observed cells unchanged. -/
theorem clear_view (ha : price k≤M) (hb : H≤k) (hp : Visible H p) :
    (startAt k M).board p=(init k).board p ∧
    (endAt k M).board p=(run (init k) (time k)).board p := by
  apply (stock_clear ha).still
  intro hx
  obtain ⟨hz,hy,_⟩ := stock_shape hx ha
  rcases hp with he|he
  · omega
  · exact he hz

theorem same_views (ha : price k≤M) (hb : price l≤M)
    (hc : H≤k) (hd : H≤l) :
    SameView H (startAt k M) (startAt l M) ∧ SameView H (endAt k M) (endAt l M) := by
  obtain ⟨f,g⟩ := stability hc hd
  have a := (stock_clear ha).initial
  have b := (stock_clear hb).initial
  have c := (stock_clear ha).terminal
  have d := (stock_clear hb).terminal
  exact ⟨⟨a.1.trans b.1.symm,a.2.trans b.2.symm,fun p hp =>
      (clear_view ha hc hp).1.trans ((f.cells p hp).trans (clear_view hb hd hp).1.symm)⟩,
    ⟨c.1.trans d.1.symm,c.2.trans d.2.symm,fun p hp =>
      (clear_view ha hc hp).2.trans ((g.cells p hp).trans (clear_view hb hd hp).2.symm)⟩⟩

structure Twins (H : Int) (M : Nat) (s r : State) (t u : Nat) : Prop where
  left : Fixed s t
  right : Fixed r u
  leftIn : Census s M
  rightIn : Census r M
  leftOut : Census (run s t) (M+3)
  rightOut : Census (run r u) (M+3)
  seenIn : SameView H s r
  seenOut : SameView H (run s t) (run r u)
  boxIn : Box s M ∧ Box r M
  boxOut : Box (run s t) M ∧ Box (run r u) M

/-- For a fixed H and a fixed M, all admissible k in this interval work
simultaneously. The states depend only on k and M, not on their partners. -/
theorem simultaneous (ha : 33+2*k≤M) (hb : 33+2*l≤M)
    (hc : H≤k) (hd : H≤l) :
    Twins H M (startAt k M) (startAt l M) (21+4*k) (21+4*l) := by
  rw [← price_eq] at ha hb
  obtain ⟨ia,ca,da⟩ := stocked ha
  obtain ⟨ib,cb,db⟩ := stocked hb
  obtain ⟨fa,ga⟩ := rectangles ha
  obtain ⟨fb,gb⟩ := rectangles hb
  obtain ⟨hs,he⟩ := same_views ha hb hc hd
  exact ⟨ia,ib,ca,cb,da,db,hs,he,⟨fa,fb⟩,⟨ga,gb⟩⟩

/-- For any target separation, the examples exist at *every sufficiently
large prescribed* global number of initially black cells. -/
theorem delayed_equal (H : Int) (N : Nat) :
    ∃ B t u, N<t ∧ t+N<u ∧ ∀ M, B≤M → ∃ s r, Twins H M s r t u := by
  let k := H.toNat+N+1
  let l := k+N+1
  refine ⟨33+2*l,21+4*k,21+4*l,by unfold k;omega,by unfold l;omega,?_⟩
  intro M hm
  have ha : 33+2*k≤M := by unfold l at hm;omega
  exact ⟨_,_,simultaneous ha hm (by unfold k;omega) (by unfold l k;omega)⟩

end LangtonsAnt.Bilateral.Hairpin.Pump.Balance

/-!
# Sharp additive error restricted to this displayed progression
-/
namespace LangtonsAnt.Bilateral.Hairpin.Pump.Balance
open TimeReversal Onset Onset.Cost Plate Plane

variable {k l : Nat} {p : Point} {X : List Point} {w : Tape} {b : Bool}

variable {H : Int} {M : Nat} {s r : State} {t u : Nat}

theorem clock_unique (a : Physical s t) (b : Physical s u) : t=u := by
  obtain ⟨q,v,hq,hv⟩ := a.1
  obtain ⟨j,w,hj,hw⟩ := b.1
  exact Nat.le_antisymm (a.2 _ _ hj _ hw) (b.2 _ _ hq _ hv)

theorem Twins.distinct (h : Twins H M s r t u) (hneq : t≠u) :
    s≠r ∧ run s t≠run r u := by
  constructor
  · intro e
    subst r
    exact hneq (clock_unique h.left.witness.forward h.right.witness.forward)
  · intro e
    have h' := h.right.witness.backward
    rw [returning,← e] at h'
    exact hneq (clock_unique h.left.witness.backward h')

/-- An estimator cannot distinguish pairs whose ordinary endpoint
views, counts and rectangles agree as prescribed. No computability
or efficiency constraint is imposed. -/
def Observable (H : Int) (M : Nat) (f : State → State → Nat) :=
  ∀ s r x y, SameView H s r → SameView H x y →
    Census s M → Census r M → Census x (M+3) → Census y (M+3) →
    Box s M → Box r M → Box x M → Box y M → f s x=f r y

theorem Twins.indistinguishable {f : State → State → Nat}
    (h : Twins H M s r t u) (hf : Observable H M f) :
    f s (run s t)=f r (run r u) :=
  hf _ _ _ _ h.seenIn h.seenOut h.leftIn h.rightIn h.leftOut h.rightOut
    h.boxIn.1 h.boxIn.2 h.boxOut.1 h.boxOut.2

def Accuracy (H : Int) (M E : Nat) :=
  ∃ f, Observable H M f ∧ ∀ k : Nat, H≤k → 33+2*k≤M →
    f (startAt k M) (endAt k M) ≤ 21+4*k+E ∧
    21+4*k ≤ f (startAt k M) (endAt k M)+E

/-- The midpoint attains the optimal worst error on the progression.
Natural subtraction makes the empty and singleton cases cost zero. -/
theorem minimax (H : Int) (M E : Nat) :
    Accuracy H M E ↔ 2*((M-33)/2-H.toNat)≤E := by
  let lo := H.toNat
  let hi := (M-33)/2
  change Accuracy H M E ↔ 2*(hi-lo)≤E
  constructor
  · rintro ⟨f,hf,he⟩
    by_cases hd : lo<hi
    · have ha : H≤lo := by unfold lo;omega
      have hb : H≤hi := by omega
      have hc : 33+2*hi≤M := by unfold hi at *;omega
      have ht : 33+2*lo≤M := by omega
      have h := (simultaneous ht hc ha hb).indistinguishable hf
      change f (startAt lo M) (endAt lo M)=f (startAt hi M) (endAt hi M) at h
      have hx := (he _ ha ht).1
      have hy := (he _ hb hc).2
      omega
    · omega
  · intro he
    refine ⟨fun _ _ => 21+2*(lo+hi),?_,?_⟩
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _
      rfl
    intro k hk hm
    have ha : lo≤k := by unfold lo;omega
    have hb : k≤hi := by unfold hi;omega
    change 21+2*(lo+hi)≤21+4*k+E ∧ 21+4*k≤21+2*(lo+hi)+E
    omega

end LangtonsAnt.Bilateral.Hairpin.Pump.Balance
