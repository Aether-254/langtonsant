import RibbonFlight

/-!
# Actual step among simultaneous alternatives

A witness can follow whichever bit corresponds to the actual board.
The checker need not compute any direction or position of an actual
state: these appear only in the correctness relation.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
namespace Paint

def Ready (s : State) (f : Chart) (b : Batch) (i n : Nat) (next : Visit) : Prop :=
  ∃ r u v x y m : Nat, f.u s.pos=(u:Int) ∧ f.v s.pos=(v:Int) ∧
    Lane s f b i x y ∧ Nat.testBit m i=true ∧ n≤r ∧
    next r u v (face f s.dir) x y m=true

def Done (s : State) (f : Chart) (b : Batch) (i : Nat) (out : Finish) : Prop :=
  ∃ e x y m : Nat, f.u s.pos=(e:Int) ∧ Lane s f b i x y ∧ Nat.testBit m i=true ∧
    out e x y m=true

def Progress (s : State) (f : Chart) (b : Batch) (i n : Nat)
    (next : Visit) (out : Finish) : Prop :=
  if n=0 then Done s f b i out else Ready s f b i n next

variable {s : State} {f : Chart} {b : Batch} {i x y m u v n r : Nat}
  {next : Visit} {out : Finish}

theorem live (hm : m.testBit i=true) : Nat.beq m 0=false := by
  apply Bool.eq_false_iff.mpr
  rw [Ne,Nat.beq_eq]
  intro he;subst m;simp at hm

theorem Flight.take (h : Flight s f b (n+1))
    (hu : f.u s.pos=(u:Int)) (hv : f.v s.pos=(v:Int))
    (hl : Lane s f b i x y) (hm : m.testBit i=true) (hr : n+1≤r)
    (hit : takeStep next out r u v (face f (step s).dir) x y m=true) :
    Progress (step s) f b i n next out := by
  have ha := h.box 0 (by omega)
  change 0≤f.u s.pos ∧ f.u s.pos<32 ∧ 0≤f.v s.pos ∧ f.v s.pos<32 at ha
  have hs := hl.step h.perp hu hv (by omega) (by omega)
  have hd := move_axes h.perp (step s).dir s.pos
  change ((face f (step s).dir=0 ∧ f.u (step s).pos=f.u s.pos-1 ∧ f.v (step s).pos=f.v s.pos) ∨
    (face f (step s).dir=2 ∧ f.u (step s).pos=f.u s.pos+1 ∧ f.v (step s).pos=f.v s.pos) ∨
    (face f (step s).dir=1 ∧ f.u (step s).pos=f.u s.pos ∧ f.v (step s).pos=f.v s.pos+1) ∨
    (face f (step s).dir=3 ∧ f.u (step s).pos=f.u s.pos ∧ f.v (step s).pos=f.v s.pos-1)) at hd
  rw [takeStep,live hm,Bool.cond_false] at hit
  rw [Progress]
  split
  next he =>
    subst n
    have hz : f.v (step s).pos= -1 := h.tail.last.2.1
    rcases hd with hd|hd|hd|⟨hd,h1,h2⟩ <;> try omega
    have : v=0 := by omega
    subst v;rw [hd] at hit
    exact ⟨u,_,_,m,by omega,hs,hm,hit⟩
  next he =>
    have hp := h.tail.box 0 (by omega)
    change 0≤f.u (step s).pos ∧ f.u (step s).pos<32 ∧
      0≤f.v (step s).pos ∧ f.v (step s).pos<32 at hp
    rcases hd with ⟨hd,h1,h2⟩|⟨hd,h1,h2⟩|⟨hd,h1,h2⟩|⟨hd,h1,h2⟩
    · refine ⟨r-1,u-1,v,_,_,m,by omega,by omega,hs,hm,by omega,?_⟩
      rw [hd] at hit ⊢
      change (Nat.beq u 0 || next (r-1) (u-1) v 0 _ _ m)=true at hit
      rw [Bool.or_eq_true,Nat.beq_eq] at hit
      exact hit.resolve_left (by omega)
    · refine ⟨r-1,u+1,v,_,_,m,by omega,by omega,hs,hm,by omega,?_⟩
      rw [hd] at hit ⊢;exact hit
    · refine ⟨r-1,u,v+1,_,_,m,by omega,by omega,hs,hm,by omega,?_⟩
      rw [hd] at hit ⊢;exact hit
    refine ⟨r-1,u,v-1,_,_,m,by omega,by omega,hs,hm,by omega,?_⟩
    rw [hd] at hit ⊢
    change (bif Nat.beq v 0 then out u _ _ m else next (r-1) u (v-1) 3 _ _ m)=true at hit
    rw [show Nat.beq v 0=false from Bool.eq_false_iff.mpr (by rw [Ne,Nat.beq_eq];omega)] at hit
    exact hit

theorem Flight.white_or_black (h : Flight s f b (n+1))
    (hu : f.u s.pos=(u:Int)) (hv : f.v s.pos=(v:Int))
    (hl : Lane s f b i x y) (hm : m.testBit i=true) (hr : n+1≤r)
    (hvis : hidden b u v=false)
    (hit : fork b next out r u v (face f s.dir) x y m=true) :
    Progress (step s) f b i n next out := by
  have ha := h.box 0 (by omega)
  change 0≤f.u s.pos ∧ f.u s.pos<32 ∧ 0≤f.v s.pos ∧ f.v s.pos<32 at ha
  have hd := hl.read hu hv (by omega) (by omega) hm hvis
  have hb := h.budget.1
  rw [fork,Bool.or_eq_true,Nat.ble_eq,Nat.mul_eq,hvis,Bool.cond_false] at hit
  have ht := Bool.and_eq_true_iff.mp (hit.resolve_left (by omega))
  have hc : face f (step s).dir=rotate b.pos (s.board s.pos) (face f s.dir) := by
    rw [←h.plus,←face_turn h.perp];rfl
  cases he : s.board s.pos
  · have hm' : (Nat.xor m (dark b x m u v)).testBit i=true := by
      rw [Nat.xor_eq,Nat.testBit_xor,hm,hd,he];rfl
    exact h.take hu hv hl hm' hr (by rw [hc,he];exact ht.1)
  exact h.take hu hv hl (hd.trans he) hr (by rw [hc,he];exact ht.2)

theorem Ready.insisted {l : List Bool} (hn : 0<n)
    (h : Flight s f b (n+l.length)) (hw : Entry.reads s l.length=l)
    (ha : Ready s f b i (n+l.length) (insist b next l)) :
    Ready (run s l.length) f b i n next := by
  induction l generalizing s with
  | nil => exact ha
  | cons c cs ih =>
    rw [List.length_cons,Entry.reads_cons,List.cons.injEq] at hw
    rw [List.length_cons,show n+(cs.length+1)=n+cs.length+1 by omega] at h ha
    obtain ⟨r,u,v,x,y,m,hu,hv,hl,hm,hr,hit⟩ := ha
    have hz := h.box 0 (by omega)
    change 0≤f.u s.pos ∧ f.u s.pos<32 ∧ 0≤f.v s.pos ∧ f.v s.pos<32 at hz
    have hm' := hl.keeps hu hv (by omega) (by omega) hm hw.1
    have hc : face f (step s).dir=rotate b.pos c (face f s.dir) := by
      rw [←h.plus,←hw.1,←face_turn h.perp];rfl
    rw [insist] at hit
    have hh := h.take (next:=insist b next cs) (out:=fun _ _ _ _ => true)
      hu hv hl hm' hr (by rw [hc];exact hit)
    rw [Progress,ite_eq_right (show ¬n+cs.length=0 by omega)] at hh
    rw [List.length_cons,show cs.length+1=1+cs.length by omega,run_add]
    exact ih h.tail hw.2 hh

end Paint
end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Flight.take
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Flight.white_or_black
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Ready.insisted
