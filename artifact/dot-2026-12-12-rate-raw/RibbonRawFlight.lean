import RibbonHundred

/-!
# Terminal flight with parity but no terminal depth cap

The finite board at a transfer entry is unchanged. On its last flight we
cannot assume a *future* pair of short gaps to supply the usual upper
depth bound. Isolate the weaker invariant and keep the executable
transfer exactly as in Paint, including horizontal and vertical reentry.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw

structure Flight (s : State) (f : Chart) (b : Batch) (n : Nat) : Prop where
  perp : f.perp
  plus : f.positive=b.pos
  wide : 2≤b.W ∧ b.W%2=0 ∧ b.H%2=0
  box : ∀ j<n, 0≤f.u (run s j).pos ∧ f.u (run s j).pos<32 ∧
    0≤f.v (run s j).pos ∧ f.v (run s j).pos<32
  last : (run s n).dir=f.e ∧ f.v (run s n).pos= -1 ∧
    f.u (run s n).pos%2=(if !b.a then 1 else 0)

variable {s : State} {f : Chart} {b : Batch} {j n k : Nat}

theorem Flight.drop (h : Flight s f b n) (hj : j+k=n) :
    Flight (run s j) f b k := by
  refine ⟨h.perp,h.plus,h.wide,?_,?_⟩
  · intro a ha;rw [←run_add];exact h.box _ (by omega)
  rw [←run_add,hj];exact h.last

theorem Flight.tail (h : Flight s f b (n+1)) : Flight (step s) f b n :=
  h.drop (j:=1) (by omega)

theorem Flight.reach (h : Flight s f b n) (hj : j+k=n) :
    Reach (f.u s.pos) (f.u (run s j).pos) (n/2-k/2) ∧
    Reach (f.v s.pos) (f.v (run s j).pos) ((n+1)/2-(k+1)/2) := by
  have hp : f.e.horizontal≠f.d.horizontal := h.perp
  have hf := axis s n
  rw [h.last.1] at hf
  obtain ⟨hd,he⟩ :
      stride f.d s.dir j=n/2-k/2 ∧ stride f.e s.dir j=(n+1)/2-(k+1)/2 := by
    simp only [stride]
    cases hd : f.d.horizontal <;> cases he : f.e.horizontal <;>
      cases hs : s.dir.horizontal <;> simp [hd,he,hs] at hp hf ⊢ <;>
      first | contradiction | omega
  have hu := travel f.d s j
  have hv := travel f.e s j
  rw [hd] at hu;rw [he] at hv
  simp only [Chart.u,Chart.v,Reach] at *
  omega

theorem Flight.even_axis (h : Flight s f b n) (q : Nat) (hq : face f s.dir=q) :
    n%2=(q+1)%2 := by
  have ha := axis s n
  rw [h.last.1] at ha
  have hp := h.perp
  obtain ⟨a,c,X,Y⟩ := f
  cases a <;> cases c <;> first
    | exact False.elim (hp rfl)
    | cases hd : s.dir <;> rw [hd] at ha hq <;>
      simp [face,Direction.horizontal,Entry.opposite] at ha hq <;>
      first | contradiction | omega

theorem Flight.budget (h : Flight s f b n) :
    f.v s.pos+1≤(↑((n+1)/2):Int) ∧
    (f.u s.pos+f.v s.pos+(n:Int))%2=if b.a then 1 else 0 := by
  obtain ⟨hu,hv⟩ := h.reach (j:=n) (k:=0) rfl
  obtain ⟨_,hy,he⟩ := h.last
  unfold Reach at hu hv
  rw [hy] at hv
  have hs : (↑(n/2):Int)+(↑((n+1)/2):Int)=n := by omega
  simp only [show 0/2=0 from rfl,Nat.sub_zero] at hu hv
  have heq : f.u s.pos+f.v s.pos+(n:Int) =
      (f.u (run s n).pos - 1) -
        ((f.u (run s n).pos - f.u s.pos - (↑(n/2):Int)) +
         (-1 - f.v s.pos - (↑((n+1)/2):Int))) := by omega
  refine ⟨by omega,?_⟩
  rw [heq,Int.sub_emod,Int.add_emod,hu.2.2,hv.2.2]
  rw [Int.sub_emod (f.u (run s n).pos) 1,he]
  cases b.a <;> decide

variable {s : State} {f : Chart} {b : Batch} {i x y m u v r : Nat}
  {next : Visit} {out : Finish}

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

theorem insisted {l : List Bool} (hn : 0<n)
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

end LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.Flight.budget
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.Flight.take
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.Flight.white_or_black
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.insisted
