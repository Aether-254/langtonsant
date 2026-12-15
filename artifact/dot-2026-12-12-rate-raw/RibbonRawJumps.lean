import RibbonRawFlight

/-!
# Reentry on either side of the hidden corner without a terminal upper bound
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw

variable {s : State} {f : Chart} {b : Batch} {i x y m u v n j k r : Nat}
  {next : Visit} {out : Finish}

private theorem first_exit (P : State → Prop) (h : P s) (ht : ¬P (run s n)) :
    ∃ j, 0<j ∧ j≤n ∧ (∀ l<j, P (run s l)) ∧ ¬P (run s j) := by
  classical
  induction n generalizing s with
  | zero => exact False.elim (ht h)
  | succ n ih =>
    by_cases he : P (step s)
    · rw [Nat.add_comm n 1,run_add] at ht
      obtain ⟨j,hj,hn,ha,hb⟩ := ih he ht
      refine ⟨1+j,by omega,by omega,?_,by rw [run_add];exact hb⟩
      intro l hl
      cases l with
      | zero => exact h
      | succ l => rw [Nat.add_comm l 1,run_add];exact ha l (by omega)
    exact ⟨1,by omega,by omega,fun l hl => by rw [show l=0 by omega];exact h,he⟩

theorem Flight.door (h : Flight s f b n) (hs : inside f b s) (hl : Lane s f b i x y) :
    ∃ j k, 0<j ∧ j+k=n ∧ Lane (run s j) f b i x y ∧ Door f b (run s j) := by
  have ht : ¬inside f b (run s n) := by
    have := h.last.2.1
    unfold inside;omega
  obtain ⟨j,hj,hn,ha,hb⟩ := first_exit (inside f b) hs ht
  refine ⟨j,n-j,hj,by omega,hl.hidden_span j ha,?_⟩
  cases j with
  | zero => omega
  | succ j =>
    rw [run_succ] at hb ⊢
    exact outside_step h.perp (ha j (by omega)) hb

theorem Flight.xjump (h : Flight s f b n)
    (hu : f.u s.pos=(u:Int)) (hv : f.v s.pos=(v:Int)) (hr : n≤r)
    (hit : backX b next (r/2) ((r+1)/2) u v x y m=true)
    (hj : j+k=n) (hl : Lane (run s j) f b i x y) (hm : m.testBit i=true)
    (hx : f.u (run s j).pos=(b.W:Int)-1)
    (hy : (b.H:Int)≤f.v (run s j).pos) (hd : face f (run s j).dir=0) :
    Progress (run s j) f b i k next out := by
  have hh := h.drop hj
  have he := hh.even_axis _ hd
  obtain ⟨hW,hwp,hhp⟩ := h.wide
  obtain ⟨hvb,hp⟩ := hh.budget
  obtain ⟨hu',hv'⟩ := h.reach hj
  obtain ⟨q,hq⟩ : ∃ q : Nat, f.v (run s j).pos=q :=
    ⟨(f.v (run s j).pos).toNat,by omega⟩
  have hkn : k≤n := by omega
  let A := r/2
  let B := (r+1)/2
  let dx := u+1-b.W
  have hdA : dx+k/2≤A := by
    clear h hv hit hj hl hm hy hd hh he hW hwp hhp hvb hp hv' hq
    unfold dx A;unfold Reach at hu';omega
  have hdB : dist v q + k/2 ≤ B-1 := by
    clear h hu hit hj hl hm hx hy hd hh hW hwp hhp hvb hp hu' hdA
    unfold B;unfold Reach at hv'
    change (v-q)+(q-v)+k/2≤(r+1)/2-1
    omega
  have hlq : b.H+(bif b.a then 1 else 0)≤q ∧
      (b.H+(bif b.a then 1 else 0))%2=q%2 := by
    clear h hu hv hr hit hj hl hm hd hh hW hvb hu' hv' hkn hdA hdB
    cases hz : b.a <;> simp only [hz,Bool.cond_true,Bool.cond_false,ite_true,
      Bool.false_eq_true,ite_false] at hp ⊢ <;> omega
  have htq : q≤min (A-dx) ((B-1+v)/2) := by
    clear h hu hv hr hit hj hl hm hx hy hd hh hW hwp hhp hp hu' hv' hkn hlq
    change (v-q)+(q-v)+k/2≤B-1 at hdB
    omega
  have hk' : k ≤ 2*min (A-dx) (B-1-dist v q)+1 := by
    clear h hu hv hr hit hj hl hm hx hy hd hh he hW hwp hhp hvb hp hu' hv' hq hkn hlq htq
    omega
  change (!(Nat.ble dx A) || byTwo (b.H+(bif b.a then 1 else 0)) (min (A-dx) ((B-1+v)/2))
    (fun q => next (2*min (A-dx) (B-1-dist v q)+1) (b.W-1) q 0 x y m))=true at hit
  rw [Nat.ble_eq.mpr (show dx≤A by omega)] at hit
  have ht := byTwo_mem (Bool.or_eq_true_iff.mp hit |>.resolve_left (by decide)) hlq.1 htq hlq.2
  rw [Progress,ite_eq_right (show ¬ k=0 by omega)]
  refine ⟨2*min (A-dx) (B-1-dist v q)+1,b.W-1,q,_,_,_,by omega,hq,hl,hm,hk',?_⟩
  rw [hd];exact ht

theorem Flight.yjump (h : Flight s f b n)
    (hu : f.u s.pos=(u:Int)) (hv : f.v s.pos=(v:Int)) (hr : n≤r)
    (hit : backY b next out (r/2) ((r+1)/2) u v x y m=true)
    (hj : j+k=n) (hl : Lane (run s j) f b i x y) (hm : m.testBit i=true)
    (hx : (b.W:Int)≤f.u (run s j).pos)
    (hy : f.v (run s j).pos=(b.H:Int)-1) (hd : face f (run s j).dir=3) :
    Progress (run s j) f b i k next out := by
  have hh := h.drop hj
  have he := hh.even_axis _ hd
  obtain ⟨hW,hwp,hhp⟩ := h.wide
  obtain ⟨hvb,hp⟩ := hh.budget
  obtain ⟨hu',hv'⟩ := h.reach hj
  obtain ⟨q,hq⟩ : ∃ q : Nat, f.u (run s j).pos=q :=
    ⟨(f.u (run s j).pos).toNat,by omega⟩
  have hkn : k≤n := by omega
  let A := r/2
  let B := (r+1)/2
  have hdA : dist u q+k/2 ≤ A := by
    clear h hv hit hj hl hm hx hy hd hh he hW hwp hhp hvb hp hv'
    unfold A;unfold Reach at hu'
    change (u-q)+(q-u)+k/2≤r/2
    omega
  have hdB : v+1+k/2 ≤ B+b.H := by
    clear h hu hit hj hl hm hx hd hh hW hwp hhp hvb hp hu' hq hdA
    unfold B;unfold Reach at hv'
    omega
  have hlq : b.W+(bif b.a then 0 else 1)≤q ∧
      (b.W+(bif b.a then 0 else 1))%2=q%2 := by
    clear h hu hv hr hit hj hl hm hd hh hW hvb hu' hv' hkn hdA hdB
    cases hz : b.a <;> simp only [hz,Bool.cond_true,Bool.cond_false,ite_true,
      Bool.false_eq_true,ite_false] at hp ⊢ <;> omega
  have htq : q≤u+A-b.H ∧ u+b.H≤q+A := by
    clear h hu hv hr hit hj hl hm hx hd hh hW hwp hhp hp hu' hv' hq hkn hdB hlq
    change (u-q)+(q-u)+k/2≤A at hdA
    omega
  have hk' : k ≤ 2*min (A-dist u q) (B+b.H-(v+1)) := by
    clear h hu hv hr hit hj hl hm hx hy hd hh hW hwp hhp hvb hp hu' hv' hq hkn hlq htq
    omega
  change byTwo (b.W+(bif b.a then 0 else 1)) (u+A-b.H)
    (fun q => !(Nat.ble (u+b.H) (q+A)) ||
      bif Nat.beq b.H 0 then out q x y m
      else next (2*min (A-dist u q) (B+b.H-(v+1))) q (b.H-1) 3 x y m)=true at hit
  have ht := byTwo_mem hit hlq.1 htq.1 hlq.2
  rw [Nat.ble_eq.mpr htq.2] at ht
  have hs : b.H=0 ↔ k=0 := by
    constructor
    · intro hh0
      apply Classical.byContradiction;intro hne
      have hhx : 0≤f.v (run s j).pos := (hh.box 0 (by omega)).2.2.1
      omega
    intro he'
    subst k
    have hhy : f.v (run s j).pos= -1 := hh.last.2.1
    omega
  rw [Progress]
  split
  next hz =>
    rw [Nat.beq_eq.mpr (hs.mpr hz)] at ht
    exact ⟨q,x,y,m,hq,hl,hm,ht⟩
  next hz =>
    have hp' : Nat.beq b.H 0=false :=
      Bool.eq_false_iff.mpr (fun h' => hz (hs.mp (Nat.beq_eq.mp h')))
    rw [hp'] at ht
    refine ⟨2*min (A-dist u q) (B+b.H-(v+1)),q,b.H-1,_,_,_,hq,?_,hl,hm,hk',?_⟩
    · have := mt hs.mp hz;omega
    rw [hd];exact ht

end LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.Flight.door
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.Flight.xjump
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.Flight.yjump
