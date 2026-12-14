import FourteenControl

/-!
# From a diagonal energy table to a finite passage

The hypothesis `Control q` is explicit.  The statement does not turn a
successful run of an external search into a Lean proof of that hypothesis.
-/
namespace LangtonsAnt.Fourteen
open Corner
set_option maxHeartbeats 0

private theorem remaining {s : State} {N t : Nat} (ht : t≤N) :
    run (run s t) (N-t)=run s N := by
  rw [←run_add,Nat.add_sub_of_le ht]

private theorem remaining_band {s : State} {B : Int} {N t : Nat}
    (hband : ∀ i≤N, B≤weight (run s i).pos ∧ weight (run s i).pos≤B+14)
    (ht : t≤N) :
    ∀ i≤N-t, B≤weight (run (run s t) i).pos ∧ weight (run (run s t) i).pos≤B+14 := by
  intro i hi
  rw [←run_add]
  exact hband (t+i) (by omega)

private theorem capture_active {G : Good}
    (routes : ∀ b a l r k, G b a l r k → 1≤a → a≤14 → Route G b a l r k)
    {s : State} {X B : Int} {a b l r q N : Nat}
    (hg : G b a l r q) (h1 : 1≤a) (h14 : a≤14)
    (hp : s.pos=point X B 0 (entrance a)) (hd : s.dir=.east) (hs : shot B s=a)
    (hv : Visible X B s.board b) (hl : Hidden false X B s.board l)
    (hr : Hidden true X B s.board r) (ha : (B+1)%2=axisParity s)
    (hband : ∀ i≤N, B≤weight (run s i).pos ∧ weight (run s i).pos≤B+14)
    (far : 2*(X+(q:Int))-B ≤ lambda (run s N).pos) : EventuallyStandard s := by
  induction N using Nat.strongRecOn generalizing s X a b l r q with
  | ind N ih =>
    obtain ⟨k,fuel,hk,hq,hok,hout⟩ := routes b a l r q hg h1 h14
    have he : entrance a%2=0 := by unfold entrance;omega
    have hfar : 2*(X+(k:Int))-B ≤ lambda (run s N).pos := by omega
    rcases replay_temporal he hp hd hv hband hfar hok with ready|⟨z,h,t,hre,ht,htN,hw⟩
    · exact ready
    obtain ⟨d,hdk,L,R,TL,TR,grow⟩ := hout z h hre hw.1 hw.2.1
    have hwx : lambda (run s t).pos<2*(X+(d:Int))-B := by
      rw [hw.2.2.1];simp only [lambda,westPoint];omega
    have haxis := ha.trans (axisParity_run s t).symm
    have hrem := remaining_band hband (Nat.le_of_lt htN)
    have hgoal : 2*(X+(d:Int))-B ≤ lambda (run (run s t) (N-t)).pos := by
      rw [remaining (Nat.le_of_lt htN)];omega
    obtain ⟨n,hn,hnN,S⟩ := first_segment hwx haxis hrem hgoal
    obtain ⟨u,hu,fu⟩ := TL.follow hw S hn hl
    obtain ⟨v,hv',fv⟩ := TR.follow hw S hn hr
    obtain ⟨f1,f14,fp⟩ := S.launch hn
    have hg' := grow _ u v f1 f14 (S.resume hw hp hs) fu fv
    have vis := S.visible (hw.2.2.2.2.1.shift d)
    have axis := haxis.trans (axisParity_run (run s t) n).symm
    have rem := remaining_band hrem hnN
    have far' : 2*((X+(d:Int))+((k-d:Nat):Int))-B ≤
        lambda (run (run (run s t) n) (N-t-n)).pos := by
      rw [remaining hnN,remaining (Nat.le_of_lt htN)];omega
    exact EventuallyStandard.of_run (n:=t) (EventuallyStandard.of_run (n:=n)
      (ih (N-t-n) (by omega) hg' f1 f14 fp S.east rfl vis hu hv' axis rem far'))

theorem capture_budget {q : Nat} (data : Control q)
    {s : State} {X B : Int} {N : Nat}
    (hw : s.pos.1 < X-3) (fresh : ∀ p : Point, X-3 ≤ p.1 → s.board p=false)
    (ha : (B+1)%2=axisParity s)
    (hband : ∀ i≤N, B≤weight (run s i).pos ∧ weight (run s i).pos≤B+14)
    (far : 2*(X+(q:Int))-B ≤ lambda (run s N).pos) : EventuallyStandard s := by
  obtain ⟨G,routes,L,R,IL,IR,grow⟩ := data
  have hb := (hband 0 (by omega)).1
  rw [run_zero] at hb
  have hwx : lambda s.pos < 2*X-B-1 := by unfold lambda;unfold weight at hb;omega
  obtain ⟨n,hn,hnN,S⟩ := first_segment (X:=X) (by omega) ha hband (by omega)
  obtain ⟨u,hu,fu⟩ := IL.follow S hn hw fresh
  obtain ⟨v,hv,fv⟩ := IR.follow S hn hw fresh
  obtain ⟨f1,f14,fp⟩ := S.launch hn
  have hg := grow _ u v f1 f14 (S.initial hwx) fu fv
  have vis := S.visible (visible_zero fresh)
  have axis := ha.trans (axisParity_run s n).symm
  have rem := remaining_band hband hnN
  have far' : 2*(X+(q:Int))-B ≤ lambda (run (run s n) (N-n)).pos := by
    rw [remaining hnN];exact far
  exact EventuallyStandard.of_run (n:=n)
    (capture_active routes hg f1 f14 fp S.east rfl vis hu hv axis rem far')

theorem capture (data : Control 43) {s : State} {X B : Int} {N : Nat}
    (hw : s.pos.1 < X-3) (fresh : ∀ p : Point, X-3 ≤ p.1 → s.board p=false)
    (ha : (B+1)%2=axisParity s)
    (band : ∀ i≤N, B≤weight (run s i).pos ∧ weight (run s i).pos≤B+14)
    (far : 2*(X+43)-B ≤ lambda (run s N).pos) : EventuallyStandard s :=
  capture_budget data hw fresh ha band (by omega)

#print axioms capture_budget
#print axioms capture

end LangtonsAnt.Fourteen
