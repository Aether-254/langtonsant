import FourteenWindowObserver

/-!
# A capture argument tolerating arbitrary far-west excursions

Once the left cut advances it never requires an older guard; the local
westward margin advances with it. The bound on remaining time still
decreases even if neither the cut nor the rank changes.
-/
namespace LangtonsAnt.Fourteen.Window
open Corner
set_option maxHeartbeats 0

private theorem replay_guard {X B : Int} {s : State} {b e q fuel N : Nat}
    (he : e%2=0) (hp : s.pos=point X B 0 e) (hd : s.dir=.east)
    (hv : Visible X B s.board b)
    (hband : Guard X B s N)
    (hfar : 2*(X+(q:Int))-B≤lambda (run s N).pos)
    (hok : replay fuel b e q ≠ .timeout) :
    EventuallyStandard s ∨
      ∃ b' h t, replay fuel b e q=.west b' h ∧ 0<t ∧ t<N ∧ WestAt X B s t b' h := by
  have hs := replay_sound (fuel:=fuel) (q:=q) he hp hd hv
  have hfar' : 2*(q:Int)≤relLambda X B (run s N).pos := by
    unfold relLambda
    omega
  generalize hR : replay fuel b e q = o at hs hok
  cases o with
  | timeout => exact False.elim (hok rfl)
  | seed => exact Or.inl hs
  | wall =>
    obtain ⟨t,_,hbefore,hwall⟩ := hs
    have ht : t≤N := by
      by_cases hb : t≤N
      · exact hb
      · have hh := hbefore N (by omega)
        omega
    have near : 2*X-B-7 ≤ lambda (run s t).pos := by
      cases t with
      | zero =>
        rw [run_zero,hp]
        have hl := point_lambda X B 0 e
        unfold relLambda at hl
        omega
      | succ i =>
        have ha := (hbefore i (by omega)).1
        unfold relLambda at ha
        have hs' := (step_bounds (run s i)).1
        rw [run_succ]
        omega
    have hb := hband t ht near
    exact False.elim (by omega)
  | west b' h =>
    obtain ⟨t,_,hbefore,hw⟩ := hs
    have hl : relLambda X B (run s t).pos = -1 := by
      rw [hw.2.2.1,westPoint_lambda]
    have ht : t<N := by
      by_cases hlt : N<t
      · have hh := hbefore N hlt
        omega
      · by_cases hEq : t=N
        · rw [hEq] at hl
          omega
        · omega
    have hp0 : 0<t := by
      by_cases ht0 : t=0
      · subst t
        change relLambda X B s.pos = -1 at hl
        rw [hp,point_lambda,he] at hl
        omega
      · omega
    exact Or.inr ⟨b',h,t,rfl,hp0,ht,hw⟩


private theorem remaining {s : State} {N t : Nat} (ht : t≤N) :
    run (run s t) (N-t)=run s N := by
  rw [←run_add,Nat.add_sub_of_le ht]

private theorem capture_active {G : Good}
    (routes : ∀ b a l r k, G b a l r k → 1≤a → a≤14 → Route G b a l r k)
    {s : State} {X B : Int} {a b l r q N : Nat}
    (hg : G b a l r q) (h1 : 1≤a) (h14 : a≤14)
    (hp : s.pos=point X B 0 (entrance a)) (hd : s.dir=.east) (hs : shot B s=a)
    (hv : Visible X B s.board b) (hl : Hidden false X B s.board l)
    (hr : Hidden true X B s.board r) (ha : (B+1)%2=axisParity s)
    (hband : Guard X B s N)
    (far : 2*(X+(q:Int))-B ≤ lambda (run s N).pos) : EventuallyStandard s := by
  induction N using Nat.strongRecOn generalizing s X a b l r q with
  | ind N ih =>
    obtain ⟨k,fuel,hk,hq,hok,hout⟩ := routes b a l r q hg h1 h14
    have he : entrance a%2=0 := by unfold entrance;omega
    have hfar : 2*(X+(k:Int))-B ≤ lambda (run s N).pos := by omega
    rcases replay_guard he hp hd hv hband hfar hok with ready|⟨z,h,t,hre,ht,htN,hw⟩
    · exact ready
    obtain ⟨d,hdk,L,R,TL,TR,grow⟩ := hout z h hre hw.1 hw.2.1
    have hwx : lambda (run s t).pos<2*(X+(d:Int))-B := by
      rw [hw.2.2.1];simp only [lambda,westPoint];omega
    have haxis := ha.trans (axisParity_run s t).symm
    have hrem := hband.later (Y:=X+d) (Nat.le_of_lt htN) (by omega)
    have hgoal : 2*(X+(d:Int))-B ≤ lambda (run (run s t) (N-t)).pos := by
      rw [remaining (Nat.le_of_lt htN)];omega
    obtain ⟨n,hn,hnN,S⟩ := first_reach hwx haxis hrem hgoal
    obtain ⟨u,hu,fu⟩ := S.transfer hn TL hw hl
    obtain ⟨v,hv',fv⟩ := S.transfer hn TR hw hr
    obtain ⟨f1,f14,fp⟩ := S.launch hn
    have hg' := grow _ u v f1 f14 (S.resume hw hp hs) fu fv
    have vis := S.visible (hw.2.2.2.2.1.shift d)
    have axis := haxis.trans (axisParity_run (run s t) n).symm
    have rem := hrem.later (Y:=X+d) hnN (by omega)
    have far' : 2*((X+(d:Int))+((k-d:Nat):Int))-B ≤
        lambda (run (run (run s t) n) (N-t-n)).pos := by
      rw [remaining hnN,remaining (Nat.le_of_lt htN)];omega
    exact EventuallyStandard.of_run (n:=t) (EventuallyStandard.of_run (n:=n)
      (ih (N-t-n) (by omega) hg' f1 f14 fp S.east rfl vis hu hv' axis rem far'))


/-- Exact white initialization: all represented east tape cells and
the two finite western observer triangles, but no other colors. -/
structure Clear (X B : Int) (a : Board) : Prop where
  east : Visible X B a 0
  low : Hidden false X B a 0
  high : Hidden true X B a 0

theorem capture_guard {q : Nat} (data : Control q)
    {s : State} {X B : Int} {N : Nat}
    (hw : lambda s.pos < 2*X-B-6) (fresh : Clear X B s.board)
    (ha : (B+1)%2=axisParity s)
    (hband : Guard X B s N)
    (far : 2*(X+(q:Int))-B ≤ lambda (run s N).pos) : EventuallyStandard s := by
  obtain ⟨G,routes,L,R,IL,IR,grow⟩ := data
  obtain ⟨n,hn,hnN,S⟩ := first_reach (X:=X) (by omega) ha hband (by omega)
  obtain ⟨u,hu,fu⟩ := S.start hn IL hw fresh.low
  obtain ⟨v,hv,fv⟩ := S.start hn IR hw fresh.high
  obtain ⟨f1,f14,fp⟩ := S.launch hn
  have hg := grow _ u v f1 f14 (S.initial (by omega)) fu fv
  have vis := S.visible fresh.east
  have axis := ha.trans (axisParity_run s n).symm
  have rem := hband.later (Y:=X) hnN (by omega)
  have far' : 2*(X+(q:Int))-B ≤ lambda (run (run s n) (N-n)).pos := by
    rw [remaining hnN];exact far
  exact EventuallyStandard.of_run (n:=n)
    (capture_active routes hg f1 f14 fp S.east rfl vis hu hv axis rem far')

#print axioms capture_guard

end LangtonsAnt.Fourteen.Window
