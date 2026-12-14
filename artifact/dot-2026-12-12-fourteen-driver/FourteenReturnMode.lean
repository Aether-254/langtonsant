import FourteenContact

/-! First diagonal-cut contact and the regular/direct return mode. -/
namespace LangtonsAnt.Fourteen

set_option maxHeartbeats 0

private theorem lambda_move (p : Point) (d : Direction) :
    lambda (move p d)=lambda p+dLambda d := by
  cases d <;> simp [lambda,move,dLambda] <;> omega

private theorem weight_move (p : Point) (d : Direction) :
    weight (move p d)=weight p+dHeight d := by
  cases d <;> simp [weight,move,dHeight] <;> omega

private theorem lambda_step (s : State) :
    lambda (step s).pos=lambda s.pos+dLambda (step s).dir :=
  lambda_move s.pos _

private theorem weight_step (s : State) :
    weight (step s).pos=weight s.pos+dHeight (step s).dir :=
  weight_move s.pos _

private theorem first_where (P : Nat → Prop) {N : Nat} (h : P N) :
    ∃ n≤N, P n ∧ ∀ i<n, ¬ P i := by
  classical
  induction N using Nat.strongRecOn with
  | ind n ih =>
    by_cases h' : ∃ k<n, P k
    · obtain ⟨k,hk,hp⟩ := h'
      obtain ⟨j,hj,h₀,h₁⟩ := ih k hk hp
      exact ⟨j,by omega,h₀,h₁⟩
    · exact ⟨n,by omega,h,fun i hi hP => h' ⟨i,hi,hP⟩⟩

theorem first_segment {X B : Int} {s : State} {N : Nat}
    (hw : lambda s.pos < 2*X-B) (ha : (B+1)%2=axisParity s)
    (hband : ∀ i≤N, B≤weight (run s i).pos ∧ weight (run s i).pos≤B+14)
    (far : 2*X-B≤lambda (run s N).pos) :
    ∃ n, 0<n ∧ n≤N ∧ Segment X B s n := by
  obtain ⟨n,hn,hit,early⟩ := first_where (fun i => 2*X-B≤lambda (run s i).pos) far
  have hwest : ∀ i<n, lambda (run s i).pos<2*X-B := fun i hi => by
    have e := early i hi
    omega
  have h0 : 0<n := by
    by_cases hh : n=0
    · subst n
      change 2*X-B≤lambda s.pos at hit
      omega
    · omega
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
  have hl := hwest k (by omega)
  have hs : lambda (run s (k+1)).pos =
      lambda (run s k).pos+dLambda (run s (k+1)).dir := lambda_step (run s k)
  have hit' : 2*X-B≤lambda (run s (k+1)).pos := hit
  have hupper : ∀ d : Direction, dLambda d≤1 := by intro d; cases d <;> decide
  have hu : lambda (run s (k+1)).pos=2*X-B := by
    have hm := hupper (run s (k+1)).dir
    omega
  have hai := ha.trans (axisParity_run s (k+1)).symm
  have hh : weight (run s (k+1)).pos % 2=B%2 := by unfold weight lambda at *; omega
  have horiz : (run s (k+1)).dir.horizontal=true := by
    unfold axisParity at hai
    by_cases h : (run s (k+1)).dir.horizontal=true
    · exact h
    · rw [ite_eq_right h,Int.add_zero,hh] at hai
      omega
  have heast : ∀ d : Direction, 0<dLambda d → d.horizontal=true → d=.east := by
    intro d; cases d <;> decide
  have hd : (run s (k+1)).dir=.east := heast _ (by omega) horiz
  exact ⟨k+1,h0,hn,⟨fun i hi => hband i (by omega),hwest,hu,hd⟩⟩

private theorem east_prev {u : State} (hd : (step u).dir=.east) :
    move (step u).pos .west=u.pos := by
  change turn (u.board u.pos) u.dir=.east at hd
  change move (move u.pos (turn (u.board u.pos) u.dir)) .west=u.pos
  rw [hd]
  apply Prod.ext <;> simp [move]

private theorem east_color {u : State} (hd : (step u).dir=.east) :
    (step u).board (move (step u).pos .west) = !(u.board u.pos) := by
  rw [east_prev hd]
  exact flip_same _ _

private theorem Segment.height_even {X B : Int} {s : State} {n : Nat}
    (S : Segment X B s n) : (relHeight B (run s n).pos).toNat % 2=0 := by
  have h := S.arrive
  have hb := (S.band n (by omega)).1
  unfold lambda at h
  unfold relHeight weight at *
  omega

private theorem Segment.height_bounds {X B : Int} {s : State} {n : Nat}
    (S : Segment X B s n) (hn : 0<n) :
    2≤(relHeight B (run s n).pos).toNat ∧ (relHeight B (run s n).pos).toNat≤14 := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
  have he := S.height_even
  have hbefore := (S.band k (by omega)).1
  have hafter := (S.band (k+1) (by omega)).2
  have hw := weight_step (run s k)
  rw [←run_succ,S.east] at hw
  change weight (run s (k+1)).pos=weight (run s k).pos+1 at hw
  unfold relHeight at *
  omega

private theorem entrance_shot {j : Nat} {b : Bool} (hj : 2≤j) (he : j%2=0) :
    entrance (j-(if b then 1 else 0))=j := by
  cases b <;> simp [entrance] <;> omega

theorem Segment.launch {X B : Int} {s : State} {n : Nat}
    (S : Segment X B s n) (hn : 0<n) :
    let a := shot B (run s n)
    1≤a ∧ a≤14 ∧ (run s n).pos=point X B 0 (entrance a) := by
  let j := (relHeight B (run s n).pos).toNat
  let c := (run s n).board (move (run s n).pos .west)
  have hb := S.height_bounds hn
  have he := S.height_even
  change 1≤j-(if c then 1 else 0) ∧ _ ∧
    (run s n).pos=point X B 0 (entrance (j-(if c then 1 else 0)))
  have hb' : 2≤j ∧ j≤14 := hb
  have hcut : 1≤j-(if c then 1 else 0) ∧ j-(if c then 1 else 0)≤14 := by
    by_cases hc : c=true
    · rw [ite_eq_left hc]
      omega
    · rw [ite_eq_right hc]
      omega
  rw [entrance_shot hb.1 he]
  refine ⟨hcut.1,hcut.2,?_⟩
  · have ha := S.arrive
    have hl := (S.band n (by omega)).1
    have hJ : (j:Int)=weight (run s n).pos-B := by dsimp [j,relHeight]; omega
    apply Prod.ext <;> simp only [point,Int.natCast_zero,Int.add_zero,Int.sub_zero] <;>
      unfold lambda at ha <;> unfold weight at hJ <;> omega

/-- A direct (odd-indexed) launch can only be the very first step of
a segment, from a white northward porch. -/
theorem Segment.direct {X B : Int} {s : State} {n : Nat}
    (S : Segment X B s n) (hn : 0<n) (hodd : shot B (run s n)%2=1) :
    n=1 ∧ s.dir=.north ∧ s.board s.pos=false ∧
      shot B (run s n)=(weight s.pos-B).toNat ∧ lambda s.pos=2*X-B-1 := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
  have hd : (step (run s k)).dir=.east := S.east
  have hc := east_color hd
  have he := S.height_even
  change (relHeight B (step (run s k)).pos).toNat % 2 = 0 at he
  have hprev : (run s k).board (run s k).pos=false := by
    cases eq : (run s k).board (run s k).pos
    · rfl
    · rw [eq] at hc
      unfold shot at hodd
      change (((relHeight B (run s (k+1)).pos).toNat -
        (if (step (run s k)).board (move (step (run s k)).pos .west) then 1 else 0)) % 2)=1 at hodd
      simp [hc] at hodd
      omega
  have hdir : (run s k).dir=.north := by
    change turn ((run s k).board (run s k).pos) (run s k).dir=.east at hd
    rw [hprev] at hd
    cases h : (run s k).dir <;> simp [turn,h,Direction.right] at hd ⊢
  have hk : k=0 := by
    by_cases hk' : k=0
    · exact hk'
    · obtain ⟨l,rfl⟩ : ∃ l, k=l+1 := ⟨k-1,by omega⟩
      have h₀ := S.west l (by omega)
      have h₁ := S.arrive
      have hs₀ := lambda_step (run s l)
      have hs₁ := lambda_step (run s (l+1))
      rw [←run_succ,hdir] at hs₀
      rw [←run_succ,S.east] at hs₁
      simp only [dLambda] at hs₀ hs₁
      omega
  subst k
  change s.dir=.north at hdir
  change s.board s.pos=false at hprev
  refine ⟨rfl,hdir,hprev,?_,?_⟩
  · have hw := weight_step s
    have hB := (S.band 0 (by omega)).1
    change B≤weight s.pos at hB
    have hd' : (step s).dir=.east := S.east
    rw [hd',dHeight] at hw
    change (weight (step s).pos-B).toNat -
      (if (step s).board (move (step s).pos .west) then 1 else 0) =
        (weight s.pos-B).toNat
    rw [east_color hd',hprev,hw]
    simp
    omega
  · have hh := lambda_step s
    have hArr : lambda (step s).pos=2*X-B := S.arrive
    have hd' : (step s).dir=.east := S.east
    rw [hArr,hd',dLambda] at hh
    omega

theorem Segment.initial {X B : Int} {s : State} {n : Nat}
    (S : Segment X B s n) (hw : lambda s.pos<2*X-B-1) :
    shot B (run s n)%2=0 := by
  have hn : 0<n := by
    by_cases h : n=0
    · subst n
      have ha := S.arrive
      change lambda s.pos=2*X-B at ha
      omega
    · omega
  by_cases h : shot B (run s n)%2=0
  · exact h
  · have hr := S.direct hn (by omega)
    have he := hr.2.2.2.2
    omega

private theorem from_white_north {X B : Int} {s : State} {n h : Nat}
    (S : Segment X B s n) (hl : lambda s.pos=2*X-B-1)
    (hd : s.dir=.north) (hc : s.board s.pos=false)
    (hw : weight s.pos=B+h) :
    shot B (run s n)=h := by
  have he : (step s).dir=.east := by simp [step,hd,hc,turn,Direction.right]
  have hnext : lambda (step s).pos=2*X-B := by
    have hz := lambda_step s
    rw [he,dLambda] at hz
    omega
  have hn : n=1 := by
    by_cases h0 : n=0
    · subst n
      have hh := S.arrive
      change lambda s.pos=2*X-B at hh
      omega
    · by_cases hb : 1<n
      · have hh := S.west 1 hb
        change lambda (step s).pos<2*X-B at hh
        omega
      · omega
  have hv := weight_step s
  rw [he,dHeight,hw] at hv
  rw [hn]
  change (weight (step s).pos-B).toNat -
    (if (step s).board (move (step s).pos .west) then 1 else 0)=h
  rw [east_color he,hc,hv]
  simp
  omega

/-- The previous shot records the actual bit at its western porch.  A
same-height continuation can be direct exactly when that bit was white. -/
theorem Segment.resume {X B : Int} {s : State} {t b h d n a : Nat}
    (hw : WestAt X B s t b h)
    (hp : s.pos=point X B 0 (entrance a)) (hs : shot B s=a)
    (S : Segment (X+d) B (run s t) n) :
    permit a h d (shot B (run (run s t) n))=true := by
  let u := run s t
  obtain ⟨hh,ho,hpos,hdir,hv,hstable⟩ := hw
  have hW : weight u.pos=B+(h:Int) := by
    change weight (run s t).pos=B+(h:Int)
    rw [hpos]
    simp only [westPoint,weight]
    omega
  have hl : lambda u.pos=2*X-B-1 := by
    have e := westPoint_lambda X B h
    change lambda (run s t).pos=_
    rw [hpos]
    unfold relLambda at e
    omega
  change permit a h d (shot B (run u n))=true
  by_cases hd : 0<d
  · have he := S.initial (show lambda u.pos < 2*(X+(d:Int))-B-1 by omega)
    have hb : (shot B (run u n)%2==0)=true := beq_iff_eq.mpr he
    rw [permit,ite_eq_left hd,hb]
  · have hz : d=0 := by omega
    subst d
    have S' : Segment X B u n := by simpa using S
    have hn : 0<n := by
      by_cases hn' : n=0
      · subst n
        have ha := S'.arrive
        change lambda u.pos=2*X-B at ha
        omega
      · omega
    have hwest : lambda u.pos<2*X-B := by omega
    have hbit := hstable u.pos hwest
    change u.board u.pos=s.board u.pos at hbit
    have old_por (ha : a=h ∨ a=h+1) :
        a=(h+1)-(if u.board u.pos then 1 else 0) := by
      have hEntr : entrance a=h+1 := by
        rcases ha with ha|ha <;> rw [ha] <;> unfold entrance <;> omega
      have hp0 := hp
      rw [hEntr] at hp0
      have hpor : move s.pos .west=u.pos := by
        change move s.pos .west=(run s t).pos
        rw [hp0,hpos]
        apply Prod.ext <;>
          simp only [move,point,westPoint,Int.natCast_zero,Int.add_zero,Int.sub_zero] <;> omega
      have hws : weight s.pos = B+(h+1:Nat) := by
        rw [hp0,point_weight]
      have hsh : (weight s.pos-B).toNat=h+1 := by omega
      unfold shot at hs
      rw [hpor,hsh,←hbit] at hs
      exact hs.symm
    by_cases hSame : a=h+1
    · have hpor := old_por (Or.inr hSame)
      have hc : u.board u.pos=false := by
        cases e : u.board u.pos
        · rfl
        · rw [e] at hpor
          simp only [ite_true] at hpor
          omega
      have he := from_white_north S' hl hdir hc hW
      simp only [permit,show ¬0<0 by omega,↓reduceIte,hSame,beq_self_eq_true,he]
    · by_cases he : shot B (run u n)%2=0
      · have hbad : ¬ (a == h+1)=true := fun h => hSame (eq_of_beq h)
        rw [permit,ite_eq_right hd,ite_eq_right hbad,he]
        rfl
      · obtain ⟨_,_,hc,hj,_⟩ := S'.direct hn (by omega)
        have hj' : shot B (run u n)=h := by
          rw [hj,hW]
          omega
        have hne : a≠h := by
          intro hEq
          have hh' := old_por (Or.inl hEq)
          rw [hc,hEq] at hh'
          simp at hh'
        have hbad : ¬ (a == h+1)=true := fun h => hSame (eq_of_beq h)
        have hf : (a==h)=false := Bool.eq_false_iff.mpr (fun h => hne (eq_of_beq h))
        rw [permit,ite_eq_right hd,ite_eq_right hbad,hj',ho]
        simp [bne,hf]

#print axioms first_segment
#print axioms Segment.launch
#print axioms Segment.direct
#print axioms Segment.initial
#print axioms Segment.resume
end LangtonsAnt.Fourteen
