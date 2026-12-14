import FourteenCapture

/-!
# A local observer guard

The guard is only needed within seven lambda steps west of the cut, or
on its eastern side. Both triangular observers fit in the six nearest
western lambda levels; the extra step controls entries from outside.
-/
namespace LangtonsAnt.Fourteen.Window
open Corner
set_option maxHeartbeats 0

def Guard (X B : Int) (s : State) (N : Nat) : Prop :=
  ∀ i≤N, 2*X-B-7 ≤ lambda (run s i).pos →
    B≤weight (run s i).pos ∧ weight (run s i).pos≤B+14

structure Reach (X B : Int) (s : State) (n : Nat) : Prop where
  guard : Guard X B s n
  west : ∀ i<n, lambda (run s i).pos < 2*X-B
  arrive : lambda (run s n).pos=2*X-B
  east : (run s n).dir=.east

variable {s : State} {X Y B : Int} {n N i k d a t b h : Nat}

theorem change_step (s : State) :
    lambda (step s).pos = lambda s.pos + dLambda (step s).dir := by
  change lambda (move s.pos (step s).dir) = _
  cases (step s).dir <;> simp [move,dLambda,lambda] <;> omega

theorem step_bounds (s : State) :
    lambda s.pos-1 ≤ lambda (step s).pos ∧ lambda (step s).pos ≤ lambda s.pos+1 := by
  rw [change_step]
  cases (step s).dir <;> simp [dLambda] <;> omega

theorem run_bound (s : State) (i n : Nat) (hi : i≤n) :
    lambda (run s n).pos ≤ lambda (run s i).pos + ((n-i:Nat):Int) := by
  induction n with
  | zero =>
    have hz : i=0 := by omega
    simp [hz]
  | succ m ih =>
    by_cases he : i=m+1
    · simp [he]
    have hb := ih (by omega)
    have hl := (step_bounds (run s m)).2
    rw [run_succ]
    omega

theorem first (hw : lambda s.pos < 2*X-B) (far : 2*X-B≤lambda (run s N).pos) :
    ∃ n, 0<n ∧ n≤N ∧ lambda (run s n).pos=2*X-B ∧
      ∀ i<n, lambda (run s i).pos < 2*X-B := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases prev : ∃ i<N, 2*X-B≤lambda (run s i).pos
    · obtain ⟨i,hi,h⟩ := prev
      obtain ⟨n,h1,h2,h3,h4⟩ := ih i hi h
      exact ⟨n,h1,by omega,h3,h4⟩
    have hw' : ∀ i<N, lambda (run s i).pos < 2*X-B :=
      fun i h => Int.lt_of_not_ge (fun he => prev ⟨i,h,he⟩)
    cases N with
    | zero => rw [run_zero] at far;omega
    | succ m =>
      have h0 := hw' m (by omega)
      have h1 := run_bound s m (m+1) (by omega)
      exact ⟨m+1,by omega,by omega,by omega,hw'⟩

theorem Guard.later (G : Guard X B s N) (hi : i≤N) (h : X≤Y) :
    Guard Y B (run s i) (N-i) := by
  intro j hj
  rw [← run_add]
  intro ha
  exact G (i+j) (by omega) (by omega)

theorem first_reach (hw : lambda s.pos < 2*X-B) (ha : (B+1)%2=axisParity s)
    (hg : Guard X B s N) (far : 2*X-B≤lambda (run s N).pos) :
    ∃ n, 0<n ∧ n≤N ∧ Reach X B s n := by
  obtain ⟨n,hn,hN,hv,hwest⟩ := first hw far
  refine ⟨n,hn,hN,fun i hi => hg i (by omega),hwest,hv,?_⟩
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
  have hl := hwest k (by omega)
  have hs := change_step (run s k)
  rw [←run_succ] at hs
  have hai := ha.trans (axisParity_run s (k+1)).symm
  have hh : weight (run s (k+1)).pos % 2=B%2 := by unfold weight lambda at *;omega
  unfold axisParity at hai
  cases e : (run s (k+1)).dir <;>
    simp only [e,Direction.horizontal,dLambda,Bool.false_eq_true,↓reduceIte] at hai hs ⊢ <;>
    omega

theorem Reach.tail (S : Reach X B s (n+1)) : Reach X B (step s) n := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi;rw [step_add];exact S.guard (i+1) (by omega)
  · intro i hi;rw [step_add];exact S.west (i+1) (by omega)
  · rw [step_add];exact S.arrive
  · rw [step_add];exact S.east

theorem Reach.short (S : Reach X B s n) (small : n≤7) : Segment X B s n := by
  refine ⟨?_,S.west,S.arrive,S.east⟩
  intro i hi
  have h := run_bound s i n hi
  have he := S.arrive
  exact S.guard i hi (by omega)

theorem Reach.launch (S : Reach X B s n) (hn : 0<n) :
    let a := shot B (run s n)
    1≤a ∧ a≤14 ∧ (run s n).pos=point X B 0 (entrance a) := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    by_cases h : n=0
    · exact (S.short (by omega)).launch hn
    rw [← step_add]
    exact ih S.tail (by omega)

theorem Reach.even (S : Reach X B s n) (hn : 1<n) :
    shot B (run s n)%2=0 := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    by_cases h : n=1
    · by_cases hodd : shot B (run s (n+1))%2=0
      · exact hodd
      have e := (S.short (by omega)).direct (by omega) (by omega)
      omega
    rw [← step_add]
    exact ih S.tail (by omega)

theorem Reach.initial (S : Reach X B s n) (hw : lambda s.pos<2*X-B-1) :
    shot B (run s n)%2=0 := by
  by_cases hn : n≤7
  · exact (S.short hn).initial hw
  exact S.even (by omega)

/-- A forced same-cut bounce must return immediately; a longer segment
must launch on a regular (even) lane. -/
theorem Reach.resume (hw : WestAt X B s t b h)
    (hp : s.pos=point X B 0 (entrance a)) (hs : shot B s=a)
    (S : Reach (X+d) B (run s t) n) :
    permit a h d (shot B (run (run s t) n))=true := by
  by_cases hn : n≤7
  · exact (S.short hn).resume hw hp hs
  have he := S.even (by omega)
  have hb : (shot B (run (run s t) n)%2==0)=true := beq_iff_eq.mpr he
  by_cases hd : 0<d
  · simp [permit,hd,hb]
  have hz : d=0 := by omega
  subst d
  by_cases ha : a=h+1
  · let u := run s t
    have hpos : u.pos=westPoint X B h := hw.2.2.1
    have hdir : u.dir=.north := hw.2.2.2.1
    have ho := hw.2.1
    have he' : entrance a=h+1 := by unfold entrance;omega
    rw [he'] at hp
    have hpor : move s.pos .west=u.pos := by
      rw [hp,hpos]
      apply Prod.ext <;>
        simp only [move,point,westPoint,Int.natCast_zero,Int.add_zero,Int.sub_zero] <;> omega
    have hws : weight s.pos=B+(h+1:Nat) := by rw [hp,point_weight]
    have hl : lambda u.pos=2*X-B-1 := by rw [hpos];simp only [westPoint,lambda];omega
    have hc : u.board u.pos=false := by
      have hbit : u.board u.pos=s.board u.pos := hw.2.2.2.2.2 _ (by omega)
      unfold shot at hs
      rw [hpor,←hbit] at hs
      cases hv : u.board u.pos
      · rfl
      · rw [hv] at hs;simp only [ite_true] at hs;omega
    have hnext : (step u).dir=.east := by simp [step,hdir,hc,turn,Direction.right]
    have hdev := change_step u
    rw [hnext,dLambda] at hdev
    have hwest := S.west 1 (by omega)
    change lambda (step u).pos<2*(X+(0:Nat))-B at hwest
    omega
  · have hbad : ¬ (a == h+1)=true := fun h => ha (eq_of_beq h)
    rw [permit,ite_eq_right hd,ite_eq_right hbad,he]
    rfl

#print axioms first_reach
#print axioms Reach.resume

end LangtonsAnt.Fourteen.Window
