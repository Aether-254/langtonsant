import BightLoop

/-!
# The two layers immediately behind a fresh diagonal record

Local coordinates put the first record at the east-facing origin.
Earlier arrivals at level −1 are impossible: their arrival axis
forces a black read for containment, but the first one is white.
All earlier departures on level −2 are therefore white reads.
-/
namespace LangtonsAnt.Pigment.Inlet
set_option maxHeartbeats 750000
variable {s : State} {t i m : Nat} {p : Point}

structure Arrival (s : State) (t : Nat) : Prop where
  start : weight s.pos< -2
  clean : ∀ p, -2≤weight p → s.board p=false
  past : ∀ i<t, weight (run s i).pos<0
  origin : (run s t).pos=(0,0)
  east : (run s t).dir=.east

theorem Arrival.parity (e : Arrival s t) (i : Nat) :
    axisParity (run s i)=1 := by
  rw [axisParity_run,←axisParity_run s t]
  unfold axisParity
  rw [e.origin,e.east];rfl

theorem Arrival.one_axis (e : Arrival s t) (a : weight (run s i).pos= -1) :
    (run s i).dir.horizontal=false := by
  have v := e.parity i
  unfold axisParity at v
  rw [a] at v
  cases h : (run s i).dir.horizontal <;> rw [h] at v <;> first | rfl | contradiction

theorem Arrival.two_axis (e : Arrival s t) (a : weight (run s i).pos= -2) :
    (run s i).dir.horizontal=true := by
  have v := e.parity i
  unfold axisParity at v
  rw [a] at v
  cases h : (run s i).dir.horizontal <;> rw [h] at v <;> first | rfl | contradiction

theorem local_max (a : weight (run s i).pos≤weight (run s (i+1)).pos)
    (b : weight (run s (i+2)).pos≤weight (run s (i+1)).pos) :
    readColor s (i+1)=(!(run s (i+1)).dir.horizontal) :=
  corner_color (d:=(run s (i+1)).dir) (black:=readColor s (i+1)) rfl a b

theorem Arrival.one (e : Arrival s t) (l : i+1<t) :
    weight (run s i).pos< -1 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero => have c := e.start;rw [run_zero];omega
    | succ i =>
      have k := e.past (i+1) (by omega)
      by_cases a : weight (run s (i+1)).pos= -1
      · have w := local_max (s:=s) (i:=i)
          (by have h := ih i (by omega) (by omega);omega)
          (by have h := e.past (i+2) l;omega)
        have z := board_unchanged_of_avoids s (run s (i+1)).pos (i+1) (by
          intro j u b
          have v := ih j u (by omega)
          rw [b] at v;omega)
        unfold readColor at w
        rw [z,e.clean _ (by omega),e.one_axis a] at w
        contradiction
      omega

theorem Arrival.two (e : Arrival s t) (l : i+2<t)
    (a : weight (run s i).pos= -2) : readColor s i=false := by
  cases i with
  | zero => rw [run_zero] at a;have h := e.start;omega
  | succ i =>
    have w := local_max (s:=s) (i:=i)
      (by have h := e.one (i:=i) (by omega);omega)
      (by have h := e.one (i:=i+2) (by omega);omega)
    rw [w,e.two_axis a];rfl

theorem Arrival.ink (e : Arrival s t) (l : m+2≤t) (h : weight p= -2) :
    (run s m).board p=true ↔ ∃ i<m, (run s i).pos=p := by
  induction m with
  | zero => simp [e.clean p (by omega)]
  | succ m ih =>
    change flip (run s m).board (run s m).pos p=true ↔ _
    by_cases b : (run s m).pos=p
    · have w := e.two (i:=m) (by omega) (by rw [b,h])
      unfold readColor at w
      rw [b] at w
      rw [b,flip_same,w]
      exact iff_of_true rfl ⟨m,by omega,b⟩
    rw [flip_other _ (Ne.symm b),ih (by omega)]
    constructor
    · rintro ⟨j,u,v⟩
      exact ⟨j,by omega,v⟩
    rintro ⟨j,u,v⟩
    exact ⟨j,by have x : j≠m := fun k => b (k ▸ v);omega,v⟩

#print axioms Arrival.parity
#print axioms Arrival.one_axis
#print axioms Arrival.two_axis
#print axioms local_max
#print axioms Arrival.one
#print axioms Arrival.two
#print axioms Arrival.ink
end LangtonsAnt.Pigment.Inlet
