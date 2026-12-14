import FoldPatchCycle

/-!
# Explicit fuel for all preterminal launches

A returning launch has to leave enough time to move from x=X−1 to
the translated arrival at x=X+m. Both endpoint headings are horizontal.
It therefore finishes within P−2(m+1) steps from its own arrival,
not merely before P.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

private def front (s : State) := 2*s.pos.1+(if s.dir.horizontal then 0 else 1)

private theorem front_tick (s : State) : front (step s) ≤ front s+1 := by
  cases hd : s.dir <;> cases hc : s.board s.pos <;>
    simp [front,step,hd,hc,move,turn,Direction.horizontal,Direction.left,Direction.right] <;> omega

private theorem front_move (s : State) (n : Nat) : front (run s n) ≤ front s+n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := front_tick (run s n)
    rw [run_succ]
    omega

variable {s u : State} {v : Point} {a b r T P F t : Nat} {X Y : Int} {is : List Nat}
  {l : List Int}

theorem Panel.return_budget (h : Panel s T P v X) (hf : Flight s X a r) :
    r-(a+1)+2*(v.1.toNat+1)≤P := by
  have ht : T≤a+1 := Nat.le_of_not_lt
    (fun hh => Int.not_le_of_gt (h.far _ (by omega)) hf.enter.2)
  have hs := east_return_shorter_than_period h.shift h.advance h.period ht X hf.back
    (fun j hj => hf.abroad j (by omega))
  have hd := front_move (run s r) (a+1+P-r)
  rw [←run_add,show r+(a+1+P-r)=a+1+P by omega] at hd
  obtain ⟨hp,hh⟩ := h.shift _ ht
  obtain ⟨he,ha⟩ := crossing_pose hf.enter
  obtain ⟨hx,hw⟩ := hf.landing
  simp only [front,hp,hh,he,ha,hx,hw,Direction.horizontal,ite_true] at hd
  have := h.advance
  have := hf.positive
  omega

theorem test_delay_budget (ht : test v P l=true) :
    delay P l+2*(v.1.toNat-1)≤P := by
  have hm := (test_positive ht).1
  obtain ⟨_,hq,_,hr⟩ := test_delay ht
  have hd := front_move (run (seed P l) (delay P l)) (P-delay P l)
  rw [←run_add,show delay P l+(P-delay P l)=P by omega] at hd
  obtain ⟨hp,hh⟩ := test_highway ht 0 (Nat.le_refl _)
  obtain ⟨⟨he,ha,_⟩,_⟩ := hr 0
  obtain ⟨hx,hw⟩ := seed_pose P l
  obtain ⟨hy,hz⟩ := seed_pose P (advance P l)
  rw [Nat.zero_add,run_zero] at hp hh
  rw [Nat.add_zero,run_zero] at he ha
  simp only [front,hp,hh,he,ha,addPoint,hx,hw,hy,hz,Direction.horizontal,ite_true] at hd
  omega

private theorem Panel.prepared (h : Panel s T P v X)
    (ha : Crossing X s a) (hat : a<t)
    (he : eastEntries X s t=eastEntries X s (a+1)++is)
    (hm : Mirrors 0 (X,Y) u (run s (a+1)))
    (hF : P≤F+2*(v.1.toNat+1)) : Ready F u (is.map (fun j => row s j-Y)) := by
  induction is generalizing a u with
  | nil => trivial
  | cons b is ih =>
    obtain ⟨hab,hbt,hb,hz,he'⟩ := next_entry (by omega) he
    obtain ⟨r,hf,_,_⟩ := flight_between ha hb hab hz
    have hbnd := h.return_budget hf
    have hd := h.return_time hf hm
    have hp := hf.positive
    have hw : (returned P u).pos.1<0 := by
      rw [(duration_valid P u).2.1,hd]
      have hh := congrArg Prod.fst (mirror_from_source hm (show a+1≤r by omega)
        (fun j hj hj' => hf.abroad j (by omega) hj')).1
      simp only [addPoint] at hh
      have := hf.back
      omega
    have hu : returned F u=returned P u := by
      have hx := (duration_valid P u).2.1
      rw [hx] at hw ⊢
      exact returned_at (by omega) hw (duration_valid P u).2.2
    rw [List.map_cons,Ready,hu]
    exact ⟨hw,ih hb hbt he' (h.relaunch ha hb hab hz hm)⟩

theorem Panel.settled (h : Panel s T P v X) (g : Complete s X Y l t)
    (hF : P≤F+2*(v.1.toNat+1)) : Settled F l := by
  obtain ⟨a,is,he,ha,hi⟩ := g.unpack
  have he₀ : eastEntries X s t=eastEntries X s 0++a::is := he
  obtain ⟨_,hat,hc,hz,he'⟩ := next_entry (Nat.zero_le _) he₀
  have hx (j : Nat) (_ : 0≤j) (hj : j<a+1) : (run s j).pos.1<X :=
    west_in_gap (show (run s 0).pos.1<X from g.before) hz (Nat.zero_le _) (by omega)
  let B : Board := fun _ => false
  have hm : Mirrors 0 (X,Y) (launch B (row s a-Y)) (run s (a+1)) := by
    apply mirror_launch hc
    intro p hp
    have hr : X≤(addPoint p (X,Y)).1 := by simp only [addPoint];omega
    rw [eastern_board_fixed (Nat.zero_le (a+1)) hx hr,run_zero]
    exact g.white _ hr
  rw [ha,Int.sub_self] at hm
  rw [←hi]
  exact h.prepared hc hat he' hm hF

theorem test_settled (ht : test v P l=true) (hF : P≤F+2*(v.1.toNat+1)) :
    Settled F l := by
  have hh := Int.mul_le_mul_of_nonneg_left (show 1≤v.1 from (test_positive ht).1)
    (Int.natCast_nonneg (P+1))
  rw [Int.mul_one] at hh
  have hk : (P:Int)<((P+1:Nat):Int)*v.1 := by omega
  exact (test_panel ht hk).settled (test_complete ht (Int.le_of_lt hk)) hF

#print axioms Panel.return_budget
#print axioms test_delay_budget
#print axioms Panel.settled
#print axioms test_settled

end LangtonsAnt.FreshPieces.Fold
