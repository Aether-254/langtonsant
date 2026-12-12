import SpanTwelveRims

namespace LangtonsAnt.WidthTen.Certified

open GeneratedDict DiagonalStrip

private theorem rim_move_weight (p : Point) (d : Direction) :
    weight (move p d) = weight p + dy d := by
  cases d <;> simp [move,dy,weight] <;> omega

/-- All interior-in-time visits to a horizontal-arrival rim of an
even-width strip read white. Only the predecessor and successor strip
guards and the conserved arrival parity are used. -/
theorem even_rim_read_white {s : State} {B W : Int} (hW : W%2=0)
    (ha : (B+1)%2 = axisParity s) (t : Nat) (ht : 0<t)
    (hprev : B ≤ weight (run s (t-1)).pos ∧ weight (run s (t-1)).pos ≤ B+W)
    (hnext : B ≤ weight (run s (t+1)).pos ∧ weight (run s (t+1)).pos ≤ B+W)
    (hrim : weight (run s t).pos=B ∨ weight (run s t).pos=B+W) :
    readColor s t = false := by
  have hap := ha.trans (axisParity_run s t).symm
  have hh : (run s t).dir.horizontal = true := by
    unfold axisParity at hap
    cases hd : (run s t).dir.horizontal
    · rw [hd] at hap
      simp at hap
      omega
    · rfl
  cases t with
  | zero => omega
  | succ k =>
    rw [show k+1-1=k by omega] at hprev
    have hp : weight (run s (k+1)).pos =
        weight (run s k).pos + dy (run s (k+1)).dir := rim_move_weight _ _
    have hn : weight (run s (k+1+1)).pos =
        weight (run s (k+1)).pos + dy (turn (readColor s (k+1)) (run s (k+1)).dir) :=
      rim_move_weight _ _
    rw [hn] at hnext
    cases hd : (run s (k+1)).dir <;> rw [hd] at hh hp hnext <;>
      cases hc : readColor s (k+1) <;>
      simp [-run_succ,hc,Direction.horizontal,turn,Direction.left,Direction.right,dy]
        at hh hp hnext ⊢ <;> omega

/-- A fresh rim bit is an exact, persistent record of a completed visit.
The initial head must not be on the selected cell. The final head can
be on one of the rims: the inequality on visit time is then strict. -/
theorem fresh_even_rim_ink {s : State} {p : Point} {B W : Int} {N : Nat}
    (hW : W%2=0) (ha : (B+1)%2=axisParity s)
    (h0 : s.board p=false) (hpos : s.pos≠p)
    (hs : ∀ j≤N, B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B+W)
    (hrim : weight p=B ∨ weight p=B+W) :
    (run s N).board p = true ↔ ∃ j<N, (run s j).pos=p := by
  induction N with
  | zero => simp [h0]
  | succ N ih =>
    have hi := ih (fun j hj => hs j (by omega))
    change flip (run s N).board (run s N).pos p = true ↔ _
    by_cases he : (run s N).pos=p
    · have hn : 0<N := by
        cases N
        · exact (hpos he).elim
        · omega
      have hw := even_rim_read_white hW ha N hn (hs _ (by omega))
        (hs _ (by omega)) (by rwa [he])
      change (run s N).board (run s N).pos=false at hw
      rw [he] at hw
      rw [he,flip_same,hw]
      simp only [Bool.not_false]
      exact ⟨fun _ => ⟨N,by omega,he⟩,fun _ => trivial⟩
    · rw [flip_other _ (Ne.symm he),hi]
      constructor
      · rintro ⟨j,hj,hp⟩
        exact ⟨j,by omega,hp⟩
      · rintro ⟨j,hj,hp⟩
        have hj' : j<N := by
          by_cases h : j=N
          · subst j
            exact (he hp).elim
          · omega
        exact ⟨j,hj',hp⟩

theorem fresh_even_rim_visit_unique {s : State} {p : Point} {B W : Int} {N : Nat}
    (hW : W%2=0) (ha : (B+1)%2=axisParity s)
    (h0 : s.board p=false) (hpos : s.pos≠p)
    (hs : ∀ j≤N, B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B+W)
    (hrim : weight p=B ∨ weight p=B+W)
    {i j : Nat} (hi : i<j) (hj : j<N)
    (hpi : (run s i).pos=p) (hpj : (run s j).pos=p) : False := by
  have hblack := (fresh_even_rim_ink hW ha h0 hpos (N:=j)
    (fun k hk => hs k (by omega)) hrim).2 ⟨i,hi,hpi⟩
  have hwhite := even_rim_read_white hW ha j (by omega) (hs _ (by omega))
    (hs _ (by omega)) (by rwa [hpj])
  change (run s j).board (run s j).pos=false at hwhite
  rw [hpj,hblack] at hwhite
  contradiction

theorem nonstandard_span_twelve_aligned {s : State} (hf : FiniteSupport s.board)
    (B : Int) (S : Nat)
    (hs : ∀ n ≥ S, B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+12)
    (hn : ¬ EventuallyStandard s) : (B+1)%2=axisParity s := by
  by_cases h : (B+1)%2=axisParity s
  · exact h
  have hp : 0 ≤ axisParity s ∧ axisParity s ≤ 1 := by unfold axisParity; omega
  have hb : B%2=axisParity s := by omega
  have hh : (B+12)%2=axisParity s := by omega
  apply False.elim
  apply hn
  apply standard_of_trimmed checkedRoster hf B (B+12) S _ hs
  simp only [axisPenalty,ite_eq_left hb,ite_eq_left hh]
  omega

/-- In the nonstandard span-twelve case the two required rim visits in
every sufficiently far fresh thirteen-column crossing leave two
visible, black bits. The output uses time one step after the horizon
so a rim arrival at the endpoint counts as a completed visit. -/
theorem nonstandard_span_twelve_ink {s : State} (hf : FiniteSupport s.board)
    (B : Int) (S : Nat)
    (hs : ∀ n ≥ S, B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+12)
    (hn : ¬ EventuallyStandard s) :
    ∃ A : Int, ∀ X ≥ A, ∀ N : Nat, X+13 ≤ (run s (S+N)).pos.1 →
      ∃ p q : Point,
        X-1 ≤ p.1 ∧ p.1 ≤ X+13 ∧ X-1 ≤ q.1 ∧ q.1 ≤ X+13 ∧
        weight p=B ∧ weight q=B+12 ∧
        (run s (S+N+1)).board p=true ∧ (run s (S+N+1)).board q=true := by
  obtain ⟨A,hA⟩ := fresh_span_twelve_rims hf B S hs hn
  let t := run s S
  obtain ⟨C,hC,hwhite⟩ := fresh_east_cut (finiteSupport_run s hf S)
  have ha := (nonstandard_span_twelve_aligned hf B S hs hn).trans (axisParity_run s S).symm
  refine ⟨max A (C+1),fun X hX N hN => ?_⟩
  obtain ⟨i,j,his,hin,hjs,hjn,hix,hix',hjx,hjx',hiw,hjw⟩ := hA X (by omega) N hN
  let p := (run s i).pos
  let q := (run s j).pos
  have hp0 := hwhite p (by dsimp [p]; omega)
  have hq0 := hwhite q (by dsimp [q]; omega)
  have hposp : t.pos ≠ p := by
    intro e
    have he := congrArg Prod.fst e
    dsimp [p,t] at he
    omega
  have hposq : t.pos ≠ q := by
    intro e
    have he := congrArg Prod.fst e
    dsimp [q,t] at he
    omega
  have hr (n : Nat) : run t n = run s (S+n) := (run_add s S n).symm
  have hguard (n : Nat) (_ : n≤N+1) :
      B ≤ weight (run t n).pos ∧ weight (run t n).pos ≤ B+12 := by
    rw [hr]
    exact hs _ (by omega)
  have hp := (fresh_even_rim_ink (by decide : (12:Int)%2=0) ha hp0 hposp hguard
    (Or.inl hiw)).2 ⟨i-S,by omega,by rw [hr,show S+(i-S)=i by omega]⟩
  have hq := (fresh_even_rim_ink (by decide : (12:Int)%2=0) ha hq0 hposq hguard
    (Or.inr hjw)).2 ⟨j-S,by omega,by rw [hr,show S+(j-S)=j by omega]⟩
  rw [hr, ← Nat.add_assoc] at hp hq
  exact ⟨p,q,hix,hix',hjx,hjx',hiw,hjw,hp,hq⟩

#print axioms even_rim_read_white
#print axioms fresh_even_rim_ink
#print axioms fresh_even_rim_visit_unique
#print axioms nonstandard_span_twelve_aligned
#print axioms nonstandard_span_twelve_ink

end LangtonsAnt.WidthTen.Certified
