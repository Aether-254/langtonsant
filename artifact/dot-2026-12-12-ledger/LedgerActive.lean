import LedgerRepeat

/-!
# Last first-use time of active initial ink

For a finite-support start translating from T by v every P steps,
put L=‖v‖₁ and J=floor((P+L)/(2L)). If an initially black point is
ever queried, its first query is strictly before T + J(P−L).
This statement does not place any bound on the locations of unused
black points.
-/
namespace LangtonsAnt.Pigment.Ledger
set_option maxHeartbeats 0
variable {s : State} {T P k : Nat} {v x : Point}

theorem ceiling (xs : List Point) (v : Point) :
    ∃ m : Int, ∀ p∈xs, gauge v p≤m := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons p xs ih =>
    obtain ⟨m,h⟩ := ih
    refine ⟨max m (gauge v p),?_⟩
    intro q e
    rcases List.mem_cons.mp e with rfl|b
    · omega
    have a := h q b
    omega

theorem First.untoggled (a : First s k) :
    readColor s k=s.board (run s k).pos :=
  board_unchanged_of_avoids s _ k a

theorem First.white (a : First s k) (h : HighwayFrom s 0 P v) (p : 0<P)
    (u : FiniteSupport s.board) (l : cutoff P (stride v)≤k) :
    readColor s k=false := by
  apply Bool.eq_false_iff.mpr
  intro ink
  obtain ⟨xs,c⟩ := u
  obtain ⟨m,b⟩ := ceiling xs v
  let j := (m-rise s v k).toNat+1
  obtain ⟨z,d⟩ := a.always h l j
  have lim : rise s v (k+j*P)≤m :=
    b _ (c _ (z.untoggled.symm.trans (d.trans ink)))
  rw [rise_mul h] at lim
  have e := Nat.mul_le_mul_left j (stride_bounds h p).1
  rw [Nat.mul_one] at e
  unfold j at lim e
  omega

theorem advance (h : HighwayFrom s T P v) : HighwayFrom (run s T) 0 P v := by
  intro n _
  rw [←run_add,←run_add,←Nat.add_assoc]
  exact h (T+n) (by omega)

theorem First.tail (a : First s (T+k)) : First (run s T) k := by
  intro t l
  rw [←run_add,←run_add]
  exact a (T+t) (by omega)

theorem First.late_white (a : First s k) (h : HighwayFrom s T P v) (p : 0<P)
    (u : FiniteSupport s.board) (l : T+cutoff P (stride v)≤k) :
    s.board (run s k).pos=false := by
  rw [←a.untoggled]
  have e : T+(k-T)=k := by omega
  have init : First s (T+(k-T)) := e.symm ▸ a
  have w := (init.tail (T:=T)).white (advance h) p (finiteSupport_run _ u _) (by omega)
  unfold readColor at w ⊢
  rw [←run_add,e] at w
  exact w

theorem active (h : HighwayFrom s T P v) (p : 0<P) (u : FiniteSupport s.board)
    (ink : s.board x=true) (ever : ∃ k, (run s k).pos=x) :
    ∃ k<T+cutoff P (stride v), (run s k).pos=x := by
  obtain ⟨k,e,b⟩ := exists_first_nat (fun j => (run s j).pos=x) ever
  have f : First s k := by
    intro j l t
    exact b j l (t.trans e)
  refine ⟨k,?_,e⟩
  by_cases r : T+cutoff P (stride v)≤k
  · have c := f.late_white h p u r
    rw [e,ink] at c
    contradiction
  omega

#print axioms First.white
#print axioms First.late_white
#print axioms active
end LangtonsAnt.Pigment.Ledger
