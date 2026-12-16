import EdgeAgreement

/-!
Bridge from the finite dual-credit test to an actual run. A scan may
terminate vacuously above the triangle; the run may not. Between scans
the board outside the triangle is unrestricted.
-/
namespace LangtonsAnt.Oblique.Flow.Roof
open DiagonalStrip

variable {s : State} {o : Point} {i n K fuel b x y k : Nat} {C : Credit}

theorem entry_port (ho : ¬inside n (rel o s.pos)) (hu : ¬above n (rel o s.pos))
    (hi : inside n (rel o (step s).pos)) (ha : (weight o+n+1)%2 = axisParity s) :
    ∃ j < n+1,
      (j%2 = n%2 ∧ rel o (step s).pos = (0,(j:Int)) ∧ (step s).dir = .east) ∨
      (j%2 ≠ n%2 ∧ rel o (step s).pos = ((j:Int),0) ∧ (step s).dir = .north) := by
  rw [←axisParity_step s] at ha
  unfold axisParity at ha
  have hm : (step s).pos = move s.pos (step s).dir := rfl
  cases hd : (step s).dir <;>
    simp only [inside,above,rel,weight,hm,hd,move,Direction.horizontal,
      Bool.false_eq_true,↓reduceIte,Prod.ext_iff] at hi ho hu ha ⊢
  · exact ⟨(s.pos.1-o.1).toNat,by omega,.inr ⟨by omega,by constructor <;> omega,trivial⟩⟩
  · exact ⟨(s.pos.2-o.2).toNat,by omega,.inl ⟨by omega,by constructor <;> omega,trivial⟩⟩
  · omega
  · omega

theorem Safe.enter (hs : Safe n K fuel C)
    (hx : x ≤ balance C b true) (hy : y ≤ balance C b false) (hx₀ : 1 ≤ x)
    (ho : ¬inside n (rel o s.pos)) (hu : ¬above n (rel o s.pos))
    (hi : inside n (rel o (step s).pos)) (ha : (weight o+n+1)%2 = axisParity s) :
    scan n C fuel b (rel o (step s).pos) (step s).dir x y = true := by
  have hn : C b ≠ 0 := by
    intro h
    simp [balance,h] at hx
    omega
  obtain ⟨j,hj,hp⟩ := entry_port ho hu hi ha
  have hc := hs.closed b
  simp only [test,hn,↓reduceIte,Bool.and_eq_true,List.all_eq_true] at hc
  have hh := hc.2 j (List.mem_range.mpr hj)
  unfold launch at hh
  rcases hp with ⟨h,pos,dir⟩|⟨h,pos,dir⟩
  · rw [pos,dir]
    rw [ite_eq_left h] at hh
    exact scan_le hh hx hy
  · rw [pos,dir]
    rw [ite_eq_right h] at hh
    exact scan_le hh hx hy

private theorem scan_cap (hf : Fresh s o n) (hs : Safe n K fuel C)
    (ha : Agree n o (run s i).board b)
    (h : scan n C k b (rel o (run s i).pos) (run s i).dir x y = true) :
    x ≤ K+1 ∧ y ≤ K+1 := by
  induction k generalizing b i x y with
  | zero => contradiction
  | succ k ih =>
    by_cases hp : inside n (rel o (run s i).pos)
    · have := ih (i:=i+1) (ha.flip_in hp) (scan_in h ha hp)
      omega
    have := scan_out h (hf.roof i) hp
    have := hs.cap b
    omega

private theorem idle (hx : x ≤ balance C b true) (hy : y ≤ balance C b false)
    (ho : ¬inside n (rel o s.pos)) (hu : ¬above n (rel o s.pos)) :
    scan n C 1 b (rel o s.pos) s.dir x y = true := by
  rw [scan,ite_eq_right hu,ite_eq_right ho]
  exact decide_eq_true ⟨hx,hy⟩

theorem Safe.trace (hs : Safe n K fuel C) (hf : Fresh s o n)
    (ha : (weight o+n+1)%2 = axisParity s) (i : Nat) :
    ∃ b k, Agree n o (run s i).board b ∧
      scan n C k b (rel o (run s i).pos) (run s i).dir
        (paid true s o i+1) (paid false s o i+1) = true := by
  induction i with
  | zero =>
    refine ⟨0,1,?_,idle hs.initial.1 hs.initial.2 hf.start (hf.roof 0)⟩
    intro p hp
    simp [hf.blank p hp]
  | succ i ih =>
    obtain ⟨b,k,hb,hk⟩ := ih
    rw [paid,paid,Nat.add_right_comm _ _ 1,Nat.add_right_comm (paid false _ _ _) _ 1]
    by_cases hi : inside n (rel o (run s i).pos)
    · cases k with
      | zero => contradiction
      | succ k => exact ⟨_,k,hb.flip_in hi,scan_in hk hb hi⟩
    rw [no_fee true hi,no_fee false hi,Nat.add_zero,Nat.add_zero]
    obtain ⟨hx,hy⟩ := scan_out hk (hf.roof i) hi
    by_cases hp : inside n (rel o (run s (i+1)).pos)
    · exact ⟨b,fuel,hb.flip_out hi,hs.enter hx hy (by omega) hi (hf.roof i) hp
        (ha.trans (axisParity_run s i).symm)⟩
    · exact ⟨b,1,hb.flip_out hi,idle hx hy hp (hf.roof (i+1))⟩

theorem Safe.paid_bound (hs : Safe n K fuel C) (hf : Fresh s o n)
    (ha : (weight o+n+1)%2 = axisParity s) (u : Bool) (i : Nat) :
    paid u s o i ≤ K := by
  obtain ⟨b,k,hb,hk⟩ := hs.trace hf ha i
  have := scan_cap hf hs hb hk
  cases u <;> omega

theorem Safe.edge (hs : Safe n K fuel C) (hf : Fresh s o n)
    (ha : (weight o+n+1)%2 = axisParity s) (u : Bool) (i : Nat) :
    count s o (move o (horizontal u)) i ≤ K := by
  have hne : s.pos ≠ o := by
    intro he
    apply hf.start
    rw [(zero_iff _ _).mpr he]
    simp [inside,weight]
  exact Nat.le_trans (count_bound u hne i) (hs.paid_bound hf ha u (i+1))

#print axioms Safe.enter
#print axioms Safe.trace
#print axioms Safe.edge
end LangtonsAnt.Oblique.Flow.Roof
