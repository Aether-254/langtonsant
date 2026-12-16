import RidgeDoor
namespace LangtonsAnt.Oblique.Ridge

variable {A Y : Int} {s : State} {r : Row} {N w p : Nat}
    {dest : Nat → Row} {D : Row → Prop} {u c d : Bool}

theorem actual_edge (hc : launch r dest p u = true)
    (hw : (r.lane (if u then p else 0)).testBit w = true) (c d : Bool) :
    edge r dest p u c d = true := by
  have hn : r.lane (if u then p else 0) ≠ 0 := by
    intro he
    simp [he] at hw
  simp only [launch,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at hc
  have h := hc.resolve_left hn
  cases c <;> cases d
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

theorem port_mem (ht : At s A Y (r.depth) p (V u)) (hs : Stop s A Y N)
    (hr : r.depth ≤ 3) : p ∈ ports := by
  have := ht.space hs
  have := ht.even hs
  have := ht.floor hs
  simp only [ports,List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem top_sound (hd : ∀ j, D (dest j)) (hr : D r) (h0 : r.depth = 0)
    (hs : Stop s A Y N) (ht : At s A Y 0 p (V u))
    (hi : Inner A Y s.board (base r) r.mask)
    (he : Extra A Y r w s.board) (hw : w < 4096)
    (hm : (r.lane (if u then p else 0)).testBit w = true)
    (hc : check r dest = true)
    (ih : ∀ (a : State) (m : Nat), m < N → Stop a A Y m → Ready D A Y a → False) :
    False := by
  have hl := level hc
  have hq : base r = 1 := by simp [base,h0]
  have hp : p ∈ ports := port_mem (r:=r) (by rw [h0];exact ht) hs hl.1
  simp only [check,h0,beq_self_eq_true,↓reduceIte,List.all_eq_true,Bool.and_eq_true] at hc
  have hu : launch r dest p u = true := by
    cases u
    · exact (hc p hp).1
    · exact (hc p hp).2
  have hp' : 2 ≤ p ∧ p ≤ 12 := by
    have := ht.space hs
    have := ht.even hs
    have := ht.floor hs
    omega
  let c := w.testBit (p-1)
  let e := u != c
  let j := shift p e
  have hj : 0 < j ∧ p-1 ≠ j-1 := by unfold j shift;split <;> omega
  have ht' : At (step s) A Y 0 j (H e) := ht.side (by omega)
    ((he h0).read ht (by omega) (by omega))
  have hn := ht.start hs (by omega)
  have hs' := hs.next hn
  have hn' := ht'.start hs' hj.1
  have hj' : j ≤ 12 := by have := ht'.space hs';omega
  let d := w.testBit (j-1)
  have hcol : (step s).board (step s).pos = d := by
    rw [((he h0).bump ht (by omega)).read ht' hj.1 hj']
    simp [Nat.testBit_two_pow_of_ne hj.2,d]
  let w' := w ^^^ 2^(p-1) ^^^ 2^(j-1)
  have hb : w' < 4096 :=
    Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (n:=12) hw
      (Nat.pow_lt_pow_right (by decide) (by omega)))
      (Nat.pow_lt_pow_right (by decide) (by omega))
  have htape : Top A Y (step (step s)).board w' :=
    ((he h0).bump ht (by omega)).bump ht' hj.1
  have hi' : Inner A Y (step s).board (base r) r.mask :=
    hi.keep (by have := ht.col;have := ht.height;omega)
  have hi'' : Inner A Y (step (step s)).board (base r) r.mask :=
    hi'.keep (by have := ht'.col;have := ht'.height;omega)
  have hbit : (if e == d then r.lane 0 else door r dest (j-1)).testBit w' = true := by
    have hbkt := actual_edge hu hm c d
    change (if 12 < j then true else bucket (r.lane (if u then p else 0))
      (if e == d then r.lane 0 else door r dest (j-1)) (p-1) (j-1) c d) = true at hbkt
    rw [ite_eq_right (by omega : ¬ 12 < j)] at hbkt
    exact bucket_sound hbkt hj.2 hw hm rfl rfl
  by_cases eq : e=d
  · rw [ite_eq_left (by simp [eq] : (e == d) = true)] at hbit
    refine ih _ _ (by omega : N-1-1 < N) (hs'.next hn')
      ⟨r,w',hr,hb,hi'',fun _ => htape,.inl ⟨?_,fun _ => hbit⟩⟩
    rw [h0]
    exact .inr (ht'.top_return hcol eq)
  · rw [ite_eq_right (by simp [eq] : ¬ (e == d) = true)] at hbit
    exact door_sound hd hl.2 (hs'.next hn') (by rw [hq];exact ht'.top_enter hj.1 hcol eq)
      hi'' (fun _ => htape) hb hbit (fun a m h => ih a m (by omega))

end LangtonsAnt.Oblique.Ridge
