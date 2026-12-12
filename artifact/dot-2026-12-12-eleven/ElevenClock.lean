import ElevenCount

/-! Sum over all fully crossed fresh cuts in an arbitrarily long block.
The fixed initial gap and the terminal partial period disappear from
the resulting exact speed inequality. -/
namespace LangtonsAnt.Oblique.Eleven

variable {s : State} {q : Bool} {m y L : Int} {P : Nat}

theorem floor_step (s : State) (N j : Nat) :
    (run s N).pos.1 - j ≤ (run s (N+j)).pos.1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := xstep s (N+j)
    rw [←Nat.add_assoc]
    omega

theorem late (h : HighwayFrom s 0 P (m,y)) (hp : 0 < P) (hm : 0 < m)
    (N t : Nat) (ht : N ≤ t) :
    (run s N).pos.1 - P ≤ (run s t).pos.1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases hj : j ≤ P
    · have := floor_step s N j
      omega
    have hh : (run s (N+(j-P)+P)).pos.1 = (run s (N+(j-P))).pos.1+m :=
      congrArg Prod.fst (h (N+(j-P)) (Nat.zero_le _)).1
    rw [show N+(j-P)+P=N+j by omega] at hh
    have := ih (j-P) (by omega)
    omega

theorem blocks (h : HighwayFrom s 0 P (m,y)) (k : Nat) :
    (run s (P*k)).pos.1 = s.pos.1 + k*m ∧ (run s (P*k)).dir = s.dir := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hx : (run s (P*k+P)).pos.1 = (run s (P*k)).pos.1 + m :=
      congrArg Prod.fst (h (P*k) (Nat.zero_le _)).1
    have hd := (h (P*k) (Nat.zero_le _)).2
    rw [Nat.mul_succ,hx,hd,ih.1,ih.2,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
    exact ⟨by omega,rfl⟩

theorem fresh (hf : FiniteSupport s.board) :
    ∃ X : Int, s.pos.1 < X ∧ ∀ p : Point, X ≤ p.1 → s.board p = false := by
  obtain ⟨ps,hps⟩ := hf
  have hbound (l : List Point) : ∃ M : Int, ∀ p ∈ l, p.1 < M := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons p l ih =>
      obtain ⟨M,hM⟩ := ih
      refine ⟨max M (p.1+1),fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl|hr
      · omega
      · have := hM r hr
        omega
  obtain ⟨M,hM⟩ := hbound ps
  refine ⟨max M (s.pos.1+1),by omega,fun p hp => ?_⟩
  cases he : s.board p
  · rfl
  · have := hM p (hps p he)
    omega

theorem Checked.speed (tab : Checked)
    (hs : ∀ t, L ≤ rank q (run s t).pos ∧ rank q (run s t).pos ≤ L+32)
    (hf : FiniteSupport s.board) (h : HighwayFrom s 0 P (m,y)) (hp : 0 < P) (hm : 0 < m) :
    46*m ≤ P := by
  obtain ⟨X,h0,hw⟩ := fresh hf
  let G := X+P-s.pos.1
  let k := (48*G+1).toNat
  let j := ((k:Int)*m-G).toNat
  have hg : 0 < G := by unfold G; omega
  have hk : (k:Int) = 48*G+1 := by unfold k; omega
  have hmul := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ m) (by omega : 0 ≤ (k:Int))
  rw [Int.mul_one] at hmul
  have hj : (j:Int) = (k:Int)*m-G := by unfold j; omega
  obtain ⟨hx,hd⟩ := blocks h k
  have he (t : Nat) (ht : P*k ≤ t) : X+j ≤ (run s t).pos.1 := by
    have := late h hp hm (P*k) t ht
    unfold G at hj
    omega
  have hn := tab.many hs h0 hw j he
  have hb := budget s X (P*k)
  have hphase : phase (run s (P*k)) = phase s := by unfold phase; rw [hd]
  rw [hphase,Int.natCast_mul,Int.mul_comm (P:Int)] at hb
  by_cases hu : (P:Int) < 46*m
  · have ha := Int.mul_le_mul_of_nonneg_left (by omega : (P:Int)+1 ≤ 46*m)
      (by omega : 0 ≤ (k:Int))
    rw [Int.mul_add,Int.mul_one,Int.mul_left_comm (k:Int) 46 m] at ha
    omega
  · omega

end LangtonsAnt.Oblique.Eleven
