import FoldAlign

/-!
# Exact time alignment and oriented read injectivity

An offset of k panel widths between matching synthesized tails forces
not only the k-fold vertical displacement, but also the exact elapsed
time kP. In particular two successful lists with the same initial
P-letter read block are equal.
-/

namespace LangtonsAnt.FreshPieces.Fold

variable {s u : State} {v w : Point} {i j P : Nat} {l r : List Int} {z : Int}

private theorem strictly_later (h : Synced s s i j (0,0)) (hj : j<i) : False := by
  have hh : HighwayFrom s j (i-j) (0,0) := by
    intro n hn
    have he := h (n-j)
    rwa [show i+(n-j)=n+(i-j) by omega,show j+(n-j)=n by omega] at he
  exact hh.drift_ne_zero (by omega) rfl

theorem Synced.same_time (h : Synced s s i j (0,0)) : i=j := by
  by_cases hj : j<i
  · exact (strictly_later h hj).elim
  by_cases hi : i<j
  · apply False.elim
    apply strictly_later (s:=s) _ hi
    intro n
    have he := h n
    simp only [addPoint,Int.add_zero,Prod.eta] at he ⊢
    exact ⟨he.1.symm,he.2.symm⟩
  omega

private theorem block_dir (hh : HighwayFrom s 0 P v) (a i : Nat) :
    (run s (P*a+i)).dir=(run s i).dir := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ,show P*a+P+i=P*a+i+P by omega,(hh _ (Nat.zero_le _)).2]
    exact ih

theorem Synced.period_time (h : Synced s s i j w) (hh : HighwayFrom s 0 P v)
    (hx : w.1=z*v.1) (hy : w.2=z*v.2) : (i:Int)-j=z*(P:Int) := by
  let a := (-z).toNat
  let b := z.toNat
  have hab : (b:Int)=z+(a:Int) := by dsimp [a,b];omega
  have he : Synced s s (P*a+i) (P*b+j) (0,0) := by
    intro n
    rw [Nat.add_assoc,Nat.add_assoc,(hh.word_blocks a (i+n)).1,(hh.word_blocks b (j+n)).1,
      block_dir hh,block_dir hh,(h n).1,(h n).2]
    refine ⟨?_,rfl⟩
    apply Prod.ext <;> simp only [addPoint,scalePoint,hab,Int.add_mul] <;> omega
  have ht := congrArg (fun n : Nat => (n:Int)) he.same_time
  simp only [Int.natCast_add,Int.natCast_mul,hab,Int.mul_add,Int.mul_comm (P:Int) z] at ht
  omega

theorem Synced.rigid_clock (h : Synced (seed P l) (seed P r) i j w)
    (hl : test v P l=true) (hr : test v P r=true) (hw : w.1=z*v.1) :
    l=r ∧ w.2=z*v.2 ∧ (i:Int)-j=z*(P:Int) := by
  obtain ⟨rfl,hy⟩ := h.rigid hl hr hw
  exact ⟨rfl,hy,h.period_time (test_highway hl) hw hy⟩

private theorem moved (p w : Point) (d : Direction) :
    move (addPoint p w) d=addPoint (move p d) w := by
  cases d <;> apply Prod.ext <;> simp only [move,addPoint] <;> omega

theorem synced_of_reads (hp : s.pos=addPoint u.pos w) (hd : s.dir=u.dir)
    (hc : ∀ n, readColor s n=readColor u n) : Synced s u 0 0 w := by
  intro n
  rw [Nat.zero_add]
  induction n with
  | zero => exact ⟨hp,hd⟩
  | succ n ih =>
    have he : (run s (n+1)).dir=(run u (n+1)).dir := by
      change turn (readColor s n) (run s n).dir=turn (readColor u n) (run u n).dir
      rw [hc n,ih.2]
    refine ⟨?_,he⟩
    change move (run s n).pos (run s (n+1)).dir =
      addPoint (move (run u n).pos (run u (n+1)).dir) w
    rw [he,ih.1,moved]

theorem test_reads_injective (hl : test v P l=true) (hr : test v P r=true)
    (hc : ∀ n, n<P → readColor (seed P l) n=readColor (seed P r) n) : l=r := by
  have he (n : Nat) : readColor (seed P l) n=readColor (seed P r) n := by
    have hx := ((test_highway hl).word_blocks (n/P) (n%P)).2
    have hy := ((test_highway hr).word_blocks (n/P) (n%P)).2
    rw [Nat.div_add_mod] at hx hy
    exact hx.trans ((hc _ (Nat.mod_lt n (test_positive hl).2)).trans hy.symm)
  obtain ⟨hx,hd⟩ := seed_pose P l
  obtain ⟨hx',hd'⟩ := seed_pose P r
  let w := ((0:Int),(seed P l).pos.2-(seed P r).pos.2)
  have hp : (seed P l).pos=addPoint (seed P r).pos w := by
    apply Prod.ext <;> simp only [addPoint,w] <;> omega
  have h := synced_of_reads hp (hd.trans hd'.symm) he
  exact (h.rigid hl hr (z:=0) (Int.zero_mul _).symm).1

#print axioms Synced.period_time
#print axioms Synced.rigid_clock
#print axioms test_reads_injective

end LangtonsAnt.FreshPieces.Fold
