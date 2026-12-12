import FreshMultiset

/-! Multinomial drift and period limit for a finite-support orbit
eventually confined to a strip of span W. -/

namespace LangtonsAnt.DiagonalStrip.Fresh
open EastExcursionReplay

def phaseLimit (W r : Nat) : Nat := permutations (slots W r) (quota W)

def quotaLimit (W : Nat) : Nat := max (phaseLimit W 0) (phaseLimit W 1)

def QuotaTail (W : Nat) (s : State) : Prop :=
  ∃ t p : Nat, ∃ m : Int, 0 < p ∧ m ≠ 0 ∧ m.natAbs ≤ quotaLimit W ∧
    HighwayFrom s t p (m,-m) ∧ ∀ j, readColor s (t+j+p) = readColor s (t+j)

theorem slots_nodup (W r : Nat) : (slots W r).Nodup :=
  List.filter_sublist.nodup List.nodup_range

theorem east_strip_quota (s : State) (B : Int) (W : Nat) (hf : FiniteSupport s.board)
    (hs : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W)
    (he : EscapesEast s) : QuotaTail W s := by
  classical
  obtain ⟨L,h0,hw⟩ := fresh_east_cut hf
  let cut : Nat → Int := fun i => L + W + 1 + i
  let r := phase s B
  let sig : (i : Nat) → Ticket s (cut i) B W r := fun i => Classical.choice
    (ticket_exists hs h0 hw (by dsimp only [cut]; omega) he)
  let pool := filled (slots W r) B (quota W) (mass (slots W r) (quota W))
  have hpad (i : Nat) : ∃ z, (sig i).seq ++ z ∈ pool :=
    pad (slots_nodup W r) (sig i).letters (sig i).counts
  let z := fun i => Classical.choose (hpad i)
  obtain ⟨i,j,hij,hj,hcode⟩ := finite_range_collision_bounded pool
    (fun i => (sig i).seq ++ z i) (fun i => Classical.choose_spec (hpad i))
  have hbound : pool.length ≤ quotaLimit W := by
    dsimp only [pool]
    rw [filled_length _ _ _ (slots_nodup W r)]
    change phaseLimit W r ≤ quotaLimit W
    rcases (show r = 0 ∨ r = 1 from phase_cases s B) with hr|hr
    · rw [hr]; exact Nat.le_max_left _ _
    · rw [hr]; exact Nat.le_max_right _ _
  let u := (sig i).time
  let v := (sig j).time
  have hcuts : cut i < cut j := by dsimp only [cut]; omega
  have hb : Boards 0 (align (cut i) s).board (align (cut j) s).board := by
    intro p hp
    change s.board (subPoint p (-(cut i),cut i)) = s.board (subPoint p (-(cut j),cut j))
    rw [hw _ (by dsimp [subPoint,cut]; omega), hw _ (by dsimp [subPoint,cut]; omega)]
  have heq := padded_replay_injective hb (sig i).replay (sig j).replay hcode
  have ri : Replay 0 (align (cut i) s).board ((sig i).seq) (align (cut i) (run s u)) := (sig i).replay
  have rj : Replay 0 (align (cut j) s).board ((sig i).seq) (align (cut j) (run s v)) := by
    rw [heq]
    exact (sig j).replay
  have huv : u < v := by
    by_cases hn : v ≤ u
    · have ha := ri.final_position.1
      change -(cut i) + (run s u).pos.1 = 0 at ha
      have hz := rj.final_position.2 (u-v)
      rw [translate_run, ← run_add s v (u-v), show v+(u-v)=u by omega] at hz
      have hh := (align_east _ _).mp hz
      change cut j ≤ (run s u).pos.1 at hh
      omega
    · omega
  let d := cut j - cut i
  have hdp : 0 < d := by dsimp [d]; omega
  have hdK : d.natAbs ≤ quotaLimit W := by dsimp only [d,cut]; omega
  refine ⟨u,v-u,d,by omega,by omega,hdK,?_,?_⟩
  · intro n hn
    let k := n-u
    have hc := replay_agrees hb ri rj k
    rw [translate_run, translate_run, ← run_add s u k, ← run_add s v k,
      show u+k=n by dsimp [k]; omega,
      show v+k=n+(v-u) by dsimp [k]; omega] at hc
    obtain ⟨hpos,hdir,_⟩ := hc
    simp only [translate, addPoint, Prod.mk.injEq] at hpos hdir
    refine ⟨?_,hdir.symm⟩
    apply Prod.ext <;> dsimp [d] <;> omega
  · intro k
    have hs := ri.final_position.2 k
    have hc := read_of_agrees (replay_agrees hb ri rj k) hs
    have hrd : readColor (align (cut i) (run s u)) k = readColor (align (cut j) (run s v)) k := hc
    rw [translate_readColor, translate_readColor] at hrd
    have heq' : readColor s (u+k) = readColor s (v+k) := by
      simpa only [readColor, run_add s u k, run_add s v k] using hrd
    rw [show u+k+(v-u)=v+k by omega]
    exact heq'.symm

theorem quota_unrotate_south {W : Nat} {s : State}
    (h : QuotaTail W (rotateState .south s)) : QuotaTail W s := by
  obtain ⟨t,p,m,hp,hm,hl,hh,hr⟩ := h
  have h' := hh.rotate .south
  rw [rotate_south_twice] at h'
  refine ⟨t,p,-m,hp,by omega,by simpa only [Int.natAbs_neg] using hl,h',?_⟩
  intro j
  simpa only [rotate_readColor] using hr j

theorem strip_quota (s : State) (B : Int) (W : Nat)
    (hf : FiniteSupport s.board)
    (hs : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W) :
    QuotaTail W s := by
  rcases strip_escapes_one_end s B W hs with h | h
  · exact east_strip_quota s B W hf hs h
  · apply quota_unrotate_south
    apply east_strip_quota (rotateState .south s) (-B-W) W (finiteSupport_rotate hf .south)
    · intro t
      rw [rotate_run]
      obtain ⟨hlo,hhi⟩ := hs t
      change -B-(W:Int) ≤ -(run s t).pos.1 + -(run s t).pos.2 ∧
        -(run s t).pos.1 + -(run s t).pos.2 ≤ -B-(W:Int)+(W:Int)
      unfold weight at hlo hhi
      omega
    · intro x
      obtain ⟨N,hN⟩ := h (-x)
      refine ⟨N,?_⟩
      intro t ht
      rw [rotate_run]
      change x < -(run s t).pos.1
      have := hN t ht
      omega

theorem quotaTail_of_suffix {s : State} {T W : Nat}
    (h : QuotaTail W (run s T)) : QuotaTail W s := by
  obtain ⟨t,p,m,hp,hm,hl,hh,hr⟩ := h
  refine ⟨T+t,p,m,hp,hm,hl,?_,?_⟩
  · intro n hn
    have h := hh (n-T) (by omega)
    rw [← run_add, ← run_add, show T+(n-T+p)=n+p by omega, show T+(n-T)=n by omega] at h
    exact h
  · intro j
    have h := hr j
    unfold readColor at h ⊢
    rw [← run_add, ← run_add, show T+(t+j+p)=T+t+j+p by omega, show T+(t+j)=T+t+j by omega] at h
    exact h

theorem eventual_strip_quota (s : State) (B : Int) (W T : Nat)
    (hf : FiniteSupport s.board)
    (hs : ∀ n, T ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+W) :
    QuotaTail W s := by
  apply quotaTail_of_suffix (T := T)
  apply strip_quota (run s T) B W (finiteSupport_run s hf T)
  intro n
  rw [← run_add]
  exact hs _ (by omega)

theorem quota_ten_zero : phaseLimit 10 0 = 155195040 := by decide +kernel

theorem quota_ten_one :
    phaseLimit 10 1 =
      504064668633926400 :=
  by decide +kernel

theorem quota_ten :
    quotaLimit 10 =
      504064668633926400 := by
  rw [quotaLimit, quota_ten_zero, quota_ten_one]
  decide +kernel

#print axioms east_strip_quota
#print axioms eventual_strip_quota
#print axioms quota_ten
end LangtonsAnt.DiagonalStrip.Fresh
