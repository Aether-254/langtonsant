import ExposedMoment

/-!
# Per-height decoding on a fresh exposed column

At an even arrival height h above B each completed visit uses one of
the two adjacent vertical edges. Negative prefix masses recover their
counts separately. The bound here only applies up to the next record;
it is not a quota on all later returns through the same cut.
-/

namespace LangtonsAnt.ExposedColumn

/-- Horizontal arrivals read before the horizon. At a strictly west
endpoint all these arrivals have completed their return to the west. -/
def arrivals (X H : Int) (s : State) : Nat → Nat
  | 0 => 0
  | n+1 => (if s.pos.1=X ∧ s.dir=.east ∧ weight s.pos=H then 1 else 0) +
      arrivals X H (step s) n

def score (X B : Int) (a : Board) (h : Nat) : Int :=
  -prefixMass X B a h - prefixMass X B a (h+1)

private theorem range_bound (X B : Int) (a : Board) {k n : Nat} (h : k≤n) :
    ((k/2:Nat):Int)-(n/2:Nat) ≤ prefixMass X B a n - prefixMass X B a k ∧
    prefixMass X B a n - prefixMass X B a k ≤
      (((n+1)/2:Nat):Int)-((k+1)/2:Nat) := by
  induction h with
  | refl => omega
  | @step n _ ih =>
    have hh : prefixMass X B a (n+1)=prefixMass X B a n +
        entry X B a (fun _ => 1) n := rfl
    rw [hh]
    simp only [entry,signed]
    split <;> (repeat' first | omega | split)

theorem score_bound {X B : Int} {a : Board} {m h : Nat}
    (hz : mass X B m a = 0) (hh : h≤2*m) :
    score X B a h ≤ min h (2*m-h+1:Nat) := by
  have p := range_bound X B a (Nat.zero_le h)
  have q := range_bound X B a (Nat.zero_le (h+1))
  have r := range_bound X B a (by omega : h≤2*m+1)
  have t := range_bound X B a (by omega : h+1≤2*m+1)
  have z : prefixMass X B a 0 = 0 := rfl
  change prefixMass X B a (2*m+1)=0 at hz
  unfold score
  omega

private def spike (j i : Nat) : Int := if i=j then 1 else 0

private theorem spike_value (X B : Int) (a : Board) (j n : Nat) (hp : j%2=0) :
    sum (entry X B a (spike j)) n =
      if j<n ∧ a (site X B j)=true then 1 else 0 := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum,ih]
    by_cases hn : n=j
    · subst n
      simp [entry,signed,spike,hp]
    · have he : j<n ↔ j<n+1 := by omega
      simp [entry,signed,spike,hn,he]

private def left (k i : Nat) : Int := if i<k then 1 else 0

private theorem prefix_iff (X B : Int) (a : Board) (k n : Nat) :
    sum (entry X B a (left k)) n = prefixMass X B a (min n k) := by
  induction n with
  | zero => simp [sum,prefixMass]
  | succ n ih =>
    rw [sum,ih]
    by_cases h : n<k
    · rw [Nat.min_eq_left (by omega : n ≤ k),Nat.min_eq_left (by omega : n+1 ≤ k)]
      simp only [prefixMass,sum,entry,signed,left,h,↓reduceIte]
    · rw [Nat.min_eq_right (by omega : k ≤ n),Nat.min_eq_right (by omega : k ≤ n+1)]
      simp [entry,signed,left,h]

private theorem prefix_value (X B : Int) (a : Board) {k m : Nat} (hk : k ≤ 2*m+1) :
    value X B m a (left k) = prefixMass X B a k := by
  rw [value,prefix_iff,Nat.min_eq_right hk]

private theorem before {s : State} {X B : Int} {h : Nat} (hw : s.pos.1<X) :
    score X B (step s).board h = score X B s.board h := by
  have hf : entry X B (step s).board (fun _ => 1) = entry X B s.board (fun _ => 1) := by
    funext i
    have hne : site X B i ≠ s.pos := by
      intro he
      have hp := congrArg Prod.fst he
      change X=s.pos.1 at hp
      omega
    simp only [entry,show (step s).board=flip s.board s.pos from rfl,flip_other _ hne]
  simp only [score,prefixMass,hf]

private theorem return_score {X B : Int} {s : State} {m h : Nat}
    (ha : (B+1)%2=axisParity s) (hw : s.pos.1<X)
    (hex : Exposed s X B m 3) (hh : h ≤ 2*m) (hp : h%2=0)
    (hx : (step s).pos.1=X) (hd : (step s).dir=.east)
    (hx' : (step (step s)).pos.1=X) (hend : (run s 3).pos.1<X) :
    score X B (run s 3).board h - score X B s.board h =
      if weight (step s).pos=B+h then 1 else 0 := by
  obtain ⟨L,hl,_,hg⟩ := exchanges ha hw hex hend
  have hr : returns X s 3=1 := by
    change (step (step (step s))).pos.1 < X at hend
    simp [returns,show s.pos.1≠X by omega,hx,hx',hend]
  rw [hr] at hl
  obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp hl
  have he (k : Nat) (hk : k ≤ 2*m+1) :
      prefixMass X B (run s 3).board k - prefixMass X B s.board k =
        left k (i+1)-left k i := by
    simpa only [prefix_value _ _ _ hk,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Int.add_zero] using hg (left k)
  let j := (weight (step s).pos-B).toNat
  have hb : B ≤ weight (step s).pos ∧ weight (step s).pos ≤ B+2*m :=
    (hex 1 (by omega)).2 hx
  have hj : j≤2*m := by dsimp [j];omega
  have hjp : j%2=0 := by
    have ha' := ha.trans (axisParity_step s).symm
    simp only [axisParity,hd,Direction.horizontal,↓reduceIte] at ha'
    dsimp [j]
    omega
  have hpos : site X B j=(step s).pos := by
    apply Prod.ext hx.symm
    simp only [site,j,weight] at *
    omega
  have ht : (run s 3).board (site X B j) = !s.board (site X B j) := by
    have hn : (step s).pos ≠ (step (step s)).pos := by
      change _ ≠ move _ (turn _ (step s).dir)
      rw [hd]
      cases h : (step s).board (step s).pos <;>
        simp [turn,Direction.left,Direction.right,move,Prod.ext_iff] <;> omega
    have hn' : (step s).pos ≠ s.pos := by intro he;rw [he] at hx;omega
    change flip (flip (flip s.board s.pos) (step s).pos) (step (step s)).pos _ = _
    rw [hpos,flip_other _ hn,flip_same,flip_other _ hn']
  have hi : i=j ∨ i+1=j := by
    have hsp := hg (spike j)
    have hj' : j<2*m+1 := by omega
    simp only [value,spike_value _ _ _ _ _ hjp,hj',true_and,ht,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Int.add_zero,spike] at hsp
    cases hb : s.board (site X B j) <;> simp only [hb,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,↓reduceIte] at hsp <;>
      (repeat' first | omega | split at hsp)
  have he₀ := he h (by omega)
  have he₁ := he (h+1) (by omega)
  unfold score
  unfold left at he₀ he₁
  dsimp [j] at hi hjp
  (repeat' first | omega | split at he₀ | split at he₁ | split)

private theorem suffix {X B : Int} {m n k : Nat} {s : State}
    (h : Exposed s X B m (n+k)) : Exposed (run s n) X B m k := by
  intro i hi
  rw [←run_add]
  exact h _ (by omega)

/-- Per-height transport for arbitrary endpoint boards. -/
theorem arrivals_exact {X B : Int} {s : State} {m h n : Nat}
    (ha : (B+1)%2=axisParity s) (hw : s.pos.1<X)
    (hex : Exposed s X B m n) (hend : (run s n).pos.1<X)
    (hh : h ≤ 2*m) (hp : h%2=0) :
    score X B (run s n).board h - score X B s.board h =
      arrivals X (B+h) s n := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    cases n with
    | zero => simp [arrivals]
    | succ n =>
      have h₁ : (step s).pos.1 ≤ X := (hex 1 (by omega)).1
      have hs : s.pos.1 ≠ X := by omega
      by_cases hw' : (step s).pos.1<X
      · rw [show n+1=1+n by omega,run_add] at hend ⊢
        rw [show 1+n=n+1 by omega,arrivals,ite_eq_right (by omega),Nat.zero_add]
        rw [show n+1=1+n by omega] at hex
        have hi := ih n (by omega) (ha.trans (axisParity_step _).symm)
          hw' (suffix hex) hend
        rw [before hw] at hi
        exact hi
      have h₁x : (step s).pos.1=X := by omega
      have hd : (step s).dir=.east := by
        have hpos : (step s).pos = move s.pos (step s).dir := rfl
        rw [hpos] at h₁x
        cases h : (step s).dir <;> rw [h] at h₁x <;> simp only [move] at h₁x <;> first | rfl | omega
      have h₂ : (step (step s)).pos.1=X ∧ (step (step s)).dir≠.east ∧
          (step (step s)).dir.horizontal=false := by
        change (move _ (turn _ (step s).dir)).1=X ∧
          turn _ (step s).dir≠.east ∧ (turn _ (step s).dir).horizontal=false
        rw [hd]
        cases h : (step s).board (step s).pos <;>
          simp [turn,Direction.left,Direction.right,move,h₁x,Direction.horizontal]
      have hlen : 2 ≤ n := by
        cases n with
        | zero => change (step s).pos.1 < X at hend;omega
        | succ n =>
          cases n with
          | zero => change (step (step s)).pos.1 < X at hend;omega
          | succ n => omega
      have h₃x : (run s 3).pos.1<X := by
        have he := (hex 3 (by omega)).1
        have ht : (run s 3).dir.horizontal=true := by
          change (turn _ (step (step s)).dir).horizontal=true
          have hv := h₂.2.2
          cases d : (step (step s)).dir <;> rw [d] at hv <;>
            cases c : (step (step s)).board (step (step s)).pos <;>
            simp [c,turn,Direction.left,Direction.right,Direction.horizontal] at hv ⊢
        have hm : (run s 3).pos=move (step (step s)).pos (run s 3).dir := rfl
        rw [hm] at he ⊢
        cases d : (run s 3).dir <;> rw [d] at he ht <;> simp only [Direction.horizontal,move] at he ht ⊢ <;> first | contradiction | omega
      have he := return_score ha hw (fun i hi => hex i (by omega)) hh hp h₁x hd h₂.1 h₃x
      obtain ⟨k,rfl⟩ : ∃ k,n=k+2 := ⟨n-2,by omega⟩
      have hsum : k+2+1=3+k := by omega
      rw [hsum,run_add] at hend ⊢
      rw [hsum] at hex
      have hi := ih k (by omega) (ha.trans (axisParity_run s 3).symm) h₃x (suffix hex) hend
      rw [←hsum,arrivals,arrivals,arrivals]
      simp only [hs,h₁x,h₂.2.1,hd,false_and,true_and,and_false,↓reduceIte,Nat.zero_add]
      change score X B (run (run s 3) k).board h - score X B s.board h =
        ↑((if weight (step s).pos=B+h then 1 else 0:Nat) + arrivals X (B+h) (run s 3) k)
      split at he <;> split <;> omega

/-- Fresh arrival quotas in a closed exposed episode. -/
theorem arrival_quota {X B : Int} {s : State} {m h n : Nat}
    (ha : (B+1)%2=axisParity s) (hw : s.pos.1<X)
    (hex : Exposed s X B m n) (hend : (run s n).pos.1<X)
    (hf : Fresh X B m s.board) (hh : h ≤ 2*m) (hp : h%2=0) :
    arrivals X (B+h) s n ≤ min h (2*m-h+1) := by
  have z (k : Nat) (hk : k ≤ 2*m+1) : prefixMass X B s.board k = 0 := by
    unfold prefixMass
    induction k with
    | zero => rfl
    | succ k ih => rw [sum,ih (by omega),entry,hf _ (by omega)];rfl
  have h := arrivals_exact ha hw hex hend hh hp
  have hs := score_bound (ballot ha hw hex hend hf).1 hh
  rw [show score X B s.board _ = 0 by
    unfold score
    rw [z _ (by omega),z _ (by omega)]
    rfl] at h
  omega

/-- Entrances into X from the west, indexed by the time just before
the crossing. -/
def entries (X : Int) (s : State) (n : Nat) : List Nat :=
  (List.range n).filter fun i =>
    decide ((run s i).pos.1<X ∧ (run s (i+1)).pos.1=X)

theorem entries_length {X B : Int} {s : State} {m n : Nat}
    (hw : s.pos.1<X) (hex : Exposed s X B m n) :
    (entries X s n).length = returns X s n +
      if (run s n).pos.1=X then 1 else 0 := by
  induction n with
  | zero => simp [entries,returns,show s.pos.1≠X by omega]
  | succ n ih =>
    have he : (entries X s (n+1)).length = (entries X s n).length +
        if (run s n).pos.1<X ∧ (run s (n+1)).pos.1=X then 1 else 0 := by
      by_cases h : (run s n).pos.1<X ∧ (run s (n+1)).pos.1=X <;>
        simp [entries,List.range_succ,h,-run_succ]
    rw [he,ih (fun i hi => hex i (by omega)),returns_succ]
    have := (hex n (by omega)).1
    have := (hex (n+1) (by omega)).1
    repeat' first | omega | split

/-- At most one crossing has yet to return. -/
theorem entry_capacity {X B : Int} {s : State} {m n : Nat}
    (ha : (B+1)%2=axisParity s) (hw : s.pos.1<X)
    (hex : Exposed s X B m n) (hf : Fresh X B m s.board) :
    2*(entries X s n).length ≤ m*(m+1)+2 := by
  have := fresh_capacity ha hw hex hf
  rw [entries_length hw hex]
  split <;> omega

/-- This applies at the very tick the next fresh column is reached.
No assumption is imposed on that new column, or on the western visits. -/
theorem first_record_capacity {X B : Int} {s : State} {m N : Nat}
    (ha : (B+1)%2=axisParity s) (hw : s.pos.1<X) (hf : Fresh X B m s.board)
    (hr : (run s N).pos.1=X+1)
    (hfirst : ∀ t, t<N → (run s t).pos.1<X+1)
    (hband : ∀ t, t<N → (run s t).pos.1=X →
      B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+2*m) :
    (entries X s N).length = returns X s N + 1 ∧
    2*(entries X s N).length ≤ m*(m+1)+2 := by
  cases N with
  | zero => rw [run_zero] at hr;omega
  | succ n =>
    have hex : Exposed s X B m n := fun t ht =>
      ⟨by have := hfirst t (by omega);omega,hband t (by omega)⟩
    have hx : (run s n).pos.1=X := by
      have hpos : (run s (n+1)).pos=move (run s n).pos (run s (n+1)).dir := rfl
      rw [hpos] at hr
      have := (hex n (by omega)).1
      cases hd : (run s (n+1)).dir <;> rw [hd] at hr <;> simp only [move] at hr <;> omega
    have he : entries X s (n+1) = entries X s n := by
      simp [entries,List.range_succ,hx,hr,-run_succ]
    rw [he,returns_succ,ite_eq_right (by omega),Nat.add_zero]
    exact ⟨by rw [entries_length hw hex,ite_eq_left hx],entry_capacity ha hw hex hf⟩

#print axioms score_bound
#print axioms arrivals_exact
#print axioms arrival_quota
#print axioms entries_length
#print axioms entry_capacity
#print axioms first_record_capacity

end LangtonsAnt.ExposedColumn

