import DiagonalPortCuts
import WesternGate

/-!
# A suffix remembers crossing counts

At a cut between X−1 and X, every adjacent pair of row sums records
the total crossings of the two associated edges modulo four. The signed
ray potentials differ by +1 at east entries and −1 at west exits, since
the ant then has a horizontal direction and fixed checkerboard parity.
Weighting only the suffix reverses the sign at exits, so both crossings
are counted positively. This gives an exact count at the low port where
the independent directional budget is less than four.
-/
namespace LangtonsAnt.DiagonalStrip.Ports
open BoardTrace RimMask

def edgeHit (s : State) (X Y : Int) : Nat :=
  if ((s.pos.1<X ∧ X≤(step s).pos.1) ∨ (X≤s.pos.1 ∧ (step s).pos.1<X)) ∧
    (step s).pos.2=Y then 1 else 0

def edgeCount (s : State) (X Y : Int) : Nat → Nat
  | 0 => 0
  | n+1 => edgeCount s X Y n + edgeHit (run s n) X Y

private def rightView (X : Int) (q : Board) : Board :=
  fun p => if X ≤ p.1 then q p else false

private def orient (B z : Int) : Int := if B%2=0 then z else -z

private def potential (Y B : Int) (s : State) := orient B (ray true Y s)

private def mark (X Y B : Int) (W : Nat) (s : State) :=
  orient B (stripe true Y (fun _ => false) (rightView X s.board)
    ((List.range (W+1)).map (line true Y B)))

private def ledger (X Y B : Int) (W : Nat) (s : State) :=
  mark X Y B W s + if X≤s.pos.1 then potential Y B s else 0

private theorem mark_west {X Y B : Int} {W : Nat} {s : State} (hx : s.pos.1<X) :
    mark X Y B W (step s) = mark X Y B W s := by
  have he : rightView X (step s).board = rightView X s.board := by
    funext p
    unfold rightView
    split
    · exact flip_other _ (by intro hp;subst p;omega)
    · rfl
  rw [mark,mark,he]

private theorem mark_east {X Y B : Int} {W : Nat} {s : State} (hx : X ≤ s.pos.1)
    (hs : B≤weight s.pos ∧ weight s.pos≤B+W) :
    (mark X Y B W (step s) + potential Y B (step s) -
     (mark X Y B W s + potential Y B s)) % 4 = 0 := by
  have he : rightView X (step s).board = flip (rightView X s.board) s.pos := by
    funext p
    change rightView X (flip s.board s.pos) p = _
    by_cases hp : p=s.pos
    · subst p;simp [rightView,hx]
    unfold rightView
    rw [flip_other _ hp,flip_other _ hp]
  have hr := ray_step true Y s
  rw [mark,mark,he]
  by_cases hy : coord true s.pos=Y
  · rw [stripe_flip _ _ _ _ _ (line_nodup _ _ _ _) (line_mem hy hs)]
    have hc : rightView X s.board s.pos = s.board s.pos := by simp [rightView,hx]
    rw [hc]
    unfold potential orient
    split <;> omega
  · have hn : s.pos ∉ (List.range (W+1)).map (line true Y B) := by
      intro h
      obtain ⟨i,_,hi⟩ := List.mem_map.mp h
      apply hy
      rw [←hi];rfl
    rw [stripe_unaffected _ _ _ _ hn]
    simp only [delta,hy,↓reduceIte,Int.mul_zero] at hr
    unfold potential orient
    split <;> omega

private theorem horizontal_sign {B : Int} {s : State} (ha : (B+1)%2=axisParity s)
    (hd : s.dir.horizontal=true) : checkerSign s.pos = if B%2=0 then 1 else -1 := by
  simp only [axisParity,hd,↓reduceIte,weight] at ha
  unfold checkerSign
  split <;> split <;> omega

private theorem price_east {Y B : Int} {s : State} (ha : (B+1)%2=axisParity s)
    (hd : s.dir=.east) :
    (potential Y B s - potential (Y+1) B s -
      ((if s.pos.2=Y then 1 else 0) + (if s.pos.2=Y+1 then 1 else 0)))%4=0 := by
  have hs := horizontal_sign ha (by rw [hd];rfl)
  simp only [potential,orient,ray,headPotY,headPot,hd,rotateDir,Direction.right,
    checkerSign_rotatePoint_east,hs,↓reduceIte]
  simp only [rotatePoint,stair,delta]
  split <;> (repeat' first | omega | split)

private theorem price_west {Y B : Int} {s : State} (ha : (B+1)%2=axisParity s)
    (hd : s.dir=.west) :
    (potential Y B s - potential (Y+1) B s +
      ((if s.pos.2=Y then 1 else 0) + (if s.pos.2=Y+1 then 1 else 0)))%4=0 := by
  have hs := horizontal_sign ha (by rw [hd];rfl)
  simp only [potential,orient,ray,headPotY,headPot,hd,rotateDir,Direction.right,
    checkerSign_rotatePoint_east,hs,↓reduceIte]
  simp only [rotatePoint,stair]
  split <;> (repeat' first | omega | split)

private theorem observe_step {X Y B : Int} {W : Nat} {s : State}
    (ha : (B+1)%2=axisParity s) (hh : X ≤ s.pos.1 → B≤weight s.pos ∧ weight s.pos≤B+W) :
    (ledger X Y B W (step s) - ledger X (Y+1) B W (step s)
      - (ledger X Y B W s - ledger X (Y+1) B W s)
      - (edgeHit s X Y + (edgeHit s X (Y+1) : Int))) % 4 = 0 := by
  have ha' := ha.trans (axisParity_step s).symm
  have hm : (step s).pos = move s.pos (step s).dir := rfl
  by_cases h₀ : X ≤ s.pos.1
  · have hm₀ := mark_east (Y:=Y) h₀ (hh h₀)
    have hm₁ := mark_east (Y:=Y+1) h₀ (hh h₀)
    by_cases h₁ : X ≤ (step s).pos.1
    · simp only [ledger,h₀,h₁,↓reduceIte,edgeHit,Int.not_lt.mpr h₀,Int.not_lt.mpr h₁,
        false_and,and_false,or_self]
      omega
    have hx := Int.lt_of_not_ge h₁
    have hd : (step s).dir=.west := by
      rw [hm] at hx
      cases hdir : (step s).dir <;> simp [hdir,move] at hx ⊢ <;> omega
    have hp := price_west (Y:=Y) ha' hd
    simp only [ledger,h₀,h₁,↓reduceIte,edgeHit,Int.not_lt.mpr h₀,hx,
      false_and,true_and,false_or]
    (repeat' first | omega | split at hp | split)
  have hx := Int.lt_of_not_ge h₀
  by_cases h₁ : X ≤ (step s).pos.1
  · have hd : (step s).dir=.east := by
      rw [hm] at h₁
      cases hdir : (step s).dir <;> simp [hdir,move] at h₁ ⊢ <;> omega
    have hp := price_east (Y:=Y) ha' hd
    simp only [ledger,h₀,h₁,mark_west hx,↓reduceIte,edgeHit,hx,true_and,false_and,
      or_false]
    (repeat' first | omega | split at hp | split)
  simp only [ledger,h₀,h₁,mark_west hx,↓reduceIte,edgeHit,false_and,and_false,
    or_self]
  omega

private theorem observe_run {s : State} {X Y B : Int} {W n : Nat}
    (ha : (B+1)%2=axisParity s)
    (hh : ∀ j, j<n → X ≤ (run s j).pos.1 →
      B≤weight (run s j).pos ∧ weight (run s j).pos≤B+W) :
    (ledger X Y B W (run s n) - ledger X (Y+1) B W (run s n)
      - (ledger X Y B W s - ledger X (Y+1) B W s)
      - (edgeCount s X Y n + (edgeCount s X (Y+1) n : Int))) % 4 = 0 := by
  induction n with
  | zero => simp [edgeCount]
  | succ n ih =>
    have hp := ih (fun j hj => hh _ (by omega))
    have hm := observe_step (Y:=Y) (ha.trans (axisParity_run s n).symm) (hh n (by omega))
    rw [run_succ,edgeCount,edgeCount]
    omega

private theorem mark_mask {s : State} {X B : Int} {W b : Nat}
    (hm : Subband.Mask (W+1) X B s.board b) (j : Nat) :
    mark X (B-X+j) B W s = Twelve.Western.wideSum W b j := by
  let Y := B-X+(j:Int)
  have he : (fun i => rightView X s.board (line true Y B i)) =
      (fun i : Nat => if j ≤ i then s.board (line true Y B i) else false) := by
    funext i
    have hx : X ≤ (line true Y B i).1 ↔ j ≤ i := by simp [line,Y];omega
    simp only [rightView,hx]
  have hh : alt (W+1) (fun i => rightView X s.board (line true Y B i)) =
      Twelve.Western.wideSum W b j := by
    rw [he]
    unfold alt Twelve.Western.wideSum
    unfold alt
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    have hu := List.mem_range.mp hi
    by_cases h : j ≤ i
    · have hx : (line true Y B i).1-X = (i-j:Nat) := by simp [line,Y];omega
      have hw : weight (line true Y B i) = B+i := by simp [line,weight]
      simp only [h,↓reduceIte]
      rw [hm _ (by omega) (by omega) (by omega),hx,hw]
      simp [show B+(i:Int)-B=i by omega]
    · simp only [h,↓reduceIte]
  change mark X Y B W s = _
  rw [mark,stripe_line (by intros;rfl),hh]
  unfold orient
  split <;> omega

/-- Recover every adjacent pair of crossing counts modulo four. The
initial right-hand board is allowed to be nonempty. Only writes on the
east side must stay in the mask's height range. -/
theorem edge_pair_residue {s : State} {X B : Int} {W n a b : Nat}
    (ha : (B+1)%2=axisParity s) (h₀ : s.pos.1<X) (h₁ : (run s n).pos.1<X)
    (hh : ∀ j, j<n → X ≤ (run s j).pos.1 →
      B≤weight (run s j).pos ∧ weight (run s j).pos≤B+W)
    (hm : Subband.Mask (W+1) X B s.board a)
    (hm' : Subband.Mask (W+1) X B (run s n).board b) (j : Nat) :
    (Twelve.Western.wideSum W b j - Twelve.Western.wideSum W b (j+1) -
      (Twelve.Western.wideSum W a j - Twelve.Western.wideSum W a (j+1)) -
      (edgeCount s X (B-X+j) n + (edgeCount s X (B-X+(j+1:Nat)) n : Int))) % 4 = 0 := by
  have h := observe_run (Y:=B-X+j) ha hh
  simp only [ledger,Int.not_le.mpr h₀,Int.not_le.mpr h₁,↓reduceIte,Int.add_zero] at h
  rw [show B-X+(j:Int)+1 = B-X+(j+1:Nat) by omega] at h
  rw [mark_mask hm',mark_mask hm',mark_mask hm,mark_mask hm] at h
  exact h

#print axioms edge_pair_residue

private theorem edge_even_event {s : State} {X B h : Int}
    (ha : (B+1)%2=axisParity s) (he : h%2=0) :
    edgeHit s X (B-X+h) =
      if EastEntry s (X-1) 0 ∧ weight (step s).pos=B+h then 1 else 0 := by
  have hm : (step s).pos = move s.pos (step s).dir := rfl
  have ha' := ha.trans (axisParity_step s).symm
  unfold axisParity at ha'
  have hc : (((s.pos.1<X ∧ X≤(step s).pos.1) ∨ (X≤s.pos.1 ∧ (step s).pos.1<X)) ∧
      (step s).pos.2=B-X+h) ↔ EastEntry s (X-1) 0 ∧ weight (step s).pos=B+h := by
    unfold EastEntry
    simp only [run_succ,run_zero,weight,hm] at ha' ⊢
    cases hd : (step s).dir <;>
      simp [hd,Direction.horizontal,move] at ha' ⊢ <;> omega
  simp only [edgeHit,hc]

theorem edgeCount_even {s : State} {X B h : Int} (ha : (B+1)%2=axisParity s) (he : h%2=0)
    (n : Nat) : edgeCount s X (B-X+h) n = (timesAt s X (B+h) n).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hc := edge_even_event (X:=X) (ha.trans (axisParity_run s n).symm) he
    have hstep : (timesAt s X (B+h) (n+1)).length = (timesAt s X (B+h) n).length +
        if EastEntry s (X-1) n ∧ weight (run s (n+1)).pos = B+h then 1 else 0 := by
      by_cases hp : EastEntry s (X-1) n ∧ weight (run s (n+1)).pos = B+h <;>
        simp [timesAt,List.range_succ,hp,-run_succ]
    rw [edgeCount,ih,hstep,hc]
    rfl

private theorem edge_zero {s : State} {X B : Int} {n : Nat}
    (h : ∀ j, j≤n → B≤weight (run s j).pos) :
    edgeCount s X (B-X) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h₀ := h n (by omega)
    have h₁ := h (n+1) (by omega)
    have hm : (run s (n+1)).pos = move (run s n).pos (run s (n+1)).dir := rfl
    rw [edgeCount,ih (fun j hj => h _ (by omega)),Nat.zero_add]
    unfold edgeHit
    apply ite_eq_right
    rw [←run_succ]
    simp only [weight,hm] at h₀ h₁ ⊢
    cases hd : (run s (n+1)).dir <;> simp only [hd,move] at h₁ ⊢ <;> omega

def edgeResidue (W a b : Nat) : Nat → Int
  | 0 => 0
  | j+1 => (Twelve.Western.wideSum W b j - Twelve.Western.wideSum W b (j+1) -
      (Twelve.Western.wideSum W a j - Twelve.Western.wideSum W a (j+1)) -
      edgeResidue W a b j) % 4

theorem edgeResidue_exact {s : State} {X B : Int} {W n a b : Nat}
    (ha : (B+1)%2=axisParity s) (h₀ : s.pos.1<X) (h₁ : (run s n).pos.1<X)
    (hh : ∀ j, j≤n → B≤weight (run s j).pos ∧ weight (run s j).pos≤B+W)
    (hm : Subband.Mask (W+1) X B s.board a)
    (hm' : Subband.Mask (W+1) X B (run s n).board b) (j : Nat) :
    edgeResidue W a b j = (edgeCount s X (B-X+j) n : Int) % 4 := by
  induction j with
  | zero =>
    have hz := edge_zero (X:=X) (fun i hi => (hh i hi).1)
    simp [edgeResidue,hz]
  | succ j ih =>
    have h := edge_pair_residue ha h₀ h₁ (fun i hi _ => hh i (by omega)) hm hm' j
    rw [edgeResidue]
    omega

/-- All even landing levels (east entries) are recoverable modulo four. -/
theorem even_entry_residue {s : State} {X B : Int} {W n a b j : Nat}
    (ha : (B+1)%2=axisParity s) (h₀ : s.pos.1<X) (h₁ : (run s n).pos.1<X)
    (hh : ∀ i, i≤n → B≤weight (run s i).pos ∧ weight (run s i).pos≤B+W)
    (hm : Subband.Mask (W+1) X B s.board a)
    (hm' : Subband.Mask (W+1) X B (run s n).board b) (he : j%2=0) :
    edgeResidue W a b j = ((timesAt s X (B+j) n).length : Int) % 4 := by
  rw [edgeResidue_exact ha h₀ h₁ hh hm hm',edgeCount_even ha (by omega)]

/-- At a sufficiently fresh cut the height-two entry count is at most
three. In this case the residue is the exact integer, not just a parity. -/
theorem two_entry_exact {s : State} {X B : Int} {W n b : Nat}
    (hW : 2 ≤ W) (ha : (B+1)%2=axisParity s)
    (hf : FreshCut s X W) (h₀ : s.pos.1<X) (h₁ : (run s n).pos.1<X)
    (hh : ∀ i, B≤weight (run s i).pos ∧ weight (run s i).pos≤B+W)
    (hm : Subband.Mask (W+1) X B (run s n).board b) :
    edgeResidue W 0 b 2 = (timesAt s X (B+2) n).length := by
  have hz : Subband.Mask (W+1) X B s.board 0 := by
    intro p hp _ _
    rw [(hf p (by omega)).2]
    simp
  have h := even_entry_residue (j:=2) ha h₀ h₁ (fun i _ => hh i) hz hm (by decide)
  have hu := entry_quota (by decide : 1≤2) hW (by omega) hh hf n
  have hc : (timesAt s X (B+2) n).length ≤ 3 :=
    Nat.le_trans hu (Nat.min_le_right _ _)
  change edgeResidue W 0 b 2 = ((timesAt s X (B+2) n).length : Int)%4 at h
  omega

#print axioms edgeResidue_exact
#print axioms even_entry_residue
#print axioms two_entry_exact

end LangtonsAnt.DiagonalStrip.Ports
