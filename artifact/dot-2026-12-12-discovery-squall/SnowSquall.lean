import SnowWindward

/-!
# An unbounded signed diagonal and the aligned ladder

Every run, even on an infinite board, is unbounded in at least
one of the four signed diagonal coordinates. For each such
coordinate there are arbitrarily high levels at which an
incoming record step and the following right turn both climb.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake.Squall

def height (a b : Bool) (p : Point) : Int :=
  (if a then p.1 else -p.1) + (if b then p.2 else -p.2)

def Above (s : State) (a b : Bool) : Prop :=
  ∀ K : Int, ∃ t : Nat, K≤height a b (run s t).pos

def Aligned (s : State) (a b : Bool) (K : Int) : Prop :=
  (K+(if a=b then 0 else 1))%2=axisParity s

private def box (N : Nat) : List Point :=
  (List.range (2*N+1)).flatMap fun (i : Nat) =>
    (List.range (2*N+1)).map fun (j : Nat) => ((i:Int)-(N:Int),(j:Int)-(N:Int))

private theorem boxed {N : Nat} {p : Point}
    (hx : -(N:Int)≤p.1 ∧ p.1≤(N:Int)) (hy : -(N:Int)≤p.2 ∧ p.2≤(N:Int)) :
    p∈box N := by
  apply List.mem_flatMap.mpr
  refine ⟨(p.1+N).toNat,List.mem_range.mpr (show (p.1+N).toNat<2*N+1 by omega),List.mem_map.mpr ?_⟩
  exact ⟨(p.2+N).toNat,List.mem_range.mpr (show (p.2+N).toNat<2*N+1 by omega),by apply Prod.ext <;> omega⟩

theorem diagonal (s : State) : ∃ a b, Above s a b := by
  apply Classical.byContradiction
  intro hn
  simp only [Above,not_exists,Classical.not_forall,Int.not_le] at hn
  obtain ⟨A,hA⟩ := hn true true
  obtain ⟨B,hB⟩ := hn true false
  obtain ⟨C,hC⟩ := hn false true
  obtain ⟨D,hD⟩ := hn false false
  obtain ⟨t,ht⟩ := escapes_finite_set s (box (A.natAbs+B.natAbs+C.natAbs+D.natAbs))
  have ha := hA t
  have hb := hB t
  have hc := hC t
  have hd := hD t
  simp only [height,ite_true,Bool.false_eq_true,ite_false] at ha hb hc hd
  exact ht (boxed (by omega) (by omega))

theorem higher (s : State) (a b : Bool) (K : Int) :
    ∃ L : Int, K<L ∧ Aligned s a b L := by
  let u : Int := if a=b then 0 else 1
  refine ⟨2*(K.natAbs:Int)+2+axisParity s-u,?_,?_⟩
  · have hu : u≤1 := by unfold u;split <;> omega
    unfold axisParity
    omega
  change (_-u+u)%2=axisParity s
  unfold axisParity
  omega

theorem above_prefix (s : State) (a b : Bool) (M : Nat) :
    ∃ K : Int, ∀ j, j≤M → height a b (run s j).pos≤K := by
  induction M with
  | zero =>
    refine ⟨height a b (run s 0).pos,?_⟩
    intro j hj
    rw [show j=0 by omega]
    omega
  | succ m ih =>
    obtain ⟨K,h⟩ := ih
    refine ⟨max K (height a b (run s (m+1)).pos),?_⟩
    intro j hj
    by_cases he : j=m+1
    · rw [he];omega
    have := h j (by omega)
    omega

#print axioms diagonal
#print axioms higher
#print axioms above_prefix
end LangtonsAnt.Oblique.Clock.Snow.Wake.Squall

/-!
# Geometry at the first arrival

The second site is strictly higher. The third site is back
on the new level but differs from its only possible previous
occupant. A third right turn then returns to the predecessor.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake.Squall
open Survey Ink Late

variable {s : State} {t : Nat} {a b : Bool} {K : Int}

set_option maxHeartbeats 1800000 in
theorem bend (p : Point) (d : Direction) (hp : height a b p<K)
    (hq : K≤height a b (move p d))
    (hm : (K+(if a=b then 0 else 1))%2=
      (weight (move p d)+(if d.horizontal then 1 else 0))%2) :
    let q := move p d
    let r := move q d.right
    let u := move r d.right.right
    height a b q=K ∧ height a b r=K+1 ∧ height a b u=K ∧
      u≠q ∧ move u d.right.right.right=p := by
  cases p
  cases a <;> cases b <;> cases d <;>
    simp [height,weight,move,Direction.horizontal,Direction.right] at hp hq hm ⊢ <;> omega

theorem right_step (h : readColor s t=false) :
    (run s (t+1)).pos=move (run s t).pos (run s t).dir.right ∧
      (run s (t+1)).dir=(run s t).dir.right := by
  change move (run s t).pos (turn (readColor s t) (run s t).dir)=_ ∧
    turn (readColor s t) (run s t).dir=_
  rw [h]
  exact ⟨rfl,rfl⟩

structure Triple (s : State) (t : Nat) : Prop where
  one : First s t
  two : First s (t+1)
  three : First s (t+2)
  colors : readColor s t=false ∧ readColor s (t+1)=false ∧ readColor s (t+2)=false

def Record (s : State) (a b : Bool) (t : Nat) (K : Int) : Prop :=
  height a b (run s t).pos=K ∧ ∀ j, j<t → height a b (run s j).pos<K

set_option maxHeartbeats 1000000 in
theorem at_level (ha : Aligned s a b K) (hm : K≤height a b (run s (t+1)).pos)
    (hp : ∀ j, j<t+1 → height a b (run s j).pos<K)
    (hs : ∀ i, t+1≤i → Safe s i) :
    Record s a b (t+1) K ∧ Record s a b (t+2) (K+1) ∧
    height a b (run s (t+3)).pos=K ∧ Triple s (t+1) ∧
    (run s (t+4)).pos=(run s t).pos := by
  have hm' : (K+(if a=b then 0 else 1))%2=
      (weight (run s (t+1)).pos+(if (run s (t+1)).dir.horizontal then 1 else 0))%2 :=
    ha.trans (axisParity_run s (t+1)).symm
  have hg := bend (run s t).pos (run s (t+1)).dir (hp t (by omega)) hm hm'
  change height a b (run s (t+1)).pos=K ∧
    height a b (move (run s (t+1)).pos (run s (t+1)).dir.right)=K+1 ∧ _ at hg
  have h₁ : First s (t+1) := by
    intro i hi he
    have := hp i hi
    rw [he,hg.1] at this
    omega
  have c₁ := (hs _ (by omega)).white h₁
  obtain ⟨p₂,d₂⟩ := right_step c₁
  have y₂' : height a b (run s (t+2)).pos=K+1 := by rw [p₂];exact hg.2.1
  have hb : ∀ i, i<t+2 → height a b (run s i).pos<K+1 := by
    intro i hi
    by_cases he : i=t+1
    · rw [he,hg.1];omega
    have := hp i (by omega)
    omega
  have h₂ : First s (t+2) := by
    intro i hi he
    have := hb i hi
    rw [he,y₂'] at this
    omega
  have c₂ := (hs _ (by omega)).white h₂
  obtain ⟨p₃,d₃⟩ := right_step c₂
  have y₃ : height a b (run s (t+3)).pos=K := by
    rw [p₃,p₂,d₂];exact hg.2.2.1
  have h₃ : First s (t+3) := by
    intro i hi he
    by_cases hl : i<t+1
    · have := hp i hl
      rw [he,y₃] at this
      omega
    by_cases he' : i=t+1
    · rw [he',p₃,p₂,d₂] at he
      exact hg.2.2.2.1 he.symm
    rw [show i=t+2 by omega] at he
    have := congrArg (height a b) he
    omega
  have c₃ := (hs _ (by omega)).white h₃
  obtain ⟨p₄,_⟩ := right_step c₃
  refine ⟨⟨hg.1,hp⟩,⟨y₂',hb⟩,y₃,⟨h₁,h₂,h₃,c₁,c₂,c₃⟩,?_⟩
  rw [p₄,p₃,d₃,p₂,d₂]
  exact hg.2.2.2.2

#print axioms bend
#print axioms right_step
#print axioms at_level
end LangtonsAnt.Oblique.Clock.Snow.Wake.Squall
