import FourteenWindow

/-!
# A local obstruction in an aligned band of span sixteen

Keeping its budget hypothesis explicit, run the span-fourteen detector
at two adjacent origins whose lambda cuts agree. A nonstandard passage
must use both odd near-rim heights. Their first white reads, with the
orientation forced by axis parity, produce actual visits on both rims.
-/
namespace LangtonsAnt.Fourteen.Window
set_option maxHeartbeats 0

variable {s : State} {B X : Int} {q N : Nat}

def Rail (X B : Int) (j : Nat) : Int := 2*X-B-7+2*(j:Int)
def Beam (X B : Int) (j : Nat) : Int := 2*X-B-8+2*(j:Int)

def Within (s : State) (N : Nat) (u v : Int) : Prop :=
  ∃ i≤N, lambda (run s i).pos=u ∧ weight (run s i).pos=v

/-- Even the guard assumption is required only at the indicated q+4
odd levels, not at every time in the passage. -/
theorem both_rails (data : Control q) (ns : ¬EventuallyStandard s)
    (hw : lambda s.pos < 2*X-B-6)
    (fresh : ∀ p, 2*X-B-6 ≤ lambda p → B≤weight p → weight p≤B+16 → s.board p=false)
    (ha : (B+1)%2=axisParity s)
    (hg : ∀ i≤N, ∀ j : Nat, j<q+4 → lambda (run s i).pos=Rail X B j →
      B≤weight (run s i).pos ∧ weight (run s i).pos≤B+16)
    (far : 2*(X+(q:Int))-B ≤ lambda (run s N).pos) :
    (∃ j<q+4, Within s N (Rail X B j) (B+1)) ∧
    (∃ j<q+4, Within s N (Rail X B j) (B+15)) := by
  constructor
  · by_cases h : ∃ j<q+4, Within s N (Rail X B j) (B+1)
    · exact h
    apply False.elim
    apply ns
    refine capture_slices data (X:=X+1) (B:=B+2) (N:=N) (by omega) ?_
      (by omega) ?_ (by omega)
    · exact fun p hl hb ht => fresh p (by omega) (by omega) (by omega)
    intro i hi j hj hl
    have he : lambda (run s i).pos=Rail X B j := by unfold Rail;omega
    have hr := hg i hi j hj he
    have hn : weight (run s i).pos≠B+1 := fun eq => h ⟨j,hj,i,hi,he,eq⟩
    unfold lambda at hl
    unfold weight at *
    omega
  · by_cases h : ∃ j<q+4, Within s N (Rail X B j) (B+15)
    · exact h
    apply False.elim
    apply ns
    refine capture_slices data hw ?_ ha ?_ far
    · exact fun p hl hb ht => fresh p hl hb (by omega)
    intro i hi j hj hl
    have hr := hg i hi j hj hl
    have hn : weight (run s i).pos≠B+15 := fun eq => h ⟨j,hj,i,hi,hl,eq⟩
    unfold lambda at hl
    unfold weight at *
    omega

private theorem unread {p : Point} {t : Nat} (h : ∀ k<t, (run s k).pos≠p) :
    (run s t).board p=s.board p := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change flip (run s t).board (run s t).pos p=_
    rw [flip_other _ (Ne.symm (h t (by omega)))]
    exact ih (fun k hk => h k (by omega))

private theorem white_read {p : Point} {t : Nat} (fw : s.board p=false)
    (hit : (run s t).pos=p) :
    ∃ k≤t, (run s k).pos=p ∧ readColor s k=false := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : ∃ u<t, (run s u).pos=p
    · obtain ⟨u,hu,hp⟩ := h
      obtain ⟨i,hi,he,hv⟩ := ih u hu hp
      exact ⟨i,by omega,he,hv⟩
    have he : ∀ k<t, (run s k).pos≠p := fun k hk e => h ⟨k,hk,e⟩
    refine ⟨t,by omega,hit,?_⟩
    change (run s t).board (run s t).pos=false
    rw [hit,unread he,fw]

private theorem height_move (p : Point) (d : Direction) :
    weight (move p d)=weight p+dHeight d := by
  cases d <;> simp [weight,move,dHeight] <;> omega

/-- At a fresh odd-level site the first white vertical read places the
preceding and following steps at the *same* lambda level, on opposite
sides in height. Both adjacent heights therefore occur nearby. -/
theorem adjacent_pair {c u : Int} (arr : Within s N c u)
    (hw : lambda s.pos<c) (far : c<lambda (run s N).pos)
    (fw : ∀ p, lambda p=c → weight p=u → s.board p=false)
    (axis : u%2 = axisParity s) :
    ∃ c', (c'=c-1 ∨ c'=c+1) ∧ Within s N c' (u-1) ∧ Within s N c' (u+1) := by
  obtain ⟨i,hi,hc,hu⟩ := arr
  obtain ⟨t,ht,hp,hv⟩ := white_read (fw _ hc hu) (rfl : (run s i).pos=(run s i).pos)
  have ht' : t<N := by
    by_cases e : t=N
    · rw [←e,hp] at far;omega
    omega
  rw [←hp] at hc hu
  cases t with
  | zero => rw [run_zero] at hc;omega
  | succ k =>
    have ha := axis.trans (axisParity_run s (k+1)).symm
    have hl := change_step (run s k)
    rw [← run_succ] at hl
    have hr := change_step (run s (k+1))
    have hf : (step (run s (k+1))).dir =
        turn false (run s (k+1)).dir := by
      change turn (readColor s (k+1)) _=_
      rw [hv]
    rw [hf,←run_succ] at hr
    have hb : weight (run s (k+1)).pos=weight (run s k).pos+dHeight (run s (k+1)).dir :=
      height_move _ _
    have hn : weight (run s (k+1+1)).pos =
        weight (run s (k+1)).pos+dHeight (step (run s (k+1))).dir :=
      height_move _ _
    rw [hf] at hn
    unfold axisParity at ha
    cases e : (run s (k+1)).dir <;>
      simp only [e,Direction.horizontal,dLambda,dHeight,turn,Direction.right,
        Bool.false_eq_true,↓reduceIte] at ha hl hr hb hn
    · exact ⟨c+1,Or.inr rfl,⟨k,by omega,by omega,by omega⟩,
        ⟨k+1+1,by omega,by omega,by omega⟩⟩
    · omega
    · exact ⟨c-1,Or.inl rfl,⟨k+1+1,by omega,by omega,by omega⟩,
        ⟨k,by omega,by omega,by omega⟩⟩
    · omega

#print axioms both_rails
#print axioms adjacent_pair

end LangtonsAnt.Fourteen.Window
