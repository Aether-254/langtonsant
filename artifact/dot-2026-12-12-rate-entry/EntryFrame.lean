import EntryCatalogue

/-!
# From adjacent horizontal records to a fresh half-plane experiment

A wide enough old interval prevents a fast pair at opposite ends.
The initial interval need cover black sites in x only; the historical
heads are included automatically.
-/
namespace LangtonsAnt.FinitePassage.Span.Entry

def Supported (s : State) (a b : Int) : Prop :=
  ∀ p : Point, s.board p=true → a≤p.1 ∧ p.1≤b

structure Pair (s : State) (a b : Int) (t n : Nat) : Prop where
  positive : 0<n
  wide : (n+1)/2≤width s a b t
  left : newColumn s a b t=true
  right : newColumn s a b (t+n)=true
  between : ∀ i, 0<i → i<n → newColumn s a b (t+i)=false

variable {s : State} {a b : Int} {t n : Nat}

def center (s : State) : State := translate (-s.pos.1,-s.pos.2) s

theorem center_pos (s : State) (j : Nat) :
    (run (center s) j).pos=((run s j).pos.1-s.pos.1,(run s j).pos.2-s.pos.2) := by
  rw [center,translate_run]
  simp only [translate,addPoint]
  exact Prod.ext (by dsimp;omega) (by dsimp;omega)

theorem center_reads (s : State) (n : Nat) : reads (center s) n=reads s n := by
  rw [reads,reads,center]
  exact List.map_congr_left (fun _ _ => translate_readColor _ _ _)

theorem advance_east (hs : eastEnd s b t<(run s (t+1)).pos.1) :
    (run s (t+1)).pos.1=eastEnd s b t+1 ∧ (run s (t+1)).dir=.east := by
  have hx : (run s t).pos.1≤eastEnd s b t := (head s b b t).2
  have hv := DiagonalStrip.x_step_bounds s t
  refine ⟨by omega,?_⟩
  have hm : (run s (t+1)).pos=move (run s t).pos (run s (t+1)).dir := rfl
  rw [hm] at hs
  cases hd : (run s (t+1)).dir <;> rw [hd] at hs <;> simp only [move] at hs <;>
    first | rfl | omega

theorem Pair.ceiling (h : Pair s a b t n)
    (he : eastEnd s b t<(run s (t+1)).pos.1) (i : Nat) (hi : i<n) :
    eastEnd s b (t+1+i)=(run s (t+1)).pos.1 := by
  induction i with
  | zero =>
    rw [Nat.add_zero,eastEnd,edge]
    unfold eastEnd at he
    omega
  | succ i ih =>
    have hh := h.between (i+1) (by omega) hi
    rw [newColumn,decide_eq_false_iff_not,show t+(i+1)=t+1+i by omega] at hh
    have he' := ih (by omega)
    rw [←Nat.add_assoc (t+1) i 1,eastEnd,edge]
    unfold eastEnd at hh he'
    omega

theorem Pair.landing (h : Pair s a b t n)
    (he : eastEnd s b t<(run s (t+1)).pos.1) :
    (run s (t+1+n)).pos.1=(run s (t+1)).pos.1+1 := by
  have hn := h.positive
  have hh := h.ceiling he (n-1) (by omega)
  rw [show t+1+(n-1)=t+n by omega] at hh
  have hx := h.right
  rw [newColumn,decide_eq_true_eq] at hx
  have ht := travel (rotateState .south (run s (t+1))) n
  rw [rotate_run,←run_add,show t+1+n=t+n+1 by omega] at ht
  change -(run s (t+n+1)).pos.1≤ -(run s (t+1)).pos.1+_ at ht
  have hw := h.wide
  unfold width at hw
  have hm : westEnd s a (t+n)≤westEnd s a t := by
    unfold westEnd
    exact Int.neg_le_neg (edge_mono _ _ (by omega))
  have hl := head s a b t
  have hb : eastEnd s b (t+n)<(run s (t+n+1)).pos.1 := by omega
  rw [show t+1+n=t+n+1 by omega,(advance_east hb).1,hh]

theorem Pair.normal (h : Pair s a b t n) (hs : Supported s a b)
    (he : eastEnd s b t<(run s (t+1)).pos.1) : Gap (center (run s (t+1))) n := by
  refine ⟨?_,(advance_east he).2,?_,?_,?_⟩
  · simpa only [run_zero,Int.sub_self] using center_pos (run s (t+1)) 0
  · intro p hp
    let q := subPoint p (-(run s (t+1)).pos.1,-(run s (t+1)).pos.2)
    have hq : eastEnd s b t<q.1 := by dsimp only [q,subPoint];omega
    have hne : q≠(run s t).pos := by
      have := (head s a b t).2
      intro hq';rw [hq'] at hq;omega
    change flip (run s t).board (run s t).pos q=false
    rw [flip,ite_eq_right hne]
    exact Bool.eq_false_iff.mpr (fun hb => Int.not_lt.mpr (support hs t q hb).2 hq)
  · intro i hi
    rw [center_pos,←run_add]
    have hh := (head s a b (t+1+i)).2
    rw [h.ceiling he i hi] at hh
    omega
  · rw [center_pos,←run_add,h.landing he]
    omega

end LangtonsAnt.FinitePassage.Span.Entry

#print axioms LangtonsAnt.FinitePassage.Span.Entry.Pair.ceiling
#print axioms LangtonsAnt.FinitePassage.Span.Entry.Pair.landing
#print axioms LangtonsAnt.FinitePassage.Span.Entry.Pair.normal
