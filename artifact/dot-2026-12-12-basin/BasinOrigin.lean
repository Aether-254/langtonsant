import LangtonsAnt

/-!
# First-visit pressure at a virgin east cut: common semantics

Only the half-plane on and to the east of X starts white. The
intervening dynamics west of X are unrestricted. A relative trace
is tied to the actual pose and the entire actual board, and cannot
jump over the specified observation time N.
-/
namespace LangtonsAnt.Basin

def Clear (s : State) (X : Int) : Prop := ∀ p, X ≤ p.1 → s.board p=false

def Hit (s : State) (N : Nat) (X y : Int) : Prop :=
  ∃ i, i<N ∧ (run s i).pos=(X,y)

def vec (X Y : Int) (p : Point) : Point := (X+p.1,Y+p.2)

structure Log (s : State) (N : Nat) (X Y : Int) (t : Nat) (p : Point)
    (d : Direction) (b : Board) : Prop where
  time : t ≤ N
  here : (run s t).pos=vec X Y p
  face : (run s t).dir=d
  ink : ∀ q, (run s t).board (vec X Y q)=b q

variable {s : State} {X Y : Int} {t N : Nat} {b : Board} {p : Point} {d : Direction}

theorem Log.before (h : Log s N X Y t p d b) (he : X+9≤(run s N).pos.1)
    (hm : p.1<9) : t<N := by
  have hh := congrArg Prod.fst h.here
  simp only [vec] at hh
  have := h.time
  by_cases ht : t=N
  · rw [ht] at hh
    omega
  · omega

theorem Log.hit (h : Log s N X Y t p d b) (he : X+9≤(run s N).pos.1)
    (hx : p.1=0) : Hit s N X (Y+p.2) :=
  ⟨t,h.before he (by omega),by simp [h.here,vec,hx]⟩

theorem Log.next (h : Log s N X Y t p d b)
    (he : X+9≤(run s N).pos.1) (hm : p.1<9) :
    Log s N X Y (t+1) (move p (turn (b p) d)) (turn (b p) d) (flip b p) := by
  have hp := h.here
  have hd := h.face
  have hq := h.ink p
  refine ⟨h.before he hm,?_,?_,?_⟩
  · simp only [run_succ,step,hp,hd,hq]
    cases turn (b p) d <;> simp only [vec,move,Prod.mk.injEq] <;> simp <;> omega
  · simp only [run_succ,step,hp,hd,hq]
  · intro q
    have hiff : vec X Y q=vec X Y p ↔ q=p := by simp [vec,Prod.ext_iff]
    simp only [run_succ,step,hp,flip,hiff,h.ink q]

theorem ink_witness (hc : Clear s X) {y : Int} (ht : t≤N)
    (hb : (run s t).board (X,y)=true) : Hit s N X y := by
  induction t with
  | zero => have := hc (X,y) (by simp); simp [this] at hb
  | succ k ih =>
    by_cases hi : (run s k).pos=(X,y)
    · exact ⟨k,by omega,hi⟩
    · apply ih (by omega)
      simpa only [run_succ,step,flip_other _ (Ne.symm hi)] using hb

def Return (s : State) (N : Nat) (X : Int) (I : Board → Prop) (t : Nat) :=
  ∃ j, t≤j ∧ j≤N ∧ (run s j).pos.1<X ∧ I (run s j).board

theorem blockade (hs : s.pos.1<X) (he : X+9≤(run s N).pos.1)
    (I : Board → Prop) (init : I s.board)
    (pres : ∀ a b, I a → (∀ q : Point, X≤q.1 → a q=b q) → I b)
    (enduring : ∀ t, t≤N → (run s t).pos.1=X → (run s t).dir=.east →
      I (run s t).board → Return s N X I t) : False := by
  suffices ∀ k t : Nat, t+k=N → (run s t).pos.1<X → I (run s t).board → False from
    this N 0 (by omega) hs init
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro t ht hw hb
    have ht' : t<N := by
      by_cases hk : t=N
      · rw [hk] at hw
        omega
      · omega
    have hb' : I (run s (t+1)).board := by
      apply pres _ _ hb
      intro q hq
      have hne : q ≠ (run s t).pos := by intro h; rw [h] at hq; omega
      simp only [run_succ,step,flip_other _ hne]
    by_cases h : (run s (t+1)).pos.1<X
    · exact ih (k-1) (by omega) (t+1) (by omega) h hb'
    have hp : (run s (t+1)).pos.1=X ∧ (run s (t+1)).dir=.east := by
      simp only [run_succ,step] at h ⊢
      cases hd : turn ((run s t).board (run s t).pos) (run s t).dir <;>
        simp only [hd,move] at h ⊢ <;> first | omega | exact ⟨by omega,True.intro⟩
    obtain ⟨j,hj,hj',hw',hi⟩ := enduring (t+1) ht' hp.1 hp.2 hb'
    exact ih (N-j) (by omega) j (by omega) hw' hi

end LangtonsAnt.Basin
