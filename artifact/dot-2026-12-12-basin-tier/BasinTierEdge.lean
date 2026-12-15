import BasinSprayReplay

/-!
# A first-crossing clock for shorter slabs

The helpers in this file need only positive advance past X. Each
individual simulated step is checked to lie strictly west of the
specified endpoint, rather than using the nine-column horizon.
-/
namespace LangtonsAnt.Basin.Tier

variable {s : State} {N t : Nat} {X Y y : Int}
  {b : Board} {p : Point} {d : Direction} {c : Bool}

theorem before (h : Log s N X Y t p d b) (he : X+p.1<(run s N).pos.1) : t<N := by
  have hh := congrArg Prod.fst h.here
  simp only [vec] at hh
  have := h.time
  by_cases ht : t=N
  · rw [ht] at hh
    omega
  · omega

theorem mark (h : Log s N X Y t p d b) (he : X<(run s N).pos.1)
    (hx : p.1=0) : Hit s N X (Y+p.2) :=
  ⟨t,before h (by omega),by simp [h.here,vec,hx]⟩

theorem tick (h : Log s N X Y t p d b) (he : X+p.1<(run s N).pos.1)
    (hr : b p=c) :
    Log s N X Y (t+1) (move p (turn c d)) (turn c d) (flip b p) := by
  have hp := h.here
  have hd := h.face
  have hq := h.ink p
  refine ⟨before h he,?_,?_,?_⟩
  · simp only [run_succ,step,hp,hd,hq,hr]
    cases turn c d <;> simp only [vec,move,Prod.mk.injEq] <;> simp <;> omega
  · simp only [run_succ,step,hp,hd,hq,hr]
  · intro q
    have hiff : vec X Y q=vec X Y p ↔ q=p := by simp [vec,Prod.ext_iff]
    simp only [run_succ,step,hp,flip,hiff,h.ink q]

theorem sweep (hs : s.pos.1<X) (he : X<(run s N).pos.1)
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

theorem neighbor (hs : s.pos.1<X) (he : X<(run s N).pos.1)
    (h : Hit s N X y) : Hit s N X (y-1) ∨ Hit s N X (y+1) := by
  obtain ⟨i,hi,hp⟩ := h
  by_cases hd : (run s i).dir.horizontal=true
  · have hv : (run s (i+1)).pos=(X,y-1) ∨ (run s (i+1)).pos=(X,y+1) := by
      cases ha : (run s i).dir <;> cases hc : (run s i).board (X,y) <;>
        simp [run_succ,step,hp,ha,hc,Direction.horizontal,turn,Direction.left,Direction.right,move] at hd ⊢
    have ht : i+1<N := by
      by_cases ht : i+1=N
      · rw [ht] at hv; rcases hv with h|h <;> rw [h] at he <;> dsimp at he <;> omega
      · omega
    exact hv.imp (fun h => ⟨_,ht,h⟩) (fun h => ⟨_,ht,h⟩)
  · have hpos : 0<i := by
      by_cases hj : i=0
      · rw [hj,run_zero] at hp; rw [hp] at hs; dsimp at hs; omega
      · omega
    obtain ⟨k,rfl⟩ : ∃ k,i=k+1 := ⟨i-1,by omega⟩
    have hv : (run s k).pos=(X,y-1) ∨ (run s k).pos=(X,y+1) := by
      simp only [run_succ,step] at hd hp
      cases ht : turn ((run s k).board (run s k).pos) (run s k).dir <;>
        simp only [ht,Direction.horizontal,move,Prod.ext_iff] at hp hd ⊢ <;>
        first | contradiction | omega
    exact hv.imp (fun h => ⟨k,by omega,h⟩) (fun h => ⟨k,by omega,h⟩)

end LangtonsAnt.Basin.Tier
