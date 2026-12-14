import FoldChain

/-!
# Tracking a true full-plane run behind each panel instruction

Here t counts steps of the current launch, including full replays
already made to the right. The quantity k counts all durations still
in the queue, so each panel pair increases t+k by exactly two.
-/

namespace LangtonsAnt.FreshPieces.Fold

structure Account (s : State) (v : Point) (o : Int) (t : Nat) (q : List Ticket)
    (k : Nat) : Prop where
  start : s.pos=(0,o)
  dir : s.dir=.east
  inside : ∀ j, j<t → 0≤(run s j).pos.1
  chain : Chain (ahead v (run s t).board) s.board q k

variable {s : State} {v : Point} {t k : Nat} {q : List Ticket} {o y z : Int}

theorem Account.tick (h : Account s v o t q k)
    (hx : 0≤(run s t).pos.1 ∧ (run s t).pos.1<v.1) :
    Account s v o (t+1) q k := by
  refine ⟨h.start,h.dir,?_,h.chain.replace ?_⟩
  · intro j hj
    by_cases he : j=t
    · exact he.symm ▸ hx.1
    exact h.inside j (by omega)
  · intro p hp
    have hn : addPoint p v≠(run s t).pos := by
      intro he
      have := congrArg Prod.fst he
      simp only [addPoint] at this
      omega
    exact flip_other _ hn

theorem move_limits (hx : 0≤(run s t).pos.1 ∧ (run s t).pos.1<v.1) :
    ((run s (t+1)).pos.1<0 → (run s (t+1)).pos.1=(-1) ∧ (run s (t+1)).dir=.west) ∧
    (v.1≤(run s (t+1)).pos.1 → (run s (t+1)).pos.1=v.1 ∧ (run s (t+1)).dir=.east) := by
  have he : (run s (t+1)).pos=move (run s t).pos (run s (t+1)).dir := rfl
  rw [he]
  cases hd : (run s (t+1)).dir <;> simp only [move] <;>
    constructor <;> intro h <;> first | omega | exact ⟨by omega,trivial⟩

theorem Account.reload (h : Account s v o t q k)
    (hw : (run s t).pos.1=(-1)) (hd : (run s t).dir=.west) (y : Int) :
    Account (launch (run s t).board y) v y 0 (q++[(o,(run s t).pos.2)]) (k+t) := by
  have ht : Trip s o (run s t).pos.2 t :=
    ⟨h.start,h.dir,h.inside,Prod.ext hw rfl,hd⟩
  exact ⟨rfl,rfl,by omega,h.chain.append ht⟩

theorem Account.replay (h : Account s v o t ((y,z)::q) k)
    (hm : 0<v.1) (he : (run s t).pos=(v.1,y+v.2)) (hd : (run s t).dir=.east) :
    ∃ r k', k=r+k' ∧ Gap s v.1 t (t+r) ∧
      (run s (t+r)).pos=(v.1-1,z+v.2) ∧ (run s (t+r)).dir=.west ∧
      Account s v o (t+r) q k' := by
  obtain ⟨hp,hd₀,hi,hc⟩ := h
  cases hc with
  | @cons _ _ _ _ _ r _ k' hs ht hr =>
    obtain ⟨hx,hd',hb,hg⟩ := ht.copy he hd hs
    refine ⟨r,k',rfl,⟨by omega,?_⟩,hx,hd',hp,hd₀,?_,hr.replace hb⟩
    · intro j hj hj' h₀
      exact Int.not_lt_of_ge (hg j hj hj') h₀.2
    · intro j hj
      by_cases h₁ : j<t
      · exact hi _ h₁
      have := hg j (by omega) hj
      omega

theorem Account.close (h : Account s v o t [] k)
    (he : (run s t).pos=(v.1,o+v.2)) (hd : (run s t).dir=.east) :
    k=0 ∧ EasternTile s 0 t v := by
  obtain ⟨hp,hd₀,hi,hc⟩ := h
  cases hc with
  | nil hs =>
    refine ⟨rfl,hi,?_,hd.trans hd₀.symm,hs⟩
    simp only [hp,he,addPoint,Int.zero_add]

#print axioms Account.tick
#print axioms Account.reload
#print axioms Account.replay
#print axioms Account.close

end LangtonsAnt.FreshPieces.Fold
