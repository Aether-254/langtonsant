import FoldPast

/-!
# Queue with the exact history of a chosen deeper cut

For a cut Y≥0, each pending ticket carries the ordered list of
east-facing arrivals at Y in its *source* excursion. Replaying that
ticket copies exactly those arrivals at Y+m. The list is a proof
index only; the executable FIFO still stores two heights per ticket.
-/

namespace LangtonsAnt.FreshPieces.Fold

inductive Archive (Y : Int) : Board → Board → List Ticket → Nat → List Int → Prop
  | nil {b c} (same : Same b c) : Archive Y b c [] 0 []
  | cons {b c s y z r q k a} (same : Same b s.board) (trip : Trip s y z r)
      (rest : Archive Y (run s r).board c q k a) :
      Archive Y b c ((y,z)::q) (r+k) (visits s Y r++a)

structure Tracked (Y : Int) (s : State) (v : Point) (o : Int) (t : Nat) (q : List Ticket)
    (k : Nat) (a : List Int) : Prop where
  start : s.pos=(0,o)
  dir : s.dir=.east
  inside : ∀ j, j<t → 0≤(run s j).pos.1
  stored : Archive Y (ahead v (run s t).board) s.board q k a

variable {b c d : Board} {s u : State} {v : Point} {t k r : Nat}
  {q : List Ticket} {a : List Int} {o y z Y : Int}

theorem Archive.replace (h : Archive Y b c q k a) (hd : Same d b) :
    Archive Y d c q k a := by
  cases h with
  | nil h => exact .nil (hd.trans h)
  | cons hs ht hr => exact .cons (hd.trans hs) ht hr

theorem Archive.append (h : Archive Y b s.board q k a) (ht : Trip s y z r) :
    Archive Y b (run s r).board (q++[(y,z)]) (k+r) (a++visits s Y r) := by
  generalize he : s.board=c at h
  induction h with
  | nil hs =>
    rw [←he] at hs
    rw [Nat.zero_add,List.nil_append,←List.append_nil (visits s Y r)]
    exact .cons hs ht (.nil (fun _ _ => rfl))
  | cons hs hp _ ih =>
    rw [Nat.add_assoc,List.append_assoc]
    exact .cons hs hp (ih he)

theorem Tracked.tick (h : Tracked Y s v o t q k a)
    (hx : 0≤(run s t).pos.1 ∧ (run s t).pos.1<v.1) :
    Tracked Y s v o (t+1) q k a := by
  refine ⟨h.start,h.dir,?_,h.stored.replace ?_⟩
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

theorem Tracked.reload (h : Tracked Y s v o t q k a)
    (hw : (run s t).pos.1=(-1)) (hd : (run s t).dir=.west) (y : Int) :
    Tracked Y (launch (run s t).board y) v y 0 (q++[(o,(run s t).pos.2)])
      (k+t) (a++visits s Y t) := by
  have ht : Trip s o (run s t).pos.2 t :=
    ⟨h.start,h.dir,h.inside,Prod.ext hw rfl,hd⟩
  exact ⟨rfl,rfl,by omega,h.stored.append ht⟩

theorem Trip.list_copy (h : Trip s y z r) (he : (run u t).pos=(v.1,y+v.2))
    (hd : (run u t).dir=.east) (hb : Same (ahead v (run u t).board) s.board) (Y : Int) :
    visits u (Y+v.1) (t+r)=visits u (Y+v.1) t++(visits s Y r).map (·+v.2) := by
  have hm : Mirrors 0 v s (run u t) := by
    refine ⟨?_,hd.trans h.dir.symm,hb⟩
    simp only [he,h.start,addPoint,Int.zero_add]
  rw [visits_add]
  congr 1
  apply visits_shift
  intro j hj
  have hu := mirror_prefix (n:=j) hm (fun i hi => h.inside i (by omega))
  exact ⟨hu.1,hu.2.1⟩

theorem Tracked.replay (h : Tracked Y s v o t ((y,z)::q) k a)
    (hm : 0<v.1) (he : (run s t).pos=(v.1,y+v.2)) (hd : (run s t).dir=.east) :
    ∃ r k' f a', k=r+k' ∧ Gap s v.1 t (t+r) ∧
      (run s (t+r)).pos=(v.1-1,z+v.2) ∧ (run s (t+r)).dir=.west ∧
      Tracked Y s v o (t+r) q k' a' ∧ a=f++a' ∧
      visits s (Y+v.1) (t+r)=visits s (Y+v.1) t++f.map (·+v.2) := by
  obtain ⟨hp,hd₀,hi,hc⟩ := h
  cases hc with
  | @cons _ _ _ _ _ r _ k' a' hs ht hr =>
    obtain ⟨hx,hd',hb,hg⟩ := ht.copy he hd hs
    refine ⟨r,k',_,a',rfl,⟨by omega,?_⟩,hx,hd',⟨hp,hd₀,?_,hr.replace hb⟩,rfl,
      ht.list_copy he hd hs Y⟩
    · intro j hj hj' h₀
      exact Int.not_lt_of_ge (hg j hj hj') h₀.2
    · intro j hj
      by_cases h₁ : j<t
      · exact hi _ h₁
      have := hg j (by omega) hj
      omega

theorem Tracked.closed (h : Tracked Y s v o t [] k a) : k=0 ∧ a=[] := by
  cases h.stored
  exact ⟨rfl,rfl⟩

#print axioms Archive.append
#print axioms Trip.list_copy
#print axioms Tracked.replay

end LangtonsAnt.FreshPieces.Fold
