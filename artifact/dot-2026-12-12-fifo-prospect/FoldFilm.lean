import FoldCircuit

/-!
# Finite records to the east of one column

A film keeps arrivals at x=1 and x=Y+1, in order. It consists of
genuine steps in x≥1, separated by arbitrary off-screen transitions
which leave that half-plane unchanged and may re-enter only at x=1
facing east. Thus it can record the reset construction just as well
as an ordinary physical trajectory.
-/

namespace LangtonsAnt.FreshPieces.Fold

def Entry (s : State) := s.pos.1=1 ∧ s.dir=.east

def Still (s t : State) := ∀ p : Point, 1≤p.1 → t.board p=s.board p

inductive Film (Y : Int) : State → State → List Int → List Int → Prop
  | stop (s) : Film Y s s [] []
  | tick {s t l a} : 1≤s.pos.1 → Film Y (step s) t l a →
      Film Y s t (stamp s 1 ++ l) (stamp s (Y+1) ++ a)
  | off {s w t l a} : s.pos.1<1 → (w.pos.1<1 ∨ Entry w) → Still s w →
      Film Y w t l a → Film Y s t l a

variable {s t w : State} {Y : Int} {l a r : List Int} {F q n : Nat}

theorem Film.record (h : Film Y (run s n) t l a) (hy : 0≤Y) :
    Film Y s t (visits s 1 n ++ l) (visits s (Y+1) n ++ a) := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    rw [Nat.add_comm,run_add] at h
    have hw := ih h
    rw [Nat.add_comm,visits_add,visits_add,visits,visits,visits,visits,
      List.nil_append,List.nil_append,List.append_assoc,List.append_assoc]
    by_cases hx : s.pos.1<1
    · rw [run_zero,stamp_off hx,stamp_off (by omega),List.nil_append,List.nil_append]
      refine .off hx ?_ ?_ hw
      · by_cases he : (run s 1).pos.1<1
        · exact .inl he
        have hc : EastExcursionReplay.Crossing 1 s 0 :=
          ⟨Int.not_le_of_gt hx,Int.le_of_not_gt he⟩
        obtain ⟨hp,hd⟩ := EastExcursionReplay.crossing_pose hc
        exact .inr ⟨congrArg Prod.fst hp,hd⟩
      · intro p hp
        exact flip_other _ (show p≠s.pos by intro he;rw [he] at hp;omega)
    exact .tick (Int.le_of_not_gt hx) hw

theorem Film.build (hs : Ready F s r) (hy : 0≤Y) (q : Nat) :
    Film Y s (run (rebuild F s r) q)
      (past F 1 s r ++ visits (rebuild F s r) 1 q)
      (past F (Y+1) s r ++ visits (rebuild F s r) (Y+1) q) := by
  induction r generalizing s with
  | nil =>
    have h := Film.record (s:=s) (n:=q) (.stop _) hy
    simpa only [past,rebuild,List.nil_append,List.append_nil] using h
  | cons y ys ih =>
    rw [Ready] at hs
    obtain ⟨hw,h⟩ := hs
    have ha := ih h
    have ht := (duration_valid F s).2.1
    rw [past,past,rebuild,List.append_assoc,List.append_assoc]
    apply Film.record _ hy
    rw [←ht]
    exact .off (w:=launch (returned F s).board y) (by omega) (.inl (show (0:Int)<1 by decide)) (fun _ _ => rfl) ha

theorem Film.first (h : Film Y s t l a) (hs : s.pos.1<1) (ht : Entry t) :
    ∃ w, Entry w ∧ Still s w ∧ Film Y w t l a := by
  induction h with
  | stop => have := ht.1;omega
  | tick hx _ _ => omega
  | off _ hp hh h ih =>
    rcases hp with hw|hw
    · obtain ⟨v,hv,h',hg⟩ := ih hw ht
      exact ⟨v,hv,fun p hx => (h' p hx).trans (hh p hx),hg⟩
    exact ⟨_,hw,hh,h⟩

theorem Film.head (h : Film Y s t l a) (hs : s.pos.1<1) (ht : Entry t) :
    ∃ w r, Entry w ∧ Still s w ∧ Film Y w t l a ∧ l++[t.pos.2]=w.pos.2::r := by
  obtain ⟨w,hw,hb,hf⟩ := h.first hs ht
  refine ⟨w,(l++[t.pos.2]).tail,hw,hb,hf,?_⟩
  cases hf with
  | stop => rfl
  | tick _ _ => rw [stamp,ite_eq_left ⟨hw.2,hw.1⟩,List.singleton_append,List.cons_append,List.tail_cons]
  | off hx _ _ _ => have := hw.1;omega

#print axioms Film.build
#print axioms Film.first
#print axioms Film.head

end LangtonsAnt.FreshPieces.Fold
