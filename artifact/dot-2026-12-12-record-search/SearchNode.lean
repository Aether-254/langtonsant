import SearchSeed

/-! Online state for the record-prefix search. Only cells actually read
are logged. An earlier visit fixes the next read there, and an unseen
point strictly beyond the initial record line is white. -/
namespace LangtonsAnt.DiagonalStrip.Fresh.Search

structure Node where
  pos : Point
  dir : Direction
  low : Int
  high : Int
  seen : List (Point × Bool)
  rev : List Bool
  size : Nat
  peak : Int

def blank : Node := ⟨(0,0),.north,0,0,[],[],0,0⟩

def advance (a : Node) (b : Bool) : Node :=
  let d := turn b a.dir
  let q := move a.pos d
  ⟨q,d,min a.low (weight q),max a.high (weight q),(a.pos,!b)::a.seen,
    b::a.rev,a.size+1,max a.peak (q.2-q.1)⟩

def start := front.foldl advance blank

def known (p : Point) : List (Point × Bool) → Option Bool
  | [] => if p.1 < p.2 then some false else none
  | (q,b)::l => if p = q then some b else known p l

structure Follows (s : State) (w : Nat → Bool) (i : Nat) (a : Node) : Prop where
  pos : a.pos = (run s i).pos
  dir : a.dir = (run s i).dir
  low : ∃ j, a.low = weight (run s j).pos
  high : ∃ j, a.high = weight (run s j).pos
  board : ∀ p b, known p a.seen = some b → (run s i).board p = b
  bits : a.rev.reverse = prefixBits i w
  size : a.size = i
  peak : ∃ j ≤ i, a.peak = (run s j).pos.2 - (run s j).pos.1

variable {W p i : Nat} {s : State} {w : Nat → Bool} {a : Node}

theorem Seed.blank (h : Seed W p w s) : Follows s w 0 Search.blank := by
  refine ⟨h.pos.symm,h.dir.symm,⟨0,?_⟩,⟨0,?_⟩,?_,rfl,rfl,⟨0,Nat.le_refl _,?_⟩⟩
  · change 0 = weight s.pos
    rw [h.pos]; rfl
  · change 0 = weight s.pos
    rw [h.pos]; rfl
  · intro q b hb
    change known q [] = some b at hb
    rw [known] at hb
    split at hb
    · rename_i hq
      exact (h.white q hq).trans (Option.some.inj hb)
    · contradiction
  · change 0 = s.pos.2 - s.pos.1
    rw [h.pos]; rfl

theorem Follows.step (ha : Follows s w i a) (hr : readColor s = w) :
    Follows s w (i+1) (advance a (w i)) := by
  have hb : (run s i).board (run s i).pos = w i := congrFun hr i
  let q := move a.pos (turn (w i) a.dir)
  have hq : q = (run s (i+1)).pos := by
    dsimp only [q]
    rw [ha.pos,ha.dir,← hb]; rfl
  refine ⟨hq,?_,?_,?_,?_,?_,?_,?_⟩
  · change turn (w i) a.dir = _
    rw [ha.dir,← hb]; rfl
  · obtain ⟨j,hj⟩ := ha.low
    change ∃ n, min a.low (weight q) = weight (run s n).pos
    by_cases h : a.low ≤ weight q
    · exact ⟨j,(Int.min_eq_left h).trans hj⟩
    · exact ⟨i+1,(Int.min_eq_right (by omega)).trans (congrArg weight hq)⟩
  · obtain ⟨j,hj⟩ := ha.high
    change ∃ n, max a.high (weight q) = weight (run s n).pos
    by_cases h : weight q ≤ a.high
    · exact ⟨j,(Int.max_eq_left h).trans hj⟩
    · exact ⟨i+1,(Int.max_eq_right (by omega)).trans (congrArg weight hq)⟩
  · intro x b h
    change known x ((a.pos,!w i)::a.seen) = some b at h
    change flip (run s i).board (run s i).pos x = b
    rw [known,ha.pos] at h
    split at h
    · rename_i hx
      rw [hx,flip_same,hb]
      exact Option.some.inj h
    · rename_i hx
      rw [flip_other _ hx]
      exact ha.board x b h
  · simp only [advance,List.reverse_cons,ha.bits,prefixBits,List.range_succ,List.map_append,
      List.map_cons,List.map_nil]
  · exact congrArg Nat.succ ha.size
  · obtain ⟨j,hj,hj'⟩ := ha.peak
    change ∃ n ≤ i+1, max a.peak (q.2-q.1) = (run s n).pos.2 - (run s n).pos.1
    by_cases h : q.2-q.1 ≤ a.peak
    · exact ⟨j,by omega,(Int.max_eq_left h).trans hj'⟩
    · exact ⟨i+1,Nat.le_refl _,(Int.max_eq_right (by omega)).trans (by rw [hq])⟩

theorem Seed.follows (h : Seed W p w s) (n : Nat) :
    Follows s w n ((prefixBits n w).foldl advance Search.blank) := by
  induction n with
  | zero => exact h.blank
  | succ n ih =>
    have he : prefixBits (n+1) w = prefixBits n w ++ [w n] := by
      simp [prefixBits,List.range_succ]
    rw [he,List.foldl_append]
    exact ih.step h.reads

theorem Seed.start_valid (h : Seed W p w s) : Follows s w 6 Search.start := by
  have hh := h.follows 6
  rw [h.start] at hh
  exact hh

theorem Follows.forced (ha : Follows s w i a) (hr : readColor s = w) {b : Bool}
    (h : known a.pos a.seen = some b) : b = w i := by
  have he := ha.board _ _ h
  rw [ha.pos] at he
  exact he.symm.trans (congrFun hr i)

#print axioms Follows.step
#print axioms Follows.forced
end LangtonsAnt.DiagonalStrip.Fresh.Search
