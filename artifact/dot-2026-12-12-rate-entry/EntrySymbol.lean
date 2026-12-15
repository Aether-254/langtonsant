import RecordShape

/-!
# A finite symbolic checker between consecutive first entries

Start at x=0 facing east with all x≥0 white. The region to the west
is arbitrary. Unknown cells are assigned on first read, and the
updated color of every visited cell is stored. Branches crossing x=1
before the prescribed gap are discarded.
-/
namespace LangtonsAnt.FinitePassage.Span.Entry

abbrev Memory := List (Point × Bool)

def options (u : Memory) (p : Point) : List Bool :=
  match u.lookup p with
  | some b => [b]
  | none => if 0≤p.1 then [false] else [false,true]

def Valid (u : Memory) (s : State) : Prop := ∀ p, s.board p∈options u p

theorem valid_start {s : State} (h : ∀ p : Point, 0≤p.1 → s.board p=false) :
    Valid [] s := by
  intro p
  by_cases hx : 0≤p.1
  · simp [options,hx,h p hx]
  cases hh : s.board p <;> simp [options,hx]

theorem Valid.advance {u : Memory} {s : State} (h : Valid u s) :
    Valid ((s.pos,!(s.board s.pos))::u) (step s) := by
  intro p
  change flip s.board s.pos p∈_
  by_cases he : p=s.pos
  · subst p;rw [flip_same];simp [options]
  rw [flip,ite_eq_right he]
  simpa only [options,List.lookup_cons,beq_eq_false_iff_ne.mpr he] using h p

private theorem pair (s : State) : (run s 2).pos.1≤s.pos.1+1 := by
  let d := (run s 1).dir
  let b := readColor s 1
  change (move (move s.pos d) (turn b d)).1≤s.pos.1+1
  cases d <;> cases b <;>
    simp [turn,Direction.left,Direction.right,move] <;> omega

theorem travel (s : State) : ∀ n : Nat, (run s n).pos.1≤s.pos.1+((n+1)/2 : Nat)
  | 0 => by simp
  | 1 => by
    have h := (DiagonalStrip.x_step_bounds s 0).2
    exact h
  | n+2 => by
    have h := travel s n
    rw [run_add s n 2]
    have hp := pair (run s n)
    omega

def words : Nat → Point → Direction → Memory → List (List Bool × Int)
  | 0,p,_,_ => if p.1=1 then [([],p.2)] else []
  | n+1,p,d,u =>
    if p.1≤0 ∧ 1≤p.1+((n+2)/2 : Nat) then
      (options u p).flatMap fun c =>
        let e := turn c d
        (words n (move p e) e ((p,!c)::u)).map (fun z => (c::z.1,z.2))
    else []

def reads (s : State) (n : Nat) : List Bool := (List.range n).map (readColor s)

theorem reads_cons (s : State) (n : Nat) :
    reads s (n+1)=s.board s.pos::reads (step s) n := by
  rw [reads,List.range_succ_eq_map,List.map_cons,List.map_map,reads]
  congr 2
  funext i
  change readColor s (i+1)=readColor (run s 1) i
  unfold readColor
  rw [←run_add,Nat.add_comm 1]

theorem words_sound {n : Nat} {s : State} {u : Memory} (h : Valid u s)
    (hb : ∀ i<n, (run s i).pos.1≤0) (he : (run s n).pos.1=1) :
    (reads s n,(run s n).pos.2)∈words n s.pos s.dir u := by
  induction n generalizing s u with
  | zero =>
    rw [run_zero] at he ⊢
    rw [words,ite_eq_left he]
    exact List.mem_cons_self
  | succ n ih =>
    have hh : s.pos.1≤0 := hb 0 (by omega)
    have hs (i : Nat) : run (step s) i=run s (i+1) := by
      change run (run s 1) _=_
      rw [←run_add,Nat.add_comm 1]
    have hh' : s.pos.1≤0 ∧ 1≤s.pos.1+((n+2)/2 : Nat) := ⟨hh,by have := travel s (n+1);omega⟩
    rw [words,ite_eq_left hh',reads_cons]
    apply List.mem_flatMap.mpr
    refine ⟨s.board s.pos,h s.pos,?_⟩
    have ha := ih h.advance (by intro i hi;rw [hs];exact hb _ (by omega)) (by rw [hs];exact he)
    apply List.mem_map.mpr
    exact ⟨_,ha,by rw [hs]⟩

end LangtonsAnt.FinitePassage.Span.Entry

#print axioms LangtonsAnt.FinitePassage.Span.Entry.valid_start
#print axioms LangtonsAnt.FinitePassage.Span.Entry.Valid.advance
#print axioms LangtonsAnt.FinitePassage.Span.Entry.words_sound
