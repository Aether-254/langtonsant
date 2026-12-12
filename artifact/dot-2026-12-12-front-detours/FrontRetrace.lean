import FrontGradient

/-!
# Rigidity of a two-column excursion

Before the first hit at X+1, suppose the ant uses just X and X-1.
Starting east on a white column, it descends in units of two rows,
then retraces the descent. The exit is exactly one row above the start;
its elapsed time and the two remaining black cells on X are explicit.
There is no restriction on the initial colors of X-1.
-/

namespace LangtonsAnt.FrontFlux

private structure Band (s : State) (n : Nat) (X : Int) : Prop where
  arrive : (run s n).pos.1 = X+1
  left : ∀ i, i ≤ n → X-1 ≤ (run s i).pos.1

private theorem Band.skip {s : State} {n X} (h : Band s n X)
    {k : Nat} (hk : k ≤ n) : Band (run s k) (n-k) X := by
  constructor
  · rw [← run_add,show k+(n-k)=n by omega,h.arrive]
  · intro i hi
    rw [← run_add]
    apply h.left
    omega

private theorem east_pair {s : State} {X y z : Int} {c : Bool}
    (hp : s.pos = (X,y)) (hd : s.dir = .east)
    (h0 : s.board (X,y) = c) (h1 : s.board (X,z) = c)
    (hz : z = if c then y+1 else y-1) :
    (run s 1).pos = (X,z) ∧ (run s 2).pos = (X-1,z) ∧
    (run s 2).dir = .west ∧ (run s 2).board = flip (flip s.board (X,y)) (X,z) := by
  have he : (run s 1).pos = (X,z) := by
    change move s.pos (turn (s.board s.pos) s.dir) = _
    rw [hp,hd,h0,hz]
    cases c <;> rfl
  have hn : (X,z) ≠ (X,y) := by
    intro he
    have eq : z=y := congrArg Prod.snd he
    split at hz <;> omega
  have ha : (run s 2).dir = .west := by
    change turn (flip s.board s.pos (run s 1).pos) (turn (s.board s.pos) s.dir) = _
    rw [he,hp,hd,h0,flip_other _ hn,h1]
    cases c <;> rfl
  refine ⟨he,?_,ha,?_⟩
  · change move (run s 1).pos (run s 2).dir = _
    rw [he,ha]
    rfl
  · change flip (flip s.board s.pos) (run s 1).pos = _
    rw [hp,he]

private theorem west_pair {s : State} {X z j : Int} {a : Bool}
    (hp : s.pos = (X-1,z)) (hd : s.dir = .west) (h0 : s.board (X-1,z) = a)
    (hj : j = if a then z-1 else z+1) (hb : X-1 ≤ (run s 2).pos.1) :
    (run s 1).pos = (X-1,j) ∧ (run s 2).pos = (X,j) ∧
    (run s 2).dir = .east ∧
    (run s 2).board = flip (flip s.board (X-1,z)) (X-1,j) := by
  have he : (run s 1).pos = (X-1,j) := by
    change move s.pos (turn (s.board s.pos) s.dir) = _
    rw [hp,hd,h0,hj]
    cases a <;> rfl
  have ha : (run s 2).dir = .east := by
    have hh : (run s 2).pos = move (run s 1).pos (run s 2).dir := rfl
    rw [hh,he] at hb
    have hh' : (run s 2).dir = turn ((run s 1).board (run s 1).pos)
        (turn (s.board s.pos) s.dir) := rfl
    rw [hh',hp,h0,hd] at hb ⊢
    cases a <;> cases hu : (run s 1).board (run s 1).pos <;>
      simp only [hu,turn,Direction.right,Direction.left,move,Bool.false_eq_true,↓reduceIte] at hb ⊢ <;> omega
  refine ⟨he,?_,ha,?_⟩
  · change move (run s 1).pos (run s 2).dir = _
    rw [he,ha]
    simp [move]
  · change flip (flip s.board s.pos) (run s 1).pos = _
    rw [hp,he]

private def rectangle (b : Board) (X y z j : Int) : Board :=
  flip (flip (flip (flip b (X,y)) (X,z)) (X-1,z)) (X-1,j)

private theorem rect_right (b : Board) (X y z j u : Int) (h : y ≠ z) :
    rectangle b X y z j (X,u) =
      if u = y ∨ u = z then !b (X,u) else b (X,u) := by
  simp [rectangle,flip,show ¬ X = X-1 by omega]
  repeat' first | split | omega | rfl

private theorem rect_left (b : Board) (X y z j u : Int) (h : z ≠ j) :
    rectangle b X y z j (X-1,u) =
      if u = z ∨ u = j then !b (X-1,u) else b (X-1,u) := by
  simp [rectangle,flip,show ¬ X-1 = X by omega]
  repeat' first | split | omega | rfl

private theorem Band.block {s : State} {n : Nat} {X y z j : Int} {c a : Bool}
    (h : Band s n X) (hp : s.pos = (X,y)) (hd : s.dir = .east)
    (h0 : s.board (X,y) = c) (h1 : s.board (X,z) = c)
    (hz : z = if c then y+1 else y-1)
    (h2 : s.board (X-1,z) = a) (hj : j = if a then z-1 else z+1) :
    4 < n ∧ (run s 4).pos = (X,j) ∧ (run s 4).dir = .east ∧
    (run s 4).board = rectangle s.board X y z j := by
  obtain ⟨p1,p2,d2,b2⟩ := east_pair hp hd h0 h1 hz
  have h2' : (run s 2).board (X-1,z) = a := by
    rw [b2,flip_other _ (by simp; omega),flip_other _ (by simp; omega)]
    exact h2
  have h3 : (run s 3).pos.1 = X-1 := by
    change (move (run s 2).pos (turn ((run s 2).board (run s 2).pos) (run s 2).dir)).1 = _
    rw [p2,d2,h2']
    cases a <;> rfl
  have ht : 4 ≤ n := by
    have ha := h.arrive
    by_cases h4 : 4 ≤ n
    · exact h4
    have hs : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hs with hs | hs | hs | hs <;> rw [hs] at ha
    · rw [run_zero,hp] at ha; omega
    · rw [p1] at ha; omega
    · rw [p2] at ha; omega
    · omega
  obtain ⟨_,p4,d4,b4⟩ := west_pair p2 d2 h2' hj (h.left 4 ht)
  rw [← run_add,show 2+2=4 by rfl] at p4 d4 b4
  rw [b2] at b4
  refine ⟨?_,p4,d4,b4⟩
  have ha := h.arrive
  by_cases he : n = 4
  · rw [he,p4] at ha; omega
  · omega

/-- At the top of the return leg the original head cell is black, and
there is exactly one other black cell at or below it. No higher row of
either column has been touched. -/
private structure Back (s t : State) (X y : Int) (d : Nat) : Prop where
  pos : t.pos = (X,y)
  dir : t.dir = .east
  low : ∀ u, u ≤ y → (t.board (X,u) = true ↔ u = y ∨ u = y-1-2*d)
  high : ∀ u, y < u → t.board (X,u) = s.board (X,u)
  left : ∀ u, y < u → t.board (X-1,u) = s.board (X-1,u)

private theorem turnback {s : State} {n : Nat} {X y : Int}
    (h : Band s n X) (hp : s.pos = (X,y)) (hd : s.dir = .east)
    (hw : ∀ u, u ≤ y → s.board (X,u) = false) :
    ∃ d : Nat, 8*d+4 < n ∧ Back s (run s (8*d+4)) X y d := by
  induction n using Nat.strongRecOn generalizing s y with
  | ind n ih =>
    cases he : s.board (X-1,y-1) with
    | false =>
      obtain ⟨ht,hp',hd',hb⟩ := h.block hp hd (hw y (by omega)) (hw (y-1) (by omega))
        rfl he (j := y) (by simp)
      refine ⟨0,ht,hp',hd',?_,?_,?_⟩
      · intro u hu
        change (run s 4).board (X,u) = true ↔ _
        rw [hb,rect_right _ _ _ _ _ _ (by omega),hw u hu]
        simp
      · intro u hu
        change (run s 4).board (X,u) = _
        rw [hb,rect_right _ _ _ _ _ _ (by omega),ite_eq_right (by omega)]
      · intro u hu
        change (run s 4).board (X-1,u) = _
        rw [hb,rect_left _ _ _ _ _ _ (by omega),ite_eq_right (by omega)]
    | true =>
      obtain ⟨ht,hp',hd',hb⟩ := h.block hp hd (hw y (by omega)) (hw (y-1) (by omega))
        rfl he (j := y-2) (by simp; omega)
      have hw' : ∀ u, u ≤ y-2 → (run s 4).board (X,u) = false := by
        intro u hu
        rw [hb,rect_right _ _ _ _ _ _ (by omega),ite_eq_right (by omega),hw u (by omega)]
      have hb' := h.skip (k := 4) (by omega)
      obtain ⟨d,htd,back⟩ := ih (n-4) (by omega) hb' hp' hd' hw'
      let t := run (run s 4) (8*d+4)
      have h0 : t.board (X,y-2) = true := (back.low _ (by omega)).mpr (Or.inl rfl)
      have h1 : t.board (X,y-1) = true := by
        unfold t
        rw [back.high _ (by omega),hb,rect_right _ _ _ _ _ _ (by omega),
          ite_eq_left (by omega),hw _ (by omega)]
        rfl
      have h2 : t.board (X-1,y-1) = false := by
        unfold t
        rw [back.left _ (by omega),hb,rect_left _ _ _ _ _ _ (by omega),
          ite_eq_left (by omega),he]
        rfl
      have hband : Band t (n-4-(8*d+4)) X := hb'.skip (by omega)
      obtain ⟨hs,ps,ds,bs⟩ := hband.block back.pos back.dir h0 h1
        (by simp; omega) h2 (j := y) (by simp)
      have hrun : run s (8*(d+1)+4) = run t 4 := by
        unfold t
        rw [← run_add,← run_add]
        congr 1
        omega
      refine ⟨d+1,by omega,?_⟩
      rw [hrun]
      refine ⟨ps,ds,?_,?_,?_⟩
      · intro u hu
        rw [bs,rect_right _ _ _ _ _ _ (by omega)]
        by_cases hum : u ≤ y-2
        · have hh : t.board (X,u) = true ↔ u = y-2 ∨ u = y-2-1-2*d := back.low _ hum
          split
          · rename_i heq
            have htu := hh.mpr (Or.inl (by omega))
            rw [htu]
            simp
            omega
          · rw [hh]
            omega
        · unfold t
          have hrow : u = y ∨ u = y-1 := by omega
          rw [back.high u (by omega),hb,rect_right _ _ _ _ _ _ (by omega),hw u hu,
            ite_eq_left hrow]
          split <;> simp <;> omega
      · intro u hu
        rw [bs,rect_right _ _ _ _ _ _ (by omega),ite_eq_right (by omega)]
        unfold t
        rw [back.high _ (by omega),hb,rect_right _ _ _ _ _ _ (by omega),ite_eq_right (by omega)]
      · intro u hu
        rw [bs,rect_left _ _ _ _ _ _ (by omega),ite_eq_right (by omega)]
        unfold t
        rw [back.left _ (by omega),hb,rect_left _ _ _ _ _ _ (by omega),ite_eq_right (by omega)]

private theorem cap_pair {s : State} {X y : Int}
    (hp : s.pos = (X,y)) (hd : s.dir = .east)
    (h0 : s.board (X,y) = true) (h1 : s.board (X,y+1) = false) :
    (run s 1).pos = (X,y+1) ∧ (run s 2).pos = (X+1,y+1) ∧
    (run s 2).board = flip (flip s.board (X,y)) (X,y+1) := by
  have he : (run s 1).pos = (X,y+1) := by
    change move s.pos (turn (s.board s.pos) s.dir) = _
    rw [hp,hd,h0]
    rfl
  have ha : (run s 2).dir = .east := by
    change turn (flip s.board s.pos (run s 1).pos) (turn (s.board s.pos) s.dir) = _
    rw [he,hp,hd,h0,flip_other _ (by simp; omega),h1]
    rfl
  refine ⟨he,?_,?_⟩
  · change move (run s 1).pos (run s 2).dir = _
    rw [he,ha]
    rfl
  · change flip (flip s.board s.pos) (run s 1).pos = _
    rw [hp,he]

namespace Crossing

variable {s : State} {n : Nat} {X Y : Int}

/-- A shallow excursion is rigid, even when the western column was
arbitrary. Its depth parameter determines both duration and exact wake. -/
theorem shallow (h : Crossing s n X Y)
    (hl : ∀ k, k < n → X-1 ≤ (run s k).pos.1) :
    ∃ d : Nat, n = 8*d+6 ∧ Y = s.pos.2+1 ∧
      ∀ u, (run s n).board (X,u) = true ↔ u = Y ∨ u = Y-2-2*d := by
  have ha : Band s n X := by
    refine ⟨by rw [h.arrive],?_⟩
    intro i hi
    by_cases he : i = n
    · rw [he,h.arrive]
      omega
    exact hl i (by omega)
  let y := s.pos.2
  obtain ⟨d,ht,hb⟩ := turnback (y := y) ha
    (by rw [← h.start]) h.facing (fun u _ => h.white u)
  have h0 := (hb.low y (by omega)).mpr (Or.inl rfl)
  have h1 := (hb.high (y+1) (by omega)).trans (h.white (y+1))
  obtain ⟨p1,p2,b2⟩ := cap_pair hb.pos hb.dir h0 h1
  rw [← run_add] at p1 p2 b2
  have he : n = 8*d+6 := by
    by_cases hn : n ≤ 8*d+5
    · have hx := h.arrive
      rw [show n = 8*d+4+1 by omega,p1] at hx
      simp at hx
      omega
    by_cases hn' : 8*d+6 < n
    · have hx := h.first (8*d+4+2) (by omega)
      rw [p2] at hx
      omega
    omega
  rw [show 8*d+4+2=n by omega] at p2 b2
  have hy : Y = y+1 := congrArg Prod.snd (h.arrive.symm.trans p2)
  refine ⟨d,he,hy,?_⟩
  intro u
  rw [b2]
  by_cases hu : u = y+1
  · subst u
    rw [flip_same,flip_other _ (by simp; omega),h1]
    simp [hy]
  rw [flip_other _ (by simp [hu])]
  by_cases hu' : u = y
  · subst u
    rw [flip_same,h0]
    simp
    omega
  rw [flip_other _ (by simp [hu'])]
  by_cases ht' : u ≤ y
  · rw [hb.low _ ht']
    omega
  · rw [hb.high _ (by omega),h.white]
    simp
    omega

theorem shallow_attempts (h : Crossing s n X Y)
    (hl : ∀ k, k < n → X-1 ≤ (run s k).pos.1) :
    4*attempts s n X = n+2 := by
  obtain ⟨d,he,_,hc⟩ := h.shallow hl
  have hn : [Y,Y-2-2*(d:Int)].Nodup := by simp; omega
  have hw : Covers (run s n).board X [Y,Y-2-2*(d:Int)] := by
    intro u hu
    simpa using (hc u).mp hu
  have hm := h.moment hn hw
  have h1 : (run s n).board (X,Y) = true := (hc _).mpr (Or.inl rfl)
  have h2 : (run s n).board (X,Y-2-2*(d:Int)) = true := (hc _).mpr (Or.inr rfl)
  have hp : (Y-2-2*(d:Int)-Y)%2 = 0 := by omega
  simp [residue,signed,h1,h2,hp] at hm
  omega

end Crossing
end LangtonsAnt.FrontFlux
