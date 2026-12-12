import StripPalette

/-!
# A retreat of depth three in every four successive records

An eastward record with no such retreat leaves one of two palettes
at its exit. From either palette, the next record either leaves the
three-column slab or occurs after exactly six or ten steps. A ten-step
crossing prevents another narrow one. Consequently even three narrow
crossings in succession force an exact six-then-ten suffix.
-/

namespace LangtonsAnt.StripTile

private def drive : Nat → Tile → Option (Nat × Tile)
  | 0, _ => none
  | f+1, t =>
    if t.x < -2 ∨ 0 < t.x then some (0,t)
    else if t.y < -1 ∨ 1 < t.y then none
    else (drive f (play 1 t)).map (fun p => (p.1+1,p.2))

private theorem drive_sound {s : State} {X Y : Int} {n f k : Nat} {t z : Tile}
    (h : Matches 1 X Y s t)
    (hb : ∀ i, i < n → X-2 ≤ (run s i).pos.1 ∧ (run s i).pos.1 ≤ X)
    (hx : (run s n).pos.1 = X+1) (hc : drive f t = some (k,z)) :
    k = n ∧ Matches 1 X Y (run s n) z := by
  induction f generalizing s n t k with
  | zero => contradiction
  | succ f ih =>
    have ht := h.x
    rw [drive] at hc
    split at hc
    · rename_i he
      have hn : n = 0 := by
        by_cases h0 : n = 0
        · exact h0
        have hi := hb 0 (by omega)
        rw [run_zero] at hi
        omega
      cases Option.some.inj hc
      subst n
      exact ⟨rfl,h⟩
    rename_i hx'
    split at hc
    · contradiction
    rename_i hy'
    have hm := h.play (Or.inr rfl) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
    have hn : 0 < n := by
      by_cases h0 : n = 0
      · rw [h0,run_zero] at hx; omega
      omega
    obtain ⟨⟨j,w⟩,hd,he⟩ := Option.map_eq_some_iff.mp hc
    dsimp only at he
    cases he
    have hs : run (step s) (n-1) = run s n := by
      change run (run s 1) _ = _
      rw [← run_add,show 1+(n-1)=n by omega]
    have hb' (i) (hi : i < n-1) :
        X-2 ≤ (run (step s) i).pos.1 ∧ (run (step s) i).pos.1 ≤ X := by
      have := hb (1+i) (by omega)
      rw [run_add] at this
      exact this
    obtain ⟨hj,hw⟩ := ih hm hb' (by rw [hs,hx]) hd
    rw [hs] at hw
    exact ⟨by omega,hw⟩

private def agrees (t : Tile) : Bool :=
  !color 1 t (-1) (-1) && (color 1 t (-1) 1 ^^ color 1 t (-1) 0)

private def checkDrive (t : Tile) : Bool :=
  if agrees t then
    match drive 15 t with
    | none => false
    | some (k,z) =>
      if z.x = 1 then
        let c := color 1 t (-1) 0
        decide (z.y = 1 ∧ k = (if c then 10 else 6) ∧
          color 1 z 0 1 = true ∧ color 1 z (-1) 1 = (!c) ∧
          (c = true → color 1 t (-2) 0 = true))
      else true
  else true

private theorem table : ∀ m : Fin 64,
    checkDrive ⟨0,0,.east,m.val⟩ = true := by
  decide +kernel

theorem fast {s : State} {X Z : Int} {n : Nat}
    (h : FrontFlux.Crossing s n X Z)
    (hb : ∀ i, i < n → X-2 ≤ (run s i).pos.1)
    (ha : s.board (X-1,s.pos.2-1) = false)
    (hp : s.board (X-1,s.pos.2+1) = !s.board (X-1,s.pos.2)) :
    Z = s.pos.2+1 ∧ n = (if s.board (X-1,s.pos.2) then 10 else 6) ∧
    (run s n).board (X,Z) = true ∧ (run s n).board (X-1,Z) = (!s.board (X-1,s.pos.2)) ∧
    (s.board (X-1,s.pos.2) = true → s.board (X-2,s.pos.2) = true) := by
  obtain ⟨m,hm⟩ := encode (s := s) (hi := 1) (X := X) (Y := s.pos.2) (x := 0) (y := 0)
    (Or.inr rfl) (by rw [h.start,Int.add_zero]) (by omega) h.facing (fun _ => h.white)
  let t : Tile := ⟨0,0,.east,m.val⟩
  have hi : s.board (X-1,s.pos.2) = color 1 t (-1) 0 := by
    simpa only [Int.add_zero,Int.sub_eq_add_neg] using
      hm.board (-1) 0 (by omega) (by omega) (by omega) (by omega)
  have hw : s.board (X-2,s.pos.2) = color 1 t (-2) 0 := by
    simpa only [Int.add_zero,Int.sub_eq_add_neg] using
      hm.board (-2) 0 (by omega) (by omega) (by omega) (by omega)
  have h₁ : s.board (X-1,s.pos.2-1) = color 1 t (-1) (-1) := by
    simpa only [Int.sub_eq_add_neg] using
      hm.board (-1) (-1) (by omega) (by omega) (by omega) (by omega)
  have h₂ : s.board (X-1,s.pos.2+1) = color 1 t (-1) 1 := by
    simpa only [Int.sub_eq_add_neg] using
      hm.board (-1) 1 (by omega) (by omega) (by omega) (by omega)
  have he : agrees t = true := by
    rw [agrees,← h₁,← h₂,← hi,ha,hp]
    cases s.board (X-1,s.pos.2) <;> rfl
  have hc : checkDrive t = true := table m
  rw [checkDrive,ite_eq_left he] at hc
  cases hd : drive 15 t with
  | none => rw [hd] at hc; contradiction
  | some p =>
    obtain ⟨k,z⟩ := p
    have hx : (run s n).pos.1 = X+1 := by rw [h.arrive]
    obtain ⟨hk,hz⟩ := drive_sound hm (fun i hi' => ⟨hb i hi',h.first i hi'⟩) hx hd
    have hx' : z.x = 1 := by have := hz.x; omega
    rw [hd] at hc
    simp only [hx',↓reduceIte,decide_eq_true_eq] at hc
    obtain ⟨hy,hk',hb',hw',hp'⟩ := hc
    have he' : Z = s.pos.2+1 := by
      have := hz.y
      rw [h.arrive] at this
      omega
    rw [he',hi,hw]
    have c₁ := hz.board 0 1 (by omega) (by omega) (by omega) (by omega)
    have c₂ := hz.board (-1) 1 (by omega) (by omega) (by omega) (by omega)
    rw [Int.add_zero] at c₁
    refine ⟨rfl,hk.symm.trans hk',c₁.trans hb',?_,hp'⟩
    rw [Int.sub_eq_add_neg]
    exact c₂.trans hw'

end LangtonsAnt.StripTile

namespace LangtonsAnt.FrontFlux

/-- The entire gap before the next record remains at depth at most two. -/
def Narrow (s : State) (n : Nat) (X : Int) : Prop :=
  ∀ k, k < n → X-2 ≤ (run s k).pos.1

namespace Crossing

variable {s : State} {n m p q : Nat} {X Y Z W V : Int}

theorem narrow_succ (h : Crossing s n X Y)
    (h' : Crossing (run s n) m (X+1) Z)
    (hn : Narrow s n X) (hm : Narrow (run s n) m (X+1)) :
    Z = Y+1 ∧ m = (if (run s n).board (X,Y) then 10 else 6) ∧
    (run (run s n) m).board (X+1,Z) = true ∧
    (run (run s n) m).board (X,Z) = (!(run s n).board (X,Y)) ∧
    ((run s n).board (X,Y) = true → (run s n).board (X-1,Y) = true) := by
  obtain ⟨ha,hb⟩ := h.narrow_palette hn
  have he := StripTile.fast h' hm
  rw [h.arrive,show X+1-1=X by omega,show X+1-2=X-1 by omega] at he
  exact he ha hb

/-- Three narrow gaps force a white-centered first exit, followed by
two black-centered exits six and ten steps apart from their predecessors. -/
theorem narrow_triple (h : Crossing s n X Y)
    (h' : Crossing (run s n) m (X+1) Z)
    (h'' : Crossing (run (run s n) m) p (X+1+1) W)
    (hn : Narrow s n X) (hm : Narrow (run s n) m (X+1))
    (hp : Narrow (run (run s n) m) p (X+1+1)) :
    (run s n).board (X,Y) = false ∧ m = 6 ∧ p = 10 ∧ Z = Y+1 ∧ W = Z+1 := by
  obtain ⟨hz,hm',hc,hd,_⟩ := h.narrow_succ h' hn hm
  obtain ⟨hw,hp',_,_,hb⟩ := h'.narrow_succ h'' hm hp
  have ha := hb hc
  rw [show X+1-1=X by omega,hd] at ha
  have he : (run s n).board (X,Y) = false := by simpa using ha
  rw [he] at hm'
  rw [hc] at hp'
  exact ⟨he,hm',hp',hz,hw⟩

/-- Among four consecutive fresh east-record gaps, at least one
visits a column at least three units west of its own starting frontier. -/
theorem fourth_retreat (h : Crossing s n X Y)
    (h' : Crossing (run s n) m (X+1) Z)
    (h'' : Crossing (run (run s n) m) p (X+1+1) W)
    (h''' : Crossing (run (run (run s n) m) p) q (X+1+1+1) V) :
    ¬ Narrow s n X ∨ ¬ Narrow (run s n) m (X+1) ∨
    ¬ Narrow (run (run s n) m) p (X+1+1) ∨
    ¬ Narrow (run (run (run s n) m) p) q (X+1+1+1) := by
  by_cases hn : Narrow s n X
  · right
    by_cases hm : Narrow (run s n) m (X+1)
    · right
      by_cases hp : Narrow (run (run s n) m) p (X+1+1)
      · right
        intro hq
        have ha := h.narrow_triple h' h'' hn hm hp
        have hb := h'.narrow_triple h'' h''' hm hp hq
        omega
      exact Or.inl hp
    exact Or.inl hm
  exact Or.inl hn

end Crossing
end LangtonsAnt.FrontFlux
