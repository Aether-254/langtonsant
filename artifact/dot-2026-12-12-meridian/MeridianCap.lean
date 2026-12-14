import ObliqueTube

/-!
# Singly visited top sites for an arbitrary positive normal

This local argument is independent of the angle and width certificates.
In the last min(a,b) ranks counted from a supporting plane, east and
north neighbours cannot occur. At each initially white site not occupied
at time zero, entry is therefore uniquely eastward and the read is white.
-/
namespace LangtonsAnt.Oblique.Meridian

variable {s : State} {i j t : Nat} {a b : Nat} {U : Int} {p q : Point}

def Fresh (s : State) (p : Point) : Prop :=
  s.pos≠p ∧ s.board p=false

def Capped (s : State) (a b : Nat) (U : Int) : Prop :=
  ∀ i, linear a b (run s i).pos ≤ U

def Top (a b : Nat) (U : Int) (p : Point) : Prop :=
  U < linear a b p + a ∧ U < linear a b p + b

@[simp] theorem lin_east (a b : Nat) (p : Point) :
    linear a b (move p .east) = linear a b p + a := by
  simp only [move, linear, Int.mul_add, Int.mul_one]
  omega

@[simp] theorem lin_north (a b : Nat) (p : Point) :
    linear a b (move p .north) = linear a b p + b := by
  simp only [move, linear, Int.mul_add, Int.mul_one]
  omega

@[simp] theorem lin_west (a b : Nat) (p : Point) :
    linear a b (move p .west) = linear a b p - a := by
  simp only [move, linear, Int.mul_sub, Int.mul_one]
  omega

@[simp] theorem lin_south (a b : Nat) (p : Point) :
    linear a b (move p .south) = linear a b p - b := by
  simp only [move, linear, Int.mul_sub, Int.mul_one]
  omega

theorem arrive (s : State) (t : Nat) :
    (run s (t+1)).pos=move (run s t).pos (run s (t+1)).dir := rfl

theorem depart (s : State) (t : Nat) :
    (run s (t+1)).dir=turn (readColor s t) (run s t).dir := rfl

theorem before {black : Bool} (h : (run s t).board p ≠ black) (h₀ : s.board p=black) :
    ∃ i, i<t ∧ (run s i).pos=p ∧ readColor s i=black := by
  induction t with
  | zero => exact (h h₀).elim
  | succ t ih =>
    by_cases he : (run s t).board p = black
    · have hp : (run s t).pos=p := by
        apply Classical.byContradiction
        intro hn
        change flip _ (run s t).pos p ≠ black at h
        rw [flip_other _ (Ne.symm hn),he] at h
        exact h rfl
      exact ⟨t,by omega,hp,by unfold readColor; rw [hp,he]⟩
    obtain ⟨i,hi,hy,hz⟩ := ih he
    exact ⟨i,by omega,hy,hz⟩

theorem Top.entry (hp : Top a b U p) (h : Capped s a b U) (h₀ : s.pos ≠ p)
    (ht : (run s t).pos=p) :
    ((run s t).dir=.east ∧ readColor s t=false) ∨
      ((run s t).dir=.north ∧ readColor s t=true) := by
  cases t with
  | zero => exact (h₀ ht).elim
  | succ t =>
    have hi := h t
    have ho := h (t+1+1)
    rw [arrive s (t+1),depart s (t+1),ht] at ho
    rw [arrive] at ht
    unfold Top at hp
    rw [←ht] at hp ho
    cases hd : (run s (t+1)).dir <;> cases hc : readColor s (t+1) <;>
      simp only [hd,hc,turn,Direction.left,Direction.right,ite_true,Bool.false_eq_true,
        ite_false,lin_north,lin_south,lin_east,lin_west] at hp ho <;>
      first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩ | omega

theorem Top.white (hp : Top a b U p) (h : Capped s a b U) (hf : Fresh s p)
    (ht : (run s t).pos=p) : (run s t).dir=.east ∧ readColor s t=false := by
  rcases hp.entry h hf.1 ht with hy | ⟨hd,hc⟩
  · exact hy
  unfold readColor at hc
  rw [ht] at hc
  obtain ⟨i,_,hi,hw⟩ := before (by rw [hc];decide : (run s t).board p≠false) hf.2
  have hx := same_cell_same_axis s (hi.trans ht.symm)
  rcases hp.entry h hf.1 hi with ⟨he,_⟩ | ⟨_,hh⟩
  · rw [he,hd] at hx
    contradiction
  · rw [hw] at hh
    contradiction

theorem Top.once (hp : Top a b U p) (h : Capped s a b U) (hf : Fresh s p)
    (hi : (run s i).pos=p) (hj : (run s j).pos=p) : i=j := by
  have hfirst : ∀ t, (run s t).board p=false → ∀ u, u<t → (run s u).pos≠p := by
    intro t
    induction t with
    | zero => intro _ _ _;omega
    | succ t ih =>
      intro hw u hu
      change flip _ (run s t).pos p=false at hw
      have he : (run s t).pos≠p := by
        intro he
        have hc := (hp.white h hf he).2
        unfold readColor at hc
        rw [←he,flip_same,hc] at hw
        contradiction
      by_cases hh : u=t
      · rwa [hh]
      rw [flip_other _ (Ne.symm he)] at hw
      exact ih hw u (by omega)
  have hci := (hp.white h hf hi).2
  have hcj := (hp.white h hf hj).2
  unfold readColor at hci hcj
  rw [hi] at hci
  rw [hj] at hcj
  rcases Nat.lt_trichotomy i j with hlt | he | hgt
  · exact (hfirst j hcj i hlt hi).elim
  · exact he
  · exact (hfirst i hci j hgt hj).elim

#print axioms Top.white
#print axioms Top.once
end LangtonsAnt.Oblique.Meridian
