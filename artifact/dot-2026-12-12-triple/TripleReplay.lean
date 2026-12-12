import TripleTable

/-! Replay a checked aperture on the infinite board. The bitset contains
a few unused columns to reuse the existing injectivity and flip lemmas.
The guard is required only at realized positions. -/
namespace LangtonsAnt.Oblique.Triple
open WhiteBarrier

variable {X Y : Int} {o : Bool} {s : State} {good : Nat → Bool}

def Fits (o : Bool) (X Y : Int) (s : State) :=
  X-1 ≤ s.pos.1 → fits o (s.pos.1 - X) (weight s.pos - Y)

def Live (o : Bool) (X Y : Int) (good : Nat → Bool) (s : State) :=
  ∃ b, Agree 15 X Y s.board b ∧
    (if s.pos.1 < X then good b = true else
      ∃ fuel, scan o good fuel b (s.pos.1-X) (weight s.pos-Y) s.dir = true)

theorem bound (h : Live o X Y good s) (hf : Fits o X Y s) : s.pos.1 < X+9 := by
  by_cases hl : s.pos.1 < X
  · omega
  obtain ⟨b,_,hb⟩ := h
  rw [ite_eq_right hl] at hb
  obtain ⟨f,hc⟩ := hb
  cases f with
  | zero => contradiction
  | succ f =>
    rw [scan,ite_eq_right (fun h => h (hf (by omega))),ite_eq_right (by omega)] at hc
    split at hc
    · contradiction
    · omega

theorem propagate (hc : Safe o good) (hr : Live o X Y good s)
    (hy : Fits o X Y s) (hy' : Fits o X Y (step s))
    (ha : (Y+1)%2 = axisParity (step s)) : Live o X Y good (step s) := by
  have hx := bound hr hy
  obtain ⟨b,hb,hr⟩ := hr
  by_cases hl : s.pos.1 < X
  · rw [ite_eq_left hl] at hr
    refine ⟨b,agree_left hb hl,?_⟩
    split
    · exact hr
    next hn =>
      have he : (step s).dir = .east ∧ (step s).pos.1 = X := by
        simp only [step,move_x] at hn ⊢
        cases hd : turn (s.board s.pos) s.dir <;>
          rw [hd] at hn <;> simp [dx] at hn ⊢ <;> omega
      rw [he.1,he.2,Int.sub_self]
      apply hc.2 b hr
      unfold axisParity at ha
      rw [he.1] at ha
      have hx₁ : (step s).pos.1 = s.pos.1 + 1 := by
        change (move s.pos (step s).dir).1 = _
        rw [he.1]; rfl
      have hy₁ : weight (step s).pos = weight s.pos+1 := by
        change weight (move s.pos (step s).dir) = _
        rw [move_y,he.1]; rfl
      have h₀ := hy (by omega)
      have h₁ := hy' (by omega)
      unfold fits at h₀ h₁
      cases o <;> simp only [pivot,launches,Direction.horizontal,↓reduceIte,
        Bool.false_eq_true,List.mem_cons,List.not_mem_nil,or_false] at ha h₀ h₁ ⊢ <;> omega
  · rw [ite_eq_right hl] at hr
    have hh := hy (by omega)
    obtain ⟨fuel,hcheck⟩ := hr
    have hw : InWindow 15 X Y s.pos := by
      unfold InWindow
      unfold fits pivot at hh
      split at hh <;> omega
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      rw [scan,ite_eq_right (fun h => h hh),ite_eq_right (by omega),
        ite_eq_right (by omega)] at hcheck
      let c := b ^^^ 2 ^ idx (s.pos.1-X) (weight s.pos-Y)
      have hn : scan o good fuel c ((step s).pos.1-X) (weight (step s).pos-Y)
          (step s).dir = true := by
        simp only [c,step,move_x,move_y,hb s.pos hw]
        rw [show ∀ a b c : Int, a+b-c=a-c+b from by intros; omega]
        rw [show ∀ a b c : Int, a+b-c=a-c+b from by intros; omega]
        exact hcheck
      refine ⟨c,agree_flip (by decide) hb hw,?_⟩
      split
      next he =>
        have hx₁ : X-1 ≤ (step s).pos.1 := by
          simp only [step,move_x]
          cases h : turn (s.board s.pos) s.dir <;> simp [dx] <;> omega
        cases fuel with
        | zero => contradiction
        | succ f =>
          rw [scan,ite_eq_right (fun h => h (hy' hx₁)),ite_eq_left (by omega)] at hn
          exact hn
      · exact ⟨fuel,hn⟩

theorem confined (h0 : s.pos.1 < X) (hw : ∀ p : Point, X ≤ p.1 → s.board p = o)
    (ha : (Y+1)%2 = axisParity s) (hf : ∀ t, Fits o X Y (run s t)) :
    ∀ t, (run s t).pos.1 < X+9 := by
  obtain ⟨g,hg⟩ := certified o
  intro t
  apply bound (good := g) _ (hf t)
  induction t with
  | zero =>
    rw [run_zero]
    refine ⟨first o,?_,by rw [ite_eq_left h0]; exact hg.1⟩
    intro p hp
    rw [hw p hp.1]
    cases o with
    | false => simp [first]
    | true =>
      rw [first,ite_eq_left rfl,Nat.testBit_two_pow_sub_one]
      unfold InWindow at hp
      unfold idx
      exact (decide_eq_true (by omega)).symm
  | succ t ih =>
    exact propagate hg ih (hf t) (hf (t+1)) (ha.trans (axisParity_run s (t+1)).symm)

end LangtonsAnt.Oblique.Triple
