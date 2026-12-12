import StripFiveBarrier
import StripFiveBound

/-!
# Vertical spread and time versus initially marked rows

A strip may contain black cells in arbitrarily many columns outside
the five of interest. Only the number of initially marked rows within
these columns matters.
-/

namespace LangtonsAnt.StripFive.Support
open StripRow (view view_run point signed tint)

def Cover (p : Bool) (X : Int) (s : State) (rows : List Int) : Prop :=
  ∀ x y, X≤x → x≤X+4 → s.board (x,y)≠p → y∈rows

def count (Y : Int) (rows : List Int) : Nat :=
  (rows.filter (fun y => decide (Y≤y))).length

variable {X Y : Int} {s : State} {p : Bool} {rows : List Int} {n : Nat}

theorem count_mono (Y : Int) (rows : List Int) :
    count (Y+4) rows ≤ count Y rows := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons y l ih =>
    unfold count at *
    simp only [List.filter_cons,decide_eq_true_eq]
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem count_drops {y : Int} (hm : y∈rows) (h₀ : Y≤y) (h₁ : y<Y+4) :
    count (Y+4) rows < count Y rows := by
  induction rows with
  | nil => contradiction
  | cons z l ih =>
    have hh := count_mono Y l
    have h : z=y ∨ count (Y+4) l < count Y l := by
      rcases List.mem_cons.mp hm with he|he
      · exact Or.inl he.symm
      · exact Or.inr (ih he)
    unfold count at *
    simp only [List.filter_cons,decide_eq_true_eq]
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem count_split (y : Int) (rows : List Int) :
    count (y+1) rows + count (1-y) (rows.map Neg.neg) ≤ rows.length := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons z l ih =>
    unfold count at *
    simp only [List.map_cons,List.filter_cons,decide_eq_true_eq,List.length_cons]
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem Cover.reflect (hc : Cover false X s rows) :
    Cover true X (view true true s) (rows.map Neg.neg) := by
  intro x y h₀ h₁ he
  have h : s.board (x,-y)≠false := by
    simpa [view,point,signed,tint] using he
  exact List.mem_map.mpr ⟨-y,hc _ _ h₀ h₁ h,by simp⟩

theorem upper (hb : Band X s n) (hc : Cover p X s rows)
    (hy : s.pos.2<Y) {M : Nat} (hm : count Y rows ≤ M) :
    ∀ i, i≤n → (run s i).pos.2<Y+4*(M:Int)+4 := by
  induction M generalizing Y with
  | zero =>
    simp only [Int.natCast_zero,Int.mul_zero,Int.add_zero]
    apply Barrier.four (p:=p) hb hy
    intro x y h₀ h₁ h₂ h₃
    by_cases h : s.board (x,y)=p
    · exact h
    have := count_drops (hc _ _ h₀ h₁ h) h₂ h₃
    omega
  | succ M ih =>
    by_cases ht : count (Y+4) rows ≤ M
    · intro i hi
      have := ih (Y:=Y+4) (by omega) ht i hi
      omega
    have hs : ∀ x y, X≤x → x≤X+4 → Y≤y → y<Y+4 → s.board (x,y)=p := by
      intro x y h₀ h₁ h₂ h₃
      by_cases h : s.board (x,y)=p
      · exact h
      have := count_drops (hc _ _ h₀ h₁ h) h₂ h₃
      omega
    intro i hi
    have := Barrier.four hb hy hs i hi
    omega

/-- Black cells on the initial row cost nothing. -/
theorem spread (hb : Band X s n) (hc : Cover false X s (s.pos.2::rows)) :
    ∃ B : Int, ∀ i, i≤n → B≤(run s i).pos.2 ∧ (run s i).pos.2<B+↑(4*rows.length+9) := by
  let lo := count (1-s.pos.2) (rows.map Neg.neg)
  let hi := count (s.pos.2+1) rows
  have hs : hi + lo ≤ rows.length := count_split _ _
  have hu := upper (Y:=s.pos.2+1) (M:=hi) hb hc (by omega)
    (by simp [hi,count,List.filter_cons]; split <;> omega)
  have hl := upper (Y:=1-s.pos.2) (M:=lo) hb.flipY hc.reflect
    (by change -s.pos.2<1-s.pos.2; omega) (by simp [lo,count,List.filter_cons]; split <;> omega)
  refine ⟨s.pos.2-4*(lo:Int)-4,?_⟩
  intro i h
  have h₀ := hl i h
  rw [view_run] at h₀
  change -(run s i).pos.2<1-s.pos.2+4*(lo:Int)+4 at h₀
  have h₁ := hu i h
  omega

end LangtonsAnt.StripFive.Support
