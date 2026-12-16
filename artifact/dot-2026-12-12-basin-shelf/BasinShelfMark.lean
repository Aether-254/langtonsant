import BasinShelfCut

/-!
# The actual first turn fixes the finite-prefix checkerboard tag

The next pose of the first query cannot be the terminal pose at
X+12 or farther east. Thus the two excluded neighbors are needed
only in the query prefix, never at the terminal time or later.
-/
namespace LangtonsAnt.Basin.Cone.Shelf
open Grid

variable {s : State} {N : Nat} {X y : Int} {q : Bool}

theorem first (hp : Sample s N q X y) (hs : s.pos.1<X) (hc : Clear s X) :
    ∃ t, 0<t ∧ t<N ∧ (run s t).pos=(X,sign q y) ∧
      (run s t).board (run s t).pos=false := by
  obtain ⟨i,hi,he⟩ := hp
  obtain ⟨t,ht,hp,hm⟩ := Spray.first_time (fun k => (run s k).pos=(X,sign q y)) he
  have hz : t≠0 := by intro h;rw [h,run_zero] at hp;rw [hp] at hs;exact Int.lt_irrefl _ hs
  have hf : Ripple.Fibre.Fresh s t := fun j hj he => hm j hj (he.trans hp)
  refine ⟨t,by omega,by omega,hp,?_⟩
  change readColor s t=false
  rw [Oblique.Clock.Ink.First.ink hf]
  exact hc _ (by rw [hp];exact Int.le_refl _)

theorem corner (hp : Sample s N q X y) (hs : s.pos.1<X) (hc : Clear s X)
    (he : X+12≤(run s N).pos.1)
    (h : (¬Sample s N q X (y-1) ∧ ¬Sample s N q (X-1) y) ∨
         (¬Sample s N q X (y+1) ∧ ¬Sample s N q (X+1) y)) : Mark s q X y := by
  obtain ⟨t,ht,hn,ha,hw⟩ := first hp hs hc
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
  let d := (run s (i+1)).dir
  have hin : move (run s i).pos d=(X,sign q y) := ha
  have hout : (run s (i+1+1)).pos=move (X,sign q y) d.right := by
    change move (run s (i+1)).pos (turn ((run s (i+1)).board (run s (i+1)).pos) d)=_
    rw [hw,ha];rfl
  have hh : (X+sign q y+(if d.horizontal then 1 else 0))%2=axisParity s := by
    have := axisParity_run s (i+1)
    rw [axisParity,ha] at this
    exact this
  have hh' : i+1+1<N := by
    by_cases h₀ : i+1+1=N
    · rw [←h₀,hout] at he
      cases hd : d.right <;> simp [hd,move] at he <;> omega
    omega
  have hp' (a b : Int) (h : ¬Sample s N q a b) :
      (run s i).pos≠(a,sign q b) ∧ (run s (i+1+1)).pos≠(a,sign q b) :=
    ⟨fun e => h ⟨i,by omega,e⟩,fun e => h ⟨i+1+1,hh',e⟩⟩
  rcases h with ⟨hv,hu⟩|⟨hv,hu⟩ <;>
    have h₁ := hp' _ _ hv <;> have h₂ := hp' _ _ hu <;>
    rw [hout] at h₁ h₂ <;>
    cases q <;> cases hd : d <;>
      simp [hd,Mark,sign,Direction.horizontal,Direction.right,move,Prod.ext_iff] at h₁ h₂ hh hin ⊢ <;>
      omega

theorem mark (hp : Sample s N q X y) (hs : s.pos.1<X) (hc : Clear s X)
    (he : X+12≤(run s N).pos.1) (hv : ¬Sample s N q X (y-1))
    (hu : ¬Sample s N q (X-1) y) : Mark s q X y :=
  corner hp hs hc he (.inl ⟨hv,hu⟩)

theorem Narrow.edge (ht : Narrow s N X) (hs : s.pos.1<X) (hc : Clear s X)
    (he : X+12≤(run s N).pos.1) (hy : Sample s N q X y)
    (hm : ∀ c, Sample s N q X c → y≤c)
    (hw : ∀ c, Sample s N q (X-1) c → y+3≤c) :
    EdgeAt s N q X (base 8 q y) := by
  have h := mark hy hs hc he (fun hu => by have := hm _ hu;omega)
    (fun hu => by have := hw _ hu;omega)
  refine ⟨hs,hc,?_,?_,?_⟩
  · cases q <;> simp [base,Mark,tag,sign] at h ⊢ <;> omega
  · intro v hv
    have hv' : Sample s N q X (sign q v) := by rwa [Sample,sign_twice]
    have := hm _ hv'
    have := ht.signed hy hv'
    cases q <;> simp only [base,sign,Bool.false_eq_true,↓reduceIte] at * <;> omega
  · intro v hv
    have hv' : Sample s N q (X-1) (sign q v) := by rwa [Sample,sign_twice]
    have h₁ := hw _ hv'
    cases q <;> simp [base,sign,gate] at h₁ ⊢ <;> omega

end LangtonsAnt.Basin.Cone.Shelf
