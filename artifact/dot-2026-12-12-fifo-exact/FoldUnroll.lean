import FoldAccount

/-!
# Unfolding a successful input into one exact eastern tile

In the invariant, t is elapsed time since the current left launch, k
is the duration still in the queue, and n is the remaining pair count.
The budget P=t+k+2n forces the final matching pose to occur at P, not
just at an unspecified later time. Each reset occurs at the first west
exit of its true launch, so the seed is a computable function of the
supplied list.
-/

namespace LangtonsAnt.FreshPieces.Fold

variable {s : State} {v : Point} {t k P n : Nat} {q : List Ticket}
  {o : Int} {b : Board} {l : List Int}

theorem Account.unroll (hm : 0<v.1) (h : Account s v o t q k)
    (hx : 0≤(run s t).pos.1 ∧ (run s t).pos.1<v.1)
    (hd : (run s t).dir.horizontal=true)
    (hb : agrees v.1 b (run s t)) (hn : t+k+2*n=P)
    (hu : walker v n (frame (run s t) b) o q l=true) :
    EasternTile (rebuild P s l) 0 P v := by
  induction n generalizing t s k q o b l with
  | zero => simp only [walker,Bool.false_eq_true] at hu
  | succ n ih =>
    have hx' : 0≤(run s (t+1)).pos.1 ∧ (run s (t+1)).pos.1<v.1 := by
      rw [same_column hd];exact hx
    have h' := (h.tick hx).tick hx'
    obtain ⟨hw,he⟩ := move_limits hx'
    obtain ⟨b',hp,hb'⟩ := hb.pair hx hd
    rw [walker.eq_def] at hu
    dsimp only at hu
    rw [hp] at hu
    by_cases h₁ : (run s (t+2)).pos.1<0
    · obtain ⟨hwest,hd'⟩ := hw h₁
      cases l with
      | nil => simp only [frame,h₁,ite_true,Bool.false_eq_true] at hu
      | cons y ys =>
        simp only [frame,h₁,ite_true] at hu
        rw [rebuild,returned_at (by omega : t+2≤P) h₁ h'.inside]
        apply ih (h'.reload hwest hd' y)
          (show 0≤(0:Int) ∧ (0:Int)<v.1 from ⟨Int.le_refl _,hm⟩) rfl
          (b:=b') _ (by omega) hu
        exact hb'
    have hnn := Int.le_of_not_gt h₁
    by_cases h₂ : (run s (t+2)).pos.1<v.1
    · have hd' : (run s (t+2)).dir.horizontal=true := by
        rw [change_axis,change_axis,hd];rfl
      simp only [frame,h₁,ite_false,h₂,ite_true] at hu
      exact ih h' ⟨hnn,h₂⟩ hd' hb' (by omega) hu
    obtain ⟨hr,hdir⟩ := he (Int.le_of_not_gt h₂)
    cases q with
    | nil =>
      simp only [frame,h₁,h₂,ite_false] at hu
      obtain ⟨hy,hn₀,rfl⟩ := of_decide_eq_true hu
      obtain ⟨hk,ht⟩ := h'.close (Prod.ext hr hy) hdir
      rw [rebuild]
      rwa [show t+2=P by omega] at ht
    | cons yz qs =>
      obtain ⟨y,z⟩ := yz
      simp only [frame,h₁,h₂,ite_false,Bool.and_eq_true] at hu
      obtain ⟨hy,hu⟩ := hu
      obtain ⟨r,k',hk,hg,hpos,hdir',h''⟩ := h'.replay hm (Prod.ext hr (of_decide_eq_true hy)) hdir
      refine ih h'' ?_ ?_ (hb'.gap hg) (by omega) ?_
      · rw [hpos];simp only;omega
      · rw [hdir'];rfl
      · simpa only [frame,hpos,hdir'] using hu

theorem test_tile (ht : test v P l=true) : EasternTile (seed P l) 0 P v := by
  rw [test,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨hm,hp⟩,hw⟩ := ht
  let b₀ : Board := fun _ => false
  have h : Account (launch b₀ 0) v 0 0 [] 0 :=
    ⟨rfl,rfl,by omega,.nil (fun _ _ => rfl)⟩
  exact h.unroll (n:=P/2) (b:=b₀) hm ⟨Int.le_refl _,hm⟩ rfl (fun _ _ => rfl) (by omega) hw

theorem test_highway (ht : test v P l=true) : HighwayFrom (seed P l) 0 P v := by
  have h := test_tile ht
  rw [test,Bool.and_eq_true,decide_eq_true_eq] at ht
  have hm := ht.1.1
  have hp : 0<P := by
    by_cases hz : P=0
    · simp only [hz,Nat.zero_div,walker,Bool.false_eq_true,and_false] at ht
    omega
  exact h.highway hp (Int.le_of_lt hm)

#print axioms Account.unroll
#print axioms test_tile
#print axioms test_highway

end LangtonsAnt.FreshPieces.Fold
