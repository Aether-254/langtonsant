import BasinWindow

/-!
# Six distinct queries per deep fresh column

The four consecutive heights are forced without the tables. Escaping
both ways of extending that block by one point either supplies two
distinct outside points, or one more distant point. The latter always
comes with an adjacent partner because the walk alternates axes.
-/
namespace LangtonsAnt.Basin

variable {s : State} {N i : Nat} {X y : Int}

theorem partner (hs : s.pos.1<X) (he : X+9≤(run s N).pos.1)
    (h : Hit s N X y) : Hit s N X (y-1) ∨ Hit s N X (y+1) := by
  obtain ⟨i,hi,hp⟩ := h
  by_cases hd : (run s i).dir.horizontal=true
  · have hv : (run s (i+1)).pos=(X,y-1) ∨ (run s (i+1)).pos=(X,y+1) := by
      cases ha : (run s i).dir <;> cases hc : (run s i).board (X,y) <;>
        simp [run_succ,step,hp,ha,hc,Direction.horizontal,turn,Direction.left,Direction.right,move] at hd ⊢
    have ht : i+1<N := by
      by_cases ht : i+1=N
      · rw [ht] at hv; rcases hv with h|h <;> rw [h] at he <;> dsimp at he <;> omega
      · omega
    exact hv.imp (fun h => ⟨_,ht,h⟩) (fun h => ⟨_,ht,h⟩)
  · have hpos : 0<i := by
      by_cases hj : i=0
      · rw [hj,run_zero] at hp; rw [hp] at hs; dsimp at hs; omega
      · omega
    obtain ⟨k,rfl⟩ : ∃ k,i=k+1 := ⟨i-1,by omega⟩
    have hv : (run s k).pos=(X,y-1) ∨ (run s k).pos=(X,y+1) := by
      simp only [run_succ,step] at hd hp
      cases ht : turn ((run s k).board (run s k).pos) (run s k).dir <;>
        simp only [ht,Direction.horizontal,move,Prod.ext_iff] at hp hd ⊢ <;>
        first | contradiction | omega
    exact hv.imp (fun h => ⟨k,by omega,h⟩) (fun h => ⟨k,by omega,h⟩)

theorem outside (hs : s.pos.1<X) (hc : Clear s X) (he : X+9≤(run s N).pos.1)
    (Y : Int) : ∃ z, Hit s N X z ∧ (z<Y ∨ Y+4<z) := by
  apply Classical.byContradiction
  intro h
  apply escapes_five (Y:=Y) hs hc he
  intro z hz
  have hh : ¬(z<Y ∨ Y+4<z) := fun h' => h ⟨z,hz,h'⟩
  omega

theorem six (hs : s.pos.1<X) (hc : Clear s X) (he : X+9≤(run s N).pos.1) :
    ∃ ys : List Int, ys.Nodup ∧ ys.length=6 ∧ ∀ y ∈ ys, Hit s N X y := by
  obtain ⟨z,h₁,h₂,h₃,h₄⟩ := four hs hc he
  obtain ⟨u,hu,hou⟩ := outside hs hc he (z-2)
  obtain ⟨v,hv,hov⟩ := outside hs hc he (z-1)
  obtain ⟨w,hw,huw,how⟩ : ∃ w, Hit s N X w ∧ u≠w ∧ (w<z-1 ∨ z+2<w) := by
    by_cases heq : u=v
    · rcases partner hs he hu with h|h
      · exact ⟨u-1,h,by omega,by omega⟩
      · exact ⟨u+1,h,by omega,by omega⟩
    exact ⟨v,hv,heq,by omega⟩
  refine ⟨[u,w,z-1,z,z+1,z+2],?_,rfl,?_⟩
  · simp [List.nodup_cons]
    omega
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

end LangtonsAnt.Basin
