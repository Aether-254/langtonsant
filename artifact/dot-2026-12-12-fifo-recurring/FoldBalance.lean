import FoldArchive

/-!
# Departure ledger at an arbitrary deeper cut

A completed, successful run empties the archive exactly. Thus visits
at Y+m in the construction runs and the first terminal period equal
the visits at Y in the construction runs alone, shifted vertically.
This equality is of lists, including order and repetitions.
-/

namespace LangtonsAnt.FreshPieces.Fold

variable {s : State} {v : Point} {t k P n : Nat} {q : List Ticket}
  {Y o : Int} {b : Board} {l a : List Int}

theorem Tracked.balance (hy : 0≤Y) (hm : 0<v.1) (h : Tracked Y s v o t q k a)
    (hx : 0≤(run s t).pos.1 ∧ (run s t).pos.1<v.1)
    (hd : (run s t).dir.horizontal=true)
    (hb : agrees v.1 b (run s t)) (hn : t+k+2*n=P)
    (hu : walker v n (frame (run s t) b) o q l=true) :
    past P (Y+v.1) s l ++ visits (rebuild P s l) (Y+v.1) P =
      visits s (Y+v.1) t ++ (a++past P Y s l).map (·+v.2) := by
  induction n generalizing t s k q o b l a with
  | zero => simp only [walker,Bool.false_eq_true] at hu
  | succ n ih =>
    have hx' : 0≤(run s (t+1)).pos.1 ∧ (run s (t+1)).pos.1<v.1 := by
      rw [same_column hd];exact hx
    have h' := (h.tick hx).tick hx'
    have hv := visits_pair hx hd hy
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
        have hg := ih (b:=b') (l:=ys) (h'.reload hwest hd' y)
          (show 0≤(0:Int) ∧ (0:Int)<v.1 from ⟨Int.le_refl _,hm⟩) rfl
          hb' (by omega) hu
        rw [visits,List.nil_append,List.append_assoc] at hg
        rw [past,past,rebuild,returned_at (by omega : t+2≤P) h₁ h'.inside,
          duration_at (by omega : t+2≤P) h₁ h'.inside,hv,List.append_assoc,hg]
    have hnn := Int.le_of_not_gt h₁
    by_cases h₂ : (run s (t+2)).pos.1<v.1
    · have hd' : (run s (t+2)).dir.horizontal=true := by
        rw [change_axis,change_axis,hd];rfl
      simp only [frame,h₁,ite_false,h₂,ite_true] at hu
      rw [←hv]
      exact ih h' ⟨hnn,h₂⟩ hd' hb' (by omega) hu
    obtain ⟨hr,hdir⟩ := he (Int.le_of_not_gt h₂)
    cases q with
    | nil =>
      simp only [frame,h₁,h₂,ite_false] at hu
      obtain ⟨_,hn₀,rfl⟩ := of_decide_eq_true hu
      obtain ⟨hk,ha⟩ := h'.closed
      rw [past,past,rebuild,List.nil_append,ha,List.nil_append,List.map_nil,List.append_nil]
      rwa [show t+2=P by omega] at hv
    | cons yz qs =>
      obtain ⟨y,z⟩ := yz
      simp only [frame,h₁,h₂,ite_false,Bool.and_eq_true] at hu
      obtain ⟨hy',hu⟩ := hu
      obtain ⟨r,k',f,a',hk,hg,hpos,hdir',h'',ha,hh⟩ :=
        h'.replay hm (Prod.ext hr (of_decide_eq_true hy')) hdir
      have hx'' : 0≤(run s (t+2+r)).pos.1 ∧ (run s (t+2+r)).pos.1<v.1 := by
        rw [hpos];simp only;omega
      have hg' := ih (l:=l) h'' hx'' (by rw [hdir'];rfl) (hb'.gap hg) (by omega)
        (by simpa only [frame,hpos,hdir'] using hu)
      rw [hg',hh,hv,ha]
      simp only [List.append_assoc,List.map_append]

def prior (P : Nat) (l : List Int) (Y : Int) :=
  past P Y (launch (fun _ => false) 0) l

theorem test_balance (ht : test v P l=true) (hy : 0≤Y) :
    prior P l (Y+v.1) ++ visits (seed P l) (Y+v.1) P =
      (prior P l Y).map (·+v.2) := by
  rw [test,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨hm,hp⟩,hw⟩ := ht
  let b₀ : Board := fun _ => false
  have h : Tracked Y (launch b₀ 0) v 0 0 [] 0 [] :=
    ⟨rfl,rfl,by omega,.nil (fun _ _ => rfl)⟩
  exact h.balance (n:=P/2) (b:=b₀) hy hm ⟨Int.le_refl _,hm⟩ rfl
    (fun _ _ => rfl) (by omega) hw

#print axioms Tracked.balance
#print axioms test_balance

end LangtonsAnt.FreshPieces.Fold
