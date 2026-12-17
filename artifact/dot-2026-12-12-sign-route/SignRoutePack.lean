import SignRouteTrace

/-!
# Shortcut recurrence at a late terminal query

Apply the open D-block hypothesis to n=t+1-D. Its right endpoint j
can be t itself, but never exceeds t. Retaining j through t-1 costs
at most D-2 edges and the remaining earlier problem ends at i≤t-A-D.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route

open Age Bilateral Bilateral.Trim Bilateral.Active LangtonsAnt.Onset.Cost

variable {s : State} {P T A D B a b i j m t K : Nat} {xs : List Nat}

def Back (s : State) (T A D B : Nat) :=
  ∀ t, B<t → ∃ i j, T≤i ∧ i+(A+D)≤t ∧ Next s i j ∧ j≤t ∧ t-j≤D-2

theorem back (h : FrequentOld s P D) (T A : Nat) :
    ∃ B, T≤B ∧ Back s T A D B := by
  obtain ⟨V,hv⟩ := h T A
  refine ⟨max T V + D,by omega,?_⟩
  intro t ht
  obtain ⟨i,j,he⟩ := hv (t+1-D) (by omega)
  have ha := he.aged
  have hb := he.after
  have hc := he.soon
  exact ⟨i,j,he.start,by omega,he.toNext,by omega,by omega⟩

def Close (s : State) (T b t k : Nat) :=
  ∃ p xs, T≤p ∧ p≤b ∧ Trace s p t xs ∧ xs.length≤k

theorem rest (s : State) (ht : T≤t) (hb : t≤b) (k : Nat) : Close s T b t k :=
  ⟨t,[],ht,hb,jump (Nat.le_refl _) rfl,Nat.zero_le _⟩

theorem pack (h : Back s T A D B) (hb : B≤b) (m : Nat) (ht : T≤t)
    (hl : t≤b+m*(A+D)) : Close s T b t (m*(D-2)) := by
  induction m generalizing t with
  | zero =>
    rw [Nat.zero_mul] at hl
    exact rest s ht (by omega) _
  | succ m ih =>
    by_cases he : t≤b
    · exact rest s ht he _
    obtain ⟨i,j,hi,ha,hij,hj,hk⟩ := h t (by omega)
    rw [Nat.succ_mul] at hl
    obtain ⟨p,xs,hp,hb',hx,he'⟩ := ih (t:=i) hi (by omega)
    refine ⟨p,_,hp,hb',hx.splice hij hj,?_⟩
    rw [List.length_append,size,Nat.succ_mul]
    omega

theorem bounded (h : FrequentOld s P D) (T A : Nat) :
    ∃ B, T≤B ∧ ∀ b, B≤b → ∀ m t, T≤t → t≤b+m*(A+D) →
      Close s T b t (m*(D-2)) := by
  obtain ⟨B,hb,hh⟩ := back h T A
  exact ⟨B,hb,fun _ hl m _ => pack hh hl m⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route
