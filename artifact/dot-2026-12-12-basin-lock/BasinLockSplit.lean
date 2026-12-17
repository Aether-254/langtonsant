import BasinLockBook

/-!
# Slab accounting over the actual low row

Unlike arbitrary list membership, the predicate used at each
internal split must describe the complete queried low row.
The initial predicate may clip a predecessor at the left edge.
-/
namespace LangtonsAnt.Basin.Lock
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Dam

variable {s : State} {q : Bool} {A B C r : Int} {m : Nat} {P : Int → Prop}

theorem balance (w : Rim s q A B r) (gap : ¬P (A-1))
    (hit : ∀ t, A≤t → t<B → (P t ↔ seen s q r t)) : Book s q A B r P := by
  suffices aux : ∀ (n : Nat) (x : Int), A≤x → B-x≤n → Rim s q x B r → ¬P (x-1) →
      Book s q x B r P from aux (B-A).toNat A (by omega) (by omega) w gap
  intro n
  induction n with
  | zero =>
    intro x _ hl u _
    have := u.order
    rw [show B=x by omega]
    exact Book.none _ _ _ _ _
  | succ n ih =>
    intro x h0 hl u g
    have := u.order
    by_cases he : x=B
    · rw [he];exact Book.none _ _ _ _ _
    by_cases e : P x
    · obtain ⟨m,hp,hz,d,k⟩ := opening (B:=B) (by omega) e
      have a : Run s q x r m :=
        ⟨u.restrict (by omega) (by omega) hz,
          fun t l h => (hit t (by omega) (by omega)).mp (d t l h)⟩
      have v := Book.run a hp g d
      by_cases hb : x+m=B
      · rwa [hb] at v
      have hg := k.resolve_left hb
      have rest := ih (x+m+1) (by omega) (by omega)
        (u.restrict (by omega) (by omega) (by omega))
        (by rw [show x+m+1-1=x+m by omega];exact hg)
      exact v.join rest (by omega) (by omega) hg
        (fun h => hg ((hit _ (by omega) (by omega)).mpr h))
    have rest := ih (x+1) (by omega) (by omega)
      (u.restrict (by omega) (by omega) (by omega))
      (by rw [show x+1-1=x by omega];exact e)
    exact rest.skip e (fun h => e ((hit x h0 (by omega)).mpr h))

def inside (s : State) (q : Bool) (A B r t : Int) : Prop := A≤t ∧ t<B ∧ seen s q r t

theorem slab (w : Rim s q A B r) : Book s q A B r (inside s q A B r) := by
  apply balance w
  · unfold inside;omega
  intro t l h
  exact ⟨fun p => p.2.2,fun p => ⟨l,h,p⟩⟩

end LangtonsAnt.Basin.Lock
