import SignRouteLight

/-!
# Consequences for oriented potentials

The potential may be chosen after the full observation. It need only
increase by at most one on each actual directed edge in the requested
time range. The retention threshold is independent of this choice.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route

open Age Bilateral Bilateral.Trim Bilateral.Active LangtonsAnt.Onset.Cost

variable {s : State} {P T A D B a b i j m t K : Nat} {xs : List Nat}

def Climbs (s : State) (T t : Nat) (f : Point → Int) :=
  ∀ i, T≤i → i<t → f (site s (i+1)) ≤ f (site s i)+1

theorem Stitched.control {p q : Point} (h : Stitched s p xs q)
    (f : Point → Int) (hc : ∀ i∈xs, f (site s (i+1)) ≤ f (site s i)+1) :
    f q ≤ f p + (xs.length : Int) := by
  induction xs generalizing p with
  | nil => have he : p=q := h; simp [he]
  | cons i xs ih =>
    rw [Stitched] at h
    have he := ih h.2 (fun j hj => hc j (List.mem_cons_of_mem _ hj))
    have hi := hc i List.mem_cons_self
    rw [List.length_cons,h.1]
    omega

theorem Trace.control {f : Point → Int} (h : Trace s a t xs)
    (ha : T≤a) (hc : Climbs s T t f) :
    f (site s t) ≤ f (site s a) + (xs.length : Int) := by
  apply h.path.control
  intro i hi
  obtain ⟨hj,hk⟩ := h.inside i hi
  exact hc i (Nat.le_trans ha hj) hk

theorem Trace.near (h : Trace s a t xs) : Near (site s a) (site s t) xs.length := by
  have hy : ∀i, Near (site s i) (site s (i+1)) 1 := fun i =>
    Bridge.speed s (by omega : i≤i+1) (by omega)
  have h₁ := h.control (f:=fun p => p.1) (Nat.le_refl _) (by
    intro i _ _; have := hy i; unfold Near at this; dsimp; omega)
  have h₂ := h.control (f:=fun p => -p.1) (Nat.le_refl _) (by
    intro i _ _; have := hy i; unfold Near at this; dsimp; omega)
  have h₃ := h.control (f:=fun p => p.2) (Nat.le_refl _) (by
    intro i _ _; have := hy i; unfold Near at this; dsimp; omega)
  have h₄ := h.control (f:=fun p => -p.2) (Nat.le_refl _) (by
    intro i _ _; have := hy i; unfold Near at this; dsimp; omega)
  unfold Near
  omega

theorem Slow.from (h : Slow s) (T K : Nat) :
    ∃ L, ∀ t, T+L≤t → ∃ xs, Trace s T t xs ∧ K*xs.length≤t-T := by
  obtain ⟨L,hh⟩ := h T K
  refine ⟨L,?_⟩
  intro t ht
  obtain ⟨p,xs,hp,hp',hx,hl⟩ := hh T t (Nat.le_refl _) ht
  have he : p=T := by omega
  exact ⟨xs,he ▸ hx,hl⟩

theorem Slow.fan (h : Slow s) (T K : Nat) :
    ∃ L, ∀ b t, T≤b → b+L≤t → ∀ j, b≤j → j≤t →
      ∃ p xs, T≤p ∧ p≤b ∧ Trace s p j xs ∧ K*xs.length≤t-b := by
  obtain ⟨N,hh⟩ := h T K
  refine ⟨K*N,?_⟩
  intro b t hb ht j hj hk
  by_cases hu : b+N≤j
  · obtain ⟨p,xs,hp,hp',hx,hl⟩ := hh b j hb hu
    exact ⟨p,xs,hp,hp',hx,by omega⟩
  refine ⟨b,_,hb,Nat.le_refl _,between s hj,?_⟩
  rw [size]
  have := Nat.mul_le_mul_left K (show j-b≤N by omega)
  omega

theorem Slow.rise (h : Slow s) (T K : Nat) :
    ∃ L, ∀ b t, T≤b → b+L≤t → ∀ f : Point → Int, Climbs s T t f →
      ∀ z : Int, (∀ p, T≤p → p≤b → f (site s p)≤z) →
      ∀ j, b≤j → j≤t → (K : Int)*(f (site s j)-z)≤((t-b : Nat) : Int) := by
  obtain ⟨L,hh⟩ := h.fan T K
  refine ⟨L,?_⟩
  intro b t hb ht f hf z hz j hj hk
  obtain ⟨p,xs,hp,hp',hx,hl⟩ := hh b t hb ht j hj hk
  have hv := hx.control (f:=f) hp (fun i hi hu => hf i hi (by omega))
  have := hz p hp hp'
  have hw : f (site s j)-z≤(xs.length : Int) := by omega
  have hm := Int.mul_le_mul_of_nonneg_left hw (Int.natCast_nonneg K)
  rw [← Int.natCast_mul] at hm
  omega

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route
