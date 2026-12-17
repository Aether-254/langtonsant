import SignTraceRoute

/-!
# Dual prices for chronological route shortening

Only the closed time interval [T,t] is priced. All indices in [T,b]
are free starts. Increases along moves are at most one, and waiting
at the same site over an observed loop cannot increase the price.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Price

open Bilateral Bilateral.Active

variable {s z : State} {P T a b i j m n t K : Nat} {xs : List Nat}
  {u : Nat → Nat} {p q : Point}

structure Valid (s : State) (T b t : Nat) (u : Nat → Nat) : Prop where
  zero : ∀ i, T≤i → i≤b → u i=0
  edge : ∀ i, T≤i → i<t → u (i+1)≤u i+1
  wait : ∀ i j, T≤i → i≤j → j≤t → site s i=site s j → u j≤u i

theorem tail (h : Trace s a j (i::xs)) :
    a≤i ∧ i<j ∧ site s a=site s i ∧ Trace s (i+1) j xs := by
  obtain ⟨ha,hj⟩ := h.inside i List.mem_cons_self
  obtain ⟨hs,hh⟩ := List.pairwise_cons.mp h.sorted
  have hp := h.path
  rw [Stitched] at hp
  refine ⟨ha,hj,hp.1,by omega,hh,?_,hp.2⟩
  intro k hk
  exact ⟨hs k hk,(h.inside k (List.mem_cons_of_mem _ hk)).2⟩

theorem Valid.retained (h : Valid s T b t u) (ha : T≤a) (hj : j≤t)
    (hx : Trace s a j xs) : u j≤u a+xs.length := by
  induction xs generalizing a with
  | nil => exact h.wait a j ha hx.ordered hj hx.path
  | cons i xs ih =>
    obtain ⟨hi,he,hs,ho⟩ := tail hx
    have hw := h.wait a i ha hi (by omega) hs
    have hv := h.edge i (by omega) (by omega)
    have hb := ih (by omega : T≤i+1) ho
    rw [List.length_cons]
    omega

theorem Valid.lower (h : Valid s T b t u) (ha : T≤a) (hb : a≤b)
    (hj : j≤t) (hx : Trace s a j xs) : u j≤xs.length := by
  have he := h.retained ha hj hx
  rwa [h.zero a ha hb,Nat.zero_add] at he

theorem Valid.local (h : Valid s T b t u) (hi : T≤i) (hj : j≤t)
    (he : Next s i j) : u j≤u i :=
  h.wait i j hi (Nat.le_of_lt he.order) hj he.same

theorem waits (hw : ∀ i j, T≤i → j≤t → Next s i j → u j≤u i)
    (hi : T≤i) (ho : i≤j) (hj : j≤t) (he : site s i=site s j) : u j≤u i := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases hs : i=j
    · rw [hs];exact Nat.le_refl _
    obtain ⟨k,hk,hk',hq,hc⟩ := Bridge.earlier (s:=s) (p:=site s j)
      (show ∃ k, i≤k ∧ k<j ∧ (run s k).pos=site s j from ⟨i,Nat.le_refl _,by omega,he⟩)
    have hu : Next s k j := ⟨hk',hq,by
      intro m hm hm' hx
      exact hc m hm hm' (hx.trans hq)⟩
    exact Nat.le_trans (hw k j (by omega) hj hu) (ih k hk' hk (by omega) (he.trans hq.symm))

theorem local_iff : Valid s T b t u ↔
    (∀ i, T≤i → i≤b → u i=0) ∧
    (∀ i, T≤i → i<t → u (i+1)≤u i+1) ∧
    (∀ i j, T≤i → j≤t → Next s i j → u j≤u i) :=
  ⟨fun h => ⟨h.zero,h.edge,fun _ _ => h.local⟩,
    fun h => ⟨h.1,h.2.1,fun _ _ => waits h.2.2⟩⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Price
