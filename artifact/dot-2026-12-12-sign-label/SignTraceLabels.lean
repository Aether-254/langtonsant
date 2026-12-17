import SignLabelTwin

/-!
# Fixed labels before all requested grid parameters and times

One ordered pair of phase-heading labels works for every size and
all requested margins. Once these are given, the terminal-window
width may be fixed before either time cutoff is requested.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Interlace.Labels

open Bilateral Bilateral.Active Age

variable {α β : Type} {s : State} {P D T A B H G M n r k i j c : Nat}
  {xs ys zs : List (Nat × Nat)} {x y : Nat × Nat}
  {f : Nat × Nat → α} {L : List α} {u v : α}

def Uniform (s : State) (P : Nat) (l r' : Tag) :=
  ∀ A H G k, ∃ M, ∀ T B, ∃ n xs ys, B≤n ∧
    Painted s P T A H G n M k (tag s P) l r' xs ys ∧
    (∀ x∈xs, Twin s l x) ∧ (∀ y∈ys, Twin s r' y)

theorem uniform {l r' : Tag} (h : Lasting s P D c (tag s P) l r') :
    Uniform s P l r' := by
  intro A H G k
  obtain ⟨M,hh⟩ := h.fixed A H G k
  refine ⟨M,?_⟩
  intro T B
  obtain ⟨n,xs,ys,hn,he⟩ := hh (T+1) B
  have hw := he.shrink (by omega : T≤T+1)
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
  rw [Nat.add_sub_cancel] at hw
  exact ⟨_,_,_,hn,hw,twins he (by omega)⟩

theorem phase_grid (hp : 0<P) (h : Grids s P D) :
    ∃ l r', Possible s P l ∧ Possible s P r' ∧ Uniform s P l r' := by
  obtain ⟨l,r',hl,hr,he⟩ := marked hp h
  exact ⟨l,r',hl,hr,uniform he⟩

theorem labeled (hs : Supply s) (h : Stable s P) (hp : 0<P) (hu : Unlimited s) :
    ∃ l r', Possible s P l ∧ Possible s P r' ∧ Uniform s P l r' := by
  obtain ⟨_,_,he⟩ := interlace hs h hp hu
  exact phase_grid hp he

theorem nonstandard (hs : Supply s) (h : Stable s 104)
    (hb : (∃ z, Cluster s z ∧ Supply z) → EventuallyStandard s)
    (hn : ¬EventuallyStandard s) :
    ∃ l r', Possible s 104 l ∧ Possible s 104 r' ∧ Uniform s 104 l r' :=
  labeled hs h (by omega) (fun z hz hf => hn (hb ⟨z,hz,hf⟩))

end LangtonsAnt.SignTrace.Grid.Local.Limit.Interlace.Labels
