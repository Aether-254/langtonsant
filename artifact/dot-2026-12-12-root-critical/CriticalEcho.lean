import CriticalTile

/-!
# A rational-density obstruction in recentered snapshots

A patch may move when a window is changed. Therefore an obstruction
for the windows of one orbit is sought in the closure of snapshots
translated to the head and rotated to face north. No shift is claimed
to attain the limiting state exactly.
-/

namespace LangtonsAnt.RangePower.Root.Adaptive
open Phase (inside)
noncomputable section

variable {s t : State} {A : List Point} {m a b M n : Nat}

def home (s : State) := normalize s.dir s.pos s

def restore (s : State) (q : Point) := addPoint s.pos (rotatePoint s.dir q)

theorem relocate_restore (s : State) (q : Point) : relocate s (restore s q)=q := by
  have he : addPoint (negPoint s.pos) (restore s q)=rotatePoint s.dir q := by
    simp only [Prod.ext_iff,addPoint,negPoint,restore]
    omega
  rw [relocate,he]
  simp

theorem restore_inside (s : State) (A : List Point) (n : Nat) :
    inside (A.map (restore s)) s n = inside A (home s) n := by
  have he := relocate_inside s (A.map (restore s)) n
  have hm : (A.map (restore s)).map (relocate s)=A := by
    rw [List.map_map,show relocate s ∘ restore s=id from funext (relocate_restore s)]
    simp
  rw [hm] at he
  exact he.symm

theorem Tall.home (h : Tall A s a b M) : Tall (A.map (relocate s)) (Adaptive.home s) a b M := by
  intro n hn
  rw [Adaptive.home,relocate_inside]
  exact h _ hn

def Echo (s t : State) : Prop :=
  ∀ W : List Point, ∀ U, ∃ T≥U, Match t (home (run s T)) W

theorem Echo.transfer (h : Echo s t) (A : List Point) (n U : Nat) :
    ∃ T≥U, ∃ B : List Point, B.length=A.length ∧
      ∀ i≤n, inside B (run s T) i=inside A t i := by
  obtain ⟨T,hT,hm⟩ := h (probes t n) U
  refine ⟨T,hT,A.map (restore (run s T)),List.length_map _,?_⟩
  intro i hi
  rw [restore_inside]
  exact (replay_patch hm (A:=A) (B:=A) (fun _ _ => Iff.rfl) hi).symm

theorem no_along (hb : 0<b) :
    ¬Along s m a b ↔ ∃ t A, Canonical t ∧ Echo s t ∧
      A.length≤m ∧ A.Nodup ∧ Full A t a b := by
  constructor
  · intro h
    have hw (i : Nat) : ∃ T≥i, ∃ A : List Point, A.length≤m ∧ Tall A (run s T) a b i := by
      apply Classical.byContradiction
      intro hn
      exact h ((along_iff hb).mpr ⟨_,delayed (M:=i) (U:=i)
        (fun T ht B hl he => hn ⟨T,ht,B,hl,he⟩)⟩)
    let T i := Classical.choose (hw i)
    have hT (i : Nat) : i≤T i := (Classical.choose_spec (hw i)).1
    have hx (i : Nat) : ∃ A : List Point, A.length≤m ∧ Tall A (run s (T i)) a b i :=
      (Classical.choose_spec (hw i)).2
    let P i := Classical.choose (hx i)
    obtain ⟨t,A,f,hc,hl,hn,hf,he,_,hu⟩ := compact_tall
      (fun i => home (run s (T i)))
      (fun i => (P i).map (relocate (run s (T i))))
      (fun _ => normalized _ _ rfl)
      (fun i => by rw [List.length_map];exact (Classical.choose_spec (hx i)).1)
      (fun i => (Classical.choose_spec (hx i)).2.home)
    refine ⟨t,A,hc,?_,hl,hn,hu⟩
    intro W U
    obtain ⟨N,hN⟩ := he W
    exact ⟨T (f (N+U)),Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (hf _)) (hT _),
      hN _ (Nat.le_add_right _ _)⟩
  · rintro ⟨t,A,_,he,hl,_,hu⟩ ⟨D,N,_,h⟩
    obtain ⟨T,_,B,hb,ht⟩ := he.transfer A (N+1) 0
    have hw := h T B (hb ▸ hl) _ (Nat.le_succ N)
    rw [ht _ (Nat.le_refl _)] at hw
    exact incompatible (Nat.succ_pos _) (hu _) hw

theorem no_uniform (hb : 0<b) :
    ¬Uniform m a b ↔ ∃ t A, Canonical t ∧ A.length≤m ∧ A.Nodup ∧ Full A t a b := by
  constructor
  · intro h
    have hw (i : Nat) : ∃ s, ∃ A : List Point, A.length≤m ∧ Tall A s a b i := by
      apply Classical.byContradiction
      intro hn
      apply h
      refine (affine_iff hb).mpr ⟨a*i,?_⟩
      intro s A hl n
      exact tiled (fun T he => hn ⟨_,_,hl,he⟩) n
    let S i := Classical.choose (hw i)
    have hx (i : Nat) : ∃ A : List Point, A.length≤m ∧ Tall A (S i) a b i :=
      Classical.choose_spec (hw i)
    let P i := Classical.choose (hx i)
    obtain ⟨t,A,_,hc,hl,hn,_,_,_,hu⟩ := compact_tall (fun i => home (S i))
      (fun i => (P i).map (relocate (S i))) (fun _ => normalized _ _ rfl)
      (fun i => by rw [List.length_map];exact (Classical.choose_spec (hx i)).1)
      (fun i => (Classical.choose_spec (hx i)).2.home)
    exact ⟨t,A,hc,hl,hn,hu⟩
  · rintro ⟨t,A,_,hl,_,hu⟩ ⟨D,N,_,h⟩
    exact incompatible (Nat.succ_pos N) (hu _) (h _ _ hl _ (Nat.le_succ _))

end
end LangtonsAnt.RangePower.Root.Adaptive
