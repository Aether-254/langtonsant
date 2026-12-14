import CometFlow
import RayRoster

/-!
# Two matched transit pairs and two unmatched whites

The mode records the row of each unmatched phase. Coverage concerns
only visits whose entering or departing edge touches the chosen seam.
-/
namespace LangtonsAnt.OddTransit.Comet
open TwoCellDiagonal
open Light (atRow)
open Spark (Core)
variable {P : Nat} {r : Nat → Bool} {t : Int} {i j : Nat}

def shield (q : Core P r t) (x y : Nat) (b : Bool) :=
  ∀ i ∈ layerPhases P r t, (alpha r i=b ∨ beta r i=b) →
    i=q.up ∨ i=q.down ∨ i=q.wu ∨ i=q.wd ∨ i=x ∨ i=y

structure Spare (P : Nat) (r : Nat → Bool) (t : Int)
    (L : Core P r t) (H : Core P r (t+2)) where
  i : Nat
  z : Bool
  mem : i ∈ layerPhases P r (if z then t+2 else t)
  white : r i = false
  active : beta r i = !z
  apart : if z then i ≠ H.wu ∧ i ≠ H.wd else i ≠ L.wu ∧ i ≠ L.wd

structure Scene (P : Nat) (r : Nat → Bool) (t : Int) where
  word : ConsistentWord P r
  zero : layer (wordDrift P r) = 0
  odd : t%2=1
  lo : Core P r t
  hi : Core P r (t+2)
  p : Spare P r t lo hi
  q : Spare P r t lo hi
  sep : p.i ≠ q.i
  lc : shield lo p.i q.i true
  hc : shield hi p.i q.i false

namespace Scene
open Node
variable (A : Scene P r t)

def z : Mode := (A.p.z,A.q.z)

def phase : Node → Nat
  | U => A.lo.up | C => A.lo.down | a => A.lo.wu | b => A.lo.wd
  | V => A.hi.up | D => A.hi.down | d => A.hi.wu | c => A.hi.wd
  | zeta => A.p.i | eta => A.q.i

theorem mem (x : Node) : A.phase x ∈ layerPhases P r (if high A.z x then t+2 else t) := by
  cases x
  · exact A.lo.up_mem
  · exact A.hi.down_mem
  · exact A.hi.up_mem
  · exact A.lo.down_mem
  · exact A.lo.wu_mem
  · exact A.lo.wd_mem
  · exact A.hi.wd_mem
  · exact A.hi.wu_mem
  · exact A.p.mem
  · exact A.q.mem

theorem lt (x : Node) : A.phase x < P := (mem_layerPhases.mp (A.mem x)).1

theorem layer_at (x : Node) : atRow r (A.phase x) = if high A.z x then t+2 else t :=
  (mem_layerPhases.mp (A.mem x)).2

theorem odd_at (x : Node) : atRow r (A.phase x) % 2 = 1 := by
  have := A.odd
  rw [A.layer_at]; split <;> omega

theorem horiz (x : Node) : (inDir r (A.phase x)).horizontal = true :=
  (inDir_horizontal_iff _ _).mpr (A.odd_at x)

theorem hit {i : Nat} (hi : i < P) (he : atRow r i = t ∨ atRow r i = t+2)
    (hclose : atRow r (prevPhase P i)=t+1 ∨ atRow r (nextPhase P i)=t+1) :
    ∃ x, A.phase x = i := by
  have hp := layer_wordPos_prevPhase_of_layer_zero A.word.1 A.zero hi
  have hn := layer_wordPos_nextPhase_of_layer_zero A.zero hi
  change atRow r i = atRow r (prevPhase P i) + _ at hp
  change atRow r (nextPhase P i) = atRow r i + _ at hn
  rcases he with h | h
  · have hc : alpha r i=true ∨ beta r i=true := by
      cases hd : inDir r i <;> cases ho : outDir r i <;>
        simp [alpha,beta,hd,ho,layerDelta] at hp hn ⊢ <;> omega
    rcases A.lc i (mem_layerPhases.mpr ⟨hi,h⟩) hc with h|h|h|h|h|h
    · exact ⟨U,h.symm⟩
    · exact ⟨C,h.symm⟩
    · exact ⟨a,h.symm⟩
    · exact ⟨b,h.symm⟩
    · exact ⟨zeta,h.symm⟩
    · exact ⟨eta,h.symm⟩
  · have hc : alpha r i=false ∨ beta r i=false := by
      cases hd : inDir r i <;> cases ho : outDir r i <;>
        simp [alpha,beta,hd,ho,layerDelta] at hp hn ⊢ <;> omega
    rcases A.hc i (mem_layerPhases.mpr ⟨hi,h⟩) hc with h|h|h|h|h|h
    · exact ⟨V,h.symm⟩
    · exact ⟨D,h.symm⟩
    · exact ⟨d,h.symm⟩
    · exact ⟨c,h.symm⟩
    · exact ⟨zeta,h.symm⟩
    · exact ⟨eta,h.symm⟩

theorem white_pre {x : Node} (hx : x ∈ whites) (hn : x ≠ zeta ∧ x ≠ eta) :
    predecessor P r (A.phase (mate x)) (A.phase x) := by
  simp [whites] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact A.lo.wu_pre
  · exact A.lo.wd_pre
  · exact A.hi.wd_pre
  · exact A.hi.wu_pre
  · exact (hn.1 rfl).elim
  · exact (hn.2 rfl).elim

theorem white_iff (x : Node) : r (A.phase x) = false ↔ x ∈ whites := by
  cases x <;> simp [phase,whites,A.lo.up_black,A.lo.down_black,A.hi.up_black,
    A.hi.down_black,A.p.white,A.q.white,A.lo.wu_white,A.lo.wd_white,A.hi.wu_white,A.hi.wd_white]

theorem inject {x y : Node} (he : A.phase x = A.phase y) : x = y := by
  have h₁ := A.layer_at x
  rw [he,A.layer_at] at h₁
  have h₂ : x ∈ whites ↔ y ∈ whites := by rw [← A.white_iff, ← A.white_iff, he]
  have h₃ := A.lo.up_alpha
  have h₄ := A.lo.down_alpha
  have h₅ := A.hi.up_alpha
  have h₆ := A.hi.down_alpha
  have h₇ := A.lo.sep
  have h₈ := A.hi.sep
  have ha := A.p.apart
  have hb := A.q.apart
  have hs := A.sep
  cases x <;> cases y <;>
    simp [high,whites,phase,z] at h₁ h₂ he ⊢ <;> grind (splits := 15)

/-- A source heads into the intermediate even row; a target arrives
    from that row. A white node is a source exactly when a target. -/
def source (x : Node) := beta r (A.phase x) = !(high A.z x)
def target (x : Node) := alpha r (A.phase x) = !(high A.z x)

theorem all (lp : beta r A.lo.wu=true ∧ beta r A.lo.wd=true)
    (hp : beta r A.hi.wu=false ∧ beta r A.hi.wd=false)
    (x : Node) (hx : x ∈ whites) : A.source x := by
  simp [whites] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact lp.1
  · exact lp.2
  · exact hp.2
  · exact hp.1
  · exact A.p.active
  · exact A.q.active

theorem source_cases {x : Node} (h : A.source x) : x=U ∨ x=D ∨ x∈whites := by
  cases x <;> simp [source,phase,high,whites,A.lo.down_beta,A.hi.up_beta] at h ⊢

theorem target_cases {x : Node} (h : A.target x) : x=V ∨ x=C ∨ x∈whites := by
  cases x <;> simp [target,phase,high,whites,A.lo.up_alpha,A.hi.down_alpha] at h ⊢

theorem starts {x : Node} (h : x=U ∨ x=D) : A.source x := by
  rcases h with rfl|rfl
  · exact A.lo.up_beta
  · exact A.hi.down_beta

theorem bounce {x : Node} (h : x ∈ whites) : A.source x ↔ A.target x := by
  have hc := (A.white_iff x).mpr h
  have hh := A.horiz x
  unfold source target beta alpha outDir
  rw [hc]
  cases hd : inDir r (A.phase x) <;>
    simp [hd,Direction.horizontal,turn,Direction.right] at hh ⊢

theorem into (x : Node) :
    A.source x ↔ atRow r (nextPhase P (A.phase x)) = t+1 := by
  have he := A.layer_at x
  have hs := layer_wordPos_nextPhase_of_layer_zero A.zero (A.lt x)
  change atRow r _ = atRow r _ + _ at hs
  cases hh : high A.z x <;> cases hd : outDir r (A.phase x) <;>
    simp [source,beta,hh,hd,layerDelta] at he hs ⊢ <;> omega

theorem from_gap (x : Node) :
    A.target x ↔ atRow r (prevPhase P (A.phase x)) = t+1 := by
  have he := A.layer_at x
  have hs := layer_wordPos_prevPhase_of_layer_zero A.word.1 A.zero (A.lt x)
  change atRow r _ = atRow r _ + _ at hs
  cases hh : high A.z x <;> cases hd : inDir r (A.phase x) <;>
    simp [target,alpha,hh,hd,layerDelta] at he hs ⊢ <;> omega

theorem out_axis (x : Node) : outDir r (A.phase x) = .north ∨ outDir r (A.phase x) = .south := by
  have h := A.horiz x
  unfold outDir
  cases he : inDir r (A.phase x) <;> cases r (A.phase x) <;>
    simp [he,Direction.horizontal,turn,Direction.left,Direction.right] at h ⊢

theorem source_dir {x : Node} (h : A.source x) :
    outDir r (A.phase x) = if high A.z x then .south else .north := by
  rcases A.out_axis x with he|he <;>
    cases hh : high A.z x <;> simp [source,beta,he,hh] at h ⊢

theorem target_dir {x : Node} (h : A.target x) :
    inDir r (A.phase x) = if high A.z x then .east else .west := by
  have ho := A.horiz x
  cases he : inDir r (A.phase x) <;> cases hh : high A.z x <;>
    simp [target,alpha,he,hh,Direction.horizontal] at ho h ⊢

end Scene
end LangtonsAnt.OddTransit.Comet
