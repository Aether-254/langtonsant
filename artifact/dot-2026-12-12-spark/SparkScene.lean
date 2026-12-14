import SparkFlow
import FlintCertified
import RecordPair

/-!
# Labeling a seam with exactly one extra white

The transits and their stable-rank predecessors make up the four
distinguished phases of each row. When the covered-face condition
fails on the five-visit side, its unmatched white must head into
the seam. That one phase is labelled zeta.
-/
namespace LangtonsAnt.OddTransit.Spark
open TwoCellDiagonal
open Light (atRow Face)
variable {P : Nat} {r : Nat → Bool} {t : Int} {i j : Nat}

structure Core (P : Nat) (r : Nat → Bool) (t : Int) where
  up : Nat
  down : Nat
  wu : Nat
  wd : Nat
  up_mem : up ∈ layerPhases P r t
  down_mem : down ∈ layerPhases P r t
  wu_mem : wu ∈ layerPhases P r t
  wd_mem : wd ∈ layerPhases P r t
  up_alpha : alpha r up = false
  down_alpha : alpha r down = true
  up_beta : beta r up = true
  down_beta : beta r down = false
  up_black : r up = true
  down_black : r down = true
  wu_white : r wu = false
  wd_white : r wd = false
  wu_pre : predecessor P r up wu
  wd_pre : predecessor P r down wd
  sep : wu ≠ wd

def core {b : Bool} (q : Face P r t b) : Core P r t :=
  ⟨q.up,q.down,q.wu,q.wd,q.up_mem,q.down_mem,q.wu_mem,q.wd_mem,q.up_alpha,
    q.down_alpha,q.up_beta,q.down_beta,q.up_black,q.down_black,q.wu_white,
    q.wd_white,q.wu_pre,q.wd_pre,q.sep⟩

def Core.covers (q : Core P r t) (x : Nat) :=
  ∀ i ∈ layerPhases P r t, i=q.up ∨ i=q.down ∨ i=q.wu ∨ i=q.wd ∨ i=x

def Core.shields (q : Core P r t) (x : Nat) (b : Bool) :=
  ∀ i ∈ layerPhases P r t, (alpha r i=b ∨ beta r i=b) →
    i=q.up ∨ i=q.down ∨ i=q.wu ∨ i=q.wd ∨ i=x

theorem core_shields {b : Bool} (q : Face P r t b) (x : Nat) : (core q).shields x b := by
  intro i hi h
  have := q.cover i hi h
  simp only [core]
  grind

structure Extra (P : Nat) (r : Nat → Bool) (t : Int) where
  row : Core P r t
  x : Nat
  x_mem : x ∈ layerPhases P r t
  x_white : r x = false
  x_ne : x ≠ row.wu ∧ x ≠ row.wd
  cover : row.covers x

theorem extra_of_not_face (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hl : botLayer P r < t) (hu : t < topLayer P r) (ht : t%2=1)
    (hc : (layerPhases P r t).length ≤ 5) {s : Bool}
    (hn : ¬Light.FourLabel P r t s) :
    ∃ q : Extra P r t, beta r q.x = s := by
  rcases Light.face_or_last h hz hl hu ht hc with hq|⟨x,hx,cx,last,hface⟩
  · exact (hn (hq s)).elim
  have bx : beta r x=s := by
    by_cases e : beta r x=s
    · exact e
    · have he : (!beta r x)=s := by cases s <;> cases e' : beta r x <;> simp_all
      exact (hn (he ▸ hface)).elim
  obtain ⟨u,mu,au,bu⟩ := through h hz hl hu true
  obtain ⟨v,mv,av,bv⟩ := through h hz hl hu false
  have cu := black_of_through mu ht au bu
  have cv := black_of_through mv ht av bv
  obtain ⟨p,mp,cp,hp⟩ := white_predecessor h hz mu cu
  obtain ⟨q,mq,cq,hq⟩ := white_predecessor h hz mv cv
  have ne : u ≠ v := by intro he; subst v; rw [bu] at bv; contradiction
  have sep : p ≠ q := by
    rintro rfl
    exact ne (predecessor_injective h (mem_layerPhases.mp mu).1 (mem_layerPhases.mp mv).1 hp hq)
  have xp : x ≠ p := by rintro rfl;exact last _ mu cu hp
  have xq : x ≠ q := by rintro rfl;exact last _ mv cv hq
  let z : Core P r t := ⟨u,v,p,q,mu,mv,mp,mq,by cases e : alpha r u <;> grind,
    by cases e : alpha r v <;> grind,bu,bv,cu,cv,cp,cq,hp,hq,sep⟩
  have he : z.covers x := by
    intro i hi
    simp only [z]
    apply Classical.byContradiction
    intro no
    have nd : [i,u,v,p,q,x].Nodup := by simp;grind (splits := 24)
    have hs : [i,u,v,p,q,x] ⊆ layerPhases P r t := by
      intro a ha
      simp at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    have he : 6 ≤ (layerPhases P r t).length := nd.length_le_of_subset hs
    omega
  exact ⟨⟨z,x,hx,cx,⟨xp,xq⟩,he⟩,bx⟩

structure Scene (P : Nat) (r : Nat → Bool) (t : Int) where
  word : ConsistentWord P r
  zero : layer (wordDrift P r) = 0
  odd : t%2=1
  lo : Core P r t
  hi : Core P r (t+2)
  z : Bool
  ext : Nat
  extra_mem : ext ∈ layerPhases P r (if z then t+2 else t)
  white : r ext = false
  active : beta r ext = !z
  apart : if z then ext ≠ hi.wu ∧ ext ≠ hi.wd else ext ≠ lo.wu ∧ ext ≠ lo.wd
  lc : lo.shields ext true
  hc : hi.shields ext false

namespace Scene
open Node
variable (A : Scene P r t)

def phase : Node → Nat
  | U => A.lo.up | C => A.lo.down | a => A.lo.wu | b => A.lo.wd
  | V => A.hi.up | D => A.hi.down | d => A.hi.wu | c => A.hi.wd
  | zeta => A.ext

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
  · exact A.extra_mem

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
    rcases A.lc i (mem_layerPhases.mpr ⟨hi,h⟩) hc with h|h|h|h|h
    · exact ⟨U,h.symm⟩
    · exact ⟨C,h.symm⟩
    · exact ⟨a,h.symm⟩
    · exact ⟨b,h.symm⟩
    · exact ⟨zeta,h.symm⟩
  · have hc : alpha r i=false ∨ beta r i=false := by
      cases hd : inDir r i <;> cases ho : outDir r i <;>
        simp [alpha,beta,hd,ho,layerDelta] at hp hn ⊢ <;> omega
    rcases A.hc i (mem_layerPhases.mpr ⟨hi,h⟩) hc with h|h|h|h|h
    · exact ⟨V,h.symm⟩
    · exact ⟨D,h.symm⟩
    · exact ⟨d,h.symm⟩
    · exact ⟨c,h.symm⟩
    · exact ⟨zeta,h.symm⟩

theorem white_pre {x : Node} (hx : x ∈ whites) (hn : x ≠ zeta) :
    predecessor P r (A.phase (mate x)) (A.phase x) := by
  simp [whites] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact A.lo.wu_pre
  · exact A.lo.wd_pre
  · exact A.hi.wd_pre
  · exact A.hi.wu_pre
  · contradiction

theorem white_iff (x : Node) : r (A.phase x) = false ↔ x ∈ whites := by
  cases x <;> simp [phase,whites,A.lo.up_black,A.lo.down_black,A.hi.up_black,
    A.hi.down_black,A.white,A.lo.wu_white,A.lo.wd_white,A.hi.wu_white,A.hi.wd_white]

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
  have ha := A.apart
  cases x <;> cases y <;>
    simp [high,whites,phase] at h₁ h₂ he ⊢ <;> grind (splits := 15)

/-- A source heads into the intermediate even row; a target arrives
    from that row. A white node is a source exactly when a target. -/
def source (x : Node) := beta r (A.phase x) = !(high A.z x)
def target (x : Node) := alpha r (A.phase x) = !(high A.z x)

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
end LangtonsAnt.OddTransit.Spark
