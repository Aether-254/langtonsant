import EmberCertified

/-!
# One-sided four-label rows

Only labels touching a chosen seam matter for its two-strand flow.
Each four-hit odd row admits both choices; a five-hit row admits at
least one, since the single omitted phase must be a white bounce.
-/

namespace LangtonsAnt.OddTransit.Light
open TwoCellDiagonal
variable {P : Nat} {r : Nat → Bool} {t : Int} {i j : Nat}

structure Face (P : Nat) (r : Nat → Bool) (t : Int) (b : Bool) where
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
  cover : ∀ i ∈ layerPhases P r t, (alpha r i=b ∨ beta r i=b) → i = up ∨ i = down ∨ i = wu ∨ i = wd

def FourLabel (P : Nat) (r : Nat → Bool) (t : Int) (b : Bool) := Nonempty (Face P r t b)

def Row.face (s : Row P r t) (b : Bool) : Face P r t b where
  up := s.up
  down := s.down
  wu := s.wu
  wd := s.wd
  up_mem := s.up_mem
  down_mem := s.down_mem
  wu_mem := s.wu_mem
  wd_mem := s.wd_mem
  up_alpha := s.up_alpha
  down_alpha := s.down_alpha
  up_beta := s.up_beta
  down_beta := s.down_beta
  up_black := s.up_black
  down_black := s.down_black
  wu_white := s.wu_white
  wd_white := s.wd_white
  wu_pre := s.wu_pre
  wd_pre := s.wd_pre
  sep := s.sep
  cover i h _ := s.cover i h

theorem partner_unique (h : ConsistentWord P r) {x y z : Nat}
    (hy : y < P) (hz : z < P) (hp : predecessor P r x y) (hq : predecessor P r x z) :
    y=z := by
  apply Drift.stableRank_injective_on_class (c:=wordPos r x) rfl h.2.1
  · exact Drift.mem_classPhases.mpr ⟨hy,hp.1⟩
  · exact Drift.mem_classPhases.mpr ⟨hz,hq.1⟩
  · exact Nat.succ.inj (hp.2.trans hq.2.symm)

theorem face_or_last (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hl : botLayer P r < t) (hu : t < topLayer P r) (ht : t%2=1)
    (hc : (layerPhases P r t).length ≤ 5) :
    (∀ b, FourLabel P r t b) ∨
      ∃ i ∈ layerPhases P r t, r i=false ∧
        (∀ j ∈ layerPhases P r t, r j=true → ¬predecessor P r j i) ∧
        FourLabel P r t (!beta r i) := by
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
  let used (i : Nat) := i=u ∨ i=v ∨ i=p ∨ i=q
  have closed (b : Bool) (cov : ∀ i ∈ layerPhases P r t, (alpha r i=b ∨ beta r i=b) → used i) :
      FourLabel P r t b :=
    ⟨u,v,p,q,mu,mv,mp,mq,by cases e : alpha r u <;> grind,
      by cases e : alpha r v <;> grind,bu,bv,cu,cv,cp,cq,hp,hq,sep,cov⟩
  by_cases he : ∃ i ∈ layerPhases P r t, ¬used i
  · obtain ⟨i,hi,ni⟩ := he
    have unique (j : Nat) (hj : j ∈ layerPhases P r t) (nj : ¬used j) : j=i := by
      by_cases eq : j=i
      · exact eq
      have hn : [i,j,u,v,p,q].Nodup := by
        unfold used at ni nj
        simp;grind (splits := 30)
      have hs : [i,j,u,v,p,q] ⊆ layerPhases P r t := by
        intro x hx
        simp at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
      have hh : 6 ≤ (layerPhases P r t).length := hn.length_le_of_subset hs
      omega
    have ci : r i = false := by
      cases ce : r i with
      | false => rfl
      | true =>
        obtain ⟨j,hj,cj,hj'⟩ := white_predecessor h hz hi ce
        have uj : used j := by
          apply Classical.byContradiction
          intro nj
          rw [unique _ hj nj,ce] at cj; contradiction
        rcases uj with rfl|rfl|rfl|rfl
        · rw [cu] at cj; contradiction
        · rw [cv] at cj; contradiction
        · exact (ni (.inl (predecessor_injective h (mem_layerPhases.mp hi).1
            (mem_layerPhases.mp mu).1 hj' hp))).elim
        · exact (ni (.inr (.inl (predecessor_injective h (mem_layerPhases.mp hi).1
            (mem_layerPhases.mp mv).1 hj' hq)))).elim
    have ah : alpha r i = beta r i := by
      have hh := (inDir_horizontal_iff r i).mpr ((mem_layerPhases.mp hi).2.symm ▸ ht)
      cases ed : inDir r i <;>
        simp [alpha,beta,ed,outDir,ci,turn,Direction.right,Direction.horizontal] at hh ⊢
    have last (j : Nat) (hj : j ∈ layerPhases P r t) (cj : r j=true) :
        ¬predecessor P r j i := by
      intro hij
      have uj : used j := by
        apply Classical.byContradiction
        intro nj
        rw [unique _ hj nj,ci] at cj; contradiction
      rcases uj with rfl|rfl|rfl|rfl
      · exact ni (.inr (.inr (.inl (partner_unique h (mem_layerPhases.mp hi).1
          (mem_layerPhases.mp mp).1 hij hp))))
      · exact ni (.inr (.inr (.inr (partner_unique h (mem_layerPhases.mp hi).1
          (mem_layerPhases.mp mq).1 hij hq))))
      · rw [cp] at cj; contradiction
      · rw [cq] at cj; contradiction
    refine .inr ⟨i,hi,ci,last,closed _ ?_⟩
    intro j hj htch
    apply Classical.byContradiction
    intro nj
    rw [unique _ hj nj,ah] at htch
    cases beta r i <;> simp at htch
  · exact .inl fun b => closed b (fun i hi _ => Classical.byContradiction (fun ni => he ⟨i,hi,ni⟩))

theorem face_of_five (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hl : botLayer P r < t) (hu : t < topLayer P r) (ht : t%2=1)
    (hc : (layerPhases P r t).length ≤ 5) : ∃ b, FourLabel P r t b := by
  rcases face_or_last h hz hl hu ht hc with ha|⟨i,_,_,_,hb⟩
  · exact ⟨true,ha true⟩
  · exact ⟨_,hb⟩

structure Seam (P : Nat) (r : Nat → Bool) (t : Int) where
  word : ConsistentWord P r
  zero : layer (wordDrift P r) = 0
  odd : t%2=1
  lo : Face P r t true
  hi : Face P r (t+2) false

namespace Seam
open Node
variable (A : Seam P r t)

def phase : Node → Nat
  | U => A.lo.up | C => A.lo.down | a => A.lo.wu | b => A.lo.wd
  | V => A.hi.up | D => A.hi.down | d => A.hi.wu | c => A.hi.wd

theorem mem (x : Node) : A.phase x ∈ layerPhases P r (if high x then t+2 else t) := by
  cases x
  · exact A.lo.up_mem
  · exact A.hi.down_mem
  · exact A.hi.up_mem
  · exact A.lo.down_mem
  · exact A.lo.wu_mem
  · exact A.lo.wd_mem
  · exact A.hi.wd_mem
  · exact A.hi.wu_mem

theorem lt (x : Node) : A.phase x < P := (mem_layerPhases.mp (A.mem x)).1

theorem layer_at (x : Node) : atRow r (A.phase x) = if high x then t+2 else t :=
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
    rcases A.lo.cover i (mem_layerPhases.mpr ⟨hi,h⟩) hc with h|h|h|h
    · exact ⟨U,h.symm⟩
    · exact ⟨C,h.symm⟩
    · exact ⟨a,h.symm⟩
    · exact ⟨b,h.symm⟩
  · have hc : alpha r i=false ∨ beta r i=false := by
      cases hd : inDir r i <;> cases ho : outDir r i <;>
        simp [alpha,beta,hd,ho,layerDelta] at hp hn ⊢ <;> omega
    rcases A.hi.cover i (mem_layerPhases.mpr ⟨hi,h⟩) hc with h|h|h|h
    · exact ⟨V,h.symm⟩
    · exact ⟨D,h.symm⟩
    · exact ⟨d,h.symm⟩
    · exact ⟨c,h.symm⟩

theorem white_pre {x : Node} (hx : x ∈ whites) :
    predecessor P r (A.phase (mate x)) (A.phase x) := by
  simp [whites] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact A.lo.wu_pre
  · exact A.lo.wd_pre
  · exact A.hi.wd_pre
  · exact A.hi.wu_pre

theorem white_iff (x : Node) : r (A.phase x) = false ↔ x ∈ whites := by
  cases x <;> simp [phase,whites,A.lo.up_black,A.lo.down_black,A.hi.up_black,
    A.hi.down_black,A.lo.wu_white,A.lo.wd_white,A.hi.wu_white,A.hi.wd_white]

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
  cases x <;> cases y <;>
    simp [high,whites,phase] at h₁ h₂ he ⊢ <;> grind

/-- A source heads into the intermediate even row; a target arrives
    from that row. A white node is a source exactly when a target. -/
def source (x : Node) := beta r (A.phase x) = !(high x)
def target (x : Node) := alpha r (A.phase x) = !(high x)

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
  cases hh : high x <;> cases hd : outDir r (A.phase x) <;>
    simp [source,beta,hh,hd,layerDelta] at he hs ⊢ <;> omega

theorem from_gap (x : Node) :
    A.target x ↔ atRow r (prevPhase P (A.phase x)) = t+1 := by
  have he := A.layer_at x
  have hs := layer_wordPos_prevPhase_of_layer_zero A.word.1 A.zero (A.lt x)
  change atRow r _ = atRow r _ + _ at hs
  cases hh : high x <;> cases hd : inDir r (A.phase x) <;>
    simp [target,alpha,hh,hd,layerDelta] at he hs ⊢ <;> omega

theorem out_axis (x : Node) : outDir r (A.phase x) = .north ∨ outDir r (A.phase x) = .south := by
  have h := A.horiz x
  unfold outDir
  cases he : inDir r (A.phase x) <;> cases r (A.phase x) <;>
    simp [he,Direction.horizontal,turn,Direction.left,Direction.right] at h ⊢

theorem source_dir {x : Node} (h : A.source x) :
    outDir r (A.phase x) = if high x then .south else .north := by
  rcases A.out_axis x with he|he <;>
    cases hh : high x <;> simp [source,beta,he,hh] at h ⊢

theorem target_dir {x : Node} (h : A.target x) :
    inDir r (A.phase x) = if high x then .east else .west := by
  have ho := A.horiz x
  cases he : inDir r (A.phase x) <;> cases hh : high x <;>
    simp [target,alpha,he,hh,Direction.horizontal] at ho h ⊢

end Seam
end LangtonsAnt.OddTransit.Light
