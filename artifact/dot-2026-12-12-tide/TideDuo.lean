import CometBridge

/-!
# Checking both alignment flags against the same predecessor

Each intermediate black needs one earlier intermediate white. The
displacement between these two constrains both row alignments at once.
Testing the two alignments with unrelated witnesses loses information.
-/
namespace LangtonsAnt.OddTransit.Tide
open Comet Comet.Node
open Spark (adjust compatible)

def topDelta (z : Mode) (l u : List Node) :=
  adjust (debt z l u V D) 1

def dual (z : Mode) (lo hi : Bool) (l u : List Node) : Bool :=
  let es := edges l u
  let ds := fees z l u
  let fits := fun qs => compatible (alignedDelta z l u) lo qs && compatible (topDelta z l u) hi qs
  admit z lo l u && compatible (topDelta z l u) hi ds &&
    es.all fun e => lit z e ||
      es.any fun w => lit z w && fits (debt z l u w.1 e.1 :: ds)

variable {P : Nat} {r : Nat → Bool} {t : Int}

theorem dual_sound (A : Scene P r t) (hk : 2 ≤ (wordDrift P r).1)
    {lo hi : Bool} {l u : List Node} (g : A.flow.Draw l u)
    (ha : (A.meter hk).Aligned ↔ lo=true)
    (hb : (wordDrift P r).1 ∣ (wordPos r A.hi.down).1+1-(wordPos r A.hi.up).1 ↔ hi=true) :
    dual A.z lo hi l u = true := by
  let M := A.meter hk
  have st : ∀ e ∈ edges l u, M.step e.1 e.2 := fun e he => A.projection hk (g.sound he)
  have hh : M.due (topDelta A.z l u) ↔ hi=true := by
    refine Iff.trans (M.due_iff (M.project st (i:=V) (by simp [Meter.node,path,finish]))
      (M.project st (i:=D) (by simp [Meter.node,path,start])) 1) ?_
    exact hb
  have hl : M.due (alignedDelta A.z l u) ↔ lo=true := (M.aligned_iff st).trans ha
  have hd : ∀ d ∈ fees A.z l u, M.paid d := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
    obtain ⟨hi,hn⟩ := List.mem_filter.mp hi
    have ne : i ≠ zeta ∧ i ≠ eta := by simpa using hn
    exact M.paid_of_before (M.project st (Meter.node_of_white hi))
      (M.project st (Meter.node_mate (g.white hi) ne _ _)) (A.from_white hk (g.white hi) ne)
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨A.accept hk g ha,M.compatible_of_due hd hh⟩,List.all_eq_true.mpr ?_⟩
  rintro ⟨x,y⟩ he
  cases h₁ : lit A.z (x,y) with
  | true => rfl
  | false =>
    obtain ⟨z,w,hzw,cl,pr⟩ := A.echo hk (g.sound he) h₁
    have wh := g.complete hzw
    have paid : ∀ d ∈ debt A.z l u z x :: fees A.z l u, M.paid d := by
      intro d hm
      rcases List.mem_cons.mp hm with rfl|hm
      · exact M.paid_of_before (M.project st (Meter.node_of_edge wh))
          (M.project st (Meter.node_of_edge he)) pr
      · exact hd _ hm
    exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr
      ⟨(z,w),wh,Bool.and_eq_true_iff.mpr ⟨cl,Bool.and_eq_true_iff.mpr
        ⟨M.compatible_of_due paid hl,M.compatible_of_due paid hh⟩⟩⟩))

end LangtonsAnt.OddTransit.Tide
