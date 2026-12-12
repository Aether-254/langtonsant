#!/usr/bin/env python3
"""Generate 922 composable cap proof modules for the canonical dictionary roster."""
import argparse
from pathlib import Path

def choose(lo,hi):
    if hi==lo+1:
        return f'(BlockSpan.one (p := capObligation) (j := {lo}) checked{lo:05d})'
    mid=(lo+hi)//2
    return f'(BlockSpan.join {choose(lo,mid)} {choose(mid,hi)})'

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("output",type=Path)
    args=ap.parse_args()
    d=args.output
    d.mkdir(parents=True,exist_ok=False)
    N=922
    ns="LangtonsAnt.WidthTen.GeneratedDict"
    for i in range(N):
        s=["import RosterDictData","import TenCapFast","",
           f"namespace {ns}","set_option maxRecDepth 100000","set_option maxHeartbeats 0",""]
        for j in range(4):
            s += [f"theorem check{i:05d}_{j} : fastFootprintChunk 32 size budget 10 rows {4*i+j} = true := by",
                  "  decide +kernel"]
        s += [f"theorem checked{i:05d} : fastFootprintChunk width size budget 10 rows {i} = true :=",
              f"  fastFootprintChunk_join (w := 64) (j := {i})",
              f"    (fastFootprintChunk_join (w := 32) (j := {2*i}) check{i:05d}_0 check{i:05d}_1)",
              f"    (fastFootprintChunk_join (w := 32) (j := {2*i+1}) check{i:05d}_2 check{i:05d}_3)",
              f"end {ns}"]
        (d/f'FootprintChunk{i:05d}.lean').write_text("\n".join(s)+"\n",encoding="utf-8")
    s=[f"import FootprintChunk{i:05d}" for i in range(N)]+["import CertifiedWidthTen",f"namespace {ns}",
       "set_option maxRecDepth 100000","set_option maxHeartbeats 0","",
       "def capObligation (j : Nat) : Prop := fastFootprintChunk width size budget 10 rows j = true",
       f"theorem capAllRanges : BlockSpan capObligation 0 {N} := {choose(0,N)}",
       "theorem checkedFootprint : FootprintRight (RowAt rows size) budget 9 :=",
       "  footprintRight_of_fast_chunks (w := width) (cap := 10) (by decide)",
       "    (fun j hj => capAllRanges j (Nat.zero_le _) hj)",
       "",
       "theorem short_rectangle_standard {X B : Int} {s : State} {N : Nat}",
       "    (hw : s.pos.1 < X) (hb : ClearBand s X B (B+11))",
       "    (hg : RectangleGuard s X (X+13) B (B+11) N)",
       "    (he : X+13 ≤ (run s N).pos.1) :",
       "    ∃ T, StandardHighwayFrom s T (2,-2) := by",
       "  have hk : X+(9:Int)+4=X+13 := by omega",
       "  exact rectangle_eleven_standard_of_footprint checkedRoster Certified.timedRoster",
       "    checkedFootprint (by decide) hw hb (by rwa [hk]) (by rwa [hk])",
       "#print axioms checkedFootprint",
       "#print axioms short_rectangle_standard",
       f"end {ns}"]
    (d/"FootprintFinal.lean").write_text("\n".join(s)+"\n",encoding="utf-8")

if __name__=="__main__":
    main()
