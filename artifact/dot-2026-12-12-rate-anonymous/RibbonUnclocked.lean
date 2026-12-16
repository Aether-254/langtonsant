import RibbonExemplars

/-!
# Exactly 416 tags for absolute poses if phase and clock are hidden
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

open Paint Paint.Raw

namespace Survey

def pack (r : Fin 104) (tag : Fin 4) : Fin 416 := ⟨4*r.val+tag.val,by omega⟩
def phaseOf (i : Fin 416) : Fin 104 := ⟨i.val/4,by omega⟩
def tagOf (i : Fin 416) : Fin 4 := ⟨i.val%4,by omega⟩

theorem unpack (r : Fin 104) (tag : Fin 4) :
    phaseOf (pack r tag)=r ∧ tagOf (pack r tag)=tag := by
  constructor <;> apply Fin.ext <;> dsimp only [phaseOf,tagOf,pack] <;> omega

theorem repack (i : Fin 416) : pack (phaseOf i) (tagOf i)=i := by
  apply Fin.ext
  dsimp only [pack,phaseOf,tagOf]
  omega

/-- The lower-bound signatures use the current heading and at most 104
subsequent heading observations. The tag in this signature is an index
for the current heading, not the upper algorithm's cached stamp. -/
def feature (i : Fin 416) := (decode (tagOf i).val,template (phaseOf i))

theorem feature_inj (i j : Fin 416) (h : feature i=feature j) : i=j := by
  have hr := template_inj (phaseOf i) (phaseOf j) (congrArg Prod.snd h)
  have ht := decode_inj (tagOf i) (tagOf j) (congrArg Prod.fst h)
  calc
    i = pack (phaseOf i) (tagOf i) := (repack i).symm
    _ = pack (phaseOf j) (tagOf j) := by rw [hr,ht]
    _ = j := repack j

/-- The frame and a 416-valued symbol determine all absolute poses,
without an external clock. The symbol packs phase and cached stamp. -/
def display (f : Survey) (i : Fin 416) (j : Nat) :=
  (f.online (phaseOf i) (tagOf i)).forecast ((phaseOf i).val+j)

theorem anonymous_poses (proof : Plans) (small : Bool) (K k : Nat) :
    Anonymous poses small K k ↔ 416≤k := by
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨t,ht,f,hf⟩ := exemplars proof small K
    refine surject_cost (fun i => profile (g f i)) feature feature_inj ?_
    intro i
    obtain ⟨s,a,b,c,d,N,hs,hh,hn,hz,_,hx⟩ :=
      hf (phaseOf i) (decode (tagOf i).val)
    obtain ⟨j,hj⟩ := hg s a b c d t N ht hs hh hn
    rw [hz] at hj
    exact ⟨j,(congrArg profile hj).trans hx⟩
  intro hk
  let cut : Fin k → Fin 416 := fun i => ⟨i.val%416,Nat.mod_lt _ (by decide)⟩
  have he (i : Fin 416) : cut (i.castLE hk)=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  refine ⟨fun f i => display f (cut i),?_⟩
  intro s a b c d t N _ hs hh hn
  let r := cycle (portal small t) N
  let tag := cache s a b c d N
  refine ⟨(pack r tag).castLE hk,?_⟩
  funext j
  dsimp only
  rw [he,display,(unpack r tag).1,(unpack r tag).2]
  exact (present proof hs hh hn j).1

end Survey

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.unpack
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.repack
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.feature_inj
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.anonymous_poses
