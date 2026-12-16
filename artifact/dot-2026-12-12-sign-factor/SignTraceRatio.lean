import SignTraceDictionary

/-!
# Two-sided factor-count comparison

A source dictionary times a pool of valid hints covers the
target dictionary. The same hint pool works in reverse.
-/

namespace LangtonsAnt.SignTrace

def catalog (R Q : Board) (c : Bool) (H : List Hint) (D : List Block) :=
  H.flatMap fun h => D.map (render R Q c h)

def Ratio (F : Family) (R Q : Board) (n K : Nat) :=
  complexity F Q n≤K*complexity F R n ∧
    complexity F R n≤K*complexity F Q n

variable {X : List Point} {R Q : Board} {c : Bool} {H : List Hint}
variable {F : Family} {n K : Nat} {A : Int}

theorem size_catalog (R Q : Board) (c : Bool) (H : List Hint) (D : List Block) :
    (catalog R Q c H D).length=H.length*D.length := by
  induction H with
  | nil => simp [catalog]
  | cons h H ih =>
    rw [catalog,List.flatMap_cons,List.length_append,List.length_map,
      ←catalog,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem estimate (h : Apart R Q X c)
    (hh : ∀ s a, F s a → hint X s a n∈H) :
    complexity F Q n≤H.length*complexity F R n := by
  change _≤H.length*(dictionary F R n).length
  rw [←size_catalog R Q c]
  apply minimum
  intro s a ha
  exact List.mem_flatMap.mpr ⟨_,hh _ _ ha,List.mem_map.mpr
    ⟨_,present ha R n,translated h s a n⟩⟩

theorem compare (h : Apart R Q X c) (hh : ∀ s a, F s a → hint X s a n∈H)
    (hl : H.length=K) : Ratio F R Q n K := by
  rw [←hl]
  exact ⟨estimate h hh,estimate (reverse h) hh⟩

theorem general (h : Apart R Q X c) (F : Family) (n : Nat) :
    Ratio F R Q n (4*n*X.length+1) :=
  compare h (fun _ _ _ => unrestricted _ _ _ _) (four X n)

theorem oriented_ratio (h : Apart R Q X c) (ha : Axis F A) (n : Nat) :
    Ratio F R Q n (2*n*X.length+1) :=
  compare h (fun _ _ hs => common_axis _ _ (ha _ _ hs)) (two A X n)

theorem single (h : Apart R Q X c) (s : State) (n : Nat) :
    Ratio (orbit s) R Q n (2*n*X.length+1) :=
  oriented_ratio h (orbit_axis s) n

theorem clear (h : Apart R Q [] c) (F : Family) (n : Nat) :
    complexity F R n=complexity F Q n := by
  have hh := general h F n
  simp only [Ratio,List.length_nil,Nat.mul_zero,Nat.zero_add,Nat.one_mul] at hh
  omega

theorem supported (hx : ∀ p, R p=true → p∈X) (s : State) (n : Nat) :
    Ratio (orbit s) R plain n (2*n*X.length+1) := by
  have h : Apart R plain X false := by
    intro p hp
    cases he : R p
    · rfl
    exact (hp (hx _ he)).elim
  exact single h s n

end LangtonsAnt.SignTrace
