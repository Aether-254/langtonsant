import WhiteBarrier

/-!
The order of the masks is not trusted.  If lookup lands on a mask, the
certificate for its leaf covers it, irrespective of the tree's separators.
Zero is tested separately.  Splitting the kernel check into subtrees bounds
the working set.
-/

namespace LangtonsAnt.WhiteBarrier

inductive MaskTree where
  | leaf (masks : List Nat)
  | fork (sep : Nat) (left right : MaskTree)

def MaskTree.has (b : Nat) : MaskTree → Bool
  | .leaf ms => ms.contains b
  | .fork k l r => if b < k then l.has b else r.has b

def MaskTree.all (test : Nat → Bool) : MaskTree → Bool
  | .leaf ms => ms.all test
  | .fork _ l r => l.all test && r.all test

theorem MaskTree.all_fork {test : Nat → Bool} {l r : MaskTree} (k : Nat)
    (hl : l.all test = true) (hr : r.all test = true) :
    (MaskTree.fork k l r).all test = true := by
  rw [MaskTree.all, hl, hr]
  rfl

theorem MaskTree.of_all {test : Nat → Bool} {s : MaskTree} {b : Nat}
    (h : s.all test = true) (hb : s.has b = true) : test b = true := by
  induction s with
  | leaf ms =>
    simp only [MaskTree.all, List.all_eq_true] at h
    exact h b (by simpa [MaskTree.has] using hb)
  | fork k l r il ir =>
    rw [MaskTree.all, Bool.and_eq_true] at h
    rw [MaskTree.has] at hb
    split at hb
    · exact il h.1 hb
    · exact ir h.2 hb

def entryCheck (n fuel : Nat) (hs : List Int) (tree : MaskTree) (b : Nat) : Bool :=
  hs.all fun y => check n (fun a => tree.has a) fuel b 0 y .east

theorem launchSafe_of_tree {n fuel : Nat} {hs : List Int} {tree : MaskTree}
    (h0 : tree.has 0 = true) (hc : tree.all (entryCheck n fuel hs tree) = true) :
    LaunchSafe n (fun a => tree.has a) hs := by
  refine ⟨h0, ?_⟩
  intro b hb y hy
  have he := MaskTree.of_all hc hb
  exact ⟨fuel, List.all_eq_true.mp he y hy⟩

end LangtonsAnt.WhiteBarrier
