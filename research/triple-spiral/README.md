# Triple Spiral Reduction: 25,568 → 17,262 Black Squares

Starting from Benjamin Gundersen's first triple spiral ([`404RubberDuck/langton-ant-research@8a72638`](https://github.com/404RubberDuck/langton-ant-research/tree/8a7263887d03ba181848d70d5db5312a57de6476/three-lap-spiral), **25,568** black squares, first 3-lap group = **68,720** steps), we excised **388 columns** (`97 × 4`) and **304 rows** (`76 × 4`) from the common straight `V`-wall folding bands of all three concentric tracks.

This produces [`triple_17262.txt`](triple_17262.txt):
- **17,262 black squares** (**−8,306 squares / −32.5%** vs. 25,568), bounding box `x ∈ [-321, 128]`, `y ∈ [-286, 116]`
- **First 3-lap group**: **35,496 steps** (down from 68,720), returning to `(2, 2)` facing north after **3.00** revolutions around `(-150.5, -150.5)`
- **Permanent 3-lap growth law**: returns to `(2k, 2k, N)` after `3k` revolutions with `+384` steps per 3-lap group (`+784` black squares per 3-lap group), giving $\lim_{t \to \infty} R(t)/\sqrt{t} = 1/\sqrt{48}$
- **6-lap folding induction proof** (program-checked, no Lean proof yet):
  - `lap = 76,512` (from `t0 = 246,518`), `growth = 1,536` per 6-lap period, `shift = (4, 4)`, `+1,568` black squares per 6 laps, 24 growing straight `V`-stretches (`+2` copies of `V` each)

## Verification

```sh
python3 certify_triple.py triple_17262.txt
python3 certify_triple.py --neg-control triple_17262.txt
```

The first command verifies both the 6-lap folding induction (`PROVED`) and the first 6 three-lap groups (`3.00 .. 18.00` revolutions); the second flips `(0, 0)` and confirms the proof fails.
