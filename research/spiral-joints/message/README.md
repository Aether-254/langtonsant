# A text in the wall of a spiral

Langton's ant can read a message. `write.py` turns a text into a finite start, `read_message.rs` runs the ant from it and gets the text back from the turns.

The start is an L-shaped spiral with pairs of joints in one wall, like the bars of a barcode. Two neighbouring pairs are `64 + 8 k` rows apart, and the numbers `k` from 0 to 7 carry three bits each (the text is in UTF-8). While the spiral grows, its concave corner moves along this wall and uses up one pair after the other. There are `32 + 4 k` laps between two pairs. After the last pair the spiral grows regularly for ever.

That this works for every list of numbers, that the ant never enters a highway and that its turns are never periodic is proved in Lean: `JointMessage.lean` in the repository root, see Result 5 in [`../corners/buried/`](../corners/buried/README.md). The Lean proof is about the starts and the turns; the programs here are not verified.

![The start with the text "Hi"](hi.png)

The start above says "Hi": 7 pairs of joints, 6,944 black squares. The bars are the joints with their trails. The dots on the diagonal are four extra squares for every pair; the corner needs them.

    python write.py "Hi" hi.txt
    python write.py --numbers 3,0,7 numbers.txt
    rustc -O read_message.rs && ./read_message hi.txt       # in this folder: it reads two turn words from JointMessageWords.lean

`hi.txt` lists the black squares, `x y` with y upwards. The ant starts at 0 0 and faces north. It needs 30,432,492 steps until the reader is sure that nothing follows.

## Limits

* A start is finite, so its message is finite. This is not an endless irregular run.
* The message is used up while it is read.
* A message costs about 850 black squares per number.
