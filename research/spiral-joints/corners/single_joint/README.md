# Spirals carrying one single joint

A joint is the alternating 44/76-step defect described in `../../README.md`. Local edits of an existing wall only ever produced joints in pairs (88/152), so these starts were designed around one joint from the beginning. All statements below are simulation results, not proofs.

## Finite starts

`closed_starts.py` builds 16 finite L-shaped spirals (2040 to 2101 black cells), each with exactly one single joint: concave corners of 27, 49, 57 and 117 steps, the joint on the wall into or out of that corner, both parities. The joint is reproduced for 21 or 22 laps, then the shrinking wall brings it to the concave corner. All 16 end on the period-104 highway.

`check_starts.py` is a separate simulator that shares no code with the builder. It runs each picture for 900,000 steps and confirms the highway over at least the last 100,000 (`results_check.txt`). Two starts are kept here; `closed_starts.py` regenerates the others. It needs the two boards described in `../README.md` under `../davi/`.

## Local model

`local.py` simulates only the two walls, the corner and the joints, for 28 concave corners.

| Mode | Layout | Highway | Does not fit the wall period |
| --- | --- | ---: | ---: |
| `control` | no joint | 0 of 28 | 0 |
| `control` | a double joint | 12 of 12 | 0 |
| `single` | one joint | 112 of 112 | 0 |
| `combo` | one joint on each wall | 986 | 34 |
| `sep` | two separate joints on one wall | 1190 | 34 |

The lap lengths after contact agree with the finite starts wherever both were run.

## A residue observation

`residues.py` compares corner displacements modulo 4. All 37 corner words tested have dx + dy = 1. If a corner absorbed one joint, whose displacement along the wall is 6, and passed nothing on, the resulting corner would need dx + dy = 3. This suggests looking for corners in the other class, or for corners that emit a joint on the outgoing wall. The argument is informal and has not been formalised.

Update: corners with dx + dy = 3 exist among those that repeat every two laps, see
[`../multi_lap/`](../multi_lap/README.md). For one-lap corners none is known.

`residue_search.rs` searches for such a corner directly. It follows the residue through the whole
transition graph of `../families/cfold.rs`, including paths that leave a clean wall again, so word
length is not limited. In the windows (B, H) = (3, 13), (4, 8), (5, 6), (6, 4) and (7, 4) the search
is exhaustive and only residue 1 occurs. Seven larger windows hit the cap of 14 million states without
showing residue 3 (`results_residue.txt`). States are compared by 64-bit hashes. Corners that repeat
only after two or more laps are not covered.

## Not covered

Finite starts for other corners, the alternating 141/221 corner in the local model, longer corner words, three or more single joints, and extra cell changes during the collision.
